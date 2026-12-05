"""Replay JCSA proof games with the native JCSA reference checker (src/jcsa/native_audit).

Each input line is one JSON game with draw_id (or seed), stratum, sfen, moves, flag
([file, rank] or null) and terminal. Rows of the release's second-pass file
({"record": ..., "verification": ...}) are accepted too.

The check is the one used by ``scripts/verify_jcsa.py --replay``:
checker.verify(moves, target board, stratum, flag) must succeed (move legality, no earlier
ending, no repeated state, target board, side to move and flag), and the checker's
terminal status of the target must equal the recorded one.

Usage (build the checker with ``make jcsa-audit-engine``; data as in docs/proof-games.md):
  python3 scripts/replay_games.py [--workers N] [--out out/runs/jcsa-replay.jsonl] [FILE.jsonl[.gz] ...]

Without files, replays out/proof-games/jcsa-games-{nonterm,flagsj,term}.jsonl.gz.
--sample-mod M --sample-rem R replays the deterministic subset whose SHA-256(draw id)
mod M equals R. Exit status is 0 only if every replayed game verified.
"""
import argparse
import gzip
import hashlib
import json
import multiprocessing
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
_checker = None
_parse = None


def _init(source, binary):
    global _checker, _parse
    sys.path.insert(0, str(Path(source) / "src"))
    from count.sfen import parse
    from jcsa.native_audit import NativeAudit
    _parse = parse
    _checker = NativeAudit(binary)


def _check(line):
    game = json.loads(line)
    game = game.get("record", game)
    ident = game.get("draw_id") or game["seed"]
    try:
        board = _parse(game["sfen"])[0]
        flag = tuple(game["flag"]) if game.get("flag") else None
        ok, reason = _checker.verify(game["moves"], board, game["stratum"], flag)
        recorded = game.get("terminal")
        terminal = _checker.view(board, flag=flag)[0]
        terminal_ok = recorded is None or terminal == recorded
    except Exception as error:  # report, never hide, a checker failure
        return dict(draw_id=ident, stratum=game.get("stratum"), ok=False, reason=f"error: {error!r}")
    return dict(draw_id=ident, stratum=game["stratum"], ok=bool(ok and terminal_ok), verify_ok=ok, reason=reason,
                plies=len(game["moves"]), terminal_recorded=recorded, terminal_checker=terminal,
                moves_sha256=hashlib.sha256(" ".join(game["moves"]).encode()).hexdigest())


def lines(paths, mod, rem):
    for path in paths:
        opener = gzip.open if str(path).endswith(".gz") else open
        with opener(path, "rt") as stream:
            for line in stream:
                if mod > 1:
                    game = json.loads(line)
                    game = game.get("record", game)
                    ident = game.get("draw_id") or game["seed"]
                    if int(hashlib.sha256(ident.encode()).hexdigest(), 16) % mod != rem:
                        continue
                yield line


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--source", type=Path, default=REPO, help="tree providing src/count and src/jcsa")
    parser.add_argument("--checker", type=Path, default=REPO / "out/bin/jcsa-native-audit")
    parser.add_argument("--out", type=Path, default=REPO / "out/runs/jcsa-replay.jsonl")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--sample-mod", type=int, default=1)
    parser.add_argument("--sample-rem", type=int, default=0)
    args = parser.parse_args()
    files = args.files or [REPO / f"out/proof-games/jcsa-games-{s}.jsonl.gz" for s in ("nonterm", "flagsj", "term")]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    done = failed = plies = 0
    by = {}
    with multiprocessing.Pool(args.workers, _init, (str(args.source), str(args.checker))) as pool, open(args.out, "x") as out:
        for result in pool.imap(_check, lines(files, args.sample_mod, args.sample_rem), chunksize=8):
            out.write(json.dumps(result, separators=(",", ":")) + "\n")
            done += 1
            plies += result.get("plies", 0)
            cell = by.setdefault(result["stratum"], [0, 0])
            cell[0] += 1
            if not result["ok"]:
                failed += 1
                cell[1] += 1
                print("FAILED", json.dumps(result), file=sys.stderr)
            if done % 5000 == 0:
                print(f"{done} replayed, {failed} failed, {time.monotonic() - started:.0f}s", file=sys.stderr, flush=True)
    summary = dict(replayed=done, failed=failed, plies=plies, seconds=round(time.monotonic() - started, 1),
                   by_stratum={k: dict(replayed=v[0], failed=v[1]) for k, v in sorted(by.items())},
                   sample_mod=args.sample_mod, sample_rem=args.sample_rem, workers=args.workers)
    print(json.dumps(summary))
    sys.exit(1 if failed or not done else 0)


if __name__ == "__main__":
    main()
