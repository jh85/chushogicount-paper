"""Replay the archived lishogi proof games with the corrected lishogi rule (engine ea6f874).

For every game the checker (``make lishogi-midstep-check``) applies all moves from the
initial position, tests each reply to an active Sakishishi flag with the corrected legal
move generator, and compares the final board, side to move, flag and game status with the
target. Legality of the other moves is the same under v0.2.1 and the corrected engine and is
checked by ``src/jcsa/replay_native.py``. Each game is also matched to its draw record
(stratum, seed, position, flag and ply count).

Usage (data downloaded as in docs/proof-games.md):
  python3 scripts/lishogi_midstep.py [--data out/proof-games] [--out out/runs/lishogi-midstep]

Writes results.jsonl (one row per game) and summary.json; exits 0 only if every certified
draw has exactly one game and every game passes.
"""
import argparse
import collections
import gzip
import json
import subprocess
import sys
import threading
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
STEM = "estimate_seed192_400000_40000_24000_40000j"
METRICS = ("plies", "flagged_replies", "flagged_double_moves", "flagged_falcon_eagle_double_moves",
           "flagged_falcon_eagle_mid_lion_captures")


def coordinates(flag):
    if flag is None:
        return "-"
    x, r = flag
    return f'{12 - x}{"abcdefghijkl"[12 - r]}'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--data", type=Path, default=REPO / "out/proof-games")
    parser.add_argument("--out", type=Path, default=REPO / "out/runs/lishogi-midstep")
    parser.add_argument("--check", type=Path, default=REPO / "out/bin/lishogi-midstep-check")
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    records, games = args.data / f"{STEM}.jsonl", args.data / f"{STEM}_certs.jsonl.gz"

    expected, problems = {}, []
    with records.open() as stream:
        for line in stream:
            row = json.loads(line)
            key = row["stratum"], row["seed"]
            if key in expected:
                problems.append(f"duplicate draw record {key}")
            if row["result"].get("ok"):
                expected[key] = row["sfen"], row.get("flag"), row["result"]["plies"]

    args.out.mkdir(parents=True, exist_ok=True)
    workers = [subprocess.Popen([args.check], stdin=subprocess.PIPE, stdout=subprocess.PIPE) for _ in range(args.workers)]
    outputs = [[] for _ in workers]

    def drain(process, sink):
        sink.extend(process.stdout.read().decode().splitlines())

    readers = [threading.Thread(target=drain, args=(p, o)) for p, o in zip(workers, outputs)]
    for reader in readers:
        reader.start()
    seen = set()
    try:
        with gzip.open(games, "rb") as stream:
            for index, line in enumerate(stream):
                row = json.loads(line)
                key = row["stratum"], row["seed"]
                if key in seen:
                    problems.append(f"duplicate game {key}")
                seen.add(key)
                if expected.get(key) != (row["sfen"], row["flag"], len(row["moves"])):
                    problems.append(f"game {key} differs from its draw record or the draw is not certified")
                board, turn, _, _ = row["sfen"].split()
                status = "royalslost" if key[0] == "term" else "playing"
                fields = [key[0], str(key[1]), board, turn, coordinates(row["flag"]), status, *row["moves"]]
                workers[index % len(workers)].stdin.write((" ".join(fields) + "\n").encode())
                if (index + 1) % 50000 == 0:
                    print(f"{index + 1:,} games sent", file=sys.stderr, flush=True)
    finally:
        for process in workers:
            process.stdin.close()
        for reader in readers:
            reader.join()
        codes = [process.wait() for process in workers]
    if any(codes):
        problems.append(f"checker exit codes {codes} (2 means its built-in rule controls failed)")
    if set(expected) - seen:
        problems.append(f"{len(set(expected) - seen)} certified draws have no game")

    counts = collections.defaultdict(collections.Counter)
    returned, failures = set(), []
    with (args.out / "results.jsonl").open("w") as out:
        for line in (line for shard in outputs for line in shard):
            stratum, seed, *columns, verdict = line.split("\t")
            key = stratum, int(seed)
            if key in returned or key not in seen:
                problems.append(f"unexpected checker row {key}")
            returned.add(key)
            values = dict(zip(METRICS, map(int, columns), strict=True))
            ok = verdict == "ok" and key in expected and values["plies"] == expected[key][2]
            if not ok:
                failures.append(dict(stratum=stratum, seed=int(seed), verdict=verdict))
            out.write(json.dumps(dict(stratum=stratum, seed=int(seed), ok=ok, verdict=verdict, **values)) + "\n")
            counts[stratum].update(games=1, failures=int(not ok), **values)
    if returned != seen:
        problems.append("the checker did not return every game")
    summary = dict(engine="ea6f874e5cad3ba8ccaf08bd2268a0f4e5a5481d", by_stratum=counts,
                   games=len(seen), failures=failures[:100], failure_count=len(failures), problems=problems[:100])
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(dict(games=len(seen), failures=len(failures), problems=len(problems),
                          by_stratum={k: v["games"] for k, v in sorted(counts.items())})))
    sys.exit(1 if failures or problems or not seen else 0)


if __name__ == "__main__":
    main()
