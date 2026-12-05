"""Reproduce the reachability table (Draws, Certified reachable, Proven nonmembers, Unresolved)
from the archived per-draw records and proof games, and report how many certified draws
have a proof game and a passing replay.

Usage (data downloaded as in docs/proof-games.md):
  python3 scripts/count_certified.py [--data out/proof-games] [--require-replay]

Optional replay outputs are read from their default locations if they exist:
  lishogi  out/proof-games/estimate_seed192_400000_40000_24000_40000j_native_replay.jsonl
           (src/jcsa/replay_native.py: every move legal under v0.2.1, target board reached)
           out/runs/lishogi-midstep/results.jsonl
           (scripts/lishogi_midstep.py: corrected-rule replies, board, turn, flag, status)
  JCSA     out/runs/jcsa-replay.jsonl (scripts/replay_games.py)

Checks: the SHA-256 of every file listed in manifest.json; each certified draw has exactly
one game with the same position and flag (and, for lishogi, the recorded ply count); no game
belongs to a draw that is not certified; every replay row belongs to a certified draw. A
sampled target drawn more than once counts once per draw. Exit status is 0 only if all
checks pass and the counts equal the published table; with --require-replay every certified
draw must also have passed every replay.
"""
import argparse
import collections
import gzip
import hashlib
import json
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
STEM = "estimate_seed192_400000_40000_24000_40000j"
# Published table: draws, certified reachable, proven nonmembers, unresolved.
PAPER = {
    "Lishogi": {"S1": (400000, 399355, 487, 158), "S2": (40000, 39938, 45, 17), "S3": (24000, 23965, 25, 10)},
    "JCSA": {"S1": (320000, 314808, 5096, 96), "S2": (40000, 35865, 4127, 8), "S3": (24000, 23970, 25, 5)},
}
STRATA = {"Lishogi": {"nonterm": "S1", "flags": "S2", "term": "S3"},
          "JCSA": {"nonterm": "S1", "flagsj": "S2", "term": "S3"}}


def rows(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        for line in stream:
            yield json.loads(line)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


class Model:
    def __init__(self, name):
        self.name, self.draws, self.problems = name, {}, []
        self.games = collections.Counter()
        self.replays = {}

    def draw(self, key, outcome, target):
        if key in self.draws:
            self.problems.append(f"{self.name}: duplicate draw {key}")
        self.draws[key] = outcome, target

    def game(self, key, target):
        outcome, expected = self.draws.get(key, (None, None))
        if outcome != "certified":
            self.problems.append(f"{self.name}: game {key} has no certified draw")
        elif expected != target:
            self.problems.append(f"{self.name}: game {key} does not match its draw record")
        else:
            self.games[key] += 1

    def replay(self, label, path, key_of, ok_of):
        results = {}
        for row in rows(path):
            key = key_of(row)
            if key in results or self.draws.get(key, ("",))[0] != "certified":
                self.problems.append(f"{self.name}: unexpected or duplicate {label} row {key}")
            results[key] = bool(ok_of(row))
        self.replays[label] = results

    def table(self, require_replay):
        ok = True
        labels = list(self.replays)
        print(f"\n{self.name}: draws, certified reachable, proven nonmembers, unresolved; then certified draws "
              f"with exactly one game and with a passing replay ({', '.join(labels) or 'no replay output found'})")
        for stratum, (code, paper) in sorted(((s, (c, PAPER[self.name][c])) for s, c in STRATA[self.name].items()),
                                            key=lambda item: item[1][0]):
            tally = collections.Counter(outcome for (s, _), (outcome, _) in self.draws.items() if s == stratum)
            counts = (sum(tally.values()), tally["certified"], tally["nonmember"], tally["unresolved"])
            certified = [k for k, (o, _) in self.draws.items() if k[0] == stratum and o == "certified"]
            with_game = sum(1 for k in certified if self.games[k] == 1)
            passed = [sum(1 for k in certified if self.replays[label].get(k) is True) for label in labels]
            match = counts == paper
            complete = with_game == counts[1] and all(p == counts[1] for p in passed)
            ok &= match and with_game == counts[1] and (complete or not require_replay)
            ok &= not require_replay or len(labels) == (2 if self.name == "Lishogi" else 1)
            cells = " ".join(f"{c:>8,}" for c in counts)
            replay_cells = " ".join(f"{p:>8,}" for p in passed)
            print(f"  {code} {stratum:8} {cells} | game {with_game:>8,} | replay {replay_cells or '     n/a'} | "
                  f"{'= paper' if match else 'DIFFERS from paper ' + str(paper)}")
        extra = collections.Counter(s for (s, _), (o, _) in self.draws.items()
                                    if s not in STRATA[self.name] and o == "certified")
        for stratum, n in sorted(extra.items()):
            print(f"  (not in the paper: {stratum}, {n:,} certified draws; their games are archived too)")
        return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--data", type=Path, default=REPO / "out/proof-games")
    parser.add_argument("--lishogi-replay", type=Path, default=None)
    parser.add_argument("--lishogi-midstep", type=Path, default=REPO / "out/runs/lishogi-midstep/results.jsonl")
    parser.add_argument("--jcsa-replay", type=Path, default=REPO / "out/runs/jcsa-replay.jsonl")
    parser.add_argument("--skip-hashes", action="store_true", help="do not recompute file SHA-256 values")
    parser.add_argument("--require-replay", action="store_true")
    args = parser.parse_args()
    data = args.data
    lishogi_replay = args.lishogi_replay or data / f"{STEM}_native_replay.jsonl"

    manifest = json.loads((data / "manifest.json").read_text())
    if not args.skip_hashes:
        for entry in manifest["files"]:
            if sha256(data / entry["name"]) != entry["sha256"]:
                sys.exit(f"checksum mismatch: {entry['name']}")
        print(f"{len(manifest['files'])} archive files match manifest.json")

    lishogi = Model("Lishogi")
    for row in rows(data / f"{STEM}.jsonl"):
        result = row["result"]
        outcome = "certified" if result.get("ok") else "nonmember" if result.get("unreachable") else "unresolved"
        lishogi.draw((row["stratum"], row["seed"]), outcome, (row["sfen"], row.get("flag"), result.get("plies")))
    for row in rows(data / f"{STEM}_certs.jsonl.gz"):
        lishogi.game((row["stratum"], row["seed"]), (row["sfen"], row["flag"], len(row["moves"])))
    if lishogi_replay.exists():
        lishogi.replay("v0.2.1 lishogi", lishogi_replay, lambda r: (r["stratum"], r["seed"]), lambda r: r.get("lishogi"))
    if args.lishogi_midstep.exists():
        lishogi.replay("corrected rule", args.lishogi_midstep, lambda r: (r["stratum"], r["seed"]), lambda r: r["ok"])

    jcsa = Model("JCSA")
    outcomes = {"certified": "certified", "unreachable": "nonmember", "unresolved": "unresolved"}
    for stratum in STRATA["JCSA"]:
        for row in rows(data / f"jcsa-ledger-{stratum}.jsonl.gz"):
            jcsa.draw((row["stratum"], row["seed"]), outcomes[row["outcome"]], (row["sfen"], row.get("flag")))
        for row in rows(data / f"jcsa-games-{stratum}.jsonl.gz"):
            jcsa.game((row["stratum"], row["draw_id"]), (row["sfen"], row.get("flag")))
    if args.jcsa_replay.exists():
        jcsa.replay("native audit", args.jcsa_replay, lambda r: (r["stratum"], r["draw_id"]), lambda r: r["ok"])

    ok = True
    for model in (lishogi, jcsa):
        ok &= model.table(args.require_replay)
        dup = sum(1 for n in model.games.values() if n > 1)
        if dup:
            model.problems.append(f"{model.name}: {dup} draws with more than one game")
        for problem in model.problems[:20]:
            print("  PROBLEM", problem)
        ok &= not model.problems
    totals = {name: tuple(sum(v[i] for v in table.values()) for i in range(4)) for name, table in PAPER.items()}
    print(f"\nPaper totals (draws, certified, nonmembers, unresolved): {totals}")
    print("RESULT:", "all checks passed" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
