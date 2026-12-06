#!/usr/bin/env python3
"""Check every input of the Lishogi interval against the published logs and records.

src/plan/allcp_bracket.py evaluates the paper's Lishogi interval from fixed integers. This
script derives the same integers from published files and recomputes the interval:

  1. data/lishogi-surveys/: the I10 survey (lanes.py, seed 173) and the static flag survey
     (flags.py --jcsa, seed 171) give I10, N_I10, N_K, K_JCSA_1 and plan.estimate.FLAG_COUNTS.
  2. The Zenodo draw records (doi:10.5281/zenodo.24865799) give the counts Q1, P2 and P3.
  3. Every proven nonmember in the records is rechecked with plan.lanes.lane_ok: it must
     violate I10. Every certified draw is rechecked too: it must satisfy I10.
  4. allcp_bracket.py is run and its Lishogi interval compared with the paper.

Usage: python3 scripts/check_lishogi_inputs.py [--data out/proof-games] [--surveys data/lishogi-surveys]
Exits non-zero on the first mismatch.
"""
import argparse
import ast
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))
from count.sfen import parse                                    # noqa: E402
from plan.allcp_bracket import I10, N_I10, N_K, K_JCSA_1, Q1, P2, P3   # noqa: E402
from plan.estimate import FLAG_COUNTS                           # noqa: E402
from plan.lanes import lane_ok                                  # noqa: E402

RECORDS = "estimate_seed192_400000_40000_24000_40000j.jsonl"
LANES = "lanes_1e7_seed173.log"
FLAGS = "flags_jcsa_1e8_seed171.log"
SURVEY_SHA256 = {LANES: "e59989d73c9d0f7275bdad2b369721168cd11686594dc428706b8a2b0694fcb8",
                 FLAGS: "b48fde282b54df1986def69e4b8313947ce2e4bacc8409b32b574afe69915724"}
PAPER_INTERVAL = "[1.97511, 1.97669]"          # Black to move, x 10^164
PAPER_STRATA = ("nonterm", "flags", "term")    # S1, S2, S3; flagsj is not used by the paper


def require(condition, message):
    if not condition:
        sys.exit(f"FAIL: {message}")


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_surveys(directory):
    for name, digest in SURVEY_SHA256.items():
        require(sha256(directory / name) == digest, f"{name}: SHA-256 differs from the published log")
    text = (directory / LANES).read_text()
    found = {}
    for name, stratum in (("non-terminal", "nonterm"), ("terminal", "term")):
        m = re.search(rf"^{name}: (\d+)/(\d+) violate I10", text, re.M)
        require(m, f"{LANES}: no {name} line")
        found[stratum] = (int(m[1]), int(m[2]))
    require(found == {s: (I10[s], N_I10) for s in I10}, f"{LANES}: {found} differs from allcp_bracket I10/N_I10")
    print(f"I10 survey: non-terminal {found['nonterm'][0]:,}/{N_I10:,}, terminal {found['term'][0]:,}/{N_I10:,}"
          " = allcp_bracket.I10")

    text = (directory / FLAGS).read_text()
    m = re.search(r"^boards: (\d+)  \(seed 171\); non-terminal (\d+)$", text, re.M)
    require(m and int(m[1]) == 10 ** 8, f"{FLAGS}: no 10^8-board total for seed 171")
    nonterm = int(m[2])
    m = re.search(r"by \(k_lishogi, k_jcsa\): (\{.*\})$", text, re.M)
    require(m, f"{FLAGS}: no joint table")
    joint = ast.literal_eval(m[1])
    require(sum(joint.values()) == nonterm == N_K, f"{FLAGS}: joint table total {sum(joint.values())} != N_K {N_K}")
    lishogi, jcsa = Counter(), Counter()
    for (kl, kj), n in joint.items():
        lishogi[kl] += n
        jcsa[kj] += n
    require(dict(lishogi) == FLAG_COUNTS, f"{FLAGS}: Lishogi k counts {dict(lishogi)} != estimate.FLAG_COUNTS")
    require(jcsa[1] == K_JCSA_1 and set(jcsa) <= {0, 1}, f"{FLAGS}: JCSA k counts {dict(jcsa)} != K_JCSA_1")
    classes = sum(k * n for k, n in lishogi.items())
    print(f"Static flag survey: {N_K:,} non-terminal boards, Lishogi k counts = estimate.FLAG_COUNTS "
          f"({classes:,} flag classes), JCSA k = 1 on {K_JCSA_1:,} = allcp_bracket.K_JCSA_1")


def classify(line):
    r = json.loads(line)
    res = r["result"]
    outcome = "certified" if res.get("ok") else "unreachable" if res.get("unreachable") else "unresolved"
    i10 = lane_ok(parse(r["sfen"])[0])
    return r["stratum"], outcome, res.get("reason") if outcome == "unreachable" else None, i10


def check_records(directory, workers):
    path = directory / RECORDS
    manifest = directory / "manifest.json"
    if manifest.exists():
        entry = {f["name"]: f for f in json.loads(manifest.read_text())["files"]}[RECORDS]
        require(sha256(path) == entry["sha256"], f"{RECORDS}: SHA-256 differs from manifest.json")
    else:
        print(f"note: {manifest} not found; SHA-256 of {RECORDS} not checked")
    tally, reasons, wrong = Counter(), Counter(), []
    with path.open() as stream, Pool(workers) as pool:
        for stratum, outcome, reason, i10 in pool.imap(classify, stream, chunksize=2000):
            tally[stratum, outcome] += 1
            if outcome == "unreachable":
                reasons[reason] += 1
            if (outcome == "unreachable") == i10 and outcome != "unresolved":
                wrong.append((stratum, outcome, i10))
    require(not wrong, f"I10 recheck disagrees on {len(wrong)} draws, e.g. {wrong[:3]}")
    require(set(reasons) == {"I10: no wall-free entrance"}, f"unexpected nonmember reasons {dict(reasons)}")
    n = {s: sum(v for (t, _), v in tally.items() if t == s) for s in PAPER_STRATA + ("flagsj",)}
    print(f"Draw records: {sum(n.values()):,} draws")
    for s in PAPER_STRATA + ("flagsj",):
        print(f"  {s:8} {n[s]:7,} draws: {tally[s, 'certified']:7,} certified (all satisfy I10), "
              f"{tally[s, 'unreachable']:4} nonmembers (all violate I10), {tally[s, 'unresolved']:4} unresolved"
              + ("   [not used by the paper]" if s == "flagsj" else ""))
    got = dict(Q1=(tally["nonterm", "certified"], n["nonterm"] - tally["nonterm", "unreachable"]),
               P2=(tally["flags", "certified"], n["flags"]),
               P3=(tally["term", "certified"], n["term"]))
    want = dict(Q1=Q1, P2=P2["lishogi"], P3=P3)
    require(got == want, f"record counts {got} != allcp_bracket {want}")
    print(f"  Q1 = {got['Q1']}, P2 = {got['P2']}, P3 = {got['P3']} = allcp_bracket.Q1/P2/P3")


def check_interval():
    out = subprocess.run([sys.executable, str(REPO / "src/plan/allcp_bracket.py")], capture_output=True,
                         text=True, check=True).stdout
    line = next((l for l in out.splitlines() if l.strip().startswith("lishogi |R|:")), "")
    require(PAPER_INTERVAL in line, f"allcp_bracket Lishogi line differs from the paper: {line.strip()!r}")
    print(f"allcp_bracket.py: {line.strip()}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--data", type=Path, default=REPO / "out/proof-games", help="Zenodo files")
    ap.add_argument("--surveys", type=Path, default=REPO / "data/lishogi-surveys")
    ap.add_argument("--workers", type=int, default=8)
    a = ap.parse_args()
    check_surveys(a.surveys)
    check_records(a.data, a.workers)
    check_interval()
    print(f"RESULT: every input of the Lishogi interval checked; interval {PAPER_INTERVAL} x 10^164 reproduced")


if __name__ == "__main__":
    main()
