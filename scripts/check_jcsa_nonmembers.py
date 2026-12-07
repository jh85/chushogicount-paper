#!/usr/bin/env python3
"""Recheck every JCSA nonmember claim with the production run's own frozen code.

The November JCSA run (jcsa-otb-20261118) classified 9,248 full-sample draws and 62,893
screen draws as nonmembers. This script reruns, for each claim, the run's independent
checker from frozen/jcsa-otb-20261118/src (a verbatim subset of the run's source; every
file's SHA-256 is listed in the release's freeze.json):

  first pass (9,174)  regenerate the target from its seed id with the run's sampler, then
                      jcsa.post_validation.check_nonmember: I10, duplicate flag state, or an
                      exhaustive one-ply, two-ply or flag-predecessor mate refutation. The
                      reason, node count and transcript SHA-256 must equal the run's audit
                      (first-pass-audits.jsonl.gz in the release evidence).
  screen (62,893)     the same for each screen exclusion; expected values from the run's
                      screen outcome rows (Zenodo jcsa-screen-exclusions.jsonl.gz).
  second pass (74)    jcsa.replay_two_ply.replay on each archived two-ply refutation
                      (refutations.zip in the release evidence); the regenerated checks must
                      have the run's SHA-256.

It first checks the frozen sources against freeze.json, reports whether the binaries built
by `make jcsa-frozen` are byte-identical to the run's, and cross-checks the claim files
against the release evidence (ledgers, audits, screen blocks). Results are appended to
out/runs/jcsa-nonmembers/results.jsonl, so an interrupted run resumes.

Usage: make jcsa-frozen && python3 scripts/check_jcsa_nonmembers.py [--workers 8]
       [--part first,screen,second] [--sample-mod M --sample-rem R]
Exits non-zero unless every selected claim was rechecked successfully.
"""
import argparse
import gzip
import hashlib
import io
import json
import os
import shutil
import sys
import tempfile
import time
import zipfile
from collections import Counter
from multiprocessing import Pool
from pathlib import Path
from urllib.request import urlopen

REPO = Path(__file__).resolve().parents[1]
FROZEN = REPO / "frozen/jcsa-otb-20261118"
ENGINE_ROOT = REPO / "out/jcsa-frozen"           # make jcsa-frozen: frozen/bin/{chushogi-gen,chu-plan,jcsa-native-audit}
TAG = "jcsa-otb-20261122"
ARCHIVE = f"{TAG}-evidence.zip"
ARCHIVE_URL = f"https://github.com/jh85/chushogicount-paper/releases/download/{TAG}/{ARCHIVE}"
ARCHIVE_SHA256 = "b3dc4b35b67676503e4a9c3c8584f26829b2c9bb7ea750e5d6ee6f5913702b77"
CLAIMS = {"screen": "jcsa-screen-exclusions.jsonl.gz", "first": "jcsa-first-pass-nonmembers.jsonl.gz"}
BINARIES = ("chushogi-gen", "chu-plan", "jcsa-native-audit")
PAPER_NONMEMBERS = {"nonterm": 5096, "flagsj": 4127, "term": 25}
PAPER_SCREEN = {"I10": 4716, "complete one-ply mate refutation": 58177}
SCREEN_DOMAINS = ("JCSA-OTB-20261118-screen-A", "JCSA-OTB-20261118-screen-B")
# No module of the public src/ tree may be imported here: the frozen packages have the same names.


def require(condition, message):
    if not condition:
        sys.exit(f"FAIL: {message}")


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def gz_rows(data):
    with gzip.open(io.BytesIO(data) if isinstance(data, bytes) else data, "rt") as stream:
        return [json.loads(line) for line in stream]


def evidence(path):
    if path is None:
        path = REPO / "out" / TAG / ARCHIVE
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            print(f"Downloading {ARCHIVE}", file=sys.stderr)
            with urlopen(ARCHIVE_URL, timeout=120) as response, path.open("wb") as output:
                shutil.copyfileobj(response, output)
    require(sha256(path) == ARCHIVE_SHA256, f"{path}: release evidence checksum mismatch")
    return zipfile.ZipFile(path)


def check_sources(freeze):
    files = [p for p in (FROZEN / "src").rglob("*") if p.is_file() and "__pycache__" not in p.parts]
    for p in files:
        key = "frozen/src/" + p.relative_to(FROZEN / "src").as_posix()
        require(freeze.get(key) == sha256(p), f"{key}: differs from the run's freeze.json")
    print(f"Frozen source: {len(files)} files, each byte-identical to the run's freeze.json entry "
          f"({sum(k.startswith('frozen/src/') for k in freeze)} source files were frozen)")
    identical = []
    for name in BINARIES:
        p = ENGINE_ROOT / "frozen/bin" / name
        require(p.is_file(), f"{p} missing; run `make jcsa-frozen` first")
        identical.append(sha256(p) == freeze[f"frozen/bin/{name}"])
    print(f"Binaries: {', '.join(f'{n} ' + ('identical to the run' if same else 'rebuilt (bytes differ from the run)') for n, same in zip(BINARIES, identical))}")
    return all(identical)


def load(zf, data_dir):
    ledgers = {s: gz_rows(zf.read(f"{s}.jsonl.gz")) for s in PAPER_NONMEMBERS}
    ledger = {r["seed"]: r for rows in ledgers.values() for r in rows}
    audits = {r["seed"]: r for r in gz_rows(zf.read("first-pass-audits.jsonl.gz")) if r["outcome"] == "unreachable"}
    claims = {}
    manifest = data_dir / "manifest.json"
    entries = {f["name"]: f for f in json.loads(manifest.read_text())["files"]} if manifest.exists() else {}
    for part, name in CLAIMS.items():
        p = data_dir / name
        require(p.exists(), f"{p} missing; download the Zenodo record into {data_dir}")
        if name in entries:
            require(sha256(p) == entries[name]["sha256"], f"{name}: SHA-256 differs from manifest.json")
        claims[part] = gz_rows(p)

    # First-pass claims equal the run's audited nonmembers and the published ledger.
    first = claims["first"]
    require(len(first) == len({r["seed"] for r in first}) == len(audits), "first-pass claims differ from the audits")
    for r in first:
        a, l = audits.get(r["seed"]), ledger.get(r["seed"])
        require(a is not None and a["details"]["reason"] == r["reason"] and a["audit_status"] == "verified",
                f"{r['seed']}: claim differs from first-pass-audits")
        require(l is not None and l["outcome"] == "unreachable" and l["sfen"] == r["sfen"] and l.get("flag") == r.get("flag"),
                f"{r['seed']}: claim differs from the ledger")

    # Second-pass refutations: the archive's records equal the ledger's proof hashes.
    refutations = zipfile.ZipFile(io.BytesIO(zf.read("refutations.zip")))
    second = {}
    for name in refutations.namelist():
        if name.endswith("/record.json"):
            rec = json.loads(refutations.read(name))
            l = ledger.get(rec["seed"])
            require(l is not None and l["outcome"] == "unreachable" and l.get("source") == "complete_predecessor_audit"
                    and l["proof"]["proof_sha256"] == rec["proof_sha256"] and l["sfen"] == rec["sfen"],
                    f"{rec['seed']}: refutation differs from the ledger")
            second[rec["seed"]] = rec
    nonmembers = Counter(r["stratum"] for r in ledger.values() if r["outcome"] == "unreachable")
    require(dict(nonmembers) == PAPER_NONMEMBERS, f"ledger nonmembers {dict(nonmembers)} != paper {PAPER_NONMEMBERS}")
    require({r["seed"] for r in ledger.values() if r["outcome"] == "unreachable"} == {r["seed"] for r in first} | set(second),
            "ledger nonmembers are not exactly the first-pass claims plus the second-pass refutations")

    # Screen claims equal the excluded indices of the published screen blocks.
    expected = Counter()
    for b in gz_rows(zf.read("screen-blocks.jsonl.gz")):
        for reason, indices in b["indices_by_reason"].items():
            for i in indices:
                expected[f"{len(b['domain'])}-{b['domain']}-nonterm-{i}", reason] += 1
    got = Counter((r["seed"], r["reason"]) for r in claims["screen"])
    require(got == expected, "screen claims differ from screen-blocks.jsonl.gz")
    require(dict(Counter(r["reason"] for r in claims["screen"])) == PAPER_SCREEN, "screen exclusion counts differ from the paper")
    print(f"Claims: {len(first):,} first-pass + {len(second)} second-pass = {sum(nonmembers.values()):,} full-sample "
          f"nonmembers ({', '.join(f'{s} {n:,}' for s, n in nonmembers.items())}); {len(claims['screen']):,} screen exclusions; "
          "all equal the release evidence")
    return first, second, refutations, claims["screen"], audits


# ---- worker side (frozen packages only) ----
_W = {}


def init(work):
    sys.path.insert(0, str(FROZEN / "src"))
    from jcsa import post_validation as post, full_pilot as fp
    from jcsa.native_audit import NativeAudit
    out = Path(tempfile.mkdtemp(prefix="worker-", dir=work))
    post.init(str(ENGINE_ROOT), str(out))
    fp.init()                       # the run's samplers (and engines)
    _W.update(out=out, reference=NativeAudit())


def target_matches(part, rec):
    from jcsa import full_pilot as fp
    from count.sampler import to_sfen
    import random
    if part == "screen":
        board = fp._ctx["nonterm"].sample(random.Random(rec["seed"]))[0]     # as jcsa/screen_blocks.py
        return to_sfen(board) == rec["sfen"]
    t = fp.sample(rec["stratum"], rec["seed"])
    return t["sfen"] == rec["sfen"] and t["flag"] == rec.get("flag")


def work(job):
    part, rec, expected = job
    from jcsa import post_validation as post, develop
    start = time.monotonic()
    out = dict(part=part, seed=rec["seed"], stratum=rec["stratum"], reason=rec.get("reason"), ok=False)
    try:
        if part == "second":
            from jcsa import full_pilot as fp, replay_two_ply
            d = Path(tempfile.mkdtemp(dir=_W["out"]))
            proof = d / "nodes.jsonl.gz"
            proof.write_bytes(expected["nodes"])
            result = replay_two_ply.replay(rec, fp._ctx["cp"], fp._ctx["mate"], d / "replay", 1e9, fp._ctx["native"], proof, None)
            out.update(nodes=[result["n_p"], result["n_q"]], checks_sha256=result.get("checks_sha256"),
                       ok=result["verified"] and result.get("checks_sha256") == expected["checks_sha256"],
                       detail=result["reason"])
            shutil.rmtree(d)
        else:
            if not target_matches(part, rec):
                out["detail"] = "target does not regenerate from its seed id"
            else:
                check = post.check_nonmember(dict(rec), _W["reference"])
                out.update(nodes=check["nodes"], proof_sha256=check["proof_sha256"],
                           ok=(check["ok"] and check["reason"] == expected["reason"] and check["nodes"] == expected["nodes"]
                               and check["proof_sha256"] == expected["proof_sha256"]))
                out["detail"] = "reason, nodes and transcript equal the run's" if out["ok"] else f"expected {expected}"
                (_W["out"] / f"negative-{rec['stratum']}-{rec['seed']}.jsonl").unlink()
    except Exception as error:      # a failed check is a result, not a crash
        out["detail"] = f"{type(error).__name__}: {error}"
        try:
            develop.reset()
        except Exception:
            pass
    out["seconds"] = round(time.monotonic() - start, 3)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--data", type=Path, default=REPO / "out/proof-games", help="Zenodo files (v1.1 or later)")
    ap.add_argument("--archive", type=Path, help="local copy of the release evidence ZIP")
    ap.add_argument("--out", type=Path, default=REPO / "out/runs/jcsa-nonmembers")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--part", default="first,screen,second")
    ap.add_argument("--sample-mod", type=int, default=1, help="check only claims whose seed id hashes to --sample-rem mod M")
    ap.add_argument("--sample-rem", type=int, default=0)
    ap.add_argument("--require-identical-binaries", action="store_true")
    a = ap.parse_args()
    parts = set(a.part.split(","))
    require(parts <= {"first", "screen", "second"}, "--part takes first, screen and second")

    zf = evidence(a.archive)
    freeze = json.loads(zf.read("freeze.json"))["sha256"]
    identical = check_sources(freeze)
    require(identical or not a.require_identical_binaries, "binaries differ from the run's")
    first, second, refutations, screen, audits = load(zf, a.data)

    def chosen(seed):
        return a.sample_mod == 1 or int(sha256_bytes(seed.encode()), 16) % a.sample_mod == a.sample_rem

    jobs = []
    if "second" in parts:
        for seed, rec in second.items():
            if chosen(seed):
                replay = json.loads(refutations.read(f"{seed}/replay.json"))
                jobs.append(("second", rec, dict(nodes=refutations.read(f"{seed}/{rec['proof_file']}"),
                                                 checks_sha256=replay["checks_sha256"])))
    if "first" in parts:
        for r in first:
            if chosen(r["seed"]):
                d = audits[r["seed"]]["details"]
                jobs.append(("first", r, dict(reason=d["reason"], nodes=d["nodes"], proof_sha256=d["proof_sha256"])))
    if "screen" in parts:
        for r in screen:
            if chosen(r["seed"]):
                c = r["check"]
                jobs.append(("screen", r, dict(reason=r["reason"], nodes=c["nodes"], proof_sha256=c["proof_sha256"])))

    a.out.mkdir(parents=True, exist_ok=True)
    results_path = a.out / "results.jsonl"
    done = {}
    if results_path.exists():
        for line in results_path.open():
            r = json.loads(line)
            done[r["part"], r["seed"]] = r
    todo = [j for j in jobs if not done.get((j[0], j[1]["seed"]), {}).get("ok")]
    print(f"Checking {len(todo):,} of {len(jobs):,} selected claims ({len(jobs) - len(todo):,} already passed) "
          f"with {a.workers} workers", flush=True)
    work_dir = Path(tempfile.mkdtemp(prefix="work-", dir=a.out))
    started, count = time.monotonic(), 0
    with results_path.open("a") as output, Pool(a.workers, initializer=init, initargs=(work_dir,)) as pool:
        for r in pool.imap_unordered(work, todo, chunksize=1):
            output.write(json.dumps(r) + "\n")
            output.flush()
            done[r["part"], r["seed"]] = r
            count += 1
            if not r["ok"]:
                print(f"  FAILED {r['part']} {r['seed']}: {r['detail']}", flush=True)
            if count % 2000 == 0:
                print(f"  {count:,}/{len(todo):,} in {time.monotonic() - started:,.0f} s", flush=True)
    shutil.rmtree(work_dir, ignore_errors=True)

    selected = [done.get((j[0], j[1]["seed"])) for j in jobs]
    summary = {}
    for part in ("first", "second", "screen"):
        rows = [(j, r) for j, r in zip(jobs, selected) if j[0] == part]
        if rows:
            summary[part] = dict(claims=len(rows), passed=sum(bool(r and r["ok"]) for _, r in rows),
                                 by_reason=dict(Counter(f"{j[1]['stratum']} | {j[1].get('reason')}" for j, r in rows if r and r["ok"])))
    summary.update(binaries_identical_to_run=identical, sample_mod=a.sample_mod, sample_rem=a.sample_rem,
                   checker_cpu_seconds=round(sum(r["seconds"] for r in selected if r), 1))
    (a.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    passed = all(r and r["ok"] for r in selected)
    print("RESULT: " + ("every selected nonmember claim rechecked with the run's frozen code" if passed
                        else "some claims failed or are missing; see results.jsonl"))
    sys.exit(0 if passed else 1)


if __name__ == "__main__":
    main()
