# Proof games and per-draw records

The proof games behind the certified-reachable column of the paper's reachability table,
and the per-draw records behind the other columns, are archived on Zenodo:
**version 1.1, DOI [10.5281/zenodo.24911926](https://doi.org/10.5281/zenodo.24911926)** (3.85 GB, 14 files).
Version 1.1 adds the JCSA nonmember claims to version 1.0
([10.5281/zenodo.24865799](https://doi.org/10.5281/zenodo.24865799)) and leaves its other
data files unchanged. The record's `manifest.json` lists each file's size, SHA-256, format,
provenance and software pins; `SHA256SUMS` repeats the hashes.

| Files | Contents |
|---|---|
| `estimate_seed192_400000_40000_24000_40000j_certs.jsonl.gz` (2.07 GB) | Lishogi: one proof game per certified draw (503,180, including 39,922 from a flag stratum the paper does not use) |
| `estimate_seed192_400000_40000_24000_40000j.jsonl`, `.log` | Lishogi: record of all 504,000 draws (seed, position, outcome, ply count) and run log |
| `jcsa-games-{nonterm,flagsj,term}.jsonl.gz` (1.55 GB) | JCSA: one proof game per certified draw (374,643) |
| `jcsa-ledger-{nonterm,flagsj,term}.jsonl.gz` | JCSA: final classification of every draw (identical to the files in the `jcsa-otb-20261122` evidence ZIP) |
| `jcsa-first-pass-nonmembers.jsonl.gz`, `jcsa-screen-exclusions.jsonl.gz` | JCSA: the run's rows for its 9,174 first-pass nonmembers and 62,893 screen exclusions (version 1.1) |

Strata: S1 = `nonterm`, S2 = `flags` (Lishogi) or `flagsj` (JCSA), S3 = `term`.

**Provenance.** The JCSA games are the original games of the production run: first-pass
games as recorded in each block and the 512 second-pass certificates (already in the
evidence ZIP). The Lishogi run recorded each draw's outcome and ply count but not its moves.
Its games were regenerated after the run (October 21–22, 2026) by rerunning the registered
pipeline (`src/jcsa/regen_certs.py`) on every certified seed with the run's settings; each
regenerated record equals the run's record in every field except running time. These
regenerated games are the ones verified for the paper.

## Reproduce the table

Download every file of the record into `out/proof-games/`, then:

```sh
make                                          # engine v0.2.1 and planner
make jcsa-audit-engine lishogi-midstep-check  # the two replay checkers
cd out/proof-games && sha256sum -c SHA256SUMS && cd ../..

# Lishogi: every move legal under engine v0.2.1 and the target board reached
python3 src/jcsa/replay_native.py out/proof-games/estimate_seed192_400000_40000_24000_40000j_certs.jsonl.gz --procs 8
# Lishogi: replies to active flags under the corrected rule (engine ea6f874),
# final board, side to move, flag and status
python3 scripts/lishogi_midstep.py
# JCSA: legality, earlier endings, repetition, final board, side to move, flag and
# terminal status with the native reference checker
python3 scripts/replay_games.py --workers 8

python3 scripts/count_certified.py --require-replay
```

`count_certified.py` checks the archive hashes, matches every certified draw to exactly one
game with the same position and flag, reads the three replay outputs, and prints draws,
certified reachable, proven nonmembers and unresolved per rule model and stratum with the
number of certified draws whose game passed each replay. It exits non-zero unless all
counts equal the published table and every certified draw passed every replay. Without
`--require-replay` it reports whatever replay output exists, so the counts can be checked
against the records in about two minutes before any replay.

Measured on a 32-core x86_64 Linux machine: the Lishogi v0.2.1 replay took 2.3 h on 14
workers, the corrected-rule check 1.5 min, and the JCSA replay 3.1 h on 16 workers.
`replay_games.py --sample-mod M --sample-rem R` replays a deterministic subset, chosen by the
SHA-256 of each draw id.

The records keep each draw's seed next to its position. A Lishogi S1 or S3 target is
`Sampler.sample(random.Random(seed))` with the samplers built in `src/plan/estimate.py`
(`_init`, `_work`).

## Lishogi interval inputs

`python3 scripts/check_lishogi_inputs.py` checks every input of the Lishogi interval in
`src/plan/allcp_bracket.py`: the two fixed-seed survey logs in
[`data/lishogi-surveys/`](../data/lishogi-surveys/README.md), the sample counts in the
Zenodo draw records, and I10 for every proven nonmember and every certified draw. It then
reproduces the interval [1.97511, 1.97669] × 10¹⁶⁴ (Black to move). It takes under a minute.

## JCSA nonmember claims

`python3 scripts/check_jcsa_nonmembers.py` rechecks every JCSA nonmember claim with the
production run's own code, kept verbatim in
[`frozen/jcsa-otb-20261118/`](../frozen/jcsa-otb-20261118/README.md):

- the 9,174 first-pass nonmembers of the full sample: I10, duplicate flag states, and
  exhaustive one-ply, two-ply and flag-predecessor mate refutations;
- the 74 second-pass two-ply refutations in the evidence ZIP's `refutations.zip`;
- the 62,893 exclusions of the four million screen draws: I10 and one-ply refutations.

For each first-pass and screen claim it regenerates the target from its seed id with the
run's sampler, reruns the run's independent checker (`jcsa/post_validation.py`,
`check_nonmember`), and requires the run's reason, node count and transcript SHA-256 from
the evidence ZIP's `first-pass-audits.jsonl.gz` or the screen row. Each second-pass
refutation is regenerated node by node and every mate test repeated
(`jcsa/replay_two_ply.py`). Before checking, it verifies the frozen files against the run's
`freeze.json` and cross-checks the claim files against the release ledgers, audits and
screen blocks. A claim whose proof does not hold, or whose transcript differs, is reported
as failed and the script exits non-zero.

```sh
make jcsa-frozen
python3 scripts/check_jcsa_nonmembers.py --workers 8
```

On the same 32-core machine all 72,141 claims passed in 4.3 h on 20 workers (87 CPU hours;
the 74 second-pass replays take 47 of them, the longest 1.6 h), so expect about 11 h on 8.
`--part first,second,screen` selects claim types and `--sample-mod M --sample-rem R` a
deterministic subset. Results go to `out/runs/jcsa-nonmembers/`; an interrupted run resumes.

The soundness of a mate refutation rests on the completeness of the predecessor generators
(`legal_predecessors` in `jcsa/mate_ending.py`, `legal_flag_predecessors` in
`jcsa/flag_predecessors.py`): every legal last move must be generated. The recheck repeats
the run's computation; it does not prove that completeness.
