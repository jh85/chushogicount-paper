# Lishogi survey logs

The two fixed-seed surveys whose integer results enter the paper's Lishogi interval
(`src/plan/allcp_bracket.py`). The logs are byte-identical copies of the original output.

| File | Bytes | SHA-256 | Survey |
|---|---|---|---|
| `lanes_1e7_seed173.log` | 295 | `e59989d73c9d0f7275bdad2b369721168cd11686594dc428706b8a2b0694fcb8` | I10 violations among 10⁷ boards of `C_r` and 10⁷ of `C_nr` |
| `flags_jcsa_1e8_seed171.log` | 5,252 | `b48fde282b54df1986def69e4b8313947ce2e4bacc8409b32b574afe69915724` | Effective flag classes per board under Lishogi and JCSA rules, paired on 10⁸ sampled boards |

Results used by the paper: I10 excluded 11,887 boards in `C_r` and 12,036 in `C_nr`. Of the
10⁸ boards, 98,975,310 have a Black royal; the joint table of `(k_lishogi, k_jcsa)` gives the
Lishogi class counts (`FLAG_COUNTS` in `src/plan/estimate.py`, 2,394,182 classes in all)
and the 1,902,733 boards with one JCSA class.

## Provenance

- Commands (14 worker processes; the result does not depend on the number of processes):
  `python3 src/plan/flags.py --jcsa --n 100000000 --seed 171 --procs 14` and
  `python3 src/plan/lanes.py --n 10000000 --seed 173 --procs 14`.
- Run on 2026-10-17 (flags 10:29–18:05 EDT, lanes 18:08–19:34 EDT) from the private
  research repository at registration commit `65d3560`, with reference engine v0.2.1
  (`1a941d5a7460bdc01de253eb3e5b80a598d1eb1a`). The results were entered into `estimate.py`
  in that repository's commit `1a45946` (2026-10-17 19:35 EDT), before the main run M-F.
  The log files themselves were not under version control.
- The first line of each log was written by `systemd-run`, which ran the job in a
  memory-limited user scope. It is kept so that the SHA-256 values stay valid.
- Engine v0.2.1 predates the Lishogi counter-strike correction (`ea6f874`). The correction
  leaves the Lishogi flag-class counts unchanged; see "Lishogi counter-strike correction"
  in the top-level README.

## Check and rerun

```sh
python3 scripts/check_lishogi_inputs.py      # needs the Zenodo files in out/proof-games/
python3 scripts/experiment.py lanes          # rerun: out/runs/lanes-seed173.log
python3 scripts/experiment.py flags          # rerun: out/runs/flags-seed171.log
```

`check_lishogi_inputs.py` checks both logs against the values in `allcp_bracket.py` and
`estimate.py`, derives the sample counts from the Zenodo draw records, rechecks every
proven nonmember (each must violate I10) and every certified draw (each must satisfy I10)
with `src/plan/lanes.py`, and reruns `allcp_bracket.py` to reproduce the interval
[1.97511, 1.97669] × 10¹⁶⁴. A rerun of a survey should print the same final totals; the
progress lines of `flags.py` may come in a different order.

On 2026-12-05 both surveys were rerun from this repository at commit `377ba42`, with 14
workers on a 32-core x86_64 Linux machine. The I10 survey took 65 minutes; its output
equals `lanes_1e7_seed173.log` byte for byte after the `systemd-run` line. The flag survey
took 4.4 hours; its final totals and joint table equal those of `flags_jcsa_1e8_seed171.log`,
and only the order of its progress lines differs.
