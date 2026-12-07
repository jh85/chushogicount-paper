# Frozen code of the November JCSA production run (subset)

This folder holds the code that the November JCSA production run (`jcsa-otb-20261118`)
used to classify and audit its draws, limited to the files needed to recheck its nonmember
claims. Every file under `src/` is a byte-identical copy of a file the run froze before it
started. `freeze.json` is the run's own manifest: it lists the SHA-256 of all 125 frozen
source files and the four frozen binaries. The same `freeze.json` is a member of the release
evidence ZIP `jcsa-otb-20261122-evidence.zip`, whose SHA-256 is pinned in
`scripts/verify_jcsa.py`.

- Run: research commit `788353a814b3da4b6e5a068a1bda939d838092b7` (private repository),
  reference engine v0.2.1 (`1a941d5a7460bdc01de253eb3e5b80a598d1eb1a`), CPython 3.14.4.
- Do not edit these files. `scripts/check_jcsa_nonmembers.py` refuses to run if any file
  differs from its `freeze.json` entry.

## Contents

41 of the 125 frozen source files:

- the 24 Python modules that the recheck loads, found by running every check path (the
  sampler for each stratum, each kind of nonmember proof and a second-pass replay) and
  recording the loaded modules;
- the C++ sources and Makefiles of the run's planner `chu-plan` (`src/plan/cpp`, 15 files)
  and reference checker `jcsa-native-audit` (`src/jcsa/native_audit`, 2 files).

The run's construction strategies, staging and development tools are not included; the
recheck does not use them.

## Why a separate folder

The run used newer versions of modules that also exist in the repository's `src/`
(for example `jcsa/mate_ending.py`, `plan/cplanner.py` and six planner C++ files), and
modules that `src/` does not have (`jcsa/post_validation.py`, `jcsa/flag_predecessors.py`,
`jcsa/full_pilot.py` and others). Of the 41 files, 8 are new to the repository, 18 differ
from the file of the same name in `src/`, and 15 are identical. Keeping the run's code
here leaves every published tool in `src/` and `scripts/` unchanged, and lets anyone check
that this is the code that ran.

## Build and use

```sh
make jcsa-frozen                              # builds out/jcsa-frozen/frozen/bin/{chushogi-gen,chu-plan,jcsa-native-audit}
python3 scripts/check_jcsa_nonmembers.py      # needs the Zenodo files in out/proof-games/
```

The run's C++ sources include the engine through the relative path `../../../chushogi/src`,
so `make jcsa-frozen` builds them in a copy under `out/jcsa-frozen` whose `chushogi` entry
points at the pinned engine `out/engine`. With GCC 15.2 on x86_64 Linux all three binaries
are byte-identical to the run's. Other compilers may produce different bytes; the checker
reports this, and `--require-identical-binaries` makes it an error.
