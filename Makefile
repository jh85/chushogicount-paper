ENGINE_REV := 1a941d5a7460bdc01de253eb3e5b80a598d1eb1a
ENGINE_DIR := out/engine
PYTHON ?= python3

all: engine planner variants fixtures

# The public tag is checked against its immutable commit before compilation.
setup:
	mkdir -p out
	@if ! test -d $(ENGINE_DIR); then GIT_TERMINAL_PROMPT=0 git -c credential.helper= clone --depth 1 --branch v0.2.1 https://github.com/jh85/chushogi.git $(ENGINE_DIR); fi
	@test "$$(git -C $(ENGINE_DIR) rev-parse HEAD)" = "$(ENGINE_REV)" || { echo 'Engine revision mismatch; preserve local work and use the pinned v0.2.1 revision.'; exit 1; }

engine: setup
	$(MAKE) -C $(ENGINE_DIR)
planner: engine
	$(MAKE) -C src/plan/cpp
variants:
	$(MAKE) -C src/variant/cpp
fixtures: engine
	$(PYTHON) tests/jcsa_cases/build.py

test: all
	$(PYTHON) tests/test_count.py
	$(PYTHON) tests/test_mobility.py
	$(PYTHON) tests/test_sampler.py
	$(PYTHON) tests/test_jcsa.py
	$(PYTHON) tests/test_cmate.py --boards 4 --flagged 0 --games 0 --cand 0 --procs 1
	$(PYTHON) tests/test_variant_cpp.py --n 30 --depth 2

.PHONY: all setup engine planner variants fixtures test

# Optional replay of the November JCSA proof games using the historical engine.
.PHONY: jcsa-audit-engine
jcsa-audit-engine: setup
	$(MAKE) -C src/jcsa/native_audit

# Verify the amended lishogi rule alongside the v0.2.1 sampling fixtures.
CORRECTED_REV := ea6f874e5cad3ba8ccaf08bd2268a0f4e5a5481d
CORRECTED_DIR := out/engine-midstep
.PHONY: corrected-engine test-sakishishi
corrected-engine: setup
	@if ! test -d "$(CORRECTED_DIR)"; then \
		git -C "$(ENGINE_DIR)" fetch --depth 1 origin "$(CORRECTED_REV)" && \
		git -C "$(ENGINE_DIR)" worktree add --detach "$(abspath $(CORRECTED_DIR))" "$(CORRECTED_REV)"; \
	fi
	@test "$$(git -C "$(CORRECTED_DIR)" rev-parse HEAD)" = "$(CORRECTED_REV)"

test-sakishishi: corrected-engine
	$(MAKE) -C "$(CORRECTED_DIR)" chushogi-gen
	CHU_ENGINE="$(abspath $(CORRECTED_DIR))/chushogi-gen" $(PYTHON) tests/jcsa_cases/build.py --corrected-lishogi
	CHU_ENGINE="$(abspath $(CORRECTED_DIR))/chushogi-gen" $(PYTHON) tests/test_jcsa.py --cases out/fixtures/jcsa-midstep/cases.json

# Optional replay of the archived lishogi proof games (docs/proof-games.md). The checker
# applies every move, tests each reply to an active flag under the corrected rule, and
# compares the final board, side to move, flag and status with the target.
.PHONY: lishogi-midstep-check
lishogi-midstep-check: corrected-engine
	$(MAKE) -C src/jcsa/lishogi_midstep

# Recheck of the JCSA nonmember claims with the production run's frozen code
# (scripts/check_jcsa_nonmembers.py). The run's C++ sources include the engine through the
# relative path ../../../chushogi/src, so they are built in a copy under out/jcsa-frozen
# whose chushogi entry points at the pinned engine. With the run's compiler (GCC 15.2,
# x86_64 Linux) the binaries are byte-identical to the run's.
JCSA_FROZEN := frozen/jcsa-otb-20261118
JCSA_FROZEN_OUT := out/jcsa-frozen
.PHONY: jcsa-frozen
jcsa-frozen: engine
	mkdir -p $(JCSA_FROZEN_OUT)/src/plan $(JCSA_FROZEN_OUT)/src/jcsa $(JCSA_FROZEN_OUT)/frozen/bin
	cp -Rp $(JCSA_FROZEN)/src/plan/cpp $(JCSA_FROZEN_OUT)/src/plan/
	cp -Rp $(JCSA_FROZEN)/src/jcsa/native_audit $(JCSA_FROZEN_OUT)/src/jcsa/
	ln -sfn ../engine $(JCSA_FROZEN_OUT)/chushogi
	$(MAKE) -C $(JCSA_FROZEN_OUT)/src/plan/cpp
	$(MAKE) -C $(JCSA_FROZEN_OUT)/src/jcsa/native_audit
	cp $(ENGINE_DIR)/chushogi-gen $(JCSA_FROZEN_OUT)/src/plan/cpp/chu-plan $(JCSA_FROZEN_OUT)/.engines/jcsa-native-audit $(JCSA_FROZEN_OUT)/frozen/bin/
