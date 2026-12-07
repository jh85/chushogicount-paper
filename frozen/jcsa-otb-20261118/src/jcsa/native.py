"""Wrapper for the native JCSA-capable engine (jh85/chushogi branch jcsa-rule-mode,
clone in .engines/chushogi-jcsa): the pinned engine's protocol plus `rules <lishogi|jcsa>`."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from plan.engine import Engine                                    # noqa: E402

NATIVE = os.environ.get("CHU_ENGINE_JCSA", str(Path(__file__).resolve().parent.parent.parent / ".engines" / "chushogi-jcsa" / "chushogi-gen"))


class NativeEngine(Engine):
    def __init__(self, rules="lishogi", path=None):
        if path is None:
            path = os.environ.get("CHU_ENGINE_JCSA", NATIVE)
        super().__init__(path)
        self.rules(rules)

    def rules(self, mode):
        out = self.ask(f"rules {mode}")
        assert out == "ok", f"rules {mode}: {out}"
        self.mode = mode
