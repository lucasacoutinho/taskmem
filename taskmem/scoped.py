"""Build and invoke the executable scoped-memory definitions shipped with TaskMem."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess


from . import native_build


SOURCE = Path(__file__).with_name("lean")
INPUTS = ("lean-toolchain", "lakefile.toml", "CausalMemory/ScopedProfile.lean",
          "CausalMemory/ScopedInterpretation.lean", "CausalMemory/RecallSelection.lean",
          "CausalMemory/TaskStatus.lean", "ProfileBridge.lean")


def latest_check(candidates):
    binary = executable()
    if not binary.is_file():
        raise ValueError("Checked task status requires the profile engine. Run taskmem build-profile.")
    result = subprocess.run([str(binary), "latest-check"], input=json.dumps(candidates),
                            capture_output=True, text=True, check=True, timeout=5)
    return json.loads(result.stdout)


def executable() -> Path:
    return native_build.cache_path(SOURCE, INPUTS, "profile")


def build_profile() -> Path:
    return native_build.build_project(SOURCE, INPUTS, "profile", executable())


def select_recall(misses: dict[str, int]) -> tuple[str, str]:
    modes = ("hybrid", "lexical", "metric")
    binary = executable()
    if not binary.is_file():
        return min(modes, key=misses.__getitem__), "python"
    result = subprocess.run([str(binary), "select-recall", *(str(misses[mode]) for mode in modes)],
                            capture_output=True, text=True, check=True, timeout=5)
    selected = result.stdout.strip()
    if selected not in modes:
        raise ValueError("Unexpected recall mode from the Lean engine")
    return selected, "lean"


def evaluate(request: dict) -> dict:
    binary = executable()
    if not binary.is_file():
        raise ValueError("Scoped memory requires the profile engine. Run taskmem build-profile once.")
    message = {"known": [], "change": None, "direct": False, "text": None, "pending": None,
               "styles": [], "checks": [], **request}
    try:
        result = subprocess.run([str(binary)], input=json.dumps(message, ensure_ascii=False) + "\n",
                                capture_output=True, encoding="utf-8", timeout=30)
    except subprocess.TimeoutExpired as exc:
        raise OSError("The profile engine timed out") from exc
    if result.returncode:
        raise ValueError("The Lean engine rejected the profile request or stored journal")
    return json.loads(result.stdout)
