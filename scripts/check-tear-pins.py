#!/usr/bin/env python3
"""Verify every pinned Tear replay token in tear.pins.json replays deterministically twice."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
TOKEN_RE = re.compile(r"^tpbt1_[\w-]+$")


def is_arg(value: Any) -> bool:
    return isinstance(value, str) and value.strip() != "" and not value.startswith("-")


def tear_command() -> list[str]:
    if shutil.which("tear"):
        return ["tear"]
    if shutil.which("npx"):
        return ["npx", "--no-install", "tear"]
    raise RuntimeError("neither `tear` nor `npx` was found on PATH")


def check_pin(pin: Any, base_cmd: list[str]) -> None:
    if not isinstance(pin, dict):
        raise ValueError("expected a pin object")
    target = pin.get("file")
    test_id = pin.get("test")
    token = pin.get("token")
    kind = pin.get("kind")
    bug = pin.get("bug")

    if not is_arg(target):
        raise ValueError("invalid file")
    if test_id is not None and not is_arg(test_id):
        raise ValueError("invalid test ID")
    if not isinstance(token, str) or not TOKEN_RE.match(token):
        raise ValueError("invalid replay token")
    if kind not in ("property", "bug"):
        raise ValueError("invalid pin kind")
    if bug is not None and not isinstance(bug, bool) and not is_arg(bug):
        raise ValueError("invalid planted bug")

    args = [*base_cmd, "test", target]
    if test_id is not None:
        args.extend(["--test", test_id])
    if bug is True:
        args.append("--plant-bug")
    elif isinstance(bug, str):
        args.extend(["--bug-name", bug])
    args.extend(["--replay", token, "--twice", "--json"])

    proc = subprocess.run(
        args,
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    expect_failure = kind == "bug"
    expected_exit = 1 if expect_failure else 0
    if proc.returncode != expected_exit:
        detail = proc.stderr.strip()
        suffix = f"\n{detail}" if detail else ""
        raise RuntimeError(
            f"Tear exited {proc.returncode} (expected {expected_exit}){suffix}"
        )

    report = json.loads(proc.stdout)
    expected_verdict = "fail" if expect_failure else "pass"
    if (
        not isinstance(report, dict)
        or report.get("operation") != "replay"
        or report.get("token") != token
        or (test_id is not None and report.get("testId") != test_id)
        or report.get("replays") != 2
        or report.get("identical") is not True
        or report.get("staleToken") is not False
        or report.get("reproducedFailure") is not expect_failure
        or report.get("verdict") != expected_verdict
    ):
        raise RuntimeError(
            f"expected two identical {kind} replays of the current token"
        )


def main() -> int:
    manifest_path = ROOT / "tear.pins.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if (
        not isinstance(manifest, dict)
        or manifest.get("version") != 1
        or not isinstance(manifest.get("pins"), list)
        or len(manifest["pins"]) == 0
    ):
        print(
            "tear.pins.json: expected a version 1 manifest with at least one pin",
            file=sys.stderr,
        )
        return 1

    base_cmd = tear_command()
    failed = False
    for idx, pin in enumerate(manifest["pins"], start=1):
        label = (
            pin["id"]
            if isinstance(pin, dict) and isinstance(pin.get("id"), str)
            else f"pin {idx}"
        )
        try:
            check_pin(pin, base_cmd)
            print(f"PASS {label} (2 identical replays)")
        except Exception as err:  # noqa: BLE001
            print(f"FAIL {label}: {err}", file=sys.stderr)
            failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
