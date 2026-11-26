"""Source-addressed builds for optional native components."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


def cache_path(source, inputs, name, prefix="") -> Path:
    fingerprint = hashlib.sha256()
    for relative in inputs:
        fingerprint.update((source / relative).read_bytes())
        fingerprint.update(b"\0")
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    target = f"{prefix}{sys.platform}-{platform.machine()}-{fingerprint.hexdigest()[:24]}"
    return cache / "taskmem" / target / (name + ".exe" if os.name == "nt" else name)


def build_project(source, inputs, name, dest) -> Path:
    if dest.is_file():
        return dest
    lake = shutil.which("lake")
    if lake is None:
        raise ValueError(f"Install Lake and the toolchain in {source / 'lean-toolchain'} to build {name}")
    dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        project = Path(tmp)
        for relative in inputs:
            (project / relative).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / relative, project / relative)
        command = [lake, "build", name]
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        if "microsoft" in platform.release().lower():
            runtime = env.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")
            env.setdefault("DBUS_SESSION_BUS_ADDRESS", f"unix:path={runtime}/bus")
            command = ["systemd-run", "--user", "--wait", "--pipe", "--collect", "--quiet",
                       f"--working-directory={project}", "-p", "MemoryHigh=1200M",
                       "-p", "MemoryMax=1536M", "-p", "MemorySwapMax=0",
                       "-p", "CPUQuota=100%", "-p", "TasksMax=32", "-p", "LimitCORE=0",
                       f"--setenv=PATH={env['PATH']}", "--setenv=LEAN_NUM_THREADS=1",
                       "flock", "-n", str(Path(runtime) / "causal-memory-lean.lock"), *command]
        result = subprocess.run(command, cwd=project, env=env, stdout=sys.stderr)
        if result.returncode:
            raise OSError(f"{name} build failed. On WSL, check the shared Lean lock and user systemd service.")
        os.replace(project / ".lake" / "build" / "bin" / dest.name, dest)
    return dest


def build_metric() -> Path:
    from .metric_native import library_path, supported

    if not supported():
        raise ValueError("The metric filter requires little-endian IEEE binary64 on POSIX")
    compiler = shutil.which("cc")
    if compiler is None:
        raise ValueError("Install a C99 compiler named cc to build the metric filter")
    source = Path(__file__).parent / "native" / "metric_scan.c"
    dest = library_path()
    dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        output = Path(tmp) / dest.name
        shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        command = [compiler, "-O3", "-std=c99", "-fPIC", shared, "-fno-fast-math",
                   "-fno-associative-math", "-ffp-contract=off", str(source), "-o", str(output), "-lm"]
        result = subprocess.run(command, stdout=sys.stderr)
        if result.returncode:
            raise OSError("metric filter build failed")
        os.replace(output, dest)
    return dest
