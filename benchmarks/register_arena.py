"""Compare durable arena and SQLite finite-model writes on temporary disk databases.

Run from the repository root: python3 -m benchmarks.register_arena [--steps 10000]
Each backend replays identical deterministic events, once singly and once in
batches. SQLite is explicitly selected with use_register_arena=False; both
backends use on-disk databases on the same filesystem. The measured time covers
only advance calls, and each batch is one durable transaction/flush. No timing
threshold is asserted. Results are JSON; exact timings depend on the host and
filesystem. A temporary empty XDG cache disables the optional Lean executable,
so the measured register kernel is Python. Model creation and final read are
excluded from timing.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import tempfile
import time

from taskmem.core import MemoryStore


SPEC = {"family": "full", "rho": "1/4", "epsilon": "13/32", "horizon": 5}


def measure(path, arena, events, batch_size):
    with MemoryStore(path, use_register_arena=arena) as store:
        created = store.model_create("model", "register", SPEC)
        if created["payload_bits"] != 6:
            raise AssertionError("benchmark requires a six-bit register")
        start = time.perf_counter()
        if batch_size == 1:
            for version, event in enumerate(events):
                store.model_advance("model", version, event)
        else:
            for version in range(0, len(events), batch_size):
                store.model_advance_batch("model", version, events[version:version + batch_size])
        elapsed = time.perf_counter() - start
        view = store.model_read("model", 0)
        index = store.conn.execute("SELECT slot_index FROM finite_models WHERE name='model'").fetchone()[0]
        if (index is not None) != arena:
            raise AssertionError("the requested backend was not used")
        if view["version"] != len(events):
            raise AssertionError(f"incorrect final version: {view['version']}")
        return {"seconds": elapsed, "steps_per_second": len(events) / elapsed,
                "version": view["version"], "payload_bits": created["payload_bits"], "answers_by_age": [
                    store.model_read("model", age)["answer"] for age in range(min(len(events), SPEC["horizon"]) + 1)
                ]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=10000)
    parser.add_argument("--batch-size", type=int, default=100)
    args = parser.parse_args()
    if args.steps < 1 or not 2 <= args.batch_size <= 100000:
        parser.error("steps must be positive and batch-size must be between 2 and 100000")
    events = [(i * 7 + 3) % 2 for i in range(args.steps)]
    results = {}
    with tempfile.TemporaryDirectory(prefix="taskmem-register-bench-") as directory:
        previous_cache = os.environ.get("XDG_CACHE_HOME")
        os.environ["XDG_CACHE_HOME"] = str(Path(directory) / "empty-cache")
        try:
            for backend, arena in (("arena", True), ("sqlite", False)):
                for mode, batch_size in (("single", 1), ("batch", args.batch_size)):
                    key = f"{backend}_{mode}"
                    results[key] = measure(Path(directory) / f"{key}.sqlite3", arena, events, batch_size)
        finally:
            if previous_cache is None:
                os.environ.pop("XDG_CACHE_HOME", None)
            else:
                os.environ["XDG_CACHE_HOME"] = previous_cache
    answers = [(r["version"], r["answers_by_age"]) for r in results.values()]
    if any(answer != answers[0] for answer in answers[1:]):
        raise AssertionError("backends or modes produced different final states")
    print(json.dumps({"steps": args.steps, "batch_size": args.batch_size,
                      "python": platform.python_version(), "platform": platform.platform(),
                      "register_kernel": "python (temporary empty XDG_CACHE_HOME)",
                      "results": results}, indent=2))


if __name__ == "__main__":
    main()
