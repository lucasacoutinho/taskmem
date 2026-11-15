"""Run a disposable functional demo; no network, credentials, or persistent profile."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from taskmem.core import MemoryStore


def run() -> dict:
    with tempfile.TemporaryDirectory(prefix="taskmem-demo-") as temp:
        with MemoryStore(Path(temp)/"memory.sqlite3",namespace="atlas") as memory:
            now = time.time()
            old = memory.note("SQLite was chosen for the Atlas service database.",kind="fact",key="project.database",event_time=now-40*86400)
            memory.note("The retry failure came from replaying a non-idempotent payment request.",kind="decision",source="demo:incident-17",event_time=now-86400)
            task = memory.nap()["tasks"][0]
            memory.merge(task["lo"],task["hi"],"Atlas initially chose SQLite. Retrying non-idempotent payment requests caused an incident.",task["expected_digest"])
            new = memory.note("PostgreSQL is the current Atlas service database; it replaces the earlier SQLite decision.",kind="fact",key="project.database",pin=True)
            notes = [
                "Payment retries require an idempotency key and a bounded retry count.",
                "The deployment checklist includes a schema migration preview.",
                "Authentication sessions expire after the configured idle interval.",
                "Mobile image uploads use a resumable upload protocol.",
                "Document indexing retains original source IDs for evidence retrieval.",
                "Database migrations run before activating the new API workers.",
                "Only transient transport failures are eligible for retry.",
                "The read replica serves reporting queries, not transactional writes.",
            ]
            for i,note in enumerate(notes):
                memory.note(note,event_time=now-i*3600,source=f"demo:note-{i}")
            built = memory.consolidate(k=4,seed=7,epochs=3)
            result = {"scenario":"synthetic Atlas project; functional demo only",
                      "correction":{"old_id":old["id"],"current_id":new["id"],"supersedes":new["event"]["supersedes"]},
                      "wake":memory.wake(budget_chars=1800),
                      "recall":memory.recall("payment retry idempotency",budget_chars=1200),
                      "metric":memory.recall("payment retry idempotency",mode="metric",limit=3,budget_chars=1200),
                      "consolidation":built,"stats":memory.stats(),
                      "history_source":memory.zoom(old["seq"])}
            return result


if __name__ == "__main__":
    print(json.dumps(run(),indent=2,ensure_ascii=False,allow_nan=False))
