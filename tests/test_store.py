"""Public-contract tests; all persistent state is confined to temporary paths."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

from taskmem.core import MemoryStore


PROJECT_ROOT = Path(__file__).resolve().parents[1]


class MemoryStoreTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="taskmem-store-test-")
        self.addCleanup(self.temp.cleanup)
        self.db = Path(self.temp.name) / "memory.sqlite3"

    def open(self, namespace="default"):
        return MemoryStore(self.db, namespace=namespace)

    def assert_budget(self, result, budget):
        self.assertIsInstance(result["text"], str)
        self.assertEqual(result["chars"], len(result["text"]))
        self.assertEqual(result["budget_chars"], budget)
        self.assertLessEqual(result["chars"], budget)
        json.dumps(result)

    def add_chronological_sources(self, store, count=4):
        return [
            store.note(
                f"Source record {i}: telescope observation {i}.",
                source=f"unit://observation/{i}",
                tags=["observation"],
                event_time=1000.0 - i,
            )
            for i in range(count)
        ]

    def test_source_text_metadata_and_sequence_survive_reopen(self):
        text = "Exact source: café 🔬\nSecond line; preserve whitespace."
        with self.open() as store:
            result = store.note(
                text,
                source="unit://source/original",
                tags=["science", "unicode"],
                pin=True,
                event_time=1234.5,
            )
            self.assertFalse(result["duplicate"])
            self.assertEqual(result["seq"], 0)
            event_id = result["id"]
        with self.open() as reopened:
            events = reopened.export()
            self.assertEqual(len(events), 1)
            event = events[0]
            self.assertEqual(event["id"], event_id)
            self.assertEqual(event["text"], text)
            self.assertEqual(event["source"], "unit://source/original")
            self.assertEqual(event["tags"], ["science", "unicode"])
            self.assertTrue(event["pin"])
            self.assertTrue(event["active"])
            self.assertEqual(event["event_time"], 1234.5)
            self.assertIn(json.dumps(text, ensure_ascii=False), json.dumps(reopened.zoom(0), ensure_ascii=False))

    def test_idempotency_rejects_conflicting_payload(self):
        args = dict(source="unit://retry", event_time=20.0, idempotency_key="request-1")
        with self.open() as store:
            first = store.note("Retry-safe source evidence.", **args)
            second = store.note("Retry-safe source evidence.", **args)
            self.assertEqual(first["id"], second["id"])
            self.assertTrue(second["duplicate"])
            with self.assertRaises(ValueError):
                store.note("A different payload.", **args)
            self.assertEqual(len(store.export()), 1)

    def test_same_active_keyed_fact_is_a_noop(self):
        with self.open() as store:
            first = store.note("Preferred output is JSON.", kind="fact", key="output_format")
            second = store.note("Preferred output is JSON.", kind="fact", key="output_format")
            self.assertEqual(first["id"], second["id"])
            self.assertTrue(second["duplicate"])
            self.assertEqual(len(store.export()), 1)

    def test_corrected_fact_is_retained_but_not_recalled_as_current(self):
        old_text = "Launch authorization code is RED-17."
        new_text = "Launch authorization code is BLUE-91."
        with self.open() as store:
            old = store.note(old_text, kind="fact", key="launch_code", pin=True, idempotency_key="old-fact-request")
            new = store.note(new_text, kind="fact", key="launch_code", pin=True)
            retried_old = store.note(old_text, kind="fact", key="launch_code", pin=True, idempotency_key="old-fact-request")
            self.assertTrue(retried_old["duplicate"])
            self.assertFalse(retried_old["event"]["active"])
            events = store.export()
            self.assertEqual(len(events), 2)
            self.assertFalse(events[0]["active"])
            self.assertTrue(events[1]["active"])
            self.assertEqual(events[1]["supersedes"], old["id"])
            self.assertNotEqual(old["id"], new["id"])
            recalled = store.recall("Launch authorization code", mode="lexical")
            self.assertIn("BLUE-91", recalled["text"])
            self.assertNotIn("RED-17", recalled["text"])
            history = store.recall(
                "Launch authorization code", mode="lexical", include_superseded=True
            )
            self.assertIn("RED-17", history["text"])
            self.assertRegex(history["text"].lower(), r"superseded|historical|inactive")
            self.assertIn(old_text, json.dumps(store.zoom(0)))

    def test_fact_revision_invalidates_old_summary_and_digest(self):
        with self.open() as store:
            store.note("Launch authorization code is RED-17.", kind="fact", key="launch_code")
            store.note("Launch requires current authorization.")
            task = store.nap(limit=1)["tasks"][0]
            store.merge(0, 1, "Launch authorization code is RED-17.", task["expected_digest"])
            store.note("Launch authorization code is BLUE-91.", kind="fact", key="launch_code")
            with self.assertRaises(ValueError):
                store.merge(0, 1, "A stale attempted summary.", task["expected_digest"])
            waking = store.wake(budget_chars=8000)
            self.assertIn("BLUE-91", waking["text"])
            self.assertNotIn("RED-17", waking["text"])
            self.assertEqual(len(store.export()), 3)

    def test_nap_is_read_only_and_preserves_source_provenance(self):
        with self.open() as store:
            self.add_chronological_sources(store)
            before = store.export()
            tasks = store.nap(limit=8)["tasks"]
            self.assertEqual(store.export(), before)
            self.assertEqual({(t["lo"], t["hi"]) for t in tasks}, {(0, 1), (2, 3)})
            for task in tasks:
                self.assertTrue(task["expected_digest"])
                self.assertEqual(len(task["children"]), 2)
                serialized = json.dumps(task, ensure_ascii=False)
                for seq in (task["lo"], task["hi"]):
                    self.assertIn(f"unit://observation/{seq}", serialized)
                    self.assertIn(f"Source record {seq}", serialized)

    def test_tree_zooms_in_admission_order_despite_reverse_event_times(self):
        with self.open() as store:
            self.add_chronological_sources(store)
            self.assertEqual([e["seq"] for e in store.export()], [0, 1, 2, 3])
            for task in store.nap(limit=8)["tasks"]:
                result = store.merge(
                    task["lo"], task["hi"],
                    f"Summary of source range {task['lo']} through {task['hi']}.",
                    expected_digest=task["expected_digest"],
                )
                self.assertEqual(result["source_digest"], task["expected_digest"])
            parent = store.nap(limit=8)["tasks"]
            self.assertEqual([(t["lo"], t["hi"]) for t in parent], [(0, 3)])
            store.merge(0, 3, "Four telescope observations.", parent[0]["expected_digest"])
            zoom = store.zoom(0, 3)
            self.assertFalse(zoom["leaf"])
            self.assertEqual([(i["lo"], i["hi"]) for i in zoom["items"]], [(0, 1), (2, 3)])
            leaf = store.zoom(2)
            self.assertTrue(leaf["leaf"])
            self.assertIn("Source record 2", json.dumps(leaf))
            self.assertIn("unit://observation/2", json.dumps(leaf))

    def test_changing_a_child_summary_rejects_parent_digest(self):
        with self.open() as store:
            self.add_chronological_sources(store)
            child_tasks = store.nap(limit=8)["tasks"]
            for task in child_tasks:
                store.merge(task["lo"], task["hi"], f"First summary {task['lo']}.", task["expected_digest"])
            parent = store.nap(limit=1)["tasks"][0]
            left = next(t for t in child_tasks if t["lo"] == 0)
            store.merge(0, 1, "Revised child summary.", left["expected_digest"])
            with self.assertRaises(ValueError):
                store.merge(0, 3, "Parent based on outdated child.", parent["expected_digest"])
            self.assertEqual(len(store.export()), 4)

    def test_forgetting_summary_removes_ancestors_but_never_sources(self):
        with self.open() as store:
            self.add_chronological_sources(store)
            sources = store.export()
            for task in store.nap(limit=8)["tasks"]:
                store.merge(task["lo"], task["hi"], f"Child summary {task['lo']}.", task["expected_digest"])
            parent = store.nap(limit=1)["tasks"][0]
            store.merge(0, 3, "Parent summary to invalidate.", parent["expected_digest"])
            removed = store.forget_summary(0, 1)
            self.assertGreaterEqual(removed["removed"], 2)
            self.assertEqual(store.export(), sources)
            pending = store.nap(limit=8)["tasks"]
            self.assertIn((0, 1), [(t["lo"], t["hi"]) for t in pending])
            self.assertNotIn((0, 3), [(t["lo"], t["hi"]) for t in pending])

    def test_invalid_intervals_and_incomplete_parents_are_rejected(self):
        with self.open() as store:
            self.add_chronological_sources(store)
            for lo, hi in ((0, 2), (1, 2), (-1, 0), (0, 7)):
                with self.subTest(lo=lo, hi=hi), self.assertRaises(ValueError):
                    store.merge(lo, hi, "Invalid summary.")
            with self.assertRaises(ValueError):
                store.merge(0, 3, "Children have not been summarized.")
            with self.assertRaises(ValueError):
                store.zoom(99)

    def test_namespaces_isolate_keys_sequences_recall_and_export(self):
        with self.open("alpha") as alpha, self.open("beta") as beta:
            first = alpha.note("Alpha-only launch code ALPHA-33.", kind="fact", key="launch_code", idempotency_key="same-request")
            second = beta.note("Beta-only launch code BETA-88.", kind="fact", key="launch_code", idempotency_key="same-request")
            self.assertEqual(first["seq"], 0)
            self.assertEqual(second["seq"], 0)
            self.assertNotEqual(first["id"], second["id"])
            self.assertEqual(len(alpha.export()), 1)
            self.assertEqual(len(beta.export()), 1)
            self.assertNotIn("BETA-88", json.dumps(alpha.recall("launch code")))
            self.assertNotIn("ALPHA-33", json.dumps(beta.wake()))
            self.assertNotIn("BETA-88", json.dumps(alpha.zoom(0)))
            alpha.note("Second alpha record.")
            self.assertTrue(alpha.nap()["tasks"])
            self.assertFalse(beta.nap()["tasks"])
            with self.assertRaises(ValueError):
                beta.merge(0, 1, "Cannot summarize alpha records.")

    def test_explicit_budgets_include_headings_unicode_and_markers(self):
        payload = "budgetprobe café 🔬 " * 200
        with self.open() as store:
            store.note(payload, pin=True, source="unit://long-source")
            store.note("budgetprobe second result " * 150)
            for budget in (0, 1, 8, 31, 128, 512):
                with self.subTest(budget=budget):
                    recalled = store.recall("budgetprobe", budget_chars=budget, mode="lexical")
                    waking = store.wake(budget_chars=budget, query="budgetprobe")
                    self.assert_budget(recalled, budget)
                    self.assert_budget(waking, budget)
                    self.assertNotIn(payload, json.dumps(recalled, ensure_ascii=False))
                    self.assertNotIn(payload, json.dumps(waking, ensure_ascii=False))
            self.assertEqual(store.export()[0]["text"], payload)

    def test_empty_store_reads_say_what_to_record_outside_the_budgeted_text(self):
        with self.open() as store:
            waking = store.wake(budget_chars=0)
            self.assertIn("note", waking["guidance"])
            self.assert_budget(waking, 0)
            self.assertEqual(store.recall("anything")["guidance"], waking["guidance"])
            store.note("First durable result.")
            self.assertNotIn("guidance", store.wake())
            self.assertNotIn("guidance", store.recall("durable"))

    def test_read_counts_separate_empty_reads_by_tool_and_namespace(self):
        with self.open("alpha") as store:
            store.wake()
            store.recall("anything")
            self.assertEqual(store.stats()["reads"]["total"], 0)
            self.assertIsNone(store.stats()["last_write_at"])
            store.record_read("wake", 0, "repo-a")
            store.record_read("recall", 0)
            store.note("Durable source.")
            store.note("Captured reply.", tags=["handoff", "auto"])
            store.record_read("wake", 1)
            stats = store.stats()
            self.assertEqual((stats["source_count"], stats["auto_sources"]), (2, 1))
            reads = stats["reads"]
            self.assertEqual((reads["total"], reads["with_results"], reads["empty"]), (3, 1, 2))
            self.assertEqual(reads["by_tool"]["wake"]["with_results"], 1)
            self.assertEqual(reads["by_tool"]["recall"]["empty"], 1)
            self.assertIsNotNone(reads["last_read_at"])
            self.assertIsNotNone(stats["last_write_at"])
        with self.open("beta") as other:
            self.assertEqual(other.stats()["reads"]["total"], 0)
            self.assertIsNone(other.stats()["reads"]["last_read_at"])
            other.record_read("wake", 0)
            usage = {scope["namespace"]: scope for scope in other.usage()["namespaces"]}
        self.assertEqual(usage["alpha"]["repository"], "repo-a")
        self.assertEqual((usage["alpha"]["sources"], usage["alpha"]["auto_sources"]), (2, 1))
        self.assertEqual(usage["alpha"]["reads"]["total"], 3)
        self.assertEqual((usage["beta"]["sources"], usage["beta"]["reads"]["empty"]), (0, 1))
        self.assertIsNone(usage["beta"]["last_write_at"])

    def test_negative_or_excessive_budgets_fail_without_losing_sources(self):
        with self.open() as store:
            store.note("Durable source.")
            for budget in (-1, 100001):
                with self.subTest(budget=budget):
                    with self.assertRaises(ValueError):
                        store.recall("Durable", budget_chars=budget)
                    with self.assertRaises(ValueError):
                        store.wake(budget_chars=budget)
            self.assertEqual(len(store.export()), 1)

    def test_concurrent_distinct_writers_preserve_all_sources(self):
        with self.open():
            pass
        barrier = threading.Barrier(4)

        def writer(worker):
            with self.open() as store:
                barrier.wait(timeout=10)
                return [store.note(f"Worker {worker} source {i}.")["id"] for i in range(8)]

        with ThreadPoolExecutor(max_workers=4) as pool:
            written = list(pool.map(writer, range(4)))
        ids = [item for group in written for item in group]
        with self.open() as store:
            events = store.export()
            self.assertEqual(len(events), 32)
            self.assertEqual(len(set(ids)), 32)
            self.assertEqual([e["seq"] for e in events], list(range(32)))
            self.assertEqual({e["id"] for e in events}, set(ids))

    def test_concurrent_idempotent_writers_admit_once(self):
        with self.open():
            pass
        barrier = threading.Barrier(4)

        def writer(_worker):
            with self.open() as store:
                barrier.wait(timeout=10)
                return store.note("One logical source.", event_time=10.0, idempotency_key="shared-write")

        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(writer, range(4)))
        self.assertEqual(len({r["id"] for r in results}), 1)
        self.assertEqual(sum(not r["duplicate"] for r in results), 1)
        with self.open() as store:
            self.assertEqual(len(store.export()), 1)

    def test_concurrent_fact_updates_leave_one_current_value(self):
        with self.open():
            pass
        barrier = threading.Barrier(4)

        def writer(worker):
            with self.open() as store:
                barrier.wait(timeout=10)
                return store.note(f"Current deployment branch is branch-{worker}.", kind="fact", key="deployment_branch")

        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(writer, range(4)))
        with self.open() as store:
            events = store.export()
            self.assertEqual(len(events), 4)
            active = [e for e in events if e["active"]]
            self.assertEqual(len(active), 1)
            self.assertEqual(active[0]["seq"], max(e["seq"] for e in events))
            current = store.recall("Current deployment branch", mode="lexical")["text"]
            self.assertIn(active[0]["text"], current)
            for event in events:
                if not event["active"]:
                    self.assertNotIn(event["text"], current)

    def test_consolidation_preserves_sources_and_exact_metric_order(self):
        records = [
            "Telescope observations of Saturn and Jupiter.",
            "SQLite transaction and database recovery procedure.",
            "Sourdough bread recipe with flour and water.",
            "The launch authorization code is LM-731.",
            "Python asynchronous client protocol diagnostics.",
            "Saturn telescope calibration and optical alignment.",
        ]
        with self.open() as store:
            for text in records:
                store.note(text)
            originals = store.export()
            query = "Saturn telescope observation"
            exhaustive = store.recall(query, limit=4, budget_chars=10000, mode="metric")
            built = store.consolidate(k=3, seed=7, epochs=2)
            self.assertTrue(built["published"])
            self.assertEqual(store.export(), originals)
            indexed = store.recall(query, limit=4, budget_chars=10000, mode="metric")
            self.assertEqual(indexed["retrieval"]["index_status"], "fresh")
            self.assertTrue(indexed["retrieval"]["ranking_exact"])
            self.assertFalse(indexed["retrieval"]["semantic_guarantee"])
            self.assertEqual([m["id"] for m in indexed["matches"]], [m["id"] for m in exhaustive["matches"]])
            clipped = store.recall(query, limit=4, budget_chars=0, mode="metric")
            self.assertEqual(clipped["matches"], [])
            self.assertFalse(clipped["retrieval"]["context_complete"])
            self.assertTrue(clipped["retrieval"]["ranking_before_context_budget"])

    def test_bm25_filters_before_limit_and_rebuilds_from_existing_sources(self):
        with self.open() as store:
            if not store.fts:
                self.skipTest("SQLite FTS5 unavailable")
            old = store.note("cobalt cobalt cobalt", kind="fact", key="colour")["seq"]
            store.note("amber", kind="fact", key="colour")
            live = store.note("a small cobalt entry")["seq"]
            gone = store.note("cobalt cobalt cobalt cobalt")["seq"]
            store.redact(gone)
            store.conn.execute("DROP TABLE event_fts")
        with self.open("other") as other:
            other.note("cobalt cobalt cobalt cobalt cobalt")
        with self.open() as store:
            active = store.recall("cobalt", mode="bm25", limit=1)
            self.assertEqual([m["seq"] for m in active["matches"]], [live])
            self.assertEqual(active["retrieval"]["source_count"], 2)
            history = store.recall("cobalt", mode="bm25", include_superseded=True)["matches"]
            self.assertEqual({m["seq"]: m["active"] for m in history}, {old: False, live: True})
            self.assertFalse(store.recall("!?", mode="bm25")["matches"])
            self.assertFalse(store.recall("cobalt", mode="bm25", budget_chars=0)["matches"])
            store.revise(live, "sea green")
            self.assertFalse(store.recall("cobalt", mode="bm25")["matches"])
            store.fts = False
            with self.assertRaisesRegex(ValueError, "requires SQLite FTS5"):
                store.recall("cobalt", mode="bm25")

    def test_new_source_makes_index_stale_and_uses_exhaustive_fallback(self):
        with self.open() as store:
            store.note("An earlier telescope calibration.")
            store.note("A database migration procedure.")
            store.consolidate(k=2, seed=0, epochs=1)
            new = store.note("Unique source zephyrquartz lunar-laser-731.")
            result = store.recall("Unique source zephyrquartz lunar-laser-731.", limit=1, mode="metric")
            self.assertIn("stale", result["retrieval"]["index_status"])
            self.assertTrue(result["retrieval"]["ranking_exact"])
            self.assertEqual(result["matches"][0]["id"], new["id"])

    def test_metric_ties_use_same_distance_before_and_after_consolidation(self):
        with self.open() as store:
            first = store.note("test memory code test time alpha cat beta beta")
            second = store.note("code set delta test test cell cat")
            expected = [first["id"], second["id"]]
            before = store.recall("!!!", limit=2, mode="metric")
            store.consolidate(k=2, seed=0, epochs=1)
            after = store.recall("!!!", limit=2, mode="metric")
            for result in (before, after):
                self.assertEqual([m["id"] for m in result["matches"]], expected)
                self.assertEqual([m["distance"] for m in result["matches"]], [1.0, 1.0])

    def test_consolidation_publication_rejects_concurrent_source_revision(self):
        from taskmem.prototypes import build_snapshot

        with self.open() as store:
            store.note("First source for snapshot.")
            store.note("Second source for snapshot.")

            def write_during_build(records, **kwargs):
                with self.open() as writer:
                    writer.note("Source admitted during index construction.")
                return build_snapshot(records, **kwargs)

            with patch("taskmem.prototypes.build_snapshot", side_effect=write_during_build):
                outcome = store.consolidate(k=2, seed=0, epochs=1)
            self.assertFalse(outcome["published"])
            self.assertEqual(store.stats()["index_status"], "absent")
            self.assertEqual(len(store.export()), 3)

    def test_consolidation_publication_rejects_a_concurrent_redaction(self):
        from taskmem.prototypes import build_snapshot

        with self.open() as store:
            store.note("The vault phrase is coralbadger6627.")
            store.note("Second source for snapshot.")

            def redact_during_build(records, **kwargs):
                with self.open() as writer:
                    writer.redact(0)
                return build_snapshot(records, **kwargs)

            with patch("taskmem.prototypes.build_snapshot", side_effect=redact_during_build):
                outcome = store.consolidate(k=2, seed=0, epochs=1)
            self.assertFalse(outcome["published"])
            self.assertEqual(store.stats()["index_status"], "absent")
            found = store.recall("vault phrase coralbadger6627", mode="metric")
            self.assertNotIn(0, [match["seq"] for match in found["matches"]])
            self.assertTrue(store.scrub()["storage_scrub"]["complete"])
            self.assertNotIn(b"coralbadger6627", self.stored_bytes())

    def test_core_runs_without_site_packages(self):
        program = (
            "import json,sys; "
            "sys.path.insert(0,sys.argv[1]); "
            "from taskmem.core import MemoryStore; "
            "store=MemoryStore(sys.argv[2]); "
            "store.note('stdlib-only core probe'); "
            "print(json.dumps(store.export()))"
        )
        completed = subprocess.run(
            [sys.executable, "-I", "-S", "-c", program, str(PROJECT_ROOT), str(Path(self.temp.name) / "isolated.sqlite3")],
            capture_output=True, text=True, timeout=20,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        self.assertEqual(json.loads(completed.stdout)[0]["text"], "stdlib-only core probe")

    def stored_bytes(self):
        data = b""
        for suffix in ("", "-wal", "-shm"):
            path = Path(str(self.db) + suffix)
            if path.exists():
                data += path.read_bytes()
        return data

    def test_disabled_creation_leaves_a_missing_database_absent(self):
        missing = Path(self.temp.name) / "absent" / "memory.sqlite3"
        with self.assertRaises(FileNotFoundError):
            MemoryStore(missing, create=False)
        self.assertFalse(missing.parent.exists())
        with self.open() as store:
            store.note("An existing store opens without creation.")
        with MemoryStore(self.db, create=False) as store:
            self.assertEqual(store.stats()["source_count"], 1)

    def test_revise_replaces_text_everywhere_it_was_stored(self):
        with self.open() as store:
            store.note("The staging host is zebraquartz9173.", idempotency_key="host-note")
            store.note("Deploys run on Tuesdays.")
            task = store.nap()["tasks"][0]
            store.merge(0, 1, "Staging host zebraquartz9173; Tuesday deploys.", task["expected_digest"])
            self.assertTrue(store.consolidate(k=1)["published"])
            revised = store.revise(0, "The staging host is corrected-host.")
            self.assertTrue(revised["changed"])
            self.assertEqual(revised["summaries_invalidated"], 1)
            self.assertTrue(revised["index_invalidated"])
            self.assertTrue(revised["merge_due"])
            self.assertTrue(revised["storage_scrub"]["complete"], revised["storage_scrub"])
            self.assertNotIn(b"zebraquartz9173", self.stored_bytes())
            self.assertEqual(store.zoom(0)["items"][0]["text"], "The staging host is corrected-host.")
            self.assertEqual(store.stats()["summaries"], 0)
            self.assertEqual(store.stats()["index_status"], "absent")
            for mode in ("hybrid", "lexical", "metric"):
                self.assertNotIn("zebraquartz9173", store.recall("zebraquartz9173 staging host", mode=mode)["text"])
            self.assertIn("corrected-host", store.recall("corrected-host", mode="lexical")["text"])
            self.assertNotIn("zebraquartz9173", json.dumps(store.export()))
            with self.assertRaises(ValueError):
                store.note("The staging host is zebraquartz9173.", idempotency_key="host-note")
            self.assertEqual(store.stats()["source_count"], 2)
            self.assertFalse(store.revise(0, "The staging host is corrected-host.")["changed"])
        self.assertNotIn(b"zebraquartz9173", self.stored_bytes())

    def test_redact_leaves_a_tombstone_and_no_readable_copy(self):
        with self.open() as store:
            store.note("Keep this ordinary note.")
            store.note("The door code is plumfalcon4410.", source="unit://plumfalcon4410-source",
                       tags=["plumfalcon4410-tag"], pin=True, idempotency_key="door-code")
            task = store.nap()["tasks"][0]
            store.merge(0, 1, "Ordinary note; door code plumfalcon4410.", task["expected_digest"])
            self.assertTrue(store.consolidate(k=1)["published"])
            redacted = store.redact(1)
            self.assertTrue(redacted["changed"])
            self.assertEqual(redacted["summaries_invalidated"], 1)
            self.assertTrue(redacted["storage_scrub"]["complete"], redacted["storage_scrub"])
            self.assertNotIn(b"plumfalcon4410", self.stored_bytes())
            tombstone = store.zoom(1)["items"][0]
            self.assertEqual((tombstone["kind"], tombstone["text"]), ("redacted", "[redacted by user]"))
            self.assertEqual((tombstone["source"], tombstone["tags"], tombstone["pin"]), (None, [], False))
            for mode in ("hybrid", "lexical", "metric"):
                found = store.recall("door code plumfalcon4410 redacted by user", mode=mode)
                self.assertNotIn(1, [match["seq"] for match in found["matches"]])
            self.assertNotIn(1, [item.get("seq") for item in store.wake()["items"]])
            self.assertEqual(store.consolidate(k=1)["source_count"], 1)
            exported = store.export()
            self.assertEqual([event["seq"] for event in exported], [0, 1])
            self.assertNotIn("plumfalcon4410", json.dumps(exported))
            with self.assertRaises(ValueError):
                store.note("The door code is plumfalcon4410.", source="unit://plumfalcon4410-source",
                           tags=["plumfalcon4410-tag"], pin=True, idempotency_key="door-code")
            self.assertFalse(store.redact(1)["changed"])
            with self.assertRaises(ValueError):
                store.revise(1, "Bring it back.")
            with self.assertRaises(ValueError):
                store.redact(9)
            task = store.nap()["tasks"][0]
            self.assertEqual(task["children"][1]["text"], "[redacted by user]")
        self.assertNotIn(b"plumfalcon4410", self.stored_bytes())

    def test_redacting_the_current_fact_does_not_restore_it_through_history(self):
        with self.open() as store:
            store.note("The API token name is first-name.", kind="fact", key="vault.owlcedar7755")
            store.note("The API token name is owlcedar7755-value.", kind="fact", key="vault.owlcedar7755")
            redacted = store.redact(1)
            self.assertTrue(redacted["was_current_fact"])
            self.assertEqual(store.stats()["active_facts"], 0)
            history = store.recall("API token name", mode="lexical", include_superseded=True)
            self.assertNotIn("owlcedar7755-value", history["text"])
            self.assertIn("first-name", history["text"])
            self.assertNotIn("first-name", store.recall("API token name", mode="lexical")["text"])
            self.assertNotIn("owlcedar7755-value", json.dumps(store.export()))
            again = store.note("The API token name is third-name.", kind="fact", key="vault.owlcedar7755")
            self.assertIsNone(again["event"]["supersedes"])
            self.assertEqual(store.stats()["active_facts"], 1)
        self.assertNotIn(b"owlcedar7755-value", self.stored_bytes())

    def test_scrub_reports_a_blocked_rewrite_and_can_be_retried(self):
        with self.open() as store:
            store.note("The recovery phrase is mintotter3306.")
            reader = sqlite3.connect(self.db)
            try:
                reader.execute("BEGIN")
                reader.execute("SELECT COUNT(*) FROM events").fetchone()
                store.conn.execute("PRAGMA busy_timeout=50")
                blocked = store.redact(0)
                self.assertFalse(blocked["storage_scrub"]["complete"])
                # The reader pins earlier pages in the write-ahead log until it closes.
                self.assertIn(b"mintotter3306", self.stored_bytes())
            finally:
                reader.close()
            self.assertTrue(store.scrub()["storage_scrub"]["complete"])
            self.assertNotIn(b"mintotter3306", self.stored_bytes())
        self.assertNotIn(b"mintotter3306", self.stored_bytes())


if __name__ == "__main__":
    unittest.main()
