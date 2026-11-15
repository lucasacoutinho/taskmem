"""Public-contract tests; all persistent state is confined to temporary paths."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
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


if __name__ == "__main__":
    unittest.main()
