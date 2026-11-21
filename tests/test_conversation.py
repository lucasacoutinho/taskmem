"""Task-scoped original evidence, restart behavior and source-checked progress."""
from contextlib import contextmanager
from pathlib import Path
import tempfile
import sqlite3
import unittest
from unittest.mock import patch

from taskmem.conversation import Conversation, attach, opened, passage_ranges, task_source
from taskmem.core import MemoryStore


class ConversationTests(unittest.TestCase):
    def setUp(self):
        private = tempfile.TemporaryDirectory()
        self.addCleanup(private.cleanup)
        self.db = Path(private.name) / "memory.db"
        self.rows = [
            {"id": "u", "kind": "user_message", "text": "Check the gizmo migration."},
            {"id": "a", "kind": "assistant_message", "text": "Three gizmo tests passed. Pending smoke test."},
            {"id": "b", "kind": "assistant_message", "text": "The gizmo smoke test passed."},
        ]
        @contextmanager
        def export(root, thread, head=None):
            assert root == "/project"
            yield iter([] if head == 0 else self.rows)
        replace = patch("taskmem.conversation.exported", export)
        replace.start()
        self.addCleanup(replace.stop)
        with MemoryStore(self.db, "x") as store:
            attach(store, "/project", "task")

    def test_latest_eligible_source_after_restart_reorder_and_rollback(self):
        for item, text in (("b", "smoke test passed"), ("a", "Three gizmo tests passed")):
            with MemoryStore(self.db, "x") as store, opened(store, "task") as archive:
                receipt = archive.record(store, item, text, None, None)
                self.assertEqual(archive.record(store, item, text, None, None), receipt)
        with MemoryStore(self.db, "x") as store:
            status = lambda: store.recall("So?", thread_id="task")
            self.assertEqual(status()["matches"][0]["item_id"], "b")
            self.rows[-1]["text"] += " Correction."
            self.assertEqual(status()["matches"][0]["item_id"], "a")
            del self.rows[1]
            self.assertEqual(status()["retrieval"]["method"], "recent_messages")

    def test_active_prompt_excluded_and_threads_disambiguated(self):
        self.rows.extend([{"id": "prompt", "kind": "user_message", "text": "So?", "active": True},
                          {"id": "stream", "kind": "assistant_message", "text": "Checking now.", "active": True}])
        with MemoryStore(self.db, "x") as store:
            self.assertEqual(store.recall("So?")["matches"][0]["item_id"], "b")
            attach(store, "/project", "second")
            self.assertEqual(store.recall("So?")["retrieval"]["method"], "thread_required")
            self.assertEqual(store.recall("So?", thread_id="task")["matches"][0]["item_id"], "b")
        with MemoryStore(self.db, "other") as other:
            with self.assertRaises(ValueError):
                other.recall("So?", thread_id="task")

    def test_late_passage_roundtrips_at_original_unicode_offset(self):
        body = "Préface 🟡. " * 160 + "\nThe nebula release used serial verification."
        self.rows.append({"id": "report", "kind": "assistant_message", "text": body})
        with MemoryStore(self.db, "x") as store, opened(store, "task", granularity="passages") as archive:
            first = archive.search("nebula", 4, 400)["matches"][0]
            self.assertGreater(first["offset"], 0)
            self.assertEqual(first["source_chars"], len(body))
            self.assertIn("serial verification", first["text"])
            self.assertEqual(first["text"], body[first["offset"]:first["end_offset"]])
            source = task_source(store, "task", first["ref"], first["offset"], len(first["text"]))
            self.assertEqual(source["text"], first["text"])
            self.assertEqual(source["source_chars"], len(body))
            full = archive.search("nebula", 1, 4000)["matches"][0]
            self.assertEqual(full["text"], body)
            self.assertFalse(full["excerpt_truncated"])
            archive.add("new", "assistant_message", None, "A second nebula observation.")
            ids = [m["item_id"] for m in archive.search("nebula Préface", 4, 2000)["matches"]]
            self.assertCountEqual(ids, ["report", "new"])
            self.assertNotIn("new", [m["item_id"] for m in archive.search("nebula", 4, 2000, before=5)["matches"]])

    def test_thread_policy_persists_and_query_override_is_temporary(self):
        with MemoryStore(self.db, "x") as store:
            self.assertEqual(store.recall("gizmo")["retrieval"]["method"], "source_bm25")
            attach(store, "/project", "task", "passages")
            attach(store, "/project", "task")
        with MemoryStore(self.db, "x") as store:
            self.assertEqual(store.recall("gizmo", mode="messages")["retrieval"]["method"], "source_bm25")
            self.assertEqual(store.recall("gizmo")["retrieval"]["method"], "passage_bm25")
            self.assertEqual(store.wake(query="gizmo", thread_id="task")["retrieval"]["method"], "passage_bm25")
            with self.assertRaises(ValueError):
                store.recall("gizmo", mode="passages", include_superseded=True)
            attach(store, "/project", "task", "messages")
            self.assertEqual(store.recall("gizmo", mode="passages")["retrieval"]["method"], "passage_bm25")
            self.assertEqual(store.recall("gizmo")["retrieval"]["method"], "source_bm25")

    def test_phrase_search_changes_membership_but_keeps_order_for_identical_source_sets(self):
        messages = [{"id": str(i), "kind": "assistant_message", "text": intro + ".\n\n" + "z" * 850}
                    for i, intro in enumerate(("An orbital archive includes a ledger and a stable reference",
                                               "An orbital ledger includes a stable archive and a reference"))]
        conn = sqlite3.connect("")
        self.addCleanup(conn.close)
        archive = Conversation(conn, "task", messages, granularity="passages")
        def sources(limit, before=None):
            return [m["item_id"] for m in archive.search("orbital ledger", limit, 800, before=before)["matches"]]
        self.assertEqual(sources(1), ["1"])
        self.assertEqual(sources(2), ["0", "1"])
        self.assertEqual(sources(1, before=2), ["0"])

    def test_timeline_keeps_the_first_literal_in_each_completed_message(self):
        needle = "🟡.py"
        body = "heading " * 100 + needle + " opened, 46 lines. Later mention of " + needle
        self.rows += [
            {"id": "plan", "kind": "assistant_message", "text": "Will open " + needle},
            {"id": "opened", "kind": "user_message", "text": body},
            {"id": "casing", "kind": "user_message", "text": needle.upper()},
            {"id": "draft", "kind": "assistant_message", "text": needle, "active": True},
        ]
        with MemoryStore(self.db, "x") as store:
            store.note("A saved note also mentions " + needle)
            result = store.recall(needle, mode="timeline", thread_id="task", limit=4, budget_chars=400)
            self.assertEqual(result["retrieval"]["method"], "chronological_literal")
            self.assertEqual([m["item_id"] for m in result["matches"]], ["plan", "opened"])
            hit = result["matches"][1]
            self.assertIn(needle, hit["text"])
            self.assertLessEqual(hit["offset"], body.index(needle))
            self.assertEqual(body[hit["offset"]:hit["end_offset"]], hit["text"])
            self.assertLessEqual(len(result["text"]), 400)
            self.assertEqual(store.recall("status", mode="timeline")["retrieval"]["method"], "chronological_literal")
            self.assertEqual(store.recall(needle, mode="timeline", budget_chars=1)["matches"], [])
            with opened(store, "task", granularity="timeline") as archive:
                first = archive.search(needle, 4, 400, before=5)
                self.assertEqual([m["item_id"] for m in first["matches"]], ["plan"])
        with MemoryStore(self.db, "other") as other, self.assertRaises(ValueError):
            other.recall(needle, mode="timeline", thread_id="task")

    def test_passages_cover_unbroken_and_multiline_sources_without_gaps(self):
        for text in ("", "x" * 420, "🌕" * 999, ("word\n\n" * 151) + "tail"):
            ranges = list(passage_ranges(text))
            self.assertEqual("".join(text[a:b] for a, b in ranges), text)
            self.assertTrue(all(0 < b - a <= 420 for a, b in ranges))

    def test_refs_excerpts_note_priority_and_budgets(self):
        with MemoryStore(self.db, "x") as store:
            store.note("Keep pinned.", pin=True)
            answer = store.recall("gizmo", thread_id="task")
            self.assertTrue(all(m["origin"] == "lcode" for m in answer["matches"]))
            self.assertEqual(store.recall("gizmo", budget_chars=0, thread_id="task")["text"], "")
            self.assertEqual(task_source(store, "task", "b", 4, 5)["text"], "gizmo")
            self.assertTrue(store.wake(query="gizmo", thread_id="task")["items"][0]["seq"] == 0)
            for budget in (0, 30, 60, 100):
                wake = store.wake(query="gizmo", thread_id="task", budget_chars=budget)
                self.assertEqual(wake["chars"], len(wake["text"]))
                self.assertLessEqual(wake["chars"], budget)
            with opened(store, "task") as archive:
                with self.assertRaises(ValueError):
                    archive.record(store, "u", "Check the gizmo migration.", None, None)
                with self.assertRaises(ValueError):
                    archive.record(store, "a", "Everything succeeded.", None, None)
                archive.record(store, "a", "Three gizmo tests passed.", None, "Pending smoke test.")
                with self.assertRaises(ValueError):
                    archive.record(store, "a", "tests passed", None, None)
            self.assertEqual(store.recall("status", thread_id="task")["retrieval"]["method"], "recorded_check")
