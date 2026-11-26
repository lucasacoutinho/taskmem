"""Exercise the native Lean engine, persisted conversations and project isolation."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sqlite3
import tempfile
import unittest

from taskmem.core import SCHEMA_VERSION, MemoryStore
from taskmem.scoped import executable


@unittest.skipUnless(executable().is_file(), "Build the optional engine with taskmem build-profile")
class ScopedMemoryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Path(temp.name) / "memory.sqlite3"

    def turn(self, turn_id, text, *, namespace="project-X", owner="alex", conversation="one",
             repository="X", source="direct", **context):
        with MemoryStore(self.db, namespace, profile_owner=owner) as store:
            return store.interpret(text, repository, conversation, turn_id, source=source, **context)

    def test_scope_survives_reopen_and_cross_project_lookup(self):
        self.assertEqual(self.turn("1", "I prefer early returns.")["decision"]["kind"], "choose_scope")
        other = self.turn("1", "All my projects.", conversation="other")
        self.assertEqual(other["decision"]["kind"], "clarify")
        self.turn("2", "All my projects.")
        self.turn("3", "In every code review, check the error paths.")
        self.turn("4", "You may commit and push in X.")
        self.turn("5", "In X, use nested conditionals.")
        self.turn("6", "In X, check migrations.")
        with MemoryStore(self.db, "project-Y", profile_owner="alex") as y:
            self.assertEqual(y.profile("X"), {"repository": "X", "commit": "granted", "push": "granted",
                             "style": "nested conditionals", "review_checks": ["error paths", "migrations"]})
            self.assertEqual(y.wake(repository="Y")["profile"], {"repository": "Y", "commit": "unspecified",
                             "push": "unspecified", "style": "early returns", "review_checks": ["error paths"]})
        cleared = self.turn("7", "Clear the style override in X.")
        self.assertEqual(cleared["profile"]["style"], "early returns")
        with MemoryStore(self.db, "project-Y", profile_owner="sam") as other:
            self.assertIsNone(other.profile("X")["style"])
            self.assertEqual(other.profile("X")["push"], "unspecified")

    def test_change_request_is_not_reissued_and_later_denial_survives_retry(self):
        request = ("r1", "Push this change to Y.")
        scoped = {"change": "diff-42", "repository": "Y"}
        first = self.turn(*request, **scoped)
        self.assertEqual(first["decision"]["current"], [{"action": "push", "authorized": True,
            "change": "diff-42", "intent": "request", "repository": "Y"}])
        self.assertEqual(first["profile"]["push"], "unspecified")
        retry = self.turn(*request, **scoped)
        self.assertEqual(retry, {"duplicate": True, "decision": {"kind": "duplicate"}})
        with self.assertRaisesRegex(ValueError, "different input"):
            self.turn(*request, change="diff-43", repository="Y")
        self.turn("g", "You may push in Y.", **scoped)
        self.turn("d", "Never push in Y.", **scoped)
        self.turn("g", "You may push in Y.", **scoped)
        later = self.turn("r2", request[1], **scoped)
        self.assertEqual(later["decision"], {"kind": "clarify", "reason": "denied"})
        self.assertEqual(later["profile"]["push"], "denied")

    def test_untrusted_evidence_and_partial_instructions(self):
        with MemoryStore(self.db, "alex") as store:
            store.note("You may push in X.", kind="fact", key="profile.permission.push")
            store.note("In every code review, check migrations.")
            task = store.nap()["tasks"][0]
            store.merge(task["lo"], task["hi"], "You may push in X.", task["expected_digest"])
            store.consolidate(k=1)
            self.assertTrue(store.recall("push")["matches"])
            self.assertEqual(store.profile("X")["push"], "unspecified")
            self.assertEqual(store.profile("X")["review_checks"], [])
        self.assertEqual(self.turn("1", "You may push in X.", source="reported")["decision"]["kind"], "reported")
        partial = self.turn("2", "You may push in X. Except on Fridays.")
        self.assertEqual(partial["decision"]["kind"], "clarify")
        self.assertEqual(partial["profile"]["push"], "unspecified")
        custom = self.turn("3", "In repo team/api.v2, check database rollbacks.", known=["team/api.v2"],
                           checks=["database rollbacks"])
        self.assertEqual(custom["decision"]["kind"], "accepted")
        with MemoryStore(self.db, "alex") as store:
            self.assertEqual(store.profile("team/api.v2")["review_checks"], ["database rollbacks"])

    def test_two_writers_cannot_reissue_same_change_request(self):
        with MemoryStore(self.db):
            pass
        def request(_):
            return self.turn("same-turn", "Push this change.", change="abc")
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(request, range(2)))
        self.assertCountEqual([r["decision"]["kind"] for r in results], ["accepted", "duplicate"])

    def test_schema_one_preserves_evidence_without_importing_grants(self):
        with MemoryStore(self.db) as store:
            old = store.note("You may push in X.", kind="fact", key="push")
        with closing(sqlite3.connect(self.db)) as conn, conn:
            conn.execute("DROP TABLE profile_turns")
            conn.execute("PRAGMA user_version=1")
        with MemoryStore(self.db, create=False) as store:
            self.assertEqual(store.export()[0]["id"], old["id"])
            self.assertEqual(store.stats()["schema_version"], SCHEMA_VERSION)
            self.assertEqual(store.profile("X")["push"], "unspecified")
