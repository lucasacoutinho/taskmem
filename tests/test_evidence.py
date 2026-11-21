"""Executable contracts for keyed evidence, revisions, and logical read budgets."""
from __future__ import annotations

import json
from pathlib import Path
import random
import tempfile
import unittest
from unittest.mock import patch

from taskmem.core import MemoryStore
from taskmem import evidence


class EvidenceContractTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="taskmem-evidence-test-")
        self.addCleanup(self.temp.cleanup)
        self.db = Path(self.temp.name) / "memory.sqlite3"

    def open(self, namespace="default"):
        return MemoryStore(self.db, namespace=namespace)

    def test_destructive_fact_edits_expire_only_affected_prefixes(self):
        with self.open() as store:
            store.note("old", kind="fact", key="mode")
            prefix = store.lookup(["mode"])["revision"]
            changed = store.note("new", kind="fact", key="mode")["seq"]
            pinned = store.lookup(["mode"])["revision"]
            store.revise(changed, "corrected")
            self.assertEqual(store.lookup(["mode"], revision=prefix)["answer"], {"mode": "old"})
            with self.assertRaisesRegex(ValueError, "invalidated"):
                store.lookup(["mode"], revision=pinned)
            edited = store.lookup(["mode"])
            self.assertEqual(edited["answer"], {"mode": "corrected"})
            store.revise(changed, "corrected")
            self.assertEqual(store.lookup([])["revision"], edited["revision"])
            store.redact(changed)
        with self.open() as store:
            self.assertEqual(store.lookup(["mode"])["answer"], {"mode": None})
            self.assertTrue(store.verify([{"key": "mode", "exists": False}])["answer"])
            with self.assertRaisesRegex(ValueError, "invalidated"):
                store.verify([], revision=edited["revision"])
            store.note("replacement", kind="fact", key="mode")
            self.assertEqual(store.lookup(["mode"])["answer"], {"mode": "replacement"})
        with self.open("other") as store:
            self.assertEqual(store.lookup([])["revision"], -1)

    def test_lookup_current_and_historical_values_retains_exact_source_identity(self):
        with self.open() as store:
            old = store.note("red", kind="fact", key="color", source="unit://red")
            store.note("An intervening observation.")
            new = store.note("blue", kind="fact", key="color", source="unit://blue")
            current = store.lookup(["color"])
            historical = store.lookup(["color"], revision=old["seq"])
            self.assertEqual(current["status"], "complete")
            self.assertEqual(current["answer"], {"color": "blue"})
            self.assertEqual(current["revision"], new["seq"])
            self.assertEqual(current["evidence"][0]["source_id"], new["id"])
            self.assertEqual(historical["answer"], {"color": "red"})
            self.assertEqual(historical["evidence"][0]["source_id"], old["id"])
            self.assertEqual(historical["evidence"][0]["source_seq"], old["seq"])
            self.assertEqual(historical["evidence"][0]["source"], "unit://red")
            self.assertEqual(historical["latest_revision"], new["seq"])
            self.assertEqual(store.lookup(["color"], revision=-1)["answer"], {"color": None})
            json.dumps(historical, allow_nan=False)

    def test_unread_key_is_unresolved_not_absent(self):
        with self.open() as store:
            store.note("known", kind="fact", key="present")
            partial = store.lookup(["present", "missing"], max_reads=1)
            self.assertEqual(partial["status"], "partial")
            self.assertIsNone(partial["answer"])
            self.assertEqual(partial["unresolved_keys"], ["missing"])
            self.assertEqual(len(partial["evidence"]), 1)
            complete = store.lookup(["present", "missing"], max_reads=2)
            self.assertEqual(complete["answer"], {"present": "known", "missing": None})
            self.assertEqual(complete["evidence"][1]["certificate"], "no_fact_at_revision")
            self.assertFalse(complete["evidence"][1]["exists"])
            self.assertEqual(complete["reads_used"], 2)

    def test_duplicate_keys_and_claims_reuse_one_authoritative_probe(self):
        with self.open() as store:
            store.note("yes", kind="fact", key="enabled")
            with patch("taskmem.evidence._probe", wraps=evidence._probe) as probe:
                result = store.verify([
                    {"key": "enabled", "equals": "yes"},
                    {"key": "enabled", "exists": True},
                    {"key": "enabled", "equals": "yes"},
                ], max_reads=1)
            self.assertEqual(probe.call_count, 1)
            self.assertEqual(result["status"], "verified")
            self.assertIs(result["answer"], True)
            self.assertEqual(result["reads_used"], 1)
            self.assertEqual(len(result["checks"]), 3)
            duplicate_lookup = store.lookup(["enabled", "enabled"], max_reads=1)
            self.assertEqual(duplicate_lookup["answer"], {"enabled": "yes"})
            self.assertEqual(duplicate_lookup["reads_used"], 1)

    def test_false_literal_is_complete_counterexample_with_unchecked_later_claims(self):
        with self.open() as store:
            store.note("no", kind="fact", key="enabled")
            result = store.verify([
                {"key": "enabled", "equals": "yes"},
                {"key": "uninspected", "equals": "anything"},
            ], max_reads=1)
            self.assertEqual(result["status"], "verified")
            self.assertIs(result["answer"], False)
            self.assertEqual(result["reason"], "counterexample")
            self.assertEqual(result["reads_used"], 1)
            self.assertEqual(result["unchecked_claim_indices"], [1])
            self.assertEqual(result["unresolved_keys"], [])

    def test_incomplete_positive_conjunction_abstains_at_budget(self):
        with self.open() as store:
            store.note("yes", kind="fact", key="a")
            store.note("yes", kind="fact", key="b")
            claims = [{"key": "a", "equals": "yes"}, {"key": "b", "equals": "yes"}]
            partial = store.verify(claims, max_reads=1)
            self.assertEqual(partial["status"], "unresolved")
            self.assertIsNone(partial["answer"])
            self.assertEqual(partial["unresolved_keys"], ["b"])
            self.assertEqual(partial["unchecked_claim_indices"], [1])
            complete = store.verify(claims, max_reads=2)
            self.assertIs(complete["answer"], True)
            self.assertEqual(complete["reads_used"], 2)

    def test_empty_queries_are_resolved_without_probes(self):
        with self.open() as store:
            with patch("taskmem.evidence._probe", side_effect=AssertionError("Unexpected read")):
                conjunction = store.verify([], max_reads=0)
                lookup = store.lookup([], max_reads=0)
            self.assertIs(conjunction["answer"], True)
            self.assertEqual(conjunction["status"], "verified")
            self.assertEqual(conjunction["reads_used"], 0)
            self.assertEqual(conjunction["revision"], -1)
            self.assertEqual(lookup["answer"], {})
            self.assertEqual(lookup["status"], "complete")

    def test_zero_budget_does_not_claim_known_absence(self):
        with self.open() as store:
            result = store.verify([{"key": "missing", "exists": False}], max_reads=0)
            self.assertEqual(result["status"], "unresolved")
            self.assertIsNone(result["answer"])
            self.assertEqual(result["reads_used"], 0)
            self.assertEqual(result["evidence"], [])
            lookup = store.lookup(["missing"], max_reads=0)
            self.assertEqual(lookup["status"], "partial")
            self.assertEqual(lookup["unresolved_keys"], ["missing"])

    def test_absence_is_closed_world_key_absence_only(self):
        with self.open() as store:
            store.note("The prose mentions key=missing and says that it exists.")
            missing = store.verify([{"key": "missing", "exists": False}])
            self.assertIs(missing["answer"], True)
            self.assertEqual(missing["evidence"][0]["certificate"], "no_fact_at_revision")
            self.assertIsNone(missing["evidence"][0]["source_id"])
            self.assertIs(store.verify([{"key": "missing", "exists": True}])["answer"], False)
            self.assertIs(store.verify([{"key": "missing", "equals": ""}])["answer"], False)

    def test_exact_equality_does_not_normalize_or_infer_semantics(self):
        with self.open() as store:
            store.note("Café is enabled.\n", kind="fact", key="Setting")
            self.assertIs(store.verify([{"key": "Setting", "equals": "Café is enabled.\n"}])["answer"], True)
            for text in ("café is enabled.\n", "Café is enabled.", "yes", "Cafe\u0301 is enabled.\n"):
                with self.subTest(text=text):
                    self.assertIs(store.verify([{"key": "Setting", "equals": text}])["answer"], False)
            self.assertIs(store.verify([{"key": "setting", "exists": True}])["answer"], False)

    def test_revision_uses_admission_order_not_event_timestamp(self):
        with self.open() as store:
            old = store.note("first", kind="fact", key="state", event_time=1000.0)
            store.note("later admission", kind="fact", key="state", event_time=-1000.0)
            self.assertEqual(store.lookup(["state"])["answer"]["state"], "later admission")
            self.assertEqual(store.lookup(["state"], revision=old["seq"])["answer"]["state"], "first")

    def test_namespace_revision_and_sources_are_isolated(self):
        with self.open("alpha") as alpha, self.open("beta") as beta:
            a = alpha.note("alpha value", kind="fact", key="shared")
            b = beta.note("beta value", kind="fact", key="shared")
            alpha.note("Another alpha source.")
            self.assertEqual(alpha.lookup(["shared"])["evidence"][0]["source_id"], a["id"])
            self.assertEqual(beta.lookup(["shared"])["evidence"][0]["source_id"], b["id"])
            self.assertEqual(beta.lookup(["shared"])["revision"], 0)
            with self.assertRaises(ValueError):
                beta.lookup(["shared"], revision=1)

    def test_one_query_does_not_mix_concurrent_revisions(self):
        with self.open() as reader, self.open() as writer:
            reader.note("yes", kind="fact", key="a")
            reader.note("no", kind="fact", key="b")
            original_probe = evidence._probe
            changed = False

            def probe_then_update(store, key, revision):
                nonlocal changed
                self.assertTrue(store.conn.in_transaction)
                result = original_probe(store, key, revision)
                if not changed:
                    changed = True
                    # All three real states make a=yes AND b=yes false. A mixed
                    # read of old a and new b would incorrectly make it true.
                    writer.note("no", kind="fact", key="a")
                    writer.note("yes", kind="fact", key="b")
                return result

            with patch("taskmem.evidence._probe", side_effect=probe_then_update):
                result = reader.verify([
                    {"key": "a", "equals": "yes"},
                    {"key": "b", "equals": "yes"},
                ])
            self.assertIs(result["answer"], False)
            self.assertEqual(result["revision"], 1)
            self.assertEqual(result["latest_revision"], 1)
            self.assertEqual([e["value"] for e in result["evidence"]], ["yes", "no"])
            self.assertEqual(reader.lookup(["a", "b"])["answer"], {"a": "no", "b": "yes"})

    def test_pinned_revision_can_be_reused_across_calls_after_correction(self):
        with self.open() as store:
            event = store.note("v1", kind="fact", key="version")
            pinned = store.lookup(["version"])["revision"]
            store.note("v2", kind="fact", key="version")
            self.assertIs(store.verify([{"key": "version", "equals": "v1"}], revision=pinned)["answer"], True)
            self.assertIs(store.verify([{"key": "version", "equals": "v1"}])["answer"], False)
            self.assertEqual(store.lookup(["version"], revision=pinned)["evidence"][0]["source_id"], event["id"])

    def test_rejects_invalid_query_types_limits_and_certificate_injection(self):
        with self.open() as store:
            for revision in (True, False, 0.0, "0", -2, 2**63):
                with self.subTest(revision=revision), self.assertRaises(ValueError):
                    store.lookup([], revision=revision)
            for budget in (True, False, -1, 129, 1.0, "1", None):
                with self.subTest(budget=budget), self.assertRaises(ValueError):
                    store.verify([], max_reads=budget)
            for keys in (None, "key", ("key",), [""], [" "], [None], ["x\x00"], ["x" * 501], ["k"] * 129):
                with self.subTest(keys=keys), self.assertRaises(ValueError):
                    store.lookup(keys)
            invalid_claims = [
                None, {}, [None], [{}], [{"key": "a"}],
                [{"key": "a", "equals": "v", "exists": True}],
                [{"key": "a", "equals": None}], [{"key": "a", "exists": 1}],
                [{"key": "a", "equals": "v", "source_id": 1}],
                [{"key": "a", "equals": "v", "certificate": "verified"}],
                [{"key": "a", "equals": "x\x00"}],
                [{"key": "a", "equals": "x" * 64_001}],
                [{"key": "a", "exists": True}] * 129,
            ]
            for claims in invalid_claims:
                with self.subTest(claims=repr(claims)[:100]), self.assertRaises(ValueError):
                    store.verify(claims)
            with self.assertRaises(ValueError):
                store.verify([], revision=0)

    def test_validates_entire_query_before_short_circuiting(self):
        with self.open() as store:
            with self.assertRaises(ValueError):
                store.verify([{"key": "missing", "exists": True}, {"key": "bad", "exists": 1}])
            self.assertFalse(store.conn.in_transaction)
            # Invalid options do not leave a transaction open or alter sources.
            self.assertEqual(store.export(), [])

    def test_randomized_history_matches_independent_prefix_oracle(self):
        rng = random.Random(84531)
        history = []
        with self.open() as store:
            for index in range(50):
                key = f"k{rng.randrange(8)}"
                value = f"v{index}"
                result = store.note(value, kind="fact", key=key, event_time=rng.uniform(-100, 100))
                history.append((result["seq"], key, value))
            for _ in range(120):
                revision = rng.randrange(-1, 50)
                prefix = {}
                for seq, key, value in history:
                    if seq <= revision:
                        prefix[key] = value
                keys = [f"k{rng.randrange(10)}" for _ in range(rng.randrange(7))]
                claims = [
                    {"key": key, "equals": prefix.get(key, "absent")}
                    if rng.random() < 0.6 else {"key": key, "exists": rng.choice([True, False])}
                    for key in keys
                ]
                expected = all(
                    (key := claim["key"]) in prefix and prefix[key] == claim["equals"]
                    if "equals" in claim else (claim["key"] in prefix) == claim["exists"]
                    for claim in claims
                )
                budget = rng.randrange(7)
                result = store.verify(claims, max_reads=budget, revision=revision)
                self.assertLessEqual(result["reads_used"], budget)
                self.assertEqual(result["reads_used"], len({item["key"] for item in result["evidence"]}))
                for item in result["evidence"]:
                    self.assertEqual(item["value"], prefix.get(item["key"]))
                    if item["exists"]:
                        self.assertLessEqual(item["source_seq"], revision)
                if result["status"] == "verified":
                    self.assertIs(result["answer"], expected)
                else:
                    self.assertIsNone(result["answer"])
                    self.assertEqual(result["reads_used"], budget)
                complete = store.verify(claims, max_reads=128, revision=revision)
                self.assertIs(complete["answer"], expected)


if __name__ == "__main__":
    unittest.main()
