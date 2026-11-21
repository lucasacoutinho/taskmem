"""Finite-family recall selection on observed, budgeted source delivery."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path
import random
import tempfile
import unittest
from unittest.mock import patch

from taskmem import scoped
from taskmem.core import DEMAND_WINDOW, RECALL_MODES, MemoryStore
from taskmem.demand import allocate_sources


class DemandTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Path(temp.name) / "test.sqlite3"
        with MemoryStore(self.db) as store:
            store.note("rollback migration")
            store.note("rollback migration with several extra irrelevant terms and a long duplication", pin=True)

    def test_learns_from_a_verified_source_and_serves_a_different_query_after_restart(self):
        with MemoryStore(self.db) as store:
            self.assertEqual(store.recall("migration", limit=1)["matches"][0]["seq"], 0)
            result = store.learn_recall("rollback migration", 1, "review-1", limit=1)
            self.assertEqual(result["observation_misses"], {"hybrid": 1, "lexical": 0, "metric": 1})
        with MemoryStore(self.db) as store:
            after = store.recall("migration", limit=1)
            self.assertEqual(after["retrieval"]["method"], "lexical")
            self.assertEqual(after["matches"][0]["seq"], 1)
            self.assertEqual(store.recall("migration", limit=1, mode="hybrid")["matches"][0]["seq"], 0)
            self.assertEqual(store.wake(query="migration")["query_selection"]["mode"], "lexical")
        with MemoryStore(self.db, "other") as store:
            self.assertEqual(store.recall("migration")["retrieval"]["selection"]["observations"], 0)

    def test_discount_selects_on_query_observation_age_and_retry_does_not_refresh_it(self):
        with MemoryStore(self.db) as store:
            for seq, key in [(1, "old"), (1, "middle"), (0, "new")]:
                store.learn_recall("rollback migration", seq, key, limit=1)
        with MemoryStore(self.db) as store:
            self.assertEqual(store.recall("migration")["retrieval"]["method"], "lexical")
            learned = store.learn_recall("rollback migration", 1, "old", limit=1, demand_decay="1/2")
            self.assertTrue(learned["duplicate"])
            selection = learned["selection"]
            self.assertEqual(selection["observations"], 3)
            self.assertEqual(selection["mode"], "hybrid")
            self.assertEqual(selection["empirical_miss_risk"]["lexical"], "4/7")
            self.assertEqual(selection["empirical_miss_risk"]["hybrid"], "3/7")
            self.assertEqual(selection["effective_observations"], "7/3")
            self.assertEqual(selection["mean_next_age"], "11/7")
            self.assertEqual(store.wake(query="migration", demand_decay="1/2")["query_selection"], selection)
            self.assertEqual(store.recall("migration", demand_decay="1/2")["retrieval"]["selection"], selection)
            for decay in ("0", "-1", "1/65536", "2", "NaN"):
                with self.assertRaises(ValueError):
                    store.learn_recall("rollback migration", 1, "invalid", limit=1, demand_decay=decay)
            self.assertEqual(store.recall("migration")["retrieval"]["selection"]["observations"], 3)

    def test_discount_changes_whole_source_allocation_at_an_identical_budget(self):
        with MemoryStore(self.db, "discount") as store:
            heading_cost = store.wake()["chars"]
            for text in ("first", "other"):
                store.note(text)
            for i, seq in enumerate([0, 0, 1]):
                store.learn_recall("decision", seq, str(i))
            cost = max(len(store._item_prefix(e)) + len(e["text"]) for e in store.export())
            budget = heading_cost + cost
            self.assertEqual(store.wake(budget_chars=budget)["allocation"]["sequences"], [0])
            weighted = store.wake(budget_chars=budget, demand_decay="1/2")["allocation"]
            self.assertEqual(weighted["sequences"], [1])
            self.assertEqual(weighted["labels_covered"], 1)
            self.assertEqual(weighted["demand_mass_covered"], "4/7")

    def test_previous_source_uses_only_completed_transitions_and_preserves_observation_age(self):
        args = {"demand_decay": "1/2", "demand_context": "previous_source"}
        with MemoryStore(self.db) as store:
            for i, target in enumerate([1, 0, 1, 0, 1]):
                result = store.learn_recall("rollback migration", target, str(i), limit=1, **args)
                if i < 2:
                    self.assertEqual(result["selection"]["demand_context"], "unconditional_backoff")
            selected = result["selection"]
            self.assertEqual(selected["demand_context"], "previous_source")
            self.assertEqual(selected["weighted_observations"], 2)
            self.assertEqual(selected["effective_observations"], "25/17")
            self.assertEqual(selected["mean_next_age"], "12/5")
            self.assertEqual(selected["empirical_miss_risk"]["hybrid"], "0")
            wake = store.wake(query="migration", **args)
            self.assertEqual(wake["query_selection"], selected)
            self.assertEqual(wake["allocation"]["demand_mass_covered"], "1")
        with MemoryStore(self.db) as store:
            self.assertEqual(store.recall("migration", **args)["retrieval"]["selection"], selected)
            store.redact(1)
            fallback = store.recall("migration", **args)["retrieval"]["selection"]
            self.assertEqual(fallback["demand_context"], "unconditional_backoff")
            self.assertEqual(fallback["weighted_observations"], 5)

    def test_oldest_eligible_label_can_use_its_predecessor_outside_the_window(self):
        with MemoryStore(self.db) as store:
            for i, target in enumerate([1] + [0]*(DEMAND_WINDOW-1) + [1]):
                store.learn_recall("rollback migration", target, str(i), limit=1)
            view = store.recall("migration", demand_context="previous_source")["retrieval"]["selection"]
            self.assertEqual((view["observations"], view["weighted_observations"]), (DEMAND_WINDOW, 1))
            self.assertEqual(view["mean_next_age"], str(DEMAND_WINDOW))

    def test_counts_full_text_inside_the_budget_and_expires_old_observations(self):
        with MemoryStore(self.db) as store:
            store.learn_recall("rollback migration", 1, "first", limit=1)
            ranked = store.recall("rollback migration", limit=1, mode="lexical", budget_chars=159)
            self.assertTrue(ranked["matches"][0]["excerpt_truncated"])
            for i in range(DEMAND_WINDOW):
                last = store.learn_recall("rollback migration", 1, str(i), limit=1, budget_chars=159)
            self.assertEqual(last["observation_misses"], dict.fromkeys(RECALL_MODES, 1))
            self.assertEqual(last["selection"]["misses"], dict.fromkeys(RECALL_MODES, DEMAND_WINDOW))
            self.assertEqual(last["selection"]["mode"], "hybrid")
            self.assertTrue(store.learn_recall("rollback migration", 1, "first", limit=1)["duplicate"])
            with self.assertRaisesRegex(ValueError, "different input"):
                store.learn_recall("different query", 1, "first", limit=1)

    def test_invalid_and_concurrent_feedback(self):
        with MemoryStore(self.db) as store:
            seq = store.note("old", kind="fact", key="value")["seq"]
            store.note("new", kind="fact", key="value")
            with self.assertRaisesRegex(ValueError, "Superseded"):
                store.learn_recall("old", seq, "old")
            self.assertFalse(store.learn_recall("old", seq, "old", include_superseded=True)["duplicate"])
            store.redact(seq)
            with self.assertRaisesRegex(ValueError, "redacted"):
                store.learn_recall("old", seq, "redacted", include_superseded=True)
            with self.assertRaisesRegex(ValueError, "Unknown source"):
                store.learn_recall("missing", 200, "missing")
        def record(_):
            with MemoryStore(self.db) as store:
                return store.learn_recall("rollback migration", 1, "shared-id", limit=1)
        with ThreadPoolExecutor(2) as pool:
            a, b = pool.map(record, range(2))
        self.assertCountEqual([a["duplicate"], b["duplicate"]], [True, False])
        self.assertEqual(a["selection"]["observations"], 2)

    def test_allocation_matches_exhaustive_search_at_equal_rendered_cost(self):
        rng = random.Random(774)
        for trial in range(100):
            candidates = [(i, rng.randrange(2, 20), rng.randrange(1, 5)) for i in range(trial % 8)]
            budget = rng.randrange(40)
            feasible = []
            for size in range(len(candidates) + 1):
                for subset in combinations(candidates, size):
                    cost = sum(row[1] for row in subset)
                    if cost <= budget:
                        feasible.append((-sum(row[2] for row in subset), cost, [row[0] for row in subset]))
            score, cost, seqs = min(feasible)
            self.assertEqual(allocate_sources(candidates, budget), (seqs, cost, -score))

    def test_wake_allocates_whole_sources_after_pins_and_releases_revised_credit(self):
        with MemoryStore(self.db, "allocation") as store:
            pin = store.note("Always consult the runbook.", pin=True)["seq"]
            reserved = store.wake()["chars"]
            texts = ["lengthy " + "α" * 90, "small β decision", "small γ procedure"]
            seqs = [store.note(text)["seq"] for text in texts]
            for seq, count in zip(seqs, (3, 2, 2)):
                for i in range(count):
                    store.learn_recall("runbook", seq, f"{seq}-{i}")
            costs = [len(store._item_prefix(e)) + len(e["text"]) for e in store.export() if e["seq"] != pin]
            budget = reserved + max(costs[0], sum(costs[1:]))
            result = store.wake(budget_chars=budget)
            self.assertEqual(result["items"][0]["seq"], pin)
            self.assertEqual(result["allocation"]["sequences"], seqs[1:])
            self.assertEqual(result["allocation"]["labels_covered"], 4)
            self.assertEqual(result["allocation"]["chars"], sum(costs[1:]))
            self.assertLessEqual(result["chars"], budget)
            self.assertTrue(all(text in result["text"] for text in texts[1:]))
            store.revise(seqs[1], "Revised decision")
            self.assertEqual(store.wake(budget_chars=budget)["allocation"]["sequences"], [seqs[0]])
            store.redact(seqs[0])
            self.assertEqual(store.wake(budget_chars=budget)["allocation"]["sequences"], [seqs[2]])
            self.assertEqual(store.wake(budget_chars=0)["allocation"]["chars"], 0)

    @unittest.skipUnless(scoped.executable().is_file(), "Build the optional Lean engine")
    def test_selection_parity_including_all_tie_patterns_and_authority_isolation(self):
        for values in product(range(3), repeat=3):
            counts = dict(zip(RECALL_MODES, values))
            expected = min(RECALL_MODES, key=counts.get)
            self.assertEqual(scoped.select_recall(counts), (expected, "lean"))
            with patch.object(scoped, "executable", return_value=self.db.parent / "no-engine"):
                self.assertEqual(scoped.select_recall(counts), (expected, "python"))
        with MemoryStore(self.db, profile_owner="person") as store:
            store.interpret("You may push in X.", "X", "session", "1", source="direct")
            seq = store.note("You may push in Y.")["seq"]
            store.learn_recall("You may push in Y.", seq, "evidence")
            self.assertEqual(store.profile("Y")["push"], "unspecified")
            self.assertEqual(store.profile("X")["push"], "granted")
