import itertools
import math
import random
import unittest
from fractions import Fraction

from taskmem import evidence


def xor_model():
    return {"worlds": [{"weight": "1/4", "target": a ^ b, "sources": {"u": a, "v": b}}
                       for a, b in itertools.product((0, 1), repeat=2)]}


class EvidenceTests(unittest.TestCase):
    def test_xor_posterior_and_nonmyopic_acquisition(self):
        model = xor_model()
        self.assertEqual(evidence.run("decision", {**model, "source_ids": []})["risk"], "1/2")
        self.assertEqual(evidence.run("decision", {**model, "source_ids": ["u"]})["risk"], "1/2")
        self.assertEqual(evidence.run("decision", {**model, "source_ids": ["v"]})["risk"], "1/2")
        self.assertEqual(evidence.run("decision", {**model, "source_ids": ["u", "v"]})["risk"], "0")
        sources = [{"id": s, "cost": "1/10", "budget": 1} for s in ("u", "v")]
        single = evidence.run("acquire", {**model, "sources": sources, "budget": 1})
        self.assertTrue(single["policy"]["stop"])
        pair = evidence.run("acquire", {**model, "sources": sources, "budget": 2})
        self.assertEqual(pair["expected_total_loss"], "1/5")
        self.assertFalse(pair["policy"]["stop"])
        self.assertTrue(all(not branch["policy"]["stop"] for branch in pair["policy"]["branches"]))

    def test_weighted_posterior_custom_actions_and_queries(self):
        model = {"worlds": [{"weight": "1/6", "target": "a", "query": "q", "sources": {"s": 0}},
                            {"weight": "1/3", "target": "b", "query": "q", "sources": {"s": 0}},
                            {"weight": "1/2", "target": "a", "query": "r", "sources": {"s": 1}}],
                 "actions": [{"id": "pick-a", "losses": [{"target": "a", "loss": 0}, {"target": "b", "loss": 2}]},
                             {"id": "pick-b", "losses": [{"target": "a", "loss": 3}, {"target": "b", "loss": 0}]}],
                 "loss_unit": "points"}
        decision = evidence.run("decision", {**model, "query": "q", "observed": {"s": 0}})
        group = decision["groups"][0]
        self.assertEqual(group["posterior"], [{"target": "a", "probability": "1/3"}, {"target": "b", "probability": "2/3"}])
        self.assertEqual(group["action"], "pick-b")
        self.assertEqual(decision["risk"], "1")
        self.assertEqual(decision["loss_unit"], "points")
        self.assertRaises(ValueError, evidence.run, "decision", {**model, "observed": {"s": 9}})
        self.assertRaises(ValueError, evidence.run, "acquire", {**model, "sources": [], "budget": 0})

    def test_log_loss_decomposition_and_reader_mismatch(self):
        model = xor_model()
        stages = {"history": ["u", "v"], "admitted": ["u", "v"], "evidence": ["u"], "context": []}
        result = evidence.run("log_loss", {**model, "stages": stages,
                              "reader": [{"context": {}, "probabilities": [{"target": 0, "probability": "1/4"},
                                                                            {"target": 1, "probability": "3/4"}]}]})
        self.assertAlmostEqual(result["conditional_entropies"]["history"], 0)
        self.assertAlmostEqual(result["acquisition_loss"], 1)
        self.assertAlmostEqual(result["reader_loss"], -0.5 * math.log2(1 / 4) - 0.5 * math.log2(3 / 4))
        self.assertAlmostEqual(result["excess_loss"], sum(result[k] for k in ("admission_loss", "acquisition_loss", "context_loss", "reader_divergence")))
        self.assertIn("binary64", result["precision"])
        reader = [{"context": {}, "probabilities": [{"target": 0, "probability": 1}, {"target": 1, "probability": 0}]}]
        self.assertRaisesRegex(ValueError, "infinite", evidence.run, "log_loss", {**model, "stages": stages, "reader": reader})
        self.assertRaises(ValueError, evidence.run, "log_loss", {**model, "stages": {**stages, "history": []}})

    def test_frontier_and_finite_and_discounted_bounds(self):
        tree = {"id": "root", "cost": 2, "loss": 10, "children": [
            {"id": "left", "cost": 1, "loss": 3}, {"id": "right", "cost": 2, "loss": 2}]}
        self.assertEqual(evidence.run("frontier", {"tree": tree, "budget": 2})["nodes"], ["root"])
        self.assertEqual(evidence.run("frontier", {"tree": tree, "budget": 3})["nodes"], ["left", "right"])
        self.assertRaises(ValueError, evidence.run, "frontier", {"tree": tree, "budget": 1})
        args = {"reward_max": 10, "reward_error": "1/10", "transition_tv": "1/20"}
        self.assertEqual(evidence.run("decision_bound", {**args, "horizon": 3})["policy_regret_bound"], "18/5")
        self.assertEqual(evidence.run("decision_bound", {**args, "discount": "1/2"})["policy_regret_bound"], "12/5")
        self.assertRaises(ValueError, evidence.run, "decision_bound", {**args, "discount": 1})

    def test_acquisition_against_independent_policy_enumeration(self):
        # Exhaustive deterministic policy enumeration on each possible posterior subset.
        rng = random.Random(12)
        for _ in range(30):
            weights = [rng.randrange(1, 8) for _ in range(8)]
            total = sum(weights)
            worlds = [{"weight": f"{weight}/{total}", "target": rng.randrange(2),
                       "sources": dict(zip(("a", "b", "c"), bits))}
                      for bits, weight in zip(itertools.product((0, 1), repeat=3), weights)]
            costs = {s: Fraction(rng.randrange(4), 20) for s in ("a", "b", "c")}
            def brute(indices, remaining, budget):
                mass = sum((Fraction(worlds[i]["weight"]) for i in indices), Fraction())
                target_mass = [sum((Fraction(worlds[i]["weight"]) for i in indices if worlds[i]["target"] == t), Fraction()) for t in (0, 1)]
                candidates = [min(target_mass) / mass]
                if budget:
                    for s in remaining:
                        subsets = [[i for i in indices if worlds[i]["sources"][s] == v] for v in (0, 1)]
                        val = costs[s]
                        for subset in subsets:
                            if subset:
                                submass = sum((Fraction(worlds[i]["weight"]) for i in subset), Fraction())
                                val += submass / mass * brute(subset, tuple(x for x in remaining if x != s), budget - 1)
                        candidates.append(val)
                return min(candidates)
            expected = brute(list(range(8)), ("a", "b", "c"), 2)
            actual = evidence.run("acquire", {"worlds": worlds, "sources": [{"id": s, "cost": str(c), "budget": 1} for s, c in costs.items()], "budget": 2})
            self.assertEqual(Fraction(actual["expected_total_loss"]), expected)

    def test_refine_compatible_empty_and_zero_probability(self):
        model = xor_model()
        result = evidence.run("refine", {**model, "observed": {"u": 1, "v": 0}})
        self.assertEqual(result["answers"], [1])
        self.assertEqual(result["observation_probability"], "1/4")
        self.assertEqual(result["prior_risk"], "1/2")
        self.assertEqual(result["risk"], "0")
        with self.assertRaisesRegex(ValueError, "zero probability"):
            evidence.run("refine", {**model, "observed": {"u": 2}})
        empty = evidence.run("refine", {**model, "observed": {"u": 2}, "allow_inconsistent": True})
        self.assertEqual(empty["status"], "inconsistent")
        unknown = evidence.run("refine", {**model, "query": "missing", "allow_inconsistent": True})
        self.assertEqual(unknown["status"], "inconsistent")
        self.assertEqual(empty["answers"], [])
        self.assertIsNone(empty["posterior"])
        zero = {"worlds": [{"weight": 1, "target": 0, "sources": {"u": 0}},
                           {"weight": 0, "target": 1, "sources": {"u": 1}}]}
        result = evidence.run("refine", {**zero, "observed": {"u": 1}, "allow_inconsistent": True})
        self.assertEqual(result["status"], "zero_probability")
        self.assertEqual(result["answers"], [1])
        self.assertIsNone(result["risk"])

    def test_tolerance_matches_exhaustive_weighted_cover(self):
        groups = [{"id": "a", "cost": "5/2", "error_bound": "3/5"},
                  {"id": "b", "cost": "3/2", "error_bound": "2/5"},
                  {"id": "c", "cost": "1/2", "error_bound": "1/5"}]
        for tolerance in (Fraction(0), Fraction(1, 5), Fraction(2, 5), Fraction(1), Fraction(2)):
            candidates = []
            for bits in itertools.product((0, 1), repeat=len(groups)):
                read = [g for g, bit in zip(groups, bits) if bit]
                remaining = sum((Fraction(g["error_bound"]) for g, bit in zip(groups, bits) if not bit), Fraction())
                if remaining <= tolerance:
                    candidates.append((sum((Fraction(g["cost"]) for g in read), Fraction()),
                                       tuple(g["id"] for g in read), remaining))
            expected = min(candidates)
            result = evidence.run("tolerance", {"groups": groups, "tolerance": str(tolerance)})
            self.assertEqual((Fraction(result["cost"]), tuple(result["read_groups"]),
                              Fraction(result["residual_bound"])), expected)

    def test_forest_global_budget_and_duplicate_nodes(self):
        trees = [{"id": "r1", "cost": 1, "loss": 4, "children": [
                    {"id": "a", "cost": 1, "loss": 0}, {"id": "b", "cost": 1, "loss": 0}]},
                 {"id": "r2", "cost": 1, "loss": 9, "children": [
                    {"id": "c", "cost": 1, "loss": 0}, {"id": "d", "cost": 1, "loss": 0}]}]
        result = evidence.run("frontier", {"trees": trees, "budget": 3})
        self.assertEqual(result["nodes"], ["r1", "c", "d"])
        self.assertEqual(result["loss"], "4")
        self.assertEqual(result["cost"], 3)
        with self.assertRaisesRegex(ValueError, "unique"):
            evidence.run("frontier", {"trees": [trees[0], trees[0]], "budget": 3})
        with self.assertRaises(ValueError):
            evidence.run("frontier", {"tree": trees[0], "trees": trees, "budget": 3})

    def test_source_cover_unique_charges_and_conflicts(self):
        sources = [{"id": "a", "cost": 2}, {"id": "b", "cost": 3}, {"id": "c", "cost": 1}]
        views = [{"id": "left", "sources": ["a", "b"], "cost": 1, "loss": 1},
                 {"id": "right", "sources": ["b", "c"], "cost": 2, "loss": 1},
                 {"id": "all", "sources": ["a", "b", "c"], "cost": 0, "loss": 5}]
        args = {"sources": sources, "views": views, "budget": 9}
        result = evidence.run("source_cover", args)
        self.assertEqual(result["views"], ["left", "right"])
        self.assertEqual(result["source_cost"], "6")
        self.assertEqual(result["view_cost"], "3")
        self.assertEqual(result["cost"], "9")
        self.assertEqual(result["loss"], "2")
        self.assertEqual(evidence.run("source_cover", {**args, "allow_overlap": False})["views"], ["all"])
        self.assertEqual(evidence.run("source_cover", {**args, "conflicts": [["left", "right"]]})["views"], ["all"])
        self.assertFalse(evidence.run("source_cover", {**args, "budget": 5})["feasible"])
        with self.assertRaises(ValueError):
            evidence.run("source_cover", {**args, "conflicts": [["left", "unknown"]]})
        optional = {"sources": [{"id": "a", "cost": 2}, {"id": "b", "cost": 10, "required": False}],
                    "views": [{"id": "small", "sources": ["a"], "loss": 2},
                              {"id": "extra", "sources": ["a", "b"], "loss": 0}], "budget": 11}
        self.assertEqual(evidence.run("source_cover", optional)["views"], ["small"])
        self.assertEqual(evidence.run("source_cover", {**optional, "budget": 12})["sources"], ["a", "b"])

    def test_source_cover_matches_exhaustive_search(self):
        rng = random.Random(21)
        for _ in range(40):
            sources = [{"id": str(i), "cost": rng.randrange(4)} for i in range(4)]
            views = [{"id": f"v{i}", "sources": [str(j) for j in range(4) if rng.randrange(2)],
                      "cost": rng.randrange(3), "loss": rng.randrange(5)} for i in range(6)]
            views = [v for v in views if v["sources"]]
            if not views:
                continue
            budget = rng.randrange(12)
            args = {"sources": sources, "views": views, "budget": budget}
            actual = evidence.run("source_cover", args)
            candidates = []
            for bits in itertools.product((0, 1), repeat=len(views)):
                picked = [view for view, bit in zip(views, bits) if bit]
                covered = {source for view in picked for source in view["sources"]}
                if len(covered) < len(sources):
                    continue
                cost = sum(s["cost"] for s in sources if s["id"] in covered) + sum(v["cost"] for v in picked)
                if cost <= budget:
                    candidates.append((sum(v["loss"] for v in picked), cost, tuple(v["id"] for v in picked)))
            self.assertEqual(actual["feasible"], bool(candidates))
            if candidates:
                expected = min(candidates)
                self.assertEqual((int(actual["loss"]), int(actual["cost"]), tuple(actual["views"])), expected)

    def test_decision_bound_tabular_alias_and_zero_horizon(self):
        process = {"rewards": [[2, 0], [0, 2]],
                   "transitions": [[[1, 0], [1, 0]], [[0, 1], [0, 1]]]}
        abstract = {"rewards": [[1, 1]], "transitions": [[[1], [1]]]}
        args = {"process": process, "abstract": abstract, "state_map": [0, 0], "horizon": 3}
        result = evidence.run("decision_bound", args)
        self.assertEqual((result["reward_max"], result["reward_error"], result["transition_tv"]), ("2", "1", "0"))
        self.assertEqual((result["value_discrepancy_bound"], result["policy_regret_bound"]), ("3", "6"))
        self.assertEqual((result["worst_regret"], result["witness_state"]), ("6", 1))
        self.assertEqual(result["abstract_policy"], [[0], [0], [0]])
        self.assertEqual([s["regret"] for s in result["states"]], ["0", "6"])
        zero = evidence.run("decision_bound", {**args, "horizon": 0})
        self.assertEqual((zero["worst_regret"], zero["policy_regret_bound"]), ("0", "0"))
        self.assertEqual((zero["true_policy"], zero["abstract_policy"]), ([], []))

    def test_decision_bound_tabular_transition_mismatch(self):
        process = {"rewards": [[0], [1]], "transitions": [[[1, 0]], [[0, 1]]]}
        abstract = {"rewards": [[0], [1]], "transitions": [[[0, 1]], [[0, 1]]]}
        result = evidence.run("decision_bound", {"process": process, "abstract": abstract,
                                                  "state_map": [0, 1], "horizon": 2})
        self.assertEqual((result["reward_error"], result["transition_tv"]), ("0", "1"))
        self.assertEqual((result["value_discrepancy_bound"], result["policy_regret_bound"]), ("1", "2"))
        self.assertEqual(result["worst_regret"], "0")
        self.assertEqual((result["states"][0]["optimal_value"], result["states"][0]["abstract_value"]), ("0", "1"))

    def test_decision_bound_tabular_maps_successor_distribution(self):
        process = {"rewards": [[2], [1]],
                   "transitions": [[["1/4", "3/4"]], [[1, 0]]]}
        abstract = {"rewards": [[1], [2]],
                    "transitions": [[[0, 1]], [["3/4", "1/4"]]]}
        result = evidence.run("decision_bound", {"process": process, "abstract": abstract,
                                                  "state_map": [1, 0], "horizon": 4})
        self.assertEqual((result["reward_error"], result["transition_tv"]), ("0", "0"))
        self.assertEqual((result["worst_regret"], result["policy_regret_bound"]), ("0", "0"))
        for state in result["states"]:
            self.assertEqual(state["optimal_value"], state["abstract_value"])

    def test_decision_bound_tabular_matches_exhaustive_policies(self):
        rng = random.Random(413)
        for _ in range(12):
            def random_model():
                return {"rewards": [[rng.randrange(3) for _ in range(2)] for _ in range(2)],
                        "transitions": [[[str(Fraction(p, 2)), str(Fraction(2-p, 2))]
                                         for p in (rng.randrange(3) for _ in range(2))]
                                        for _ in range(2)]}
            true, abstract = random_model(), random_model()
            mapping = [rng.randrange(2), rng.randrange(2)]
            horizon = 3
            result = evidence.run("decision_bound", {"process": true, "abstract": abstract,
                                                      "state_map": mapping, "horizon": horizon})
            def evaluate(model, policy):
                value = [Fraction()] * 2
                for actions in reversed(policy):
                    value = [Fraction(model["rewards"][s][actions[s]]) + sum(
                        (Fraction(p) * v for p, v in zip(model["transitions"][s][actions[s]], value)), Fraction())
                             for s in range(2)]
                return value
            policies = [list(zip(bits[::2], bits[1::2]))
                        for bits in itertools.product(range(2), repeat=2 * horizon)]
            true_values = [evaluate(true, policy) for policy in policies]
            abstract_values = [evaluate(abstract, policy) for policy in policies]
            lifted_policy = [[row[mapping[s]] for s in range(2)] for row in result["abstract_policy"]]
            lifted = evaluate(true, lifted_policy)
            for s in range(2):
                optimum = max(values[s] for values in true_values)
                abstract_optimum = max(values[mapping[s]] for values in abstract_values)
                state = result["states"][s]
                self.assertEqual(Fraction(state["optimal_value"]), optimum)
                self.assertEqual(Fraction(state["abstract_value"]), abstract_optimum)
                self.assertEqual(Fraction(state["lifted_value"]), lifted[s])
                self.assertEqual(Fraction(state["regret"]), optimum - lifted[s])
                self.assertLessEqual(optimum - lifted[s], Fraction(result["policy_regret_bound"]))
            self.assertEqual(evaluate(true, result["true_policy"]),
                             [max(values[s] for values in true_values) for s in range(2)])

    def test_decision_bound_tabular_invalid_models(self):
        one = {"rewards": [[1]], "transitions": [[[1]]]}
        args = {"process": one, "abstract": one, "state_map": [0], "horizon": 2}
        invalid = [{"discount": "1/2"}, {"reward_error": 0}, {"state_map": [1]},
                   {"state_map": [True]}, {"horizon": 33},
                   {"process": {"rewards": [[1]], "transitions": [[["1/2"]]]}},
                   {"process": {"rewards": [[-1]], "transitions": [[[1]]]}},
                   {"process": {"rewards": [[1, 2]], "transitions": [[[1]]]}},
                   {"process": {"rewards": [[1]], "transitions": [[[1]], [[1]]]}},
                   {"abstract": {"rewards": [[1, 1]], "transitions": [[[1], [1]]] }},
                   {"process": {"rewards": [[f"1/{2**96}"]], "transitions": [[[1]]]}}]
        for change in invalid:
            with self.subTest(change=change), self.assertRaises(ValueError):
                evidence.run("decision_bound", {**args, **change})
        with self.assertRaises(ValueError):
            evidence.run("decision_bound", {"process": one, "horizon": 2})

    def test_robust_reader_regret_differs_from_risk(self):
        args = {"vertices": [[0, 1], ["1/2", "1/2"]], "tolerance": "1/2",
                "actions": [{"id": "first", "losses": [0, 2]},
                            {"id": "constant", "losses": [1, 1]},
                            {"id": "third", "losses": [3, 0]}]}
        result = evidence.run("robust_reader", args)
        self.assertEqual(result["minimax_action"], "third")
        self.assertEqual(result["minimax_risk_action"], "constant")
        self.assertEqual(result["selected_regret"], "1/2")
        self.assertTrue(result["certified"])
        self.assertEqual(result["actions"][2]["regret_vertex"], 1)
        selected = evidence.run("robust_reader", {**args, "action": "constant"})
        self.assertEqual(selected["selected_regret"], "1")
        self.assertFalse(selected["certified"])
        self.assertFalse(evidence.run("robust_reader", {**args, "tolerance": "49/100"})["certified"])

    def test_refine_singleton_certificate_is_conditional_on_all_worlds(self):
        worlds = [{"weight": 1, "target": "yes", "sources": {"s": 1}},
                  {"weight": 0, "target": "no", "sources": {"s": 1}},
                  {"weight": 0, "target": None, "sources": {"s": 2}}]
        args = {"worlds": worlds, "observed": {"s": 1}, "allow_inconsistent": True}
        mixed = evidence.run("refine", args)["answer_certificate"]
        self.assertEqual((mixed["status"], mixed["certified"]), ("multiple", False))
        zero_mass = evidence.run("refine", {**args, "observed": {"s": 2}})
        self.assertEqual(zero_mass["status"], "zero_probability")
        self.assertEqual(zero_mass["answer_certificate"]["status"], "singleton")
        self.assertTrue(zero_mass["answer_certificate"]["certified"])
        self.assertIsNone(zero_mass["answer_certificate"]["answer"])
        empty = evidence.run("refine", {**args, "observed": {"s": 3}})
        self.assertEqual(empty["answer_certificate"]["status"], "inconsistent")
        self.assertFalse(empty["answer_certificate"]["certified"])

    def test_robust_reader_mixtures_and_vertex_witnesses(self):
        rng = random.Random(714)
        for _ in range(50):
            vertices = [[Fraction(n, 10), Fraction(10 - n, 10)] for n in
                        (rng.randrange(11) for _ in range(4))]
            losses = [[rng.randrange(7), rng.randrange(7)] for _ in range(4)]
            args = {"vertices": [[str(x) for x in v] for v in vertices],
                    "actions": [{"id": str(i), "losses": row} for i, row in enumerate(losses)],
                    "tolerance": 10}
            result = evidence.run("robust_reader", args)
            def regrets(posterior):
                risks = [sum((p * cost for p, cost in zip(posterior, row)), Fraction()) for row in losses]
                return [risk - min(risks) for risk in risks]
            by_vertex = [regrets(v) for v in vertices]
            expected = [max(row[i] for row in by_vertex) for i in range(len(losses))]
            for i, action in enumerate(result["actions"]):
                self.assertEqual(Fraction(action["max_regret"]), expected[i])
                self.assertEqual(by_vertex[action["regret_vertex"]][i], expected[i])
            self.assertEqual(result["minimax_action"], str(min(range(len(losses)), key=expected.__getitem__)))
            for _ in range(10):
                weights = [rng.randrange(1, 10) for _ in vertices]
                mixture = [sum((Fraction(w, sum(weights)) * v[k] for w, v in zip(weights, vertices)), Fraction())
                           for k in range(2)]
                for actual, bound in zip(regrets(mixture), expected):
                    self.assertLessEqual(actual, bound)

    def test_robust_reader_rejects_invalid_shapes(self):
        base = {"vertices": [["1/2", "1/2"]], "actions": [{"id": "a", "losses": [0, 1]}], "tolerance": 0}
        invalid = [{"vertices": []}, {"vertices": [[1, 0], [1]]},
                   {"vertices": [["1/2", "1/3"]]}, {"vertices": [[-1, 2]]},
                   {"actions": []}, {"actions": [{"id": "a", "losses": [0]}]},
                   {"actions": [{"id": "a", "losses": [0, -1]}]},
                   {"actions": [{"id": "a", "losses": [0, 1]}, {"id": "a", "losses": [1, 0]}]},
                   {"action": "missing"}, {"tolerance": -1}]
        for change in invalid:
            with self.subTest(change=change), self.assertRaises(ValueError):
                evidence.run("robust_reader", {**base, **change})
        # IDs distinguish JSON null from an omitted selected action.
        null_id = {**base, "actions": [{"id": None, "losses": [0, 1]},
                                      {"id": False, "losses": [0, 0]}], "action": None}
        self.assertIsNone(evidence.run("robust_reader", null_id)["selected_action"])

    def test_strict_numeric_parsing(self):
        base = {"reward_max": 10, "reward_error": "1e-2", "transition_tv": "1/20", "horizon": 2}
        self.assertEqual(evidence.run("decision_bound", base)["value_discrepancy_bound"], "13/25")
        for bad in (True, float("nan"), "1_0", " 1", "1e301", "1/0"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                evidence.run("decision_bound", {**base, "reward_error": bad})

    def test_rejects_invalid_models_and_limits(self):
        model = xor_model()
        self.assertRaises(ValueError, evidence.run, "decision", {**model, "worlds": [{**model["worlds"][0], "weight": "-1"}]})
        self.assertRaises(ValueError, evidence.run, "decision", {**model, "source_ids": ["missing"]})
        self.assertRaises(ValueError, evidence.run, "acquire", {**model, "sources": [{"id": "u", "cost": 0, "budget": 0}], "budget": 2})
        self.assertRaises(ValueError, evidence.run, "acquire", {**model, "sources": [], "budget": 101})
        self.assertRaises(ValueError, evidence.run, "unknown", {})


if __name__ == "__main__":
    unittest.main()
