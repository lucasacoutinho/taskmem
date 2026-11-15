import copy
import json
import math
import random
import unittest

from taskmem.features import distance, embed, encoder_fingerprint, squared_distance, validate_vector
from taskmem.prototypes import build_snapshot, metric_search


def records(vectors, times=None):
    return [{"id": i + 1, "text": f"source {i + 1}",
             "created_at": 0.0 if times is None else times[i], "vector": vector}
            for i, vector in enumerate(vectors)]


class FeatureTests(unittest.TestCase):
    def test_fingerprint_and_normalization(self):
        self.assertEqual(embed("ALPHA beta"), embed("alpha BETA"))
        self.assertEqual(embed("Ａlpha"), embed("Alpha"))
        self.assertEqual(encoder_fingerprint(), encoder_fingerprint())
        self.assertNotEqual(encoder_fingerprint(128), encoder_fingerprint(64))
        for text in ("hello world", "repeated " * 100, "café 東京 42"):
            vector = embed(text)
            self.assertEqual(len(vector), 128)
            self.assertTrue(all(math.isfinite(x) for x in vector))
            self.assertAlmostEqual(math.hypot(*vector), 1.0)
        self.assertEqual(embed("... !"), [0.0] * 128)
        self.assertEqual(distance([0, 0], [3, 4]), 5.0)
        self.assertEqual(squared_distance([0, 0], [3, 4]), 25.0)

    def test_reject_invalid_vectors_and_config(self):
        for vector in ([], [math.inf], [math.nan], [True], ["1"], None):
            with self.assertRaises(ValueError):
                validate_vector(vector)
        for dim in (0, -1, 2.0, True):
            with self.assertRaises(ValueError):
                embed("x", dim)
        with self.assertRaises(ValueError):
            distance([1.0], [1.0, 2.0])
        with self.assertRaises(ValueError):
            squared_distance([1e308], [-1e308])


class PrototypeTests(unittest.TestCase):
    def test_empty_identical_and_k_larger_than_sources(self):
        empty = build_snapshot([], k=8)
        self.assertEqual(empty["clusters"], [])
        self.assertTrue(metric_search(empty, [0.0])["exact"])
        self.assertEqual(metric_search(empty, [0.0])["matches"], [])
        same = build_snapshot(records([[1, 2]] * 5), k=10)
        self.assertEqual(same["config"]["effective_k"], 1)
        self.assertEqual(same["clusters"][0]["radius"], 0.0)
        result = metric_search(same, [1, 2], k=3)
        self.assertEqual([item["id"] for item in result["matches"]], [1, 2, 3])
        self.assertTrue(result["exact"])
        self.assertTrue(metric_search(same, [0, 0], k=0, max_groups=0)["exact"])
        self.assertFalse(metric_search(same, [0, 0], k=1, max_groups=0)["exact"])
        self.assertEqual(len(metric_search(same, [0, 0], k=20)["matches"]), 5)

    def test_reproducibility_json_and_input_not_mutated(self):
        source = records([[i / 9, (i % 3) / 3] for i in range(12)])
        original = copy.deepcopy(source)
        first = build_snapshot(source, k=4, seed=17, epochs=5, batch_size=3)
        second = build_snapshot(list(reversed(source)), k=4, seed=17, epochs=5, batch_size=3)
        self.assertEqual(first, second)
        self.assertEqual(source, original)
        restored = json.loads(json.dumps(first, allow_nan=False))
        self.assertEqual(metric_search(first, [0.3, 0.4]), metric_search(restored, [0.3, 0.4]))

    def test_partition_radius_and_fresh_temporal_moments(self):
        source = records([[0, 0], [1, 0], [4, 1], [6, 2], [8, -1]],
                         [0, 43200, 86400, 172800, 259200])
        snapshot = build_snapshot(source, k=3, seed=2, now=259200, epochs=4, batch_size=2)
        by_id = {record["id"]: record for record in source}
        ids = [identifier for group in snapshot["clusters"] for identifier in group["member_ids"]]
        self.assertEqual(sorted(ids), sorted(by_id))
        self.assertEqual(len(ids), len(set(ids)))
        for group in snapshot["clusters"]:
            for identifier in group["member_ids"]:
                self.assertLessEqual(distance(by_id[identifier]["vector"], group["center"]), group["radius"])
        for view in snapshot["views"]:
            decay = view["decay_seconds"]
            weights = {r["id"]: 1.0 if decay is None else math.exp(-(259200-r["created_at"])/decay)
                       for r in source}
            direct_j = 0.0
            for group, stats in zip(snapshot["clusters"], view["clusters"]):
                members = group["member_ids"]
                n = math.fsum(weights[i] for i in members)
                s = [math.fsum(weights[i] * by_id[i]["vector"][d] for i in members) for d in range(2)]
                q = math.fsum(weights[i] * math.fsum(x*x for x in by_id[i]["vector"]) for i in members)
                self.assertAlmostEqual(stats["weight_sum"], n)
                for got, want in zip(stats["sum"], s):
                    self.assertAlmostEqual(got, want)
                self.assertAlmostEqual(stats["sum_sq"], q)
                self.assertAlmostEqual(stats["distortion_sum"], q-math.fsum(x*x for x in s)/n)
                direct_j += sum(weights[i] * squared_distance(by_id[i]["vector"], stats["centroid"])
                                for i in members)
            self.assertAlmostEqual(view["distortion"], direct_j / sum(weights.values()))
        uniform = next(view for view in snapshot["views"] if view["decay_seconds"] is None)
        self.assertEqual(uniform["total_weight"], len(source))
        self.assertFalse(snapshot["certificate"]["optimizer_statistics_are_event_moments"])

    def test_underflow_future_dates_and_optimizer_clock_separation(self):
        source = records([[0.0], [2.0], [4.0]], [0.0, 86400.0, 172800.0])
        old = build_snapshot(source, k=1, now=1e30, alpha=0.1)
        recent = build_snapshot(source, k=1, now=172800.0, alpha=0.9)
        for a, b in zip(old["views"], recent["views"]):
            self.assertGreater(a["total_weight"], 0.0)
            self.assertAlmostEqual(a["distortion"], b["distortion"])
            self.assertAlmostEqual(a["clusters"][0]["weight_sum"], b["clusters"][0]["weight_sum"])
        json.dumps(old, allow_nan=False)
        future = build_snapshot(source, k=1, now=-1)
        self.assertTrue(all(view["total_weight"] == 3 for view in future["views"]))
        individual_underflow = build_snapshot(records([[0.0], [1.0]], [0.0, 1e9]), k=2, now=1e9)
        self.assertEqual(individual_underflow["views"][0]["total_weight"], 1.0)
        self.assertTrue(any(cluster["centroid"] is None for cluster in individual_underflow["views"][0]["clusters"]))
        json.dumps(individual_underflow, allow_nan=False)

    def test_lipschitz_smooth_and_affine_certificates(self):
        source = records([[-3, 1], [-1, 2], [0, -1], [1, 3], [2, 0], [4, -2]])
        snapshot = build_snapshot(source, k=2, now=0, seed=6)
        view = next(view for view in snapshot["views"] if view["decay_seconds"] is None)
        n = len(source)
        # Norm is one-Lipschitz; ||z||^2 / 2 has Hessian operator norm one.
        norm_exact = sum(math.hypot(*r["vector"]) for r in source) / n
        norm_approx = sum(c["weight_sum"] * math.hypot(*c["centroid"]) for c in view["clusters"]) / n
        self.assertLessEqual(abs(norm_exact-norm_approx), math.sqrt(view["distortion"]) + 1e-12)
        quadratic_exact = sum(sum(x*x for x in r["vector"]) / 2 for r in source) / n
        quadratic_approx = sum(c["weight_sum"] * sum(x*x for x in c["centroid"]) / 2
                               for c in view["clusters"]) / n
        self.assertAlmostEqual(quadratic_exact-quadratic_approx, view["distortion"] / 2)
        affine_exact = sum(3*r["vector"][0]-2*r["vector"][1]+7 for r in source) / n
        affine_approx = sum(c["weight_sum"] * (3*c["centroid"][0]-2*c["centroid"][1]+7)
                            for c in view["clusters"]) / n
        self.assertAlmostEqual(affine_exact, affine_approx)

    def test_metric_search_matches_exhaustive_for_random_and_tied_data(self):
        rng = random.Random(193)
        for trial in range(12):
            vectors = [[rng.randrange(-5, 6) / 5 for _ in range(4)] for _ in range(29)]
            vectors += [vectors[0], vectors[0]]
            source = records(vectors)
            snapshot = build_snapshot(source, k=7, seed=trial, epochs=3, batch_size=7)
            for _ in range(8):
                query = [rng.uniform(-1.5, 1.5) for _ in range(4)]
                exhaustive = sorted((math.dist(query, r["vector"]), r["id"]) for r in source)
                for k in (1, 3, 8, 50):
                    result = metric_search(snapshot, query, k=k)
                    self.assertTrue(result["exact"])
                    self.assertEqual([(r["distance"], r["id"]) for r in result["matches"]], exhaustive[:k])
                    for cap in (0, 1, 3):
                        partial = metric_search(snapshot, query, k=k, max_groups=cap)
                        self.assertLessEqual(partial["searched_groups"], cap)
                        if partial["exact"]:
                            self.assertEqual([(r["distance"], r["id"]) for r in partial["matches"]], exhaustive[:k])

    def test_radius_pruning_and_cutoff_ties(self):
        source = records([[float(i)] for i in range(12)])
        snapshot = build_snapshot(source, k=12, epochs=0, seed=1)
        result = metric_search(snapshot, [0.01], k=1)
        self.assertEqual(result["matches"][0]["id"], 1)
        self.assertLess(result["examined_records"], len(source))
        # Equal-distance groups must both be considered to preserve ID tie order.
        tied = metric_search(snapshot, [0.5], k=1)
        self.assertEqual(tied["matches"][0]["id"], 1)
        self.assertGreaterEqual(tied["examined_records"], 2)

    def test_invalid_inputs_fail_explicitly(self):
        source = records([[0, 0], [1, 1]])
        for kwargs in ({"k": 0}, {"epochs": -1}, {"seed": True}, {"alpha": 0},
                       {"batch_size": 0}, {"decay_seconds": [0]}, {"now": math.inf}):
            with self.assertRaises(ValueError):
                build_snapshot(source, **kwargs)
        malformed = copy.deepcopy(source)
        malformed[1]["id"] = malformed[0]["id"]
        with self.assertRaises(ValueError):
            build_snapshot(malformed)
        with self.assertRaises(ValueError):
            build_snapshot(None)
        malformed = copy.deepcopy(source)
        malformed[1]["vector"] = [1]
        with self.assertRaises(ValueError):
            build_snapshot(malformed)
        snapshot = build_snapshot(source)
        for query in ([1], [math.nan, 1]):
            with self.assertRaises(ValueError):
                metric_search(snapshot, query)
        broken = copy.deepcopy(snapshot)
        broken["clusters"][0]["member_ids"].append(999)
        with self.assertRaises(ValueError):
            metric_search(broken, [0, 0])


if __name__ == "__main__":
    unittest.main()
