"""Independent benchmark audits and mathematical diagnostic regressions."""
import math
import unittest

from benchmarks.run_contracts import (
    audit_result, distortion_example, evidence_item, make_workload,
    mixed_revision_example, result, state_at, truth,
)


class BenchmarkAuditTests(unittest.TestCase):
    def test_oracle_rejects_stale_witness_even_when_answer_happens_to_match(self):
        events = [
            {"id":1,"seq":0,"kind":"fact","key":"k","text":"old","source":"first"},
            {"id":2,"seq":1,"kind":"fact","key":"k","text":"new","source":"second"},
        ]
        question = {"revision":1,"claims":[{"key":"k","exists":True}]}
        observed = result(True,{"k":evidence_item("k",events[0])},key_probes=1)
        with self.assertRaisesRegex(AssertionError,"Invalid witness"):
            audit_result(events,question,observed,1)

    def test_oracle_rejects_unsupported_negative_and_budget_overrun(self):
        question = {"revision":-1,"claims":[{"key":"missing","exists":True}]}
        with self.assertRaisesRegex(AssertionError,"Evidence is insufficient"):
            audit_result([],question,result(False,{}),0)
        with self.assertRaisesRegex(AssertionError,"cap exceeded"):
            audit_result([],question,result(None,{},key_probes=1),0)

    def test_workload_has_correction_pairs_and_multi_record_queries(self):
        workload = make_workload(1729,3)
        old = state_at(workload["events"],workload["checkpoints"]["initial"])
        now = state_at(workload["events"],workload["checkpoints"]["current"])
        self.assertEqual(old["service/00/status"]["text"],"enabled")
        self.assertEqual(now["service/00/status"]["text"],"maintenance")
        self.assertTrue(any(len(q["claims"]) == 3 for q in workload["questions"]))
        for question in workload["questions"]:
            self.assertEqual(question["expected"],truth(workload["events"],question))

    def test_distortion_improves_while_supported_task_worsens(self):
        example = distortion_example()
        self.assertTrue(example["all_points_unit_norm"])
        self.assertTrue(example["nearest_centroid_partitions_checked"])
        self.assertTrue(math.isclose(example["after"]["distortion"],1/408))
        self.assertTrue(math.isclose(example["after"]["absolute_error"],5/102))

    def test_mixing_valid_reads_can_make_an_impossible_conjunction(self):
        example = mixed_revision_example()
        self.assertTrue(example["unversioned_combination"])
        self.assertEqual(example["pinned_revision_answers"],[False,False,False])


if __name__ == "__main__":
    unittest.main()
