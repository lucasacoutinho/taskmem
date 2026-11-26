"""Differential checks for the optional packed metric candidate filter."""
import math
import random
import shutil
import struct
import tempfile
import unittest
from unittest.mock import patch

from taskmem import metric_native
from taskmem.native_build import build_metric
from taskmem.sidecar_index import build_tmidx, search_tmidx_buffer


def packed(rows):
    return memoryview(b''.join(struct.pack(f'<{len(row)}d', *row) for row in rows))


def index_for(groups):
    records = [dict(id=ident, vector=vector, created_at=0.0)
               for group in groups for ident, vector in group]
    snapshot = {
        'dimension': len(records[0]['vector']), 'records': records,
        'clusters': [{'member_ids': [ident for ident, _ in group]} for group in groups],
        'views': [], 'created_at': 0.0, 'certificate': {},
    }
    return build_tmidx(snapshot, revision=0, state_version=0, feature_version='test')[0]


class MissingCacheTests(unittest.TestCase):
    def test_missing_cache_does_not_compile(self):
        with tempfile.TemporaryDirectory() as cache, patch.dict('os.environ', {'XDG_CACHE_HOME': cache}):
            with patch('subprocess.run', side_effect=AssertionError('unexpected compilation')):
                self.assertIsNone(metric_native.load())
                payload = index_for([[(1, [0.0]), (2, [1.0])]])
                result = search_tmidx_buffer(payload, [0.0], k=1, backend='auto')
                self.assertEqual(result['member_filter'], 'python')
                self.assertEqual(result['matches'][0]['id'], 1)
                with self.assertRaises(ValueError):
                    search_tmidx_buffer(payload, [0.0], backend='native')


class NativeMetricTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not metric_native.supported() or shutil.which('cc') is None:
            raise unittest.SkipTest('native filter requires supported binary64 and a C compiler')
        cls.cache = tempfile.TemporaryDirectory()
        cls.env = patch.dict('os.environ', {'XDG_CACHE_HOME': cls.cache.name})
        cls.env.start()
        try:
            assert metric_native.load() is None
            build_metric()
            cls.scanner = staticmethod(metric_native.load())
            if cls.scanner is None:
                raise AssertionError('built native filter did not load in the same process')
        except BaseException:
            cls.env.stop()
            cls.cache.cleanup()
            raise

    @classmethod
    def tearDownClass(cls):
        cls.env.stop()
        cls.cache.cleanup()

    def assert_coverage(self, rows, query, cutoff):
        candidates = self.scanner(packed(rows), query, cutoff)
        if candidates is None:
            return
        expected = {i for i, row in enumerate(rows) if math.dist(row, query) <= cutoff}
        self.assertTrue(expected.issubset(set(candidates)), (rows, query, cutoff, candidates))

    def test_candidate_coverage_random_scales_and_boundaries(self):
        rng = random.Random(20261126)
        for dim in (1, 2, 7, 32):
            for scale in (1e-200, 1e-150, 1e-20, 1.0, 1e20, 1e150, 1e200):
                query = [rng.uniform(-1, 1) * scale for _ in range(dim)]
                rows = [[rng.uniform(-2, 2) * scale for _ in range(dim)] for _ in range(30)]
                rows.extend([query[:], rows[0][:]])
                distances = [math.dist(query, row) for row in rows]
                for cutoff in (0.0, distances[0], math.nextafter(distances[0], math.inf), scale):
                    with self.subTest(dim=dim, scale=scale, cutoff=cutoff):
                        self.assert_coverage(rows, query, cutoff)
        near = math.nextafter(1.0, math.inf)
        self.assert_coverage([[1.0], [near], [2.0]], [0.0], 1.0)
        self.assert_coverage([[1.0], [near], [2.0]], [0.0], near)
        self.assert_coverage([[0.0] * 4096, [1.0] * 4096], [0.0] * 4096, 0.0)
        tiny = math.nextafter(0.0, 1.0)
        self.assertIsNone(self.scanner(packed([[tiny], [1.0]]), [0.0], tiny))
        self.assertIsNone(self.scanner(packed([[1e200], [0.0]]), [0.0], 1e200))
        self.assert_coverage([[0.0], [tiny], [1.0]], [0.0], 0.0)

    def test_invalid_views_and_portable_fallback(self):
        self.assertIsNone(self.scanner(memoryview(b'123'), [0.0], 1.0))
        self.assertIsNone(self.scanner(memoryview(bytes(32))[::2], [0.0], 1.0))
        self.assertIsNone(self.scanner(packed([[0.0]]), [math.inf], 1.0))
        self.assertIsNone(self.scanner(packed([[0.0]]), [0.0], math.inf))
        self.assertEqual(self.scanner(memoryview(b''), [0.0], 0.0), [])
        payload = index_for([[(1, [0.0]), (2, [1.0])]])
        expected = search_tmidx_buffer(payload, [0.0], k=1, backend='python')
        with patch('taskmem.metric_native.load', return_value=lambda *args: None):
            actual = search_tmidx_buffer(payload, [0.0], k=1, backend='native')
        for field in ('matches', 'exact', 'remaining_lower_bound', 'searched_groups', 'distance_evaluations'):
            self.assertEqual(actual[field], expected[field])

    def test_reader_differential_and_native_pruning(self):
        rng = random.Random(51)
        groups = []
        for g in range(4):
            group = [(100 * g + i + 10, [rng.uniform(-5, 5) for _ in range(4)]) for i in range(30)]
            groups.append(group)
        # Equal-distance duplicates in distinct groups, with smaller ID in the later group.
        groups[0][0] = (9, [0.0] * 4)
        groups[1][0] = (1, [0.0] * 4)
        groups[2][0] = (2, [math.nextafter(0.0, 1.0), 0.0, 0.0, 0.0])
        payload = index_for(groups)
        queries = [[0.0] * 4] + [[rng.uniform(-3, 3) for _ in range(4)] for _ in range(12)]
        pruned = False
        for query in queries:
            for k in (0, 1, 2, 9, 200):
                for budget in (None, 0, 1, 2, 4):
                    with self.subTest(query=query, k=k, budget=budget):
                        py = search_tmidx_buffer(payload, query, k=k, max_groups=budget, backend='python')
                        native = search_tmidx_buffer(payload, query, k=k, max_groups=budget, backend='native')
                        for field in ('matches', 'exact', 'remaining_lower_bound', 'searched_groups',
                                      'total_groups', 'examined_records', 'requested_k', 'effective_k'):
                            self.assertEqual(native[field], py[field], field)
                        self.assertEqual(native['member_filter'], 'native')
                        pruned |= native['distance_evaluations'] < py['distance_evaluations']
        self.assertTrue(pruned, 'native arithmetic did not prune any exact distance evaluations')
        ties = search_tmidx_buffer(payload, [0.0] * 4, k=2, backend='native')['matches']
        self.assertEqual([item['id'] for item in ties], [1, 9])


if __name__ == '__main__':
    unittest.main()
