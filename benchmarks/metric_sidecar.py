#!/usr/bin/env python3
"""Reproducible 100k-row TMIDX kernel profile; see output limitations.

Run from the repository root: python3 benchmarks/metric_sidecar.py --fixture-dir DIR
Use --reuse to rerun the same index; no training or MemoryStore calls are timed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from taskmem.features import embed, encoder_fingerprint
from taskmem import sidecar_index as si
from taskmem import metric_native

N, D, K, VARIANTS = 100_000, 128, 256, 8
FEATURE = encoder_fingerprint(D)


def text_for(group, variant):
    # Seven group-specific terms dominate one variant term. Adjacent bigrams
    # and signed hash collisions are the real production encoder geometry.
    return ' '.join([f'group{group}term{i}' for i in range(7)] + [f'variant{variant}'])


def source_vectors():
    return [[embed(text_for(g, v), dim=D) for v in range(VARIANTS)] for g in range(K)]


def query_cases(vectors):
    return {
        **{f'cluster_{g}': vectors[g][g % VARIANTS] for g in (0, 17, 127, 255)},
        'tokenless': embed('...', dim=D),
        'shared_term': embed('variant3', dim=D),
    }


def oracle(query, vectors):
    # Every row is evaluated, even when several share a vector. Sorting by
    # distance then ID independently checks exact ranking and tie handling.
    return sorted((math.dist(query, vectors[(i - 1) % K][((i - 1) // K) % VARIANTS]), i)
                  for i in range(1, N + 1))[:8]


def percentile(values, p):
    a = sorted(values)
    return a[math.ceil(p * len(a)) - 1]


def io_counters():
    try:
        data = Path('/proc/self/io').read_text().splitlines()
        return {k: int(v) for k, v in (line.split(': ') for line in data)}
    except (OSError, ValueError):
        return {}


def counters():
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return {'minor_faults': ru.ru_minflt, 'major_faults': ru.ru_majflt,
            'read_bytes': io_counters().get('read_bytes')}


def diff(a, b):
    return {k: (b[k] - a[k] if b[k] is not None and a[k] is not None else None) for k in a}


def build(path, vectors):
    records = []
    groups = [{'member_ids': []} for _ in range(K)]
    for i in range(N):
        group, variant = i % K, (i // K) % VARIANTS
        records.append({'id': i + 1, 'created_at': 0.0, 'vector': vectors[group][variant]})
        groups[group]['member_ids'].append(i + 1)
    snapshot = {'dimension': D, 'records': records, 'clusters': groups, 'views': [],
                'created_at': 0.0, 'certificate': {}}
    started = time.perf_counter()
    payload, digest, _ = si.build_tmidx(snapshot, revision=N, state_version=N, feature_version=FEATURE)
    path.write_bytes(payload)
    elapsed = time.perf_counter() - started
    return {'seconds': elapsed, 'sha256': digest, 'bytes': len(payload),
            'peak_rss_kib_process': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'scope': 'build_tmidx serialization, interval moments and file write; excludes source generation and clustering; no temporal views'}


def traced_pages(path, query, backend):
    # Both backends scan the same groups. Only exact reranks fetch member IDs.
    with path.open('rb') as f:
        import mmap
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            meta = si.parse_and_validate_header(mm)
    page = os.sysconf('SC_PAGE_SIZE')
    pages = set()
    def add(start, length):
        if length:
            pages.update(range(start // page, (start + length - 1) // page + 1))
    add(0, si.HEADER_SIZE + K * si.CLUSTER_SIZE)
    add(meta['off_centroids'], K * 2 * D * 8)
    add(meta['off_footer'], si.FOOTER_SIZE)
    original = si._vec_view
    def trace(selected, *, vectors, ids):
        def observe(mv, offset, dim):
            if meta['off_vectors'] <= offset < meta['off_footer']:
                index = (offset - meta['off_vectors']) // (D * 8)
                if vectors:
                    add(offset, D * 8)
                if ids:
                    add(meta['off_members'] + index * si.MEMBER_SIZE, 8)
            return original(mv, offset, dim)
        si._vec_view = observe
        try:
            return si.search_tmidx_file(path, query, k=8, backend=selected)
        finally:
            si._vec_view = original

    reference = trace('python', vectors=True, ids=(backend == 'python'))
    result = reference if backend == 'python' else trace(backend, vectors=False, ids=True)
    if (result['matches'], result['searched_groups']) != (reference['matches'], reference['searched_groups']):
        raise AssertionError('the native scan changed the visited groups or the answers')
    return result, {'unique_logical_pages': len(pages), 'page_size': page,
                    'unique_logical_page_bytes': len(pages) * page,
                    'distinct_layout_bytes': si.HEADER_SIZE + si.FOOTER_SIZE + K * (si.CLUSTER_SIZE + 2 * D * 8)
                    + result['examined_records'] * D * 8 + result['distance_evaluations'] * 8}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fixture-dir', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--backend', choices=('python', 'native'), default='python')
    parser.add_argument('--reuse', action='store_true')
    parser.add_argument('--repeats', type=int, default=5)
    args = parser.parse_args()
    if args.output is None:
        suffix = '-native' if args.backend == 'native' else ''
        args.output = Path(f'benchmarks/results/storage/metric-sidecar{suffix}.json')
    if args.repeats < 1:
        parser.error('--repeats must be positive')
    args.fixture_dir.mkdir(parents=True, exist_ok=True)
    index = args.fixture_dir / 'metric.tmidx'
    meta_path = args.fixture_dir / 'fixture.json'
    started = time.perf_counter()
    vectors = source_vectors()
    gen_seconds = time.perf_counter() - started
    if args.reuse:
        fixture = json.loads(meta_path.read_text())
        if fixture['feature_version'] != FEATURE:
            raise ValueError('fixture feature fingerprint differs')
        if hashlib.sha256(index.read_bytes()).hexdigest() != fixture['build']['sha256']:
            raise ValueError('fixture index SHA-256 differs')
    else:
        info = build(index, vectors)
        fixture = {'build': info, 'source_generation_seconds': gen_seconds,
                   'description': '100000 lexical-hash rows, 256 preassigned groups, eight vectors per group repeated; no prototype training; no temporal views',
                   'feature_version': FEATURE}
        meta_path.write_text(json.dumps(fixture, indent=2) + '\n')
    print(f"fixture={index} build_seconds={fixture['build']['seconds']:.3f}", flush=True)
    results = {}
    for name, query in query_cases(vectors).items():
        expected = oracle(query, vectors)
        latencies, routing, observations, counter_deltas = [], [], [], []
        for _ in range(args.repeats):
            before = counters()
            start = time.perf_counter_ns()
            got = si.search_tmidx_file(index, query, k=8, expected_revision=N,
                                       expected_state_version=N, expected_feature_version=FEATURE, backend=args.backend)
            latencies.append((time.perf_counter_ns() - start) / 1e6)
            counter_deltas.append(diff(before, counters()))
            actual = [(m['distance'], m['id']) for m in got['matches']]
            if not got['exact'] or actual != expected or got['member_filter'] != args.backend:
                raise AssertionError(f'{name}: oracle mismatch: {actual} != {expected}')
            observations.append(got)
            start = time.perf_counter_ns()
            zero = si.search_tmidx_file(index, query, k=8, max_groups=0, expected_revision=N,
                                        expected_state_version=N, expected_feature_version=FEATURE, backend=args.backend)
            routing.append((time.perf_counter_ns() - start) / 1e6)
            assert zero['searched_groups'] == zero['examined_records'] == 0
        traced, pages = traced_pages(index, query, args.backend)
        assert traced['matches'] == observations[0]['matches']
        result = observations[0]
        results[name] = {'oracle_agreement': True, 'oracle_top8': expected,
                         'searched_groups': result['searched_groups'], 'total_groups': result['total_groups'],
                         'examined_records': result['examined_records'], 'total_records': N,
                         'distance_evaluations': result['distance_evaluations'],
                         'group_fraction': result['searched_groups'] / K, 'record_fraction': result['examined_records'] / N,
                         'latency_ms': {'samples': latencies, 'p50': statistics.median(latencies), 'p95_nearest_rank': percentile(latencies, .95)},
                         'routing_only_max_groups_0_ms': {'samples': routing, 'p50': statistics.median(routing), 'p95_nearest_rank': percentile(routing, .95)},
                         'os_counter_deltas_per_query': counter_deltas, **pages}
        print(f"{name}: groups={result['searched_groups']}/{K} records={result['examined_records']}/{N} p50={statistics.median(latencies):.2f}ms routing={statistics.median(routing):.2f}ms", flush=True)
    cpuinfo = Path('/proc/cpuinfo').read_text().splitlines()
    cpu_model = next((line.split(':', 1)[1].strip() for line in cpuinfo if line.startswith('model name')), None)
    git_revision = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=Path(__file__).resolve().parents[1],
                                  capture_output=True, text=True, check=True).stdout.strip()
    output = {'fixture': fixture, 'backend': args.backend, 'repeats': args.repeats,
              'seed': 'deterministic group and variant formula',
              'provenance': {'utc': datetime.now(timezone.utc).isoformat(), 'git_head': git_revision,
                             'benchmark_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                             'sidecar_sha256': hashlib.sha256(Path(si.__file__).read_bytes()).hexdigest(),
                             'filter_source_sha256': hashlib.sha256((Path(si.__file__).parent / 'native/metric_scan.c').read_bytes()).hexdigest(),
                             'filter_library_sha256': hashlib.sha256(metric_native.library_path().read_bytes()).hexdigest() if args.backend == 'native' else None,
                             'fixture_reused': args.reuse},
              'runtime': {'python': sys.version, 'platform': platform.platform(), 'machine': platform.machine(),
                          'cpu_count': os.cpu_count(), 'cpu_model': cpu_model, 'peak_rss_kib_process': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
              'method': {'scope': 'isolated search_tmidx_file kernel, not MemoryStore.recall or cold-cache benchmark',
                         'cache': 'uncontrolled OS cache; repeated mmap opens; source oracle and setup can warm cache',
                         'oracle': 'math.dist for every source row, sort by distance then id; compared for each distinct query and every timed repetition',
                         'logical_page_definition': 'unique index pages containing bytes accessed, separate untimed instrumentation; pages may include unused bytes; not physical I/O',
                         'routing_control': 'max_groups=0 performs header, cluster and centroid reads, bounds and sort, but no member scan; control can be inexact; paired timing difference includes noise',
                         'os_io': 'Linux /proc/self/io read_bytes is physical storage read accounting; process faults are deltas for each timed search; no forced cache eviction',
                         'latency_percentiles': 'p50 median, p95 nearest rank; few samples, report all values'},
              'cases': results}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + '\n')
    print(f'output={args.output}', flush=True)


if __name__ == '__main__':
    main()
