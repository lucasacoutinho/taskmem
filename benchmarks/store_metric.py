#!/usr/bin/env python3
"""Profile public metric recall after real default training on synthetic notes.

Example: python3 benchmarks/store_metric.py --fixture-dir /tmp/taskmem-phase4-store
Re-run the same fixture with --reuse. Native requires a separately built filter
in XDG_CACHE_HOME (or --native-cache) and a runtime that actually calls it.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import heapq
import json
import math
import os
from pathlib import Path
import platform
import resource
import statistics
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from taskmem.core import DIMENSION, MemoryStore
from taskmem.features import embed

OPS = ('create', 'retry', 'verify', 'restore', 'update', 'delete', 'scan', 'commit')
ERRORS = ('timeout', 'missing', 'denied', 'corrupt', 'conflict', 'offline', 'overflow', 'expired')


def note_text(i):
    return (f'component topic{i % 256:03d} operation {OPS[(i // 256) % 8]} '
            f'error {ERRORS[(i // 2048) % 8]} suffix{i:06d}')


def query_cases(count):
    return {'near_a': note_text(min(42, count - 1)),
            'near_b': note_text(min(98765, count - 1)),
            'mixed': 'component topic042 operation retry error timeout',
            'low_overlap': 'quasar tectonic pelican forest nebula'}


def oracle(store, query):
    q = embed(query, dim=DIMENSION)
    def pairs():
        for row in store.conn.execute("SELECT id,vector FROM events WHERE namespace=? ORDER BY id", (store.namespace,)):
            vec = struct.unpack(f'<{DIMENSION}d', row['vector'])
            yield math.dist(q, vec), row['id']
    return heapq.nsmallest(8, pairs())


def percentile(a, p):
    return sorted(a)[math.ceil(len(a) * p) - 1]


def summary(samples):
    return {'samples': samples, 'p50': statistics.median(samples), 'p95_nearest_rank': percentile(samples, .95)}


def check(result, expected, indexed, backend):
    got = [(m['distance'], m['id']) for m in result['matches']]
    if got != expected or not result['retrieval']['ranking_exact'] or result['truncated']:
        raise AssertionError(f'bad results or budget: {got} vs {expected}; {result["retrieval"]}')
    if indexed and result['retrieval']['index_status'] != 'fresh':
        raise AssertionError(f'index not fresh: {result["retrieval"]}')
    if indexed and result['retrieval'].get('member_filter') != backend:
        raise AssertionError(f'wrong selected backend: {result["retrieval"]}')
    if not indexed and 'exhaustive fallback' not in result['retrieval']['index_status']:
        raise AssertionError(f'expected fallback: {result["retrieval"]}')


def sha256_file(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def source_rows_sha256(store):
    h = hashlib.sha256()
    for row in store.conn.execute("SELECT id,text,vector FROM events WHERE namespace=? ORDER BY id", (store.namespace,)):
        h.update(struct.pack('<q', row['id']))
        h.update(row['text'].encode('utf-8'))
        h.update(b'\0')
        h.update(row['vector'])
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--fixture-dir', type=Path, required=True)
    p.add_argument('--output', type=Path, default=Path('benchmarks/results/storage/store-metric.json'))
    p.add_argument('--backend', choices=('python', 'native'), default='python')
    p.add_argument('--native-cache', type=Path)
    p.add_argument('--reuse', action='store_true')
    p.add_argument('--records', type=int, default=100_000)
    p.add_argument('--repeats', type=int, default=5)
    args = p.parse_args()
    root = Path(__file__).resolve().parents[1]
    source_files = ('taskmem/core.py', 'taskmem/features.py', 'taskmem/prototypes.py',
                    'taskmem/sidecar_index.py', 'taskmem/metric_native.py', 'taskmem/native/metric_scan.c')
    source_hashes = {name: sha256_file(root / name) for name in source_files}
    if args.records < 8 or args.repeats < 1:
        p.error('records must be at least 8 and repeats must be positive')
    args.fixture_dir.mkdir(parents=True, exist_ok=True)
    db = args.fixture_dir / 'memory.sqlite3'
    manifest_path = args.fixture_dir / 'fixture.json'
    if args.backend == 'python':
        os.environ['XDG_CACHE_HOME'] = tempfile.mkdtemp(prefix='empty-python-cache-', dir=args.fixture_dir)
    elif args.native_cache:
        os.environ['XDG_CACHE_HOME'] = str(args.native_cache.resolve())
    from taskmem import metric_native
    actual_load = metric_native.load
    load_calls = []
    def measured_load():
        loaded = actual_load()
        load_calls.append(loaded is not None)
        return loaded
    metric_native.load = measured_load
    if args.backend == 'native' and actual_load() is None:
        raise RuntimeError('native filter not built at selected XDG_CACHE_HOME; build it explicitly first')
    if args.backend == 'python' and actual_load() is not None:
        raise RuntimeError('expected an empty Python-only cache')
    if not args.reuse and (db.exists() or manifest_path.exists()):
        raise FileExistsError('fixture already exists; use --reuse or a new fixture directory')
    if args.reuse:
        manifest = json.loads(manifest_path.read_text())
        if manifest['records'] != args.records:
            raise ValueError('fixture record count differs from --records')
    else:
        manifest = None
    session_db_sha_before = sha256_file(db) if args.reuse else None
    with MemoryStore(db, create=not args.reuse) as store:
        if not args.reuse:
            store.conn.execute('PRAGMA synchronous=NORMAL')
            sync = store.conn.execute('PRAGMA synchronous').fetchone()[0]
            print(f'admission_start records={args.records} db={db} synchronous={sync}', flush=True)
            started = time.perf_counter()
            for i in range(args.records):
                store.note(note_text(i))
                if (i + 1) % 10_000 == 0:
                    print(f'admission {i + 1}/{args.records} elapsed={time.perf_counter() - started:.1f}s', flush=True)
            admission = time.perf_counter() - started
            store.conn.execute('PRAGMA synchronous=FULL')
            print(f'consolidate_start elapsed_admission={admission:.3f}s', flush=True)
            started = time.perf_counter()
            built = store.consolidate()
            consolidation = time.perf_counter() - started
            if not built['published'] or built['source_count'] != args.records or len(built['views']) != 3:
                raise AssertionError(f'bad consolidation: {built}')
            sidecar = store._sidecar_path(store.conn.execute("SELECT sidecar_relpath FROM snapshots WHERE namespace=?", (store.namespace,)).fetchone()[0])
            manifest = {'records': args.records, 'description': 'unique deterministic short synthetic notes; 256 topic labels, eight operation and error terms, unique suffix',
                        'admission_seconds': admission, 'admission_synchronous': 'NORMAL', 'consolidation_synchronous': 'FULL',
                        'consolidation_seconds': consolidation, 'consolidation_arguments': {'k': 8, 'seed': 0, 'epochs': 3, 'temporal_views_seconds': [86400, 2592000, None]},
                        'clusters': built['clusters'], 'sidecar_path': str(sidecar.resolve()), 'sidecar_bytes': sidecar.stat().st_size,
                        'sidecar_sha256': sha256_file(sidecar), 'database_bytes': db.stat().st_size,
                        'database_sha256': sha256_file(db), 'verified_source_rows_sha256': source_rows_sha256(store),
                        'peak_rss_kib_after_consolidation': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
            manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
            print(f'consolidate_done seconds={consolidation:.3f} clusters={built["clusters"]} sidecar={sidecar}', flush=True)
        else:
            sidecar = Path(manifest['sidecar_path'])
            if not sidecar.is_file() or sha256_file(sidecar) != manifest['sidecar_sha256']:
                raise ValueError('sidecar absent or fixture digest differs')
            n = store.conn.execute("SELECT count(*) FROM events WHERE namespace=?", (store.namespace,)).fetchone()[0]
            if n != args.records:
                raise ValueError(f'fixture contains {n} records')
        rows_sha = source_rows_sha256(store)
        if rows_sha != manifest['verified_source_rows_sha256']:
            raise ValueError('ordered source IDs, text or vector digest differs')
        cases = {}
        for name, query in query_cases(args.records).items():
            started = time.perf_counter()
            expected = oracle(store, query)
            oracle_seconds = time.perf_counter() - started
            # Warm the public route, then measure repeated opens and packing.
            warm = store.recall(query, limit=8, mode='metric')
            check(warm, expected, True, args.backend)
            samples = []
            for _ in range(args.repeats):
                started = time.perf_counter_ns()
                result = store.recall(query, limit=8, mode='metric')
                samples.append((time.perf_counter_ns() - started) / 1e6)
                check(result, expected, True, args.backend)
            info = result['retrieval']
            cases[name] = {'query': query, 'oracle_top8': expected, 'oracle_seconds': oracle_seconds, 'oracle_agreement': True,
                           'latency_ms': summary(samples), 'searched_groups': info['searched_groups'], 'total_groups': manifest['clusters'],
                           'examined_records': info['examined_records'], 'distance_evaluations': info['distance_evaluations'],
                           'member_filter': info['member_filter'], 'total_records': args.records,
                           'group_fraction': info['searched_groups'] / manifest['clusters'], 'record_fraction': info['examined_records'] / args.records}
            if name in ('near_a', 'low_overlap'):
                started = time.perf_counter_ns()
                fallback = store.recall(query, limit=8, mode='metric', include_superseded=True)
                fallback_ms = (time.perf_counter_ns() - started) / 1e6
                check(fallback, expected, False, args.backend)
                cases[name]['fallback'] = {'latency_ms_single': fallback_ms, 'examined_records': fallback['retrieval']['examined_records'],
                                           'index_status': fallback['retrieval']['index_status'], 'oracle_agreement': True}
            print(f'{name}: rows={info["examined_records"]}/{args.records} groups={info["searched_groups"]}/{manifest["clusters"]} p50={statistics.median(samples):.2f}ms', flush=True)
        if args.backend == 'python' and any(load_calls):
            raise AssertionError('native filter unexpectedly loaded')
        if args.backend == 'native' and not any(load_calls):
            raise AssertionError('runtime did not invoke the available native filter')
        cpu_lines = Path('/proc/cpuinfo').read_text().splitlines()
        cpu = next((x.split(':', 1)[1].strip() for x in cpu_lines if x.startswith('model name')), None)
        if source_rows_sha256(store) != rows_sha:
            raise RuntimeError('source rows changed during measurement')
        if source_hashes != {name: sha256_file(root / name) for name in source_files}:
            raise RuntimeError('runtime sources changed during measurement; rerun on stable sources')
        output = {'fixture': manifest, 'fixture_dir': str(args.fixture_dir.resolve()), 'backend': args.backend,
                  'native_load_calls': len(load_calls), 'native_load_successes': sum(load_calls),
                  'method': {'scope': 'public MemoryStore.recall including encoding, SQLite fetch and packing; real default consolidate',
                             'cache': 'warm repeated calls, OS cache not controlled; no cold-cache claim',
                             'oracle': 'independent math.dist over every stored packed SQL vector, top-8 ordered by distance then ID',
                             'fallback': 'include_superseded=True triggers actual exhaustive fallback; all sources are unedited notes',
                             'latencies': 'p50 median, p95 nearest rank; samples shown',
                             'fixture_identity': 'SHA-256 of ordered ID, UTF-8 text, NUL separator and packed vectors, plus sidecar SHA-256; database file bytes can change on opening'},
                  'runtime': {'python': sys.version, 'platform': platform.platform(), 'cpu': cpu, 'cpu_count': os.cpu_count(),
                              'peak_rss_kib_process': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
                  'provenance': {'utc': datetime.now(timezone.utc).isoformat(), 'git_head': subprocess.run(['git','rev-parse','HEAD'], cwd=root, check=True, capture_output=True, text=True).stdout.strip(),
                                 'benchmark_sha256': sha256_file(Path(__file__)), 'runtime_source_sha256': source_hashes,
                                 'fixture_reused': args.reuse, 'source_rows_sha256': rows_sha,
                                 'native_library_sha256': sha256_file(metric_native.library_path()) if args.backend == 'native' else None}, 'cases': cases}
    output['provenance']['database_sha256_before_session'] = session_db_sha_before
    output['provenance']['database_sha256_after_session'] = sha256_file(db)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + '\n')
    print(f'output={args.output}', flush=True)


if __name__ == '__main__':
    main()
