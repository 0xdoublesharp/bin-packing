#!/usr/bin/env python3
"""Compare contact and strip search on synthetic orders or the public mixed puzzle.

Pass --rust-binary pointing to the release packingsolver_compare example.
Each Rust repetition starts a new process with one untimed warmup. The optional
reference CLI runs in a separate batch, with one warmup process per order and
one fresh process for each sample. Internal timings have different scopes.
Internal solve times include cloning and Rust validation. Process startup and
the independent analytic checks are outside the timer. These orders measure
a particular workload and cannot establish a general performance advantage.
"""

import argparse
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import runpy
import statistics
import tempfile
from types import SimpleNamespace


# Reuse the generator's copy of compare-irregular-packingsolver.py so generation,
# validation and scoring always share the same source geometry conventions.
FIXTURES = runpy.run_path(str(Path(__file__).with_name('irregular-strip-fixtures.py')))
BASE = FIXTURES['BASE']
MODES = ('baseline', 'strip')
MIXED_SHA256 = 'cba535af00e17eb4353f1f0caa30a88e99377a37087ee091e72619303d56d11a'


def inputs(mixed):
    if mixed is None:
        return FIXTURES['fixtures']()
    BASE.require(BASE.file_hash(mixed) == MIXED_SHA256, 'unexpected mixed fixture')
    return [BASE.normalize_upstream(json.loads(mixed.read_text()), 'public-open_dimension_x_mixed_shapes')]


def reference_build(binary):
    """Identify a local CMake build when its cache and checkout are available."""
    cache = next((p / 'CMakeCache.txt' for p in binary.parents if (p / 'CMakeCache.txt').is_file()), None)
    if cache is None:
        return None
    settings = dict(line.split('=', 1) for line in cache.read_text().splitlines()
                    if line.startswith(('CMAKE_BUILD_TYPE:', 'CMAKE_HOME_DIRECTORY:', 'PACKINGSOLVER_USE_HIGHS:')))
    result = {'cache_sha256': BASE.file_hash(cache), 'build_type': settings.get('CMAKE_BUILD_TYPE:STRING'),
              'highs': settings.get('PACKINGSOLVER_USE_HIGHS:BOOL')}
    source = settings.get('CMAKE_HOME_DIRECTORY:INTERNAL')
    if source and (Path(source) / '.git').exists():
        result.update(revision=BASE.command_output(['git', 'rev-parse', 'HEAD'], source),
                      dirty=bool(BASE.command_output(['git', 'status', '--porcelain'], source)))
    return result


def measure(case, binaries, folder, env, repeats, index):
    """Alternate the first mode across both jobs and repetitions."""
    row = {'name': case['name'], 'case_sha256': BASE.canonical_hash(case),
           'objective': case['options']['objective']}
    for repeat in range(repeats):
        order = MODES if (index + repeat) % 2 == 0 else reversed(MODES)
        for mode in order:
            options = SimpleNamespace(max_states=4096, warmups=1, repeats=1, strip=mode == 'strip')
            sample = BASE.run_rust(case, binaries[mode], folder, options, env)
            digest = sample['request_sha256']
            BASE.require(row.setdefault('request_sha256', digest) == digest, 'mismatched paired inputs')
            solution = sample['full_result']['variants'][0]['result']
            if mode not in row:
                row[mode] = {'solution': solution, 'validated': sample['validated'],
                             'samples_ms': [], 'process_ms_including_warmup': []}
            BASE.require(row[mode]['solution'] == solution, f"{case['name']} {mode} changed across repeats")
            row[mode]['process_ms_including_warmup'].append(1000 * sample['process_seconds_all_samples'])
            row[mode]['samples_ms'].append(sample['median_internal_seconds'] * 1000)
    for mode in MODES:
        row[mode]['median_ms'] = statistics.median(row[mode]['samples_ms'])
    original, candidate = (row[k]['validated'] for k in MODES)
    comparison = BASE.compare_quality(BASE.objective_score(case, candidate),
                                      BASE.objective_score(case, original))
    row['outcome'] = {-1: 'win', 0: 'tie', 1: 'loss'}[comparison]
    row['fallback'] = row['strip']['solution']['algorithm'] == 'native_irregular_contact'
    # An incomplete layout can look artificially narrow. Count its objective
    # outcome above, but never use it to claim a material saving.
    row['width_saved_pct'] = None
    if original['feasible'] and candidate['feasible'] and original['used_width'] > 0:
        row['width_saved_pct'] = 100 * (1 - candidate['used_width'] / original['used_width'])
    return row


def summarize(rows):
    """Job percentages are scale invariant. Length totals assume common units."""
    paired = [r for r in rows if r['width_saved_pct'] is not None]
    savings = [r['width_saved_pct'] for r in paired]
    widths = {m: sum(r[m]['validated']['used_width'] for r in paired) for m in MODES}
    summary = {
        'jobs': len(rows),
        'strip_vs_baseline': {k: sum(r['outcome'] == k for r in rows) for k in ('win', 'tie', 'loss')},
        'fallbacks': sum(r['fallback'] for r in rows),
        'paired_jobs': len(paired),
        'mean_job_width_saved_pct': statistics.mean(savings) if paired else None,
        'median_job_width_saved_pct': statistics.median(savings) if paired else None,
        'total_width_saved_pct': 100 * (1 - widths['strip'] / widths['baseline']) if paired else None,
    }
    for mode in MODES:
        times = [r[mode]['median_ms'] for r in rows]
        summary[mode] = {
            'complete': sum(r[mode]['validated']['feasible'] for r in rows),
            'paired_width': widths[mode],
            'median_ms': statistics.median(times),
            'sum_case_medians_ms': sum(times),
        }
    return summary


def reference(case, binary, folder, env, args):
    """Preserve all peer results. Rank the middle observation by shortfall, then width."""
    folder.mkdir()
    settings = SimpleNamespace(warmups=1, repeats=args.repeats, time_limit=args.time_limit,
                               tree_queue=args.tree_queue)
    # A validation failure invalidates the run. Never silently remove an
    # order from the reference totals, even if only a warmup was checked.
    result = BASE.run_upstream(case, binary, folder, settings, env)
    samples = result['samples']
    scores = [BASE.objective_score(case, s['validated']) for s in samples]
    return {'scores': scores, 'median_score': sorted(scores)[len(scores) // 2],
            'all_samples_same_quality': result['all_samples_same_quality'],
            'samples_ms': [1000 * s['internal_seconds'] for s in samples],
            'process_ms': [1000 * s['process_seconds'] for s in samples],
            'certificate_sha256': [s['certificate_sha256'] for s in samples],
            'median_ms': 1000 * result['median_internal_seconds']}


def compare_reference(rows):
    """Only compare total length for jobs completed by both solvers."""
    results, widths, times = [], [], []
    for row in rows:
        native = row['strip']['validated']
        other = row['reference']['median_score']
        score = BASE.objective_score({'options': {'objective': row['objective']}}, native)
        results.append(BASE.compare_quality(score, other))
        if score[0] == 0 and all(s[0] == 0 for s in row['reference']['scores']):
            widths.append((score[1], other[1]))
            times.append((row['strip']['median_ms'], row['reference']['median_ms']))
    return {'win': results.count(-1), 'tie': results.count(0), 'loss': results.count(1),
            'variable_quality_jobs': [r['name'] for r in rows if not r['reference']['all_samples_same_quality']],
            'paired_strip_total_ms': sum(a for a, _ in times),
            'paired_reference_total_ms': sum(b for _, b in times),
            'paired_jobs': len(widths), 'paired_strip_width': sum(a for a, _ in widths),
            'paired_reference_width': sum(b for _, b in widths),
            'paired_strip_median_ms': statistics.median(a for a, _ in times) if times else None,
            'paired_reference_median_ms': statistics.median(b for _, b in times) if times else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust-binary', type=Path, required=True)
    parser.add_argument('--baseline-binary', type=Path, help='Defaults to the same binary without --strip')
    parser.add_argument('--repeats', type=int, default=3, help='Serial pairs per order (default 3)')
    parser.add_argument('--output', type=Path, help='Write the full report outside the checkout')
    parser.add_argument('--mixed-fixture', type=Path, help='Run only open_dimension_x_mixed_shapes.json')
    parser.add_argument('--packingsolver-binary', type=Path, help='Also check PackingSolver irregular CLI')
    parser.add_argument('--time-limit', type=float, default=2, help='PackingSolver seconds per job')
    parser.add_argument('--tree-queue', type=int, help='Select only PackingSolver tree search with this queue size')
    args = parser.parse_args()
    if args.packingsolver_binary:
        BASE.require(0 < args.time_limit <= 60 and math.isfinite(args.time_limit), 'invalid time limit')
        BASE.require(args.repeats % 2 == 1, 'use odd repetitions for a median reference score')
    if args.tree_queue is not None:
        BASE.require(args.packingsolver_binary and 0 < args.tree_queue <= 65536, 'invalid reference tree queue')
    BASE.require(1 <= args.repeats <= 51, 'expected 1 to 51 repetitions')
    root = Path(__file__).resolve().parents[1]
    scratch = Path('/Volumes/Scratch')
    output = args.output.resolve() if args.output else None
    temporary = None
    if scratch.is_mount():
        temporary = scratch / 'bin-packing/tmp'
        temporary.mkdir(parents=True, exist_ok=True)
        BASE.require(not output or output.is_relative_to(scratch), 'write the report on Scratch')
    if output:
        BASE.require(not output.is_relative_to(root) and not output.exists(), 'use a new path outside the checkout')
        output.parent.mkdir(parents=True, exist_ok=True)
    binaries = {'baseline': (args.baseline_binary or args.rust_binary).resolve(),
                'strip': args.rust_binary.resolve()}
    if args.packingsolver_binary:
        binaries['reference'] = args.packingsolver_binary.resolve()
    hashes = {k: BASE.file_hash(path) for k, path in binaries.items()}
    cases = inputs(args.mixed_fixture)
    started = datetime.now(timezone.utc).isoformat()
    load_start = os.getloadavg() if hasattr(os, 'getloadavg') else None
    # The helper writes raw input and process output. Keep just the checked
    # results in the report and discard the temporary files after the run.
    with tempfile.TemporaryDirectory(dir=temporary, prefix='strip-') as directory:
        env = dict(os.environ, RAYON_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
                   OMP_NUM_THREADS='1', TMPDIR=directory)
        rows = [measure(case, binaries, Path(directory), env, args.repeats, index)
                for index, case in enumerate(cases)]
        if args.packingsolver_binary:
            for index, (case, row) in enumerate(zip(cases, rows)):
                row['reference'] = reference(case, binaries['reference'], Path(directory) / str(index), env, args)
    BASE.require(all(BASE.file_hash(p) == hashes[k] for k, p in binaries.items()), 'binary changed during replay')
    report = {'binaries_sha256': hashes, 'cases_sha256': BASE.canonical_hash(cases),
              'started_utc': started, 'load_average_start': load_start,
              'load_average_end': os.getloadavg() if hasattr(os, 'getloadavg') else None,
              'rust_warmups_per_process': 1, 'rust_repeats_per_process': 1,
              'repeats': args.repeats, 'summary': summarize(rows), 'cases': rows}
    if (root / '.git').exists():
        report['checkout'] = BASE.source_metadata()
    if args.packingsolver_binary:
        report['reference_build'] = reference_build(binaries['reference'])
        report['reference_settings'] = {'time_limit': args.time_limit, 'tree_queue': args.tree_queue,
                                        'optimization_mode': 'not-anytime-sequential', 'lp_solver': 'highs',
                                        'warmup_processes_per_order': 1, 'batch_after_rust': True}
        report['summary']['strip_vs_reference'] = compare_reference(rows)
    if output:
        with output.open('x') as stream:
            json.dump(report, stream, indent=2, allow_nan=False)
            stream.write('\n')
    print(json.dumps(report['summary'] if output else report, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
