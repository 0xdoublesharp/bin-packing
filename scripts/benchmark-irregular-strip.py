#!/usr/bin/env python3
"""Compare contact and strip search on synthetic orders or the public mixed puzzle.

Pass --rust-binary pointing to the release packingsolver_compare example.
Each repetition starts a fresh process per mode with one untimed warmup.
Internal solve times include cloning and Rust validation. Process startup and
the independent analytic checks are outside the timer. These orders measure
a particular workload and cannot establish a general performance advantage.
"""

import argparse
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


def measure(case, binaries, folder, env, repeats, index):
    """Alternate the first mode across both jobs and repetitions."""
    row = {'name': case['name'], 'case_sha256': BASE.canonical_hash(case)}
    for repeat in range(repeats):
        order = MODES if (index + repeat) % 2 == 0 else reversed(MODES)
        for mode in order:
            options = SimpleNamespace(max_states=4096, warmups=1, repeats=1, strip=mode == 'strip')
            sample = BASE.run_rust(case, binaries[mode], folder, options, env)
            digest = sample['request_sha256']
            BASE.require(row.setdefault('request_sha256', digest) == digest, 'mismatched paired inputs')
            solution = sample['full_result']['variants'][0]['result']
            if mode not in row:
                row[mode] = {'solution': solution, 'validated': sample['validated'], 'samples_ms': []}
            BASE.require(row[mode]['solution'] == solution, f"{case['name']} {mode} changed across repeats")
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
    try:
        samples = BASE.run_upstream(case, binary, folder, settings, env)['samples']
    except BASE.RejectedCertificate as exc:
        # Exclude the whole pair, even if only the warmup was rejected.
        # Unexpected failures such as input conversion still abort the run.
        return {'rejected': str(exc)}
    scores = [BASE.objective_score(case, s['validated']) for s in samples]
    return {'scores': scores, 'median_score': sorted(scores)[len(scores) // 2],
            'median_ms': 1000 * statistics.median(s['internal_seconds'] for s in samples)}


def compare_reference(rows):
    """Only compare total length for jobs completed by both solvers."""
    results, widths, times, rejected = [], [], [], []
    for row in rows:
        if 'rejected' in row['reference']:
            rejected.append(row['reference']['rejected'])
            continue
        native = row['strip']['validated']
        other = row['reference']['median_score']
        score = (sum(native['unplaced_quantities']), native['used_width'])
        results.append(BASE.compare_quality(score, other))
        if score[0] == other[0] == 0:
            widths.append((score[1], other[1]))
            times.append((row['strip']['median_ms'], row['reference']['median_ms']))
    return {'win': results.count(-1), 'tie': results.count(0), 'loss': results.count(1),
            'rejected_certificates': rejected,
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
              'repeats': args.repeats, 'summary': summarize(rows), 'cases': rows}
    if args.packingsolver_binary:
        report['reference_settings'] = {'time_limit': args.time_limit, 'tree_queue': args.tree_queue,
                                        'optimization_mode': 'not-anytime-sequential'}
        report['summary']['strip_vs_reference'] = compare_reference(rows)
    if output:
        with output.open('x') as stream:
            json.dump(report, stream, indent=2, allow_nan=False)
            stream.write('\n')
    print(json.dumps(report['summary'] if output else report, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
