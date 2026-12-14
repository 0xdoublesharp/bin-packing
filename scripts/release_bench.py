#!/usr/bin/env python3
"""Paired stock-count runs against packingsolver==0.1.1438, Python 3.12.

Each job has one discarded pair and five timed pairs. Both sides start a
fresh process per solve. Only Rust solve (including input cloning) and
Python optimize (including binding overhead) are timed. Model construction,
startup, serialization and independent layout validation are outside the timers.
"""

import argparse
from importlib import import_module, metadata
import json
import os
from pathlib import Path
import random
import runpy
import statistics
import subprocess
import sys
import time
import tomllib
from types import SimpleNamespace

CHECK = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name('compare-packingsolver.py'))))
require = CHECK.require
with (CHECK.ROOT / 'Cargo.toml').open('rb') as manifest:
    CRATE_VERSION = tomllib.load(manifest)['workspace']['package']['version']
WHEEL_VERSION = '0.1.1438'
MODULES = {'one_d': 'onedimensional', 'two_d': 'rectangle', 'three_d': 'box'}
LABELS = {'one_d': '1D', 'two_d': '2D', 'three_d': '3D'}


def cases():
    """Keep the 22 original jobs and add 12 small bar orders and 36 medium jobs."""
    yield from CHECK.generated_cases()
    for i in range(12):
        for size, count in [('small', 12), ('medium', 48)]:
            rng = random.Random(f'bars-{size}-{i}')
            family, low, high = [('heavy', 51, 96), ('near-half', 44, 56),
                                 ('mixed', 6, 94), ('repeated', 10, 65)][i % 4]
            q = 4 if family == 'repeated' else 1
            demands = [dict(name=f'part_{j}', length=rng.randint(low, high), quantity=q)
                       for j in range(count // q)]
            yield dict(name=f'1d-{size}-{family}-{i}', dimension='one_d',
                       problem=dict(stock=[dict(name='stock', length=100, cost=1)], demands=demands))
        rng = random.Random(f'rectangles-{i}')
        yield CHECK.case_2d(f'2d-medium-{i}', 'medium', (100, 80), [
            (rng.randint(12, 70), rng.randint(10, 56), rng.randint(1, 3), bool(rng.getrandbits(1)))
            for _ in range(24)])
        rng = random.Random(f'boxes-{i}')
        yield CHECK.case_3d(f'3d-medium-{i}', 'medium', (100, 80, 60), [
            (rng.randint(18, 68), rng.randint(15, 54), rng.randint(12, 48),
             rng.randint(1, 2), 63 if rng.getrandbits(1) else 1) for _ in range(16)])


def as_rectangles(case):
    """A unit-height rectangle preserves the exact interval overlap test for bars."""
    p = case['problem']
    return CHECK.case_2d(case['name'], 'bars', (p['stock'][0]['length'], 1),
                         [(d['length'], 1, d['quantity'], False) for d in p['demands']])


def rust_bars(case, result):
    p = case['problem']
    stock, = p['stock']
    names = {d['name']: i for i, d in enumerate(p['demands'])}
    layouts = []
    for index, raw in enumerate(result['layouts']):
        require(raw['stock_name'] == stock['name'], 'wrong stock')
        start, placements = 0, []
        for cut in raw['cuts']:
            placements.append(dict(item=names[cut['name']], position=(start, 0),
                                   dimensions=(cut['length'], 1)))
            start += cut['length']
        require(start == raw['used_length'], 'wrong occupied length')
        layouts.append(dict(id=index, copies=1, dimensions=(raw['stock_length'], 1),
                            placements=placements))
    checked = CHECK.validate_layouts(as_rectangles(case), layouts)
    require(checked['bin_count'] == result['stock_count'], 'wrong bar count')
    return checked['bin_count']


def rust_count(case, result):
    # Account for omissions explicitly, then run the full geometry validator on
    # exactly the claimed subset. A valid partial packing has no comparable count.
    partial = result['unplaced']
    require(isinstance(partial, list), 'malformed omissions')
    if partial:
        rows = {d['name']: d.copy() for d in case['problem']['demands']}
        for item in partial:
            row = rows[item['name']]
            require(all(item[k] == v for k, v in row.items() if k != 'quantity'),
                    'wrong unplaced item')
            quantity = 1 if case['dimension'] == 'one_d' else CHECK.integer(item['quantity'], 'missing', 1)
            row['quantity'] -= quantity
            require(row['quantity'] >= 0, 'excess omissions')
        remaining = [d for d in rows.values() if d['quantity']]
        if not remaining:
            key = {'one_d': 'stock_count', 'two_d': 'sheet_count', 'three_d': 'bin_count'}
            require(result['layouts'] == [] and result[key[case['dimension']]] == 0, 'unexpected stock')
            return None
        case = dict(case, problem=dict(case['problem'], demands=remaining))
        result = dict(result, unplaced=[])
    if case['dimension'] == 'one_d':
        count = rust_bars(case, result)
    else:
        count = CHECK.validate_rust_result(case, result)['bin_count']
    return None if partial else count


def reference_count(case, solution):
    bars = case['dimension'] == 'one_d'
    if bars:
        case = as_rectangles(case)
    axes, stock, demands = CHECK.source(case)
    layouts = []
    for j in range(solution.number_of_different_bins()):
        packed = solution.bin(j)
        require(packed.bin_type_id == 0, 'unknown reference bin')
        placements = []
        for item in packed.items:
            index = CHECK.integer(item.item_type_id, 'item.id')
            size = CHECK.dimensions(demands[index], axes)
            if bars:
                placement = dict(position=(item.start, 0), dimensions=size)
            elif len(axes) == 2:
                placement = dict(position=(item.x, item.y), dimensions=size[::-1] if item.rotate else size)
            else:
                rotation = item.rotation.name.lower()
                placement = dict(position=(item.x, item.y, item.z), rotation=rotation,
                                 dimensions=tuple(size[k] for k in CHECK.ROTATIONS[rotation]))
            placements.append(dict(placement, item=index))
        layouts.append(dict(id=j, copies=packed.copies, dimensions=CHECK.dimensions(stock, axes),
                            placements=placements))
    checked = CHECK.validate_layouts(case, layouts, allow_partial=True)
    require(checked['bin_count'] == solution.number_of_bins() and
            checked['placed_count'] == solution.number_of_items(), 'reference totals disagree')
    return checked['bin_count'] if checked['complete'] else None


def reference(case):
    dimension = case['dimension']
    solver = import_module('packingsolver.' + MODULES[dimension])
    builder = solver.InstanceBuilder()
    builder.set_objective(solver.Objective.BinPacking)
    if dimension == 'one_d':
        axes, stock, demands = ('length',), case['problem']['stock'][0], case['problem']['demands']
    else:
        axes, stock, demands = CHECK.source(case)
    builder.add_bin_type(*CHECK.dimensions(stock, axes), cost=1,
                         copies=sum(d['quantity'] for d in demands))
    for d in demands:
        options = {}
        if dimension == 'two_d':
            options['oriented'] = not d['can_rotate']
        elif dimension == 'three_d':
            options['rotations'] = [getattr(solver.Rotation, name.upper())
                                    for i, name in enumerate(CHECK.ROTATIONS)
                                    if d['allowed_rotations'] & (1 << i)]
        builder.add_item_type(*CHECK.dimensions(d, axes), copies=d['quantity'], **options)
    instance = builder.build()
    params = solver.OptimizeParameters()
    params.verbosity_level = 0
    params.optimization_mode = solver.OptimizationMode.NotAnytimeSequential
    if dimension != 'one_d':
        params.use_tree_search = True
        params.not_anytime_tree_search_queue_size = 16
    start = time.perf_counter_ns()
    output = solver.optimize(instance, params)
    elapsed = time.perf_counter_ns() - start
    return reference_count(case, output.solution), elapsed


def invoke(command, request):
    # This is a process watchdog. Expiry aborts the report, never scores a timed-out result.
    run = subprocess.run(command, input=json.dumps(request), stdout=subprocess.PIPE,
                         text=True, check=True, timeout=60)
    return json.loads(run.stdout)


def sample(binary, case, method):
    if method == 'reference':
        return invoke([sys.executable, '-B', __file__, '--reference'], case)
    dim = case['dimension'] + '_count'
    options = dict(seed=13, multistart_runs=8)
    if case['dimension'] != 'one_d':
        options['guillotine_required'] = False
    packet = invoke([binary], dict(dimension=dim, problem=case['problem'], options=options,
                                   warmups=0, repeats=1, max_states=1))
    require(packet['release_build'] is True and packet['crate_version'] == CRATE_VERSION,
            'expected release binary for workspace version ' + CRATE_VERSION)
    variant, = packet['variants']
    require(packet['dimension'] == dim and variant['variant'] == 'ordinary', 'unexpected solver')
    elapsed, = variant['samples_ns']
    return rust_count(case, variant['result']), elapsed


def paired_scores(name, label, index, run):
    """Collect one stable objective value and the five-sample median for each solver."""
    row = dict(dimension=label, name=name)
    times = {'ours': [], 'reference': []}
    for round_index in range(-1, 5):
        for method in (reversed(times) if (index + round_index) % 2 else times):
            score, ns = run(method)
            CHECK.integer(ns, 'solve time', 1)
            require(row.setdefault(method, score) == score, 'inconsistent objective for ' + method)
            if round_index >= 0:
                times[method].append(ns)
    for method, samples in times.items():
        row[method + '_ns'] = statistics.median(samples)
    return row


def paired(case, index, run):
    if case['dimension'] == 'one_d':
        stock, = case['problem']['stock']
        require(stock.get('kerf', 0) == 0 and stock.get('trim', 0) == 0,
                'bar comparison requires zero kerf and trim')

    def validated(method):
        count, ns = run(method)
        if count is not None:
            CHECK.integer(count, 'stock count', 1)
        return count, ns

    return paired_scores(case['name'], LABELS[case['dimension']], index, validated)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(metadata.version('packingsolver') == WHEEL_VERSION, 'install packingsolver==' + WHEEL_VERSION)
    for variable in ('RAYON_NUM_THREADS', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[variable] = '1'
    rows = []
    binary = args.binary.resolve(strict=True)
    for index, case in enumerate(cases()):
        try:
            rows.append(paired(case, index, lambda method: sample(binary, case, method)))
        except Exception as error:
            raise RuntimeError('benchmark failed for ' + case['name']) from error
    args.output.write_text(json.dumps(rows, indent=2, allow_nan=False) + '\n')


if __name__ == '__main__':
    if sys.argv[1:] == ['--reference']:
        print(json.dumps(reference(json.load(sys.stdin))))
    else:
        main()
