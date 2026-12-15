"""Compare large strip orders with independent, source-indexed GEOS readback.

Build the release packingsolver_compare example. Run this script with that
binary and Python 3.12 with shapely==2.2.0, packingsolver==0.1.1438 and
spyrrow==0.10.0. Use --holdout only after freezing the solver. The two-second
solver limits are soft, and the native solver uses a probe budget. Timings
exclude adapters, serialization and independent readback. With --timed, the
native restart budget also pays for process startup and JSON round trips.
Readback stays outside the budget. Use --replication --timed to reproduce
the two-second comparison.
"""
import argparse
from collections import Counter
import json
import math
import random
import subprocess
import time

import packingsolver.irregular as ps
import spyrrow
from shapely import Polygon, STRtree, affinity, box

WIDTH = 10000
ANGLES = [0, 90, 180, 270]


def shape(family, w, h):
    a, b = w // 3, h // 3
    if family == 'keystone':
        return [(0, 0), (w, 0), (w, h-b), (w-a, h), (a, h), (0, h-b)]
    if family == 'rail':
        return [(0, 0), (w, 0), (w, b), (w-a, b), (w-a, h-b), (w, h-b),
                (w, h), (0, h), (0, h-b), (a, h-b), (a, b), (0, b)]
    if family == 'ramp':
        return [(0, 0), (w, 0), (0, h)]
    if family == 'step':
        return [(0, 0), (w, 0), (w, b), (w-a, b), (w-a, h-b), (a, h-b), (a, h), (0, h)]
    if family == 'plate':
        return [(a, 0), (w-a, 0), (w, b), (w, h-b), (w-a, h), (a, h), (0, h-b), (0, b)]
    if family == 'angle':
        return [(0, 0), (w, 0), (w, b), (a, b), (a, h), (0, h)]
    if family == 'gusset':
        return [(0, 0), (w, 0), (w, b), (a, h), (0, h)]
    if family == 'fork':
        return [(0, 0), (w, 0), (w, h), (w-a, h), (w-a, b), (a, b), (a, h), (0, h)]
    if family == 'flange':
        return [(0, 0), (w, 0), (w, b), (w-a, b), (w-a, h), (a, h), (a, b), (0, b)]
    if family == 'cleat':
        return [(0, 0), (w-a, 0), (w-a, b), (w, b), (w, h), (a, h), (a, h-b), (0, h-b)]
    if family == 'taper':
        return [(0, 0), (w, 0), (w-a, h), (a, h)]
    if family == 'channel':
        return [(0, b), (a, 0), (w-a, 0), (w, b), (w, h), (w-a, h-b), (a, h-b), (0, h)]
    if family == 'lobed':
        return [(round(w * (1 + (0.6 if i % 2 else 1) * math.cos(i*math.pi/6))),
                 round(h * (1 + (0.6 if i % 2 else 1) * math.sin(i*math.pi/6)))) for i in range(12)]
    raise ValueError(family)


def orders(holdout, replication):
    families = (['flange', 'cleat', 'taper', 'channel', 'lobed'] if holdout
                else ['angle', 'gusset', 'fork'])
    if replication:
        families = ['keystone', 'rail', 'ramp', 'step', 'plate']
    for seed in ((431, 907) if replication else (37, 89)):
        rng = random.Random(seed)
        for family in families + ['mixed']:
            height = rng.randint(83, 139)
            rows = [(shape(rng.choice(families) if family == 'mixed' else family,
                           rng.randint(11, 32), rng.randint(10, 30)), rng.randint(17, 26))
                    for _ in range(4)]
            yield f'{family}-{seed}', height, rows, seed


def native(binary, height, rows, *, rotations=None, states=4096, candidates=128, timeout=10):
    def geometry(points):
        return {'components': [{'exterior': {'kind': 'polygon',
                'vertices': [dict(x=x, y=y) for x, y in points]}}]}
    stock = geometry([(0, 0), (WIDTH, 0), (WIDTH, height), (0, height)])
    problem = dict(bins=[dict(name='strip', shape=stock, quantity=1)],
                   demands=[dict(name=str(i), shape=geometry(p), quantity=q,
                                 allowed_rotations=[dict(start=a, end=a)
                                                    for a in (rotations[i] if rotations else ANGLES)])
                            for i, (p, q) in enumerate(rows)])
    options = dict(objective='open_dimension_x', max_states=states,
                   max_candidates_per_item=candidates)
    request = dict(dimension='irregular', problem=problem, options=options,
                   warmups=0, repeats=1, max_states=0)
    output = json.loads(subprocess.check_output([binary, '--strip'], input=json.dumps(request),
                                                text=True, timeout=timeout))
    if not output['release_build']:
        raise ValueError('use a release binary')
    variant, = output['variants']
    result = variant['result']
    if not result['feasible'] or len(result['layouts']) != 1:
        return variant['median_ns'] / 1e6, [], math.inf
    return variant['median_ns'] / 1e6, [
        (p['demand_index'], p['rotation_degrees'], p['x'], p['y'], p['mirrored'])
        for p in result['layouts'][0]['placements']], result['layouts'][0]['used_width']


def restarts(rows, seed):
    """Keep the original run, try the full state cap, then vary legal rotations."""
    yield {}
    yield dict(states=200_000)
    rng = random.Random(seed)
    while True:
        rotations = [rng.sample(ANGLES, rng.randint(1, 3)) for _ in rows]
        yield dict(rotations=rotations, states=200_000,
                   candidates=rng.choice((16, 32, 64, 128, 256, 512)))


def timed_native(binary, height, rows, seed):
    """Report only finished trials, retaining the best complete layout so far."""
    history = []
    start = time.perf_counter()
    for settings in restarts(rows, seed):
        remaining = 2 - (time.perf_counter() - start)
        if remaining <= 0:
            break
        try:
            ms, placements, width = native(binary, height, rows, timeout=remaining, **settings)
        except subprocess.TimeoutExpired:
            break
        elapsed = (time.perf_counter() - start) * 1000
        if elapsed > 2000:
            break
        history.append((elapsed, ms, placements, width))
    # Select by the library's objective alone, then independently validate each
    # reported layout. Never consult GEOS to guide the search or hide failures.
    for method, trials in [('native', history[:1]), ('native-max', history[1:2])]:
        if trials:
            _, ms, placements, _ = trials[0]
            yield method, ms, placements, {}
        else:
            yield method, None, [], {}
    for budget in (100, 250, 500, 1000, 2000):
        trials = [trial for trial in history if trial[0] <= budget]
        if trials:
            at, _, placements, _ = min(trials, key=lambda trial: trial[3])
        else:
            at, placements = None, []
        yield f'native-{budget}', at, placements, dict(budget_ms=budget, trials=len(trials))


def packing_solver(height, rows):
    builder = ps.InstanceBuilder()
    builder.set_objective(ps.Objective.OpenDimensionX)
    builder.add_bin_type(ps.build_rectangle(WIDTH, height), copies=1)
    for points, count in rows:
        builder.add_item_type(ps.build_shape(points), copies=count,
                              allowed_rotations=[(a, a, False) for a in ANGLES])
    instance = builder.build()
    params = ps.OptimizeParameters()
    params.optimization_mode = ps.OptimizationMode.NotAnytimeSequential
    params.time_limit = 2.
    params.verbosity_level = 0
    start = time.perf_counter()
    output = ps.optimize(instance, params)
    elapsed = (time.perf_counter() - start) * 1000
    solution = output.solution
    if solution.number_of_bins() != 1:
        return elapsed, []
    return elapsed, [(i.item_type_id, i.angle, i.bl_corner.x, i.bl_corner.y, i.mirror)
                     for i in solution.bin(0).items]


def sparrow(name, height, rows, seed):
    job = spyrrow.StripPackingInstance(name, height, [
        spyrrow.Item(str(i), points, count, ANGLES) for i, (points, count) in enumerate(rows)])
    config = spyrrow.StripPackingConfig(total_computation_time=2, num_workers=1, seed=seed)
    start = time.perf_counter()
    result = job.solve(config)
    elapsed = (time.perf_counter() - start) * 1000
    return elapsed, [(int(i.id), i.rotation, *i.translation, i.reflected) for i in result.placed_items]


def check(height, rows, placements):
    if Counter(p[0] for p in placements) != {i: q for i, (_, q) in enumerate(rows)}:
        return 'incomplete', None
    polygons = []
    for i, angle, x, y, mirror in placements:
        if mirror or angle % 360 not in ANGLES or not all(map(math.isfinite, (x, y))):
            return 'transform', None
        part = affinity.rotate(Polygon(rows[i][0]), angle, origin=(0, 0))
        polygons.append(affinity.translate(part, x, y))
    stock = box(0, 0, WIDTH, height)
    index = STRtree(polygons)
    for i, p in enumerate(polygons):
        if not stock.covers(p):
            return 'outside', None
        if any(j < i and p.relate_pattern(polygons[j], 'T********') for j in index.query(p)):
            return 'overlap', None
    return 'valid', max(p.bounds[2] for p in polygons)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--holdout', action='store_true')
    group.add_argument('--replication', action='store_true')
    parser.add_argument('--native-only', action='store_true')
    parser.add_argument('--timed', action='store_true',
                        help='also benchmark maximum states and two seconds of native restarts')
    args = parser.parse_args()
    for name, height, rows, seed in orders(args.holdout, args.replication):
        base = dict(case=name, quantity=sum(q for _, q in rows), height=height)
        methods = {}
        if args.timed:
            for method, elapsed, placements, extra in timed_native(args.binary, height, rows, seed):
                status, width = ('timeout', None) if elapsed is None else check(height, rows, placements)
                print(json.dumps(dict(base, method=method, ms=elapsed, status=status,
                                      width=width, **extra)), flush=True)
        else:
            methods['native'] = lambda: native(args.binary, height, rows)[:2]
        if not args.native_only:
            methods.update(PackingSolver=lambda: packing_solver(height, rows),
                           Sparrow=lambda: sparrow(name, height, rows, seed))
        for method, run in methods.items():
            try:
                elapsed, placements = run()
                status, width = check(height, rows, placements)
            except (ValueError, RuntimeError, subprocess.SubprocessError) as error:
                elapsed, status, width = None, str(error), None
            print(json.dumps(dict(base, method=method,
                                  ms=elapsed, status=status, width=width)), flush=True)


if __name__ == '__main__':
    main()
