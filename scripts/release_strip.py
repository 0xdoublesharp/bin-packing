#!/usr/bin/env python3
"""Compare cropped widths in millimetres on the 36 synthetic v2 strip jobs.

Use the release packingsolver_compare example and packingsolver==0.1.1438.
Each method has a discarded warmup and five alternating measured trials in
fresh processes. The timers cover the Rust solve (including input cloning)
or Python optimize call (including binding overhead). Startup, model setup,
serialization and independent geometry checks are outside both timers.
The shared 60-second process watchdog aborts the report on timeout.
"""

import argparse
from importlib import metadata
import io
import json
import os
from pathlib import Path
import runpy
import sys
import time
from types import SimpleNamespace


BENCH = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name('release_bench.py'))))
HOLDOUT = runpy.run_path(str(Path(__file__).with_name('irregular-strip-holdout.py')))
CHECK = HOLDOUT['BASE']
require = CHECK.require


def width(checked):
    """Only a complete layout counts, measured from the original stock origin."""
    if not checked['feasible']:
        return None
    value = CHECK.numeric(checked['used_width'], 'strip width')
    require(value > 0 and checked['bin_count'] == 1, 'invalid strip extent or stock count')
    return value


def reference(case):
    from packingsolver import irregular as solver

    translated = CHECK.upstream_input(case)
    rebuilt = CHECK.normalize_upstream(translated)
    require(all(rebuilt[k] == case[k] for k in ('problem', 'options')),
            'reference input translation changed the problem')
    builder = solver.InstanceBuilder()
    builder.read(io.StringIO(json.dumps(translated, allow_nan=False)))
    instance = builder.build()
    params = solver.OptimizeParameters()
    params.verbosity_level = 0
    params.optimization_mode = solver.OptimizationMode.NotAnytimeSequential
    params.use_tree_search = True
    params.not_anytime_tree_search_queue_size = 8
    # Keep the optimizer uncapped. BENCH.invoke kills a stuck process and
    # raises instead of counting a partial tree search as a completed one.
    start = time.perf_counter_ns()
    output = solver.optimize(instance, params)
    elapsed = time.perf_counter_ns() - start

    certificate = io.StringIO()
    output.solution.write(certificate)
    checked = CHECK.validate_certificate(case, json.loads(certificate.getvalue()),
                                         {'Output': output.to_json()})
    return width(checked), elapsed


def sample(binary, case, method):
    if method == 'reference':
        return BENCH.invoke([sys.executable, '-B', __file__, '--reference'], case)
    require(method == 'ours', 'unknown strip method')
    options = dict(case['options'], max_states=4096, beam_width=8, max_candidates_per_item=128,
                   rotation_step_degrees=15, max_orientations=64, curve_tolerance=0.01)
    request = dict(dimension='irregular', problem=case['problem'], options=options,
                   warmups=0, repeats=1, max_states=options['max_states'])
    packet = BENCH.invoke([binary, '--strip'], request)
    require(packet['release_build'] is True and packet['crate_version'] == BENCH.CRATE_VERSION
            and packet['compiled_features']['irregular'] is True, 'wrong release binary')
    require(all(packet[k] == request[k] for k in ('dimension', 'warmups', 'repeats', 'max_states')),
            'wrong strip benchmark settings')
    variant, = packet['variants']
    require(variant['variant'] == 'irregular', 'unexpected solver')
    elapsed, = variant['samples_ns']
    return width(CHECK.validate_rust(case, variant['result'], options, strip=True)), elapsed


def paired(binary, case, index):
    require(case['options']['objective'] == 'open_dimension_x', 'expected a strip open along x')
    return BENCH.paired_scores(case['name'], 'Strip', index,
                               lambda method: sample(binary, case, method))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(metadata.version('packingsolver') == BENCH.WHEEL_VERSION,
            'install packingsolver==' + BENCH.WHEEL_VERSION)
    for variable in ('RAYON_NUM_THREADS', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[variable] = '1'
    rows = []
    binary = args.binary.resolve(strict=True)
    for index, case in enumerate(HOLDOUT['fixtures']()):
        try:
            rows.append(paired(binary, case, index))
        except Exception as error:
            raise RuntimeError('strip benchmark failed for ' + case['name']) from error
    args.output.write_text(json.dumps(rows, indent=2, allow_nan=False) + '\n')


if __name__ == '__main__':
    if sys.argv[1:] == ['--reference']:
        print(json.dumps(reference(json.load(sys.stdin)), allow_nan=False))
    else:
        main()
