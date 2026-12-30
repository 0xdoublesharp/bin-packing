#!/usr/bin/env python3
"""Compare a trusted Git revision with this checkout on frozen packing cases.

    python3 scripts/check-packing-performance.py --baseline HEAD --pairs 8 --max-slowdown-pct 5

Add --seed with a decimal or hexadecimal u64 to include 128 additional
sheet orders and 128 box orders. Use a new seed after freezing the solver.

The local compute broker and configured Scratch mirror are used automatically.
Two separate release builds run the same single-threaded harness. One warm-up
pair is discarded, then the first runner alternates. Each case is warmed in
process and averaged over 32 solves in 1D or 3 otherwise. Only solves are timed.
Every case must retain its count or improve and preserve any exact certificate
(a tight lower bound in 2D). Each group's median of paired total-time ratios
must meet the slowdown budget. Tails summarize per-case median times.
"""

import argparse
import json
import math
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(os.environ.get('BIN_PACKING_SOURCE', ROOT))


def route():
    """Acquire the broker slot before locking the disposable build workspace."""
    command = [sys.executable, '-B', 'scripts/check-packing-performance.py', *sys.argv[1:]]
    scratch = (ROOT / '.scratch.json').exists() and not os.getenv('BIN_PACKING_SCRATCH_ACTIVE')
    broker = shutil.which('compute') and not os.getenv('COMPUTE_SLOT')
    if scratch:
        command = [sys.executable, 'scripts/scratch.py', 'run', *command]
    if broker:
        command = ['compute', 'run', '--class', 'moderate', '--where', 'local',
                   '--workload', 'bin-packing-performance', '--', *command]
        subprocess.run([*command[:2], '--dry-run', *command[2:]], cwd=ROOT, check=True)
    if scratch or broker:
        sys.exit(subprocess.call(command, cwd=ROOT))


def build(work, label, tree):
    target = work / f'{label}-target'
    binary = work / label
    # Match the project's release profile at both compilation and link time.
    # In particular, rustc must handle LLVM bitcode before the system linker.
    env = dict(os.environ, CARGO_PROFILE_RELEASE_LTO='thin',
               CARGO_PROFILE_RELEASE_CODEGEN_UNITS='1', CARGO_PROFILE_RELEASE_OPT_LEVEL='3')
    messages = subprocess.check_output([
        'cargo', 'build', '--locked', '--release', '--lib', '-p', 'bin-packing',
        '--no-default-features', '--features', 'one-d,two-d,three-d', '--target-dir', target,
        '--message-format=json-render-diagnostics',
    ], cwd=tree, text=True, env=env)
    # Cargo can place dependencies in a shared deps folder or per-crate folders.
    artifacts = [Path(name) for row in map(json.loads, messages.splitlines())
                 if row['reason'] == 'compiler-artifact' for name in row['filenames']]
    deps = sorted({f'-Ldependency={path.parent}' for path in artifacts})
    library, = [p for p in artifacts if p.name == 'libbin_packing.rlib']
    subprocess.run([
        'rustc', '--edition=2024', '-C', 'opt-level=3', '-C', 'codegen-units=1', '-C', 'lto=thin',
        '--cfg', 'feature="one-d"', '--cfg', 'feature="three-d"',
        *deps, '--extern', f'bin_packing={library}',
        work / 'holdout_timing.rs', '-o', binary,
    ], cwd=ROOT, check=True)
    return binary


def sample(binary, seed=None):
    quality, times = {}, {}
    command = [binary] if seed is None else [binary, str(seed)]
    for line in subprocess.check_output(command, text=True).splitlines():
        group, index, target, count, certified, ns, request = line.split(' ', 6)
        key = (group, int(index))
        if key in quality:
            raise ValueError(f'duplicate case {key}')
        quality[key] = (int(target), request, int(count), int(certified))
        times[key] = int(ns)
    if not quality:
        raise ValueError('empty timing sample')
    return quality, times


def report(quality, samples, budget, max_case_ratio=None):
    base, current = quality
    if base.keys() != current.keys():
        raise ValueError('different case inventories')
    failures = []
    for key, (target, request, count, certified) in base.items():
        if current[key][:2] != (target, request):
            raise ValueError(f'{key} changed input or options')
        used, proof = current[key][2:]
        if used > count or proof < certified:
            failures.append(f'{key} count {count} -> {used}, certificate {certified} -> {proof}')

    print('Baseline -> checkout. Totals in ms, per-case p95/max in us, and worst case ratio.')
    for group in sorted({k[0] for k in base}):
        keys = [k for k in base if k[0] == group]
        totals = [[sum(run[k] for k in keys) for run in side] for side in samples]
        ratio = median(b / a for a, b in zip(*totals))
        slowdown = 100 * (ratio - 1)
        case_ratios = [
            (median(b[k] / max(a[k], 1) for a, b in zip(*samples)), k)
            for k in keys
        ]
        worst_ratio, worst_key = max(case_ratios)
        sides = []
        for results, runs, sums in zip(quality, samples, totals):
            used = sum(results[k][2] for k in keys)
            hits = sum(results[k][0] == results[k][2] for k in keys)
            certs = sum(results[k][3] for k in keys)
            times = sorted(median(run[k] for run in runs) / 1000 for k in keys)
            p95 = times[math.ceil(len(times) * 0.95) - 1]
            sides.append(f'{used} units, {hits}/{len(keys)} optimal, {certs} certified, '
                         f'{median(sums) / 1e6:.3f} ms, {p95:.1f}/{times[-1]:.1f} us')
        print(f'{group}: {sides[0]} -> {sides[1]} ({slowdown:+.2f}%, worst {worst_ratio:.2f}x)')
        if ratio > 1 + budget / 100:
            failures.append(f'{group} slowdown {slowdown:.2f}% exceeds {budget:g}%')
        if max_case_ratio is not None and worst_ratio > max_case_ratio:
            failures.append(f'{worst_key} case ratio {worst_ratio:.2f}x exceeds {max_case_ratio:g}x')
    if failures:
        raise ValueError('\n'.join(failures))


def compare(work, args):
    commit = subprocess.check_output(
        ['git', 'rev-parse', '--verify', '--end-of-options', args.baseline + '^{commit}'],
        cwd=SOURCE, text=True).strip()
    print(f'Baseline {commit}, {args.pairs} alternating pairs, {args.max_slowdown_pct:g}% limit',
          flush=True)
    tree = work / 'source'
    archive = work / 'baseline.tar'
    subprocess.run(['git', 'archive', '--output', archive, commit], cwd=SOURCE, check=True)
    with tarfile.open(archive) as source:
        source.extractall(tree, filter='data')
    for name in ('holdout_timing.rs', 'holdout.rs', 'holdout_checks.rs'):
        shutil.copyfile(ROOT / 'crates/bin-packing/tests/support' / name, work / name)
    binaries = [build(work, 'baseline', tree), build(work, 'checkout', ROOT)]
    measure(binaries, args.pairs, args.max_slowdown_pct, args.seed, args.max_case_ratio)


def measure(binaries, pairs, budget, seed=None, max_case_ratio=None):
    """Measure already-linked drivers, so a reserved window need not include compilation."""
    if seed is not None:
        print(f'Additional evaluation seed {seed:#018x}')
    quality = [sample(binary, seed)[0] for binary in binaries]
    samples = [[], []]
    for pair in range(pairs):
        for side in (pair % 2, 1 - pair % 2):
            results, times = sample(binaries[side], seed)
            if results != quality[side]:
                raise ValueError(f'{binaries[side].name} changed quality or inputs across runs')
            samples[side].append(times)
    report(quality, samples, budget, max_case_ratio)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--baseline', required=True, help='Trusted, API-compatible Git revision')
    parser.add_argument('--seed', type=lambda value: int(value, 0), help='Extra evaluation seed')
    parser.add_argument('--pairs', type=int, default=8)
    parser.add_argument('--max-slowdown-pct', type=float, default=5)
    parser.add_argument('--max-case-ratio', type=float, default=None,
                        help='Optional per-case median slowdown ratio cap (e.g. 3.0)')
    args = parser.parse_args()
    if args.seed is not None and not 0 <= args.seed < 2**64:
        parser.error('--seed must be an unsigned 64-bit integer')
    if args.pairs < 2 or args.pairs % 2:
        parser.error('--pairs must be positive and even')
    if not math.isfinite(args.max_slowdown_pct) or args.max_slowdown_pct < 0:
        parser.error('--max-slowdown-pct must be finite and nonnegative')
    if args.max_case_ratio is not None and (not math.isfinite(args.max_case_ratio) or args.max_case_ratio < 1):
        parser.error('--max-case-ratio must be finite and at least 1')
    route()
    if 'COMPUTE_JOBS' in os.environ:
        os.environ['CARGO_BUILD_JOBS'] = os.environ['COMPUTE_JOBS']
    with tempfile.TemporaryDirectory(dir=os.getenv('TMPDIR'), prefix='packing-perf-') as directory:
        compare(Path(directory), args)


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        sys.exit(str(error))
