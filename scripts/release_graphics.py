#!/usr/bin/env python3
"""Refresh the paired README figures during release preparation, or check a tag offline."""

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import tomllib
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
CHARTS = ('material', 'speed')
# Order, labels and expected sample sizes are deliberately independent of the runner.
SUITES = {'1D': ('Harrier', 'Bars', 24), '2D': ('Kestrel', 'Sheets', 24),
          '3D': ('Condor', 'Bins', 22), 'Strip': ('Osprey', 'Strip · m', 36)}
PEER = 'PackingSolver 0.1.1422'
INK, MUTED, RULE = '#102a43', '#425972', '#d9e2ec'
OUR, SAME, OTHER = '#007565', '#ccd9e5', '#b74415'


def version(root):
    return 'v' + tomllib.loads((root / 'Cargo.toml').read_text())['workspace']['package']['version']


def fingerprint(root):
    """Ignore git state and paths outside the solver, its inputs and benchmark machinery."""
    paths = ['Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'crates/bin-packing/Cargo.toml',
             'crates/bin-packing/examples/packingsolver_compare.rs',
             'scripts/release-graphics-requirements.txt', 'scripts/release_graphics.py',
             'scripts/release_bench.py', 'scripts/release_strip.py',
             'scripts/compare-packingsolver.py', 'scripts/compare-irregular-packingsolver.py',
             'scripts/irregular-strip-fixtures.py', 'scripts/irregular-strip-holdout.py']
    paths.extend(p.relative_to(root).as_posix() for p in (root / 'crates/bin-packing/src').rglob('*.rs'))
    digest = hashlib.sha256()
    for name in sorted(paths):
        digest.update(name.encode() + b'\0' + (root / name).read_bytes() + b'\0')
    return digest.hexdigest()


def summarize(rows):
    """Compare only paired completions. Each job has one vote regardless of duration."""
    if {r['dimension'] for r in rows} != set(SUITES):
        raise ValueError('Missing or unexpected suite')
    for dim, (code, unit, count) in SUITES.items():
        jobs = [r for r in rows if r['dimension'] == dim]
        if len(jobs) != count or len({r['name'] for r in jobs}) != count:
            raise ValueError(f'{dim} requires {count} distinct jobs')
        for job in jobs:
            for engine in ('ours', 'reference'):
                value, ns = job[engine], job[engine + '_ns']
                if type(ns) not in (int, float) or not math.isfinite(ns) or ns <= 0:
                    raise ValueError('Invalid solve time')
                if value is None:
                    continue
                allowed = (int, float) if dim == 'Strip' else (int,)
                if type(value) not in allowed or not math.isfinite(value) or value <= 0:
                    raise ValueError('Invalid material amount')
        pairs = [r for r in jobs if r['ours'] is not None and r['reference'] is not None]
        if not pairs:
            raise ValueError(f'No comparable jobs for {dim}')
        tolerance = 1e-6 if dim == 'Strip' else 0
        ties = [r for r in pairs if abs(r['ours'] - r['reference']) <= tolerance]
        wins = sum(r['reference'] - r['ours'] > tolerance for r in pairs)

        def ratio(items):
            return statistics.median(r['reference_ns'] / r['ours_ns'] for r in items) if items else None

        def total(engine):
            amount = sum(r[engine] for r in pairs)
            return f'{amount / 1000:.3f}' if dim == 'Strip' else f'{amount:,}'

        yield dict(code=code, unit=unit, n=len(pairs), count=count, ours=total('ours'),
                   ours_ms=statistics.median(r['ours_ns'] for r in pairs) / 1e6,
                   peer_ms=statistics.median(r['reference_ns'] for r in pairs) / 1e6,
                   ours_missing=sum(r['ours'] is None for r in jobs),
                   peer_missing=sum(r['reference'] is None for r in jobs),
                   peer=total('reference'), wins=wins, ties=len(ties), losses=len(pairs)-wins-len(ties),
                   speed=ratio(pairs), equal=ratio(ties))


def label(x, y, value, size=16, color=INK, bold=False, align='start'):
    weight = 700 if bold else 400
    return (f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
            f'fill="{color}" text-anchor="{align}">{escape(str(value))}</text>')


def rect(x, y, w, h, color, radius=0):
    return f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" rx="{radius}" fill="{color}"/>'


def mark(x, y):
    # Music double sharp rendered as a path so Linux and mobile need no music font.
    return (f'<path transform="translate({x} {y})" fill="{OUR}" '
            'd="M0 0H5V3L8 6L11 3V0H16V5H13L10 8L13 11H16V16H11V13L8 10L5 13V16H0V11H3L6 8L3 5H0Z"/>')


def measure():
    """Build here, then measure both libraries without other tests running in parallel."""
    build = ['cargo', 'build', '--locked', '--release', '-p', 'bin-packing',
             '--example', 'packingsolver_compare', '--message-format=json']
    if os.environ.get('COMPUTE_JOBS'):
        build.extend(('-j', os.environ['COMPUTE_JOBS']))
    messages = subprocess.check_output(build, cwd=ROOT, text=True).splitlines()
    binary, = [msg['executable'] for msg in map(json.loads, messages)
               if msg.get('executable') and msg['target']['name'] == 'packingsolver_compare']
    with tempfile.TemporaryDirectory(prefix='release-graphics-') as tmp:
        env = Path(tmp) / 'venv'
        python = env / 'bin/python'
        subprocess.run(['uv', 'venv', '--python', '3.12', env], check=True)
        subprocess.run(['uv', 'pip', 'install', '--python', python, '--require-hashes',
                        '--only-binary', ':all:', '-r', ROOT / 'scripts/release-graphics-requirements.txt'],
                       check=True)
        rows = []
        for script in ('release_bench.py', 'release_strip.py'):
            out = Path(tmp) / 'results.json'
            print(f'Running {script}', file=sys.stderr, flush=True)
            subprocess.run([python, '-B', ROOT / 'scripts' / script, '--binary', binary, '--output', out],
                           check=True)
            rows.extend(json.loads(out.read_text()))
            out.unlink()
    for row in rows:
        for key, solver in [('ours', 'bin-packing'), ('reference', PEER)]:
            if row[key] is None:
                print(f"{row['name']} excluded from both totals: {solver} returned no complete layout",
                      file=sys.stderr)
    return list(summarize(rows))


def hardware():
    if platform.system() == 'Darwin':
        return subprocess.check_output(['sysctl', '-n', 'machdep.cpu.brand_string'], text=True).strip()
    return f'{platform.system()} {platform.machine()}'


def factor(ratio):
    if ratio is None:
        return '—'
    return f'{ratio:.2f}×' if ratio >= 0.01 else f'{ratio:.2g}×'


def render(chart, scores, build, host, digest):
    """Standalone SVG with explicit counts, an accessible text alternative and no external assets."""
    material = chart == 'material'
    title = 'Who used less material?' if material else 'Relative solve speed'
    caption = ('Jobs by result   ·   Lower totals win' if material else
               'PackingSolver time ÷ our time   ·   Above 1× favors us')
    lines = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 358" role="img" '
             f'aria-labelledby="title details" font-family="Arial, Helvetica, sans-serif">',
             f'<!-- {build} {digest} -->', f'<title id="title">{title}</title>']
    details = []
    body = [rect(0, 0, 960, 358, '#f7fafc', 16), label(24, 37, title, 26, bold=True),
            label(936, 36, caption, 17, MUTED, align='end'), label(24, 80, 'Our solver', 16, MUTED),
            label(199, 80, 'Paired', 16, MUTED, align='middle')]
    if material:
        for x, text, color in [(260, 'We used less', OUR), (400, 'Same', SAME), (484, 'They used less', OTHER)]:
            body += [rect(x, 68, 12, 12, color, 2), label(x + 18, 80, text, 16, MUTED)]
        body += [label(715, 80, 'Ours', 16, MUTED, align='end'),
                 label(860, 80, 'PackingSolver', 16, MUTED, align='end')]
    else:
        # A reciprocal change gets the same distance on either side of parity.
        extent = max(1, math.ceil(max(abs(math.log2(s['speed'])) for s in scores)))
        for x, text, color in [(260, 'Peer faster', OTHER), (445, '1×', MUTED), (630, 'Ours faster', OUR)]:
            body.append(label(x, 80, text, 16, color, align={260:'start', 445:'middle', 630:'end'}[x]))
        body += [label(731, 80, 'All pairs', 16, MUTED, align='end'),
                 label(934, 80, 'Equal material only', 16, MUTED, align='end')]
    for i, s in enumerate(scores):
        y = 121 + i * 53
        paired = f"{s['n']}/{s['count']}"
        body += [rect(24, y-28, 912, 1, RULE), mark(24, y-18),
                 label(49, y-4, s['code'], 19, bold=True), label(199, y+1, paired, 17, MUTED, align='middle')]
        row_info = (f"{s['wins']} / {s['ties']} / {s['losses']}" if material else
                    f"{s['ours_ms']:.3g} vs {s['peer_ms']:.3g} ms")
        body.append(label(24, y+15, row_info, 14, MUTED))
        line = (f"𝄪 {s['code']} ({s['unit']}), {paired} paired."
                f" Incomplete jobs: ours {s['ours_missing']}, reference {s['peer_missing']}.")
        if material:
            x = 260
            for key, color in [('wins', OUR), ('ties', SAME), ('losses', OTHER)]:
                width = 365 * s[key] / s['n']
                if width:
                    body.append(rect(x, y-18, width, 24, color))
                x += width
            body += [label(715, y+1, s['ours'], 19, INK, True, 'end'),
                     label(860, y+1, s['peer'], 19, INK, True, 'end'), label(875, y, s['unit'], 15, MUTED)]
            line += (f" Wins {s['wins']}, ties {s['ties']}, losses {s['losses']}."
                     f" Total {s['ours']} vs {s['peer']}.")
        else:
            ratio = s['speed']
            x = 445 + 185 * math.log2(ratio) / extent
            color = OUR if ratio > 1 else OTHER if ratio < 1 else MUTED
            body += [rect(260, y-7, 370, 3, RULE), rect(444, y-20, 2, 29, MUTED),
                     rect(min(x, 445), y-9, abs(x-445), 7, color),
                     f'<circle cx="{x:.2f}" cy="{y-5.5}" r="7" fill="{color}"/>',
                     label(731, y+1, factor(ratio), 19, color, True, 'end'),
                     label(864, y+1, factor(s['equal']), 19, INK, True, 'end'),
                     label(934, y, f"n={s['ties']}", 16, MUTED, align='end')]
            line += (f" Median ratio {factor(ratio)}, {factor(s['equal'])} on {s['ties']} ties."
                     f" Median times {row_info}.")
        details.append(line)
    missing = sum(s['ours_missing'] for s in scores), sum(s['peer_missing'] for s in scores)
    foot = (f'Incomplete jobs · Ours {missing[0]} / PackingSolver {missing[1]}' if material
            else 'Median paired ratios · log scale')
    body += [rect(24, 306, 912, 1, RULE), label(24, 337, f'{build}   /   {PEER}   /   {host}', 16, MUTED),
             label(936, 337, foot, 16, MUTED, align='end')]
    lines.append('<desc id="details">' + escape(' '.join(details)) + '</desc>')
    return '\n'.join(lines + body + ['</svg>', ''])


def paths(root):
    return {key: root / 'docs' / f'benchmark-{key}.svg' for key in CHARTS}


def current(root, tag, digest):
    return all(path.is_file() and f'<!-- {tag} {digest} -->' in path.read_text()
               for path in paths(root).values())


def tag_exists(root, tag):
    """Distinguish work after a local release from preparation of a new one."""
    if not (root / '.git').exists():
        return False
    ref = subprocess.run(['git', 'show-ref', '--verify', '--quiet', f'refs/tags/{tag}'], cwd=root)
    if ref.returncode == 1:
        return False
    ref.check_returncode()
    return True


def refresh(root, force=False, development=False):
    """The parent alone writes the figures after both suites have succeeded."""
    tag = version(root)
    digest = fingerprint(root)
    if not force and not development and current(root, tag, digest):
        return
    # A version bump can be followed by a development run before --write.
    # Decide which build to measure from the tag, never from an old SVG.
    if not force and tag_exists(root, tag):
        development = True
    build = tag + ' dev' if development else tag
    if not force and development and current(root, build, digest):
        return
    if os.environ.get('BIN_PACKING_SCRATCH_ACTIVE'):
        raise ValueError('Refresh the README from the original checkout')
    cmd = [sys.executable, '-B', 'scripts/release_graphics.py', '--measure']
    if (root / '.scratch.json').exists():
        cmd = [sys.executable, '-B', 'scripts/scratch.py', 'run', *cmd]
    if shutil.which('compute') and not os.getenv('COMPUTE_SLOT'):
        cmd = ['compute', 'run', '--class', 'moderate', '--where', 'local',
               '--workload', 'bin-packing-graphics', '--require-tool', 'cargo',
               '--require-tool', 'uv', '--require-tool', 'python3', '--', *cmd]
    output = subprocess.check_output(cmd, cwd=root, text=True)
    payload, = [line[7:] for line in output.splitlines() if line.startswith('CHARTS ')]
    host, scores = json.loads(payload)
    if digest != fingerprint(root):
        raise ValueError('Solver or benchmark changed while measuring. Rerun before releasing.')
    figures = {path: render(key, scores, build, host, digest) for key, path in paths(root).items()}
    for path, svg in figures.items():
        path.write_text(svg)
        print(f'Updated {path.relative_to(root)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--refresh', action='store_true', help='Repeat the full paired run')
    mode.add_argument('--development', action='store_true', help='Measure an unreleased development build')
    mode.add_argument('--if-needed', action='store_true', help='Refresh changed solver or benchmark inputs')
    mode.add_argument('--measure', action='store_true', help=argparse.SUPPRESS)
    mode.add_argument('--check-release', metavar='TAG', help='Verify release inputs without benchmarking')
    args = parser.parse_args()
    if args.measure:
        print('CHARTS ' + json.dumps([hardware(), measure()]))
    elif args.check_release is not None:
        if args.check_release != version(ROOT):
            parser.error(f'Release tag must match the workspace version {version(ROOT)}.')
        if not current(ROOT, args.check_release, fingerprint(ROOT)):
            parser.error('Missing, stale or development figures. Run python3 -B scripts/release_graphics.py '
                         '--refresh for the intended release version and commit both SVGs before tagging.')
    else:
        refresh(ROOT, args.refresh or args.development, args.development)


if __name__ == '__main__':
    main()
