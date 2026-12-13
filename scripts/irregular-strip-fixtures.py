#!/usr/bin/env python3
"""Reproduce the 24 synthetic strip-width orders used in the irregular study.

Run python3 -B scripts/irregular-strip-fixtures.py to emit a JSON array on
stdout, or pass --output PATH to save it. Each entry is a normalized input
for the irregular comparison. Supply search budgets when running the solver.

The six families have four orders each. Each order has a rectangular strip,
polygonal pieces, and discrete rotations. The set was frozen before scoring.
It covers neither arbitrary curves nor the distribution of production jobs.
Once used for tuning, these cases can serve as regressions only.
"""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys


SPEC = importlib.util.spec_from_file_location(
    'irregular_comparison', Path(__file__).with_name('compare-irregular-packingsolver.py'))
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
poly = BASE.polygon
rect = BASE.rectangle

SEED = 'fabrication-strip-v1'
FAMILIES = ('gussets', 'ribs', 'baffles', 'brackets', 'sockets', 'signs')
# Minimum distances between pieces and from stock edges, in millimetres.
GAPS = [(0, 0), (1, 2), (3, 6), (6.35, 9.525)]
ROTATIONS = [(0,), (0, 180), (0, 90, 180, 270), (0, 45, 90, 180, 225, 270)]


def draw(order, field, lo, hi):
    """Derive an inclusive integer dimension or count independently of draw order."""
    key = f'{SEED}:{order}:{field}'.encode()
    return lo + int.from_bytes(hashlib.sha256(key).digest()[:8], 'big') % (hi - lo + 1)


def stock_order(family, variation):
    index = FAMILIES.index(family)
    n = index * len(GAPS) + variation + 1
    gap, edge = GAPS[variation]
    # Cycle the orientations so a given clearance occurs with several rotation rules.
    rots = ROTATIONS[(index + variation) % len(ROTATIONS)]
    # The template dimensions a, b, and c control the smaller cutouts and tabs.
    w = draw(n, 'w', 136, 194)
    h = draw(n, 'h', 110, 169)
    a = draw(n, 'a', 24, 39)
    b = draw(n, 'b', 32, 47)
    c = draw(n, 'c', 44, 62)
    q = draw(n, 'q', 2, 3)
    height = draw(n, 'strip', 257, 357)
    rows = []

    def add(shape, copies, angles=rots):
        rows.append(dict(shape, copies=copies,
                         allowed_rotations=[dict(start=i, end=i) for i in angles]))

    if family == 'gussets':  # Matched triangular corner gussets, cleats, and tapered tabs.
        add(poly([(0, 0), (w, 0), (0, h)]), q)
        add(poly([(w, 0), (w, h), (0, h)]), q)
        add(poly([(0, 0), (c + a, 0), (c, b), (0, b)]), 3)
        add(rect(b, h - a), 2, (0, 180))
    elif family == 'ribs':  # Tapered ribs with opposite slope supports.
        add(poly([(0, 0), (w + c, 0), (w + c, b), (a, h), (0, h)]), q)
        add(poly([(0, 0), (w, 0), (w - a, h - b), (b, h - b)]), 3)
        add(poly([(0, 0), (c, 0), (c, h), (0, b)]), q)
        add(rect(w - c, a), 2, (0, 180))
    elif family == 'baffles':  # Chamfered speaker baffles, octagonal openings, and braces.
        w += 86
        h += 98
        height += 124
        r = min(w, h) // 2 - a
        x, y, t = w // 2, h // 2, r * 2 // 5
        outer = poly([(0, 0), (w, 0), (w, h - a), (w - a, h), (a, h), (0, h - a)])
        inner = poly([(x - t, y - r), (x + t, y - r), (x + r, y - t),
                      (x + r, y + t), (x + t, y + r), (x - t, y + r),
                      (x - r, y + t), (x - r, y - t)])
        add(dict(outer, holes=[inner]), q)
        add(poly([(0, 0), (c, 0), (c, a), (a, a), (a, c), (0, c)]), 4)
        add(rect(w - a, b), 2, (0, 180))
        add(rect(b, c + a), 2)
    elif family == 'brackets':  # Right-angle mounting brackets and stepped corner tabs.
        add(poly([(0, 0), (w, 0), (w, b), (a, b), (a, h), (0, h)]), 4)
        add(poly([(0, 0), (w - b, 0), (w - b, a), (c, a),
                  (c, a + b), (b // 2, a + b), (b // 2, h), (0, h)]), q)
        add(rect(a + c, b), 3)
    elif family == 'sockets':  # Open sockets, keys, and shouldered supports.
        add(poly([(0, 0), (w, 0), (w, h), (w - a, h),
                  (w - a, b), (a, b), (a, h), (0, h)]), q)
        add(poly([(0, 0), (c, 0), (c, a), (c - 8, a),
                  (c - 8, h - b), (8, h - b), (8, a), (0, a)]), 3)
        add(poly([(0, 0), (w, 0), (w, b), (c, b), (a, h), (0, h)]), 2)
        add(rect(b, c), 2)
    else:  # Directional sign inserts and angled rail ends.
        add(poly([(0, 0), (w - c, 0), (w, h // 2), (w - c, h),
                  (0, h), (c, h // 2)]), q + 1)
        add(poly([(0, 0), (w - b, 0), (w, b), (b, b)]), q)
        add(poly([(0, 0), (c, 0), (c + a, b), (c, h), (0, h)]), 2)
        add(rect(b, c), 3, (0, 180))

    payload = dict(objective='open-dimension-x',
                   parameters={'item_item_minimum_spacing': gap},
                   bin_types=[dict(rect(2440, height), copies=1, item_bin_minimum_spacing=edge)],
                   item_types=rows)
    case = BASE.normalize_upstream(payload, f'held-out-{n:02}')
    case['category'] = 'held_out'
    case['provenance'] = {
        'kind': 'synthetic_holdout', 'seed': SEED, 'order': n,
        'definition_sha256': BASE.canonical_hash(payload),
    }
    return case


def fixtures():
    """Keep this order stable so the study and its per-case hashes can be replayed."""
    return [stock_order(family, variation)
            for family in FAMILIES for variation in range(len(GAPS))]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--output', type=Path, help='Save the JSON array to this file')
    args = parser.parse_args()
    # Use the same bytes for files and pipes, including the final LF on Windows.
    data = json.dumps(fixtures(), sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'
    if args.output is None:
        sys.stdout.buffer.write(data)
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(data)


if __name__ == '__main__':
    main()
