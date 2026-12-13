#!/usr/bin/env python3
"""Generate 36 synthetic polygon orders in millimetres.

The default v2 holdout and the v3 replication use separate fixed seeds.
They represent the same six fabrication families with six orders each.
The model slices are sections of a synthetic loft.
Real production orders can have very different shapes and constraints.

Run with python3 -B and pipe stdout to a file on Scratch or use --output.
"""

import argparse
from functools import partial
import hashlib
import json
from pathlib import Path
import runpy
import sys


BASE = runpy.run_path(str(Path(__file__).with_name('irregular-strip-fixtures.py')))['BASE']
poly = BASE.polygon
rect = BASE.rectangle
FAMILIES = ('tapered-ribs', 'speaker-panels', 'model-slices', 'dovetails', 'stands', 'mitered-rails')
SEED = 'fabrication-strip-v2'
REPLICATION_SEED = 'fabrication-strip-v3'
GAPS = ((0, 0), (2, 4), (4, 7), (1, 0), (0, 5), (6, 9))
ROTATIONS = ((0,), (0, 180), (0, 90, 180, 270))


def draw(order, field, lo, hi, *, seed=SEED):
    """Use independent deterministic draws so adding fields cannot shift the rest."""
    digest = hashlib.sha256(f'{seed}:{order}:{field}'.encode()).digest()
    return lo + int.from_bytes(digest[:8], 'big') % (hi - lo + 1)


def section(w, h, neck, station):
    """Interpolate two asymmetric end sections, rounding each vertex to a millimetre."""
    front = [(0, 25), (23, 4), (57, 14), (88, 0), (100, 19),
             (90, 43), (97, 64), (77, 96), (52, 83), (31, 100),
             (3, 75), (neck, 50)]
    rear = [(6, 14), (35, 0), (50, 20), (77, 5), (96, 32),
            (100 - neck, 58), (100, 82), (64, 100), (48, 73), (19, 94),
            (0, 60), (8, 37)]
    return poly([((w * (a * (3 - station) + c * station) + 150) // 300,
                  (h * (b * (3 - station) + d * station) + 150) // 300)
                 for (a, b), (c, d) in zip(front, rear)])


def stock_order(family, variant, *, seed=SEED):
    index = FAMILIES.index(family)
    n = index * len(GAPS) + variant + 1
    sample = partial(draw, n, seed=seed)
    gap, edge = GAPS[variant]
    angles = ROTATIONS[(index + variant) % len(ROTATIONS)]
    # Permute the stock heights across families instead of tying a height to a gap.
    height = (204, 258, 302, 227, 318, 278)[(variant + index) % 6] + sample('trim', -8, 8)
    w, h = sample('width', 138, 183), sample('height', 108, 144)
    t, s = sample('tab', 18, 27), sample('shoulder', 28, 39)
    q = sample('copies', 2, 4)
    rows = []

    def add(shape, copies, rotations=angles):
        rows.append(dict(shape, copies=copies,
                         allowed_rotations=[dict(start=a, end=a) for a in rotations]))

    if family == 'tapered-ribs':
        # A raked lower edge, a stepped seat, and a narrow opposing support.
        add(poly([(0, t), (w, 0), (w, t + 7), (s, h), (0, h - t)]), q)
        add(poly([(0, 0), (w - s, 0), (w - s, t), (w, t),
                  (w, h), (w - t, h), (0, s)]), 3)
        add(poly([(0, 0), (t, 0), (s + t, h - t), (s, h), (0, t)]), q)
        add(poly([(0, 0), (w, 0), (w - s, t), (t, t)]), 2, (0, 180))
    elif family == 'speaker-panels':
        # Sloped cabinet sides and baffles with separate driver and port openings.
        height += 154
        a, b = w + 70, h + 155
        x, y = a // 2, b * 3 // 5
        r = min(x - 42, b * 2 // 5 - 25)
        driver = poly([(x + u * r // 100, y + v * r // 100) for u, v in
                       [(100, 0), (87, 50), (50, 87), (0, 100), (-50, 87), (-87, 50),
                        (-100, 0), (-87, -50), (-50, -87), (0, -100), (50, -87), (87, -50)]])
        face = poly([(0, 0), (a, 0), (a, b - s), (a - t, b), (t, b), (0, b - s)])
        add(dict(face, holes=[driver, rect(w, t, 35, t)]), 2)
        add(poly([(0, 0), (w + s, 0), (w - t, b), (0, b - t)]), 2)
        add(poly([(0, 0), (w, 0), (w, s), (w - t, s), (w - 2 * t, t),
                  (2 * t, t), (t, s), (0, s)]), q)
        add(rect(t * 2, s), 4)
    elif family == 'model-slices':
        for station in range(4):
            add(section(w, h, s, station), sample(f'slice-{station}', 2, 3))
    elif family == 'dovetails':
        x = w // 2
        add(poly([(0, 0), (w, 0), (w, s), (x + t, s), (x + s, s + t),
                  (x - s, s + t), (x - t, s), (0, s)]), q)
        add(poly([(0, 0), (x - t, 0), (x - s, t), (x + s, t),
                  (x + t, 0), (w, 0), (w, h), (0, h)]), 2)
        add(poly([(0, 0), (s, 0), (t, s), (0, s)]), q + 1)
        add(rect(w - s, t), 2, (0, 180))
        add(poly([(0, 0), (s, 0), (0, h - s)]), 2)
    elif family == 'stands':
        add(poly([(0, 0), (w, 0), (w, t), (w - s, t), (s, h),
                  (t, h), (s, 2 * t), (0, t)]), q + 1)
        add(poly([(0, 0), (w, 0), (w, h // 2), (w - t, h // 2),
                  (w - t, t), (t, t), (t, h - s), (0, h)]), q)
        add(poly([(0, t), (s, 0), (w, s), (w - t, s + t), (s, 2 * t)]), 4)
    else:  # Frame rails cut with dissimilar mitres at opposite ends.
        add(poly([(0, 0), (w + s, 0), (w, s), (t, s)]), q + 2)
        add(poly([(s, 0), (w - t, 0), (w, s), (0, s)]), 4)
        add(poly([(0, 0), (t, 0), (s, h - s), (t, h), (0, h - t)]), q)

    payload = dict(objective='open-dimension-x',
                   parameters={'item_item_minimum_spacing': gap},
                   bin_types=[dict(rect(2440, height), copies=1, item_bin_minimum_spacing=edge)],
                   item_types=rows)
    version = seed.rsplit('-', 1)[-1]
    case = BASE.normalize_upstream(payload, f'holdout-{version}-{n:02}')
    case['category'] = 'held_out'
    case['provenance'] = dict(kind='synthetic_holdout', seed=seed, family=family, order=n,
                              definition_sha256=BASE.canonical_hash(payload))
    return case


def fixtures(replication=False):
    """Return the 36 orders in the frozen family and variation order."""
    seed = REPLICATION_SEED if replication else SEED
    return [stock_order(family, variant, seed=seed) for family in FAMILIES for variant in range(len(GAPS))]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--output', type=Path, help='Save the JSON array to a new file')
    parser.add_argument('--replication', action='store_true', help='Use the independent v3 replication seed')
    args = parser.parse_args()
    cases = fixtures(replication=args.replication)
    data = json.dumps(cases, sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'
    if args.output is None:
        sys.stdout.buffer.write(data)
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open('xb') as stream:
            stream.write(data)


if __name__ == '__main__':
    main()
