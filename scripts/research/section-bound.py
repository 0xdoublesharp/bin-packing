#!/usr/bin/env python3
"""Certify a proposed price cap per bin for small, repeated 3D box orders.

    python3 scripts/research/section-bound.py order.json --prices 2 3 --capacity 10

Use '-' for stdin. The input is one ThreeDProblem (one bin type, positive
integer dimensions, ordinary six-bit allowed_rotations). Prices are integers
in demand order. Optional research environment tested with Python 3.12,
NumPy 2.5.5 and SciPy 1.18.1. Use --include-witnesses for JSON on stdout
and --replay PATH to reuse only the integer witness matrices from that JSON.
Replay recomputes all claims for the supplied order, prices and capacity
with just NumPy. It ignores any saved summary or lower bound.

A bin whose total price exceeds the proposed cap has a volume-feasible
count vector p. For each such p, consider planes perpendicular to either
of the two longest bin axes. Every section is a packing of rectangles.
Its counts are bounded by p, and it satisfies all 81 products of the
one-dimensional conservative scales used in three_d/hybrid.rs.

Assign nonnegative charges h[k,r] to each orientation r on each axis k.
Let M[k] be their maximum sum on any allowed section. Integrate the
charges over a uniformly chosen plane on each axis. A box contributes
h[k,r] times its fractional extent on k. Sum over axes BEFORE minimizing
over rotations of that box. If the resulting minimum for p exceeds the
sum of the M[k], this p is impossible. Boundary planes have measure zero.

The LP only proposes charges. Every exclusion requires strict integer
verification against a complete relaxation. Search limits or missing
witnesses are inconclusive. This proves a count lower bound for complete
orthogonal packings, without checking a layout, costs or stock availability.
The catalogue limits are five types, 4096 volume patterns, 128 over-cap
patterns and 32768 sections per axis with up to 64 rectangles each.
"""

import argparse
from itertools import permutations
import json
import math
from pathlib import Path
import sys

import numpy as np


MAX_TYPES = 5
MAX_PATTERNS = 4096
MAX_CHALLENGES = 128
MAX_SECTIONS = 32768
MAX_DEPTH = 64
PRICE_SCALE = 1_000_000
SCALE = 840  # lcm(1, ..., 8)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def integer(value, maximum, label):
    require(type(value) is int and 1 <= value <= maximum, f'invalid {label}')
    return value


def dimensions(row):
    return tuple(integer(row[key], 32768, key) for key in ('width', 'height', 'depth'))


def read_order(order):
    require(len(order['bins']) == 1, 'expected a single bin type')
    size = dimensions(order['bins'][0])
    require(1 <= len(order['demands']) <= MAX_TYPES, 'unsupported number of types')
    quantities, volumes, edges, kinds = [], [], [], []
    for i, row in enumerate(order['demands']):
        box = dimensions(row)
        quantities.append(integer(row['quantity'], 2**32 - 1, 'quantity'))
        volumes.append(math.prod(box))
        mask = integer(row.get('allowed_rotations', 63), 63, 'rotation mask')
        # itertools follows the Rust mask order, even for repeated sides.
        rotations = sorted({r for j, r in enumerate(permutations(box))
                            if mask & (1 << j) and all(x <= y for x, y in zip(r, size))})
        require(rotations, f'demand {i} has no fitting orientation')
        edges.extend(rotations)
        kinds.extend([i] * len(rotations))
    return size, quantities, volumes, np.array(edges, dtype=np.int64), np.array(kinds)


def challenges(size, quantities, volumes, prices, capacity):
    """Enumerate whole-bin counts. Abort instead of dropping any prefix."""
    partial = [((), math.prod(size), 0)]
    for q, volume, price in zip(quantities, volumes, prices):
        following = []
        for counts, room, value in partial:
            copies = min(q, room // volume)
            require(len(following) + copies + 1 <= MAX_PATTERNS, 'volume catalogue cap')
            following.extend((counts + (n,), room - n * volume, value + n * price)
                             for n in range(copies + 1))
        partial = following
    bad = [p for p, _, value in partial if value > capacity]
    require(len(bad) <= MAX_CHALLENGES, 'too many over-capacity patterns')
    return len(partial), bad


def scales(edges, side):
    """Identity and Fekete–Schepers scales, common denominator 840 * side."""
    rows = [SCALE * edges]
    for k in range(1, 9):
        x = (k + 1) * edges
        rows.append(np.where(x % side == 0, rows[0], (x // side) * (SCALE // k) * side))
    return np.array(rows)


def sections(axis, size, edges):
    """Extend multisets in orientation order. Nonnegative loads prune all supersets."""
    i, j = (axis + 1) % 3, (axis + 2) % 3
    left, right = scales(edges[:, i], size[i]), scales(edges[:, j], size[j])
    loads = (left[:, None, :] * right).reshape(-1, len(edges)).T
    limit = size[i] * size[j] * SCALE**2
    # Even one attempted extension past the depth cap fits in signed int64.
    assert (MAX_DEPTH + 1) * limit < 2**63
    current = np.eye(len(edges), dtype=np.int64)
    levels = []
    while len(current):
        require(len(levels) < MAX_DEPTH, 'section depth cap')
        require(sum(map(len, levels)) + len(current) <= MAX_SECTIONS, 'section catalogue cap')
        levels.append(current)
        last = len(edges) - 1 - (current[:, ::-1] != 0).argmax(axis=1)
        extensions = []
        for r in range(len(edges)):
            candidates = current[last <= r]
            candidates[:, r] += 1
            extensions.append(candidates[(candidates @ loads <= limit).all(axis=1)])
            require(sum(map(len, extensions)) <= MAX_SECTIONS, 'section catalogue cap')
        current = np.vstack(extensions)
    return np.vstack(levels)


def propose(counts, ratios, incidence, tables):
    """Solve the continuous price relaxation, adding violated section constraints."""
    from scipy.optimize import linprog

    # Variables are per-type contributions, two orientation price vectors
    # and two section maxima. Normalize the sum of maxima to at most one.
    n, m = incidence.shape
    matrix = np.zeros((n + 1, m + 2 * n + 2))
    matrix[:n, :m] = incidence
    matrix[-1, -2:] = 1
    starts = (m, m + n)
    for start, fraction in zip(starts, ratios):
        matrix[:n, start:start + n] = -np.diag(fraction)
    rhs = np.r_[np.zeros(n), 1]
    objective = np.r_[-np.array(counts), np.zeros(2 * n + 2)]
    for _ in range(96):
        lp = linprog(objective, matrix, rhs, bounds=(0, 1), method='highs')
        require(lp.success, 'price search inconclusive')
        additional = []
        for k, (start, table) in enumerate(zip(starts, tables)):
            scores = table @ lp.x[start:start + n]
            violated = np.flatnonzero(scores > lp.x[-2 + k] + 1e-7)
            if len(violated):
                selected = violated[np.argsort(scores[violated])[-14:]]
                rows = np.zeros((len(selected), len(objective)))
                rows[:, start:start + n] = table[selected]
                rows[:, -2 + k] = -1
                additional.append(rows)
        if not additional:
            h = lp.x[m:-2].reshape(2, n)
            require(np.isfinite(h).all(), 'non-finite price proposal')
            return np.rint(np.clip(h, 0, 1) * PRICE_SCALE).astype(np.int64)
        matrix = np.vstack([matrix, *additional])
        rhs = np.r_[rhs, np.zeros(len(matrix) - len(rhs))]
    raise ValueError('price search iteration cap')


def replay(counts, prices, tables, axes, size, edges, kinds):
    """Check a proposed exclusion. Only bounded section dot products use int64."""
    assert MAX_DEPTH * PRICE_SCALE < 2**63
    require(prices.shape == (2, len(edges)) and prices.dtype == np.int64
            and 0 <= prices.min() and prices.max() <= PRICE_SCALE, 'invalid witness')
    denominator = math.lcm(*size)
    capacity = sum(int((table @ h).max()) for table, h in zip(tables, prices))
    charges = [sum(int(prices[k, r]) * int(edge[a]) * (denominator // size[a])
                   for k, a in enumerate(axes)) for r, edge in enumerate(edges)]
    minimum = sum(q * min(charges[r] for r in np.flatnonzero(kinds == i))
                  for i, q in enumerate(counts))
    return minimum > denominator * capacity


def read_witnesses(path, n):
    data = json.loads(path.read_text())['witnesses']
    require(isinstance(data, list) and len(data) <= MAX_CHALLENGES, 'invalid witness list')
    for matrix in data:
        require(len(matrix) == 2 and all(len(row) == n for row in matrix), 'wrong witness size')
        require(all(type(x) is int and 0 <= x <= PRICE_SCALE for row in matrix for x in row),
                'invalid section price')
    return [np.array(matrix, dtype=np.int64) for matrix in data]


def certify(order, args):
    size, quantities, volumes, edges, kinds = read_order(order)
    require(len(args.prices) == len(quantities) and min(args.prices) >= 0 and any(args.prices),
            'supply one nonnegative price per demand and at least one positive price')
    require(args.capacity > 0, 'capacity must be positive')
    total, bad = challenges(size, quantities, volumes, args.prices, args.capacity)
    axes = sorted(range(3), key=lambda k: -size[k])[:2]
    incidence = np.eye(len(quantities), dtype=np.int64)[kinds]
    catalogues = [sections(k, size, edges) for k in axes] if bad else []
    by_type = [z @ incidence for z in catalogues]
    witnesses = read_witnesses(args.replay, len(edges)) if args.replay else []
    for counts in bad:
        tables = [z[(types <= counts).all(axis=1)] for z, types in zip(catalogues, by_type)]
        if any(replay(counts, h, tables, axes, size, edges, kinds) for h in witnesses):
            continue
        require(not args.replay, f'no valid witness for {counts}')
        ratios = [edges[:, k] / size[k] for k in axes]
        h = propose(counts, ratios, incidence, tables)
        require(replay(counts, h, tables, axes, size, edges, kinds),
                f'inconclusive for {counts}, no bound issued')
        witnesses.append(h)
    value = sum(p * q for p, q in zip(args.prices, quantities))
    result = {
        'prices': args.prices, 'capacity': args.capacity, 'total_price': value,
        'lower_bound': (value + args.capacity - 1) // args.capacity,
        'volume_patterns': total, 'excluded': len(bad), 'axes': axes,
        'section_counts': list(map(len, catalogues)), 'witness_count': len(witnesses),
    }
    if args.include_witnesses:
        result['witnesses'] = [h.tolist() for h in witnesses]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('order', help='ThreeDProblem JSON file or - for stdin')
    parser.add_argument('--prices', required=True, type=int, nargs='+')
    parser.add_argument('--capacity', required=True, type=int, help='proposed per-bin price cap')
    parser.add_argument('--include-witnesses', action='store_true')
    parser.add_argument('--replay', type=Path, help='recheck saved stdout without an LP solver')
    args = parser.parse_args()
    try:
        text = sys.stdin.read() if args.order == '-' else Path(args.order).read_text()
        print(json.dumps(certify(json.loads(text), args)))
    except (ImportError, OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
