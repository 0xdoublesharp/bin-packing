#!/usr/bin/env python3
"""Independently check all 160 OR-Library Falkenauer counts and bar layouts.

Use the release packingsolver_compare example with binpack1.txt through
binpack8.txt from https://people.brunel.ac.uk/~mastjjb/jeb/orlib/binpackinfo.html.
The archive's solution fields and the solver's lower bounds are never used
to decide what is optimal. No third-party Python packages are required.
"""

import argparse
from collections import Counter
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_suite(directory):
    seen = set()
    for index in range(1, 9):
        tokens = iter((directory / f'binpack{index}.txt').read_text().split())
        require(int(next(tokens)) == 20, 'expected 20 jobs per file')
        for _ in range(20):
            name = next(tokens)
            require(name not in seen, f'duplicate job {name}')
            seen.add(name)

            def length():
                value = Decimal(next(tokens)) * (10 if index > 4 else 1)
                require(value > 0 and value == int(value), f'{name} has an invalid length')
                return int(value)

            capacity, quantity = length(), int(next(tokens))
            next(tokens)  # Historical solution count, deliberately ignored.
            weights = [length() for _ in range(quantity)]
            require(quantity > 0 and max(weights) <= capacity, f'invalid order {name}')
            yield name, capacity, weights
        require(next(tokens, None) is None, 'unexpected data after final job')


def minimum_bound(capacity, weights):
    """Remove exact pairs, then bound the unavoidable loss on short bars.

    A pair summing to capacity may be isolated. If the pieces occupy two
    different bars, both bars' other cuts fit together in the second bar.
    Once no such pairs remain, each pair wastes at least one unit. If
    singletons waste at least two, subtracting one from every cut leaves
    adjusted load at most capacity - 3 on every bar.
    """
    counts = Counter(weights)
    pairs = 0
    for a in sorted(counts):
        b = capacity - a
        if a > b:
            break
        n = counts[a] // 2 if a == b else min(counts[a], counts[b])
        counts[a] -= n
        counts[b] -= n
        pairs += n
    remaining = list(counts.elements())
    discount = int(capacity > 3 and max(remaining, default=0) <= capacity - 2)
    total = sum(remaining) - discount * len(remaining)
    limit = capacity - 3 * discount
    material = (sum(weights) + capacity - 1) // capacity
    return max(material, pairs + (total + limit - 1) // limit)


def check(binary, name, capacity, weights):
    parts = {str(i): weight for i, weight in enumerate(weights)}
    request = {
        'dimension': 'one_d_count', 'options': {'seed': 13, 'multistart_runs': 8},
        'warmups': 0, 'repeats': 1, 'max_states': 0,
        'problem': {
            'stock': [{'name': 'bar', 'length': capacity, 'cost': 1}],
            'demands': [{'name': i, 'length': w, 'quantity': 1} for i, w in parts.items()],
        },
    }
    result = subprocess.run(
        [binary], input=json.dumps(request), stdout=subprocess.PIPE, check=True, text=True,
        env={**os.environ, 'RAYON_NUM_THREADS': '1'},
    )
    answer = json.loads(result.stdout)['variants'][0]['result']
    used = len(answer['layouts'])
    require(not answer['unplaced'] and answer['stock_count'] == used, f'{name} incomplete')
    for bar in answer['layouts']:
        require(bar['stock_name'] == 'bar' and bar['stock_length'] == capacity, name)
        require(bar['cuts'] and sum(c['length'] for c in bar['cuts']) <= capacity, name)
        for cut in bar['cuts']:
            require(parts.pop(cut['name'], None) == cut['length'], f'{name} invalid cut')
    require(not parts, f'{name} missing cuts')
    bound = minimum_bound(capacity, weights)
    require(used == bound, f'{name} used {used} bars, independent bound {bound}')
    require(answer['exact'] and answer['lower_bound'] == used, f'{name} inconsistent status')
    return used


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    results = [check(args.binary.resolve(), *job) for job in read_suite(args.directory)]
    print(f'{len(results)} verified optima, {sum(results)} bars '
          f'({sum(results[:80])} uniform, {sum(results[80:])} triplets)')


if __name__ == '__main__':
    main()
