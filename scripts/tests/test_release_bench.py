"""Paired timing and layout validation without a binary or PackingSolver wheel."""

from collections import Counter
import importlib.util
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / 'release_bench.py'
SPEC = importlib.util.spec_from_file_location('release_bench', SCRIPT)
BENCH = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BENCH)


def bars():
    return dict(name='short bars', dimension='one_d', problem=dict(
        stock=[dict(name='stock', length=10, cost=1)],
        demands=[dict(name='A', length=4, quantity=2)]))


def bar_result():
    layout = dict(stock_name='stock', stock_length=10, used_length=8,
                  cuts=[dict(name='A', length=4), dict(name='A', length=4)])
    return dict(stock_count=1, layouts=[layout], unplaced=[])


def reference_bin(items, copies=1):
    packed = SimpleNamespace(bin_type_id=0, copies=copies, items=items)
    return SimpleNamespace(number_of_different_bins=lambda: 1, bin=lambda _: packed,
                           number_of_bins=lambda: copies, number_of_items=lambda: copies * len(items))


class ReleaseBenchTests(unittest.TestCase):
    def test_bar_comparison_rejects_unsupported_gaps_before_sampling(self):
        for key in ('kerf', 'trim'):
            case = bars()
            case['problem']['stock'][0][key] = 1
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'kerf and trim'):
                BENCH.paired(case, 0, lambda _: self.fail('unexpected solve'))

    def test_suite_retains_originals_and_adds_medium_jobs_in_every_dimension(self):
        cases = list(BENCH.cases())
        self.assertEqual(cases[:22], BENCH.CHECK.generated_cases())
        self.assertEqual(cases, list(BENCH.cases()))
        self.assertEqual(len({c['name'] for c in cases}), 70)
        self.assertEqual(Counter(c['dimension'] for c in cases),
                         {'one_d': 24, 'two_d': 24, 'three_d': 22})
        medium = [c for c in cases if '-medium-' in c['name']]
        self.assertEqual(Counter(c['dimension'] for c in medium),
                         {'one_d': 12, 'two_d': 12, 'three_d': 12})

    def test_paired_order_warmup_and_partial_score(self):
        calls = []
        samples = {key: iter([1000, 10, 40, 30, 20, 50]) for key in ('ours', 'reference')}

        def run(method):
            calls.append(method)
            return (2 if method == 'ours' else None), next(samples[method])

        result = BENCH.paired(bars(), 0, run)
        self.assertEqual(calls, ['reference', 'ours', 'ours', 'reference'] * 3)
        self.assertEqual(result, dict(name='short bars', dimension='1D', ours=2,
                                      reference=None, ours_ns=30, reference_ns=30))

    def test_unstable_counts_and_missing_timings_abort(self):
        for values in [[(1, 1), (1, 1), (1, 1), (2, 1)], [(1, 0)], [(False, 1)]]:
            sequence = iter(values)
            with self.assertRaises(ValueError):
                BENCH.paired(bars(), 1, lambda _: next(sequence))

    def test_rust_checks_missing_copies_and_used_length(self):
        result = bar_result()
        self.assertEqual(BENCH.rust_count(bars(), result), 1)
        layout = result['layouts'][0]
        cut = layout['cuts'].pop()
        layout['used_length'] = 4
        with self.assertRaises(ValueError):
            BENCH.rust_count(bars(), result)
        result['unplaced'] = [cut]
        self.assertIsNone(BENCH.rust_count(bars(), result))
        layout['used_length'] = 8
        with self.assertRaises(ValueError):
            BENCH.rust_count(bars(), result)

    def test_reference_counts_copies_and_rejects_overlap_and_overflow(self):
        first = SimpleNamespace(item_type_id=0, start=0)
        self.assertEqual(BENCH.reference_count(bars(), reference_bin([first], copies=2)), 2)
        self.assertIsNone(BENCH.reference_count(bars(), reference_bin([first])))
        for start in (3, 7):
            second = SimpleNamespace(item_type_id=0, start=start)
            with self.assertRaises(ValueError):
                BENCH.reference_count(bars(), reference_bin([first, second]))

    def test_partial_rectangles_still_require_valid_geometry_and_inventory(self):
        case = BENCH.CHECK.case_2d('squares', 'test', (2, 2), [(1, 1, 3, False)])
        missing = dict(case['problem']['demands'][0], quantity=1)
        parts = [dict(name='part_0', x=x, y=0, width=1, height=1, rotated=False) for x in (0, 1)]
        layout = dict(sheet_name='stock', cost=1, width=2, height=2, placements=parts,
                      used_area=2, waste_area=2, kerf_area=0)
        result = dict(sheet_count=1, layouts=[layout], unplaced=[missing],
                      total_cost=1, total_waste_area=2, total_kerf_area=0)
        self.assertIsNone(BENCH.rust_count(case, result))
        parts[1]['x'] = 0
        with self.assertRaisesRegex(ValueError, 'overlapping'):
            BENCH.rust_count(case, result)
        parts[1]['x'] = 1
        missing['quantity'] = 2
        with self.assertRaisesRegex(ValueError, 'duplicated demand'):
            BENCH.rust_count(case, result)

    def test_reference_rotation_must_be_enabled(self):
        case = BENCH.CHECK.case_3d('fixed', 'test', (6, 6, 6), [(2, 3, 4, 1, 1)])
        item = SimpleNamespace(item_type_id=0, x=0, y=0, z=0,
                               rotation=SimpleNamespace(name='XZY'))
        with self.assertRaisesRegex(ValueError, 'disallowed rotation'):
            BENCH.reference_count(case, reference_bin([item]))

    def test_only_matching_release_binary_is_accepted(self):
        packet = dict(release_build=True, crate_version=BENCH.CRATE_VERSION,
                      dimension='one_d_count', variants=[dict(variant='ordinary',
                                                             samples_ns=[42], result=bar_result())])
        with patch.object(BENCH, 'invoke', return_value=packet):
            self.assertEqual(BENCH.sample('solver', bars(), 'ours'), (1, 42))
            packet['crate_version'] = 'wrong'
            with self.assertRaises(ValueError):
                BENCH.sample('solver', bars(), 'ours')


if __name__ == '__main__':
    unittest.main()
