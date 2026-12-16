"""Budget accounting for the optional production nesting comparison."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import MagicMock, patch


SCRIPT = Path(__file__).resolve().parents[1] / 'compare-production-nesting.py'
SPEC = importlib.util.spec_from_file_location('production_nesting', SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
STUBS = {name: MagicMock() for name in ('packingsolver', 'packingsolver.irregular', 'spyrrow')}
try:
    from shapely import STRtree
except ImportError:
    STUBS['shapely'] = MagicMock()
with patch.dict(sys.modules, STUBS):
    SPEC.loader.exec_module(MODULE)


@unittest.skipIf('shapely' in STUBS, 'needs the optional benchmark geometry dependency')
class ReadbackTests(unittest.TestCase):
    def pair(self, x, gap=0):
        rows = [([(0, 0), (2, 0), (2, 1), (0, 1)], 2)]
        parts = [(0, 0, 0, 0, False), (0, 0, x, 0, False)]
        diagnostics = {}
        return MODULE.check(2, rows, parts, diagnostics, gap), diagnostics

    def test_shared_edge_and_requested_clearance(self):
        self.assertEqual(self.pair(2)[0], ('valid', 4))
        self.assertEqual(self.pair(2.5, 0.5)[0], ('valid', 4.5))
        self.assertEqual(self.pair(2.5 - 2 ** -48, 0.5)[0], ('spacing', None))
        result, details = self.pair(2.25, 0.5)
        self.assertEqual(result, ('spacing', None))
        self.assertEqual(details['spacing_shortfall'], 0.25)
        self.assertEqual(details['overlap_pairs'], 0)

    def test_small_overlap_never_supplies_a_comparison_width(self):
        result, details = self.pair(2 - 2 ** -45)
        self.assertEqual(result, ('overlap', None))
        self.assertEqual(details['overlap_pairs'], 1)
        self.assertEqual(details['max_overlap_area'], 2 ** -45)
        self.assertEqual(self.pair(-3)[0], ('outside', None))


class TimedSearchTests(unittest.TestCase):
    def test_challenge_orders_are_reproducible_and_use_the_large_order_solver(self):
        cases = list(MODULE.orders(False, False, challenge=True))
        self.assertEqual(cases, list(MODULE.orders(False, False, challenge=True)))
        self.assertEqual(len({name for name, *_ in cases}), 12)
        for _, _, rows, _ in cases:
            self.assertEqual(len(rows), 6)
            self.assertGreater(sum(count for _, count in rows), 64)
            self.assertTrue(any(min(x for x, _ in points) != 0 for points, _ in rows))

    def test_only_completed_improvements_count(self):
        # The best result arrives too late. A worse second trial must not
        # replace the baseline, even though it used the full state allowance.
        results = [(80, ['fast'], 100), (60, ['max'], 105),
                   (200, ['better'], 93), (1500, ['late'], 80)]
        clock = [0, 0, .12, .12, .2, .2, .45, .45, 2.01]
        with patch.object(MODULE, 'native', side_effect=results) as solve, \
                patch.object(MODULE.time, 'perf_counter', side_effect=clock):
            runs = list(MODULE.timed_native('binary', 10, [([], 1)], 1))
        self.assertEqual([r[2] for r in runs],
                         [['fast'], ['max'], [], ['fast'], ['better'], ['better'], ['better']])
        self.assertEqual(runs[-1][3], dict(budget_ms=2000, trials=3))
        self.assertAlmostEqual(solve.call_args.kwargs['timeout'], 1.55)

    def test_timeout_keeps_fast_layout(self):
        results = [(30, ['fast'], 100), subprocess.TimeoutExpired('binary', 1.95)]
        with patch.object(MODULE, 'native', side_effect=results), \
                patch.object(MODULE.time, 'perf_counter', side_effect=[0, 0, .05, .05]):
            runs = list(MODULE.timed_native('binary', 10, [([], 1)], 1))
        self.assertIsNone(runs[1][1])
        self.assertTrue(all(r[2] == ['fast'] for r in runs[2:]))
