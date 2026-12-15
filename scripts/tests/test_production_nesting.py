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
with patch.dict(sys.modules, {name: MagicMock() for name in
                             ('packingsolver', 'packingsolver.irregular', 'spyrrow', 'shapely')}):
    SPEC.loader.exec_module(MODULE)


class TimedSearchTests(unittest.TestCase):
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
