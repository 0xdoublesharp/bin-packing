"""The paired comparison must detect losses even when totals improve."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import unittest

report = runpy.run_path(str(Path(__file__).parents[1] / 'check-packing-performance.py'))['report']


class PerformanceGateTests(unittest.TestCase):
    def setUp(self):
        self.base = {('sheets', 0): (1, 'a', 1, 1), ('sheets', 1): (1, 'b', 3, 0)}
        self.faster = {('sheets', 0): (1, 'a', 1, 1), ('sheets', 1): (1, 'b', 1, 1)}

    def compare(self, current, times=(100, 100)):
        def samples(values):
            return [{key: t for key in self.base} for t in values]

        with redirect_stdout(StringIO()):
            report([self.base, current], [samples([100] * len(times)), samples(times)], 5)

    def test_enforce_each_count_and_certificate_independently(self):
        self.compare(self.faster)
        for count in (1, 2):
            with self.assertRaisesRegex(ValueError, 'certificate'):
                self.compare({**self.faster, ('sheets', 0): (1, 'a', count, 0)})
        with self.assertRaisesRegex(ValueError, 'count'):
            self.compare({**self.base, ('sheets', 1): (1, 'b', 4, 0)})

    def test_reject_different_requests_or_missing_cases(self):
        with self.assertRaisesRegex(ValueError, 'changed input'):
            self.compare({**self.base, ('sheets', 0): (1, 'changed', 1, 1)})
        with self.assertRaisesRegex(ValueError, 'inventories'):
            self.compare({})

    def test_slowdown_budget_applies_even_when_counts_improve(self):
        self.compare(self.faster, (105, 105))
        self.compare(self.faster, (101, 99, 100, 250))
        with self.assertRaisesRegex(ValueError, 'slowdown'):
            self.compare(self.faster, (106, 106))

    def test_optional_per_case_ratio_catches_tail_regressions_hidden_by_totals(self):
        base_runs = [{('sheets', 0): 1000, ('sheets', 1): 100}] * 2
        curr_runs = [{('sheets', 0): 600, ('sheets', 1): 350}] * 2
        with redirect_stdout(StringIO()):
            report([self.base, self.faster], [base_runs, curr_runs], 5)
            with self.assertRaisesRegex(ValueError, 'case ratio'):
                report([self.base, self.faster], [base_runs, curr_runs], 5, max_case_ratio=3.0)
