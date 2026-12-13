"""Exercise the paired strip report with synthetic measurements and no solver."""

from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / 'benchmark-irregular-strip.py'
BENCH = runpy.run_path(str(SCRIPT))
CASE = {'name': 'small', 'options': {'objective': 'open_dimension_x'}}
BINARIES = {'baseline': 'old', 'strip': 'new'}


def sample(width, strip=False, missing=0):
    label = 'native_irregular_strip' if strip else 'native_irregular_contact'
    solution = {'algorithm': label, 'layouts': [{'used_width': width}]}
    return {'request_sha256': 'same', 'median_internal_seconds': 0.001, 'process_seconds_all_samples': 0.005,
            'validated': {'used_width': width, 'feasible': not missing, 'unplaced_quantities': [missing]},
            'full_result': {'variants': [{'result': solution}]}}


def paired(*samples):
    with patch.object(BENCH['BASE'], 'run_rust', side_effect=samples) as mocked:
        row = BENCH['measure'](CASE, BINARIES, None, {}, len(samples) // 2, 0)
        return row, [(call.args[1], call.args[3].strip) for call in mocked.call_args_list]


class StripBenchmarkTests(unittest.TestCase):
    def test_alternation_and_unweighted_savings(self):
        small, order = paired(sample(10), sample(5, True), sample(5, True), sample(10))
        self.assertEqual(order, [('old', False), ('new', True), ('new', True), ('old', False)])
        large, _ = paired(sample(100), sample(100))
        summary = BENCH['summarize']([small, large])
        self.assertEqual(summary['mean_job_width_saved_pct'], 25)
        self.assertAlmostEqual(summary['total_width_saved_pct'], 100 * 5 / 110)
        self.assertEqual(summary['fallbacks'], 1)
        self.assertEqual(summary['strip_vs_baseline'], {'win': 1, 'tie': 1, 'loss': 0})

    def test_incomplete_pair_cannot_claim_savings(self):
        row, _ = paired(sample(8), sample(1, missing=1))
        summary = BENCH['summarize']([row])
        self.assertEqual(row['outcome'], 'loss')
        self.assertEqual(summary['strip']['complete'], 0)
        self.assertEqual(summary['paired_jobs'], 0)
        self.assertIsNone(summary['mean_job_width_saved_pct'])
        self.assertIsNone(summary['total_width_saved_pct'])

    def test_reference_ranks_shortfalls_first_and_excludes_them_from_totals(self):
        rows = []
        for ours, missing, theirs in [(4, 0, (1, 1)), (2, 1, (0, 6)), (3, 0, (0, 3))]:
            row, _ = paired(sample(9), sample(ours, True, missing))
            row['reference'] = {'median_score': theirs, 'median_ms': 20, 'scores': [theirs],
                                'all_samples_same_quality': True}
            rows.append(row)
        result = BENCH['compare_reference'](rows)
        self.assertEqual([result[k] for k in ('win', 'tie', 'loss', 'paired_jobs')], [1, 1, 1, 1])
        self.assertEqual(result['paired_reference_width'], 3)

    def test_reference_shortfall_in_one_sample_excludes_the_pair_from_totals(self):
        row, _ = paired(sample(8), sample(5, True))
        row['reference'] = {'median_score': (0, 6), 'scores': [(0, 6), (0, 6), (1, 1)],
                            'median_ms': 20, 'all_samples_same_quality': False}
        result = BENCH['compare_reference']([row])
        self.assertEqual(result['variable_quality_jobs'], ['small'])
        self.assertEqual(result['paired_jobs'], 0)
        self.assertEqual(result['paired_strip_width'], 0)
        self.assertIsNone(result['paired_reference_median_ms'])

    def test_changed_inputs_or_placements_abort(self):
        with self.assertRaisesRegex(ValueError, 'mismatched paired inputs'):
            paired(sample(10), dict(sample(5, True), request_sha256='changed'))
        with self.assertRaisesRegex(ValueError, 'changed across repeats'):
            paired(sample(10), sample(5, True), sample(6, True), sample(10))


if __name__ == '__main__':
    unittest.main()
