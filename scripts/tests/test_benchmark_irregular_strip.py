"""Exercise the paired strip report with synthetic measurements and no solver."""

from io import StringIO
import hashlib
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
    def test_holdout_loaded_separately_from_original_fixtures(self):
        self.assertEqual(BENCH['inputs'](None), BENCH['FIXTURES']['fixtures']())
        generator = runpy.run_path(str(SCRIPT.with_name('irregular-strip-holdout.py')))
        self.assertEqual(BENCH['inputs'](None, holdout=True), generator['fixtures']())
        self.assertEqual(BENCH['inputs'](None, replication=True), generator['fixtures'](replication=True))

    def test_benchmark_and_generators_fingerprinted(self):
        hashes = BENCH['script_hashes']()
        self.assertEqual(set(hashes), {'scripts/' + f for f in [
            'benchmark-irregular-strip.py', 'irregular-strip-fixtures.py', 'irregular-strip-holdout.py']})
        for name, digest in hashes.items():
            self.assertEqual(digest, hashlib.sha256((SCRIPT.parents[1] / name).read_bytes()).hexdigest())

    def test_cli_rejects_conflicting_suites_and_identical_strip_binaries(self):
        cli = [str(SCRIPT), '--rust-binary', 'candidate']
        for flags, reason in [
            (['--replication', '--holdout'], 'not allowed'),
            (['--baseline-strip'], 'explicit --baseline-binary'),
            (['--baseline-strip', '--baseline-binary', 'candidate'], 'different from'),
            (['--baseline-strip', '--baseline-binary', 'copy'], 'different from'),
        ]:
            with (self.subTest(flags=flags), patch('sys.argv', cli + flags),
                  patch('sys.stderr', new_callable=StringIO) as errors,
                  patch.object(BENCH['BASE'], 'file_hash', return_value='same'),
                  self.assertRaises(SystemExit) as caught):
                BENCH['main']()
            self.assertEqual(caught.exception.code, 2)
            self.assertIn(reason, errors.getvalue())

    def test_cold_interleaving_discards_one_process_per_method_and_preserves_scores(self):
        calls = []
        folders = set()

        def rust(case, binary, folder, settings, env):
            self.assertEqual((settings.warmups, settings.repeats, settings.strip), (0, 1, True))
            warmup = binary not in calls
            calls.append(binary)
            result = sample(10 if binary == 'old' else 5, True)
            if warmup:
                result['median_internal_seconds'] = 9
            return result

        def peer(case, binary, folder, settings, env):
            self.assertEqual((settings.warmups, settings.repeats), (0, 1))
            self.assertEqual((settings.time_limit, settings.tree_queue), (0.05, 8))
            self.assertNotIn(folder, folders)
            folders.add(folder)
            i = calls.count(binary)
            calls.append(binary)
            return {'samples': [{'validated': sample([99, 6, 4, 5][i])['validated'],
                                 'process_seconds': 0.01, 'internal_seconds': [8, 0.003, 0.001, 0.002][i],
                                 'certificate_sha256': str(i)}]}

        with (patch.object(BENCH['BASE'], 'run_rust', side_effect=rust),
              patch.object(BENCH['BASE'], 'run_upstream', side_effect=peer), patch.object(Path, 'mkdir')):
            row = BENCH['measure'](CASE, dict(BINARIES, reference='peer'), Path('unused'), {}, 3, 0,
                                   cold_interleaved=True, baseline_strip=True, time_limit=0.05, tree_queue=8)
        self.assertEqual(calls, ['peer', 'old', 'new', 'old', 'new', 'peer',
                                 'new', 'peer', 'old', 'peer', 'old', 'new'])
        for method in BENCH['MODES']:
            self.assertEqual(row[method]['samples_ms'], [1, 1, 1])
            self.assertEqual(row[method]['process_ms_including_warmup'], [5, 5, 5])
            self.assertEqual(row[method]['median_process_ms'], 5)
        result = row['reference']
        self.assertEqual(result['median_score'], (0, 5))
        self.assertEqual(result['median_ms'], 2)
        self.assertEqual(result['median_process_ms'], 10)
        self.assertEqual(result['certificate_sha256'], ['1', '2', '3'])
        self.assertFalse(result['all_samples_same_quality'])
        summary = BENCH['compare_reference']([row], 0.05)
        self.assertEqual(summary['tie'], 1)
        self.assertEqual(summary['paired_strip_median_process_ms'], 5)
        self.assertEqual(summary['paired_reference_median_process_ms'], 10)
        self.assertEqual(summary['reference_at_or_over_limit_jobs'], [])

    def test_cold_warmup_certificate_rejection_aborts(self):
        invalid = BENCH['BASE'].RejectedCertificate('invalid clearance')
        with (patch.object(BENCH['BASE'], 'run_upstream', side_effect=invalid),
              patch.object(Path, 'mkdir'), self.assertRaisesRegex(ValueError, 'invalid clearance')):
            BENCH['measure'](CASE, dict(BINARIES, reference='peer'), Path('unused'), {}, 3, 0,
                             cold_interleaved=True)

    def test_cold_rust_only_still_alternates_and_defaults_to_contact_baseline(self):
        with patch.object(BENCH['BASE'], 'run_rust', return_value=sample(10)) as rust:
            row = BENCH['measure'](CASE, BINARIES, None, {}, 2, 1, cold_interleaved=True)
        self.assertEqual([call.args[1] for call in rust.call_args_list], ['old', 'new', 'new', 'old', 'old', 'new'])
        self.assertTrue(all(call.args[3].strip == (call.args[1] == 'new') for call in rust.call_args_list))
        self.assertNotIn('reference', row)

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
        self.assertIsNone(summary['total_area_saved_pct'])

    def test_areas_use_full_stock_heights_and_only_complete_pairs(self):
        base = BENCH['BASE']
        rows = []
        for i, height in enumerate([10, 40, 90]):
            case = base.normalize_upstream({'objective': 'open-dimension-x',
                                            'bin_types': [base.rectangle(200, height, y=-7)],
                                            'item_types': [base.rectangle(2, 2)]}, f'job-{i}')
            new = sample([5, 10, 1][i], True, missing=int(i == 2))
            with patch.object(base, 'run_rust', side_effect=[sample(10), new]):
                row = BENCH['measure'](case, BINARIES, None, {}, 1, 0)
            self.assertEqual(row['stock_height'], height)
            row['reference'] = {'scores': [(0, 8)] * 3, 'median_score': (0, 8),
                                'median_ms': 2, 'samples_ms': [1, 2, 49 + i], 'all_samples_same_quality': True}
            rows.append(row)
        summary = BENCH['summarize'](rows)
        self.assertEqual(summary['baseline']['paired_cropped_area'], 500)
        self.assertEqual(summary['strip']['paired_cropped_area'], 450)
        self.assertAlmostEqual(summary['total_area_saved_pct'], 10)
        self.assertEqual(summary['baseline']['median_process_ms'], 5)
        peer = BENCH['compare_reference'](rows, time_limit=0.05)
        self.assertEqual(peer['reference_at_or_over_limit_jobs'], ['job-1', 'job-2'])
        self.assertEqual(peer['paired_strip_cropped_area'], 450)
        self.assertEqual(peer['paired_reference_cropped_area'], 400)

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
