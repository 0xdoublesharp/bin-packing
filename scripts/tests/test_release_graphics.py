"""Paired scores, SVGs and the pre-publication check require no external tools here."""

import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree

SCRIPT = Path(__file__).resolve().parents[1] / 'release_graphics.py'
SPEC = importlib.util.spec_from_file_location('release_graphics', SCRIPT)
G = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(G)


def jobs():
    return [dict(dimension=dim, name=str(i), ours=3, reference=3, ours_ns=10, reference_ns=30)
            for dim, (_, _, n) in G.SUITES.items() for i in range(n)]


class GraphicsTests(unittest.TestCase):
    def test_pairing_excludes_misses_and_separates_quality_ties(self):
        rows = jobs()
        rows[0].update(ours=None, reference=1000)
        rows[1].update(reference=None, ours=1000)
        for row in rows[2:16]:
            row.update(ours=2, ours_ns=1)
        rows[16].update(ours=4)
        result = next(G.summarize(rows))
        self.assertEqual((result['n'], result['wins'], result['ties'], result['losses']), (22, 14, 7, 1))
        self.assertEqual((result['ours'], result['peer']), ('53', '66'))
        self.assertEqual((result['speed'], result['equal']), (30, 3))

    def test_strip_tolerance_and_metres(self):
        rows = jobs()
        rows[-1].update(ours=3.0000001)
        rows[-2].update(ours=3.01)
        strip = list(G.summarize(rows))[-1]
        self.assertEqual((strip['ties'], strip['losses'], strip['ours']), (35, 1, '0.108'))

    def test_reject_bad_samples_and_missing_jobs(self):
        for invalid in [dict(ours_ns=0), dict(reference_ns=float('nan')), dict(name='1'),
                        dict(ours=1.2), dict(ours=False), dict(dimension='unexpected')]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                rows = jobs()
                rows[0].update(invalid)
                list(G.summarize(rows))
        with self.assertRaises(ValueError):
            list(G.summarize(jobs()[1:]))

    def test_slowdown_and_no_ties_in_accessible_svg(self):
        rows = jobs()
        for row in rows:
            row.update(ours=4, ours_ns=60)
        scores = list(G.summarize(rows))
        for key in G.CHARTS:
            svg = G.render(key, scores, 'v1.0.0', 'A & B', 'abc')
            ElementTree.fromstring(svg)
            self.assertIn('𝄪 3D boxes', svg)
            self.assertIn('A &amp; B', svg)
            self.assertIn('0.50×' if key == 'speed' else 'losses 24', svg)
        self.assertIn('—', svg)

    def test_refresh_is_idempotent_and_detects_stale_or_missing_figures(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'docs').mkdir()
            (root / 'Cargo.toml').write_text('[workspace.package]\nversion = "1.0.0"\n')
            result = 'Build workspace: sandbox\nCHARTS ' + json.dumps(['host', list(G.summarize(jobs()))])
            with patch.dict(G.os.environ, {}, clear=True), patch.object(G, 'fingerprint', return_value='abc'), \
                    patch.object(G.subprocess, 'check_output', return_value=result) as run:
                G.refresh(root)
                G.refresh(root)
                run.assert_called_once()
                self.assertTrue(G.current(root, 'v1.0.0', 'abc'))
                self.assertFalse(G.current(root, 'v1.0.1', 'abc'))
                self.assertFalse(G.current(root, 'v1.0.0', 'different'))
                G.paths(root)['speed'].unlink()
                self.assertFalse(G.current(root, 'v1.0.0', 'abc'))
                G.refresh(root, force=True, development=True)
                self.assertFalse(G.current(root, 'v1.0.0', 'abc'))
                # A development run for an upcoming version must not prevent
                # the usual docs command from preparing release figures.
                run.reset_mock()
                G.refresh(root)
                G.refresh(root)
                run.assert_called_once()
                self.assertTrue(G.current(root, 'v1.0.0', 'abc'))

    def test_chart_state_follows_the_version_even_if_one_figure_is_missing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'docs').mkdir()
            (root / 'Cargo.toml').write_text('[workspace.package]\nversion = "1.0.0"\n')
            payload = 'CHARTS ' + json.dumps(['host', list(G.summarize(jobs()))])
            with patch.dict(G.os.environ, {}, clear=True), patch.object(G, 'fingerprint', return_value='abc'), \
                    patch.object(G.subprocess, 'check_output', return_value=payload) as run, \
                    patch.object(G, 'tag_exists', return_value=True) as tagged:
                G.refresh(root, force=True, development=True)
                for path in G.paths(root).values():
                    path.unlink()
                    G.refresh(root)
                    self.assertTrue(G.current(root, 'v1.0.0 dev', 'abc'))
                run.reset_mock()
                G.refresh(root)
                run.assert_not_called()
                # Even changed inputs should not inherit the development
                # stamp for a version still being prepared.
                tagged.return_value = False
                with patch.object(G, 'fingerprint', return_value='xyz'):
                    G.refresh(root)
                run.assert_called_once()
                self.assertTrue(G.current(root, 'v1.0.0', 'xyz'))

    def test_release_check_rejects_dev_and_the_suggested_refresh_recovers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'docs').mkdir()
            (root / 'Cargo.toml').write_text('[workspace.package]\nversion = "1.0.0"\n')
            payload = 'CHARTS ' + json.dumps(['host', list(G.summarize(jobs()))])

            def cli(*args):
                with patch.object(G.sys, 'argv', [str(SCRIPT), *args]):
                    G.main()

            with patch.dict(G.os.environ, {}, clear=True), patch.object(G, 'ROOT', root), \
                    patch.object(G, 'fingerprint', return_value='abc'), \
                    patch.object(G.subprocess, 'check_output', return_value=payload) as measure, \
                    patch.object(G.sys, 'stderr', new_callable=io.StringIO) as errors:
                cli('--development')
                with self.assertRaises(SystemExit) as failed:
                    cli('--check-release', 'v1.0.0')
                self.assertEqual(failed.exception.code, 2)
                self.assertIn('scripts/release_graphics.py --refresh', errors.getvalue())
                cli('--refresh')
                cli('--check-release', 'v1.0.0')
                with self.assertRaises(SystemExit):
                    cli('--check-release', 'v1.0.1')
                self.assertIn('workspace version v1.0.0', errors.getvalue())
                self.assertEqual(measure.call_count, 2)
