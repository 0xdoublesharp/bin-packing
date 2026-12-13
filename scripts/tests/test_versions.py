"""Keep source packages and release metadata on the same version."""
import json
from pathlib import Path
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[2]


def toml(path):
    return tomllib.loads((ROOT / path).read_text())


class VersionTests(unittest.TestCase):
    def test_npm_and_rust_packages_match_workspace(self):
        version = toml('Cargo.toml')['workspace']['package']['version']
        for directory in ['bindings/node', 'bindings/wasm']:
            with self.subTest(directory=directory):
                metadata = json.loads((ROOT / directory / 'package.json').read_text())
                self.assertEqual(metadata['version'], version)
                self.assertTrue(toml(directory + '/Cargo.toml')['package']['version']['workspace'])
        self.assertTrue(toml('crates/bin-packing/Cargo.toml')['package']['version']['workspace'])

    def test_local_lockfile_packages_match_workspace(self):
        version = toml('Cargo.toml')['workspace']['package']['version']
        for path, names in [('Cargo.lock', {'bin-packing', 'bin-packing-node', 'bin-packing-wasm'}),
                            ('fuzz/Cargo.lock', {'bin-packing'})]:
            with self.subTest(path=path):
                local = {p['name']: p for p in toml(path)['package'] if p['name'] in names}
                self.assertEqual(set(local), names)
                for package in local.values():
                    self.assertEqual(package['version'], version)
                    self.assertNotIn('source', package)

    def test_release_uses_github_notes_without_tracked_bodies(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        self.assertIn('generate_release_notes: true', workflow)
        self.assertNotIn('body_path:', workflow)

    def test_package_entrypoints_and_installed_types_exist(self):
        for target in ('node', 'wasm'):
            base = ROOT / 'bindings' / target
            package = json.loads((base / 'package.json').read_text())
            self.assertIn('README.md', package['files'])
            self.assertTrue((base / 'README.md').is_file())
            for entry in ('main', 'types'):
                path = package[entry].removeprefix('./')
                self.assertTrue(any(path == f or (f.endswith('/') and path.startswith(f))
                                    for f in package['files']), path)
