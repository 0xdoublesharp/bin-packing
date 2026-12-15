"""Keep source packages and release metadata on the same version."""
import json
import re
from pathlib import Path
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[2]


def toml(path):
    return tomllib.loads((ROOT / path).read_text())


class VersionTests(unittest.TestCase):
    def test_solver_illustrations_are_portable_and_small(self):
        base = 'https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/'
        for bird in ('harrier', 'kestrel', 'condor', 'osprey'):
            path = f'docs/solvers/{bird}.png'
            image = (ROOT / path).read_bytes()
            self.assertEqual(image[:8], b'\x89PNG\r\n\x1a\n')
            self.assertEqual(int.from_bytes(image[16:20], 'big'), 96)
            self.assertIn(f']({path})', (ROOT / 'README.md').read_text())
            for folder in ('crates/bin-packing', 'bindings/node', 'bindings/wasm'):
                self.assertIn(f']({base}{path})', (ROOT / folder / 'README.md').read_text())

    def test_registry_pages_are_self_contained(self):
        repository = toml('Cargo.toml')['workspace']['package']['repository']
        for directory in ['crates/bin-packing', 'bindings/node', 'bindings/wasm']:
            with self.subTest(directory=directory):
                base = ROOT / directory
                if directory.startswith('crates/'):
                    package = toml(directory + '/Cargo.toml')['package']
                    self.assertEqual(package['readme'], 'README.md')
                    language = 'rust'
                else:
                    package = json.loads((base / 'package.json').read_text())
                    self.assertEqual(package['bugs']['url'], repository + '/issues')
                    language = 'js'
                self.assertTrue(package['description'].strip())
                self.assertIn('bin-packing', package['keywords'])
                self.assertTrue(package['homepage'].startswith('https://'))
                self.assertEqual((base / 'LICENSE').read_bytes(), (ROOT / 'LICENSE').read_bytes())
                page = (base / 'README.md').read_text()
                self.assertIn('```' + language + '\n', page)
                self.assertNotRegex(page, r'\]\((?!https://|#)')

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

    def test_release_uses_each_native_target_once(self):
        workflows = ROOT / '.github/workflows'
        checks = (workflows / 'checks.yml').read_text()
        release = (workflows / 'ci.yml').read_text()
        targets = json.loads((ROOT / 'bindings/node/package.json').read_text())['napi']['targets']
        linux = re.findall(r'^ +name: node-native-([\w-]+)$', checks, re.M)
        matrix = re.findall(r'^ +target: ([\w-]+)$', release, re.M)
        self.assertEqual(linux, ['x86_64-unknown-linux-gnu'])
        self.assertCountEqual(linux + matrix, targets)
        self.assertIn('uses: ./.github/workflows/checks.yml', release)
        self.assertIn('artifacts: true', release)
        self.assertNotIn('id-token: write', checks)
        self.assertNotIn('pull_request:', release)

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
