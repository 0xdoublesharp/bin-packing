"""Behavioral checks for isolated disposable build workspaces."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / 'scratch.py'


class ScratchTests(unittest.TestCase):
    def test_runner_preserves_arguments_sources_and_exit_status(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            source = base / 'source with spaces'
            source.mkdir()
            subprocess.run(['git', 'init', '-q', str(source)], check=True)
            (source / 'kept.txt').write_text('original')
            (source / '.gitignore').write_text('ignored\n.scratch.json\n.cargo/config.toml\n')
            (source / 'ignored').write_text('do not copy')
            script_spec = importlib.util.spec_from_file_location('scratch', SCRIPT)
            module = importlib.util.module_from_spec(script_spec)
            script_spec.loader.exec_module(module)
            scratch = base / 'scratch'
            scratch.mkdir()
            # Use the temporary filesystem's real mount point, avoiding a fake mounted volume.
            mount = base
            while not os.path.ismount(mount):
                mount = mount.parent
            module.setup(source, mount, scratch)
            module.setup(source, mount, scratch)  # Setup must be idempotent.
            with self.assertRaisesRegex(ValueError, 'inside the build workspace'):
                module.run(source, ['true'], '..')
            config = json.loads((source / '.scratch.json').read_text())
            command = ['python3', '-c', 'import os,sys;from pathlib import Path;assert sys.argv[1]=="a b;$x";assert not Path("ignored").exists();assert Path(os.environ["TMPDIR"]).is_dir();assert all(Path(os.environ[key]).is_relative_to(Path(os.environ["TMPDIR"]).parent) for key in ["CARGO_HOME","CARGO_TARGET_DIR","npm_config_cache","pnpm_config_store_dir","WASM_PACK_CACHE","COREPACK_HOME"]);Path("kept.txt").write_text("build copy");sys.exit(7)', 'a b;$x']
            self.assertEqual(module.run(source, command, '.'), 7)
            self.assertEqual((source / 'kept.txt').read_text(), 'original')
            workspace = Path(config['root']) / 'workspace'
            self.assertEqual((workspace / 'kept.txt').read_text(), 'build copy')
            (source / 'kept.txt').unlink()
            (workspace / 'generated').write_text('retain output')
            self.assertEqual(module.run(source, ['python3', '-c', 'from pathlib import Path;assert not Path("kept.txt").exists();assert Path("generated").exists()'], '.'), 0)
            # Missing mounted volume must not fall back to source-volume builds.
            config['volume'] = str(base / 'missing')
            (source / '.scratch.json').write_text(json.dumps(config))
            with self.assertRaisesRegex(ValueError, 'mounted'):
                module.run(source, ['true'], '.')

    def test_setup_selection_is_saved_and_has_no_machine_default(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / 'source'
            source.mkdir()
            spec = importlib.util.spec_from_file_location('scratch', SCRIPT)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            with self.assertRaisesRegex(ValueError, 'directory|volume'):
                module.select_storage(source)
            volume, root = module.select_storage(source, directory=Path(temporary) / 'custom builds')
            module.setup(source, volume, root)
            self.assertEqual(module.select_storage(source), (volume, root))
            other_volume, other_root = module.select_storage(source, directory=Path(temporary) / 'other builds')
            module.setup(source, other_volume, other_root)
            self.assertEqual(module.select_storage(source), (other_volume, other_root))
            self.assertTrue(root.exists(), 'reconfiguration must preserve previous outputs')
            self.assertIn(str(other_root), (source / '.cargo/config.toml').read_text())

    def test_package_commands_automatically_use_saved_workspace(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / 'source'
            (source / 'scripts').mkdir(parents=True)
            package = source / 'bindings/node'
            package.mkdir(parents=True)
            subprocess.run(['git', 'init', '-q', str(source)], check=True)
            for name in ['scratch.py', 'package-command.cjs']:
                (source / 'scripts' / name).write_bytes((SCRIPT.parent / name).read_bytes())
            (source / '.gitignore').write_text('.scratch.json\n.cargo/config.toml\n')
            (package / 'package.json').write_text('{}')
            launcher = source / 'scripts/package-command.cjs'
            command = ['node', str(launcher), 'node', '-e', 'require("node:fs").writeFileSync("output", process.argv[1]);', 'a b;$x']
            subprocess.run(command, cwd=package, check=True)
            self.assertEqual((package / 'output').read_text(), 'a b;$x')
            (package / 'output').unlink()
            spec = importlib.util.spec_from_file_location('scratch', SCRIPT)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            volume, root = module.select_storage(source, directory=Path(temporary) / 'builds')
            module.setup(source, volume, root)
            subprocess.run(command, cwd=package, check=True)
            self.assertFalse((package / 'output').exists())
            self.assertEqual((root / 'workspace/bindings/node/output').read_text(), 'a b;$x')

    def test_setup_preserves_existing_cargo_configuration(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary)
            (source / '.cargo').mkdir()
            config = source / '.cargo/config.toml'
            config.write_text('[build]\njobs = 2\n')
            spec = importlib.util.spec_from_file_location('scratch', SCRIPT)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            with self.assertRaisesRegex(ValueError, 'existing Cargo'):
                module.setup(source, Path('/'), source / 'scratch')
            self.assertEqual(config.read_text(), '[build]\njobs = 2\n')

    def test_sync_rejects_broken_source_symlinks_and_cleans_workspace_symlinks(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            source = base / 'source'
            source.mkdir()
            subprocess.run(['git', 'init', '-q', str(source)], check=True)
            (source / '.gitignore').write_text('.scratch.json\n.cargo/config.toml\n')
            (source / 'kept.txt').write_text('hello')
            (source / 'gone.txt').write_text('remove me')
            spec = importlib.util.spec_from_file_location('scratch', SCRIPT)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            volume, root = module.select_storage(source, directory=base / 'builds')
            module.setup(source, volume, root)
            workspace = module.sync_sources(source, root)
            # Replace destination and soon-to-be-stale files with broken symlinks.
            (workspace / 'kept.txt').unlink()
            (workspace / 'kept.txt').symlink_to(workspace / 'does-not-exist')
            (workspace / 'gone.txt').unlink()
            (workspace / 'gone.txt').symlink_to(workspace / 'also-missing')
            (source / 'gone.txt').unlink()
            module.sync_sources(source, root)
            self.assertFalse((workspace / 'kept.txt').is_symlink())
            self.assertEqual((workspace / 'kept.txt').read_text(), 'hello')
            self.assertFalse((workspace / 'gone.txt').is_symlink())
            self.assertFalse((workspace / 'gone.txt').exists())
            # A broken symlink in source must still be rejected rather than silently skipped.
            (source / 'broken.txt').symlink_to(source / 'missing-target')
            with self.assertRaisesRegex(ValueError, 'Source symlinks'):
                module.sync_sources(source, root)

    def test_package_command_does_not_reenter_scratch_when_active(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / 'source'
            (source / 'scripts').mkdir(parents=True)
            package = source / 'bindings/node'
            package.mkdir(parents=True)
            (source / 'scripts/package-command.cjs').write_bytes(
                (SCRIPT.parent / 'package-command.cjs').read_bytes())
            (source / '.scratch.json').write_text('{}')
            env = dict(os.environ, BIN_PACKING_SCRATCH_ACTIVE='1',
                       BIN_PACKING_SOURCE=str(source.resolve()),
                       BIN_PACKING_PYTHON='/nonexistent/python3')
            subprocess.run(
                ['node', str(source / 'scripts/package-command.cjs'), 'node', '-e',
                 'require("node:fs").writeFileSync("ran", "direct")'],
                cwd=package, env=env, check=True)
            self.assertEqual((package / 'ran').read_text(), 'direct')


if __name__ == '__main__':
    unittest.main()
