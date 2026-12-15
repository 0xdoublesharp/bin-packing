import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location('policy', Path(__file__).parents[1] / 'check_policy.py')
POLICY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(POLICY)


class PolicyTests(unittest.TestCase):
    def test_plans_and_archives_are_blocked_at_any_depth_and_for_any_payload(self):
        for path in ('PLAN/a.md', 'docs/superpowers/plans/x.txt', 'x/Archive/a.png',
                     'a/.archives/anything', 'docs/old-PLANS/a', 'docs/packing-plan.md'):
            with self.subTest(path=path):
                self.assertTrue(POLICY.archive_path(path))
        for path in ('src/plane.rs', 'crates/planner/src/lib.rs', 'explanations.md'):
            self.assertFalse(POLICY.archive_path(path))

    def test_guidance_includes_alternate_editor_rules(self):
        for path in ('CLAUDE.md', '.cursorrules', '.cursor/rules/a.mdc',
                     'skills/test/SKILL.md', '.agents/test.rules', '.github/copilot-instructions.md',
                     '.windsurf/rules/domain.txt', '.vscode/settings.json', 'guide.instructions',
                     'docs/design.rst', 'docs/notes.adoc', '.editorconfig'):
            self.assertTrue(POLICY.guidance(path))
        self.assertFalse(POLICY.guidance('src/solver.rs'))

    def test_reachability_follows_relative_links_and_rejects_orphan_cycles(self):
        pages = {'AGENTS.md': '[entry](docs/index.md#intro)', 'README.md': '',
                 'docs/index.md': '[rule](nested/rule.md)', 'docs/nested/rule.md': '[back](../index.md)'}
        self.assertEqual(POLICY.errors(pages), [])
        pages['AGENTS.md'] = '```\n[link](docs/index.md)\n```'
        self.assertEqual(len(POLICY.errors(pages)), 2)
        pages['README.md'] = '[entry](docs/index.md) [gone](bad.md)'
        self.assertEqual(POLICY.errors(pages), ['README.md: missing tracked target bad.md'])

    def test_budgets_measure_bytes_and_include_nested_guidance(self):
        files = {'README.md': '[guide](guide.md)', 'AGENTS.md': 'é' * 512, 'guide.md': ''}
        self.assertEqual(POLICY.errors(files), [])
        files['AGENTS.md'] += 'é'
        files['guide.md'] = 'x' * 16384
        self.assertEqual(len(POLICY.errors(files)), 2)

    def test_registry_readmes_share_a_separate_budget_and_still_require_links(self):
        pages = {'AGENTS.md': '', 'README.md': '[node](bindings/node) [wasm](bindings/wasm)',
                 'bindings/node/README.md': 'x' * 4096, 'bindings/wasm/README.md': 'é' * 2048}
        self.assertEqual(POLICY.errors(pages), [])
        pages['bindings/node/README.md'] += 'x'
        self.assertEqual(POLICY.errors(pages), ['registry READMEs exceed 8 KiB'])
        pages['README.md'] = ''
        self.assertEqual(len(POLICY.errors(pages)), 3)

    def test_links_to_source_folders_and_directory_readmes(self):
        pages = {'AGENTS.md': '[tests](crates/test)', 'README.md': '[node](bindings/node/)',
                 'crates/test/example.rs': None, 'bindings/node/README.md': 'Install with npm.'}
        self.assertEqual(POLICY.errors(pages), [])
