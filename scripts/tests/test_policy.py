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
                     'skills/test/SKILL.md', '.agents/test.rules', '.github/copilot-instructions.md'):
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
