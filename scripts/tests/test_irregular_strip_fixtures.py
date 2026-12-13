"""Check the frozen strip inputs and a known feasible arrangement without a solver."""

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / 'irregular-strip-fixtures.py'
SPEC = importlib.util.spec_from_file_location('irregular_strip_fixtures', SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
BASE = MODULE.BASE


class StripFixtureTests(unittest.TestCase):
    def test_reproduces_original_cases_byte_for_byte(self):
        data = subprocess.check_output([sys.executable, '-B', str(SCRIPT)])
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         'bf09ba8ef9e11ced7dd4bf885f863f04c3c5cf10316fcf3f2336631e2b4f2bae')
        cases = json.loads(data)
        self.assertEqual(len(cases), 24)
        self.assertEqual(len({BASE.canonical_hash(c['problem']) for c in cases}), 24)
        self.assertEqual(sum(d['quantity'] for c in cases for d in c['problem']['demands']), 248)

    def test_roundtrip_and_complete_layout_for_every_order(self):
        for case in MODULE.fixtures():
            with self.subTest(case=case['name']):
                self.assertEqual(case['options']['objective'], 'open_dimension_x')
                rebuilt = BASE.normalize_upstream(BASE.upstream_input(case))
                self.assertEqual(rebuilt['problem'], case['problem'])
                self.assertEqual(rebuilt['options'], case['options'])

                # One unsqueezed row with an extra millimetre at each gap.
                x = y = case['problem']['bins'][0]['spacing'] + 1
                placements = []
                for index, item in enumerate(case['problem']['demands']):
                    left, bottom, right, _ = BASE.bounds(BASE.shape_geometry(item['shape']))
                    for _ in range(item['quantity']):
                        placements.append(dict(demand_index=index, x=x - left, y=y - bottom,
                                               rotation_degrees=0, mirrored=False))
                        x += right - left + case['options']['item_spacing'] + 1
                checked = BASE.validate_layouts(case, [dict(bin_index=0, placements=placements)])
                self.assertTrue(checked['feasible'])


if __name__ == '__main__':
    unittest.main()
