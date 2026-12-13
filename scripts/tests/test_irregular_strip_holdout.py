"""Check holdout integrity and geometry without running a packing algorithm."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / 'irregular-strip-holdout.py'
HOLDOUT = runpy.run_path(str(SCRIPT))
BASE = HOLDOUT['BASE']


class StripHoldoutTests(unittest.TestCase):
    def test_frozen_orders(self):
        combined = []
        for flags, seed, parts, digest in [
            ([], 'fabrication-strip-v2', 406, '6193ca836400f4e9f2c6bbfee636750f27bac79d87622c1bb74d5797ab2dacfa'),
            (['--replication'], 'fabrication-strip-v3', 398,
             'a763431af4a297c67940e23db56163a6b9849fadd6897c7e5751392bc2f4e9a7'),
        ]:
            with self.subTest(seed=seed):
                data = subprocess.check_output([sys.executable, '-B', str(SCRIPT), *flags])
                self.assertEqual(hashlib.sha256(data).hexdigest(), digest)
                cases = json.loads(data)
                self.assertEqual(cases, HOLDOUT['fixtures'](replication=bool(flags)))
                self.assertEqual(len(cases), 36)
                self.assertEqual({case['provenance']['seed'] for case in cases}, {seed})
                self.assertEqual(Counter(case['provenance']['family'] for case in cases),
                                 {family: 6 for family in HOLDOUT['FAMILIES']})
                self.assertEqual(sum(d['quantity'] for c in cases for d in c['problem']['demands']), parts)
                combined.extend(cases)
        self.assertEqual(len({case['name'] for case in combined}), 72)
        self.assertEqual(len({BASE.canonical_hash(case['problem']) for case in combined}), 72)

    def check_contours(self, shape):
        self.assertEqual(len(shape['components']), 1)
        geometry = BASE.shape_geometry(shape)
        outer, *holes = geometry[0]
        for ring in geometry[0]:
            self.assertGreater(BASE.ring_area(ring), 0)
            for i, edge in enumerate(ring):
                self.assertIsNone(edge.center)
                self.assertTrue(all(type(value) is int for value in edge.start))
                self.assertNotEqual(edge.start, edge.end)
                for j in range(i - 1):
                    if j == 0 and i == len(ring) - 1:
                        continue  # Only adjacent edges can touch.
                    self.assertGreater(BASE.primitive_distance(edge, ring[j]), 0)
        for i, hole in enumerate(holes):
            self.assertTrue(BASE.relation([[hole]], [[outer]], contained=True))
            self.assertGreater(BASE.boundary_distance([[hole]], [[outer]]), 0)
            for other in holes[:i]:
                self.assertFalse(BASE.relation([[hole]], [[other]]))
                self.assertGreater(BASE.boundary_distance([[hole]], [[other]]), 0)
        return BASE.bounds(geometry)

    def test_roundtrip_and_one_row_witness(self):
        for case in HOLDOUT['fixtures']() + HOLDOUT['fixtures'](replication=True):
            with self.subTest(case=case['name']):
                self.assertEqual(case['options']['objective'], 'open_dimension_x')
                rebuilt = BASE.normalize_upstream(BASE.upstream_input(case))
                self.assertEqual(rebuilt['problem'], case['problem'])
                self.assertEqual(rebuilt['options'], case['options'])
                stock, = case['problem']['bins']
                self.assertEqual(stock['quantity'], 1)
                demands = case['problem']['demands']
                self.assertTrue(2 <= len(demands) <= 5)
                self.assertTrue(8 <= sum(item['quantity'] for item in demands) <= 16)

                # Leave one extra millimetre at all boundaries and between boxes.
                x = y = stock['spacing'] + 1
                placements = []
                for index, item in enumerate(demands):
                    for angle in item['allowed_rotations']:
                        self.assertEqual(angle['start'], angle['end'])
                        self.assertIn(angle['start'], (0, 90, 180, 270))
                    left, bottom, right, _ = self.check_contours(item['shape'])
                    for _ in range(item['quantity']):
                        placements.append(dict(demand_index=index, x=x - left, y=y - bottom,
                                               rotation_degrees=0, mirrored=False))
                        x += right - left + case['options']['item_spacing'] + 1
                checked = BASE.validate_layouts(case, [dict(bin_index=0, placements=placements)])
                self.assertTrue(checked['feasible'])


if __name__ == '__main__':
    unittest.main()
