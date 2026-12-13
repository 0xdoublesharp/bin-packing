"""Strip scoring, solver settings and certificate checks without the optional wheel."""

import importlib.util
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / 'release_strip.py'
SPEC = importlib.util.spec_from_file_location('release_strip', SCRIPT)
STRIP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(STRIP)


def case():
    rectangle = STRIP.CHECK.rectangle
    return STRIP.CHECK.normalize_upstream(dict(
        objective='open-dimension-x', bin_types=[rectangle(30, 10)],
        item_types=[dict(rectangle(5, 4), copies=2)]))


class ReleaseStripTests(unittest.TestCase):
    def test_cropped_width_keeps_leading_margin_and_excludes_partial_orders(self):
        def placement(x):
            return dict(demand_index=0, x=x, y=0, rotation_degrees=0, mirrored=False)

        items = [placement(2.5)]
        layout = dict(bin_index=0, placements=items)
        checked = STRIP.CHECK.validate_layouts(case(), [layout])
        self.assertIsNone(STRIP.width(checked))
        items.append(placement(7.5))
        checked = STRIP.CHECK.validate_layouts(case(), [layout])
        self.assertEqual(STRIP.width(checked), 12.5)
        for invalid in (0, -1, True, float('inf'), float('nan')):
            with self.assertRaises(ValueError):
                STRIP.width(dict(checked, used_width=invalid))

    def test_holdout_keeps_fractional_scores_and_rejects_other_objectives(self):
        jobs = STRIP.HOLDOUT['fixtures']()
        self.assertEqual([c['name'] for c in jobs], [f'holdout-v2-{i:02}' for i in range(1, 37)])
        with patch.object(STRIP, 'sample', side_effect=lambda _, c, m: (1.25 if m == 'ours' else None, 7)):
            row = STRIP.paired('binary', jobs[0], 0)
            self.assertEqual(row, dict(name='holdout-v2-01', dimension='Strip', ours=1.25,
                                       reference=None, ours_ns=7, reference_ns=7))
            with self.assertRaisesRegex(ValueError, 'open along x'):
                STRIP.paired('binary', dict(jobs[0], options=dict(objective='open_dimension_y')), 0)

    def test_rust_packet_uses_strip_and_validates_geometry_before_scoring(self):
        def invoke(command, request):
            self.assertEqual(command, ['solver', '--strip'])
            self.assertEqual(request['max_states'], 4096)
            self.assertEqual((request['warmups'], request['repeats']), (0, 1))
            placement = dict(demand_index=0, x=0, y=0, rotation_degrees=0, mirrored=False)
            layout = dict(bin_index=0, placements=[placement, placement])
            result = dict(algorithm='native_irregular_strip', layouts=[layout], feasible=True,
                          options=request['options'], search_truncated=True, construction_probes=0,
                          explored_states=1)
            variant = dict(variant='irregular', samples_ns=[5], result=result)
            return dict(request, variants=[variant], release_build=True,
                        crate_version=STRIP.BENCH.CRATE_VERSION, compiled_features=dict(irregular=True))

        with patch.object(STRIP.BENCH, 'invoke', side_effect=invoke):
            with self.assertRaisesRegex(ValueError, 'overlap'):
                STRIP.sample('solver', case(), 'ours')

    def test_reference_replays_the_original_certificate_outside_the_timer(self):
        events = []
        builder = SimpleNamespace(read=lambda stream: events.append(json.load(stream)['objective']),
                                  build=lambda: 'model')
        output = SimpleNamespace(solution=SimpleNamespace(write=lambda stream: json.dump({}, stream)),
                                 to_json=lambda: {})

        def optimize(model, params):
            self.assertEqual(model, 'model')
            self.assertEqual(params.optimization_mode, 'sequential')
            self.assertTrue(params.use_tree_search)
            self.assertEqual(params.not_anytime_tree_search_queue_size, 8)
            events.append('optimize')
            return output

        solver = SimpleNamespace(InstanceBuilder=lambda: builder, OptimizeParameters=SimpleNamespace,
                                 OptimizationMode=SimpleNamespace(NotAnytimeSequential='sequential'),
                                 optimize=optimize)
        with (patch.dict(sys.modules, packingsolver=SimpleNamespace(irregular=solver)),
              patch.object(STRIP.time, 'perf_counter_ns', side_effect=lambda: events.append('timer') or len(events)),
              self.assertRaisesRegex(ValueError, 'missing upstream bins')):
            STRIP.reference(case())
        self.assertEqual(events, ['open-dimension-x', 'timer', 'optimize', 'timer'])


if __name__ == '__main__':
    unittest.main()
