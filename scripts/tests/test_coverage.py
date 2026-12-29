"""Check that coverage reporting cannot gain credit from test-only source."""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location('coverage_report', Path(__file__).resolve().parents[1] / 'check-coverage.py')
REPORT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REPORT)


class CoverageTests(unittest.TestCase):
    def test_only_complete_coverage_is_displayed_as_full(self):
        self.assertEqual(REPORT.coverage_metric(30163, 30164), '>99.99% (30163/30164)')
        self.assertEqual(REPORT.coverage_metric(30164, 30164), '100% (30164/30164)')
        self.assertEqual(REPORT.coverage_metric(2, 3), '66.67% (2/3)')

    def test_grouped_test_import_does_not_hide_following_production_code(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'lib.rs'
            path.write_text('#[cfg(test)]\nuse super::{Bin3D, BoxDemand3D};\nfn live() {}\n')
            ranges, _ = REPORT.test_scope(path.parent)
            self.assertEqual(ranges[path.resolve()], [(1, 2)])

    def test_cfg_markers_inside_production_literals_and_comments_are_not_test_code(self):
        samples = [
            'fn text() -> &\'static str { r#"\n#[cfg(test)]\nmod tests {}\n"# }\nfn live() {}\n',
            '/*\n#[cfg(test)]\nmod external;\n*/\nfn live() {}\n',
        ]
        for source in samples:
            with self.subTest(source=source), tempfile.TemporaryDirectory() as temporary:
                workspace = Path(temporary)
                core = workspace / 'crates/bin-packing/src'
                core.mkdir(parents=True)
                path = core / 'lib.rs'
                path.write_text(source)
                ranges, external = REPORT.test_scope(core)
                self.assertEqual(ranges[path.resolve()], [])
                self.assertEqual(external, set())
                count = len(source.splitlines())
                lcov = f'SF:{path}\n' + ''.join(f'DA:{line},{int(line == count)}\n' for line in range(1, count + 1))
                lcov += f'BRDA:{count},0,0,1\nBRDA:{count},0,1,0\nend_of_record\n'
                totals = REPORT.summarize_lcov(lcov, workspace)['production_core']
                self.assertEqual((totals['lines_hit'], totals['lines']), (1, count))

    def test_test_scope_handles_literals_comments_lifetimes_and_external_modules(self):
        with tempfile.TemporaryDirectory() as temporary:
            core = Path(temporary).resolve()
            source = '''fn production() {}
#[cfg(test)]
mod tests {
    fn check<'a>(s: &'a str) {
        let raw = r###"}
}"###;
        let normal = "}\\\"{";
        let character = '}';
        /* } /* nested { */ } */
        // }
        assert_eq!(s, raw);
    }
}
fn still_production() {}
#[cfg(test)]
mod external;
'''
            path = core / 'model.rs'
            path.write_text(source)
            ranges, external = REPORT.test_scope(core)
            self.assertEqual(ranges[path.resolve()], [(2, 13), (15, 16)])
            self.assertEqual(external, {core / 'model/external', core / 'model/external.rs'})

    def test_excludes_probes_imports_and_explicit_modules_but_keeps_live_code(self):
        with tempfile.TemporaryDirectory() as temporary:
            core = Path(temporary)
            path = core / 'volume.rs'
            path.write_text("""#[cfg(test)]
#[derive(Debug, Default)]
pub(super) struct Count { runs: usize }
#[cfg(test)]
thread_local! { static COUNT: Cell<usize> = Cell::new(0); }
#[cfg(test)]
use super::bounds::guide;
fn live() {
    #[cfg(test)]
    { probe(); }
    production();
}
#[cfg(test)]
#[path = "helpers.rs"]
mod different_name;
""")
            ranges, external = REPORT.test_scope(core)
            self.assertEqual(ranges[path.resolve()], [(1, 3), (4, 5), (6, 7), (9, 10), (13, 15)])
            self.assertEqual(external, {(core / 'helpers.rs').resolve()})

    def test_conjunctive_feature_tests_are_excluded_but_shipping_features_count(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'lib.rs'
            path.write_text('#[cfg(all(test, feature = "three-d"))]\nmod tests {}\n'
                            '#[cfg(all(feature = "two-d", test))]\nmod rev_tests {}\n'
                            '#[cfg(all(feature = "one-d", test, feature = "two-d"))]\nfn helper() {}\n'
                            '#[cfg(any(test, feature = "three-d"))]\nfn live() {}\n'
                            '#[cfg(all(feature = "two-d", any(test, feature = "one-d")))]\nfn also_live() {}\n'
                            '#[cfg(all(feature = "two-d", not(test)))]\nfn prod_only() {}\n')
            ranges, _ = REPORT.test_scope(path.parent)
            self.assertEqual(ranges[path.resolve()], [(1, 2), (3, 4), (5, 6)])

    def test_missing_production_source_in_lcov_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            workspace = Path(temporary)
            core = workspace / 'crates/bin-packing/src'
            core.mkdir(parents=True)
            lib = core / 'lib.rs'
            lib.write_text('mod extra;\nmod reexport;\nfn live() {}\n')
            (core / 'extra.rs').write_text('pub fn omitted() {}\n')
            (core / 'reexport.rs').write_text('pub use crate::extra;\n')
            lcov = f'SF:{lib}\nDA:3,1\nBRDA:3,0,0,1\nend_of_record\n'
            with self.assertRaisesRegex(ValueError, 'extra.rs'):
                REPORT.summarize_lcov(lcov, workspace)
            lcov += f'SF:{core / "extra.rs"}\nDA:1,1\nend_of_record\n'
            summary = REPORT.summarize_lcov(lcov, workspace)
            self.assertEqual(len(summary['files']), 2)

    def test_unrecognized_or_unterminated_test_items_fail_closed(self):
        for source in ['#[cfg(test)]\nimpl Thing {}\n', '#[cfg(test)]\nmod tests {\n',
                       'mod nested {\n    #[cfg(test)]\n    fn test() {}\n}\n']:
            with self.subTest(source=source), tempfile.TemporaryDirectory() as temporary:
                core = Path(temporary)
                (core / 'lib.rs').write_text(source)
                with self.assertRaises(ValueError):
                    REPORT.test_scope(core)

    def test_production_metrics_exclude_inline_and_external_tests_without_losing_live_code(self):
        with tempfile.TemporaryDirectory() as temporary:
            workspace = Path(temporary)
            core = workspace / 'crates/bin-packing/src'
            core.mkdir(parents=True)
            path = core / 'lib.rs'
            path.write_text('fn live() {}\n#[cfg(test)]\nmod tests { fn check() {} }\nfn missed() {}\n#[cfg(test)]\nmod external;\n')
            (core / 'external.rs').write_text('fn test() {}\n')
            lcov = (f'SF:{path}\nDA:1,5\nDA:3,100\nDA:4,0\nBRDA:1,0,0,3\nBRDA:1,0,1,-\n'
                    f'BRDA:3,0,0,100\nend_of_record\nSF:{core / "external.rs"}\nDA:1,100\nend_of_record\n')
            result = REPORT.summarize_lcov(lcov, workspace)
            self.assertEqual(len(result['files']), 1)
            self.assertEqual(result['production_core'], {'lines':2, 'lines_hit':1, 'branches':2, 'branches_hit':1,
                                                         'line_percent':50, 'branch_percent':50})
            self.assertEqual(result['files'][0]['missing_lines'], [4])

    def test_empty_or_duplicate_data_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            workspace = Path(temporary)
            core = workspace / 'crates/bin-packing/src'
            core.mkdir(parents=True)
            path = core / 'lib.rs'
            path.write_text('fn live() {}\n')
            for body in ['', f'SF:{path}\nDA:1,0\nDA:1,1\nend_of_record',
                         f'SF:{path}\nDA:1,-1\nBRDA:1,0,0,0\nend_of_record']:
                with self.subTest(body=body), self.assertRaises(ValueError):
                    REPORT.summarize_lcov(body, workspace)

    def test_cargo_json_paths_support_new_layouts_and_ignore_build_scripts(self):
        def artifact(path, kind):
            return json.dumps({'reason':'compiler-artifact', 'executable':path, 'target':{'kind':[kind]}})
        log = '\n'.join(['test hello ... ok', '{bad json', artifact('/new/build/crate/hash/out/test', 'lib'),
                         artifact('/new/build/crate/hash/out/test', 'lib'), artifact('/old/debug/deps/test', 'test'),
                         artifact('/new/build/build-script', 'custom-build')])
        self.assertEqual(REPORT.executable_artifacts(log), ['/new/build/crate/hash/out/test', '/old/debug/deps/test'])
        with self.assertRaises(ValueError):
            REPORT.executable_artifacts('test result: ok. 0 passed')


if __name__ == '__main__':
    unittest.main()
