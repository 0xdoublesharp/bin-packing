//! Standalone executable built by scripts/check-packing-performance.py.
//! Compile the same driver against each library, including the validators.

use std::fmt::Debug;
use std::time::{Duration, Instant};

use bin_packing::three_d::{ThreeDOptions, ThreeDProblem, solve_3d};
use bin_packing::two_d::{TwoDOptions, TwoDProblem, solve_2d};

#[allow(dead_code, reason = "The timing gate excludes opt-in industrial file loaders")]
mod holdout;
mod holdout_checks;
use holdout_checks::{Measurement, bars, boxes, sheets};

// Include the complete request so a revision-dependent default cannot
// silently change the comparison. Formatting and output are outside timers.
fn measure<P: Clone + Debug, O: Clone + Debug>(
    group: &str,
    i: usize,
    (p, opts, target): (P, O, Option<usize>),
    solve: fn(P, O, Option<usize>) -> Measurement,
) {
    let request = format!("{p:?} {opts:?}");
    let run = || solve(p.clone(), opts.clone(), target);
    let (used, certified, _) = run();
    // Amortize timer noise in the very short repeated bar solves.
    let repeats = if group == "1d" { 32 } else { 3 };
    let mut total = 0;
    for _ in 0..repeats {
        let (count, proof, elapsed) = run();
        assert_eq!((count, proof), (used, certified));
        total += elapsed.as_nanos();
    }
    println!(
        "{group} {i} {} {used} {} {} {request}",
        target.unwrap_or(0),
        u8::from(certified),
        total / repeats
    );
}

fn main() {
    if let Some(value) = std::env::args().nth(1) {
        let seed = value.parse().expect("evaluation seed");
        for (i, (p, opts, target)) in holdout::sheets_with(seed, 128).enumerate() {
            measure("new-sheets", i, (p, opts, Some(target)), sheets);
        }
        for (i, (p, opts, target)) in holdout::boxes_with(seed, 128).enumerate() {
            measure("new-boxes", i, (p, opts, Some(target)), boxes);
        }
    }
    for (i, (p, opts, target)) in holdout::bars().enumerate() {
        measure("1d", i, (p, opts, Some(target)), bars);
    }
    for (i, (p, opts, target)) in holdout::sheets()
        .chain(holdout::sheet_negatives())
        .chain(holdout::dense_sheet_misses())
        .enumerate()
    {
        measure("2d", i, (p, opts, Some(target)), sheets);
    }
    for (i, (p, opts, target)) in holdout::reoriented_sheets().enumerate() {
        measure("2d-rotated", i, (p, opts, Some(target)), sheets);
    }
    for (i, (p, opts, n)) in holdout::boxes().chain(holdout::box_negatives()).enumerate() {
        if let Some(expanded) = holdout::expanded(&p) {
            measure("3d-grouped", i, (p, opts.clone(), Some(n)), boxes);
            measure("3d-expanded", i, (expanded, opts, Some(n)), boxes);
        } else {
            measure("3d", i, (p, opts, Some(n)), boxes);
        }
    }
    for (i, (p, opts)) in holdout::dense_box_misses().enumerate() {
        measure("3d-dense-miss", i, (p, opts, None), boxes);
    }
    for (i, (p, opts, target)) in holdout::reoriented_boxes().enumerate() {
        measure("3d-rotated", i, (p, opts, Some(target)), boxes);
    }
}
