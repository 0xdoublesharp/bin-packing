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
    (p, opts, target): (P, O, usize),
    solve: fn(P, O, Option<usize>) -> Measurement,
) {
    let request = format!("{p:?} {opts:?}");
    let run = || solve(p.clone(), opts.clone(), Some(target));
    let (used, certified, _) = run();
    // Amortize timer noise in the very short repeated bar solves.
    let repeats = if group == "1d" { 32 } else { 3 };
    let mut total = 0;
    for _ in 0..repeats {
        let (count, proof, elapsed) = run();
        assert_eq!((count, proof), (used, certified));
        total += elapsed.as_nanos();
    }
    println!("{group} {i} {target} {used} {} {} {request}", u8::from(certified), total / repeats);
}

fn main() {
    if let Some(value) = std::env::args().nth(1) {
        let seed = value.parse().expect("evaluation seed");
        for (i, case) in holdout::sheets_with(seed, 128).enumerate() {
            measure("new-sheets", i, case, sheets);
        }
        for (i, case) in holdout::boxes_with(seed, 128).enumerate() {
            measure("new-boxes", i, case, boxes);
        }
    }
    for (i, case) in holdout::bars().enumerate() {
        measure("1d", i, case, bars);
    }
    for (i, case) in holdout::sheets().chain(holdout::sheet_negatives()).enumerate() {
        measure("2d", i, case, sheets);
    }
    for (i, (p, opts, n)) in holdout::boxes().chain(holdout::box_negatives()).enumerate() {
        if let Some(expanded) = holdout::expanded(&p) {
            measure("3d-grouped", i, (p, opts.clone(), n), boxes);
            measure("3d-expanded", i, (expanded, opts, n), boxes);
        } else {
            measure("3d", i, (p, opts, n), boxes);
        }
    }
}
