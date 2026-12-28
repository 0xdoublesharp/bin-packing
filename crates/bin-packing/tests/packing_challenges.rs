//! A fixed, constructive set of one-sheet optima. No solver selects the instances.
//! Quality: `cargo test -p bin-packing --test packing_challenges auto_one_sheet_challenges -- --ignored --nocapture`.
//! Timing: `RAYON_NUM_THREADS=1 cargo test --release -p bin-packing --test packing_challenges auto_one_sheet_timing -- --ignored --nocapture`.
#![cfg(feature = "two-d")]

use std::time::{Duration, Instant};

use bin_packing::two_d::adaptive::{AdaptiveOptions2D, solve_2d_adaptive};
use bin_packing::two_d::{Placement2D, RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem, solve_2d};

#[path = "support/packing_inputs.rs"]
mod packing_inputs;
use packing_inputs::{FAMILIES, PER_FAMILY, verified_problem, verify};

#[test]
fn every_challenge_has_a_one_sheet_witness() {
    for id in 0..PER_FAMILY * FAMILIES.len() as u32 {
        verified_problem(id);
    }
}

fn checked_solve(problem: &TwoDProblem) -> (usize, Duration) {
    let s = &problem.sheets[0];
    let input = problem.clone();
    let options = TwoDOptions { seed: Some(13), ..TwoDOptions::default() };
    let start = Instant::now();
    let output = solve_2d(input, options);
    let elapsed = start.elapsed();
    let result = output.expect("valid challenge");
    assert!(result.unplaced.is_empty());
    assert_eq!(result.layouts.len(), result.sheet_count);
    verify(problem, result.layouts.iter().map(|l| l.placements.as_slice()), false);
    let mut waste = 0;
    for layout in &result.layouts {
        assert_eq!(layout.sheet_name, s.name);
        assert_eq!((layout.width, layout.height), (s.width, s.height));
        let used: u64 =
            layout.placements.iter().map(|p| u64::from(p.width) * u64::from(p.height)).sum();
        assert_eq!(layout.used_area, used);
        assert_eq!(layout.waste_area, u64::from(s.width) * u64::from(s.height) - used);
        assert!(layout.kerf_area <= layout.waste_area);
        waste += layout.waste_area;
    }
    assert_eq!(result.total_waste_area, waste);
    assert_eq!(result.total_cost, result.sheet_count as f64 * s.cost);
    (result.sheet_count, elapsed)
}

fn solve_challenge(id: u32) -> usize {
    checked_solve(&verified_problem(id)).0
}

#[test]
#[ignore = "run explicitly to compare Auto packing quality across revisions"]
fn auto_one_sheet_challenges() {
    for (family, label) in FAMILIES.iter().enumerate() {
        let mut misses = Vec::new();
        let mut sheets = 0;
        for seed in 0..PER_FAMILY {
            let id = family as u32 * PER_FAMILY + seed;
            let count = solve_challenge(id);
            sheets += count;
            if count > 1 {
                misses.push(id);
            }
        }
        let hits = PER_FAMILY as usize - misses.len();
        eprintln!("{label}: {hits}/{PER_FAMILY} optima, {sheets} sheets, misses {misses:?}");
    }
}

#[test]
#[ignore = "run explicitly in release mode with RAYON_NUM_THREADS=1 on an idle host"]
fn auto_one_sheet_timing() {
    assert_eq!(std::env::var("RAYON_NUM_THREADS").as_deref(), Ok("1"));
    let inputs = (0..PER_FAMILY * FAMILIES.len() as u32).map(verified_problem).collect::<Vec<_>>();
    let grid = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "stock".into(),
            width: 100,
            height: 60,
            kerf: 0,
            cost: 1.0,
            quantity: None,
            edge_kerf_relief: false,
        }],
        demands: vec![RectDemand2D {
            name: "0".into(),
            width: 10,
            height: 10,
            quantity: 60,
            can_rotate: true,
        }],
    };

    const RUNS: usize = 7;
    let mut reference = vec![0; inputs.len()];
    let mut samples = [[Duration::ZERO; RUNS]; FAMILIES.len() + 2];
    for pass in 0..=RUNS {
        let mut times = [Duration::ZERO; FAMILIES.len()];
        // Interleave families for each seed and rotate which one goes first.
        // Building inputs, cloning, and checking results are all outside the timer.
        for seed in 0..PER_FAMILY as usize {
            for offset in 0..FAMILIES.len() {
                let family = (seed + pass + offset) % FAMILIES.len();
                let index = family * PER_FAMILY as usize + seed;
                let (count, elapsed) = checked_solve(&inputs[index]);
                times[family] += elapsed;
                if pass == 0 {
                    reference[index] = count;
                } else {
                    assert_eq!(count, reference[index], "sheet count changed for {index}");
                }
            }
        }
        let (sheets, grid_time) = checked_solve(&grid);
        assert_eq!(sheets, 1);
        if pass > 0 {
            let total = times.iter().sum();
            for (series, t) in samples.iter_mut().zip(times.into_iter().chain([total, grid_time])) {
                series[pass - 1] = t;
            }
        }
    }
    let labels = FAMILIES.into_iter().chain(["all 160", "60 identical squares"]);
    for (mut series, label) in samples.into_iter().zip(labels) {
        series.sort_unstable();
        eprintln!("{label}: median {:?} ({RUNS} passes)", series[RUNS / 2]);
    }
}

#[test]
fn auto_recovers_every_one_sheet_optimum() {
    for id in 0..PER_FAMILY * FAMILIES.len() as u32 {
        assert_eq!(solve_challenge(id), 1, "case {id}");
    }
}

#[test]
fn continuing_after_a_contour_proof_preserves_the_fit() {
    for id in [1, 2, 40, 41, 82, 120] {
        let p = verified_problem(id);
        for max_candidates in [1, 11] {
            let result = solve_2d_adaptive(
                p.clone(),
                AdaptiveOptions2D {
                    stop_on_count_bound: false,
                    max_candidates,
                    ..Default::default()
                },
            )
            .expect("continued solve");
            assert_eq!(result.candidates_run, max_candidates);
            assert!(result.count_optimal && !result.stopped_on_bound, "case {id}");
            assert_eq!(result.solution.sheet_count, 1);
            verify(&p, result.solution.layouts.iter().map(|l| l.placements.as_slice()), false);
        }
    }
}
