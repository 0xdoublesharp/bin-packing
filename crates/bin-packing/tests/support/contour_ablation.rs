//! Fixed 4n primary pass, then an optional orthogonal pass for slack.
//! The first four controls vary only the waste bound. All modes count probes
//! on failure too. Finding no witness is never a proof of infeasibility.

use std::time::{Duration, Instant};

use super::*;
use crate::two_d::{RectDemand2D, Sheet2D, maxrects, solve_auto, solve_auto_unrestricted};

#[path = "packing_inputs.rs"]
mod packing_inputs;
use packing_inputs::{FAMILIES, PER_FAMILY, challenge, verified_problem, verify};

// Stretch each padded cell and widen the first row and column by a few
// units. Both axes then have GCD one and exceed 128, even after normalization.
// Reconstruct each input from its transformed, independently checked witness.
fn wide_problem(id: u32) -> TwoDProblem {
    let (mut p, mut witness) = challenge(id);
    let sheet = &mut p.sheets[0];
    let k = sheet.kerf;
    let extra = |scale: u32, edge: fn(&Placement2D) -> (u32, u32)| {
        (1..=15)
            .find(|&pad| {
                witness.iter().fold(0, |g, piece| {
                    let (start, len) = edge(piece);
                    gcd(g, (len + k).saturating_mul(scale) + if start == 0 { pad } else { 0 })
                }) == 1
            })
            .expect("primitive axis")
    };
    let dx = extra(2, |t| (t.x, t.width));
    let dy = extra(3, |t| (t.y, t.height));
    sheet.width = (sheet.width + k).saturating_mul(2) + dx - k;
    sheet.height = (sheet.height + k).saturating_mul(3) + dy - k;
    assert!((129..256).contains(&(sheet.width + k)));
    assert!((129..256).contains(&(sheet.height + k)));
    for (t, d) in witness.iter_mut().zip(&mut p.demands) {
        t.width = (t.width + k).saturating_mul(2) + if t.x == 0 { dx } else { 0 } - k;
        t.height = (t.height + k).saturating_mul(3) + if t.y == 0 { dy } else { 0 } - k;
        if t.x > 0 {
            t.x = t.x.saturating_mul(2) + dx;
        }
        if t.y > 0 {
            t.y = t.y.saturating_mul(3) + dy;
        }
        (d.width, d.height) = if t.rotated { (t.height, t.width) } else { (t.width, t.height) };
    }
    verify(&p, std::iter::once(witness.as_slice()), id < 2 * PER_FAMILY);
    p
}

// Korf (ICAPS 2003, pp. 289–290): the largest prefix excess of free
// segment area over eligible strip area equals the waste after carryover.
// For rotations, relax each axis independently to its shortest permitted
// extent and credit the entire tile area. No other Korf rules are used.
fn pooled_waste(balance: &[i64]) -> u64 {
    let mut prefix = 0;
    let mut waste = 0;
    for &delta in balance {
        prefix += delta;
        waste = waste.max(prefix);
    }
    waste as u64
}

fn pooled<const N: usize>(pieces: &[Piece], remaining: u32, runs: &[Run]) -> u64 {
    let mut rows = [0i64; N];
    let mut columns = [0i64; N];
    for (i, piece) in pieces.iter().enumerate() {
        if remaining & (1 << i) == 0 {
            continue;
        }
        let [a, b] = piece.tiles;
        let area = area_u64(a.w, a.h).max(area_u64(b.w, b.h)) as i64;
        let shorter = |x: u32, y: u32| if x == 0 || y == 0 { x.max(y) } else { x.min(y) };
        rows[shorter(a.w, b.w) as usize] -= area;
        columns[shorter(a.h, b.h) as usize] -= area;
    }
    scan(
        runs,
        |len, count, _| {
            rows[len as usize] += area_u64(len, count) as i64;
            0
        },
        |len, count| {
            columns[len as usize] += area_u64(len, count) as i64;
            0
        },
    );
    pooled_waste(&rows).max(pooled_waste(&columns))
}

#[test]
fn pooled_relaxation_matches_korf_strip_example() {
    let mut balance = [0; 8];
    for bin in [1, 2, 2, 3, 4, 7] {
        balance[bin] += bin as i64;
    }
    for strip in [2, 3, 4, 4, 5] {
        balance[strip] -= strip as i64;
    }
    assert_eq!(pooled_waste(&balance), 3);
}

// Non-wrapping subset-sum DP. One word per axis on the small set, two
// on the wide set. Truncating above the sheet size discards no predecessor.
fn extend<const N: usize>(bits: [u128; N], a: u32, b: u32) -> [u128; N] {
    std::array::from_fn(|i| {
        let shift = |len: u32| {
            let Some(j) = i.checked_sub((len / 128) as usize) else { return 0 };
            let offset = len % 128;
            let carry = if j > 0 && offset != 0 { bits[j - 1] >> (128 - offset) } else { 0 };
            bits[j] << offset | carry
        };
        bits[i] | shift(a) | shift(b)
    })
}

fn exact_deficit(bits: &[u128], target: u32) -> u32 {
    let word = (target / 128) as usize;
    let prefix = bits[word] << (127 - target % 128);
    if prefix == 0 {
        // Zero is always reachable, so only a second word can be empty.
        target - 127 + bits[0].leading_zeros()
    } else {
        prefix.leading_zeros()
    }
}

fn exact<const N: usize>(pieces: &[Piece], remaining: u32, runs: &[Run]) -> u64 {
    let mut x = [0; N];
    x[0] = 1;
    let mut y = x;
    for (i, piece) in pieces.iter().enumerate() {
        if remaining & (1 << i) != 0 {
            let [a, b] = piece.tiles;
            x = extend(x, a.w, b.w);
            y = extend(y, a.h, b.h);
        }
    }
    let (vertical, horizontal) = scan(
        runs,
        |len, n, _| area_u64(exact_deficit(&x, len), n),
        |len, n| area_u64(exact_deficit(&y, len), n),
    );
    vertical.max(horizontal)
}

#[test]
fn exact_predecessors_match_subset_enumeration_across_word_boundary() {
    let mut bits = [1u128, 0];
    let mut sums = vec![0];
    for (a, b) in [(2, 5), (128, 130), (123, 254), (71, 0)] {
        bits = extend(bits, a, b);
        let old = sums.clone();
        for len in old {
            sums.extend([len + a, len + b]);
        }
        for target in 0..256 {
            let best = sums.iter().copied().filter(|&n| n <= target).max().expect("empty sum");
            assert_eq!(exact_deficit(&bits, target), target - best);
        }
    }
}

fn measured(
    p: &TwoDProblem,
    search: impl FnOnce(&mut Builder, u32, u64) -> bool,
) -> (Option<TwoDSolution>, usize) {
    let mut probes = 0;
    let result = candidate_with(p, &Default::default(), 1, |builder, width, slack| {
        let found = search(builder, width, slack);
        probes = builder.probes;
        found
    });
    (result.map(|(solution, _)| solution), probes)
}

fn projected_loss<const EXACT: bool>(pieces: &[Piece], remaining: u32, runs: &[Run]) -> u64 {
    project::<EXACT>(pieces, remaining, runs).minimum
}

fn control(
    builder: &mut Builder,
    width: u32,
    slack: u64,
    bound: impl Fn(&[Piece], u32, &[Run]) -> u64 + Copy,
) -> bool {
    let root = Run { x: 0, w: width, h: builder.height };
    let sweep = Sweep {
        project: |pieces: &[Piece], remaining, runs: &[Run]| Projection {
            minimum: bound(pieces, remaining, runs),
            rays: Rays { x: 1, y: 1 },
            vertical: 0,
        },
        limit: 4 * builder.pieces.len(),
        order: Order::Contact,
    };
    builder.fill::<false>(&[root], (1 << builder.pieces.len()) - 1, slack, sweep, None)
}

fn prior(builder: &mut Builder, width: u32, slack: u64) -> bool {
    if width < 128 && builder.height < 128 {
        control(builder, width, slack, projected_loss::<true>)
    } else {
        control(builder, width, slack, projected_loss::<false>)
    }
}

// Each fixture has several distinct demands and one stock. Regular bands
// cannot apply, so this reproduces Auto with the original contour rule.
fn prior_auto(input: TwoDProblem, settings: TwoDOptions) -> TwoDSolution {
    let shortcut = candidate_with(&input, &settings, 1, prior);
    if let Some((solution, true)) = shortcut {
        return solution;
    }
    let best = solve_auto_unrestricted(&input, &settings).expect("ensemble");
    match shortcut {
        Some((other, _)) if other.is_better_than(&best) => other,
        _ => best,
    }
}

fn attempt(
    p: &TwoDProblem,
    bound: impl Fn(&[Piece], u32, &[Run]) -> u64 + Copy,
) -> (Option<TwoDSolution>, usize) {
    measured(p, |builder, width, slack| control(builder, width, slack, bound))
}

#[test]
fn word_boundary_counts_padded_units_after_gcd_normalization() {
    for length in [127u32, 128] {
        for transpose in [false, true] {
            let extent = |w: u32, h: u32| {
                let a = w.saturating_mul(3) - 1;
                let b = h.saturating_mul(2) - 1;
                if transpose { (b, a) } else { (a, b) }
            };
            let (width, height) = extent(length, 2);
            let p = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "stock".into(),
                    width,
                    height,
                    kerf: 1,
                    edge_kerf_relief: false,
                    cost: 1.0,
                    quantity: None,
                }],
                demands: [length, length - 1, 1]
                    .into_iter()
                    .enumerate()
                    .map(|(i, w)| {
                        let (width, height) = extent(w, 1);
                        RectDemand2D {
                            name: i.to_string(),
                            width,
                            height,
                            quantity: 1,
                            can_rotate: false,
                        }
                    })
                    .collect(),
            };
            let result = measured(&p, prior);
            let reference = if length < 128 {
                attempt(&p, exact::<1>)
            } else {
                attempt(&p, projected_loss::<false>)
            };
            assert_eq!(result, reference);
            let solution = result.0.expect("two complete bands");
            let actual = measured(&p, Builder::search).0.expect("production sweep");
            assert_eq!(actual.layouts, solution.layouts);
            verify(&p, solution.layouts.iter().map(|l| l.placements.as_slice()), true);
        }
    }
}

#[test]
fn primary_retains_witnesses_and_perpendicular_sweep_finds_more() {
    let mut recovered = [0; 2];
    for id in 0..PER_FAMILY * FAMILIES.len() as u32 {
        for (wide, p) in [(false, verified_problem(id)), (true, wide_problem(id))] {
            let (base, before) = attempt(&p, |_, _, _| 0);
            let (compressed, after) = attempt(&p, projected_loss::<false>);
            let (full, exact_count) =
                if wide { attempt(&p, exact::<2>) } else { attempt(&p, exact::<1>) };
            let (selected, visits) = measured(&p, prior);
            let (primary, steps) = measured(&p, |b, w, s| b.sweep(w, s, Order::Contact));
            let (both, total) = measured(&p, Builder::search);
            assert!(steps <= visits && total <= 6 * p.demands.len());
            if let Some(ref old) = selected {
                assert_eq!(&primary.as_ref().expect("old fit preserved").layouts, &old.layouts);
            }
            if primary.is_some() {
                assert_eq!(primary, both);
            } else if both.is_some() {
                recovered[usize::from(wide)] += 1;
                assert!(id >= 2 * PER_FAMILY && total > steps);
            }
            if wide {
                assert_eq!(selected, compressed);
                assert_eq!(visits, after);
            } else {
                assert_eq!(selected, full);
                assert_eq!(visits, exact_count);
            }
            let (strips, pooled_count) = attempt(&p, pooled::<256>);
            assert!(before > 0 && before <= 4 * p.demands.len(), "id {id}");
            assert!(exact_count <= after && after <= before && pooled_count <= before);
            assert!(base.is_none() || (compressed.is_some() && strips.is_some()));
            assert!(compressed.is_none() || full.is_some());
            for solution in [base, compressed, full, strips, both].into_iter().flatten() {
                verify(&p, solution.layouts.iter().map(|l| l.placements.as_slice()), false);
            }
        }
    }
    assert!(recovered.into_iter().all(|n| n > 0));
}

#[test]
fn a_gap_on_both_axes_cannot_disqualify_an_ordinary_fit() {
    let mut p = verified_problem(0);
    (p.sheets[0].width, p.sheets[0].height) = (100, 100);
    p.demands.truncate(2);
    // Leave a strip of empty space on both axes. Neither side has a
    // subset summing to 100, even though both pieces fit side by side.
    (p.demands[0].width, p.demands[0].height) = (49, 98);
    (p.demands[1].width, p.demands[1].height) = (50, 99);
    assert!(measured(&p, Builder::aligned).0.is_none());
    let (mixed, probes) = measured(&p, |b, w, s| b.mixed(w, s, SpanOrder::Wide));
    let mixed = mixed.expect("partial spans in both directions");
    assert!(probes <= 32 * p.demands.len());
    verify(&p, mixed.layouts.iter().map(|l| l.placements.as_slice()), false);
    let fit = solve_auto(p.clone(), TwoDOptions::default()).expect("ordinary witness");
    assert_eq!(fit.sheet_count, 1);
    verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), false);
}

#[test]
fn two_axis_retry_accepts_repeated_parts_across_portfolios() {
    for n in [16, 17, MAX_PARTS] {
        // A thin strip remains on both axes. Coprime padded heights and
        // widths force unit resolution, even across the mask boundary.
        let mut p = verified_problem(0);
        let sheet = &mut p.sheets[0];
        sheet.kerf = 1;
        sheet.width = 8 * n as u32;
        sheet.height = 49;
        sheet.quantity = Some(1);
        p.demands.truncate(2);
        for (i, d) in p.demands.iter_mut().enumerate() {
            d.width = 7 - i as u32;
            d.height = 47 + i as u32;
            d.quantity = if i == 0 { n - 1 } else { 1 };
            d.can_rotate = false;
        }
        for _ in 0..2 {
            assert!(measured(&p, Builder::aligned).0.is_none());
            for guillotine_required in [false, true] {
                let opts = TwoDOptions { guillotine_required, ..Default::default() };
                let fit = retry_candidate(&p, &opts, 1).expect("one row of padded strips");
                assert!(fit.metrics.explored_states <= 6 * 256 + 33 * n);
                assert_eq!(fit.sheet_count, 1);
                assert!(fit.guillotine);
                geometry::assert_slicing(&fit);
                verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), false);
            }
            let s = &mut p.sheets[0];
            std::mem::swap(&mut s.width, &mut s.height);
            for d in &mut p.demands {
                std::mem::swap(&mut d.width, &mut d.height);
            }
        }
    }
}

#[test]
fn alternate_corner_orders_recover_other_mixed_gaps_with_bounded_work() {
    let mut recovered = 0;
    for id in 0..2 * PER_FAMILY {
        let (mut p, mut witness) = challenge(id);
        // A valid tiling remains feasible after independently shortening
        // opposite sides in the physical orientation of different rows.
        for (i, (d, tile)) in p.demands.iter_mut().zip(&mut witness).enumerate() {
            match i % 3 {
                0 => tile.width -= tile.width.div_ceil(20),
                1 => tile.height -= tile.height.div_ceil(20),
                _ => {}
            }
            (d.width, d.height) =
                if tile.rotated { (tile.height, tile.width) } else { (tile.width, tile.height) };
        }
        verify(&p, std::iter::once(witness.as_slice()), false);
        let (fit, probes) = measured(&p, Builder::alternate);
        assert!(probes <= 32 * p.demands.len());
        if let Some(solution) = fit {
            verify(&p, solution.layouts.iter().map(|l| l.placements.as_slice()), false);
            if measured(&p, |b, w, s| b.mixed(w, s, SpanOrder::Wide)).0.is_none() {
                recovered += 1;
            }
        }
    }
    assert!(recovered > 0);
}

#[test]
fn retries_recheck_exact_and_partial_partitions_with_real_clearances() {
    for family in 0..FAMILIES.len() as u32 {
        let mut hits = 0;
        for seed in 0..PER_FAMILY {
            let id = family * PER_FAMILY + seed;
            let p = verified_problem(id);
            let opts =
                TwoDOptions { guillotine_required: family.is_multiple_of(2), ..Default::default() };
            if let Some(fit) = retry_candidate(&p, &opts, 1) {
                hits += 1;
                assert_eq!(fit.sheet_count, 1);
                if opts.guillotine_required {
                    geometry::assert_slicing(&fit);
                }
                verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), family < 2);
            }
        }
        assert!(hits > 0);
    }
}

#[test]
fn exact_slicing_retries_recover_fragmented_edges() {
    // Cutting these strips from the widest corner first strands narrow
    // pieces. Reconstruct the two slicing trees and check every padded cell.
    for (w, h, parts) in [
        (
            13,
            14,
            [
                (2, 1),
                (1, 2),
                (1, 4),
                (1, 4),
                (5, 5),
                (1, 11),
                (5, 3),
                (1, 10),
                (5, 9),
                (3, 7),
                (1, 6),
                (1, 3),
                (2, 7),
                (4, 4),
                (1, 4),
            ],
        ),
        (
            28,
            33,
            [
                (1, 31),
                (1, 22),
                (1, 2),
                (27, 2),
                (8, 1),
                (9, 1),
                (17, 2),
                (12, 25),
                (4, 25),
                (4, 3),
                (10, 31),
                (1, 1),
                (1, 2),
                (13, 1),
                (13, 2),
            ],
        ),
    ] {
        let mut p = verified_problem(0);
        (p.sheets[0].width, p.sheets[0].height) = (w, h);
        p.demands = parts
            .into_iter()
            .enumerate()
            .map(|(i, (width, height))| RectDemand2D {
                name: i.to_string(),
                width,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .collect();
        let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
        let fit = retry_candidate(&p, &opts, 1).expect("recover a full slicing layout");
        geometry::assert_slicing(&fit);
        verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), true);
    }
}

#[test]
fn fixed_cuts_and_supported_profiles_replay_with_and_without_residue_aliases() {
    for (x, y) in [(1u32, 1u32), (17, 17), (1, 17)] {
        let mut p = verified_problem(0);
        let s = &mut p.sheets[0];
        (s.width, s.height, s.kerf) = (10 * x - 1, 10 * y - 1, 1);
        p.demands.truncate(3);
        // The two right-hand panels have different heights and can be
        // separated by a through-cut. Both columns leave a narrow gap.
        let sizes = [(4 * x + 1, 10 * y - 1), (6 * x - 1, 5 * y), (6 * x - 1, 5 * y - 1)];
        for (d, (w, h)) in p.demands.iter_mut().zip(sizes) {
            (d.width, d.height, d.can_rotate, d.quantity) = (w - 1, h - 1, false, 1);
        }
        for cut in [false, true] {
            let (fit, probes) = measured(&p, |b, w, slack| {
                if cut { b.block_joins(w, slack, true) } else { b.supported(w, slack) }
            });
            let fit = fit.expect("two columns");
            assert!(probes > 0);
            geometry::assert_slicing(&fit);
            verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), false);
        }
    }
}

#[test]
fn replay_requires_whole_rows_and_enough_stock() {
    let mut p = verified_problem(0);
    let s = &mut p.sheets[0];
    (s.width, s.height, s.kerf) = (99, 99, 1);
    p.demands.truncate(3);
    // Two unequal columns. One row requires rotation before it fits.
    for (d, (w, h, rotate)) in
        p.demands.iter_mut().zip([(48, 98, false), (51, 49, true), (49, 45, false)])
    {
        (d.width, d.height, d.can_rotate) = (w, h, rotate);
    }
    let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
    let (joined, visits) = measured(&p, |b, w, slack| b.block_joins(w, slack, false));
    let joined = joined.expect("join the two smaller parts first");
    assert!(visits > 0);
    geometry::assert_slicing(&joined);
    verify(&p, joined.layouts.iter().map(|l| l.placements.as_slice()), false);
    for copies in [2, 3, 11] {
        for d in &mut p.demands {
            d.quantity = copies;
        }
        p.sheets[0].quantity = Some(copies - 1);
        assert!(retry_candidate(&p, &opts, copies).is_none());
        p.sheets[0].quantity = Some(copies);
        let fit = retry_candidate(&p, &opts, copies).expect("repeat the cutting plan");
        assert_eq!(fit.sheet_count, copies);
        assert!(fit.guillotine);
        geometry::assert_slicing(&fit);
        verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), false);
        let mut expanded = p.clone();
        expanded.demands = (0..copies)
            .flat_map(|_| p.demands.iter())
            .enumerate()
            .map(|(i, d)| super::super::RectDemand2D {
                name: i.to_string(),
                quantity: 1,
                ..d.clone()
            })
            .collect();
        let split = retry_candidate(&expanded, &opts, copies).expect("distribute individual rows");
        verify(&expanded, split.layouts.iter().map(|l| l.placements.as_slice()), false);
        // The total is still divisible but the individual shapes are not.
        p.demands[0].quantity -= 1;
        p.demands[1].quantity += 1;
        assert!(retry_candidate(&p, &opts, copies).is_none());
    }
}

#[test]
fn aligned_retry_respects_its_budget_on_both_axes_and_scaled_stock() {
    for id in [86, 107, 123, 132, 138, 150, 154] {
        let mut p = verified_problem(id);
        p.sheets[0].quantity = Some(1);
        for transposed in [false, true] {
            if transposed {
                let sheet = &mut p.sheets[0];
                let scale = |side| (side + sheet.kerf) * 3 - sheet.kerf;
                (sheet.width, sheet.height) = (scale(sheet.height), scale(sheet.width));
                for d in &mut p.demands {
                    (d.width, d.height) = (scale(d.height), scale(d.width));
                }
            }
            let (solution, probes) = measured(&p, Builder::aligned);
            let fit = solution.expect("one sheet after aligning remaining widths");
            assert!(probes <= 2 * 3 * 256, "case {id}, transposed={transposed}");
            assert!(fit.unplaced.is_empty());
            assert_eq!(fit.sheet_count, 1);
            verify(&p, fit.layouts.iter().map(|l| l.placements.as_slice()), false);
        }
    }
}

// One unmeasured warm-up, then rotate the first method for each job and
// repeat seven times. Include candidate assembly, exclude fixture construction,
// input cloning, and independent replay. Compare only within the same run.
#[test]
#[ignore = "RAYON_NUM_THREADS=1 cargo test --release -p bin-packing --lib contour_ablation -- --ignored --nocapture"]
fn contour_ablation() {
    assert_eq!(std::env::var("RAYON_NUM_THREADS").as_deref(), Ok("1"));
    const NAMES: [&str; 11] = [
        "none",
        "pooled",
        "residue",
        "exact",
        "prior",
        "split",
        "contour",
        "MaxRects",
        "ensemble",
        "prior Auto",
        "Auto",
    ];
    const REPEATS: usize = 7;
    let options = TwoDOptions { seed: Some(13), ..Default::default() };
    for wide in [false, true] {
        let mut times = [[Duration::ZERO; REPEATS]; NAMES.len()];
        let mut counts = [(0usize, 0usize, 0usize); NAMES.len()];
        let inputs: Vec<_> = (0..PER_FAMILY * FAMILIES.len() as u32)
            .map(|id| if wide { wide_problem(id) } else { verified_problem(id) })
            .collect();
        for pass in 0..=REPEATS {
            for (i, p) in inputs.iter().enumerate() {
                for offset in 0..NAMES.len() {
                    let method = (pass + i + offset) % NAMES.len();
                    let input = p.clone();
                    let settings = options.clone();
                    let start = Instant::now();
                    let (result, visits) = match method {
                        0 => attempt(&input, |_, _, _| 0),
                        1 if wide => attempt(&input, pooled::<256>),
                        1 => attempt(&input, pooled::<128>),
                        2 => attempt(&input, projected_loss::<false>),
                        3 if wide => attempt(&input, exact::<2>),
                        3 => attempt(&input, exact::<1>),
                        4 => measured(&input, prior),
                        5 => measured(&input, |b, w, s| b.sweep(w, s, Order::Contact)),
                        6 => measured(&input, Builder::search),
                        7 => (
                            Some(maxrects::solve_maxrects(&input, &settings).expect("MaxRects")),
                            0,
                        ),
                        8 => {
                            (Some(solve_auto_unrestricted(&input, &settings).expect("ensemble")), 0)
                        }
                        9 => (Some(prior_auto(input, settings)), 0),
                        _ => (Some(solve_auto(input, settings).expect("Auto")), 0),
                    };
                    let elapsed = start.elapsed();
                    if pass == 0 {
                        counts[method].1 += visits;
                        if let Some(s) = result {
                            assert!(s.unplaced.is_empty());
                            verify(p, s.layouts.iter().map(|l| l.placements.as_slice()), false);
                            counts[method].0 += usize::from(s.sheet_count == 1);
                            counts[method].2 += s.sheet_count;
                        } else {
                            assert!(method < 7);
                        }
                    } else {
                        times[method][pass - 1] += elapsed;
                    }
                }
            }
        }
        for ((name, (fits, probes, sheets)), mut samples) in
            NAMES.into_iter().zip(counts).zip(times)
        {
            samples.sort_unstable();
            eprintln!(
                "wide={wide} {name} fits={fits} probes={probes} sheets_on_success={sheets} median={:?}",
                samples[REPEATS / 2]
            );
        }
    }
}
