//! Select a 3D layout, stopping early when a complete single-stock
//! packing reaches a proven minimum bin count.
//!
//! Try regular grids and mixed slabs first. The portfolio considers slicing
//! patterns and matching faces in permitted orientations. For through-cuts,
//! it restricts the sweep to guillotine-compatible candidates. Otherwise
//! it can also run multi-start and local search when multistart runs are enabled.
//!
//! Rank eligible layouts with [`ThreeDSolution::is_better_than`]. A bounded
//! repair can improve the result if the count remains unproven. Preserve the
//! winning algorithm and record the search in the solution's diagnostic notes.

use super::common::{build_solution, check_bin_count_cap, volume_u64};
use super::model::{
    ItemInstance3D, Placement3D, SolverMetrics3D, ThreeDOptions, ThreeDProblem, ThreeDSolution,
};
use crate::Result;

/// Run each solver function against `(problem, options)`, parallelising with
/// rayon when the `parallel` feature is enabled and multiple cores exist.
fn run_candidates(
    candidates: &[Constructor],
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    best: Option<&ThreeDSolution>,
) -> Vec<Result<Option<ThreeDSolution>>> {
    crate::parallel::par_map_indexed(candidates.len(), |i| {
        candidates[i].run(problem, options, best)
    })
}

/// Solve a 3D bin-packing problem by trying several algorithms and returning
/// the best result under [`ThreeDSolution::is_better_than`].
///
/// # Errors
///
/// Propagates an error only if *every* candidate algorithm call fails.
pub(super) fn solve_auto(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    // Both structural constructors require a single demand row. For other
    // single-stock orders the initial layout may already prove the count.
    if problem.bins.len() == 1 && problem.demands.len() > 1 {
        return solve_portfolio::<true>(problem, options, None);
    }
    let (grid, grid_bound) = regular_grid(problem)?;
    if let Some(grid) = grid {
        return Ok(grid);
    }
    let lower = grid_bound.max(super::conditional::lower_bound(problem));
    if let Some(mixed) = super::slabs::mixed_slabs(problem, lower)? {
        return Ok(mixed);
    }
    solve_portfolio::<true>(problem, options, Some(lower))
}

type SolverFn = fn(&ThreeDProblem, &ThreeDOptions) -> Result<ThreeDSolution>;

#[derive(Clone, Copy)]
enum Constructor {
    Ordinary(SolverFn),
    Layers,
}

impl Constructor {
    fn run(
        self,
        problem: &ThreeDProblem,
        options: &ThreeDOptions,
        best: Option<&ThreeDSolution>,
    ) -> Result<Option<ThreeDSolution>> {
        let solution = match self {
            Self::Ordinary(solve) => solve(problem, options),
            Self::Layers => super::layer::challenge(problem, options, best),
        }?;
        // Check compatibility once for every portfolio execution mode.
        Ok((!options.guillotine_required || solution.guillotine).then_some(solution))
    }
}

fn solve_portfolio<const HYBRID: bool>(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    lower: Option<u64>,
) -> Result<ThreeDSolution> {
    let sequential_early = {
        #[cfg(feature = "parallel")]
        {
            lower != Some(0) && !crate::parallel::use_parallel()
        }
        #[cfg(not(feature = "parallel"))]
        {
            lower != Some(0)
        }
    };
    run_portfolio::<HYBRID>(problem, options, lower, sequential_early)
}

fn run_portfolio<const HYBRID: bool>(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    lower: Option<u64>,
    sequential_early: bool,
) -> Result<ThreeDSolution> {
    use Constructor::{Layers, Ordinary};
    let candidates: &[Constructor] = if options.guillotine_required {
        &[
            Ordinary(super::guillotine::solve_guillotine_3d),
            Ordinary(super::guillotine::solve_guillotine_3d_best_short_side_fit),
            Ordinary(super::guillotine::solve_guillotine_3d_best_long_side_fit),
            Ordinary(super::guillotine::solve_guillotine_3d_shorter_leftover_axis),
            Ordinary(super::guillotine::solve_guillotine_3d_longer_leftover_axis),
            Ordinary(super::guillotine::solve_guillotine_3d_min_volume_split),
            Ordinary(super::guillotine::solve_guillotine_3d_max_volume_split),
            Layers,
        ]
    } else {
        let all: &[Constructor] = &[
            Ordinary(super::extreme_points::solve_extreme_points),
            Ordinary(super::extreme_points::solve_extreme_points_residual_space),
            Ordinary(super::extreme_points::solve_extreme_points_contact_point),
            Ordinary(super::guillotine::solve_guillotine_3d),
            Layers,
            Ordinary(super::sorted::solve_best_fit_decreasing_volume),
            Ordinary(super::multi_start::solve_multi_start),
            Ordinary(super::local_search::solve_local_search),
        ];
        if options.multistart_runs > 0 { all } else { &all[..6] }
    };
    evaluate_portfolio::<HYBRID>(problem, options, lower, sequential_early, candidates)
}

fn evaluate_portfolio<const HYBRID: bool>(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    lower: Option<u64>,
    sequential_early: bool,
    candidates: &[Constructor],
) -> Result<ThreeDSolution> {
    // None defers the single-stock bound. Some(0) requests the full
    // portfolio, including for mixed stock where volumes differ.
    let first = (lower != Some(0)).then(|| candidates[0].run(problem, options, None));
    let lower = lower.unwrap_or_else(|| {
        let bin = &problem.bins[0];
        let complete = match &first {
            Some(Ok(Some(s))) if s.unplaced.is_empty() => Some(s),
            _ => None,
        };
        if let Some(s) = complete
            && s.total_waste_volume < volume_u64(bin.width, bin.height, bin.depth)
        {
            // Optimality.waste_below_capacity. Equality would allow one
            // fewer bin. A partial packing cannot certify the full order.
            return s.bin_count as u64;
        }
        let lower = super::conditional::lower_bound(problem);
        if complete.is_some_and(|s| s.bin_count as u64 == lower) {
            lower
        } else {
            super::bounds::separation_lower(problem, lower)
        }
    });
    // With one stock type, a complete packing at the bound also settles
    // waste and cost. Keep the original first winner even on exact ties.
    // Compute the stronger bound at most once. If the first constructor
    // leaves items behind, defer it until we have a complete packing.
    let stronger = std::cell::OnceCell::new();
    let certify = |s: &mut ThreeDSolution| {
        // The portfolio can certify only a complete packing against
        // an independent, positive count bound.
        if lower == 0 || !s.unplaced.is_empty() {
            s.exact = false;
            return lower;
        }
        let count = s.bin_count as u64;
        let bound = if HYBRID && count > lower {
            *stronger.get_or_init(|| super::hybrid::strengthen::<true>(problem, lower, count))
        } else {
            lower
        };
        s.exact = count == bound;
        s.lower_bound = Some(bound as f64);
        bound
    };
    let mut best = None;
    let mut last_error = None;
    let mut remaining = candidates;
    if let Some(first) = first {
        remaining = &candidates[1..];
        match first {
            Ok(Some(mut s)) => {
                certify(&mut s);
                if s.exact {
                    s.metrics.notes.push(format!(
                        "auto: tried 1 algorithm, {} reached the bin count bound {}",
                        s.algorithm, s.bin_count
                    ));
                    return Ok(s);
                }
                best = Some(s);
            }
            Ok(_) => {}
            Err(e) => last_error = Some(e),
        }
    }
    let mut tried = candidates.len();
    // A template can win only by reproducing the entire order at the
    // independent count bound. Search exhaustion proves nothing.
    let target = stronger.get().copied().unwrap_or(lower);
    // Exact tilings favor face compression. Unequal faces favor the
    // waste-aware joins. The order changes work, never the count bound.
    let tight = HYBRID && target > 0 && {
        let bin = &problem.bins[0];
        let capacity = volume_u64(bin.width, bin.height, bin.depth);
        if let Some(s) = best.as_ref().filter(|s| s.unplaced.is_empty()) {
            s.total_waste_volume == (s.bin_count as u64 - target) * capacity
        } else {
            // Limited inventory can leave the first layout incomplete.
            // Use every demanded copy when deciding which search goes first.
            problem
                .demands
                .iter()
                .map(|d| u128::from(volume_u64(d.width, d.height, d.depth)) * d.quantity as u128)
                .sum::<u128>()
                == u128::from(target) * u128::from(capacity)
        }
    };
    let template = |tried: usize| {
        if !HYBRID || target == 0 {
            return None;
        }
        let mut s = super::sections::candidate(problem, options.guillotine_required, target)?;
        certify(&mut s);
        s.metrics.notes.push(format!(
            "auto: tried {} algorithms, {} reached the bin count bound {target}",
            tried + 1,
            s.algorithm
        ));
        Some(s)
    };
    if !tight && let Some(s) = template(tried - remaining.len()) {
        return Ok(s);
    }
    if let Some(mut s) = super::patterns::candidate(problem, lower, !options.guillotine_required) {
        tried += 1;
        certify(&mut s);
        if s.exact {
            s.metrics.notes.push(format!(
                "auto: tried 2 algorithms, {} reached the bin count bound {}",
                s.algorithm, s.bin_count
            ));
            return Ok(s);
        }
        if best.as_ref().is_none_or(|b| s.is_better_than(b)) {
            best = Some(s);
        }
    }
    // Block joins preserve volume. Only a complete packing that meets
    // the independent bound can stop the ordinary constructors early.
    let blocks = super::blocks::candidate(problem, options, best.as_ref());
    if let Some(mut s) = blocks {
        tried += 1;
        certify(&mut s);
        if s.exact {
            s.metrics.notes.push(format!(
                "auto: tried {} algorithms, face_blocks reached the bin count bound {}",
                tried - remaining.len(),
                s.bin_count
            ));
            return Ok(s);
        }
        best = Some(s);
    }
    if tight && let Some(s) = template(tried - remaining.len()) {
        return Ok(s);
    }
    // When running sequentially on a single-stock order (`lower > 0`), any complete
    // packing that hits the proven bound also fixes total_waste_volume and total_cost,
    // so no later candidate can improve upon it under `ThreeDSolution::is_better_than`.
    if sequential_early {
        let mut ran = tried - remaining.len();
        for &solver in remaining {
            ran += 1;
            match solver.run(problem, options, best.as_ref()) {
                Ok(Some(mut sol)) => {
                    if best.as_ref().is_none_or(|b| sol.is_better_than(b)) {
                        certify(&mut sol);
                        let done = sol.exact;
                        best = Some(sol);
                        if done {
                            tried = ran;
                            break;
                        }
                    }
                }
                Ok(_) => {}
                Err(e) => last_error = Some(e),
            }
        }
    } else {
        for result in run_candidates(remaining, problem, options, best.as_ref()) {
            match result {
                Ok(Some(sol)) if best.as_ref().is_none_or(|b| sol.is_better_than(b)) => {
                    best = Some(sol);
                }
                Ok(_) => {}
                Err(e) => last_error = Some(e),
            }
        }
    }
    let mut sol = best.ok_or_else(|| {
        last_error.unwrap_or_else(|| {
            crate::BinPackingError::Unsupported("auto: no compatible candidate succeeded".into())
        })
    })?;
    let bound = certify(&mut sol);
    if !sol.exact {
        let challenger = if options.guillotine_required {
            super::spaces::guillotine_candidate(problem, options, &sol, bound)
        } else {
            super::spaces::candidate(problem, options, &sol, bound)
        };
        if let Some(mut next) = challenger {
            tried += 1;
            certify(&mut next);
            sol = next;
        }
    }
    if HYBRID
        && !sol.exact
        && bound > 0
        && let Some(mut next) =
            super::sections::recover(problem, options.guillotine_required, bound)
    {
        tried += 1;
        certify(&mut next);
        sol = next;
    }
    let kind = if options.guillotine_required { "guillotine " } else { "" };
    sol.metrics
        .notes
        .push(format!("auto: tried {} {kind}algorithms, best was {}", tried, sol.algorithm));
    Ok(sol)
}

// For one side p of the repeated box, split residues on each axis into
// frequent and rare (one fewer occurrence). Select one of each on every
// axis. In this octet the bin's alternating sum is 1*1*1 = 1. Every box
// contributes zero because it spans p on some axis, even after rotation.
// At least one cell of even rare parity is empty. Across all octets a
// hole in a class of size m covers 1/m of the octets. The smallest of
// the four class sizes therefore bounds waste. A zero size is vacuous.
fn residue_waste([w, h, d]: [u32; 3], p: u32) -> u64 {
    let (x, y, z) = (w % p, h % p, d % p);
    volume_u64(x, y, z)
        .min(volume_u64(x, p - y, p - z))
        .min(volume_u64(p - x, y, p - z))
        .min(volume_u64(p - x, p - y, z))
}

// Compact each axis along the original separating precedences. Longest-path
// coordinates are sums of permitted extents, hence multiples of their GCD.
// Every pair retains a separating axis. Rounding the bin down to this lattice
// therefore preserves feasibility, even for mixtures of different rotations.
// With one fitting orientation the volume quotient is exactly the grid size.
// At most six orientations, O(log(max dimension)) arithmetic, O(quantity) output.
fn regular_grid(problem: &ThreeDProblem) -> Result<(Option<ThreeDSolution>, u64)> {
    let ([bin], [demand]) = (problem.bins.as_slice(), problem.demands.as_slice()) else {
        return Ok((None, 0));
    };
    if demand.quantity < 2 {
        return Ok((None, 0));
    }
    let item = ItemInstance3D {
        demand_index: 0,
        name: demand.name.clone(),
        width: demand.width,
        height: demand.height,
        depth: demand.depth,
        allowed_rotations: demand.allowed_rotations,
    };
    let mut step = [0; 3];
    let mut best = None;
    let mut capacity = 0;
    for (rotation, w, h, d) in item.orientations() {
        let slots = volume_u64(bin.width / w, bin.height / h, bin.depth / d);
        if slots == 0 {
            continue;
        }
        for (a, mut b) in step.iter_mut().zip([w, h, d]) {
            while b != 0 {
                (*a, b) = (b, *a % b);
            }
        }
        if slots > capacity {
            capacity = slots;
            best = Some((rotation, w, h, d));
        }
    }
    let Some((rotation, width, height, depth)) = best else {
        return Ok((None, 0));
    };
    let compact = [
        bin.width - bin.width % step[0],
        bin.height - bin.height % step[1],
        bin.depth - bin.depth % step[2],
    ];
    let volume = volume_u64(compact[0], compact[1], compact[2]);
    let unit = volume_u64(width, height, depth);
    let mut upper = volume / unit;
    if upper > capacity {
        // Different periods may charge the same empty cells.
        let waste = [width, height, depth].map(|p| residue_waste(compact, p));
        upper = (volume - waste[0].max(waste[1]).max(waste[2])) / unit;
        debug_assert!(capacity <= upper);
    }
    let lower = (demand.quantity as u64).div_ceil(upper);
    let required = (demand.quantity as u64).div_ceil(capacity) as usize;
    let used = required.min(bin.quantity.unwrap_or(required));
    // An optimal bin count need not prove the best partial packing in a
    // shortage. In that case require the grid to attain the capacity bound.
    if required != lower as usize || (used < required && capacity < upper) {
        return Ok((None, lower));
    }
    check_bin_count_cap(used.saturating_sub(1))?;
    let across = bin.width / width;
    let deep = bin.depth / depth;
    let mut remaining = demand.quantity;
    let mut layouts = Vec::with_capacity(used);
    for _ in 0..used {
        // A prefix of a grid splits into horizontal layers, rows, then boxes.
        let count = capacity.min(remaining as u64) as u32;
        let placements = (0..count)
            .map(|index| Placement3D {
                name: demand.name.clone(),
                x: (index % across).saturating_mul(width),
                y: (index / across / deep).saturating_mul(height),
                z: (index / across % deep).saturating_mul(depth),
                width,
                height,
                depth,
                rotation,
            })
            .collect();
        layouts.push((0, placements));
        remaining -= count as usize;
    }
    let metrics = SolverMetrics3D {
        iterations: 1,
        notes: vec![format!(
            "auto: tried 1 algorithm, regular_grid fits {capacity} per bin with upper bound {upper}"
        )],
        ..Default::default()
    };
    let mut solution = build_solution(
        "regular_grid",
        &problem.bins,
        layouts,
        vec![item; remaining],
        metrics,
        true,
    )?;
    if remaining == 0 {
        solution.exact = true;
        solution.lower_bound = Some(required as f64);
    }
    Ok((Some(solution), lower))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDProblem};

    fn simple_problem() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "bin".to_string(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "box".to_string(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        }
    }

    #[test]
    fn early_exit_and_full_portfolios_agree_on_inventory_and_optimality() {
        for quantity in [Some(1), None] {
            for guillotine_required in [false, true] {
                for width in 3..=8 {
                    let mut p = simple_problem();
                    p.bins[0].quantity = quantity;
                    p.demands[0].quantity = 6;
                    p.demands.push(BoxDemand3D {
                        name: "b".into(),
                        width,
                        height: 7,
                        depth: 4,
                        quantity: 4,
                        allowed_rotations: RotationMask3D::ALL,
                    });
                    let opts =
                        ThreeDOptions { guillotine_required, seed: Some(42), ..Default::default() };
                    let lower = super::super::conditional::lower_bound(&p);
                    assert!(lower > 0);
                    let serial = run_portfolio::<true>(&p, &opts, None, true).expect("early exit");
                    let full = run_portfolio::<true>(&p, &opts, None, false).expect("full");
                    assert_eq!(serial.bin_count, full.bin_count);
                    assert_eq!(serial.total_waste_volume, full.total_waste_volume);
                    assert_eq!(serial.exact, full.exact);
                    assert_eq!(serial.lower_bound, full.lower_bound);
                    assert_eq!(serial.unplaced.is_empty(), quantity.is_none());
                    assert_eq!(serial.unplaced.len(), full.unplaced.len());
                    assert!(!serial.exact || serial.unplaced.is_empty());
                    assert!(!guillotine_required || serial.guillotine);
                }
            }
        }
    }

    #[test]
    fn repeated_grid_proves_nonidentity_rotation_and_partial_last_layer() {
        use crate::three_d::{Rotation3D, common::placements_overlap};

        let mut problem = simple_problem();
        let bin = &mut problem.bins[0];
        (bin.width, bin.height, bin.depth) = (15, 7, 11);
        let demand = &mut problem.demands[0];
        (demand.width, demand.height, demand.depth) = (3, 5, 7);
        demand.allowed_rotations = RotationMask3D::ZXY;
        demand.quantity = 9;
        let options = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let sol = solve_auto(&problem, &options).expect("grid");
        assert_eq!(sol.algorithm, "regular_grid");
        assert!(sol.exact && sol.guillotine);
        assert_eq!((sol.bin_count, sol.lower_bound), (2, Some(2.0)));
        assert_eq!(sol.layouts[0].placements.len(), 8);
        assert_eq!(sol.layouts[1].placements.len(), 1);
        assert_eq!(sol.metrics.explored_states, 0);
        for layout in &sol.layouts {
            for (i, p) in layout.placements.iter().enumerate() {
                assert_eq!(p.rotation, Rotation3D::Zxy);
                assert_eq!((p.width, p.height, p.depth), (7, 3, 5));
                assert!(p.x + p.width <= 15 && p.y + p.height <= 7 && p.z + p.depth <= 11);
                assert!(layout.placements[..i].iter().all(|q| !placements_overlap(p, q)));
            }
        }
    }

    #[test]
    fn repeated_grid_tightens_volume_with_rotations_and_respects_inventory() {
        let mut problem = simple_problem();
        let bin = &mut problem.bins[0];
        (bin.width, bin.height, bin.depth) = (7, 5, 2);
        let demand = &mut problem.demands[0];
        (demand.width, demand.height, demand.depth) = (4, 2, 2);
        demand.quantity = 4;
        // Raw volume allows four. The two fitting rotations compact to
        // 6 × 4 × 2, where the better of the two grids holds exactly three.
        let sol = solve_auto(&problem, &Default::default()).expect("rotatable grid");
        assert!(sol.exact);
        assert_eq!((sol.bin_count, sol.lower_bound), (2, Some(2.0)));
        assert_eq!(sol.layouts[0].placements.len(), 3);

        problem.bins[0].quantity = Some(1);
        let partial = crate::three_d::solve_3d(problem, Default::default()).expect("shortage");
        assert!(!partial.exact);
        assert_eq!(partial.bin_count, 1);
        assert_eq!(partial.unplaced.len(), 1);
        assert_eq!(partial.bin_requirements[0].additional_quantity_needed, 1);
    }

    #[test]
    fn periodic_holes_rule_out_seven_boxes_even_with_all_rotations() {
        // 7*8*9 = 7*(3*4*6). With p=6 the four positive residue
        // classes have sizes 6, 12, 30 and 60. Six boxes fit as 6x4x3.
        let mut p = simple_problem();
        let bin = &mut p.bins[0];
        (bin.width, bin.height, bin.depth) = (7, 8, 9);
        let d = &mut p.demands[0];
        (d.width, d.height, d.depth, d.quantity) = (3, 4, 6, 13);
        assert_eq!(residue_waste([7, 8, 9], 6), 6);
        let s = solve_auto(&p, &Default::default()).expect("periodic grid");
        assert_eq!(s.algorithm, "regular_grid");
        assert_eq!((s.bin_count, s.lower_bound), (3, Some(3.0)));
        assert!(s.exact && s.unplaced.is_empty());
        assert_eq!(s.layouts[0].placements.len(), 6);
    }

    #[test]
    fn repeated_grid_requires_a_proof_for_the_requested_inventory() {
        let mut problem = simple_problem();
        let bin = &mut problem.bins[0];
        (bin.width, bin.height, bin.depth) = (8, 5, 1);
        let demand = &mut problem.demands[0];
        (demand.width, demand.height, demand.depth) = (3, 2, 1);
        // Both grids hold four, but mixing rotations can hold six.
        demand.quantity = 5;
        assert!(regular_grid(&problem).expect("no count proof").0.is_none());
        problem.demands[0].quantity = 7;
        let sol = solve_auto(&problem, &Default::default()).expect("count proved");
        assert!(sol.exact);
        assert_eq!(sol.bin_count, 2);
        problem.bins[0].quantity = Some(1);
        assert!(regular_grid(&problem).expect("no capacity proof").0.is_none());
    }

    #[test]
    fn repeated_grid_keeps_large_capacities_wide_and_checks_bin_cap_first() {
        use crate::three_d::{MAX_BIN_COUNT_3D, MAX_DIMENSION_3D};

        let mut problem = simple_problem();
        let bin = &mut problem.bins[0];
        bin.width = MAX_DIMENSION_3D;
        bin.height = MAX_DIMENSION_3D;
        bin.depth = MAX_DIMENSION_3D;
        let demand = &mut problem.demands[0];
        (demand.width, demand.height, demand.depth) = (1, 1, 1);
        demand.quantity = 2;
        let sol = solve_auto(&problem, &Default::default()).expect("more than u32 slots");
        assert_eq!(sol.layouts[0].placements.len(), 2);
        let mut problem = simple_problem();
        problem.demands[0].quantity = MAX_BIN_COUNT_3D * 8 + 1;
        assert!(matches!(regular_grid(&problem), Err(crate::BinPackingError::Unsupported(_))));
    }

    #[test]
    fn auto_reports_the_selected_algorithm_and_portfolio() {
        let solution =
            solve_auto(&simple_problem(), &ThreeDOptions::default()).expect("auto solve");
        assert_ne!(solution.algorithm, "auto");
        assert!(!solution.algorithm.is_empty());
        let has_note = solution.metrics.notes.iter().any(|n| n.starts_with("auto: tried "));
        assert!(has_note, "expected diagnostic note, got {:?}", solution.metrics.notes);
    }

    #[test]
    fn auto_guillotine_required_returns_guillotine_solution() {
        let problem = simple_problem();
        let options = ThreeDOptions { guillotine_required: true, ..ThreeDOptions::default() };
        let solution = solve_auto(&problem, &options).expect("solve_auto should succeed");
        assert!(solution.guillotine);
        assert_ne!(solution.algorithm, "auto");
    }

    /// Auto mode with multistart enabled exercises parallel tier-2 dispatch.
    #[test]
    fn auto_with_multistart_runs_tier2_candidates() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "bin".to_string(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![
                BoxDemand3D {
                    name: "a".to_string(),
                    width: 5,
                    height: 5,
                    depth: 5,
                    quantity: 2,
                    allowed_rotations: RotationMask3D::ALL,
                },
                BoxDemand3D {
                    name: "b".to_string(),
                    width: 3,
                    height: 3,
                    depth: 3,
                    quantity: 4,
                    allowed_rotations: RotationMask3D::ALL,
                },
            ],
        };
        let options =
            ThreeDOptions { multistart_runs: 4, seed: Some(42), ..ThreeDOptions::default() };
        let solution = solve_auto(&problem, &options).expect("auto with multistart");
        assert!(solution.unplaced.is_empty());
        assert!(solution.metrics.notes.iter().any(|n| n.starts_with("auto: tried ")));
    }

    /// Running auto twice with the same problem produces the same result.
    #[test]
    fn auto_is_deterministic() {
        let problem = simple_problem();
        let options =
            ThreeDOptions { multistart_runs: 2, seed: Some(7), ..ThreeDOptions::default() };
        let first = solve_auto(&problem, &options).expect("first");
        let second = solve_auto(&problem, &options).expect("second");
        assert_eq!(first.bin_count, second.bin_count);
        assert_eq!(first.algorithm, second.algorithm);
        assert_eq!(first.total_waste_volume, second.total_waste_volume);
        assert_eq!(first.total_cost, second.total_cost);
        assert_eq!(first.unplaced.len(), second.unplaced.len());
    }

    #[test]
    fn failed_portfolios_surface_the_construction_error() {
        let mut p = simple_problem();
        p.bins[0].cost = f64::MAX;
        p.demands[0].quantity = 9;
        let options = ThreeDOptions { multistart_runs: 2, ..Default::default() };
        for serial in [true, false] {
            let err = run_portfolio::<true>(&p, &options, Some(2), serial)
                .expect_err("every construction must open two bins");
            assert!(err.to_string().contains("total 3D bin cost"), "{err}");
        }
    }

    #[test]
    fn repeated_grid_declines_when_no_orientation_fits() {
        let mut p = simple_problem();
        p.demands[0].quantity = 2;
        p.demands[0].height = p.bins[0].height + 1;
        assert_eq!(regular_grid(&p).expect("inapplicable grid"), (None, 0));
    }

    #[test]
    fn incompatible_candidates_are_skipped_before_ranking() {
        let p = simple_problem();
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let candidate = Constructor::Ordinary(super::super::extreme_points::solve_extreme_points);
        assert!(candidate.run(&p, &opts, None).expect("ordinary").is_none());
        assert!(Constructor::Layers.run(&p, &opts, None).expect("layers").is_some());
        for sequential in [true, false] {
            let err = evaluate_portfolio::<false>(
                &p,
                &opts,
                Some(1),
                sequential,
                &[candidate, candidate],
            )
            .expect_err("neither layout supports through cuts");
            assert!(err.to_string().contains("no compatible candidate"));
        }
    }

    #[test]
    fn complete_face_blocks_without_a_bound_do_not_certify_optimality() {
        let mut p = simple_problem();
        p.demands = (0..16)
            .map(|i| BoxDemand3D {
                name: i.to_string(),
                allowed_rotations: RotationMask3D::XYZ,
                ..p.demands[0].clone()
            })
            .collect();
        let opts = ThreeDOptions { multistart_runs: 0, ..Default::default() };
        let s = run_portfolio::<false>(&p, &opts, Some(0), false).expect("unbounded portfolio");
        assert_eq!(s.algorithm, "face_blocks");
        assert_eq!((s.bin_count, s.total_waste_volume), (2, 0));
        assert!(!s.exact);
        assert_eq!(s.lower_bound, None);
    }
}

#[cfg(test)]
#[path = "../../tests/support/volume_comparison.rs"]
mod comparison;
