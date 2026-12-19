//! Exhaustive (or sampled) rotation assignment search for 2D bin packing.
//!
//! Enumerates all 2^k rotation assignments for k rotatable demand types, or
//! samples `multistart_runs` random assignments when k exceeds the configured
//! threshold. Each assignment fixes rotations and packs via MaxRects
//! best-area-fit.

use rand::{Rng, SeedableRng, rngs::SmallRng};

use crate::Result;

use super::maxrects::{self, ImprovementSearch, MaxRectsStrategy};
use super::model::{ItemInstance2D, TwoDOptions, TwoDProblem, TwoDSolution};

/// Identifies the distinct rotatable demand types. A demand type is rotatable
/// when `can_rotate == true` AND `width != height` (square items gain nothing
/// from rotation). Returns the indices into `problem.demands` that are
/// rotatable.
fn rotatable_demand_indices(problem: &TwoDProblem) -> Vec<usize> {
    problem
        .demands
        .iter()
        .enumerate()
        .filter(|(_, d)| d.can_rotate && d.width != d.height)
        .map(|(i, _)| i)
        .collect()
}

/// O(d + p) assignment for d demand types and p expanded pieces. A vector of
/// words supports sampled assignments of any validated demand count.
fn apply_rotation_mask(
    problem: &TwoDProblem,
    rotatable_indices: &[usize],
    mask: &[u64],
) -> Vec<ItemInstance2D> {
    let mut rotatable = rotatable_indices.iter().copied().enumerate().peekable();
    let mut items = Vec::new();
    for (demand_idx, demand) in problem.demands.iter().enumerate() {
        let fixed_rotation = if let Some(&(bit, index)) = rotatable.peek()
            && index == demand_idx
        {
            rotatable.next();
            Some(mask[bit / 64] & (1u64 << (bit % 64)) != 0)
        } else {
            None
        };
        for _ in 0..demand.quantity {
            items.push(ItemInstance2D {
                name: demand.name.clone(),
                width: demand.width,
                height: demand.height,
                can_rotate: demand.can_rotate,
                fixed_rotation,
            });
        }
    }
    items
}

/// Solve 2D bin packing by exhaustively (or via sampling) searching over
/// rotation assignments for rotatable demand types.
pub(super) fn solve_rotation_search(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let rotatable = rotatable_demand_indices(problem);
    let k = rotatable.len();
    // At most 65,536 exhaustive assignments, even if callers raise the threshold.
    // Larger searches use the caller's sampled run budget.
    let exhaustive = k <= options.auto_rotation_search_max_types.min(16);
    let runs = if exhaustive { 1usize << k } else { options.multistart_runs.max(1) };
    // Score whole subtrees with shared sheet geometry, then materialize
    // just the winner using the same mask, labels and metrics as before.
    let winner = exhaustive
        .then(|| maxrects::winning_mask(problem, &rotatable, options.min_usable_side))
        .flatten();
    // A random mask can otherwise miss every complete layout, even
    // with unlimited stock. Fix forced bits without shifting any other
    // seeded choices. Keep the exhaustive mask indices and capped-stock
    // shortage ranking unchanged.
    let mut forced = Vec::new();
    if !exhaustive
        && let [sheet] = problem.sheets.as_slice()
        && sheet.quantity.is_none_or(|q| q >= problem.demands.iter().map(|d| d.quantity).sum())
    {
        for (bit, &index) in rotatable.iter().enumerate() {
            let d = &problem.demands[index];
            let normal = d.width <= sheet.width && d.height <= sheet.height;
            let rotated = d.height <= sheet.width && d.width <= sheet.height;
            if normal != rotated {
                forced.push((bit, rotated));
            }
        }
    }
    let trials = if winner.is_some() { 1 } else { runs };
    let base_seed = options.seed.unwrap_or(0x524F_5441_5445_5253);
    let mut best: Option<TwoDSolution> = None;
    let mut last_error = None;

    // Retain at most 32 completed candidates, instead of every assignment's
    // layouts. Ordered batches preserve deterministic tie and error selection.
    for start in (0..trials).step_by(32) {
        let count = (trials - start).min(32);
        let results = crate::parallel::par_map_indexed(count, |offset| {
            let run = winner.unwrap_or(start + offset);
            let mut mask = if exhaustive {
                vec![run as u64]
            } else {
                let mut rng =
                    SmallRng::seed_from_u64(crate::parallel::iteration_seed(base_seed, run));
                (0..k.div_ceil(64)).map(|_| rng.next_u64()).collect()
            };
            for &(bit, rotated) in &forced {
                let word = &mut mask[bit / 64];
                let flag = 1u64 << (bit % 64);
                if rotated {
                    *word |= flag;
                } else {
                    *word &= !flag;
                }
            }
            let mut items = apply_rotation_mask(problem, &rotatable, &mask);
            maxrects::sort_items_descending(&mut items);
            maxrects::pack_with_order(
                problem,
                options,
                &items,
                "rotation_search",
                run + 1,
                MaxRectsStrategy::BestAreaFit,
            )
        });
        for result in results {
            match result {
                Ok(solution) => {
                    if best.as_ref().is_none_or(|b| solution.is_better_than(b)) {
                        best = Some(solution);
                    }
                }
                Err(error) => last_error = Some(error),
            }
        }
    }
    match best {
        Some(mut solution) => {
            solution.metrics.notes.push(if exhaustive {
                format!("exhaustive rotation search over {k} rotatable types ({runs} assignments)")
            } else {
                format!("sampled rotation search: {runs} of 2^{k} assignments")
            });
            Ok(solution)
        }
        None => Err(last_error.unwrap_or_else(|| {
            crate::BinPackingError::Unsupported(
                "rotation_search: no assignment succeeded".to_string(),
            )
        })),
    }
}

/// Incumbent-pruned rotation search used by `solve_auto` on large single-stock
/// problems: skips completely if `incumbent_sheets <= lower_bound`, searches
/// strictly for fewer sheets, and stops upon hitting `lower_bound`.
pub(super) fn solve_rotation_search_for_auto(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent_sheets: usize,
    lower_bound: usize,
) -> Option<TwoDSolution> {
    if incumbent_sheets <= lower_bound.max(1) {
        return None;
    }
    let rotatable = rotatable_demand_indices(problem);
    let k = rotatable.len();
    if k == 0 {
        return None;
    }
    let exhaustive = k <= options.auto_rotation_search_max_types.min(16);
    if exhaustive {
        match maxrects::winning_mask_improving(
            problem,
            &rotatable,
            options.min_usable_side,
            incumbent_sheets,
            lower_bound,
        ) {
            ImprovementSearch::Found(run) => {
                let mask = vec![run as u64];
                let mut items = apply_rotation_mask(problem, &rotatable, &mask);
                maxrects::sort_items_descending(&mut items);
                let mut sol = maxrects::pack_with_order(
                    problem,
                    options,
                    &items,
                    "rotation_search",
                    run + 1,
                    MaxRectsStrategy::BestAreaFit,
                )
                .ok()?;
                sol.metrics
                    .notes
                    .push(format!("incumbent-pruned rotation search over {k} rotatable types"));
                return Some(sol);
            }
            ImprovementSearch::ProvedNone => return None,
            ImprovementSearch::Unsupported => {}
        }
    }
    let exhaustive_fallback = exhaustive && k <= 8;
    let runs = if exhaustive_fallback {
        1usize << k
    } else if exhaustive {
        options.multistart_runs.clamp(1, 64)
    } else {
        options.multistart_runs.max(1)
    };
    let mut forced = Vec::new();
    if !exhaustive_fallback
        && let [sheet] = problem.sheets.as_slice()
        && sheet.quantity.is_none_or(|q| q >= problem.demands.iter().map(|d| d.quantity).sum())
    {
        for (bit, &index) in rotatable.iter().enumerate() {
            let d = &problem.demands[index];
            let normal = d.width <= sheet.width && d.height <= sheet.height;
            let rotated = d.height <= sheet.width && d.width <= sheet.height;
            if normal != rotated {
                forced.push((bit, rotated));
            }
        }
    }
    let base_seed = options.seed.unwrap_or(0x524F_5441_5445_5253);
    let mut best_sheets = incumbent_sheets;
    let mut best_mask: Option<(usize, Vec<u64>)> = None;
    for run in 0..runs {
        let mut mask = if exhaustive_fallback {
            vec![run as u64]
        } else {
            let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(base_seed, run));
            (0..k.div_ceil(64)).map(|_| rng.next_u64()).collect()
        };
        for &(bit, rotated) in &forced {
            let word = &mut mask[bit / 64];
            let flag = 1u64 << (bit % 64);
            if rotated {
                *word |= flag;
            } else {
                *word &= !flag;
            }
        }
        let mut items = apply_rotation_mask(problem, &rotatable, &mask);
        maxrects::sort_items_descending(&mut items);
        if let Some(cnt) = maxrects::pack_count_only(problem, &items, best_sheets)
            && cnt < best_sheets
        {
            best_sheets = cnt;
            best_mask = Some((run, mask));
            if best_sheets <= lower_bound.max(1) {
                break;
            }
        }
    }
    let (run, mask) = best_mask?;
    let mut items = apply_rotation_mask(problem, &rotatable, &mask);
    maxrects::sort_items_descending(&mut items);
    let mut sol = maxrects::pack_with_order(
        problem,
        options,
        &items,
        "rotation_search",
        run + 1,
        MaxRectsStrategy::BestAreaFit,
    )
    .ok()?;
    sol.metrics.notes.push(format!("incumbent-pruned rotation search over {k} rotatable types"));
    Some(sol)
}

/// Bounded mixed counts and orders. Count assignments constrain each individual
/// instance while preserving its original dimensions and grain permission.
/// Candidate MaxRects packing is heuristic, even if every count vector is tried.
pub(super) fn solve_mixed_rotations(
    problem: TwoDProblem,
    mut options: TwoDOptions,
) -> Result<TwoDSolution> {
    use super::bounded_search;
    use rand::seq::SliceRandom;
    let indexed = bounded_search::prepare(&problem, &options)?;
    options.seed = Some(options.seed.unwrap_or(0));
    let mut best = bounded_search::baseline(&indexed, &options)?;
    if options.guillotine_required {
        best.metrics
            .notes
            .push("mixed-rotation MaxRects search skipped for required guillotine layouts".into());
        return bounded_search::restore(&problem, &indexed, best);
    }
    let baseline_states = best.metrics.explored_states;
    let baseline_iterations = best.metrics.iterations;
    let rotatable = rotatable_demand_indices(&indexed);
    let combinations = rotatable
        .iter()
        .fold(1usize, |n, &i| n.saturating_mul(indexed.demands[i].quantity.saturating_add(1)));
    let max_trials = options.multistart_runs.clamp(1, 16) * 8;
    let assignment_limit = max_trials.div_ceil(3);
    let assignment_count = combinations.min(assignment_limit);
    let exhaustive_counts = combinations <= assignment_limit;
    let mut trials = 0usize;
    let mut rejected = 0usize;
    for assignment in 0..assignment_count {
        let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(
            options.seed.unwrap_or(0),
            assignment,
        ));
        let mut residue = assignment;
        let counts: Vec<_> = rotatable
            .iter()
            .map(|&i| {
                let quantity = indexed.demands[i].quantity;
                if exhaustive_counts {
                    let count = residue % (quantity + 1);
                    residue /= quantity + 1;
                    count
                } else {
                    match assignment {
                        0 => quantity / 2,
                        1 => 0,
                        2 => quantity,
                        _ => (rng.next_u64() % (quantity as u64 + 1)) as usize,
                    }
                }
            })
            .collect();
        for order in 0..3 {
            if trials == max_trials {
                break;
            }
            let mut items = Vec::new();
            for (demand_index, demand) in indexed.demands.iter().enumerate() {
                let count = rotatable.iter().position(|&i| i == demand_index).map(|i| counts[i]);
                for occurrence in 0..demand.quantity {
                    let fixed_rotation = count.map(|count| {
                        if order == 1 {
                            occurrence < count.div_ceil(2)
                                || occurrence >= demand.quantity - count / 2
                        } else {
                            occurrence < count
                        }
                    });
                    items.push(ItemInstance2D {
                        name: demand.name.clone(),
                        width: demand.width,
                        height: demand.height,
                        can_rotate: demand.can_rotate,
                        fixed_rotation,
                    });
                }
            }
            if order == 2 {
                items.shuffle(&mut rng);
            } else {
                maxrects::sort_items_descending(&mut items);
            }
            trials += 1;
            let Ok(candidate) = maxrects::pack_with_order(
                &indexed,
                &options,
                &items,
                "mixed_rotations",
                trials,
                MaxRectsStrategy::BestAreaFit,
            ) else {
                rejected += 1;
                continue;
            };
            if bounded_search::validate_solution(&indexed, &candidate).is_err() {
                rejected += 1;
                continue;
            }
            if candidate.is_better_than(&best) {
                best = candidate;
            }
        }
    }
    best.metrics.iterations = baseline_iterations.saturating_add(trials);
    best.metrics.explored_states = baseline_states.saturating_add(trials);
    best.metrics.notes.push(format!("opt-in mixed rotations: {assignment_count} count assignments, {trials} packing/order trials, {rejected} rejected layouts; exhaustive count vectors={exhaustive_counts}; placement/order coverage is heuristic; baseline retained unless improved"));
    bounded_search::restore(&problem, &indexed, best)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D};

    #[test]
    fn every_rotation_failed_returns_the_stock_cost_error() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 3,
                height: 3,
                kerf: 0,
                edge_kerf_relief: false,
                cost: f64::MAX,
                quantity: None,
            }],
            demands: vec![RectDemand2D {
                name: "panel".into(),
                width: 3,
                height: 2,
                can_rotate: true,
                quantity: 2,
            }],
        };
        let err = solve_rotation_search(&problem, &TwoDOptions::default())
            .expect_err("two sheets overflow");
        assert!(
            matches!(err, crate::BinPackingError::Unsupported(reason) if reason.contains("cost"))
        );
    }

    #[test]
    fn sampled_masks_force_fitting_orientation_across_words() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 11,
                height: 5,
                kerf: 1,
                edge_kerf_relief: true,
                cost: 1.0,
                quantity: None,
            }],
            demands: (0..129)
                .map(|i| {
                    let (width, height) = if i % 2 == 0 { (6, 5) } else { (5, 6) };
                    RectDemand2D {
                        width,
                        height,
                        can_rotate: true,
                        name: i.to_string(),
                        quantity: 1,
                    }
                })
                .collect(),
        };
        let opts = TwoDOptions { multistart_runs: 1, ..Default::default() };
        let s = solve_rotation_search(&problem, &opts).expect("one feasible trial");
        let pruned =
            solve_rotation_search_for_auto(&problem, &opts, 130, 129).expect("sampled improvement");
        assert_eq!(pruned.layouts, s.layouts);
        assert!(solve_rotation_search_for_auto(&problem, &opts, 129, 129).is_none());
        assert!(s.unplaced.is_empty());
        assert_eq!(s.sheet_count, 129);
        assert!(
            s.layouts.iter().flat_map(|l| &l.placements).all(|p| (p.width, p.height) == (6, 5))
        );
    }

    #[test]
    fn fallback_stops_at_the_bound_without_claiming_a_full_sample() {
        // More than 32 rows bypass the shared mask tree. The first of the
        // two possible orientations already packs all pieces on one sheet.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 34,
                height: 1,
                kerf: 0,
                edge_kerf_relief: false,
                cost: 1.0,
                quantity: None,
            }],
            demands: (0..33)
                .map(|i| RectDemand2D {
                    name: i.to_string(),
                    width: if i == 0 { 2 } else { 1 },
                    height: 1,
                    can_rotate: i == 0,
                    quantity: 1,
                })
                .collect(),
        };
        let solution = solve_rotation_search_for_auto(&problem, &TwoDOptions::default(), 2, 1)
            .expect("first orientation meets the count bound");
        assert_eq!(solution.sheet_count, 1);
        assert!(solution.unplaced.is_empty());
        assert!(solution.metrics.notes.iter().all(|note| !note.contains("sampled")));
    }

    #[test]
    fn cache_recycles_sheet_ids_across_branches() {
        // All 4,096 assignments fit. The full tree has 8,191 nodes,
        // exceeding the 4,096 cache watermark. Only the very last assignment
        // fills a 24 x 1 strip and leaves a 24 x 24 reusable offcut.
        let mut problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 24,
                height: 25,
                kerf: 0,
                edge_kerf_relief: false,
                quantity: None,
                cost: 1.0,
            }],
            demands: (0..12)
                .map(|i| RectDemand2D {
                    name: i.to_string(),
                    width: 1,
                    height: 2,
                    quantity: 1,
                    can_rotate: true,
                })
                .collect(),
        };
        let bits = rotatable_demand_indices(&problem);
        let options = TwoDOptions::default();
        assert_eq!(maxrects::winning_mask(&problem, &bits, options.min_usable_side), Some(4095));
        let cached = solve_rotation_search(&problem, &options).expect("cached sweep");
        assert_eq!(cached.max_usable_drop_area, 576);
        // Inventory forces the independent mask sweep without changing
        // any placement, because no assignment needs a second sheet.
        problem.sheets[0].quantity = Some(1);
        assert!(maxrects::winning_mask(&problem, &bits, options.min_usable_side).is_none());
        let reference = solve_rotation_search(&problem, &options).expect("full sweep");
        assert_eq!(cached.layouts, reference.layouts);
        assert_eq!(cached.metrics.iterations, reference.metrics.iterations);

        // The first row fills two 3x3 grids and leaves one copy on a
        // third sheet. Roll back eight parent edges before branching.
        problem.sheets[0] = Sheet2D {
            width: 13,
            height: 13,
            kerf: 1,
            edge_kerf_relief: true,
            quantity: None,
            ..problem.sheets[0].clone()
        };
        problem.demands.push(RectDemand2D {
            name: "grid".into(),
            width: 4,
            height: 4,
            quantity: 19,
            can_rotate: false,
        });
        let bits = rotatable_demand_indices(&problem);
        assert!(maxrects::winning_mask(&problem, &bits, 0).is_some());
        let batched = solve_rotation_search(&problem, &options).expect("cached partial sheet");
        assert_eq!(batched.layouts[0].placements.len(), 9);
        assert_eq!(batched.layouts[1].placements.len(), 9);
        problem.sheets[0].quantity = Some(29);
        assert!(maxrects::winning_mask(&problem, &bits, 0).is_none());
        let ordinary = solve_rotation_search(&problem, &options).expect("independent trials");
        assert_eq!(batched.layouts, ordinary.layouts);
        assert_eq!(batched.metrics.iterations, ordinary.metrics.iterations);
    }

    #[test]
    fn cached_prefixes_match_independent_masks_including_offcuts_and_ties() {
        // Include transposed equal-area parts, fixed rows, duplicate names,
        // a forced rotation and relief overhang. Bit order differs from area order.
        for seed in 0..48 {
            let mut problem = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "stock".into(),
                    width: 19,
                    height: 13,
                    kerf: seed % 3,
                    edge_kerf_relief: seed % 2 == 0,
                    quantity: None,
                    cost: 1.7,
                }],
                demands: [
                    (5, 4),
                    (4, 5),
                    (7, 2),
                    (9, 10),
                    (3, 3),
                    (2, 6 + seed % 11),
                    (1 + seed % 8, 4 + seed % 6),
                ]
                .into_iter()
                .enumerate()
                .map(|(j, (width, height))| RectDemand2D {
                    name: format!("part-{}", j % 3),
                    width,
                    height,
                    can_rotate: j != 2,
                    quantity: 1 + (seed as usize + j) % 4,
                })
                .collect(),
            };
            let options = TwoDOptions { min_usable_side: seed % 7, ..Default::default() };
            let bits = rotatable_demand_indices(&problem);
            let mut best: Option<TwoDSolution> = None;
            for mask in 0..(1usize << bits.len()) {
                let mut items = apply_rotation_mask(&problem, &bits, &[mask as u64]);
                maxrects::sort_items_descending(&mut items);
                let solution = maxrects::pack_with_order(
                    &problem,
                    &options,
                    &items,
                    "rotation_search",
                    mask + 1,
                    MaxRectsStrategy::BestAreaFit,
                )
                .expect("mask");
                if best.as_ref().is_none_or(|b| solution.is_better_than(b)) {
                    best = Some(solution);
                }
            }
            let expected = best.expect("winning mask");
            let count = expected.sheet_count;
            let improved = solve_rotation_search_for_auto(&problem, &options, count + 1, count)
                .expect("strictly better mask");
            assert_eq!(improved.sheet_count, count);
            assert!(improved.unplaced.is_empty());
            assert!(solve_rotation_search_for_auto(&problem, &options, count, 1).is_none());
            assert_eq!(
                maxrects::winning_mask(&problem, &bits, options.min_usable_side),
                Some(expected.metrics.iterations - 1),
                "seed {seed}"
            );
            let actual = solve_rotation_search(&problem, &options).expect("cached replay");
            assert_eq!(actual.layouts, expected.layouts, "seed {seed}");
            assert_eq!(actual.metrics.iterations, expected.metrics.iterations);
            problem.sheets[0].quantity = Some(1);
            assert!(maxrects::winning_mask(&problem, &bits, 0).is_none());
            problem.sheets[0].quantity = None;
            problem.sheets[0].cost = f64::MAX;
            assert!(maxrects::winning_mask(&problem, &bits, 0).is_none());
        }
    }

    #[test]
    fn sampled_rotations_force_tall_stock_but_preserve_inventory_shortage() {
        let mut p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "a".into(),
                width: 5,
                height: 11,
                kerf: 0,
                edge_kerf_relief: false,
                cost: 1.,
                quantity: None,
            }],
            demands: [(6, 5), (5, 6)]
                .into_iter()
                .enumerate()
                .map(|(i, (width, height))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    can_rotate: true,
                    quantity: 1,
                })
                .collect(),
        };
        let opts = TwoDOptions {
            auto_rotation_search_max_types: 0,
            multistart_runs: 4,
            seed: Some(7),
            ..Default::default()
        };
        let best = solve_rotation_search_for_auto(&p, &opts, 3, 1).expect("two sheets beat three");
        assert_eq!(best.sheet_count, 2);
        assert_eq!(solve_rotation_search(&p, &opts).expect("sampled").layouts, best.layouts);
        p.sheets[0].quantity = Some(1);
        assert!(solve_rotation_search_for_auto(&p, &opts, 3, 1).is_none());
        p.sheets.push(Sheet2D {
            name: "b".into(),
            width: 11,
            height: 11,
            quantity: None,
            ..p.sheets[0].clone()
        });
        let full = solve_rotation_search(&p, &opts).expect("mixed sheets");
        assert!(full.unplaced.is_empty());
        assert!(
            solve_rotation_search_for_auto(&p, &opts, 3, 1).expect("mixed").unplaced.is_empty()
        );
    }

    #[test]
    fn mixed_rotations_tolerates_candidate_cost_overflow() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 6,
                height: 4,
                kerf: 0,
                edge_kerf_relief: false,
                cost: f64::MAX,
                quantity: None,
            }],
            demands: vec![RectDemand2D {
                name: "panel".into(),
                width: 4,
                height: 3,
                quantity: 2,
                can_rotate: true,
            }],
        };
        let solution =
            solve_mixed_rotations(problem, TwoDOptions::default()).expect("baseline retained");
        assert_eq!(solution.sheet_count, 1);
        assert!(solution.unplaced.is_empty());
        assert!(solution.total_cost.is_finite());
    }

    #[test]
    fn auto_rotation_fallback_bounds_unsupported_sixteen_type_sweep() {
        // 33 demand rows bypass `winning_mask_improving` (which supports <= 32 rows),
        // while 16 rotatable types would otherwise trigger 1 << 16 = 65,536 sequential runs.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 60,
                height: 1,
                kerf: 0,
                edge_kerf_relief: false,
                cost: 1.0,
                quantity: None,
            }],
            demands: (0..33)
                .map(|i| RectDemand2D {
                    name: i.to_string(),
                    width: if i < 16 { 2 } else { 1 },
                    height: 1,
                    can_rotate: i < 16,
                    quantity: 1,
                })
                .collect(),
        };
        let solution = solve_rotation_search_for_auto(&problem, &TwoDOptions::default(), 2, 1)
            .expect("bounded sampled fallback succeeds");
        assert_eq!(solution.sheet_count, 1);
        assert!(solution.unplaced.is_empty());
    }
}
