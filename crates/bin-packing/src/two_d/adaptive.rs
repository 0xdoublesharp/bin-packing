//! Sequential, count-bound-aware selection of rectangular solvers.
//!
//! This opt-in API can stop as soon as the minimum sheet count is certified.
//! Such a certificate covers sheet count only: it does not prove that reusable
//! offcuts, waste across different stock types, or material cost are optimal.

use serde::{Deserialize, Serialize};

use super::{TwoDAlgorithm, TwoDOptions, TwoDProblem, TwoDSolution, lower_bound_2d, solve_2d};
use crate::{BinPackingError, Result};

/// Controls the adaptive ensemble without changing the ordinary Auto solver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AdaptiveOptions2D {
    /// Existing per-algorithm controls. `algorithm` must be `auto`.
    pub solver: TwoDOptions,
    /// Maximum number of complete algorithm calls; from 1 through 11.
    pub max_candidates: usize,
    /// Stop when all demands are placed using the certified minimum sheet count.
    ///
    /// Set to false to keep searching for better secondary metrics such as
    /// reusable offcuts. A count certificate never covers those metrics.
    pub stop_on_count_bound: bool,
}

impl Default for AdaptiveOptions2D {
    fn default() -> Self {
        Self {
            solver: TwoDOptions { seed: Some(0), ..TwoDOptions::default() },
            max_candidates: 11,
            stop_on_count_bound: true,
        }
    }
}

/// Packing and evidence from the bounded adaptive ensemble.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AdaptiveSolution2D {
    /// Best candidate under the ordinary 2D ranking among the algorithms run.
    pub solution: TwoDSolution,
    /// Independently computed lower bound on sheets required for all demands.
    pub lower_bound: usize,
    /// All demands are placed and the returned sheet count equals the bound.
    /// This certifies only count, not secondary objective values.
    pub count_optimal: bool,
    /// Number of algorithm calls, including candidates that returned an error.
    pub candidates_run: usize,
    /// A count certificate caused the ensemble to stop before another algorithm.
    pub stopped_on_bound: bool,
    /// The candidate limit prevented another algorithm call.
    pub candidate_limit_reached: bool,
}

/// Try a certified construction first, then use any remaining budget
/// for the ordinary constructors unless a count certificate stops the run.
///
/// At most 4,096 pieces, 128 demand types and 32 stock types are accepted. The
/// algorithm-call budget is deterministic; it is not a wall-clock deadline or a
/// bound on the work inside an algorithm. Unspecified seeds are fixed to zero.
///
/// # Errors
/// Returns ordinary problem/feasibility errors, malformed-control errors, or the
/// last candidate error when no algorithm succeeds.
pub fn solve_2d_adaptive(
    problem: TwoDProblem,
    options: AdaptiveOptions2D,
) -> Result<AdaptiveSolution2D> {
    select(problem, options, Search::Adaptive)
}

/// Run up to `max_candidates` full Auto searches, retaining the best layout.
///
/// The first pass uses the supplied seed (zero if omitted). Later passes
/// increment it with wrapping arithmetic. With one stock type, every second
/// pass exchanges the axes of the entire problem to explore the other cutting
/// direction without changing the grain restrictions of individual parts.
/// The default stops on a complete layout matching [`lower_bound_2d`].
/// A pass is a full solver call, so the limit controls work, not elapsed time.
///
/// # Errors
/// Uses the same input and budget limits as [`solve_2d_adaptive`]. Returns
/// the last solver error if no candidate succeeds.
pub fn solve_2d_restarted(
    problem: TwoDProblem,
    options: AdaptiveOptions2D,
) -> Result<AdaptiveSolution2D> {
    select(problem, options, Search::Restarted)
}

/// Run the restarted search with a stronger count bound and a final repair
/// of the best complete through-cut layout. The repair is opt-in and can
/// only replace the layout if it uses strictly fewer sheets.
///
/// Both refinements require `guillotine_required = true`, a single stock,
/// no edge relief and at most 128 parts. Otherwise the solver behaves like
/// [`solve_2d_restarted`]. After the first complete pass, it tries to rule
/// out another sheet saving.
/// For fixed orientations the solver can bound each axis with a separate
/// knapsack calculation. With padded sides above 320 it uses a coarser
/// grid and limits this step to 24 demand rows. The solver reuses the
/// deterministic construction across restarts on the same axes. The
/// repair is part of the final candidate, so
/// `max_candidates` limits full starts exactly as in [`solve_2d_restarted`].
/// Extra work is included in the returned solver metrics.
///
/// # Errors
/// Uses the same validation, budgets and solver errors as [`solve_2d_restarted`].
pub fn solve_2d_refined(
    problem: TwoDProblem,
    options: AdaptiveOptions2D,
) -> Result<AdaptiveSolution2D> {
    select(problem, options, Search::Refined)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Search {
    Adaptive,
    Restarted,
    Refined,
}

/// Reuse the deterministic part of each through-cut start. A change of axes
/// can change both the cutting choices and the dual weights when scales tie,
/// so each direction needs its own entry. Only the stochastic repair is rerun.
fn guillotine_pass(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    cache: &mut Option<super::AutoStart>,
    scales: Option<&super::bounds::RefinementGuide>,
) -> Result<TwoDSolution> {
    debug_assert!(options.guillotine_required);
    let reused = cache.is_some();
    let start = cache.get_or_insert_with(|| {
        super::start_auto(problem, options, scales.map(|s| s.base_guide()), true)
    });
    if let Some(repaired) = start.challenger(problem, options) {
        return Ok(repaired);
    }
    let mut initial = start.initial.clone()?;
    // Count the construction only on its first use.
    if reused {
        initial.metrics.iterations = 0;
        initial.metrics.explored_states = 0;
    }
    Ok(initial)
}

fn solve_transposed(
    problem: &TwoDProblem,
    options: TwoDOptions,
    cache: Option<&mut Option<super::AutoStart>>,
    allow_retry: bool,
) -> Result<TwoDSolution> {
    use std::mem::swap;

    let mut flipped = problem.clone();
    let [sheet] = flipped.sheets.as_mut_slice() else {
        return super::solve_auto_pass(flipped, options, allow_retry);
    };
    swap(&mut sheet.width, &mut sheet.height);
    for d in &mut flipped.demands {
        swap(&mut d.width, &mut d.height);
    }
    let min_side = options.min_usable_side;
    let result = match cache {
        Some(slot) => guillotine_pass(&flipped, &options, slot, None)?,
        None => super::solve_auto_pass(flipped, options, allow_retry)?,
    };
    // A transpose preserves relative rotation and area. Rebuild offcut
    // metrics in the original frame because the partition is axis-sensitive.
    let layouts = result
        .layouts
        .into_iter()
        .map(|mut sheet| {
            for p in &mut sheet.placements {
                swap(&mut p.x, &mut p.y);
                swap(&mut p.width, &mut p.height);
            }
            (0, sheet.placements)
        })
        .collect();
    let unplaced = result
        .unplaced
        .into_iter()
        .flat_map(|d| {
            std::iter::repeat_n(
                super::model::ItemInstance2D {
                    name: d.name,
                    width: d.height,
                    height: d.width,
                    can_rotate: d.can_rotate,
                    fixed_rotation: None,
                },
                d.quantity,
            )
        })
        .collect();
    TwoDSolution::from_layouts(
        result.algorithm,
        result.guillotine,
        &problem.sheets,
        layouts,
        unplaced,
        result.metrics,
        min_side,
    )
}

fn select(
    problem: TwoDProblem,
    options: AdaptiveOptions2D,
    search: Search,
) -> Result<AdaptiveSolution2D> {
    problem.validate()?;
    let total_quantity =
        problem.demands.iter().fold(0usize, |sum, d| sum.saturating_add(d.quantity));
    if total_quantity > 4096 || problem.demands.len() > 128 || problem.sheets.len() > 32 {
        return Err(invalid("problem", "supports at most 4096 pieces, 128 demands and 32 stocks"));
    }
    if problem.sheets.iter().any(|stock| {
        let (width, height) = super::model::effective_bounds(stock);
        u128::from(width) * u128::from(height) * total_quantity as u128 > u128::from(u64::MAX)
            || !(stock.cost * total_quantity as f64).is_finite()
    }) {
        return Err(invalid("totals", "aggregate area or material cost would overflow"));
    }
    if !(1..=11).contains(&options.max_candidates) {
        return Err(invalid("max_candidates", "must be between 1 and 11"));
    }
    if options.solver.algorithm != TwoDAlgorithm::Auto {
        return Err(invalid("solver.algorithm", "must be auto for adaptive selection"));
    }
    if !(1..=32).contains(&options.solver.beam_width)
        || !(1..=64).contains(&options.solver.multistart_runs)
        || options.solver.auto_rotation_search_max_types > 16
    {
        return Err(invalid(
            "solver",
            "requires beam width 1..=32, multistart runs 1..=64 and rotation search threshold at most 16",
        ));
    }
    problem.ensure_feasible_demands()?;
    // Keeping the construction and its bound together makes continuing
    // for better offcuts monotone, even with a one-candidate budget.
    let restart = search != Search::Adaptive;
    let refine = search == Search::Refined
        && options.solver.guillotine_required
        && matches!(problem.sheets.as_slice(), [s] if !s.edge_kerf_relief)
        && total_quantity <= 128;
    let mut scales = refine.then(|| super::bounds::RefinementGuide::new(&problem));
    let mut guide = None;
    let mut original = None;
    let mut transposed = None;
    let mut best = if restart {
        None // Auto already tries the geometric shortcuts within each pass.
    } else {
        super::structural_candidate(&problem, &options.solver).map(|(s, _)| s)
    };
    let mut lower_bound = match (&best, &scales) {
        (Some(solution), _) => solution.sheet_count,
        (None, Some(cached)) => cached.lower,
        (None, None) => lower_bound_2d(&problem)?,
    };
    let algorithms: &[TwoDAlgorithm] = if restart {
        &[TwoDAlgorithm::Auto; 11]
    } else if options.solver.guillotine_required {
        &[
            TwoDAlgorithm::GuillotineBestShortSideFit,
            TwoDAlgorithm::GuillotineShorterLeftoverAxis,
            TwoDAlgorithm::Guillotine,
            TwoDAlgorithm::GuillotineBestLongSideFit,
            TwoDAlgorithm::GuillotineLongerLeftoverAxis,
            TwoDAlgorithm::GuillotineMinAreaSplit,
            TwoDAlgorithm::GuillotineMaxAreaSplit,
        ]
    } else {
        &[
            TwoDAlgorithm::MaxRectsBestShortSideFit,
            TwoDAlgorithm::MaxRects,
            TwoDAlgorithm::MaxRectsBestLongSideFit,
            TwoDAlgorithm::MaxRectsContactPoint,
            TwoDAlgorithm::Skyline,
            TwoDAlgorithm::SkylineMinWaste,
            TwoDAlgorithm::BestFitDecreasingHeight,
            TwoDAlgorithm::GuillotineBestShortSideFit,
            TwoDAlgorithm::GuillotineShorterLeftoverAxis,
            TwoDAlgorithm::MultiStart,
            TwoDAlgorithm::RotationSearch,
        ]
    };
    let mut last_error = None;
    let mut candidates_run = usize::from(best.is_some());
    let available = candidates_run + algorithms.len();
    let mut explored_states = best.as_ref().map_or(0, |s| s.metrics.explored_states);
    let mut iterations = best.as_ref().map_or(0, |s| s.metrics.iterations);
    let mut stopped_on_bound = options.stop_on_count_bound && best.is_some();
    for (pass, &algorithm) in algorithms.iter().enumerate() {
        if stopped_on_bound || candidates_run == options.max_candidates {
            break;
        }
        let seed = options.solver.seed.unwrap_or(0);
        let solver_options = TwoDOptions {
            algorithm,
            seed: Some(if restart { seed.wrapping_add(pass as u64) } else { seed }),
            ..options.solver.clone()
        };
        candidates_run += 1;
        let allow_retry = pass < 2;
        let attempt = if restart && pass % 2 == 1 {
            solve_transposed(
                &problem,
                solver_options,
                refine.then_some(&mut transposed),
                allow_retry,
            )
        } else if refine {
            guillotine_pass(&problem, &solver_options, &mut original, scales.as_ref())
        } else if restart {
            super::solve_auto_pass(problem.clone(), solver_options, allow_retry)
        } else {
            solve_2d(problem.clone(), solver_options)
        };
        record_attempt(attempt, &mut best, &mut last_error, &mut explored_states, &mut iterations);
        maybe_strengthen(&problem, best.as_ref(), &mut lower_bound, &mut scales, &mut guide);
        let count_optimal = best.as_ref().is_some_and(|solution| {
            solution.unplaced.is_empty() && solution.sheet_count == lower_bound
        });
        stopped_on_bound =
            options.stop_on_count_bound && count_optimal && candidates_run < available;
    }
    let solution = finalize_best(best, last_error)?;
    // Only a complete incumbent enables the guide. Missing copies
    // rank first, so no partial layout can replace it.
    let mut totals = (iterations, explored_states);
    let mut solution =
        apply_refinement(&problem, &options.solver, solution, guide, lower_bound, &mut totals);
    (iterations, explored_states) = totals;
    let count_optimal = solution.unplaced.is_empty() && solution.sheet_count == lower_bound;
    solution.metrics.iterations = iterations;
    solution.metrics.explored_states = explored_states;
    let mode = match search {
        Search::Adaptive => "adaptive",
        Search::Restarted => "Auto restarts",
        Search::Refined => "refined restarts",
    };
    solution.metrics.notes.push(format!(
        "{mode}: {candidates_run} calls; count lower bound {lower_bound}; count optimal {count_optimal}; secondary metrics not certified"
    ));
    Ok(AdaptiveSolution2D {
        solution,
        lower_bound,
        count_optimal,
        candidates_run,
        stopped_on_bound,
        candidate_limit_reached: !stopped_on_bound
            && candidates_run == options.max_candidates
            && candidates_run < available,
    })
}

fn record_attempt(
    attempt: Result<TwoDSolution>,
    best: &mut Option<TwoDSolution>,
    last_error: &mut Option<BinPackingError>,
    explored_states: &mut usize,
    iterations: &mut usize,
) {
    match attempt {
        Ok(solution) => {
            *explored_states = explored_states.saturating_add(solution.metrics.explored_states);
            *iterations = iterations.saturating_add(solution.metrics.iterations);
            if best.as_ref().is_none_or(|b| solution.is_better_than(b)) {
                *best = Some(solution);
            }
        }
        Err(error) => *last_error = Some(error),
    }
}

fn maybe_strengthen(
    problem: &TwoDProblem,
    best: Option<&TwoDSolution>,
    lower_bound: &mut usize,
    scales: &mut Option<super::bounds::RefinementGuide>,
    guide: &mut Option<(usize, Vec<u64>)>,
) {
    if let Some(inc) = best
        && inc.unplaced.is_empty()
        && inc.sheet_count > *lower_bound
        && let Some(cached) = scales.take()
    {
        let stronger = cached.strengthen(problem, inc.sheet_count);
        *lower_bound = stronger.0;
        *guide = Some(stronger);
    }
}

fn finalize_best(
    best: Option<TwoDSolution>,
    last_error: Option<BinPackingError>,
) -> Result<TwoDSolution> {
    best.ok_or_else(|| last_error.unwrap_or_else(|| invalid("solver", "no candidate succeeded")))
}

fn apply_refinement(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    mut solution: TwoDSolution,
    guide: Option<(usize, Vec<u64>)>,
    lower_bound: usize,
    totals: &mut (usize, usize),
) -> TwoDSolution {
    if let Some(guide) = guide
        && solution.sheet_count > lower_bound
    {
        let mut work =
            super::SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() };
        if let Some(improvement) =
            super::adaptive_spaces::refine(problem, options, &solution, &guide, &mut work)
        {
            solution = improvement;
        }
        totals.0 = totals.0.saturating_add(work.iterations);
        totals.1 = totals.1.saturating_add(work.explored_states);
    }
    solution
}

fn invalid(field: &str, reason: &str) -> BinPackingError {
    BinPackingError::InvalidConstraint { field: field.into(), reason: reason.into() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{Placement2D, RectDemand2D, Sheet2D, SolverMetrics2D};

    fn squares() -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "square".into(),
                width: 5,
                height: 5,
                quantity: 4,
                can_rotate: true,
            }],
        }
    }

    #[test]
    fn adaptive_stops_after_first_count_certificate() {
        let result =
            solve_2d_adaptive(squares(), AdaptiveOptions2D::default()).expect("adaptive packing");
        assert!(result.count_optimal);
        assert_eq!(result.solution.sheet_count, 1);
        assert_eq!(result.lower_bound, 1);
        assert_eq!(result.candidates_run, 1);
        assert!(result.stopped_on_bound);
        assert!(!result.candidate_limit_reached);
    }

    #[test]
    fn adaptive_candidate_budget_is_respected_without_count_stopping() {
        let result = solve_2d_adaptive(
            squares(),
            AdaptiveOptions2D {
                max_candidates: 1,
                stop_on_count_bound: false,
                ..AdaptiveOptions2D::default()
            },
        )
        .expect("bounded packing");
        assert_eq!(result.candidates_run, 1);
        assert!(result.candidate_limit_reached);
        assert!(!result.stopped_on_bound);
    }

    #[test]
    fn adaptive_rejects_zero_candidate_budget() {
        let result = solve_2d_adaptive(
            squares(),
            AdaptiveOptions2D { max_candidates: 0, ..AdaptiveOptions2D::default() },
        );
        assert!(matches!(result, Err(BinPackingError::InvalidConstraint { .. })));
    }

    #[test]
    fn adaptive_reports_control_and_problem_limits() {
        let seed = AdaptiveOptions2D { max_candidates: 1, ..AdaptiveOptions2D::default() };
        assert!(solve_2d_adaptive(squares(), seed.clone()).is_ok());
        let mut options = Vec::new();
        let mut bad = seed.clone();
        bad.max_candidates = 12;
        options.push((bad, "max_candidates", "must be between 1 and 11"));
        let mut bad = seed.clone();
        bad.solver.algorithm = TwoDAlgorithm::Skyline;
        options.push((bad, "solver.algorithm", "must be auto for adaptive selection"));
        for value in [0, 33] {
            let mut bad = seed.clone();
            bad.solver.beam_width = value;
            options.push((bad, "solver", "requires beam width 1..=32, multistart runs 1..=64 and rotation search threshold at most 16"));
        }
        for value in [0, 65] {
            let mut bad = seed.clone();
            bad.solver.multistart_runs = value;
            options.push((bad, "solver", "requires beam width 1..=32, multistart runs 1..=64 and rotation search threshold at most 16"));
        }
        let mut bad = seed.clone();
        bad.solver.auto_rotation_search_max_types = 17;
        options.push((bad, "solver", "requires beam width 1..=32, multistart runs 1..=64 and rotation search threshold at most 16"));
        for (options, expected_field, expected_reason) in options {
            assert!(
                matches!(solve_2d_adaptive(squares(), options), Err(BinPackingError::InvalidConstraint { field, reason }) if field == expected_field && reason == expected_reason)
            );
        }
        let mut too_many_pieces = squares();
        too_many_pieces.demands[0].quantity = 4097;
        let mut too_many_demands = squares();
        too_many_demands.demands = vec![too_many_demands.demands[0].clone(); 129];
        let mut too_many_stocks = squares();
        too_many_stocks.sheets = (0..33)
            .map(|i| {
                let mut sheet = squares().sheets[0].clone();
                sheet.name = format!("sheet{i}");
                sheet
            })
            .collect();
        for problem in [too_many_pieces, too_many_demands, too_many_stocks] {
            assert!(
                matches!(solve_2d_adaptive(problem, seed.clone()), Err(BinPackingError::InvalidConstraint { field, reason }) if field == "problem" && reason == "supports at most 4096 pieces, 128 demands and 32 stocks")
            );
        }
    }

    #[test]
    fn adaptive_rejects_unrepresentable_aggregate_totals() {
        let mut large = squares();
        large.sheets[0].width = 1 << 30;
        large.sheets[0].height = 1 << 30;
        large.demands[0].width = 3 << 28;
        large.demands[0].height = 3 << 28;
        large.demands[0].quantity = 64;
        let mut expensive = squares();
        expensive.sheets[0].cost = f64::MAX;
        expensive.demands[0].quantity = 8;
        for problem in [large, expensive] {
            let result = solve_2d_adaptive(
                problem,
                AdaptiveOptions2D { max_candidates: 1, ..AdaptiveOptions2D::default() },
            );
            assert!(matches!(result, Err(BinPackingError::InvalidConstraint { .. })));
        }
    }

    #[test]
    fn adaptive_inventory_shortage_never_certifies_count() {
        let mut problem = squares();
        problem.sheets[0].quantity = Some(1);
        problem.demands[0].quantity = 5;
        let result = solve_2d_adaptive(
            problem,
            AdaptiveOptions2D { max_candidates: 1, ..AdaptiveOptions2D::default() },
        )
        .expect("partial packing");
        assert_eq!(result.solution.sheet_count, 1);
        assert!(!result.solution.unplaced.is_empty());
        assert!(!result.count_optimal);
        assert!(!result.stopped_on_bound);
    }

    #[test]
    fn adaptive_can_keep_searching_secondary_metrics() {
        let options =
            AdaptiveOptions2D { stop_on_count_bound: false, ..AdaptiveOptions2D::default() };
        let mut problem = squares();
        problem.sheets[0].height = 15;
        problem.demands[0].width = 4;
        problem.demands[0].height = 6;
        problem.demands[0].quantity = 11;
        let first = solve_2d_adaptive(problem.clone(), Default::default()).expect("count proof");
        let ordinary = solve_2d(problem.clone(), options.solver.clone()).expect("ordinary Auto");
        let result = solve_2d_adaptive(problem, options).expect("adaptive full ensemble");
        assert_eq!(result.lower_bound, 3);
        assert!(result.count_optimal);
        assert!(!first.solution.is_better_than(&result.solution));
        assert_eq!(result.candidates_run, 11);
        assert!(!ordinary.is_better_than(&result.solution));
        assert!(!result.stopped_on_bound);
        assert!(result.candidate_limit_reached);
    }

    #[test]
    fn adaptive_guillotine_selection_preserves_required_geometry() {
        let options = AdaptiveOptions2D {
            solver: TwoDOptions { guillotine_required: true, ..TwoDOptions::default() },
            ..AdaptiveOptions2D::default()
        };
        let result = solve_2d_adaptive(squares(), options).expect("guillotine packing");
        assert!(result.solution.guillotine);
        assert!(result.count_optimal);
    }

    #[test]
    fn adaptive_results_and_options_round_trip() {
        let options: AdaptiveOptions2D = serde_json::from_str("{}").expect("defaults");
        assert!(serde_json::from_str::<AdaptiveOptions2D>(r#"{"maxCandidates": 4}"#).is_err());
        let result = solve_2d_adaptive(squares(), options).expect("packing");
        let decoded: AdaptiveSolution2D =
            serde_json::from_str(&serde_json::to_string(&result).expect("encode")).expect("decode");
        assert_eq!(decoded, result);
    }

    #[test]
    fn restarts_respect_budget_bound_and_seed_wrap() {
        let p = squares();
        let mut opts = AdaptiveOptions2D {
            solver: TwoDOptions { seed: Some(u64::MAX), ..Default::default() },
            max_candidates: 4,
            ..Default::default()
        };
        let first = solve_2d_restarted(p.clone(), opts.clone()).expect("first pass");
        assert_eq!(first.candidates_run, 1);
        assert!(first.stopped_on_bound && first.count_optimal);
        opts.stop_on_count_bound = false;
        let all = solve_2d_restarted(p.clone(), opts.clone()).expect("all passes");
        assert_eq!(all.candidates_run, 4);
        assert!(all.candidate_limit_reached && !all.stopped_on_bound);
        assert!(!first.solution.is_better_than(&all.solution));
        assert_eq!(solve_2d_restarted(p.clone(), opts.clone()).expect("replay"), all);
        opts.max_candidates = 0;
        assert!(matches!(
            solve_2d_restarted(p, opts),
            Err(BinPackingError::InvalidConstraint { .. })
        ));
    }

    #[test]
    fn refined_proves_a_minimum_that_the_area_and_scale_bounds_miss() {
        // No two widths sum to four or less. Stacking all three needs height five.
        let mut p = squares();
        p.sheets[0].width = 4;
        p.sheets[0].height = 4;
        p.demands = [(3, 1), (2, 2), (3, 2)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height))| RectDemand2D {
                name: format!("part{i}"),
                width,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .collect();
        let mut opts = AdaptiveOptions2D {
            solver: TwoDOptions { guillotine_required: true, ..Default::default() },
            max_candidates: 3,
            ..Default::default()
        };
        assert_eq!(lower_bound_2d(&p).expect("base bound"), 1);
        let result = solve_2d_refined(p.clone(), opts.clone()).expect("refined");
        assert_eq!((result.lower_bound, result.solution.sheet_count), (2, 2));
        assert!(result.stopped_on_bound && result.count_optimal);
        assert_eq!(result.candidates_run, 1);
        super::super::bounded_search::validate_solution(&p, &result.solution).expect("valid");
        opts.stop_on_count_bound = false;
        let all = solve_2d_refined(p.clone(), opts.clone()).expect("all starts");
        assert!(all.count_optimal && !all.stopped_on_bound);
        assert_eq!(all.candidates_run, 3);
        p.sheets[0].quantity = Some(1);
        let partial = solve_2d_refined(p, opts).expect("partial layout");
        assert!(!partial.solution.unplaced.is_empty() && !partial.count_optimal);
    }

    #[test]
    fn reused_through_cut_starts_match_fresh_runs_in_both_directions() {
        let mut p = squares();
        p.sheets[0].width = 19;
        p.sheets[0].kerf = 1;
        p.demands = (0..20)
            .map(|i| RectDemand2D {
                name: i.to_string(),
                width: 2 + (i * 7) % 12,
                height: 2 + (i * 9) % 7,
                quantity: 1,
                can_rotate: i % 3 == 0,
            })
            .collect();
        let guide = super::super::bounds::RefinementGuide::new(&p);
        let mut original = None;
        let mut swapped = None;
        for seed in [13, 15, 17] {
            let opts =
                TwoDOptions { guillotine_required: true, seed: Some(seed), ..Default::default() };
            let direct = solve_2d(p.clone(), opts.clone()).expect("fresh");
            let cached = guillotine_pass(&p, &opts, &mut original, Some(&guide)).expect("cached");
            let transposed =
                solve_transposed(&p, opts.clone(), None, true).expect("fresh transpose");
            let other =
                solve_transposed(&p, opts, Some(&mut swapped), true).expect("cached transpose");
            for (fresh, mut reused) in [(direct, cached), (transposed, other)] {
                assert!(reused.metrics.iterations <= fresh.metrics.iterations);
                assert!(reused.metrics.explored_states <= fresh.metrics.explored_states);
                reused.metrics.iterations = fresh.metrics.iterations;
                reused.metrics.explored_states = fresh.metrics.explored_states;
                assert_eq!(fresh, reused);
            }
        }
    }

    #[test]
    fn transposed_pass_restores_grain_kerf_offcuts_and_shortages() {
        let mut p = squares();
        let sheet = &mut p.sheets[0];
        sheet.width = 19;
        sheet.kerf = 1;
        let d = &mut p.demands[0];
        d.width = 8;
        d.height = 4;
        d.can_rotate = false;
        p.demands.push(RectDemand2D {
            name: "rotated".into(),
            width: 3,
            height: 15,
            quantity: 1,
            can_rotate: true,
        });
        let opts =
            TwoDOptions { guillotine_required: true, min_usable_side: 2, ..Default::default() };
        let s = solve_transposed(&p, opts.clone(), None, true).expect("complete");
        assert!(s.guillotine && s.unplaced.is_empty());
        super::super::bounded_search::validate_solution(&p, &s).expect("valid original axes");
        for layout in &s.layouts {
            assert_eq!((layout.width, layout.height), (19, 10));
            assert_eq!(
                (layout.largest_usable_drop_area, layout.sum_sq_usable_drop_areas),
                super::super::drops::usable_drop_metrics(&p.sheets[0], &layout.placements, 2)
            );
        }
        p.sheets[0].quantity = Some(1);
        let partial = solve_transposed(&p, opts.clone(), None, true).expect("partial");
        assert!(!partial.unplaced.is_empty());
        for d in partial.unplaced {
            assert!(p.demands.iter().any(|source| {
                source.name == d.name && source.width == d.width && source.height == d.height
            }));
        }
        let r = solve_2d_restarted(
            p,
            AdaptiveOptions2D { solver: opts, max_candidates: 2, ..Default::default() },
        )
        .expect("shortage");
        assert!(!r.count_optimal && !r.stopped_on_bound);
        assert_eq!(r.candidates_run, 2);
    }

    #[test]
    fn refinement_uses_standard_restarts_when_single_sheet_repairs_are_ineligible() {
        let mut p = squares();
        p.sheets.push(Sheet2D { name: "alternative".into(), ..p.sheets[0].clone() });
        let mut opts = AdaptiveOptions2D {
            max_candidates: 2,
            stop_on_count_bound: false,
            ..Default::default()
        };
        for required in [false, true] {
            opts.solver.guillotine_required = required;
            let r = solve_2d_refined(p.clone(), opts.clone()).expect("two stocks");
            assert_eq!(r.candidates_run, 2);
            assert!(r.solution.unplaced.is_empty());
        }
        opts.max_candidates = 11;
        let all = solve_2d_adaptive(p, opts).expect("all slicing algorithms");
        assert!(!all.candidate_limit_reached);
    }

    #[test]
    fn cached_through_cut_pass_keeps_a_repaired_three_sheet_layout() {
        let mut p = squares();
        p.sheets[0].width = 14;
        p.sheets[0].height = 14;
        p.demands = [
            (6, 6),
            (6, 4),
            (9, 6),
            (8, 9),
            (6, 5),
            (5, 6),
            (8, 6),
            (8, 6),
            (5, 7),
            (9, 9),
            (7, 4),
            (5, 4),
            (8, 7),
        ]
        .into_iter()
        .enumerate()
        .map(|(i, (width, height))| RectDemand2D {
            name: i.to_string(),
            width,
            height,
            quantity: 1,
            can_rotate: i % 3 != 1,
        })
        .collect();
        let opts = AdaptiveOptions2D {
            solver: TwoDOptions { guillotine_required: true, seed: Some(4), ..Default::default() },
            max_candidates: 1,
            ..Default::default()
        };
        let improved = solve_2d_refined(p.clone(), opts).expect("refined");
        assert_eq!(improved.solution.sheet_count, 3);
        super::super::bounded_search::validate_solution(&p, &improved.solution).expect("replay");
    }

    #[test]
    fn refined_skips_single_sheet_refinement_with_edge_kerf_relief() {
        let mut p = squares();
        p.sheets[0].edge_kerf_relief = true;
        let opts = AdaptiveOptions2D {
            solver: TwoDOptions { guillotine_required: true, ..Default::default() },
            max_candidates: 1,
            ..Default::default()
        };
        let result = solve_2d_refined(p, opts).expect("edge relief fallback");
        assert_eq!(result.solution.sheet_count, 1);
        assert!(result.count_optimal);
    }

    #[test]
    fn selection_helpers_propagate_candidate_errors_and_apply_refinement() {
        let p = squares();
        let mut best = None;
        let mut last_error = None;
        let mut explored = 0;
        let mut iterations = 0;
        record_attempt(
            Err(invalid("solver", "boom")),
            &mut best,
            &mut last_error,
            &mut explored,
            &mut iterations,
        );
        assert!(best.is_none());
        assert_eq!((explored, iterations), (0, 0));

        let mut scales = Some(super::super::bounds::RefinementGuide::new(&p));
        let mut lower_bound = 1;
        let mut guide = None;
        maybe_strengthen(&p, best.as_ref(), &mut lower_bound, &mut scales, &mut guide);
        assert!(scales.is_some());
        assert!(guide.is_none());

        assert!(matches!(
            finalize_best(None, last_error),
            Err(BinPackingError::InvalidConstraint { field, reason })
                if field == "solver" && reason == "boom"
        ));
        assert!(matches!(
            finalize_best(None, None),
            Err(BinPackingError::InvalidConstraint { field, reason })
                if field == "solver" && reason == "no candidate succeeded"
        ));

        let mut pinwheel = squares();
        pinwheel.demands = [(4, 6, 2), (6, 4, 2), (2, 2, 1)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height, quantity))| RectDemand2D {
                name: format!("p{i}"),
                width,
                height,
                quantity,
                can_rotate: false,
            })
            .collect();
        let opts = AdaptiveOptions2D {
            solver: TwoDOptions { guillotine_required: true, ..Default::default() },
            max_candidates: 1,
            ..Default::default()
        };
        let unimproved = solve_2d_refined(pinwheel, opts).expect("pinwheel guillotine");
        assert_eq!(unimproved.lower_bound, 1);
        assert_eq!(unimproved.solution.sheet_count, 2);
        assert!(unimproved.solution.guillotine && unimproved.solution.unplaced.is_empty());
        assert!(!unimproved.count_optimal);

        let mut two_squares = squares();
        two_squares.demands[0].quantity = 2;
        let part =
            Placement2D { name: "square".into(), x: 0, y: 0, width: 5, height: 5, rotated: false };
        let suboptimal = TwoDSolution::from_layouts(
            "suboptimal",
            true,
            &two_squares.sheets,
            vec![(0, vec![part.clone()]), (0, vec![part])],
            Vec::new(),
            SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
            0,
        )
        .expect("suboptimal fixture");
        let mut totals = (0, 0);
        let refined = apply_refinement(
            &two_squares,
            &TwoDOptions { guillotine_required: true, seed: Some(0), ..Default::default() },
            suboptimal,
            Some((1, vec![25])),
            1,
            &mut totals,
        );
        assert_eq!(refined.sheet_count, 1);
        assert!(refined.guillotine && refined.unplaced.is_empty());
        assert!(totals.0 > 0 && totals.1 > 0);
    }
}
