//! Two-dimensional rectangular bin packing solvers.
//!
//! Provides MaxRects (several heuristics), Skyline, Guillotine beam search, and shelf-based
//! NFDH/FFDH/BFDH algorithms plus a multistart meta-strategy.

pub mod adaptive;
mod adaptive_spaces;
mod bounded_search;
mod bounds;
pub mod candidates;
pub mod constrained;
mod contour;
mod drops;
pub mod geometry;
mod guillotine;
mod kerf;
mod maxrects;
mod model;
pub mod optimization;
mod pattern_pool;
mod patterns;
mod refine;
pub(crate) mod regular;
mod rotation_search;
mod shelf;
mod skyline;
pub mod spacing;
pub mod staged;
mod strips;
mod tight;
mod tiling;

pub use model::{
    Placement2D, RectDemand2D, Sheet2D, SheetLayout2D, SolverMetrics2D, TwoDAlgorithm, TwoDOptions,
    TwoDProblem, TwoDSolution,
};

pub use bounds::lower_bound_2d;
pub use candidates::{
    CandidateOptions2D, IndexedSolution2D, solve_2d_candidates, solve_2d_clearance_candidates,
    solve_2d_indexed, visit_2d_candidates,
};
pub use pattern_pool::solve_2d_recombined;
pub use refine::{
    RefinedSolution2D, RefinementReport2D, RefinementSkipReason2D, TwoDRefineOptions,
    solve_2d_grid_refined,
};

use crate::Result;

/// Solve a 2D rectangular bin packing problem using the requested algorithm.
///
/// Validates the problem and dispatches to the algorithm selected in `options`. Use
/// [`TwoDAlgorithm::Auto`] to let the solver try several strategies and return the best
/// result.
///
/// The solver expands up to 1,048,576 requested copies. Larger inputs
/// return [`BinPackingError::Unsupported`](crate::BinPackingError::Unsupported).
///
/// # Errors
///
/// Returns [`BinPackingError::InvalidInput`](crate::BinPackingError::InvalidInput) for
/// malformed problems and
/// [`BinPackingError::Infeasible2D`](crate::BinPackingError::Infeasible2D) when at least
/// one demand cannot fit any declared sheet (even with rotation). Returns
/// [`BinPackingError::Unsupported`](crate::BinPackingError::Unsupported) when
/// aggregate waste or cost cannot be represented by the solution fields.
pub fn solve_2d(problem: TwoDProblem, mut options: TwoDOptions) -> Result<TwoDSolution> {
    problem.validate()?;
    problem.ensure_feasible_demands()?;
    crate::check_expansion(problem.demands.iter().map(|d| d.quantity).sum())?;

    options.enforce_guillotine();
    match options.algorithm {
        TwoDAlgorithm::MaxRects => maxrects::solve_maxrects(&problem, &options),
        TwoDAlgorithm::MaxRectsBestShortSideFit => {
            maxrects::solve_maxrects_bssf(&problem, &options)
        }
        TwoDAlgorithm::MaxRectsBestLongSideFit => maxrects::solve_maxrects_blsf(&problem, &options),
        TwoDAlgorithm::MaxRectsBottomLeft => {
            maxrects::solve_maxrects_bottom_left(&problem, &options)
        }
        TwoDAlgorithm::MaxRectsContactPoint => {
            maxrects::solve_maxrects_contact_point(&problem, &options)
        }
        TwoDAlgorithm::Skyline => skyline::solve_skyline(&problem, &options),
        TwoDAlgorithm::SkylineMinWaste => skyline::solve_skyline_min_waste(&problem, &options),
        TwoDAlgorithm::Guillotine => guillotine::solve_guillotine(&problem, &options),
        TwoDAlgorithm::GuillotineBestShortSideFit => {
            guillotine::solve_guillotine_bssf(&problem, &options)
        }
        TwoDAlgorithm::GuillotineBestLongSideFit => {
            guillotine::solve_guillotine_blsf(&problem, &options)
        }
        TwoDAlgorithm::GuillotineShorterLeftoverAxis => {
            guillotine::solve_guillotine_slas(&problem, &options)
        }
        TwoDAlgorithm::GuillotineLongerLeftoverAxis => {
            guillotine::solve_guillotine_llas(&problem, &options)
        }
        TwoDAlgorithm::GuillotineMinAreaSplit => {
            guillotine::solve_guillotine_min_area_split(&problem, &options)
        }
        TwoDAlgorithm::GuillotineMaxAreaSplit => {
            guillotine::solve_guillotine_max_area_split(&problem, &options)
        }
        TwoDAlgorithm::NextFitDecreasingHeight => shelf::solve_nfdh(&problem, &options),
        TwoDAlgorithm::FirstFitDecreasingHeight => shelf::solve_ffdh(&problem, &options),
        TwoDAlgorithm::BestFitDecreasingHeight => shelf::solve_bfdh(&problem, &options),
        TwoDAlgorithm::MultiStart => maxrects::solve_multistart(&problem, &options),
        TwoDAlgorithm::RotationSearch => rotation_search::solve_rotation_search(&problem, &options),
        TwoDAlgorithm::Auto => solve_auto(problem, options),
    }
}

/// Opt-in MaxRects shortlist scoring by remaining-demand opportunity loss.
///
/// Retains the requested ordinary solver as incumbent. Scores at most 16 geometric
/// candidates per placement using only free rectangles. Overlapping maximal spaces
/// are never summed as independent capacity. Guillotine-required jobs return their
/// baseline unchanged. Unspecified seeds use zero in this explicit API.
///
/// # Errors
/// Returns ordinary validation/feasibility errors or an unsupported work limit.
/// Limits are 128 parts, 64 demand types, 8 stocks, 8 rotatable types, beam width
/// 1..=32 and multistart runs 1..=16. The largest stock area times total part
/// count must fit in `u64`; inputs exceeding that bound are rejected before
/// expansion or packing. Stock names must be unique, as in [`solve_2d`].
/// No global optimality is claimed.
pub fn solve_2d_demand_aware(problem: TwoDProblem, options: TwoDOptions) -> Result<TwoDSolution> {
    bounded_search::demand_aware(problem, options)
}

/// Opt-in search of mixed rotation counts within each repeated demand type.
///
/// Retains the requested baseline. Tries at most 128 MaxRects packing/order trials,
/// including seeded item orders, over bounded count vectors. Trying every count
/// vector does not exhaust placements or certify an optimum. Guillotine-required
/// jobs return their baseline. Unspecified seeds use zero here.
///
/// # Errors
/// Returns ordinary validation/feasibility errors or the same bounded input/control
/// errors as [`solve_2d_demand_aware`]. Candidate layouts are independently validated.
pub fn solve_2d_mixed_rotations(
    problem: TwoDProblem,
    options: TwoDOptions,
) -> Result<TwoDSolution> {
    rotation_search::solve_mixed_rotations(problem, options)
}

type SolverFn2D = fn(&TwoDProblem, &TwoDOptions) -> Result<TwoDSolution>;

/// Run each solver function against `(problem, options)`, parallelising with
/// rayon when the `parallel` feature is enabled and multiple cores exist.
fn run_candidates_2d(
    candidates: &[SolverFn2D],
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Vec<Result<TwoDSolution>> {
    crate::parallel::par_map_indexed(candidates.len(), |i| candidates[i](problem, options))
}

fn is_fast_single_stock(problem: &TwoDProblem) -> bool {
    matches!(problem.sheets.as_slice(), [sheet] if !sheet.edge_kerf_relief)
        && problem.demands.iter().map(|d| d.quantity).sum::<usize>() > 16
}

/// The guillotine constructors up to this point do not use the random seed.
/// A restart on the same axes can reuse them and vary only the final search.
/// Unrestricted constructors do use the seed and must always be rebuilt.
struct AutoStart {
    alternative: Option<TwoDSolution>,
    initial: Result<TwoDSolution>,
    guide: Option<(usize, Vec<u64>)>,
}

impl AutoStart {
    fn challenger(&self, problem: &TwoDProblem, options: &TwoDOptions) -> Option<TwoDSolution> {
        adaptive_spaces::challenger(
            problem,
            options,
            self.initial.as_ref().ok(),
            self.guide.as_ref()?,
        )
    }
}

fn start_auto(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    cached_guide: Option<(usize, Vec<u64>)>,
    allow_retry: bool,
) -> AutoStart {
    let shortcut = structural_candidate(problem, options);
    if let Some((solution, true)) = shortcut {
        return AutoStart { alternative: None, initial: Ok(solution), guide: None };
    }
    if shortcut.is_none()
        && let Some((solution, alternative)) = tight::candidate(problem, options)
    {
        return AutoStart { alternative, initial: Ok(solution), guide: None };
    }
    let fast_single = is_fast_single_stock(problem);
    // Only the fast guillotine portfolio needs a bound from the outset.
    // The other portfolios can settle the count before we compute prices.
    let seed = match (fast_single, options.guillotine_required) {
        (true, true) => None,
        (true, false) => Some(maxrects::solve_fast_maxrects_ensemble(problem, options)),
        (false, true) => Some(solve_auto_guillotine(problem, options)),
        (false, false) => Some(solve_auto_unrestricted(problem, options)),
    };
    let guide = cached_guide.or_else(|| {
        // The small portfolios compare offcuts without consulting the bound.
        // A structural witness also rules out the later repair search.
        if !fast_single && shortcut.is_some() {
            return None;
        }
        let complete = seed
            .as_ref()
            .and_then(|s| s.as_ref().ok())
            .filter(|s| s.unplaced.is_empty())
            .map(|s| s.sheet_count);
        bounds::best_dff_guide(problem, complete)
    });
    let lower = guide.as_ref().map_or(0, |g| g.0);
    let mut ensemble = match seed {
        None => solve_auto_guillotine_fast(problem, options, lower),
        Some(seed) if fast_single => {
            seed.map(|best| finish_unrestricted_fast(problem, options, lower, best))
        }
        Some(seed) => seed,
    };
    let already_optimal = fast_single
        && ensemble.as_ref().is_ok_and(|s| s.unplaced.is_empty() && s.sheet_count <= lower);
    // A regular or contour witness (or a fast seed already at the proven lower
    // bound) already settles sheet count. Otherwise try repeated slicing
    // templates (only when still above the bound, preserving equal-count
    // offcuts), then patterns and strips.
    if shortcut.is_none() && !already_optimal {
        if allow_retry
            && lower > 1
            && ensemble.as_ref().is_ok_and(|s| !s.unplaced.is_empty() || s.sheet_count > lower)
            && let Some(fit) = contour::retry_candidate(problem, options, lower)
        {
            return AutoStart { alternative: None, initial: Ok(fit), guide: None };
        }
        if let Some(s) = patterns::challenger(problem, options, ensemble.as_ref().ok()) {
            ensemble = Ok(s);
        }
        let hit_lb = fast_single
            && ensemble.as_ref().is_ok_and(|s| s.unplaced.is_empty() && s.sheet_count <= lower);
        if !hit_lb && let Some(s) = strips::challenger(problem, options, ensemble.as_ref().ok()) {
            ensemble = Ok(s);
        }
    }
    if let Some((other, _)) = shortcut {
        if ensemble.as_ref().ok().is_none_or(|best| other.is_better_than(best)) {
            ensemble = Ok(other);
        }
        return AutoStart { alternative: None, initial: ensemble, guide: None };
    }
    let hit_lb = fast_single
        && ensemble.as_ref().is_ok_and(|s| s.unplaced.is_empty() && s.sheet_count <= lower);
    AutoStart { alternative: None, initial: ensemble, guide: if hit_lb { None } else { guide } }
}

fn solve_auto(problem: TwoDProblem, options: TwoDOptions) -> Result<TwoDSolution> {
    solve_auto_pass(problem, options, true)
}

pub(super) fn solve_auto_pass(
    problem: TwoDProblem,
    options: TwoDOptions,
    allow_retry: bool,
) -> Result<TwoDSolution> {
    solve_auto_finalists_with_retry(problem, options, allow_retry).map(|(best, _)| best)
}

fn solve_auto_finalists(
    problem: TwoDProblem,
    options: TwoDOptions,
) -> Result<(TwoDSolution, Option<TwoDSolution>)> {
    solve_auto_finalists_with_retry(problem, options, true)
}

fn solve_auto_finalists_with_retry(
    problem: TwoDProblem,
    options: TwoDOptions,
    allow_retry: bool,
) -> Result<(TwoDSolution, Option<TwoDSolution>)> {
    let start = start_auto(&problem, &options, None, allow_retry);
    let lower = start.guide.as_ref().map_or(0, |g| g.0);
    let can_improve = |s: &TwoDSolution| s.sheet_count > lower || !s.unplaced.is_empty();
    let mut ensemble = start.challenger(&problem, &options).map_or(start.initial, Ok);
    // One-sheet repairs may interlock. A failed search changes no bound.
    if allow_retry
        && lower == 1
        && ensemble.as_ref().is_ok_and(can_improve)
        && let Some(fit) = contour::retry_candidate(&problem, &options, lower)
    {
        ensemble = Ok(fit);
    }
    // A slicing layout is legal even when through-cuts are optional. For
    // small, still-open orders let that neighborhood compete on its own
    // seed. Never discard a better unrestricted result.
    if is_fast_single_stock(&problem)
        && !options.guillotine_required
        && ensemble.as_ref().is_ok_and(|s| {
            // In a crowded sheet, rebuilding a whole cutting tree costs
            // more than it saves. Limit the target to eight parts per sheet.
            let parts = problem.demands.iter().map(|d| d.quantity).sum::<usize>();
            parts <= 128
                && s.unplaced.is_empty()
                && s.sheet_count > lower
                && parts.div_ceil(8) < s.sheet_count
        })
        && let Some(guide) = &start.guide
    {
        let slicing = TwoDOptions { guillotine_required: true, ..options.clone() };
        if let Ok(mut saw) = solve_auto_guillotine_fast(&problem, &slicing, lower) {
            if let Some(s) = adaptive_spaces::challenger(&problem, &slicing, Some(&saw), guide) {
                saw = s;
            }
            if ensemble.as_ref().is_ok_and(|best| saw.is_better_than(best)) {
                ensemble = Ok(saw);
            }
        }
    }
    ensemble.map(|solution| (solution, start.alternative))
}

/// Continue from the fast MaxRects seed with constructive slicing, BFDH,
/// and (only when still above `lower`) multistart and rotation search.
fn finish_unrestricted_fast(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    lower: usize,
    mut best: TwoDSolution,
) -> TwoDSolution {
    if best.unplaced.is_empty() && best.sheet_count <= lower {
        return best;
    }
    let count: usize = problem.demands.iter().map(|d| d.quantity).sum();
    if count <= 256 {
        if let Some(s) = adaptive_spaces::fast_slicing_seed(problem, options)
            && s.is_better_than(&best)
        {
            best = s;
            // `fast_slicing_seed` returns only complete packings (`unplaced.is_empty()`).
            if best.sheet_count <= lower {
                return best;
            }
        }
        if let Ok(s) = shelf::solve_bfdh(problem, options)
            && s.is_better_than(&best)
        {
            best = s;
        }
    }
    // Both remaining passes accept only complete layouts using strictly
    // fewer sheets. A partial incumbent has no meaningful sheet cap.
    if !best.unplaced.is_empty() || best.sheet_count <= lower {
        return best;
    }
    if maxrects::has_multistart_geometric_ties(problem)
        && let Some(s) =
            maxrects::solve_multistart_for_auto(problem, options, best.sheet_count, lower)
    {
        debug_assert!(s.is_better_than(&best));
        best = s;
        if best.sheet_count <= lower {
            return best;
        }
    }
    if let Some(s) =
        rotation_search::solve_rotation_search_for_auto(problem, options, best.sheet_count, lower)
    {
        debug_assert!(s.is_better_than(&best));
        best = s;
    }
    best
}

/// Fast single-stock guillotine cascade: replaces the 7 beam-width-8 legacy
/// guillotine searches with multi-order constructive Lazy Slicing Trees, fast
/// BFDH/FFDH shelves, and two single-pass (`beam_width = 1`) guillotine rules.
fn solve_auto_guillotine_fast(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    lower: usize,
) -> Result<TwoDSolution> {
    let seed = adaptive_spaces::fast_slicing_seed(problem, options);
    let fast_candidates: [SolverFn2D; 5] = [
        shelf::solve_bfdh,
        shelf::solve_ffdh,
        guillotine::solve_guillotine_fast_llas,
        guillotine::solve_guillotine_fast_max_area,
        guillotine::solve_guillotine_fast_bssf,
    ];
    // Keep these constructors lazy so a complete seed at the bound skips
    // the remaining work, just like a later winning candidate.
    let results = seed
        .into_iter()
        .map(Ok)
        .chain(fast_candidates.into_iter().map(|solver| solver(problem, options)));
    select_auto_candidate(results, true, Some(lower))
}

// Preserve solver order for ties. Only the fast slicing portfolio stops
// early, since the other portfolios still compare offcuts at the bound.
fn select_auto_candidate(
    results: impl IntoIterator<Item = Result<TwoDSolution>>,
    guillotine_required: bool,
    stop_at: Option<usize>,
) -> Result<TwoDSolution> {
    let mut best: Option<TwoDSolution> = None;
    let mut last_error = None;
    for result in results {
        match result {
            Ok(sol) if !guillotine_required || sol.guillotine => {
                if best.as_ref().is_none_or(|b| sol.is_better_than(b)) {
                    if stop_at.is_some_and(|lower| sol.sheet_count <= lower)
                        && sol.unplaced.is_empty()
                    {
                        return Ok(sol);
                    }
                    best = Some(sol);
                }
            }
            Ok(_) => {}
            Err(e) => last_error = Some(e),
        }
    }
    match best {
        Some(sol) => Ok(sol),
        None => Err(last_error.unwrap_or_else(|| {
            let reason = if guillotine_required {
                "auto: no guillotine-compatible candidate succeeded"
            } else {
                "auto: no candidate algorithms were run"
            };
            crate::BinPackingError::Unsupported(reason.to_string())
        })),
    }
}

// These shortcuts return complete minimum-count layouts. Only skip the
// ensemble when the remaining ranking keys are also settled. An optional
// candidate with unrepresentable aggregate totals cannot displace a valid one.
fn structural_candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Option<(TwoDSolution, bool)> {
    if let Ok(Some(result)) = regular::candidate(problem, options) {
        return Some(result);
    }
    contour::candidate(problem, options).or_else(|| {
        tiling::candidate(problem, options).map(|s| {
            let full = s.total_waste_area == 0;
            (s, full)
        })
    })
}

fn solve_auto_unrestricted(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    let mut candidates: Vec<SolverFn2D> = vec![
        maxrects::solve_maxrects,
        maxrects::solve_maxrects_bssf,
        maxrects::solve_maxrects_blsf,
        maxrects::solve_maxrects_contact_point,
        skyline::solve_skyline,
        skyline::solve_skyline_min_waste,
        shelf::solve_bfdh,
        guillotine::solve_guillotine_bssf,
        guillotine::solve_guillotine_slas,
    ];
    // Without geometric ties, multistart repeats `solve_maxrects` identically.
    if maxrects::has_multistart_geometric_ties(problem) {
        candidates.push(maxrects::solve_multistart);
    }
    // The sole empty assignment is exactly the first MaxRects call.
    if problem.demands.iter().any(|d| d.can_rotate && d.width != d.height) {
        candidates.push(rotation_search::solve_rotation_search);
    }

    select_auto_candidate(run_candidates_2d(&candidates, problem, options), false, None)
}

fn solve_auto_guillotine(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    let candidates: Vec<SolverFn2D> = vec![
        guillotine::solve_guillotine,
        guillotine::solve_guillotine_bssf,
        guillotine::solve_guillotine_blsf,
        guillotine::solve_guillotine_slas,
        guillotine::solve_guillotine_llas,
        guillotine::solve_guillotine_min_area_split,
        guillotine::solve_guillotine_max_area_split,
        shelf::solve_bfdh,
        shelf::solve_ffdh,
    ];

    select_auto_candidate(run_candidates_2d(&candidates, problem, options), true, None)
}

pub(crate) use model::ItemInstance2D;

/// Place a list of pre-instanced items onto a single sheet of the given
/// dimensions using the requested algorithm. Returns the produced
/// placements (in placement order) and any items that did not fit.
///
/// The 3D layer, wall and column solvers validate the outer job. Items
/// that cannot fit this sheet in any orientation stay in the remainder.
#[cfg(any(test, feature = "three-d"))]
pub(crate) fn place_into_sheet(
    items: &[ItemInstance2D],
    sheet_width: u32,
    sheet_height: u32,
    algorithm: TwoDAlgorithm,
    options: &TwoDOptions,
) -> Result<(Vec<Placement2D>, Vec<ItemInstance2D>)> {
    if items.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }

    // Pre-filter items that cannot possibly fit the sheet in any allowed
    // rotation. Sending them through `solve_2d` would trigger
    // `ensure_feasible_demands` and bubble up `Infeasible2D` — but we owe
    // the caller a partial answer, so route them straight into `leftover`.
    let mut leftover: Vec<ItemInstance2D> = Vec::new();
    let mut feasible_items = Vec::new();
    for item in items {
        let fits_default = item.width <= sheet_width && item.height <= sheet_height;
        let fits_rotated =
            item.can_rotate && item.height <= sheet_width && item.width <= sheet_height;
        if fits_default || fits_rotated {
            feasible_items.push(item);
        } else {
            leftover.push(item.clone());
        }
    }

    if feasible_items.is_empty() {
        return Ok((Vec::new(), leftover));
    }

    // Give each feasible item its own row, even when display names repeat.
    let problem = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "__placement_sheet__".to_string(),
            width: sheet_width,
            height: sheet_height,
            cost: 0.0,
            quantity: Some(1),
            kerf: 0,
            edge_kerf_relief: false,
        }],
        demands: feasible_items
            .iter()
            .enumerate()
            .map(|(feasible_idx, item)| RectDemand2D {
                name: feasible_idx.to_string(),
                width: item.width,
                height: item.height,
                quantity: 1,
                can_rotate: item.can_rotate,
            })
            .collect(),
    };

    let solution = solve_2d(problem, TwoDOptions { algorithm, ..options.clone() })?;

    let mut placements: Vec<Placement2D> =
        solution.layouts.into_iter().flat_map(|layout| layout.placements).collect();

    for placement in &mut placements {
        let index = candidates::source(&placement.name, feasible_items.len())?;
        placement.name.clone_from(&feasible_items[index].name);
    }
    for demand in solution.unplaced {
        let index = candidates::source(&demand.name, feasible_items.len())?;
        leftover.push(feasible_items[index].clone());
    }

    Ok((placements, leftover))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn solve_auto_unrestricted_fast(
        problem: &TwoDProblem,
        options: &TwoDOptions,
        lower: usize,
    ) -> Result<TwoDSolution> {
        let seed = maxrects::solve_fast_maxrects_ensemble(problem, options)?;
        Ok(finish_unrestricted_fast(problem, options, lower, seed))
    }

    fn fixed_order(width: u32, height: u32, sizes: &[(u32, u32, usize)]) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width,
                height,
                cost: 1.,
                quantity: None,
                edge_kerf_relief: false,
                kerf: 0,
            }],
            demands: sizes
                .iter()
                .enumerate()
                .map(|(i, &(width, height, quantity))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity,
                    can_rotate: false,
                })
                .collect(),
        }
    }

    #[test]
    fn auto_rejects_portfolios_without_a_compatible_layout() {
        let problem = fixed_order(8, 8, &[(4, 4, 4)]);
        let candidate = maxrects::solve_maxrects(&problem, &TwoDOptions::default());
        assert!(matches!(
            select_auto_candidate([candidate], true, Some(1)),
            Err(crate::BinPackingError::Unsupported(message)) if message.contains("guillotine")
        ));
        assert!(matches!(
            select_auto_candidate([], false, None),
            Err(crate::BinPackingError::Unsupported(message)) if message.contains("no candidate")
        ));
    }

    #[test]
    fn auto_skips_a_second_slicing_search_for_large_orders() {
        let problem = fixed_order(8, 8, &[(8, 8, 129)]);
        let result = solve_auto(problem, TwoDOptions::default()).expect("full sheets");
        assert_eq!(result.sheet_count, 129);
        assert_eq!(result.total_waste_area, 0);
        assert!(result.unplaced.is_empty());
    }

    #[test]
    fn auto_keeps_a_complete_layout_when_neither_search_can_reach_the_area_bound() {
        // The last four pieces have area 57 but the three largest are
        // pairwise too wide to share a row and need nine rows in total.
        let problem = fixed_order(8, 8, &[(8, 8, 15), (8, 3, 1), (7, 4, 1), (2, 2, 1), (1, 1, 1)]);
        assert_eq!(lower_bound_2d(&problem).expect("area bound"), 16);
        let result = solve_auto(problem.clone(), TwoDOptions::default()).expect("packing");
        assert_eq!(result.sheet_count, 17);
        assert!(result.unplaced.is_empty());
        bounded_search::validate_solution(&problem, &result).expect("all 19 parts");
    }

    #[test]
    fn repeated_pinwheels_settle_the_bound_before_the_strip_search() {
        let mut p = fixed_order(10, 10, &[(4, 6, 12), (6, 4, 12)]);
        p.sheets[0].quantity = Some(6);
        let opts = TwoDOptions::default();
        let start = start_auto(&p, &opts, None, true);
        let solution = start.initial.expect("six interlocked pinwheels");
        assert_eq!(solution.sheet_count, 6);
        assert!(solution.unplaced.is_empty());
        assert!(start.guide.is_none());
        bounded_search::validate_solution(&p, &solution).expect("pinwheel placements");
        // Disabling deterministic retries skips the repeated contour template on restarts.
        assert_eq!(solution.algorithm, "contour");
        let skipped = start_auto(&p, &opts, None, false).initial.expect("without retry");
        assert_ne!(skipped.algorithm, "contour");
    }

    #[test]
    fn optional_slicing_cost_overflow_cannot_displace_a_valid_layout() {
        // A through-cut can leave room for at most three large pieces per
        // sheet. Seven sheets are affordable, but an eighth overflows.
        let mut p = fixed_order(10, 10, &[(4, 6, 12), (6, 4, 12), (3, 3, 1)]);
        p.sheets[0].cost = f64::MAX / 7.5;
        let opts = TwoDOptions::default();
        let lower = lower_bound_2d(&p).expect("lower bound");
        assert_eq!(lower, 6);
        let slicing = TwoDOptions { guillotine_required: true, ..opts.clone() };
        assert!(matches!(solve_auto_guillotine_fast(&p, &slicing, lower),
            Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("cost")));
        assert!(solve_auto(p.clone(), slicing).is_err());
        let solution = solve_auto(p.clone(), opts).expect("unrestricted winner");
        assert_eq!(solution.sheet_count, 7);
        assert!(solution.total_cost.is_finite());
        bounded_search::validate_solution(&p, &solution).expect("interlocked layout");
    }

    #[test]
    fn auto_keeps_the_strip_knapsack_improvement() {
        // The first 18 pieces each consume a sheet. Greedily grouping
        // 6+3 and 5+2+2 strands a 2. The two exact strips are 6+2+2 and 5+3+2.
        let p = fixed_order(
            10,
            1,
            &[
                (10, 1, 16),
                (10, 1, 1),
                (9, 1, 1),
                (6, 1, 1),
                (5, 1, 1),
                (3, 1, 1),
                (2, 1, 1),
                (2, 1, 1),
                (2, 1, 1),
            ],
        );
        let opts = TwoDOptions::default();
        let lower = lower_bound_2d(&p).expect("bound");
        assert_eq!(lower, 20);
        let initial = solve_auto_unrestricted_fast(&p, &opts, lower).expect("seed");
        assert_eq!(initial.sheet_count, 21);
        let solution = solve_2d(p.clone(), opts).expect("optimized strips");
        assert_eq!(solution.sheet_count, lower);
        assert_eq!(solution.algorithm, "strip_knapsack");
        bounded_search::validate_solution(&p, &solution).expect("strip placements");

        // With one fewer full sheet this order falls below the strip
        // threshold. Adaptive repair can still reach the same density.
        let mut smaller = p;
        smaller.demands[0].quantity -= 1;
        let solution = solve_auto(smaller.clone(), TwoDOptions::default()).expect("repair");
        assert_eq!(solution.sheet_count, lower - 1);
        bounded_search::validate_solution(&smaller, &solution).expect("repaired placements");
    }

    #[test]
    fn shelf_can_close_the_gap_after_both_geometric_seeds() {
        let p = fixed_order(6, 6, &[(3, 2, 5), (2, 3, 5), (2, 4, 2), (6, 3, 2), (3, 2, 4)]);
        let opts = TwoDOptions::default();
        let lower = lower_bound_2d(&p).expect("bound");
        assert_eq!(lower, 4);
        assert_eq!(maxrects::solve_fast_maxrects_ensemble(&p, &opts).expect("seed").sheet_count, 5);
        assert_eq!(adaptive_spaces::fast_slicing_seed(&p, &opts).expect("seed").sheet_count, 5);
        let result = solve_auto_unrestricted_fast(&p, &opts, lower).expect("shelf improvement");
        assert_eq!(result.sheet_count, lower);
        assert!(result.unplaced.is_empty());
        bounded_search::validate_solution(&p, &result).expect("shelf placements");
    }

    #[test]
    fn a_shelf_price_overflow_preserves_the_maxrects_incumbent() {
        let mut p = fixed_order(6, 6, &[(3, 2, 5), (2, 3, 5), (4, 2, 4), (4, 5, 2), (4, 5, 3)]);
        p.demands[2].can_rotate = true;
        p.sheets[0].cost = f64::MAX / 7.5;
        let opts = TwoDOptions { seed: Some(7), multistart_runs: 4, ..Default::default() };
        assert!(matches!(shelf::solve_bfdh(&p, &opts),
            Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("cost")));
        let lower = lower_bound_2d(&p).expect("bound");
        assert_eq!(lower, 6);
        let result = solve_auto_unrestricted_fast(&p, &opts, lower).expect("affordable layout");
        assert_eq!(result.sheet_count, 7);
        assert!(result.total_cost.is_finite());
        bounded_search::validate_solution(&p, &result).expect("seven sheets");
    }

    #[test]
    fn relief_never_uses_a_part_wider_than_its_stock() {
        let small = Sheet2D {
            name: "small".into(),
            width: 10,
            height: 10,
            cost: 1.0,
            quantity: None,
            kerf: 1,
            edge_kerf_relief: true,
        };
        let sold_out =
            Sheet2D { name: "wide".into(), width: 11, quantity: Some(0), ..small.clone() };
        let wide = RectDemand2D {
            name: "wide part".into(),
            width: 11,
            height: 2,
            quantity: 1,
            can_rotate: false,
        };
        let first = RectDemand2D { name: "first".into(), width: 10, height: 8, ..wide.clone() };
        for algorithm in [
            TwoDAlgorithm::Auto,
            TwoDAlgorithm::Guillotine,
            TwoDAlgorithm::MaxRects,
            TwoDAlgorithm::Skyline,
            TwoDAlgorithm::BestFitDecreasingHeight,
            TwoDAlgorithm::RotationSearch,
        ] {
            let options = TwoDOptions { algorithm, ..TwoDOptions::default() };
            // Only exhausted stock could supply this part. Neither opening a
            // fresh small sheet nor appending a row to one can make it fit.
            for demands in [vec![wide.clone()], vec![first.clone(), wide.clone()]] {
                let problem =
                    TwoDProblem { sheets: vec![small.clone(), sold_out.clone()], demands };
                let result = solve_2d(problem, options.clone()).expect("partial packing");
                assert_eq!(
                    result.unplaced.as_slice(),
                    std::slice::from_ref(&wide),
                    "{algorithm:?}"
                );
            }
            let problem = TwoDProblem {
                sheets: vec![Sheet2D { height: 12, ..small.clone() }],
                demands: vec![RectDemand2D { can_rotate: true, ..wide.clone() }],
            };
            let result = solve_2d(problem, options).expect("only the rotation fits");
            assert!(result.layouts[0].placements[0].rotated, "{algorithm:?}");
        }
    }

    #[test]
    fn aggregate_limits_apply_to_actual_waste_and_cost() {
        let size = 1 << 30;
        let part = size / 2 + 1;
        let mut problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "large".into(),
                width: size,
                height: size,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "part".into(),
                width: part,
                height: part,
                quantity: 22,
                can_rotate: false,
            }],
        };
        let options = TwoDOptions { algorithm: TwoDAlgorithm::MaxRects, ..TwoDOptions::default() };
        assert!(matches!(solve_2d(problem.clone(), options.clone()),
            Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("waste")));
        problem.demands[0].width = size;
        problem.demands[0].height = size;
        let result = solve_2d(problem.clone(), options.clone()).expect("large exact fills");
        assert_eq!((result.sheet_count, result.total_waste_area), (22, 0));
        problem.sheets[0].cost = f64::MAX;
        assert!(matches!(solve_2d(problem.clone(), options),
            Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("cost")));
        // Both the small and fast portfolios must propagate the cost error
        // when every constructor needs at least two sheets.
        for count in [2, 17] {
            problem.demands[0].quantity = count;
            for guillotine_required in [false, true] {
                let options = TwoDOptions {
                    algorithm: TwoDAlgorithm::Auto,
                    guillotine_required,
                    ..Default::default()
                };
                assert!(matches!(solve_2d(problem.clone(), options),
                    Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("cost")));
            }
        }
    }

    #[test]
    fn auto_respects_guillotine_requirement_and_can_take_multistart_candidate() {
        let guillotine_problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: Some(1),
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 6,
                    height: 6,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 6,
                    height: 6,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };
        let auto = solve_2d(
            guillotine_problem.clone(),
            TwoDOptions { guillotine_required: true, ..TwoDOptions::default() },
        )
        .expect("auto guillotine");
        let guillotine = solve_2d(
            guillotine_problem,
            TwoDOptions { algorithm: TwoDAlgorithm::Guillotine, ..TwoDOptions::default() },
        )
        .expect("guillotine");
        assert_eq!(auto.guillotine, guillotine.guillotine);
        assert_eq!(auto.unplaced.len(), guillotine.unplaced.len());
        assert_eq!(auto.total_waste_area, guillotine.total_waste_area);

        let multistart_problem = TwoDProblem {
            sheets: vec![
                Sheet2D {
                    name: "s0".to_string(),
                    width: 25,
                    height: 21,
                    cost: 1.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
                Sheet2D {
                    name: "s1".to_string(),
                    width: 9,
                    height: 11,
                    cost: 2.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
                Sheet2D {
                    name: "s2".to_string(),
                    width: 23,
                    height: 15,
                    cost: 2.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
            ],
            demands: vec![
                RectDemand2D {
                    name: "d0".to_string(),
                    width: 12,
                    height: 9,
                    quantity: 2,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "d1".to_string(),
                    width: 13,
                    height: 20,
                    quantity: 2,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "d2".to_string(),
                    width: 20,
                    height: 11,
                    quantity: 1,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "d3".to_string(),
                    width: 12,
                    height: 9,
                    quantity: 2,
                    can_rotate: false,
                },
            ],
        };
        let maxrects = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRects,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("maxrects");
        let bssf = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRectsBestShortSideFit,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("bssf");
        let contact = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRectsContactPoint,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("contact");
        let skyline = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::Skyline,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("skyline");
        let skyline_min_waste = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::SkylineMinWaste,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("skyline_min_waste");
        let multistart = solve_2d(
            multistart_problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MultiStart,
                seed: Some(11),
                ..TwoDOptions::default()
            },
        )
        .expect("multistart");
        let auto =
            solve_2d(multistart_problem, TwoDOptions { seed: Some(11), ..TwoDOptions::default() })
                .expect("auto");

        assert!(multistart.is_better_than(&maxrects));
        assert!(multistart.is_better_than(&bssf));
        assert!(multistart.is_better_than(&contact));
        assert!(multistart.is_better_than(&skyline));
        assert!(multistart.is_better_than(&skyline_min_waste));
        assert_eq!(auto.sheet_count, multistart.sheet_count);
        assert_eq!(auto.total_waste_area, multistart.total_waste_area);
    }

    #[test]
    fn auto_finds_a_four_sheet_cover_by_reordering_tied_parts() {
        // 93 units of material cannot fit on three 5x5 sheets.
        let p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 5,
                height: 5,
                cost: 1.,
                quantity: None,
                edge_kerf_relief: false,
                kerf: 0,
            }],
            demands: [(3, 2, 6, false), (2, 3, 6, false), (2, 2, 3, false), (1, 3, 3, true)]
                .into_iter()
                .enumerate()
                .map(|(i, (width, height, quantity, can_rotate))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity,
                    can_rotate,
                })
                .collect(),
        };
        let opts = TwoDOptions { seed: Some(7), multistart_runs: 8, ..Default::default() };
        let s = solve_auto_unrestricted_fast(&p, &opts, lower_bound_2d(&p).expect("bound"))
            .expect("packing");
        assert_eq!(s.sheet_count, 4);
        assert!(s.unplaced.is_empty());
        bounded_search::validate_solution(&p, &s).expect("replay");
        // With only a trivial bound the rotation sweep still runs after
        // multistart. It must retain the better reordered incumbent.
        let weak = solve_auto_unrestricted_fast(&p, &opts, 1).expect("weak bound");
        assert_eq!(weak.sheet_count, 4);
        assert!(weak.unplaced.is_empty());
        bounded_search::validate_solution(&p, &weak).expect("retained incumbent");
    }

    #[test]
    fn fast_portfolios_conserve_source_rows_across_rotation_and_inventory_limits() {
        use rand::{Rng, SeedableRng, rngs::SmallRng};
        let mut rng = SmallRng::seed_from_u64(0x504c_5957);
        for case in 0..48 {
            let quantity = match case % 4 {
                0 => Some(1),
                1 => Some(3),
                _ => None,
            };
            let p = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "stock".into(),
                    width: 81,
                    height: 60,
                    kerf: case % 3,
                    edge_kerf_relief: false,
                    quantity,
                    cost: 1.,
                }],
                demands: (0..9)
                    .map(|i| RectDemand2D {
                        name: i.to_string(),
                        width: if case >= 24 {
                            10 + 10 * (rng.next_u32() % 4)
                        } else {
                            10 + (rng.next_u32() % 24)
                        },
                        height: if case >= 24 {
                            10 + 10 * (rng.next_u32() % 4)
                        } else {
                            8 + (rng.next_u32() % 25)
                        },
                        quantity: if case == 47 { 29 } else { 2 + i % 3 },
                        can_rotate: case % 5 != 0 && i % 4 != 0,
                    })
                    .collect(),
            };
            let lower = lower_bound_2d(&p).expect("bound");
            for guillotine_required in [false, true] {
                let options = TwoDOptions {
                    guillotine_required,
                    seed: Some(u64::from(case)),
                    ..Default::default()
                };
                let s = if guillotine_required {
                    solve_auto_guillotine_fast(&p, &options, lower)
                } else {
                    solve_auto_unrestricted_fast(&p, &options, lower)
                }
                .expect("fast layout");
                bounded_search::validate_solution(&p, &s).expect("valid assignment");
                assert!(s.sheet_count <= quantity.unwrap_or(usize::MAX));
                assert!(!s.unplaced.is_empty() || s.sheet_count >= lower);
                if guillotine_required {
                    geometry::assert_slicing(&s);
                }
            }
        }
    }

    #[test]
    fn public_dispatch_exposes_shelf_strategies() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 8,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 6,
                    height: 4,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 8,
                    height: 3,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "C".to_string(),
                    width: 2,
                    height: 3,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };

        let ffdh = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::FirstFitDecreasingHeight,
                ..TwoDOptions::default()
            },
        )
        .expect("ffdh");
        let bfdh = solve_2d(
            problem,
            TwoDOptions {
                algorithm: TwoDAlgorithm::BestFitDecreasingHeight,
                ..TwoDOptions::default()
            },
        )
        .expect("bfdh");

        assert_eq!(ffdh.algorithm, "first_fit_decreasing_height");
        assert_eq!(bfdh.algorithm, "best_fit_decreasing_height");
        assert_eq!(
            ffdh.layouts[0]
                .placements
                .iter()
                .find(|placement| placement.name == "C")
                .map(|placement| placement.y),
            Some(0),
        );
        assert_eq!(
            bfdh.layouts[0]
                .placements
                .iter()
                .find(|placement| placement.name == "C")
                .map(|placement| placement.y),
            Some(4),
        );
    }

    #[test]
    fn public_dispatch_exposes_new_strategy_variants() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 6,
                    height: 4,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 4,
                    height: 6,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };

        let nfdh = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::NextFitDecreasingHeight,
                ..TwoDOptions::default()
            },
        )
        .expect("nfdh");
        let bssf = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRectsBestShortSideFit,
                ..TwoDOptions::default()
            },
        )
        .expect("bssf");
        let blsf = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRectsBestLongSideFit,
                ..TwoDOptions::default()
            },
        )
        .expect("blsf");
        let bottom_left = solve_2d(
            problem.clone(),
            TwoDOptions { algorithm: TwoDAlgorithm::MaxRectsBottomLeft, ..TwoDOptions::default() },
        )
        .expect("bottom_left");
        let contact = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::MaxRectsContactPoint,
                ..TwoDOptions::default()
            },
        )
        .expect("contact");
        let skyline_min_waste = solve_2d(
            problem.clone(),
            TwoDOptions { algorithm: TwoDAlgorithm::SkylineMinWaste, ..TwoDOptions::default() },
        )
        .expect("skyline_min_waste");
        let guillotine_bssf = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::GuillotineBestShortSideFit,
                ..TwoDOptions::default()
            },
        )
        .expect("guillotine_bssf");
        let guillotine_slas = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::GuillotineShorterLeftoverAxis,
                ..TwoDOptions::default()
            },
        )
        .expect("guillotine_slas");
        let guillotine_llas = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::GuillotineLongerLeftoverAxis,
                ..TwoDOptions::default()
            },
        )
        .expect("guillotine_llas");
        let guillotine_min_area = solve_2d(
            problem.clone(),
            TwoDOptions {
                algorithm: TwoDAlgorithm::GuillotineMinAreaSplit,
                ..TwoDOptions::default()
            },
        )
        .expect("guillotine_min_area");
        let guillotine_max_area = solve_2d(
            problem,
            TwoDOptions {
                algorithm: TwoDAlgorithm::GuillotineMaxAreaSplit,
                ..TwoDOptions::default()
            },
        )
        .expect("guillotine_max_area");

        assert_eq!(nfdh.algorithm, "next_fit_decreasing_height");
        assert_eq!(bssf.algorithm, "max_rects_best_short_side_fit");
        assert_eq!(blsf.algorithm, "max_rects_best_long_side_fit");
        assert_eq!(bottom_left.algorithm, "max_rects_bottom_left");
        assert_eq!(contact.algorithm, "max_rects_contact_point");
        assert_eq!(skyline_min_waste.algorithm, "skyline_min_waste");
        assert_eq!(guillotine_bssf.algorithm, "guillotine_best_short_side_fit");
        assert_eq!(guillotine_slas.algorithm, "guillotine_shorter_leftover_axis");
        assert_eq!(guillotine_llas.algorithm, "guillotine_longer_leftover_axis");
        assert_eq!(guillotine_min_area.algorithm, "guillotine_min_area_split");
        assert_eq!(guillotine_max_area.algorithm, "guillotine_max_area_split");
    }

    /// Regression test: `TwoDAlgorithm::MultiStart` must dispatch to the
    /// standalone multistart solver, not to `solve_auto`. Earlier code
    /// collapsed the match arm into `MultiStart | Auto => solve_auto(...)`,
    /// which silently promoted `MultiStart` into a full meta-search.
    #[test]
    fn multistart_variant_dispatches_to_multistart_solver() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "A".to_string(),
                width: 4,
                height: 4,
                quantity: 4,
                can_rotate: true,
            }],
        };

        let multistart = solve_2d(
            problem,
            TwoDOptions {
                algorithm: TwoDAlgorithm::MultiStart,
                seed: Some(1),
                ..TwoDOptions::default()
            },
        )
        .expect("multistart");

        assert_eq!(multistart.algorithm, "multi_start");
        assert_eq!(multistart.metrics.iterations, 1);
        assert!(multistart.metrics.notes.iter().any(|s| s.contains("no geometric ties")));
    }

    #[test]
    fn place_into_sheet_packs_items_with_each_algorithm() {
        use super::model::ItemInstance2D;
        use super::place_into_sheet;

        let items = vec![
            ItemInstance2D {
                fixed_rotation: None,
                name: "a".into(),
                width: 4,
                height: 4,
                can_rotate: false,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "b".into(),
                width: 4,
                height: 4,
                can_rotate: false,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "c".into(),
                width: 4,
                height: 4,
                can_rotate: false,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "d".into(),
                width: 4,
                height: 4,
                can_rotate: false,
            },
        ];
        let options = TwoDOptions::default();

        for algorithm in [
            TwoDAlgorithm::MaxRects,
            TwoDAlgorithm::MaxRectsBestShortSideFit,
            TwoDAlgorithm::MaxRectsBottomLeft,
            TwoDAlgorithm::Skyline,
            TwoDAlgorithm::SkylineMinWaste,
            TwoDAlgorithm::Guillotine,
            TwoDAlgorithm::FirstFitDecreasingHeight,
            TwoDAlgorithm::BestFitDecreasingHeight,
            TwoDAlgorithm::Auto,
        ] {
            let (placements, leftover) =
                place_into_sheet(&items, 10, 10, algorithm, &options).expect("place");
            assert_eq!(placements.len() + leftover.len(), 4, "{:?}", algorithm);
            assert!(placements.len() >= 2, "{:?} should fit at least two", algorithm);
            for placement in &placements {
                assert!(placement.x + placement.width <= 10);
                assert!(placement.y + placement.height <= 10);
            }
        }
    }

    #[test]
    fn placeholder_like_names_are_valid_user_labels() {
        let item = ItemInstance2D {
            fixed_rotation: None,
            name: "__item_1__".into(),
            width: 4,
            height: 3,
            can_rotate: false,
        };
        let other = ItemInstance2D { name: "__item_0__".into(), ..item.clone() };
        let (placed, leftover) = place_into_sheet(
            &[item, other],
            4,
            3,
            TwoDAlgorithm::MaxRects,
            &TwoDOptions::default(),
        )
        .expect("labels are unrestricted");
        assert_eq!(placed[0].name, "__item_1__");
        assert_eq!(leftover[0].name, "__item_0__");
    }

    #[test]
    fn place_into_sheet_returns_unplaced_when_oversized() {
        use super::model::ItemInstance2D;
        use super::place_into_sheet;

        let items = vec![ItemInstance2D {
            fixed_rotation: None,
            name: "huge".into(),
            width: 20,
            height: 20,
            can_rotate: false,
        }];
        let (placements, leftover) =
            place_into_sheet(&items, 10, 10, TwoDAlgorithm::MaxRects, &TwoDOptions::default())
                .expect("place");
        assert!(placements.is_empty());
        assert_eq!(leftover.len(), 1);
        let options = TwoDOptions::default();
        let (placements, leftover) =
            place_into_sheet(&[], 3, 5, TwoDAlgorithm::MaxRects, &options).expect("empty input");
        assert!(placements.is_empty() && leftover.is_empty());
        for (width, height, can_rotate, expected) in
            [(5, 3, true, true), (5, 3, false, false), (2, 6, true, false), (6, 2, true, false)]
        {
            let item = ItemInstance2D {
                fixed_rotation: None,
                name: "original identity".into(),
                width,
                height,
                can_rotate,
            };
            let (placements, leftover) = place_into_sheet(
                std::slice::from_ref(&item),
                3,
                5,
                TwoDAlgorithm::MaxRects,
                &options,
            )
            .expect("partial placement preserves infeasible items");
            assert_eq!(placements.len(), usize::from(expected));
            assert_eq!(leftover.len(), usize::from(!expected));
            if expected {
                assert_eq!(placements[0].name, item.name);
                assert_eq!((placements[0].width, placements[0].height), (3, 5));
                assert!(placements[0].rotated);
            } else {
                assert_eq!((leftover[0].width, leftover[0].height), (width, height));
                assert_eq!(leftover[0].name, item.name);
                assert_eq!(leftover[0].can_rotate, can_rotate);
            }
        }
    }

    #[test]
    fn repeated_guillotine_order_keeps_fast_ensemble_offcuts_at_the_bound() {
        // 18 pieces (> 16) enter `is_fast_single_stock` on a dense 2-sheet
        // repeated order (spare = 1,171 <= 1,250 = capacity / 8) where both
        // `contour::retry_candidate` and `solve_auto_guillotine_fast` reach
        // 2 sheets, but the fast ensemble leaves a strictly larger drop.
        let p = fixed_order(
            100,
            100,
            &[(46, 35, 2), (45, 31, 2), (31, 32, 2), (30, 32, 4), (23, 32, 6), (22, 32, 2)],
        );
        assert!(is_fast_single_stock(&p));
        let opts = TwoDOptions {
            guillotine_required: true,
            min_usable_side: 4,
            seed: Some(17),
            ..Default::default()
        };
        let auto = solve_2d(p.clone(), opts.clone()).expect("auto");
        let fast = solve_auto_guillotine_fast(&p, &opts, 2).expect("fast");
        let retry = contour::retry_candidate(&p, &opts, 2).expect("dense repeated retry succeeds");
        assert_eq!(auto.sheet_count, 2);
        assert_eq!(fast.sheet_count, 2);
        assert_eq!(retry.sheet_count, 2);
        let drop_sum =
            |s: &TwoDSolution| s.layouts.iter().map(|l| l.largest_usable_drop_area).sum::<u64>();
        assert!(drop_sum(&auto) >= drop_sum(&fast));
        assert!(
            drop_sum(&auto) > drop_sum(&retry),
            "auto drop {} should strictly beat premature contour retry drop {}",
            drop_sum(&auto),
            drop_sum(&retry)
        );

        // With inventory capped at the lower bound, a partial ensemble still
        // hands off to the repeated contour template to complete both sheets.
        let mut pinwheel = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 5,
                height: 5,
                kerf: 0,
                cost: 1.0,
                quantity: Some(2),
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "arm".into(),
                    width: 3,
                    height: 2,
                    quantity: 8,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "core".into(),
                    width: 1,
                    height: 1,
                    quantity: 2,
                    can_rotate: false,
                },
            ],
        };
        let completed = solve_2d(pinwheel.clone(), TwoDOptions::default()).expect("2 pinwheels");
        assert!(completed.unplaced.is_empty() && completed.sheet_count == 2);
        pinwheel.sheets[0].quantity = Some(1);
        let partial = solve_2d(pinwheel, TwoDOptions::default()).expect("partial");
        assert!(!partial.unplaced.is_empty());
    }
}
