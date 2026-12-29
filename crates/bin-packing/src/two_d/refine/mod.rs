//! Opt-in bounded refinement of small rectangular packing jobs.
mod check;
mod model;
mod search;
use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution, solve_2d};
use crate::axis::gcd;
use crate::{BinPackingError, Result};
pub use model::{RefinedSolution2D, RefinementReport2D, RefinementSkipReason2D, TwoDRefineOptions};

impl RefinementReport2D {
    fn finish(mut self, solution: TwoDSolution) -> RefinedSolution2D {
        self.minimum_sheet_count_proven =
            self.sheet_count_lower_bound == Some(solution.sheet_count);
        RefinedSolution2D { solution, refinement: self }
    }
}

// Validate source indices and the entire layout before building any sheets.
// A failed readback leaves the baseline intact. Accounting errors propagate.
fn materialize_candidate(
    problem: &TwoDProblem,
    placements: Vec<search::IndexedPlacement>,
    target: usize,
    metrics: SolverMetrics2D,
    min_usable_side: u32,
) -> Result<Option<TwoDSolution>> {
    if !check::check_candidate(problem, &placements, target) {
        return Ok(None);
    }
    let mut layouts = vec![Vec::new(); target];
    for placement in placements {
        layouts[placement.sheet_index].push(Placement2D {
            name: problem.demands[placement.demand_index].name.clone(),
            x: placement.x,
            y: placement.y,
            width: placement.width,
            height: placement.height,
            rotated: placement.rotated,
        });
    }
    TwoDSolution::from_layouts(
        "bounded_grid_refinement",
        false,
        &problem.sheets,
        layouts.into_iter().filter(|p| !p.is_empty()).map(|p| (0, p)).collect(),
        Vec::new(),
        metrics,
        min_usable_side,
    )
    .map(Some)
}

/// Solve with the existing algorithm, then refine eligible small jobs on a finite
/// grid. Supports one uncapped sheet type, zero kerf and no guillotine requirement.
///
/// # Errors
/// Returns [`BinPackingError::InvalidRefinementLimit2D`] for limits above the
/// hard maxima, before calling [`solve_2d`], whose input errors are propagated.
pub fn solve_2d_grid_refined(
    problem: TwoDProblem,
    options: TwoDOptions,
    refine_options: TwoDRefineOptions,
) -> Result<RefinedSolution2D> {
    for (parameter, value, maximum) in [
        ("max_items", refine_options.max_items, 16),
        ("max_scaled_side", refine_options.max_scaled_side as usize, 32),
        ("max_attempts", refine_options.max_attempts, 200_000),
    ] {
        if value > maximum {
            return Err(BinPackingError::InvalidRefinementLimit2D { parameter, value, maximum });
        }
    }
    let solution = solve_2d(problem.clone(), options.clone())?;
    let mut refinement = RefinementReport2D {
        baseline_sheet_count: solution.sheet_count,
        attempted_placements: 0,
        sheet_count_lower_bound: None,
        minimum_sheet_count_proven: false,
        budget_exhausted: false,
        skip_reason: None,
    };
    let sheet = &problem.sheets[0];
    let item_count = problem.demands.iter().map(|d| d.quantity).sum::<usize>();
    let scale = problem.demands.iter().fold(gcd(sheet.width, sheet.height), |scale, demand| {
        gcd(gcd(scale, demand.width), demand.height)
    });
    refinement.skip_reason = if !solution.unplaced.is_empty() {
        Some(RefinementSkipReason2D::IncompleteBaseline)
    } else if problem.sheets.len() != 1 {
        Some(RefinementSkipReason2D::MultipleSheetTypes)
    } else if sheet.quantity.is_some() {
        Some(RefinementSkipReason2D::CappedInventory)
    } else if sheet.kerf != 0 {
        Some(RefinementSkipReason2D::NonzeroKerf)
    } else if options.guillotine_required {
        Some(RefinementSkipReason2D::GuillotineRequired)
    } else if item_count > refine_options.max_items {
        Some(RefinementSkipReason2D::TooManyItems)
    } else if sheet.width / scale > refine_options.max_scaled_side
        || sheet.height / scale > refine_options.max_scaled_side
    {
        Some(RefinementSkipReason2D::GridTooLarge)
    } else if refine_options.max_attempts == 0 {
        Some(RefinementSkipReason2D::ZeroBudget)
    } else {
        None
    };
    if refinement.skip_reason.is_none() {
        let area = problem
            .demands
            .iter()
            .map(|d| u64::from(d.width / scale) * u64::from(d.height / scale) * d.quantity as u64)
            .sum::<u64>();
        let stock_area = u64::from(sheet.width / scale) * u64::from(sheet.height / scale);
        let bound = area.div_ceil(stock_area) as usize;
        refinement.sheet_count_lower_bound = Some(bound);
        for target in bound..solution.sheet_count {
            match search::search(
                &problem,
                scale,
                target,
                &mut refinement.attempted_placements,
                refine_options.max_attempts,
            ) {
                search::SearchResult::Infeasible => {
                    refinement.sheet_count_lower_bound = Some(target + 1)
                }
                search::SearchResult::Exhausted => {
                    refinement.budget_exhausted = true;
                    break;
                }
                search::SearchResult::Found(placements) => {
                    return materialize_candidate(
                        &problem,
                        placements,
                        target,
                        SolverMetrics2D {
                            iterations: target - bound + 1,
                            explored_states: refinement.attempted_placements,
                            notes: Vec::new(),
                        },
                        options.min_usable_side,
                    )
                    .map(|candidate| {
                        debug_assert!(
                            candidate.is_some(),
                            "search candidate must pass independent validation"
                        );
                        // The search target is strictly below the baseline sheet count.
                        refinement.finish(candidate.unwrap_or(solution))
                    });
                }
            }
        }
    }
    Ok(refinement.finish(solution))
}
