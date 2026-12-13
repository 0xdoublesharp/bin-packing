//! Source-indexed rectangular layouts for downstream scoring.

use serde::{Deserialize, Serialize};

use super::{TwoDAlgorithm, TwoDOptions, TwoDProblem, TwoDSolution, solve_2d};
use crate::{BinPackingError, Result};

/// Solver output with source identity independent of display labels.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IndexedSolution2D {
    /// Layouts and accounting in ordinary material order.
    pub solution: TwoDSolution,
    /// Source sheet type per layout.
    pub stock_indices: Vec<usize>,
    /// Source demand row per placement, grouped by layout.
    pub demand_indices: Vec<Vec<usize>>,
    /// Zero-based copy within the demand row, in canonical placement order.
    /// Copies within one row are interchangeable. Use separate rows for
    /// geometrically identical parts that have different requirements.
    pub copy_indices: Vec<Vec<usize>>,
    /// Demand row for each unplaced entry in the solution.
    pub unplaced_indices: Vec<usize>,
}

/// Solve once with unambiguous source indices, including repeated display names.
/// The solver works with temporary row identifiers, then restores original
/// names and the ordinary stable sheet ordering before summing costs.
///
/// # Errors
/// Propagates ordinary input and solve errors. Duplicate stock labels are
/// permitted because the returned source indices distinguish them.
pub fn solve_2d_indexed(problem: &TwoDProblem, options: TwoDOptions) -> Result<IndexedSolution2D> {
    problem.validate_source(true)?;
    problem.ensure_feasible_demands()?;
    let mut indexed = problem.clone();
    for (index, stock) in indexed.sheets.iter_mut().enumerate() {
        stock.name = index.to_string();
    }
    for (index, demand) in indexed.demands.iter_mut().enumerate() {
        demand.name = index.to_string();
    }
    let mut solution = solve_2d(indexed, options)?;
    let source = |name: &str, len: usize| {
        name.parse::<usize>().ok().filter(|&i| i < len).ok_or_else(|| {
            BinPackingError::InvalidSolution { reason: "solver lost a source row".into() }
        })
    };
    let mut rows = Vec::with_capacity(solution.layouts.len());
    for mut layout in solution.layouts.drain(..) {
        let stock = source(&layout.sheet_name, problem.sheets.len())?;
        layout.sheet_name.clone_from(&problem.sheets[stock].name);
        let mut indices = Vec::with_capacity(layout.placements.len());
        for part in &mut layout.placements {
            let demand = source(&part.name, problem.demands.len())?;
            part.name.clone_from(&problem.demands[demand].name);
            indices.push(demand);
        }
        rows.push((layout, stock, indices));
    }
    rows.sort_by(|(a, _, _), (b, _, _)| {
        b.used_area.cmp(&a.used_area).then_with(|| a.sheet_name.cmp(&b.sheet_name))
    });
    let mut stock_indices = Vec::with_capacity(rows.len());
    let mut demand_indices = Vec::with_capacity(rows.len());
    let mut copy_indices = Vec::with_capacity(rows.len());
    let mut next = vec![0; problem.demands.len()];
    for (layout, stock, indices) in rows {
        solution.layouts.push(layout);
        stock_indices.push(stock);
        copy_indices.push(
            indices
                .iter()
                .map(|&d| {
                    let copy = next[d];
                    next[d] += 1;
                    copy
                })
                .collect(),
        );
        demand_indices.push(indices);
    }
    let mut unplaced_indices = Vec::with_capacity(solution.unplaced.len());
    for part in &mut solution.unplaced {
        let index = source(&part.name, problem.demands.len())?;
        part.name.clone_from(&problem.demands[index].name);
        next[index] += part.quantity;
        unplaced_indices.push(index);
    }
    if next.iter().zip(&problem.demands).any(|(&n, d)| n != d.quantity) {
        return Err(BinPackingError::InvalidSolution { reason: "source quantity mismatch".into() });
    }
    solution.total_cost = solution.layouts.iter().map(|l| l.cost).sum();
    if !solution.total_cost.is_finite() {
        return Err(BinPackingError::Unsupported("total sheet cost exceeds f64::MAX".into()));
    }
    Ok(IndexedSolution2D {
        solution,
        stock_indices,
        demand_indices,
        copy_indices,
        unplaced_indices,
    })
}

/// Limits for a shortlist of complete, distinct layouts.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct CandidateOptions2D {
    /// Maximum number of top-level solves, including the baseline, from 1 to 12.
    pub max_solves: usize,
    /// Sheet ceiling. Defaults to the requested solver's use on a complete baseline.
    pub max_sheet_count: Option<usize>,
    /// Material price ceiling. Defaults to the complete baseline's material price.
    pub max_material_cost: Option<f64>,
    /// Total waste including gaps. Defaults to the complete baseline's waste.
    pub max_waste_area: Option<u64>,
}

impl Default for CandidateOptions2D {
    fn default() -> Self {
        Self { max_solves: 8, max_sheet_count: None, max_material_cost: None, max_waste_area: None }
    }
}

/// Collect distinct, fully placed alternatives in deterministic trial order.
/// The requested solver goes first. With an incomplete baseline only explicit
/// ceilings apply. A missing seed means zero. Rank the returned layouts with
/// a caller-defined key. An empty result is not proof of infeasibility.
///
/// # Errors
/// Rejects invalid budgets or solver inputs. At most 512 pieces, 64 demand
/// rows, 32 stocks, 32 beam entries, 16 starts and 16 rotation types are
/// supported. A single solve may internally try multiple constructions.
pub fn solve_2d_candidates(
    problem: &TwoDProblem,
    mut options: TwoDOptions,
    limits: &CandidateOptions2D,
) -> Result<Vec<IndexedSolution2D>> {
    if !(1..=12).contains(&limits.max_solves)
        || limits.max_material_cost.is_some_and(|c| !c.is_finite() || c < 0.0)
    {
        return Err(BinPackingError::InvalidConstraint {
            field: "candidates".into(),
            reason: "expected 1 to 12 solves and a finite nonnegative material budget".into(),
        });
    }
    problem.validate_source(true)?;
    if problem.demands.len() > 64
        || problem.sheets.len() > 32
        || problem.demands.iter().map(|d| d.quantity).sum::<usize>() > 512
        || !(1..=32).contains(&options.beam_width)
        || !(1..=16).contains(&options.multistart_runs)
        || options.auto_rotation_search_max_types > 16
    {
        return Err(BinPackingError::Unsupported("candidate search limits exceeded".into()));
    }
    options.seed = Some(options.seed.unwrap_or(0));
    let mut max_sheets = limits.max_sheet_count;
    let mut max_cost = limits.max_material_cost;
    let mut max_waste = limits.max_waste_area;
    let mut result: Vec<IndexedSolution2D> = Vec::new();
    use TwoDAlgorithm::*;
    let baseline = options.algorithm;
    let general = [
        MaxRects,
        MaxRectsBestShortSideFit,
        MaxRectsBestLongSideFit,
        MaxRectsContactPoint,
        MaxRectsBottomLeft,
        Skyline,
        SkylineMinWaste,
        BestFitDecreasingHeight,
        MultiStart,
        RotationSearch,
    ];
    let slicing = [
        Guillotine,
        GuillotineBestShortSideFit,
        GuillotineBestLongSideFit,
        GuillotineShorterLeftoverAxis,
        GuillotineLongerLeftoverAxis,
        GuillotineMinAreaSplit,
        GuillotineMaxAreaSplit,
    ];
    let trials = general
        .into_iter()
        .filter(|_| !options.guillotine_required)
        .chain(slicing)
        .filter(|&a| a != baseline);
    for (pass, algorithm) in
        std::iter::once(baseline).chain(trials).take(limits.max_solves).enumerate()
    {
        let candidate = solve_2d_indexed(problem, TwoDOptions { algorithm, ..options.clone() })?;
        let s = &candidate.solution;
        if !s.unplaced.is_empty() || (options.guillotine_required && !s.guillotine) {
            continue;
        }
        if pass == 0 {
            max_sheets.get_or_insert(s.sheet_count);
            max_cost.get_or_insert(s.total_cost);
            max_waste.get_or_insert(s.total_waste_area);
        }
        if max_sheets.is_some_and(|n| s.sheet_count > n)
            || max_waste.is_some_and(|area| s.total_waste_area > area)
            || max_cost.is_some_and(|price| s.total_cost > price)
        {
            continue;
        }
        if !result.iter().any(|other| {
            other.stock_indices == candidate.stock_indices
                && other.demand_indices == candidate.demand_indices
                && other.solution.layouts == s.layouts
        }) {
            result.push(candidate);
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D};

    fn order() -> TwoDProblem {
        let stock = Sheet2D {
            name: "stock".into(),
            width: 10,
            height: 5,
            quantity: Some(1),
            cost: 2.5,
            kerf: 0,
            edge_kerf_relief: false,
        };
        let part = RectDemand2D {
            name: "part".into(),
            width: 5,
            height: 5,
            quantity: 2,
            can_rotate: false,
        };
        TwoDProblem { sheets: vec![stock.clone(), stock], demands: vec![part.clone(), part] }
    }

    #[test]
    fn duplicate_names_and_partial_inventory_retain_copy_identity() {
        let mut p = order();
        let c = solve_2d_indexed(&p, Default::default()).expect("indexed");
        let mut stocks = c.stock_indices.clone();
        stocks.sort_unstable();
        assert_eq!(stocks, [0, 1]);
        let mut ids = c
            .demand_indices
            .iter()
            .flatten()
            .zip(c.copy_indices.iter().flatten())
            .map(|(&d, &i)| (d, i))
            .collect::<Vec<_>>();
        ids.sort_unstable();
        assert_eq!(ids, [(0, 0), (0, 1), (1, 0), (1, 1)]);
        assert!(
            c.solution
                .layouts
                .iter()
                .all(|l| l.sheet_name == "stock" && l.placements.iter().all(|p| p.name == "part"))
        );
        p.sheets.truncate(1);
        let short = solve_2d_indexed(&p, Default::default()).expect("partial");
        assert_eq!(short.unplaced_indices.len(), 2);
        assert!(
            solve_2d_candidates(&p, Default::default(), &Default::default())
                .expect("limited")
                .is_empty()
        );
    }

    #[test]
    fn shortlist_respects_limits_and_retains_material_baseline() {
        let p = order();
        let run = |limits| solve_2d_candidates(&p, Default::default(), &limits);
        let first = run(Default::default()).expect("candidates");
        assert_eq!(first, run(Default::default()).expect("repeat"));
        assert_eq!(
            first[0],
            solve_2d_indexed(&p, TwoDOptions { seed: Some(0), ..Default::default() })
                .expect("baseline")
        );
        for limits in [
            CandidateOptions2D { max_sheet_count: Some(1), ..Default::default() },
            CandidateOptions2D { max_material_cost: Some(4.), ..Default::default() },
        ] {
            assert!(run(limits).expect("limits").is_empty());
        }
        let mut larger = p.clone();
        larger.sheets[0].width += 1;
        let limits = CandidateOptions2D { max_waste_area: Some(0), ..Default::default() };
        assert!(
            solve_2d_candidates(&larger, Default::default(), &limits)
                .expect("waste cap")
                .is_empty()
        );
        assert!(run(CandidateOptions2D { max_solves: 0, ..Default::default() }).is_err());
        assert!(
            run(CandidateOptions2D { max_material_cost: Some(f64::NAN), ..Default::default() })
                .is_err()
        );
    }
}
