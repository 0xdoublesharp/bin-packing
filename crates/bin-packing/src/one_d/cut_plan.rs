//! 1D cut sequencing: ordered cut list per bar, fence-reset-aware cost.

use std::collections::HashMap;

use serde::{Deserialize, Serialize};

use crate::axis::end_with_gap_at_most;
use crate::cut_plan::{CutPlanError, Result};

use super::model::{OneDProblem, OneDSolution, Stock1D, StockLayout1D};

/// Preset cost model for a 1D cutting operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum CutPlanPreset1D {
    /// Chop saw / miter saw with a sliding stop block.
    #[default]
    ChopSaw,
}

/// Resolved cost values after applying the preset and user overrides.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct EffectiveCosts1D {
    /// Cost of a single cut.
    pub cut_cost: f64,
    /// Cost of moving the fence / stop block to a new position.
    pub fence_reset_cost: f64,
}

/// Options controlling how `plan_cuts` scores a 1D plan.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize, Default)]
pub struct CutPlanOptions1D {
    /// Cost preset. Defaults to [`CutPlanPreset1D::ChopSaw`].
    #[serde(default)]
    pub preset: CutPlanPreset1D,
    /// Override the preset's `cut_cost`.
    #[serde(default)]
    pub cut_cost: Option<f64>,
    /// Override the preset's `fence_reset_cost`.
    #[serde(default)]
    pub fence_reset_cost: Option<f64>,
}

/// A single step in a 1D cut plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CutStep1D {
    /// Make a cut at `position` units from the start of the bar,
    /// producing a piece named `piece_name`.
    Cut {
        /// Absolute position of the cut in the bar's coordinate system
        /// (not the cut length — the distance from the bar origin where
        /// the blade enters).
        position: u32,
        /// Name of the piece the cut produces.
        piece_name: String,
    },
    /// Reset the fence / stop block to `new_position` so the next cut
    /// produces a piece of that length.
    FenceReset {
        /// New fence setting (length of the next piece).
        new_position: u32,
    },
}

/// Cut plan for a single bar.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BarCutPlan1D {
    /// Name of the stock type consumed by this bar.
    pub stock_name: String,
    /// Index of the originating `StockLayout1D` in `solution.layouts`.
    pub bar_index_in_solution: usize,
    /// Sum of step costs on this bar.
    pub total_cost: f64,
    /// Number of cut steps emitted.
    pub num_cuts: usize,
    /// Number of fence-reset steps emitted.
    pub num_fence_resets: usize,
    /// Ordered steps.
    pub steps: Vec<CutStep1D>,
}

/// Cut plan for an entire 1D solution.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CutPlanSolution1D {
    /// Preset used to score this plan.
    pub preset: CutPlanPreset1D,
    /// Resolved cost values.
    pub effective_costs: EffectiveCosts1D,
    /// Per-bar plans, in `solution.layouts` order.
    pub bar_plans: Vec<BarCutPlan1D>,
    /// Sum of per-bar costs.
    pub total_cost: f64,
}

/// Generate a cut plan for a finished 1D solution.
///
/// The `problem` is required (in addition to the `solution`) because cut
/// positions include cumulative kerf, and kerf is authoritative in the
/// problem's stock definitions rather than in the solution's derived metrics.
///
/// # Errors
///
/// Returns [`CutPlanError::InvalidOptions`] if the supplied layouts disagree
/// with the problem's stock, kerf, trim, inventory, or demands, or if costs
/// are negative or nonfinite.
pub fn plan_cuts(
    problem: &OneDProblem,
    solution: &OneDSolution,
    options: &CutPlanOptions1D,
) -> Result<CutPlanSolution1D> {
    let effective_costs = resolve_costs(options)?;
    problem.validate().map_err(|error| CutPlanError::InvalidOptions(error.to_string()))?;
    if solution.stock_count != solution.layouts.len() {
        return Err(CutPlanError::InvalidOptions("stock count disagrees with layouts".into()));
    }
    validate_assignments(problem, solution)?;
    let mut stocks: HashMap<_, _> =
        problem.stock.iter().map(|stock| (stock.name.as_str(), (stock, 0usize))).collect();

    let mut bar_plans = Vec::with_capacity(solution.layouts.len());
    let mut total_cost = 0.0_f64;

    for (bar_index, layout) in solution.layouts.iter().enumerate() {
        let (stock, used) = stocks.get_mut(layout.stock_name.as_str()).ok_or_else(|| {
            CutPlanError::InvalidOptions(format!(
                "solution layout references stock `{}` which is not defined in the problem",
                layout.stock_name
            ))
        })?;
        if stock.available.is_some_and(|limit| *used >= limit) {
            return Err(CutPlanError::InvalidOptions(format!(
                "bar {bar_index} exceeds available stock `{}`",
                stock.name
            )));
        }
        *used += 1;
        let plan = plan_bar(bar_index, layout, stock, &effective_costs)?;
        total_cost += plan.total_cost;
        if !total_cost.is_finite() {
            return Err(CutPlanError::InvalidOptions("cut-plan cost exceeds finite range".into()));
        }
        bar_plans.push(plan);
    }

    Ok(CutPlanSolution1D { preset: options.preset, effective_costs, bar_plans, total_cost })
}

// Match the cut multiset in O(rows + copies) without expanding source demand.
// Repeated labels with different lengths remain distinct.
fn validate_assignments(problem: &OneDProblem, solution: &OneDSolution) -> Result<()> {
    // An empty plan is also used to obtain the resolved preset costs.
    if solution.layouts.is_empty() && solution.unplaced.is_empty() {
        return Ok(());
    }
    let mut remaining = HashMap::new();
    for demand in &problem.demands {
        // Problem validation bounds the total quantity across all rows.
        *remaining.entry((demand.name.as_str(), demand.length)).or_insert(0usize) +=
            demand.quantity;
    }
    for cut in solution.layouts.iter().flat_map(|layout| &layout.cuts).chain(&solution.unplaced) {
        let count = remaining
            .get_mut(&(cut.name.as_str(), cut.length))
            .filter(|count| **count > 0)
            .ok_or_else(|| {
                CutPlanError::InvalidOptions(format!(
                    "unexpected or excess cut `{}` of length {}",
                    cut.name, cut.length
                ))
            })?;
        *count -= 1;
    }
    if remaining.values().any(|&count| count != 0) {
        return Err(CutPlanError::InvalidOptions("solution omits required cuts".into()));
    }
    Ok(())
}

fn resolve_costs(options: &CutPlanOptions1D) -> Result<EffectiveCosts1D> {
    let (default_cut, default_reset) = match options.preset {
        CutPlanPreset1D::ChopSaw => (1.0_f64, 0.3_f64),
    };

    let cut_cost = validate_cost("cut_cost", options.cut_cost.unwrap_or(default_cut))?;
    let fence_reset_cost =
        validate_cost("fence_reset_cost", options.fence_reset_cost.unwrap_or(default_reset))?;

    Ok(EffectiveCosts1D { cut_cost, fence_reset_cost })
}

fn validate_cost(name: &str, value: f64) -> Result<f64> {
    if !value.is_finite() || value < 0.0 {
        return Err(CutPlanError::InvalidOptions(format!(
            "{name} must be a non-negative finite number, got {value}"
        )));
    }
    Ok(value)
}

fn plan_bar(
    bar_index: usize,
    layout: &StockLayout1D,
    stock: &Stock1D,
    costs: &EffectiveCosts1D,
) -> Result<BarCutPlan1D> {
    let invalid = || {
        CutPlanError::InvalidOptions(format!(
            "bar {bar_index} disagrees with stock `{}` length, trim, or kerf",
            stock.name
        ))
    };
    if layout.stock_length != stock.length || layout.cuts.is_empty() {
        return Err(invalid());
    }
    let capacity = stock.usable_length();
    let mut steps = Vec::with_capacity(layout.cuts.len().saturating_add(1));
    let mut num_cuts = 0_usize;
    let mut num_fence_resets = 0_usize;
    let mut last_reset: Option<u32> = None;
    let mut cursor = 0_u32;

    for (index, cut) in layout.cuts.iter().enumerate() {
        let gap = if index == 0 { 0 } else { stock.kerf };
        if !end_with_gap_at_most(cursor, cut.length, gap, capacity) {
            return Err(invalid());
        }
        cursor = cursor.saturating_add(gap).saturating_add(cut.length);
        if index + 1 == layout.cuts.len() && cursor == capacity {
            break;
        }

        if last_reset != Some(cut.length) {
            steps.push(CutStep1D::FenceReset { new_position: cut.length });
            num_fence_resets += 1;
            last_reset = Some(cut.length);
        }
        steps.push(CutStep1D::Cut { position: cursor, piece_name: cut.name.clone() });
        num_cuts += 1;
    }
    if layout.used_length != cursor
        || layout.remaining_length != capacity.saturating_sub(cursor)
        || layout.waste != layout.remaining_length
    {
        return Err(invalid());
    }

    let total_cost =
        (num_cuts as f64) * costs.cut_cost + (num_fence_resets as f64) * costs.fence_reset_cost;

    Ok(BarCutPlan1D {
        stock_name: layout.stock_name.clone(),
        bar_index_in_solution: bar_index,
        total_cost,
        num_cuts,
        num_fence_resets,
        steps,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::one_d::{
        CutDemand1D, OneDOptions, OneDProblem, OneDSolution, SolverMetrics1D, Stock1D,
    };

    fn empty_problem() -> OneDProblem {
        OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 100,
                kerf: 2,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "cut".to_string(), length: 10, quantity: 1 }],
        }
    }

    fn empty_solution() -> OneDSolution {
        OneDSolution {
            algorithm: "test".to_string(),
            exact: false,
            lower_bound: None,
            stock_count: 0,
            total_waste: 0,
            total_cost: 0.0,
            layouts: Vec::new(),
            stock_requirements: Vec::new(),
            unplaced: Vec::new(),
            metrics: SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: Vec::new(),
            },
        }
    }

    #[test]
    fn chop_saw_preset_yields_1_cut_cost_and_point_three_fence_reset() {
        let options = CutPlanOptions1D::default();
        let plan = plan_cuts(&empty_problem(), &empty_solution(), &options)
            .expect("empty solution should plan cleanly");
        assert_eq!(plan.preset, CutPlanPreset1D::ChopSaw);
        assert_eq!(plan.effective_costs.cut_cost, 1.0);
        assert_eq!(plan.effective_costs.fence_reset_cost, 0.3);
        assert!(plan.bar_plans.is_empty());
        assert_eq!(plan.total_cost, 0.0);
    }

    #[test]
    fn invalid_override_is_rejected() {
        let options = CutPlanOptions1D {
            preset: CutPlanPreset1D::ChopSaw,
            cut_cost: Some(-1.0),
            fence_reset_cost: None,
        };
        let result = plan_cuts(&empty_problem(), &empty_solution(), &options);
        assert!(matches!(result, Err(CutPlanError::InvalidOptions(_))));
    }

    #[test]
    fn kerf_is_included_in_cut_positions() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 100,
                kerf: 2,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "rail".to_string(), length: 30, quantity: 3 }],
        };
        let solution =
            crate::one_d::solve_1d(problem.clone(), OneDOptions::default()).expect("solve");
        let plan = plan_cuts(&problem, &solution, &CutPlanOptions1D::default()).expect("plan");

        assert_eq!(plan.bar_plans.len(), 1);
        let bar = &plan.bar_plans[0];
        assert_eq!(bar.num_cuts, 3);
        // Three identical cuts: 1 fence reset (before the first), not 3.
        assert_eq!(bar.num_fence_resets, 1);

        let positions: Vec<u32> = bar
            .steps
            .iter()
            .filter_map(|step| match step {
                CutStep1D::Cut { position, .. } => Some(*position),
                _ => None,
            })
            .collect();
        assert_eq!(positions, vec![30, 62, 94]);
    }

    #[test]
    fn exact_fill_skips_terminal_factory_edge_cut() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 100,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "half".to_string(), length: 50, quantity: 2 }],
        };
        let solution =
            crate::one_d::solve_1d(problem.clone(), OneDOptions::default()).expect("solve");
        let plan = plan_cuts(&problem, &solution, &CutPlanOptions1D::default()).expect("plan");

        assert_eq!(plan.bar_plans.len(), 1);
        let bar = &plan.bar_plans[0];
        assert_eq!(bar.num_cuts, 1);
        assert_eq!(bar.num_fence_resets, 1);

        let positions: Vec<u32> = bar
            .steps
            .iter()
            .filter_map(|step| match step {
                CutStep1D::Cut { position, .. } => Some(*position),
                _ => None,
            })
            .collect();
        assert_eq!(positions, vec![50]);
    }

    #[test]
    fn stale_stock_or_layout_cannot_change_or_hide_a_cut() {
        let mut problem = empty_problem();
        problem.demands[0].quantity = 2;
        let solution = crate::one_d::solve_1d(problem.clone(), OneDOptions::default())
            .expect("two cuts on one bar");
        let reject = |problem: &OneDProblem, solution: &OneDSolution| {
            assert!(matches!(
                plan_cuts(problem, solution, &CutPlanOptions1D::default()),
                Err(CutPlanError::InvalidOptions(_))
            ));
        };
        let mut changed = problem.clone();
        changed.stock[0].kerf = 3;
        reject(&changed, &solution);
        changed.stock[0].kerf = 90;
        reject(&changed, &solution);
        changed.stock[0] = problem.stock[0].clone();
        changed.stock[0].trim = 1;
        reject(&changed, &solution);
        changed.stock[0].trim = 0;
        changed.stock[0].available = Some(0);
        reject(&changed, &solution);
        let mut forged = solution.clone();
        forged.layouts[0].remaining_length = 0;
        forged.layouts[0].waste = 0;
        reject(&problem, &forged);
        let mut forged = solution.clone();
        forged.layouts[0].cuts[0].length = u32::MAX;
        reject(&problem, &forged);
        let mut forged = solution.clone();
        forged.layouts[0].stock_length = 99;
        reject(&problem, &forged);
    }

    #[test]
    fn limited_stock_and_repeated_labels_preserve_each_required_length() {
        let mut problem = empty_problem();
        problem.stock[0].available = Some(1);
        problem.stock[0].trim = 78;
        problem.demands.push(problem.demands[0].clone());
        problem.demands.push(CutDemand1D { name: "cut".into(), length: 1, quantity: 1 });
        let mut solution =
            crate::one_d::solve_1d(problem.clone(), OneDOptions::default()).expect("limited stock");
        let plan = plan_cuts(&problem, &solution, &CutPlanOptions1D::default())
            .expect("partial packing with two 10-unit cuts and a 2-unit kerf");
        assert_eq!(plan.bar_plans[0].num_cuts, 1);
        assert_eq!(solution.unplaced.len(), 1);
        solution.unplaced[0].length = 10;
        assert!(matches!(
            plan_cuts(&problem, &solution, &CutPlanOptions1D::default()),
            Err(CutPlanError::InvalidOptions(_))
        ));
    }

    #[test]
    fn finite_prices_cannot_overflow_the_plan_total() {
        let mut problem = empty_problem();
        problem.demands[0].length = 60;
        problem.demands[0].quantity = 2;
        let solution = crate::one_d::solve_1d(problem.clone(), OneDOptions::default())
            .expect("one cut per bar");
        let options = CutPlanOptions1D { cut_cost: Some(f64::MAX), ..Default::default() };
        assert!(matches!(
            plan_cuts(&problem, &solution, &options),
            Err(CutPlanError::InvalidOptions(_))
        ));
    }

    #[test]
    fn solution_referencing_unknown_stock_is_rejected() {
        // Problem defines stock "bar" but the solution layout references
        // "ghost". Silently defaulting kerf to 0 would produce incorrect
        // cut positions without any error.
        let problem = empty_problem();
        let solution = OneDSolution {
            algorithm: "test".to_string(),
            exact: false,
            lower_bound: None,
            stock_count: 1,
            total_waste: 0,
            total_cost: 0.0,
            layouts: vec![crate::one_d::StockLayout1D {
                stock_name: "ghost".to_string(),
                stock_length: 100,
                used_length: 10,
                remaining_length: 90,
                waste: 90,
                cost: 1.0,
                cuts: vec![crate::one_d::CutAssignment1D { name: "cut".to_string(), length: 10 }],
            }],
            stock_requirements: Vec::new(),
            unplaced: Vec::new(),
            metrics: SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: Vec::new(),
            },
        };
        let result = plan_cuts(&problem, &solution, &CutPlanOptions1D::default());
        assert!(matches!(result, Err(CutPlanError::InvalidOptions(msg)) if msg.contains("ghost")));
    }
}
