//! 2D cut sequencing: guillotine cut trees for single-blade machines,
//! tool paths for CNC routers.
//!
//! See `docs/two-d/README.md` for legacy sequencing and
//! `docs/two-d/saw-planner.md` for workpiece-aware physical schedules.

use serde::{Deserialize, Serialize};

use crate::cut_plan::{CutPlanError, Result};

use super::model::{Placement2D, Rect, SheetLayout2D, TwoDSolution, union_area};

/// Preset cost model for a 2D cutting operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum CutPlanPreset2D {
    /// Table saw. Guillotine-compatible layouts only. Costs: cut 1.0,
    /// rotate 2.0, fence_reset 0.5.
    #[default]
    TableSaw,
    /// Panel saw. Guillotine-compatible layouts only. Costs: cut 1.0,
    /// rotate 5.0 (rotating a panel is expensive), fence_reset 0.3.
    PanelSaw,
    /// CNC router. Accepts both guillotine and non-guillotine layouts.
    /// Costs: cut 1.0, tool_up_down 0.2, travel 0.01 per unit.
    CncRouter,
}

/// Resolved cost values after applying the preset and user overrides.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct EffectiveCosts2D {
    /// Cost of a single cut step.
    pub cut_cost: f64,
    /// Cost of rotating the workpiece (table/panel saw only).
    pub rotate_cost: f64,
    /// Cost of moving the fence to a new position (table/panel saw only).
    pub fence_reset_cost: f64,
    /// Cost of a tool-up or tool-down transition (CNC only).
    pub tool_up_down_cost: f64,
    /// Cost per unit of tool travel (CNC only).
    pub travel_cost: f64,
}

/// Options controlling how `plan_cuts` scores a 2D plan.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize, Default)]
pub struct CutPlanOptions2D {
    /// Cost preset. Defaults to [`CutPlanPreset2D::TableSaw`].
    #[serde(default)]
    pub preset: CutPlanPreset2D,
    /// Override the preset's `cut_cost`.
    #[serde(default)]
    pub cut_cost: Option<f64>,
    /// Override the preset's `rotate_cost` (no effect on CNC router).
    #[serde(default)]
    pub rotate_cost: Option<f64>,
    /// Override the preset's `fence_reset_cost` (no effect on CNC router).
    #[serde(default)]
    pub fence_reset_cost: Option<f64>,
    /// Override the preset's `tool_up_down_cost` (CNC only).
    #[serde(default)]
    pub tool_up_down_cost: Option<f64>,
    /// Override the preset's `travel_cost` (CNC only).
    #[serde(default)]
    pub travel_cost: Option<f64>,
}

/// Axis along which a cut is made.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CutAxis {
    /// Vertical cut: the blade runs along the Y axis, separating regions by X.
    Vertical,
    /// Horizontal cut: the blade runs along the X axis, separating regions by Y.
    Horizontal,
}

/// A single step in a 2D cut plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CutStep2D {
    /// Make a cut along `axis` at `position`. For a vertical cut,
    /// `position` is the x-coordinate; for horizontal, the y-coordinate.
    Cut {
        /// Direction the cut runs.
        axis: CutAxis,
        /// Coordinate where the cut is placed.
        position: u32,
    },
    /// Cut a finite line segment from one coordinate to another (CNC router only).
    LineCut {
        /// Starting x-coordinate.
        from_x: u32,
        /// Starting y-coordinate.
        from_y: u32,
        /// Destination x-coordinate.
        to_x: u32,
        /// Destination y-coordinate.
        to_y: u32,
    },
    /// Rotate the workpiece 90° (table / panel saw only).
    Rotate,
    /// Reset the fence to a new position (table / panel saw only).
    FenceReset {
        /// New fence setting.
        new_position: u32,
    },
    /// Lift the tool off the workpiece (CNC router only).
    ToolUp,
    /// Lower the tool onto the workpiece (CNC router only).
    ToolDown,
    /// Travel to a new coordinate with the tool up (CNC router only).
    /// The start of the travel is the previous step's endpoint.
    Travel {
        /// Destination x-coordinate.
        to_x: u32,
        /// Destination y-coordinate.
        to_y: u32,
    },
}

/// Cut plan for a single sheet.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SheetCutPlan2D {
    /// Name of the sheet type consumed by this layout.
    pub sheet_name: String,
    /// Index of the originating `SheetLayout2D` in `solution.layouts`.
    pub sheet_index_in_solution: usize,
    /// Sum of step costs on this sheet.
    pub total_cost: f64,
    /// Number of cut steps emitted.
    pub num_cuts: usize,
    /// Number of rotation steps emitted.
    pub num_rotations: usize,
    /// Number of fence-reset steps emitted.
    pub num_fence_resets: usize,
    /// Number of tool-up steps emitted (tool-down count equals tool-up).
    pub num_tool_ups: usize,
    /// Total distance traveled with the tool up.
    pub travel_distance: u64,
    /// Ordered steps.
    pub steps: Vec<CutStep2D>,
}

/// Cut plan for an entire 2D solution.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CutPlanSolution2D {
    /// Preset used to score this plan.
    pub preset: CutPlanPreset2D,
    /// Resolved cost values.
    pub effective_costs: EffectiveCosts2D,
    /// Per-sheet plans, in `solution.layouts` order.
    pub sheet_plans: Vec<SheetCutPlan2D>,
    /// Sum of per-sheet costs.
    pub total_cost: f64,
}

/// Generate a cut plan for a finished 2D solution.
///
/// # Errors
///
/// Returns [`CutPlanError::InvalidOptions`] if any cost override is
/// negative, NaN, or infinite, the aggregate cost overflows, or a placement
/// overlaps another part, has invalid dimensions, or exceeds every
/// possible edge allowance for the sheet. Returns
/// [`CutPlanError::NonGuillotineNotCuttable`] if the preset requires a
/// single-blade machine (table saw or panel saw) and any sheet layout
/// is not guillotine-compatible.
pub fn plan_cuts(solution: &TwoDSolution, options: &CutPlanOptions2D) -> Result<CutPlanSolution2D> {
    let effective_costs = resolve_costs(options)?;

    let mut sheet_plans = Vec::with_capacity(solution.layouts.len());
    let mut total_cost = 0.0_f64;

    for (index, layout) in solution.layouts.iter().enumerate() {
        let plan = plan_sheet(index, layout, options.preset, &effective_costs)?;
        total_cost += plan.total_cost;
        if !total_cost.is_finite() {
            return Err(CutPlanError::InvalidOptions("total cut cost exceeds f64::MAX".into()));
        }
        sheet_plans.push(plan);
    }

    Ok(CutPlanSolution2D { preset: options.preset, effective_costs, sheet_plans, total_cost })
}

fn plan_sheet(
    index: usize,
    layout: &SheetLayout2D,
    preset: CutPlanPreset2D,
    costs: &EffectiveCosts2D,
) -> Result<SheetCutPlan2D> {
    // Serialized layouts can bypass the solver. Validate endpoints before
    // either planner does coordinate arithmetic. Legacy edge relief can
    // extend the region but cannot increase an individual part's dimensions.
    if layout.width == 0 || layout.height == 0 {
        return Err(CutPlanError::InvalidOptions(format!("empty sheet {index}")));
    }
    let mut region_w = layout.width;
    let mut region_h = layout.height;
    for p in &layout.placements {
        let invalid = || {
            CutPlanError::InvalidOptions(format!(
                "invalid placement dimensions or endpoint on sheet {index} for `{}`",
                p.name
            ))
        };
        if p.width == 0 || p.height == 0 || p.width > layout.width || p.height > layout.height {
            return Err(invalid());
        }
        region_w = region_w.max(p.x.checked_add(p.width).ok_or_else(invalid)?);
        region_h = region_h.max(p.y.checked_add(p.height).ok_or_else(invalid)?);
    }

    // A legacy layout omits kerf. Any overhang sets a minimum possible
    // kerf, which must fit the sheet and separate every pair of parts.
    let gap = (region_w - layout.width).max(region_h - layout.height);
    if u64::from(gap) * 2 >= u64::from(layout.width.min(layout.height))
        || region_w.checked_add(gap).is_none()
        || region_h.checked_add(gap).is_none()
    {
        return Err(CutPlanError::InvalidOptions(format!(
            "impossible edge relief on sheet {index}"
        )));
    }
    if layout.placements.len() > 1 {
        let footprints: Vec<_> = layout
            .placements
            .iter()
            .map(|p| Rect {
                x: p.x,
                y: p.y,
                width: p.width.saturating_add(gap),
                height: p.height.saturating_add(gap),
            })
            .collect();
        let total: u128 = footprints.iter().map(|r| u128::from(r.area())).sum();
        if u128::from(union_area(&footprints)) != total {
            return Err(CutPlanError::InvalidOptions(format!(
                "overlapping parts or missing kerf on sheet {index}"
            )));
        }
    }

    if preset == CutPlanPreset2D::CncRouter {
        return Ok(emit_router_plan(index, layout, costs));
    }

    let tree = reconstruct_cut_tree(&layout.placements, 0, 0, region_w, region_h);
    match tree {
        Some(tree) => {
            let mut steps = Vec::new();
            let mut counters = Counters::default();
            emit_guillotine_steps(&tree, &mut steps, &mut counters);
            let total_cost = (counters.cuts as f64) * costs.cut_cost
                + (counters.rotations as f64) * costs.rotate_cost
                + (counters.fence_resets as f64) * costs.fence_reset_cost;
            Ok(SheetCutPlan2D {
                sheet_name: layout.sheet_name.clone(),
                sheet_index_in_solution: index,
                total_cost,
                num_cuts: counters.cuts,
                num_rotations: counters.rotations,
                num_fence_resets: counters.fence_resets,
                num_tool_ups: 0,
                travel_distance: 0,
                steps,
            })
        }
        None => {
            Err(CutPlanError::NonGuillotineNotCuttable { sheet_name: layout.sheet_name.clone() })
        }
    }
}

// ---------------------------------------------------------------------------
// Cut-tree reconstruction
// ---------------------------------------------------------------------------

/// Nodes in preorder. An explicit work stack keeps both construction and
/// destruction safe for long strips, where every cut removes one piece.
#[derive(Debug)]
enum CutTreeNode {
    Leaf,
    Split { axis: CutAxis, position: u32 },
}

/// Test slicing on the full, kerf-padded footprints before the solver
/// removes their trailing margins to emit physical part dimensions.
pub(super) fn is_slicing(placements: &[Placement2D], width: u32, height: u32) -> bool {
    reconstruct_cut_tree(placements, 0, 0, width, height).is_some()
}

/// Partition borrowed placements in place. Only disjoint child slices stay
/// live, so scratch space is O(n). Each region takes O(k log k) worst case
/// for k parts. A row of n strips needs one sort and O(n) split work.
fn reconstruct_cut_tree(
    placements: &[Placement2D],
    region_x: u32,
    region_y: u32,
    region_width: u32,
    region_height: u32,
) -> Option<Vec<CutTreeNode>> {
    let mut parts: Vec<_> = placements.iter().collect();
    let region = Rect { x: region_x, y: region_y, width: region_width, height: region_height };
    let mut pending = vec![(region, parts.as_mut_slice(), None)];
    let mut nodes = Vec::new();
    while let Some((region, inside, sorted)) = pending.pop() {
        if inside.is_empty()
            || (inside.len() == 1
                && inside[0].width == region.width
                && inside[0].height == region.height)
        {
            nodes.push(CutTreeNode::Leaf);
            continue;
        }
        let (axis, position, pivot) = first_cut(inside, region, CutAxis::Vertical, sorted)
            .or_else(|| first_cut(inside, region, CutAxis::Horizontal, Some(CutAxis::Vertical)))?;
        let (mut first, mut second) = (region, region);
        match axis {
            CutAxis::Vertical => {
                first.width = position - region.x;
                second.x = position;
                second.width -= first.width;
            }
            CutAxis::Horizontal => {
                first.height = position - region.y;
                second.y = position;
                second.height -= first.height;
            }
        }
        let (left, right) = inside.split_at_mut(pivot);
        nodes.push(CutTreeNode::Split { axis, position });
        pending.push((second, right, Some(axis)));
        pending.push((first, left, Some(axis)));
    }
    Some(nodes)
}

/// Find the earliest clear cut. Every edge strictly inside the first
/// connected run of overlapping projections crosses at least one part.
/// Touching endpoints are separable. A leading waste strip comes first.
fn first_cut(
    parts: &mut [&Placement2D],
    region: Rect,
    axis: CutAxis,
    sorted: Option<CutAxis>,
) -> Option<(CutAxis, u32, usize)> {
    let (start, length) = match axis {
        CutAxis::Vertical => (region.x, region.width),
        CutAxis::Horizontal => (region.y, region.height),
    };
    let span = |p: &Placement2D| match axis {
        CutAxis::Vertical => (p.x, p.width),
        CutAxis::Horizontal => (p.y, p.height),
    };
    if sorted != Some(axis) {
        parts.sort_unstable_by_key(|p| span(p).0);
    }
    let (low, extent) = span(parts.first()?);
    if low > start {
        return Some((axis, low, 0));
    }
    let mut edge = low.saturating_add(extent);
    let mut pivot = 1;
    for part in &parts[1..] {
        let (low, extent) = span(part);
        if low >= edge {
            break;
        }
        edge = edge.max(low.saturating_add(extent));
        pivot += 1;
    }
    (edge < start.saturating_add(length)).then_some((axis, edge, pivot))
}

// ---------------------------------------------------------------------------
// Step emission
// ---------------------------------------------------------------------------

/// Running counters for steps and cost components.
#[derive(Debug, Default)]
struct Counters {
    /// Number of `Cut` steps emitted.
    cuts: usize,
    /// Number of `Rotate` steps emitted.
    rotations: usize,
    /// Number of `FenceReset` steps emitted.
    fence_resets: usize,
}

/// Depth-first traversal of a cut tree, emitting `CutStep2D` values.
///
/// Emits `Rotate` before a cut whose axis differs from the previous emitted
/// cut.  Emits `FenceReset` before a cut whose position differs from the
/// previous emitted cut **on the same axis** (a `Rotate` resets fence
/// tracking, so no `FenceReset` is emitted immediately after a `Rotate`).
fn emit_guillotine_steps(
    nodes: &[CutTreeNode],
    steps: &mut Vec<CutStep2D>,
    counters: &mut Counters,
) {
    let mut previous = None;
    for node in nodes {
        let CutTreeNode::Split { axis, position } = *node else { continue };
        if let Some((last_axis, last_position)) = previous {
            if last_axis != axis {
                steps.push(CutStep2D::Rotate);
                counters.rotations += 1;
            } else if last_position != position {
                steps.push(CutStep2D::FenceReset { new_position: position });
                counters.fence_resets += 1;
            }
        }
        steps.push(CutStep2D::Cut { axis, position });
        counters.cuts += 1;
        previous = Some((axis, position));
    }
}

// ---------------------------------------------------------------------------
// CNC router path
// ---------------------------------------------------------------------------

/// Build a per-placement outline tool-path for a CNC router.
///
/// Visits placements in nearest-neighbor order from (0, 0).  For each
/// placement emits `ToolDown`, four `LineCut` steps tracing the rectangle
/// outline, and `ToolUp`.  A `Travel` step is emitted (with `ToolUp`
/// before it) whenever the router must move between placements.
fn emit_router_plan(
    index: usize,
    layout: &SheetLayout2D,
    costs: &EffectiveCosts2D,
) -> SheetCutPlan2D {
    let mut steps = Vec::new();
    let mut num_cuts = 0_usize;
    let mut num_tool_ups = 0_usize;
    let mut travel_distance = 0_u64;

    let visit_order = nearest_neighbor_order(&layout.placements, 0, 0);

    let mut current_x = 0_u32;
    let mut current_y = 0_u32;
    let mut tool_down = false;

    for &idx in &visit_order {
        let p = &layout.placements[idx];

        // Move to the placement's top-left corner if not already there.
        if current_x != p.x || current_y != p.y {
            if tool_down {
                steps.push(CutStep2D::ToolUp);
                num_tool_ups += 1;
                tool_down = false;
            }
            travel_distance =
                travel_distance.saturating_add(manhattan(current_x, current_y, p.x, p.y));
            steps.push(CutStep2D::Travel { to_x: p.x, to_y: p.y });
        }

        if !tool_down {
            steps.push(CutStep2D::ToolDown);
            tool_down = true;
        }

        // Trace the four finite edges of the rectangle. The tool ends back
        // at (p.x, p.y) after the full outline.
        let right = p.x.saturating_add(p.width);
        let bottom = p.y.saturating_add(p.height);

        steps.push(CutStep2D::LineCut { from_x: p.x, from_y: p.y, to_x: right, to_y: p.y });
        num_cuts += 1;

        steps.push(CutStep2D::LineCut { from_x: right, from_y: p.y, to_x: right, to_y: bottom });
        num_cuts += 1;

        steps.push(CutStep2D::LineCut { from_x: right, from_y: bottom, to_x: p.x, to_y: bottom });
        num_cuts += 1;

        steps.push(CutStep2D::LineCut { from_x: p.x, from_y: bottom, to_x: p.x, to_y: p.y });
        num_cuts += 1;

        // Tool is now back at (p.x, p.y); record this for next iteration.
        current_x = p.x;
        current_y = p.y;
    }

    if tool_down {
        steps.push(CutStep2D::ToolUp);
        num_tool_ups += 1;
    }

    let total_cost = (num_cuts as f64) * costs.cut_cost
        + (num_tool_ups as f64) * costs.tool_up_down_cost
        + (travel_distance as f64) * costs.travel_cost;

    SheetCutPlan2D {
        sheet_name: layout.sheet_name.clone(),
        sheet_index_in_solution: index,
        total_cost,
        num_cuts,
        num_rotations: 0,
        num_fence_resets: 0,
        num_tool_ups,
        travel_distance,
        steps,
    }
}

/// Returns placement indices ordered by nearest-neighbor greedy traversal
/// starting from (`start_x`, `start_y`).
fn nearest_neighbor_order(placements: &[Placement2D], start_x: u32, start_y: u32) -> Vec<usize> {
    let mut visited = vec![false; placements.len()];
    let mut order = Vec::with_capacity(placements.len());
    let mut cx = start_x;
    let mut cy = start_y;

    for _ in 0..placements.len() {
        let mut best: Option<(usize, u64)> = None;
        for (i, p) in placements.iter().enumerate() {
            if visited[i] {
                continue;
            }
            let d = manhattan(cx, cy, p.x, p.y);
            if best.is_none_or(|(_, bd)| d < bd) {
                best = Some((i, d));
            }
        }
        if let Some((i, _)) = best {
            visited[i] = true;
            order.push(i);
            cx = placements[i].x;
            cy = placements[i].y;
        }
    }

    order
}

/// Manhattan distance between two integer coordinates, widened to `u64`.
fn manhattan(ax: u32, ay: u32, bx: u32, by: u32) -> u64 {
    u64::from(ax.abs_diff(bx)) + u64::from(ay.abs_diff(by))
}

fn resolve_costs(options: &CutPlanOptions2D) -> Result<EffectiveCosts2D> {
    let (cut, rotate, fence, tool_up_down, travel) = match options.preset {
        CutPlanPreset2D::TableSaw => (1.0, 2.0, 0.5, 0.0, 0.0),
        CutPlanPreset2D::PanelSaw => (1.0, 5.0, 0.3, 0.0, 0.0),
        CutPlanPreset2D::CncRouter => (1.0, 0.0, 0.0, 0.2, 0.01),
    };

    let cut_cost = validate_cost("cut_cost", options.cut_cost.unwrap_or(cut))?;
    let rotate_cost = validate_cost("rotate_cost", options.rotate_cost.unwrap_or(rotate))?;
    let fence_reset_cost =
        validate_cost("fence_reset_cost", options.fence_reset_cost.unwrap_or(fence))?;
    let tool_up_down_cost =
        validate_cost("tool_up_down_cost", options.tool_up_down_cost.unwrap_or(tool_up_down))?;
    let travel_cost = validate_cost("travel_cost", options.travel_cost.unwrap_or(travel))?;

    Ok(EffectiveCosts2D { cut_cost, rotate_cost, fence_reset_cost, tool_up_down_cost, travel_cost })
}

fn validate_cost(name: &str, value: f64) -> Result<f64> {
    if !value.is_finite() || value < 0.0 {
        return Err(CutPlanError::InvalidOptions(format!(
            "{name} must be a non-negative finite number, got {value}"
        )));
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::two_d::{
        Placement2D, RectDemand2D, Sheet2D, SolverMetrics2D, TwoDAlgorithm, TwoDOptions,
        TwoDProblem, TwoDSolution, solve_2d,
    };

    #[test]
    fn default_options_use_table_saw_preset() {
        let options = CutPlanOptions2D::default();
        assert_eq!(options.preset, CutPlanPreset2D::TableSaw);
    }

    #[test]
    fn table_saw_preset_defaults() {
        let options = CutPlanOptions2D::default();
        let costs = resolve_costs(&options).expect("valid defaults");
        assert_eq!(costs.cut_cost, 1.0);
        assert_eq!(costs.rotate_cost, 2.0);
        assert_eq!(costs.fence_reset_cost, 0.5);
        assert_eq!(costs.tool_up_down_cost, 0.0);
        assert_eq!(costs.travel_cost, 0.0);
    }

    #[test]
    fn panel_saw_preset_defaults() {
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::PanelSaw, ..CutPlanOptions2D::default() };
        let costs = resolve_costs(&options).expect("valid defaults");
        assert_eq!(costs.rotate_cost, 5.0);
        assert_eq!(costs.fence_reset_cost, 0.3);
    }

    #[test]
    fn cnc_router_preset_defaults() {
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::CncRouter, ..CutPlanOptions2D::default() };
        let costs = resolve_costs(&options).expect("valid defaults");
        assert_eq!(costs.tool_up_down_cost, 0.2);
        assert_eq!(costs.travel_cost, 0.01);
        assert_eq!(costs.rotate_cost, 0.0);
        assert_eq!(costs.fence_reset_cost, 0.0);
    }

    #[test]
    fn override_wins_over_preset_default() {
        let options = CutPlanOptions2D {
            preset: CutPlanPreset2D::TableSaw,
            cut_cost: Some(2.5),
            rotate_cost: None,
            fence_reset_cost: Some(0.9),
            tool_up_down_cost: None,
            travel_cost: None,
        };
        let costs = resolve_costs(&options).expect("valid overrides");
        assert_eq!(costs.cut_cost, 2.5);
        assert_eq!(costs.rotate_cost, 2.0); // preset default
        assert_eq!(costs.fence_reset_cost, 0.9);
    }

    #[test]
    fn negative_cost_rejected() {
        let options = CutPlanOptions2D {
            preset: CutPlanPreset2D::TableSaw,
            cut_cost: Some(-1.0),
            ..CutPlanOptions2D::default()
        };
        let result = resolve_costs(&options);
        assert!(matches!(result, Err(CutPlanError::InvalidOptions(_))));
    }

    #[test]
    fn nan_cost_rejected() {
        let options = CutPlanOptions2D {
            preset: CutPlanPreset2D::TableSaw,
            rotate_cost: Some(f64::NAN),
            ..CutPlanOptions2D::default()
        };
        let result = resolve_costs(&options);
        assert!(matches!(result, Err(CutPlanError::InvalidOptions(_))));
    }

    #[test]
    fn infinite_cost_rejected() {
        let options = CutPlanOptions2D {
            preset: CutPlanPreset2D::TableSaw,
            travel_cost: Some(f64::INFINITY),
            ..CutPlanOptions2D::default()
        };
        let result = resolve_costs(&options);
        assert!(matches!(result, Err(CutPlanError::InvalidOptions(_))));
    }

    // -----------------------------------------------------------------------
    // Task 4 tests
    // -----------------------------------------------------------------------

    #[test]
    fn legacy_plans_reject_overflow_before_emitting_steps() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "part".into(),
                width: 4,
                height: 4,
                quantity: 1,
                can_rotate: false,
            }],
        };
        let mut solution = solve_2d(
            problem,
            TwoDOptions { algorithm: TwoDAlgorithm::MaxRects, ..Default::default() },
        )
        .expect("valid placement");
        let expensive = CutPlanOptions2D { cut_cost: Some(f64::MAX), ..Default::default() };
        assert!(matches!(plan_cuts(&solution, &expensive), Err(CutPlanError::InvalidOptions(_))));
        let part = solution.layouts[0].placements[0].clone();
        for preset in [CutPlanPreset2D::TableSaw, CutPlanPreset2D::CncRouter] {
            let options = CutPlanOptions2D { preset, ..Default::default() };
            for x in [u32::MAX, 999] {
                solution.layouts[0].placements[0].x = x;
                assert!(matches!(
                    plan_cuts(&solution, &options),
                    Err(CutPlanError::InvalidOptions(_))
                ));
            }
            solution.layouts[0].placements = vec![part.clone(), part.clone()];
            assert!(matches!(plan_cuts(&solution, &options), Err(CutPlanError::InvalidOptions(_))));
            solution.layouts[0].placements.truncate(1);
        }
    }

    #[test]
    fn long_strip_uses_bounded_call_stack_and_preserves_cut_order() {
        let parts = (0..16_384)
            .rev()
            .map(|x| Placement2D {
                x,
                y: 0,
                width: 1,
                height: 1,
                name: String::new(),
                rotated: false,
            })
            .collect::<Vec<_>>();
        let tree = reconstruct_cut_tree(&parts, 0, 0, 16_384, 1).expect("strip");
        let mut steps = Vec::new();
        let mut counters = Counters::default();
        emit_guillotine_steps(&tree, &mut steps, &mut counters);
        assert_eq!(counters.cuts, 16_383);
        assert_eq!(counters.fence_resets, 16_382);
        assert_eq!(counters.rotations, 0);
        let cuts = steps.into_iter().filter_map(|step| match step {
            CutStep2D::Cut { axis: CutAxis::Vertical, position } => Some(position),
            _ => None,
        });
        assert!(cuts.eq(1..16_384));
    }

    #[test]
    fn single_placement_full_sheet_needs_no_cuts() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "p".to_string(),
                width: 10,
                height: 10,
                quantity: 1,
                can_rotate: false,
            }],
        };
        let solution = solve_2d(problem, TwoDOptions::default()).expect("solve");
        let plan = plan_cuts(&solution, &CutPlanOptions2D::default()).expect("plan");
        assert_eq!(plan.sheet_plans.len(), 1);
        assert!(plan.sheet_plans[0].steps.is_empty());
        assert_eq!(plan.sheet_plans[0].total_cost, 0.0);
    }

    #[test]
    fn two_side_by_side_placements_yield_one_vertical_cut() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".to_string(),
                width: 10,
                height: 5,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "p".to_string(),
                width: 5,
                height: 5,
                quantity: 2,
                can_rotate: false,
            }],
        };
        let solution = solve_2d(
            problem,
            TwoDOptions { algorithm: TwoDAlgorithm::Guillotine, ..Default::default() },
        )
        .expect("solve");
        let plan = plan_cuts(&solution, &CutPlanOptions2D::default()).expect("plan");
        let sheet_plan = &plan.sheet_plans[0];
        assert_eq!(sheet_plan.num_cuts, 1);
        assert_eq!(sheet_plan.num_rotations, 0);
        match &sheet_plan.steps[0] {
            CutStep2D::Cut { axis: CutAxis::Vertical, position } => {
                assert_eq!(*position, 5);
            }
            other => panic!("expected vertical cut at 5, got {other:?}"),
        }
    }

    #[test]
    fn table_saw_rejects_non_guillotine_layout() {
        let sheets = vec![Sheet2D {
            name: "s".to_string(),
            width: 10,
            height: 10,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }];
        // Classic pinwheel: four placements arranged so no full-width or
        // full-height cut can avoid crossing a placement.
        let pinwheel_placements = vec![
            Placement2D { name: "a".to_string(), x: 0, y: 0, width: 6, height: 4, rotated: false },
            Placement2D { name: "b".to_string(), x: 6, y: 0, width: 4, height: 6, rotated: false },
            Placement2D { name: "c".to_string(), x: 4, y: 6, width: 6, height: 4, rotated: false },
            Placement2D { name: "d".to_string(), x: 0, y: 4, width: 4, height: 6, rotated: false },
        ];
        let pinwheel = TwoDSolution::from_layouts(
            "hand_built_pinwheel",
            false,
            &sheets,
            vec![(0, pinwheel_placements)],
            Vec::new(),
            SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
            0,
        )
        .expect("fixture totals must fit");
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::TableSaw, ..CutPlanOptions2D::default() };
        let result = plan_cuts(&pinwheel, &options);
        assert!(
            matches!(
                result,
                Err(CutPlanError::NonGuillotineNotCuttable { ref sheet_name }) if sheet_name == "s"
            ),
            "expected NonGuillotineNotCuttable, got {result:?}",
        );
    }

    // -----------------------------------------------------------------------
    // Task 5 tests
    // -----------------------------------------------------------------------

    #[test]
    fn cnc_router_handles_non_guillotine_layout() {
        let sheets = vec![Sheet2D {
            name: "s".to_string(),
            width: 10,
            height: 10,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }];
        // Classic pinwheel: four placements that cannot be guillotine-cut.
        let placements = vec![
            Placement2D { name: "a".to_string(), x: 0, y: 0, width: 6, height: 4, rotated: false },
            Placement2D { name: "b".to_string(), x: 6, y: 0, width: 4, height: 6, rotated: false },
            Placement2D { name: "c".to_string(), x: 4, y: 6, width: 6, height: 4, rotated: false },
            Placement2D { name: "d".to_string(), x: 0, y: 4, width: 4, height: 6, rotated: false },
        ];
        let solution = TwoDSolution::from_layouts(
            "hand_built_pinwheel",
            false,
            &sheets,
            vec![(0, placements)],
            Vec::new(),
            SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
            0,
        )
        .expect("fixture totals must fit");
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::CncRouter, ..CutPlanOptions2D::default() };
        let plan = plan_cuts(&solution, &options).expect("CNC router should handle non-guillotine");
        let sheet_plan = &plan.sheet_plans[0];
        assert_eq!(sheet_plan.num_cuts, 16, "4 placements × 4 edges each");
        assert!(sheet_plan.num_tool_ups > 0);
        assert!(sheet_plan.travel_distance > 0);
    }

    #[test]
    fn cnc_router_on_guillotine_layout_also_uses_router_path() {
        // Two side-by-side 5×5 placements: a guillotine-compatible layout.
        // With CncRouter preset the router path must be used (not guillotine),
        // so we expect 8 cuts (2 placements × 4 edges) and at least 1 tool-up.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".to_string(),
                width: 10,
                height: 5,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "p".to_string(),
                width: 5,
                height: 5,
                quantity: 2,
                can_rotate: false,
            }],
        };
        let solution = solve_2d(
            problem,
            TwoDOptions { algorithm: TwoDAlgorithm::Guillotine, ..Default::default() },
        )
        .expect("solve");
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::CncRouter, ..CutPlanOptions2D::default() };
        let plan = plan_cuts(&solution, &options).expect("plan");
        let sheet_plan = &plan.sheet_plans[0];
        assert_eq!(sheet_plan.num_cuts, 8, "2 placements × 4 edges each");
        assert!(sheet_plan.num_tool_ups > 0);
    }

    #[test]
    fn cut_plan_reconstructs_layout_with_edge_kerf_relief_overrun() {
        use crate::two_d::model::SheetLayout2D;

        // Hand-built layout where part B trails at x=25..49 — 1 unit past
        // the layout's declared width of 48.
        let layout = SheetLayout2D {
            sheet_name: "s".into(),
            width: 48,
            height: 10,
            cost: 1.0,
            placements: vec![
                Placement2D { name: "a".into(), x: 0, y: 0, width: 24, height: 10, rotated: false },
                Placement2D {
                    name: "b".into(),
                    x: 25,
                    y: 0,
                    width: 24,
                    height: 10,
                    rotated: false,
                },
            ],
            used_area: 470,
            waste_area: 10,
            kerf_area: 10,
            largest_usable_drop_area: 0,
            sum_sq_usable_drop_areas: 0,
        };
        let solution = TwoDSolution {
            algorithm: "test".into(),
            guillotine: true,
            sheet_count: 1,
            total_waste_area: 10,
            total_kerf_area: 10,
            total_cost: 1.0,
            max_usable_drop_area: 0,
            total_sum_sq_usable_drop_areas: 0,
            layouts: vec![layout],
            unplaced: Vec::new(),
            metrics: SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
        };

        let opts =
            CutPlanOptions2D { preset: CutPlanPreset2D::TableSaw, ..CutPlanOptions2D::default() };
        let plan = plan_cuts(&solution, &opts).expect("cut plan should reconstruct");
        assert_eq!(plan.sheet_plans.len(), 1);
        assert!(
            plan.sheet_plans[0].num_cuts >= 1,
            "two-piece layout must produce at least one cut"
        );
    }

    #[test]
    fn guillotine_cut_tree_never_crosses_a_placement_in_its_region() {
        // Blade-safety invariant (per-region): at every split in the
        // reconstructed cut tree, every placement inside that split's
        // region lies entirely on one side of the cut. Walk the tree and
        // verify the predicate directly; this guards against a future
        // refactor that accidentally weakens `reconstruct_cut_tree`.
        fn check(
            nodes: &mut std::slice::Iter<'_, CutTreeNode>,
            placements: &[&Placement2D],
            region: (u32, u32, u32, u32),
        ) {
            let (rx, ry, rw, rh) = region;
            let inside: Vec<&&Placement2D> = placements
                .iter()
                .filter(|p| {
                    p.x >= rx && p.y >= ry && p.x + p.width <= rx + rw && p.y + p.height <= ry + rh
                })
                .collect();
            if let CutTreeNode::Split { axis, position } = nodes.next().expect("node in preorder") {
                for p in &inside {
                    match axis {
                        CutAxis::Vertical => assert!(
                            p.x + p.width <= *position || p.x >= *position,
                            "vertical cut at x={position} strictly inside placement \
                             {name} (x={x}..{r}) in region {region:?}",
                            name = p.name,
                            x = p.x,
                            r = p.x + p.width,
                        ),
                        CutAxis::Horizontal => assert!(
                            p.y + p.height <= *position || p.y >= *position,
                            "horizontal cut at y={position} strictly inside placement \
                             {name} (y={y}..{b}) in region {region:?}",
                            name = p.name,
                            y = p.y,
                            b = p.y + p.height,
                        ),
                    }
                }
                match axis {
                    CutAxis::Vertical => {
                        check(nodes, placements, (rx, ry, *position - rx, rh));
                        check(nodes, placements, (*position, ry, rx + rw - *position, rh));
                    }
                    CutAxis::Horizontal => {
                        check(nodes, placements, (rx, ry, rw, *position - ry));
                        check(nodes, placements, (rx, *position, rw, ry + rh - *position));
                    }
                }
            }
        }

        let problems = [
            TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "s".into(),
                    width: 96,
                    height: 48,
                    cost: 1.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                }],
                demands: vec![
                    RectDemand2D {
                        name: "a".into(),
                        width: 24,
                        height: 18,
                        quantity: 4,
                        can_rotate: true,
                    },
                    RectDemand2D {
                        name: "b".into(),
                        width: 12,
                        height: 12,
                        quantity: 6,
                        can_rotate: true,
                    },
                ],
            },
            TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "s".into(),
                    width: 60,
                    height: 40,
                    cost: 1.0,
                    quantity: None,
                    kerf: 2,
                    edge_kerf_relief: false,
                }],
                demands: vec![
                    RectDemand2D {
                        name: "p".into(),
                        width: 10,
                        height: 10,
                        quantity: 8,
                        can_rotate: false,
                    },
                    RectDemand2D {
                        name: "q".into(),
                        width: 15,
                        height: 8,
                        quantity: 4,
                        can_rotate: true,
                    },
                ],
            },
        ];

        for problem in problems {
            let solution = solve_2d(
                problem,
                TwoDOptions { algorithm: TwoDAlgorithm::Guillotine, ..Default::default() },
            )
            .expect("solve");
            for layout in &solution.layouts {
                let region_w = layout
                    .placements
                    .iter()
                    .map(|p| p.x + p.width)
                    .max()
                    .unwrap_or(0)
                    .max(layout.width);
                let region_h = layout
                    .placements
                    .iter()
                    .map(|p| p.y + p.height)
                    .max()
                    .unwrap_or(0)
                    .max(layout.height);
                let tree = reconstruct_cut_tree(&layout.placements, 0, 0, region_w, region_h)
                    .expect("guillotine solver should produce reconstructable tree");
                let placements: Vec<&Placement2D> = layout.placements.iter().collect();
                let mut nodes = tree.iter();
                check(&mut nodes, &placements, (0, 0, region_w, region_h));
                assert!(nodes.next().is_none());
            }
        }
    }

    #[test]
    fn cnc_router_outline_line_cuts_are_contiguous() {
        use crate::two_d::model::SheetLayout2D;

        // Single placement at (10, 20) with width=5 and height=3. The CNC
        // path must expose the four finite rectangle edges in order.
        let layout = SheetLayout2D {
            sheet_name: "s".into(),
            width: 50,
            height: 50,
            cost: 1.0,
            placements: vec![Placement2D {
                name: "a".into(),
                x: 10,
                y: 20,
                width: 5,
                height: 3,
                rotated: false,
            }],
            used_area: 15,
            waste_area: 50 * 50 - 15,
            kerf_area: 0,
            largest_usable_drop_area: 0,
            sum_sq_usable_drop_areas: 0,
        };
        let solution = TwoDSolution {
            algorithm: "test".into(),
            guillotine: false,
            sheet_count: 1,
            total_waste_area: 50 * 50 - 15,
            total_kerf_area: 0,
            total_cost: 1.0,
            max_usable_drop_area: 0,
            total_sum_sq_usable_drop_areas: 0,
            layouts: vec![layout],
            unplaced: Vec::new(),
            metrics: SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
        };
        let options =
            CutPlanOptions2D { preset: CutPlanPreset2D::CncRouter, ..CutPlanOptions2D::default() };
        let plan = plan_cuts(&solution, &options).expect("plan");
        let sheet_plan = &plan.sheet_plans[0];

        let line_cuts: Vec<&CutStep2D> = sheet_plan
            .steps
            .iter()
            .filter(|step| matches!(step, CutStep2D::LineCut { .. }))
            .collect();
        assert_eq!(line_cuts.len(), 4, "one placement -> 4 outline cuts");

        let expected = [
            (10_u32, 20_u32, 15_u32, 20_u32),
            (15_u32, 20_u32, 15_u32, 23_u32),
            (15_u32, 23_u32, 10_u32, 23_u32),
            (10_u32, 23_u32, 10_u32, 20_u32),
        ];
        for (i, (expected_from_x, expected_from_y, expected_to_x, expected_to_y)) in
            expected.iter().enumerate()
        {
            match line_cuts[i] {
                CutStep2D::LineCut { from_x, from_y, to_x, to_y } => {
                    assert_eq!(
                        (*from_x, *from_y, *to_x, *to_y),
                        (*expected_from_x, *expected_from_y, *expected_to_x, *expected_to_y,)
                    );
                }
                other => panic!("expected LineCut step at index {i}, got {other:?}"),
            }
        }
    }
}
