//! Restricted Martello-Pisinger-Vigo branch-and-bound exact backend for 3D
//! bin packing.
//!
//! This solver can certify [`ThreeDSolution::exact`] and computes
//! [`ThreeDSolution::lower_bound`] from integer conservative-scale bounds. It is
//! restricted to a narrow class of inputs (see
//! [`solve_branch_and_bound`]): a single uncapped bin type and demands
//! limited to the identity rotation ([`RotationMask3D::XYZ`]).
//!
//! Implements the MPV (2000) three-dimensional bin-packing B&B with the
//! branching rule "at each node, place the largest unplaced item into
//! each currently open bin (guided by the Extreme-Points placement
//! engine with volume-fit-residual scoring) or open a new bin". Search
//! is depth-first, bounded by
//! [`ThreeDOptions::branch_and_bound_node_limit`] expanded nodes. If the
//! incumbent matches the conservative-scale lower bound, the search terminates
//! early with `exact = true`; otherwise it returns the best incumbent found
//! with `exact = false` and the lower bound still populated. Exhausting the
//! restricted placement search alone does not prove count optimality.

use super::common::{BinPlacements, build_solution, check_bin_count_cap, volume_u64};
use super::extreme_points::{BinState, ExtremePointsScoring, PlacementChange, try_place_into_bin};
use super::model::{
    ItemInstance3D, MAX_BIN_COUNT_3D, RotationMask3D, SolverMetrics3D, ThreeDOptions,
    ThreeDProblem, ThreeDSolution,
};
use crate::{BinPackingError, Result};

/// Solve a 3D bin packing problem with a restricted branch-and-bound exact
/// backend.
///
/// # Restrictions
///
/// Returns [`BinPackingError::Unsupported`] unless all of the following
/// hold:
///
/// * `problem.bins.len() == 1`
/// * `problem.bins[0].quantity.is_none()` (the single bin type is uncapped)
/// * every demand has `allowed_rotations == RotationMask3D::XYZ`
///
/// The error message lists the violated condition(s) via a structured
/// format so callers can match on substrings without parsing English.
///
/// # Algorithm
///
/// 1. Compute integer conservative-scale bounds, including the volume
///    bound, an item-specific scale, and up to nine floor scales per axis.
///    Each scale preserves disjoint interval-chain capacity. Products of
///    the three scales therefore bound the load of a feasible bin.
/// 2. Report the strongest transformed-volume bound as `lower_bound`.
/// 3. Use this bound to stop searching once an incumbent matches it.
/// 4. Depth-first search sorted-by-decreasing-volume item list. Each
///    node branches on "place next item into existing bin k" for every
///    open bin k plus "open a new bin for the item". Each branch uses
///    [`try_place_into_bin`] with
///    [`ExtremePointsScoring::VolumeFitResidual`] to pick the actual
///    anchor inside the selected bin.
/// 5. Track the incumbent by minimum bin count. When the incumbent
///    matches the lower bound the search short-circuits with `exact = true`.
/// 6. When `branch_and_bound_node_limit` expanded nodes is reached the
///    search stops. The incumbent or fallback still certifies optimality
///    if its count matches the bound.
///    `metrics.branch_and_bound_nodes` records the number of nodes
///    expanded.
///
/// # Errors
///
/// * [`BinPackingError::Unsupported`] for unsupported input shapes as
///   described above.
/// * Any error surfaced by [`build_solution`] (e.g. bin-count cap).
pub(super) fn solve_branch_and_bound(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    let rotated = problem.demands.iter().any(|d| d.allowed_rotations != RotationMask3D::XYZ);
    let capped = problem.bins.iter().any(|b| b.quantity.is_some());
    let single_bin_type = problem.bins.len() == 1;

    if !single_bin_type || capped || rotated {
        return Err(BinPackingError::Unsupported(format!(
            "branch_and_bound only supports a single uncapped bin type with no rotation; \
             bins.len()={}, capped={}, rotated={}",
            problem.bins.len(),
            capped,
            rotated,
        )));
    }

    // The conservative scales include the identity volume bound and the
    // all-axes greater-than-half bound, plus bounded k-slot refinements.
    solve_at_bound(problem, options, super::bounds::geometric_lower_bound(problem))
}

#[cfg(test)]
pub(super) fn floor_control(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_at_bound(problem, options, super::bounds::floor_bound(problem))
}
fn solve_at_bound(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    l2: u64,
) -> Result<ThreeDSolution> {
    if l2 > MAX_BIN_COUNT_3D as u64 {
        return Err(BinPackingError::Unsupported(format!(
            "3D bin count cap exceeded: lower bound {l2}, MAX_BIN_COUNT_3D = {MAX_BIN_COUNT_3D}"
        )));
    }

    // Expanded item list, sorted by decreasing volume to drive the
    // branch order "largest unplaced first" used by MPV.
    let mut items = problem.expanded_items();
    items.sort_by(|a, b| {
        let lhs = volume_u64(a.width, a.height, a.depth);
        let rhs = volume_u64(b.width, b.height, b.depth);
        rhs.cmp(&lhs)
    });

    // Depth-first branch-and-bound search.
    let node_limit = options.branch_and_bound_node_limit;
    let mut search = SearchContext {
        problem,
        items: &items,
        node_limit,
        nodes_expanded: 0,
        incumbent: None,
        l2,
        reached_limit: false,
    };
    search.dfs();

    let SearchContext { nodes_expanded, incumbent, reached_limit, .. } = search;

    // If no feasible incumbent was found (e.g. the node budget was
    // exhausted before *any* complete leaf), fall back to a greedy
    // sequential placement with the same branching rule so we can at
    // least return a valid solution, possibly one that matches the bound.
    let bin_placements = match incumbent {
        Some(states) => states,
        None => greedy_fallback(problem, &items)?,
    };

    // Assemble the solution via the shared builder.
    let metrics = SolverMetrics3D {
        iterations: 1,
        explored_states: nodes_expanded,
        extreme_points_generated: 0,
        branch_and_bound_nodes: nodes_expanded,
        notes: vec![format!(
            "branch_and_bound: conservative_scale_bound={l2}, nodes={nodes_expanded}, \
             limit_reached={reached_limit}"
        )],
    };

    let bin_count = bin_placements.len() as u64;

    let mut solution = build_solution(
        "branch_and_bound",
        &problem.bins,
        bin_placements,
        Vec::new(),
        metrics,
        false,
    )?;
    // Override the two fields the exact backend owns end-to-end.
    solution.exact = bin_count == l2;
    solution.lower_bound = Some(l2 as f64);
    Ok(solution)
}

// ---------------------------------------------------------------------------
// Search context
// ---------------------------------------------------------------------------

/// Shared state threaded through the depth-first branch-and-bound search.
struct SearchContext<'a> {
    problem: &'a ThreeDProblem,
    items: &'a [ItemInstance3D],
    node_limit: usize,
    nodes_expanded: usize,
    incumbent: Option<Vec<BinPlacements>>,
    l2: u64,
    reached_limit: bool,
}

impl SearchContext<'_> {
    /// Keep one live packing and a heap-backed undo log instead of recursing
    /// once per item. Each step records one bin index and at most three new
    /// anchors. Auxiliary space is linear in depth, and only improvements
    /// copy placements. Branch order remains existing bins, then a fresh bin.
    fn dfs(&mut self) {
        let mut states: Vec<BinState> = Vec::new();
        let mut path: Vec<(usize, PlacementChange)> = Vec::new();
        let mut next_bin = 0;
        let bin = &self.problem.bins[0];
        let scoring = ExtremePointsScoring::VolumeFitResidual;
        loop {
            let best_count = self.incumbent.as_ref().map_or(MAX_BIN_COUNT_3D + 1, Vec::len);
            if states.len() < best_count {
                if path.len() == self.items.len() {
                    self.incumbent = Some(
                        states
                            .iter()
                            .map(|state| (state.bin_index, state.placements.clone()))
                            .collect(),
                    );
                    if states.len() as u64 == self.l2 {
                        return;
                    }
                } else {
                    // Only entering a new non-leaf node consumes budget.
                    // Resuming siblings and recording completed leaves are free.
                    if next_bin == 0 {
                        if self.nodes_expanded >= self.node_limit {
                            self.reached_limit = true;
                            return;
                        }
                        self.nodes_expanded += 1;
                    }
                    let item = &self.items[path.len()];
                    if let Some(step) =
                        states.iter_mut().enumerate().skip(next_bin).find_map(|(i, state)| {
                            try_place_into_bin(state, bin, item, scoring).map(|change| (i, change))
                        })
                    {
                        path.push(step);
                        next_bin = 0;
                        continue;
                    }
                    if next_bin <= states.len() && states.len() + 1 < best_count {
                        let mut fresh = BinState::new(0);
                        if let Some(change) = try_place_into_bin(&mut fresh, bin, item, scoring) {
                            path.push((states.len(), change));
                            states.push(fresh);
                            next_bin = 0;
                            continue;
                        }
                    }
                }
            }
            let Some((index, change)) = path.pop() else {
                return;
            };
            states[index].undo(change);
            if states[index].placements.is_empty() {
                debug_assert_eq!(index + 1, states.len());
                states.pop();
            }
            next_bin = index + 1;
        }
    }
}

// ---------------------------------------------------------------------------
// Greedy fallback
// ---------------------------------------------------------------------------

/// Fallback construction used when the DFS exhausts its node budget
/// without producing any complete leaf. Uses the same branching rule
/// (first try existing bins, then open a new one) but evaluates only
/// the greedy branch at each step so it is guaranteed to place every
/// item in `O(items * bins)` calls to [`try_place_into_bin`].
fn greedy_fallback(
    problem: &ThreeDProblem,
    items: &[ItemInstance3D],
) -> Result<Vec<BinPlacements>> {
    let bin = &problem.bins[0];
    let mut states: Vec<BinState> = Vec::new();
    for item in items {
        let mut placed = false;
        for state in states.iter_mut() {
            if try_place_into_bin(state, bin, item, ExtremePointsScoring::VolumeFitResidual)
                .is_some()
            {
                placed = true;
                break;
            }
        }
        if placed {
            continue;
        }
        check_bin_count_cap(states.len())?;
        let mut fresh = BinState::new(0);
        if try_place_into_bin(&mut fresh, bin, item, ExtremePointsScoring::VolumeFitResidual)
            .is_some()
        {
            states.push(fresh);
            continue;
        }
        // Item cannot fit — this should have been caught by
        // `ensure_feasible_demands`. Surface as an unsupported error.
        return Err(BinPackingError::Unsupported(format!(
            "branch_and_bound greedy fallback: item `{}` cannot fit a fresh bin",
            item.name
        )));
    }
    Ok(states.into_iter().map(|state| (state.bin_index, state.placements)).collect())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, ThreeDAlgorithm};

    fn bin(name: &str, w: u32, h: u32, d: u32) -> Bin3D {
        Bin3D { name: name.into(), width: w, height: h, depth: d, cost: 1.0, quantity: None }
    }

    fn demand(name: &str, w: u32, h: u32, d: u32, quantity: usize) -> BoxDemand3D {
        BoxDemand3D {
            name: name.into(),
            width: w,
            height: h,
            depth: d,
            quantity,
            allowed_rotations: RotationMask3D::XYZ,
        }
    }

    fn default_options() -> ThreeDOptions {
        ThreeDOptions { algorithm: ThreeDAlgorithm::BranchAndBound, ..ThreeDOptions::default() }
    }

    fn assert_bound_geometry(problem: &ThreeDProblem, solution: &ThreeDSolution) {
        assert!(solution.unplaced.is_empty());
        let mut remaining: Vec<_> = problem.demands.iter().map(|d| d.quantity).collect();
        for layout in &solution.layouts {
            assert_eq!(
                (layout.width, layout.height, layout.depth),
                (problem.bins[0].width, problem.bins[0].height, problem.bins[0].depth)
            );
            for (i, p) in layout.placements.iter().enumerate() {
                let demand_index = problem
                    .demands
                    .iter()
                    .enumerate()
                    .position(|(j, d)| {
                        remaining[j] > 0
                            && p.name == d.name
                            && p.rotation == super::super::Rotation3D::Xyz
                            && (p.width, p.height, p.depth) == (d.width, d.height, d.depth)
                    })
                    .expect("a remaining fixed-orientation demand");
                remaining[demand_index] -= 1;
                assert!(
                    u64::from(p.x) + u64::from(p.width) <= u64::from(layout.width)
                        && u64::from(p.y) + u64::from(p.height) <= u64::from(layout.height)
                        && u64::from(p.z) + u64::from(p.depth) <= u64::from(layout.depth)
                );
                for q in &layout.placements[..i] {
                    assert!(
                        p.x + p.width <= q.x
                            || q.x + q.width <= p.x
                            || p.y + p.height <= q.y
                            || q.y + q.height <= p.y
                            || p.z + p.depth <= q.z
                            || q.z + q.depth <= p.z
                    );
                }
            }
        }
        assert!(remaining.iter().all(|&quantity| quantity == 0));
    }

    #[test]
    fn geometric_bound_measurements() {
        for (label, demands) in [
            ("structured17", vec![demand("cube", 40, 40, 40, 17)]),
            ("mixed", vec![demand("cube", 40, 40, 40, 9), demand("small", 10, 20, 30, 3)]),
        ] {
            let problem = ThreeDProblem { bins: vec![bin("B", 100, 100, 100)], demands };
            let start = std::time::Instant::now();
            let solution = solve_branch_and_bound(&problem, &default_options()).expect("solve");
            eprintln!(
                "{label} count={} lower={:?} exact={} nodes={} elapsed_us={}",
                solution.bin_count,
                solution.lower_bound,
                solution.exact,
                solution.metrics.branch_and_bound_nodes,
                start.elapsed().as_micros()
            );
            assert_bound_geometry(&problem, &solution);
        }
    }

    #[test]
    fn geometric_bound_nine_side_40_cubes_need_two_bins() {
        let problem = ThreeDProblem {
            bins: vec![bin("B", 100, 100, 100)],
            demands: vec![demand("cube", 40, 40, 40, 9)],
        };
        let solution = solve_branch_and_bound(&problem, &default_options()).expect("solve");
        eprintln!(
            "side40 count={} lower={:?} exact={} nodes={}",
            solution.bin_count,
            solution.lower_bound,
            solution.exact,
            solution.metrics.branch_and_bound_nodes
        );
        assert_eq!(solution.bin_count, 2);
        assert_eq!(solution.lower_bound, Some(2.0));
        assert!(solution.exact);
        assert_bound_geometry(&problem, &solution);
    }

    #[test]
    fn optimal_trivial_fit_single_bin_proves_exact() {
        let problem = ThreeDProblem {
            bins: vec![bin("B", 4, 4, 4)],
            demands: vec![demand("cube", 2, 2, 2, 8)],
        };
        let options = default_options();
        let solution = solve_branch_and_bound(&problem, &options)
            .expect("eight 2-cubes fit exactly in a 4-cube");
        assert!(solution.unplaced.is_empty(), "no demand should be left over");
        assert_eq!(solution.bin_count, 1, "one bin suffices");
        assert!(solution.exact, "optimal solution must be marked exact");
        assert_eq!(solution.lower_bound, Some(1.0), "L2 = max(L0=1, L1=0) = 1");
    }

    #[test]
    fn rejects_multiple_bin_types_with_structured_message() {
        let problem = ThreeDProblem {
            bins: vec![bin("A", 10, 10, 10), bin("B", 20, 20, 20)],
            demands: vec![demand("x", 1, 1, 1, 1)],
        };
        let err = solve_branch_and_bound(&problem, &default_options())
            .expect_err("multi-bin should be unsupported");
        let BinPackingError::Unsupported(msg) = err else {
            panic!("expected Unsupported, got {err:?}");
        };
        assert!(msg.contains("bins.len()=2"), "structured message includes bin count: {msg}");
    }

    #[test]
    fn rejects_capped_bin_with_structured_message() {
        let mut capped_bin = bin("B", 10, 10, 10);
        capped_bin.quantity = Some(5);
        let problem =
            ThreeDProblem { bins: vec![capped_bin], demands: vec![demand("x", 1, 1, 1, 1)] };
        let err = solve_branch_and_bound(&problem, &default_options())
            .expect_err("capped bin should be unsupported");
        let BinPackingError::Unsupported(msg) = err else {
            panic!("expected Unsupported, got {err:?}");
        };
        assert!(msg.contains("capped=true"), "structured message flags capped: {msg}");

        let mut second_capped = bin("C", 10, 10, 10);
        second_capped.quantity = Some(2);
        let multi = ThreeDProblem {
            bins: vec![bin("A", 10, 10, 10), second_capped],
            demands: vec![demand("x", 1, 1, 1, 1)],
        };
        let err = solve_branch_and_bound(&multi, &default_options())
            .expect_err("later capped bin should be flagged");
        let BinPackingError::Unsupported(msg) = err else {
            panic!("expected Unsupported, got {err:?}");
        };
        assert!(msg.contains("bins.len()=2"), "structured message includes bin count: {msg}");
        assert!(msg.contains("capped=true"), "structured message flags later capped bin: {msg}");
    }

    #[test]
    fn rejects_rotated_demand_with_structured_message() {
        let rotated_demand = BoxDemand3D {
            name: "r".into(),
            width: 2,
            height: 3,
            depth: 5,
            quantity: 1,
            allowed_rotations: RotationMask3D::ALL,
        };
        let problem =
            ThreeDProblem { bins: vec![bin("B", 10, 10, 10)], demands: vec![rotated_demand] };
        let err = solve_branch_and_bound(&problem, &default_options())
            .expect_err("rotated demand should be unsupported");
        let BinPackingError::Unsupported(msg) = err else {
            panic!("expected Unsupported, got {err:?}");
        };
        assert!(msg.contains("rotated=true"), "structured message flags rotation: {msg}");
    }

    #[test]
    fn deep_search_records_a_complete_leaf_at_the_budget_boundary() {
        let problem = ThreeDProblem {
            bins: vec![bin("B", 1024, 1, 1)],
            demands: vec![demand("unit", 1, 1, 1, 1024)],
        };
        let options = ThreeDOptions { branch_and_bound_node_limit: 1024, ..default_options() };
        let result = solve_branch_and_bound(&problem, &options).expect("deep search");
        assert!(result.exact);
        assert_eq!(result.metrics.branch_and_bound_nodes, 1024);
        assert_eq!(result.layouts[0].placements.len(), 1024);
    }

    #[test]
    fn search_backtracks_to_improve_the_first_complete_packing() {
        // FFD puts 6+3, 5+2+2 and 2 in separate bins. The optimal grouping
        // is 6+2+2 and 5+3+2.
        let problem = ThreeDProblem {
            bins: vec![bin("B", 10, 1, 1)],
            demands: vec![
                demand("six", 6, 1, 1, 1),
                demand("five", 5, 1, 1, 1),
                demand("three", 3, 1, 1, 1),
                demand("two", 2, 1, 1, 3),
            ],
        };
        let result = solve_branch_and_bound(&problem, &default_options()).expect("solve");
        assert_eq!(result.bin_count, 2);
        assert!(result.exact);
        assert!(result.metrics.branch_and_bound_nodes > 6);
        assert_bound_geometry(&problem, &result);
    }

    #[test]
    fn over_cap_bound_rejects_before_quantity_expansion() {
        let problem = ThreeDProblem {
            bins: vec![bin("B", 1, 1, 1)],
            demands: vec![demand("full", 1, 1, 1, u32::MAX as usize)],
        };
        assert!(matches!(
            solve_branch_and_bound(&problem, &default_options()),
            Err(BinPackingError::Unsupported(_))
        ));
    }

    #[test]
    fn node_limit_caps_expanded_nodes() {
        // Five non-trivial items force branching; a node limit of 1
        // should return a solution (via the greedy fallback or the
        // very first recorded incumbent) with a matching bound and at
        // most one expanded node recorded in the metrics.
        let problem = ThreeDProblem {
            bins: vec![bin("B", 4, 4, 4)],
            demands: vec![demand("cube", 2, 2, 2, 5)],
        };
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::BranchAndBound,
            branch_and_bound_node_limit: 1,
            ..ThreeDOptions::default()
        };
        let solution = solve_branch_and_bound(&problem, &options)
            .expect("fallback must return a valid solution when the budget is tight");
        assert!(solution.exact, "one nonempty bin meets the independently proven bound");
        assert!(
            solution.metrics.branch_and_bound_nodes <= 1,
            "node count budgeted to 1, got {}",
            solution.metrics.branch_and_bound_nodes
        );
        assert_eq!(solution.lower_bound, Some(1.0));
    }

    #[test]
    fn infeasible_box_cannot_be_lost_at_the_greedy_fallback() {
        let p = ThreeDProblem {
            bins: vec![bin("bin", 2, 2, 2)],
            demands: vec![demand("too wide", 3, 1, 1, 1)],
        };
        let err = solve_at_bound(&p, &default_options(), 1).expect_err("infeasible box");
        assert!(err.to_string().contains("too wide"));
    }

    #[test]
    fn greedy_fallback_opens_another_bin_when_the_first_is_full() {
        let mut p = ThreeDProblem {
            bins: vec![bin("bin", 2, 2, 2)],
            demands: vec![demand("full", 2, 2, 2, 2)],
        };
        let opts = ThreeDOptions { branch_and_bound_node_limit: 0, ..default_options() };
        let solution = solve_branch_and_bound(&p, &opts).expect("fallback");
        assert_eq!(solution.bin_count, 2);
        assert_bound_geometry(&p, &solution);
        p.bins.clear();
        assert!(solve_branch_and_bound(&p, &opts).is_err());
    }

    #[test]
    fn exhaustive_search_keeps_the_best_leaf_when_the_bound_is_loose() {
        let p = ThreeDProblem {
            bins: vec![bin("bin", 10, 1, 1)],
            demands: vec![demand("rod", 6, 1, 1, 2), demand("short", 4, 1, 1, 1)],
        };
        let solution = solve_at_bound(&p, &default_options(), 1).expect("full search");
        assert_eq!(solution.bin_count, 2);
        assert!(!solution.exact);
        assert_bound_geometry(&p, &solution);
    }
}
