//! Guillotine 3D beam-search placement engine with seven variants.
//!
//! Implements the unrestricted three-slab guillotine partition (Hifi 2004,
//! generalised to 3D): placing a box of extents `(w, h, d)` into a free
//! cuboid of extents `(W, H, D)` produces three sub-cuboids — the *right*
//! slab, the *top* slab, and the *front* slab. Slabs whose split-axis
//! extent is zero are discarded. The slab partition is unconditional; the
//! split-rule variants below act as *secondary scoring keys* during
//! candidate selection, not as alternative partitions.
//!
//! All variants share a single beam-search engine parameterised by
//! ([`GuillotineRanking`], [`GuillotineSplit`]). At each expansion step
//! the engine tries to place the next item in descending volume order
//! into every feasible
//! `(open bin, free cuboid, allowed rotation)` triple, ranks the children
//! under the variant's `(primary_score, secondary_score)` comparator
//! (lower is better throughout), and keeps the top `options.beam_width`
//! live nodes. If no bin accepts the item, the branch marks it unplaced.
//! After all items the best leaf under [`ThreeDSolution::is_better_than`]
//! is returned.

use std::rc::Rc;

use super::common::{FreeCuboid3D, build_solution, check_bin_count_cap, volume_u64};
use super::model::{
    Bin3D, ItemInstance3D, Placement3D, Rotation3D, SolverMetrics3D, ThreeDOptions, ThreeDProblem,
    ThreeDSolution,
};
use crate::{BinPackingError, Result};

/// Primary ranking rules for beam children. Lower is better.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuillotineRanking {
    /// `chosen_free_cuboid.volume() - item_volume` (tight volume fit).
    VolumeFit,
    /// Minimum leftover edge of the chosen cuboid after placing the box.
    ShortSide,
    /// Maximum leftover edge of the chosen cuboid after placing the box.
    LongSide,
}

/// Secondary split-scoring rules. Lower is better after normalisation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuillotineSplit {
    /// Secondary key is `0`; ranking decides everything.
    Default,
    /// Secondary key is `min(W-w, H-h, D-d)` of the chosen free cuboid.
    ShorterLeftoverAxis,
    /// Secondary key is `max(W-w, H-h, D-d)` of the chosen free cuboid.
    LongerLeftoverAxis,
    /// Secondary key is the minimum volume of the three new slabs.
    MinVolumeSplit,
    /// Secondary key is `free.volume() - max(slab volumes)` — keep one big slab.
    MaxVolumeSplit,
}

/// Sibling branches initially share the same bins. Placing one box
/// copies only the modified bin if another branch still references it.
#[derive(Debug, Clone)]
struct OpenBin {
    bin_index: usize,
    free: Vec<FreeCuboid3D>,
    placements: Vec<Placement3D>,
}

/// One live beam-search state.
#[derive(Debug, Clone, Default)]
struct BeamNode {
    bins: Vec<Rc<OpenBin>>,
    /// Bins preceding this offset cannot fit another copy of the active demand.
    first_possible: usize,
    /// Per-bin-type usage counts, used to honour `Bin3D.quantity` caps.
    bin_quantity_used: Vec<usize>,
    /// Items this branch has given up on.
    unplaced: Rc<Vec<ItemInstance3D>>,
    /// Primary ranking score accumulated across the branch (lower better).
    score: u64,
    /// Secondary split-scoring key accumulated across the branch.
    secondary_score: u64,
}

#[derive(Clone, Copy)]
enum Slot {
    Open(usize, usize),
    Fresh(usize),
}

struct Proposal {
    // The encounter index makes equal scores follow the original stable sort.
    key: (u64, u64, u64),
    parent: usize,
    placement: Option<(Slot, Rotation3D)>,
}

struct Proposals {
    width: usize,
    sequence: u64,
    entries: Vec<Proposal>,
}

impl Proposals {
    // The best k of any prefix suffice for the final top k. Partitioning
    // every k additions costs O(P) for P proposals and O(k) storage.
    fn offer(&mut self, parent: usize, scores: (u64, u64), placement: Option<(Slot, Rotation3D)>) {
        let key = (scores.0, scores.1, self.sequence);
        self.sequence += 1;
        self.entries.push(Proposal { key, parent, placement });
        if self.entries.len() == self.width.saturating_mul(2) {
            self.entries.select_nth_unstable_by_key(self.width, |p| p.key);
            self.entries.truncate(self.width);
        }
    }

    fn winners(&mut self) -> &[Proposal] {
        self.entries.sort_unstable_by_key(|p| p.key);
        self.entries.truncate(self.width);
        &self.entries
    }
}

/// Solve with best-volume-fit ranking and the default split (identity).
///
/// # Errors
///
/// Returns [`BinPackingError::Unsupported`] when the beam search would
/// need to open more than [`MAX_BIN_COUNT_3D`](super::model::MAX_BIN_COUNT_3D) bins in any branch, and
/// propagates the same from [`build_solution`] on assembly.
pub(super) fn solve_guillotine_3d(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::VolumeFit,
        GuillotineSplit::Default,
        "guillotine_3d",
    )
}

/// Solve with best-short-side-fit ranking and the default split.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_best_short_side_fit(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::ShortSide,
        GuillotineSplit::Default,
        "guillotine_3d_best_short_side_fit",
    )
}

/// Solve with best-long-side-fit ranking and the default split.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_best_long_side_fit(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::LongSide,
        GuillotineSplit::Default,
        "guillotine_3d_best_long_side_fit",
    )
}

/// Solve with best-volume-fit ranking and the shorter-leftover-axis split.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_shorter_leftover_axis(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::VolumeFit,
        GuillotineSplit::ShorterLeftoverAxis,
        "guillotine_3d_shorter_leftover_axis",
    )
}

/// Solve with best-volume-fit ranking and the longer-leftover-axis split.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_longer_leftover_axis(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::VolumeFit,
        GuillotineSplit::LongerLeftoverAxis,
        "guillotine_3d_longer_leftover_axis",
    )
}

/// Solve with best-volume-fit ranking and the min-volume-split rule.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_min_volume_split(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::VolumeFit,
        GuillotineSplit::MinVolumeSplit,
        "guillotine_3d_min_volume_split",
    )
}

/// Solve with best-volume-fit ranking and the max-volume-split rule.
///
/// # Errors
///
/// See [`solve_guillotine_3d`].
pub(super) fn solve_guillotine_3d_max_volume_split(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        GuillotineRanking::VolumeFit,
        GuillotineSplit::MaxVolumeSplit,
        "guillotine_3d_max_volume_split",
    )
}

// ---------------------------------------------------------------------------
// Engine
// ---------------------------------------------------------------------------

fn run_variant(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    ranking: GuillotineRanking,
    split: GuillotineSplit,
    name: &'static str,
) -> Result<ThreeDSolution> {
    let beam_width = options.beam_width.max(1);

    let mut items = problem.expanded_items();
    items.sort_by(|a, b| {
        let lhs = volume_u64(a.width, a.height, a.depth);
        let rhs = volume_u64(b.width, b.height, b.depth);
        rhs.cmp(&lhs)
    });

    // Every branch consumes one item per step, including an unplaced one.
    // Share a single item order and calculate each orientation only once.
    let initial =
        BeamNode { bin_quantity_used: vec![0; problem.bins.len()], ..BeamNode::default() };
    let mut frontier = vec![initial];
    let mut proposals = Proposals { width: beam_width, sequence: 0, entries: Vec::new() };
    let mut uses = Vec::new();
    let mut orientations = Vec::new();
    let mut explored_states = 0usize;
    let mut previous = None;
    for item in &items {
        explored_states = explored_states.saturating_add(frontier.len());
        orientations.clear();
        orientations.extend(item.orientations());
        proposals.entries.clear();
        proposals.sequence = 0;
        for (parent, node) in frontier.iter_mut().enumerate() {
            if previous != Some(item.demand_index) {
                node.first_possible = 0;
            }
            expand_node(parent, node, problem, &orientations, ranking, split, &mut proposals)?;
        }
        previous = Some(item.demand_index);

        // Only surviving siblings need a copy of a parent. Move the parent
        // into its last child, including the common single-successor case.
        let winners = proposals.winners();
        uses.clear();
        uses.resize(frontier.len(), 0usize);
        for p in winners {
            uses[p.parent] += 1;
        }
        let mut next = Vec::with_capacity(winners.len());
        for p in winners {
            uses[p.parent] -= 1;
            let mut child = if uses[p.parent] == 0 {
                std::mem::take(&mut frontier[p.parent])
            } else {
                frontier[p.parent].clone()
            };
            if let Some((slot, rotation)) = p.placement {
                apply_placement(&mut child, problem, item, slot, rotation);
            } else {
                Rc::make_mut(&mut child.unplaced).push(item.clone());
            }
            child.score = p.key.0;
            child.secondary_score = p.key.1;
            next.push(child);
        }
        frontier = next;
    }
    // Account for the final pass that visits the completed leaves.
    let iterations = items.len().saturating_add(1);
    explored_states = explored_states.saturating_add(frontier.len());
    best_leaf(problem, frontier, name, iterations, explored_states)
}

fn best_leaf(
    problem: &ThreeDProblem,
    leaves: Vec<BeamNode>,
    name: &'static str,
    iterations: usize,
    explored_states: usize,
) -> Result<ThreeDSolution> {
    // Keep the first leaf on an exact tie. Every expansion offered a
    // placement or an unplaced child, and the beam retains at least one.
    let mut leaves = leaves.into_iter();
    let first = leaves.next().ok_or_else(|| {
        BinPackingError::Unsupported("guillotine_3d beam search produced no leaf nodes".into())
    })?;
    let mut best = assemble_solution(problem, first, name, iterations, explored_states)?;
    for leaf in leaves {
        let candidate = assemble_solution(problem, leaf, name, iterations, explored_states)?;
        if candidate.is_better_than(&best) {
            best = candidate;
        }
    }
    Ok(best)
}

fn root_cuboid(bin: &Bin3D) -> FreeCuboid3D {
    FreeCuboid3D { x: 0, y: 0, z: 0, width: bin.width, height: bin.height, depth: bin.depth }
}

/// Score every feasible placement in the original traversal order. Even a
/// branch that loses the top-k selection must still report a bin cap error.
fn expand_node(
    parent: usize,
    node: &mut BeamNode,
    problem: &ThreeDProblem,
    orientations: &[(Rotation3D, u32, u32, u32)],
    ranking: GuillotineRanking,
    split: GuillotineSplit,
    proposals: &mut Proposals,
) -> Result<()> {
    let mut propose = |slot, free: FreeCuboid3D| {
        let mut found = false;
        for &(rotation, w, h, d) in orientations {
            if free.fits(w, h, d) {
                found = true;
                let score = node.score.saturating_add(primary_score(ranking, free, w, h, d));
                let secondary =
                    node.secondary_score.saturating_add(secondary_score(split, free, w, h, d));
                proposals.offer(parent, (score, secondary), Some((slot, rotation)));
            }
        }
        found
    };
    // A guillotine split only replaces a cuboid with subsets of itself.
    // No descendant can fit this same item in a bin that failed every
    // orientation here. Keep the earliest feasible bin, even if a later
    // one produces the winning proposal, to preserve encounter order.
    let mut first = node.bins.len();
    for (i, bin) in node.bins.iter().enumerate().skip(node.first_possible) {
        for (j, &free) in bin.free.iter().enumerate() {
            if propose(Slot::Open(i, j), free) {
                first = first.min(i);
            }
        }
    }
    node.first_possible = first;
    if first < node.bins.len() {
        return Ok(());
    }

    // The first minimum preserves declaration order when volumes tie.
    let fresh = problem
        .bins
        .iter()
        .enumerate()
        .filter(|(i, bin)| {
            bin.quantity.is_none_or(|cap| node.bin_quantity_used[*i] < cap)
                && orientations.iter().any(|&(_, w, h, d)| root_cuboid(bin).fits(w, h, d))
        })
        .min_by_key(|(_, bin)| volume_u64(bin.width, bin.height, bin.depth));
    let Some((bin_index, bin)) = fresh else {
        proposals.offer(parent, (node.score, node.secondary_score), None);
        return Ok(());
    };
    check_bin_count_cap(node.bins.len())?;
    let found = propose(Slot::Fresh(bin_index), root_cuboid(bin));
    debug_assert!(found);
    Ok(())
}

fn apply_placement(
    child: &mut BeamNode,
    problem: &ThreeDProblem,
    item: &ItemInstance3D,
    slot: Slot,
    rotation: Rotation3D,
) {
    let (open_idx, free_idx) = match slot {
        Slot::Open(i, j) => (i, j),
        Slot::Fresh(i) => {
            child.bins.push(Rc::new(OpenBin {
                bin_index: i,
                free: vec![root_cuboid(&problem.bins[i])],
                placements: Vec::new(),
            }));
            child.bin_quantity_used[i] = child.bin_quantity_used[i].saturating_add(1);
            (child.bins.len() - 1, 0)
        }
    };
    let bin = Rc::make_mut(&mut child.bins[open_idx]);
    let free_list = &mut bin.free;
    let free = free_list.swap_remove(free_idx);
    let (w, h, d) = rotation.apply(item.width, item.height, item.depth);

    // Compute the three slabs (right / top / front). Slabs whose split-axis
    // extent is zero are skipped.
    let leftover_w = free.width - w;
    let leftover_h = free.height - h;
    let leftover_d = free.depth - d;
    let right_slab = FreeCuboid3D {
        x: free.x + w,
        y: free.y,
        z: free.z,
        width: leftover_w,
        height: free.height,
        depth: free.depth,
    };
    let top_slab = FreeCuboid3D {
        x: free.x,
        y: free.y + h,
        z: free.z,
        width: w,
        height: leftover_h,
        depth: free.depth,
    };
    let front_slab = FreeCuboid3D {
        x: free.x,
        y: free.y,
        z: free.z + d,
        width: w,
        height: h,
        depth: leftover_d,
    };

    if leftover_w > 0 {
        free_list.push(right_slab);
    }
    if leftover_h > 0 {
        free_list.push(top_slab);
    }
    if leftover_d > 0 {
        free_list.push(front_slab);
    }

    let placement = Placement3D {
        name: item.name.clone(),
        x: free.x,
        y: free.y,
        z: free.z,
        width: w,
        height: h,
        depth: d,
        rotation,
    };
    bin.placements.push(placement);
}

fn primary_score(ranking: GuillotineRanking, free: FreeCuboid3D, w: u32, h: u32, d: u32) -> u64 {
    match ranking {
        GuillotineRanking::VolumeFit => {
            let item_volume = volume_u64(w, h, d);
            free.volume().saturating_sub(item_volume)
        }
        GuillotineRanking::ShortSide => {
            let leftover_w = free.width - w;
            let leftover_h = free.height - h;
            let leftover_d = free.depth - d;
            u64::from(leftover_w.min(leftover_h).min(leftover_d))
        }
        GuillotineRanking::LongSide => {
            let leftover_w = free.width - w;
            let leftover_h = free.height - h;
            let leftover_d = free.depth - d;
            u64::from(leftover_w.max(leftover_h).max(leftover_d))
        }
    }
}

fn secondary_score(split: GuillotineSplit, free: FreeCuboid3D, w: u32, h: u32, d: u32) -> u64 {
    let (x, y, z) = (free.width - w, free.height - h, free.depth - d);
    match split {
        GuillotineSplit::Default => 0,
        GuillotineSplit::ShorterLeftoverAxis => u64::from(x.min(y).min(z)),
        GuillotineSplit::LongerLeftoverAxis => u64::from(x.max(y).max(z)),
        GuillotineSplit::MinVolumeSplit | GuillotineSplit::MaxVolumeSplit => {
            let right = volume_u64(x, free.height, free.depth);
            let top = volume_u64(w, y, free.depth);
            let front = volume_u64(w, h, z);
            if split == GuillotineSplit::MinVolumeSplit {
                right.min(top).min(front)
            } else {
                free.volume().saturating_sub(right.max(top).max(front))
            }
        }
    }
}

fn assemble_solution(
    problem: &ThreeDProblem,
    node: BeamNode,
    name: &'static str,
    iterations: usize,
    explored_states: usize,
) -> Result<ThreeDSolution> {
    let BeamNode { bins, unplaced, .. } = node;
    let unplaced = Rc::unwrap_or_clone(unplaced);
    let bin_count = bins.len();
    let bin_placements = bins
        .into_iter()
        .map(|bin| {
            let bin = Rc::unwrap_or_clone(bin);
            (bin.bin_index, bin.placements)
        })
        .collect();

    let metrics = SolverMetrics3D {
        iterations,
        explored_states,
        extreme_points_generated: 0,
        branch_and_bound_nodes: 0,
        notes: vec![format!("{name}: {bin_count} bin(s), {} unplaced", unplaced.len())],
    };

    build_solution(name, &problem.bins, bin_placements, unplaced, metrics, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDOptions, ThreeDProblem};

    fn bin(name: &str, w: u32, h: u32, d: u32) -> Bin3D {
        Bin3D { name: name.into(), width: w, height: h, depth: d, cost: 1.0, quantity: None }
    }

    fn demand(name: &str, w: u32, h: u32, d: u32, qty: usize) -> BoxDemand3D {
        BoxDemand3D {
            name: name.into(),
            width: w,
            height: h,
            depth: d,
            quantity: qty,
            allowed_rotations: RotationMask3D::ALL,
        }
    }

    fn trivial_problem() -> ThreeDProblem {
        ThreeDProblem { bins: vec![bin("b", 10, 10, 10)], demands: vec![demand("a", 3, 3, 3, 1)] }
    }

    #[test]
    fn an_empty_frontier_cannot_be_reported_as_an_empty_order() {
        let err = best_leaf(&trivial_problem(), vec![], "guillotine", 1, 1)
            .expect_err("missing beam leaves");
        assert!(matches!(err, BinPackingError::Unsupported(_)));
    }

    #[test]
    fn repeated_beam_items_match_an_uncached_scan_even_after_shape_changes() {
        let mut tight = bin("small", 9, 8, 7);
        tight.quantity = Some(4);
        let problem = ThreeDProblem {
            bins: vec![tight, bin("large", 10, 10, 10)],
            demands: vec![
                demand("wide", 8, 6, 5, 17),
                demand("slim", 2, 3, 4, 28),
                demand("tiny", 1, 2, 2, 24),
            ],
        };
        // A separate demand for every copy forces a full scan at each step.
        let expanded = ThreeDProblem {
            bins: problem.bins.clone(),
            demands: problem
                .demands
                .iter()
                .flat_map(|d| {
                    std::iter::repeat_n(BoxDemand3D { quantity: 1, ..d.clone() }, d.quantity)
                })
                .collect(),
        };
        for beam_width in [1, 5, 13] {
            let opts = ThreeDOptions { beam_width, ..Default::default() };
            let grouped = solve_guillotine_3d(&problem, &opts).expect("grouped");
            let individual = solve_guillotine_3d(&expanded, &opts).expect("separate");
            assert_eq!(grouped, individual);
        }
    }

    #[test]
    fn beam_siblings_only_copy_the_bin_that_changes() {
        let problem = trivial_problem();
        let item = &problem.expanded_items()[0];
        let mut first = BeamNode { bin_quantity_used: vec![0], ..Default::default() };
        for _ in 0..2 {
            apply_placement(&mut first, &problem, item, Slot::Fresh(0), Rotation3D::Xyz);
        }
        let mut sibling = first.clone();
        apply_placement(&mut sibling, &problem, item, Slot::Open(1, 0), Rotation3D::Xyz);
        assert!(Rc::ptr_eq(&first.bins[0], &sibling.bins[0]));
        assert!(!Rc::ptr_eq(&first.bins[1], &sibling.bins[1]));
        assert_eq!(first.bins[1].placements.len(), 1);
        assert_eq!(sibling.bins[1].placements.len(), 2);
        assert_eq!(first.bins[1].free.len(), 3);
    }

    #[test]
    fn batched_selection_matches_stable_sort_even_with_saturated_ties() {
        for width in [1, 2, 7, 32, usize::MAX] {
            let mut proposals = Proposals { width, sequence: 0, entries: Vec::new() };
            let mut reference = Vec::new();
            for i in 0..127 {
                let scores = (i % 3, if i % 5 == 0 { 0 } else { u64::MAX });
                reference.push((scores, i));
                proposals.offer(0, scores, None);
            }
            reference.sort_by_key(|&(scores, _)| scores);
            let expected: Vec<_> = reference.into_iter().take(width).map(|(_, i)| i).collect();
            let actual: Vec<_> = proposals.winners().iter().map(|p| p.key.2).collect();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn equal_rotation_scores_preserve_the_first_leaf_and_count_unplaced_steps() {
        let mut stock = bin("stock", 5, 5, 5);
        stock.quantity = Some(1);
        let problem = ThreeDProblem { bins: vec![stock], demands: vec![demand("a", 3, 4, 5, 2)] };
        let options = ThreeDOptions { beam_width: 2, ..ThreeDOptions::default() };
        let solution = solve_guillotine_3d(&problem, &options).expect("one available bin");
        assert_eq!(solution.layouts[0].placements[0].rotation, Rotation3D::Xyz);
        assert_eq!(solution.unplaced.len(), 1);
        assert_eq!(solution.metrics.iterations, 3);
        assert_eq!(solution.metrics.explored_states, 5);
    }

    #[test]
    fn guillotine_3d_places_single_box() {
        let solution =
            solve_guillotine_3d(&trivial_problem(), &ThreeDOptions::default()).expect("solve");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
        assert!(solution.guillotine);
        assert_eq!(solution.algorithm, "guillotine_3d");
    }

    #[test]
    fn guillotine_3d_opens_second_bin_when_needed() {
        // Four 5x5x5 boxes into a 5x5x5 bin forces >= 2 bins even if
        // the first bin somehow fit more than one (it can't).
        let problem = ThreeDProblem {
            bins: vec![bin("b", 5, 5, 5)],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 4,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution =
            solve_guillotine_3d(&problem, &ThreeDOptions::default()).expect("solve multi-bin");
        assert!(solution.unplaced.is_empty(), "expected all placed");
        assert!(solution.bin_count >= 2, "expected >= 2 bins, got {}", solution.bin_count);
    }

    #[test]
    fn guillotine_3d_respects_rotation() {
        // A 6x1x1 box in a 1x6x1 bin: only rotations that put 6 on the
        // y-axis fit. With ALL rotations allowed, the solver must find one.
        let problem =
            ThreeDProblem { bins: vec![bin("b", 1, 6, 1)], demands: vec![demand("a", 6, 1, 1, 1)] };
        let solution =
            solve_guillotine_3d(&problem, &ThreeDOptions::default()).expect("solve rotation");
        assert!(solution.unplaced.is_empty(), "rotation-only fit should succeed");
        assert_eq!(solution.bin_count, 1);
    }

    #[test]
    fn all_guillotine_variants_expose_the_expected_algorithm_name() {
        let problem = ThreeDProblem {
            bins: vec![bin("b", 10, 10, 10)],
            demands: vec![demand("a", 3, 3, 3, 4)],
        };
        type Solver = fn(&ThreeDProblem, &ThreeDOptions) -> Result<ThreeDSolution>;
        let cases: [(&str, Solver); 7] = [
            ("guillotine_3d", solve_guillotine_3d),
            ("guillotine_3d_best_short_side_fit", solve_guillotine_3d_best_short_side_fit),
            ("guillotine_3d_best_long_side_fit", solve_guillotine_3d_best_long_side_fit),
            ("guillotine_3d_shorter_leftover_axis", solve_guillotine_3d_shorter_leftover_axis),
            ("guillotine_3d_longer_leftover_axis", solve_guillotine_3d_longer_leftover_axis),
            ("guillotine_3d_min_volume_split", solve_guillotine_3d_min_volume_split),
            ("guillotine_3d_max_volume_split", solve_guillotine_3d_max_volume_split),
        ];
        for (expected, solver) in cases {
            let solution = solver(&problem, &ThreeDOptions::default()).expect("solve variant");
            assert_eq!(solution.algorithm, expected);
            assert!(solution.guillotine, "{expected} must set guillotine=true");
            assert!(solution.unplaced.is_empty(), "{expected}");
        }
    }

    #[test]
    fn max_volume_split_secondary_score_stays_bounded_across_multi_item_beams() {
        let free = FreeCuboid3D { x: 0, y: 0, z: 0, width: 10, height: 10, depth: 10 };
        let s1 = secondary_score(GuillotineSplit::MaxVolumeSplit, free, 4, 3, 2);
        assert!(s1 <= free.volume());
        assert_eq!(s1, 1000 - (6 * 10 * 10));

        // Expanding a second item on a beam node must accumulate bounded
        // secondary scores rather than saturating at u64::MAX.
        let problem = ThreeDProblem {
            bins: vec![bin("b", 10, 10, 10)],
            demands: vec![demand("a", 4, 3, 2, 2)],
        };
        let items = problem.expanded_items();
        let mut node = BeamNode { bin_quantity_used: vec![0], ..BeamNode::default() };
        apply_placement(&mut node, &problem, &items[0], Slot::Fresh(0), Rotation3D::Xyz);
        node.secondary_score = secondary_score(GuillotineSplit::MaxVolumeSplit, free, 4, 3, 2);
        let orientations: Vec<_> = items[1].orientations().collect();
        let mut proposals = Proposals { width: 8, sequence: 0, entries: Vec::new() };
        expand_node(
            0,
            &mut node,
            &problem,
            &orientations,
            GuillotineRanking::VolumeFit,
            GuillotineSplit::MaxVolumeSplit,
            &mut proposals,
        )
        .expect("expand second item");
        let winners = proposals.winners();
        assert!(!winners.is_empty());
        assert!(winners.iter().all(|p| p.key.1 < u64::MAX));
        assert!(winners.iter().all(|p| p.key.1 <= 2 * free.volume()));
    }
}
