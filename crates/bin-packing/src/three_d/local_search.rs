//! First-improving local search for 3D bin packing.
//!
//! Starting from FFD or a GRASP construction, try to relocate singleton
//! bins, then empty the least-used bin as a unit. A move may rotate a box.
//! With mixed prices, also test other moves and swaps when sorting the
//! layouts can change the floating-point cost sum.

use std::collections::HashMap;

use rand::{SeedableRng, rngs::SmallRng, seq::SliceRandom};

use super::common::{build_solution, placement_feasible, volume_u64};
use super::extreme_points::{BinState, ExtremePointsScoring, try_place_into_bin};
use super::model::{
    Bin3D, BoxDemand3D, ItemInstance3D, Placement3D, Rotation3D, RotationMask3D, SolverMetrics3D,
    ThreeDOptions, ThreeDProblem, ThreeDSolution,
};
use super::sorted::solve_first_fit_decreasing_volume;
use crate::Result;

/// Default PRNG seed when `options.seed` is `None`.
const DEFAULT_SEED: u64 = 0;

/// Improve the FFD seed, restarting from the sorted layouts after each
/// successful run. Without a change the next run would replay the same moves.
///
/// # Errors
///
/// Propagates any error from the initial FFD seed.
pub(super) fn solve_local_search(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    let mut best = solve_first_fit_decreasing_volume(problem, options)?;
    let mut restarts = 0;
    let mut total_passes = 0usize;
    for _ in 0..options.multistart_runs.max(1) {
        let (candidate, passes) = improve_passes(&best, problem, options.improvement_rounds);
        restarts += usize::from(passes != 0);
        total_passes = total_passes.saturating_add(passes);
        let Some(candidate) = candidate else { break };
        best = candidate;
    }

    best.algorithm = "local_search".to_string();
    best.metrics.iterations = total_passes;
    best.metrics
        .notes
        .push(format!("local_search: {restarts} restart(s), {total_passes} improvement pass(es)"));
    Ok(best)
}

/// Apply one run of deterministic local search to a GRASP construction.
pub(super) fn improve(
    initial: ThreeDSolution,
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    _rng: &mut SmallRng,
) -> ThreeDSolution {
    let (candidate, _) = improve_passes(&initial, problem, options.improvement_rounds);
    let mut out = candidate.unwrap_or(initial);
    out.algorithm = "local_search".to_string();
    out
}

/// Return only strict improvements and count actual passes. Rotating in
/// place preserves every ranking key, including layout order. Other moves
/// that leave all bins open preserve unplaced demand, bin count, and waste.
/// Equal prices also preserve the exact sequence of cost summands. Mixed
/// prices can round differently after sorting by used volume.
fn improve_passes(
    initial: &ThreeDSolution,
    problem: &ThreeDProblem,
    rounds: usize,
) -> (Option<ThreeDSolution>, usize) {
    if rounds == 0 || initial.bin_count < 2 {
        return (None, 0);
    }
    let equal_prices = initial.layouts.windows(2).all(|pair| pair[0].cost == pair[1].cost);
    // Closing a bin needs at least its entire volume in aggregate free space.
    if equal_prices
        && initial.layouts.iter().all(|layout| {
            volume_u64(layout.width, layout.height, layout.depth) > initial.total_waste_volume
        })
    {
        return (None, 0);
    }
    let Some(mut working) = WorkingState::from_solution(initial, problem) else {
        return (None, 0);
    };
    let mut best = None;
    let mut passes = 0;
    while passes < rounds && working.bins.len() >= 2 {
        passes += 1;
        let current = best.as_ref().unwrap_or(initial);
        let next = try_move_once(&mut working, problem, current, equal_prices)
            .or_else(|| {
                if equal_prices { None } else { try_swap_once(&mut working, problem, current) }
            })
            .or_else(|| try_bin_elimination(&mut working, problem));
        let Some(snapshot) = next else { break };
        best = Some(snapshot);
    }
    (best, passes)
}

/// Seeded bounded destroy-and-repair. `exploratory` can retain neutral
/// rearrangements; only strict improvements replace the separate incumbent.
///
/// Neighborhood caps bound EP probes, not whole-input work. Selecting destinations
/// allocates/scans O(B) bin indices per attempt. A successful repack builds a full
/// solution snapshot, copying O(N + L) placement/label data and sorting B layouts
/// with name comparisons, for N items and L total label bytes. Accepted replacements
/// move into exploratory state; unchanged working items are never cloned per trial.
pub(super) fn repair_target_bins(
    initial: ThreeDSolution,
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> ThreeDSolution {
    if options.guillotine_required || initial.bin_count < 2 || options.improvement_rounds == 0 {
        return initial;
    }
    let Some(mut exploratory) = WorkingState::from_solution(&initial, problem) else {
        return initial;
    };
    let mut metrics = initial.metrics.clone();
    let mut best = initial;
    let budget =
        options.multistart_runs.clamp(1, 32).saturating_mul(options.improvement_rounds.min(32));
    let mut rng = SmallRng::seed_from_u64(options.seed.unwrap_or(DEFAULT_SEED));
    // Borrow these immutable demand records throughout the trials. Item names
    // are cloned once per demand, rather than per placement probe.
    let instances: Vec<_> = problem
        .demands
        .iter()
        .enumerate()
        .map(|(demand_index, demand)| ItemInstance3D {
            demand_index,
            name: demand.name.clone(),
            width: demand.width,
            height: demand.height,
            depth: demand.depth,
            allowed_rotations: demand.allowed_rotations,
        })
        .collect();
    let mut attempts = 0usize;
    let mut neutral_rearrangements = 0usize;
    let mut placement_calls = 0usize;
    for attempt in 0..budget {
        if exploratory.bins.len() < 2 {
            break;
        }
        let target = if attempt == 0 {
            exploratory
                .bins
                .iter()
                .enumerate()
                .min_by_key(|(_, bin)| {
                    bin.items
                        .iter()
                        .map(|item| volume_u64(item.original_w, item.original_h, item.original_d))
                        .sum::<u64>()
                })
                .map(|(index, _)| index)
                .unwrap_or(0)
        } else {
            attempt % exploratory.bins.len()
        };
        let mut selected: Vec<_> = (0..exploratory.bins.len()).filter(|&i| i != target).collect();
        if attempt > 0 {
            selected.shuffle(&mut rng);
        }
        selected.truncate(3);
        selected.push(target);
        let item_count = selected.iter().map(|&i| exploratory.bins[i].items.len()).sum::<usize>();
        if item_count > 48 {
            continue;
        }
        attempts = attempts.saturating_add(1);
        let pool: Vec<_> =
            selected.iter().flat_map(|&i| exploratory.bins[i].items.iter()).collect();
        let mut order: Vec<_> = (0..pool.len()).collect();
        if attempt == 0 {
            order.sort_by_key(|&i| {
                std::cmp::Reverse(volume_u64(
                    pool[i].original_w,
                    pool[i].original_h,
                    pool[i].original_d,
                ))
            });
        } else {
            order.shuffle(&mut rng);
        }
        let stock_indices: Vec<_> =
            selected.iter().map(|&i| exploratory.bins[i].bin_index).collect();
        let scores = [
            ExtremePointsScoring::VolumeFitResidual,
            ExtremePointsScoring::ContactPoint,
            ExtremePointsScoring::ResidualSpace,
            ExtremePointsScoring::BottomLeftBack,
            ExtremePointsScoring::FreeVolume,
            ExtremePointsScoring::Euclidean,
        ];
        let scoring = scores[attempt % scores.len()];
        let eliminated = repack_joint(
            &pool,
            &instances,
            &order,
            &stock_indices[..stock_indices.len() - 1],
            problem,
            scoring,
            &mut placement_calls,
        );
        // A failed elimination may still produce a useful neutral configuration
        // with the original bin count. Its contents feed the next neighborhood.
        let rebuilt = eliminated.or_else(|| {
            repack_joint(
                &pool,
                &instances,
                &order,
                &stock_indices,
                problem,
                scoring,
                &mut placement_calls,
            )
        });
        let Some(rebuilt) = rebuilt else {
            continue;
        };
        let rebuilt: Vec<_> = rebuilt.into_iter().filter(|bin| !bin.items.is_empty()).collect();
        // Borrow unchanged bins for the ordinary builder. Keeping its layout sort
        // and cost summation order preserves floating-point comparison semantics.
        let bins = exploratory
            .bins
            .iter()
            .enumerate()
            .filter_map(|(i, bin)| (!selected.contains(&i)).then_some(bin))
            .chain(&rebuilt);
        let Some(candidate) = exploratory.solution_from_bins(problem, bins) else {
            continue;
        };
        if candidate.is_better_than(&best) {
            best = candidate;
            best.algorithm = "joint_repair".into();
        } else if !best.is_better_than(&candidate) {
            neutral_rearrangements = neutral_rearrangements.saturating_add(1);
        } else {
            continue;
        }
        let mut index = 0;
        exploratory.bins.retain(|_| {
            let keep = !selected.contains(&index);
            index += 1;
            keep
        });
        exploratory.bins.extend(rebuilt);
    }
    metrics.iterations = metrics.iterations.saturating_add(attempts);
    metrics.explored_states = metrics.explored_states.saturating_add(placement_calls);
    metrics.notes.push(format!(
        "joint_repair: attempts={attempts}, budget={budget}, \
        neutral_rearrangements={neutral_rearrangements}, placement_calls={placement_calls}, \
        max_items=48, max_bins=4"
    ));
    best.metrics = metrics;
    best
}

/// Greedy joint repack into an existing stock multiset. No stock is opened.
/// O(items * bins) EP calls; caps at the caller bound each EP geometry scan.
fn repack_joint(
    pool: &[&WorkingItem],
    instances: &[ItemInstance3D],
    order: &[usize],
    stock_indices: &[usize],
    problem: &ThreeDProblem,
    scoring: ExtremePointsScoring,
    placement_calls: &mut usize,
) -> Option<Vec<WorkingBin>> {
    let mut states: Vec<_> = stock_indices.iter().map(|&index| BinState::new(index)).collect();
    let mut assigned: Vec<Vec<usize>> = stock_indices.iter().map(|_| Vec::new()).collect();
    for &index in order {
        let mut installed = false;
        for (state, assignment) in states.iter_mut().zip(&mut assigned) {
            *placement_calls = placement_calls.saturating_add(1);
            if try_place_into_bin(
                state,
                &problem.bins[state.bin_index],
                &instances[pool[index].demand_index],
                scoring,
            )
            .is_some()
            {
                assignment.push(index);
                installed = true;
                break;
            }
        }
        if !installed {
            return None;
        }
    }
    let bins = states
        .into_iter()
        .zip(assigned)
        .map(|(state, assignment)| WorkingBin {
            bin_index: state.bin_index,
            items: state
                .placements
                .into_iter()
                .zip(assignment)
                .map(|(placement, index)| {
                    let item = pool[index];
                    WorkingItem {
                        demand_index: item.demand_index,
                        name: item.name.clone(),
                        original_w: item.original_w,
                        original_h: item.original_h,
                        original_d: item.original_d,
                        allowed_rotations: item.allowed_rotations,
                        placement,
                    }
                })
                .collect(),
        })
        .collect();
    Some(bins)
}

/// A placed item inside a working bin. Carries the original
/// (un-rotated) demand dimensions and rotation mask so the
/// neighbourhood can try alternate rotations.
#[derive(Debug, Clone)]
struct WorkingItem {
    demand_index: usize,
    name: String,
    /// Declared width of the originating demand (not yet rotated).
    original_w: u32,
    /// Declared height of the originating demand.
    original_h: u32,
    /// Declared depth of the originating demand.
    original_d: u32,
    allowed_rotations: RotationMask3D,
    placement: Placement3D,
}

impl WorkingItem {
    /// Yield `(rotation, width, height, depth)` for every allowed
    /// rotation, deduplicating extent tuples so cubes and square
    /// cross-sections don't repeat themselves.
    fn orientations(&self) -> Vec<(Rotation3D, u32, u32, u32)> {
        let mut seen: Vec<(u32, u32, u32)> = Vec::with_capacity(6);
        let mut out: Vec<(Rotation3D, u32, u32, u32)> = Vec::with_capacity(6);
        for rotation in self.allowed_rotations.iter() {
            let extents = rotation.apply(self.original_w, self.original_h, self.original_d);
            if seen.contains(&extents) {
                continue;
            }
            seen.push(extents);
            out.push((rotation, extents.0, extents.1, extents.2));
        }
        out
    }
}

/// A working bin: the bin-type index into `problem.bins` and a list
/// of the items currently placed in this particular bin instance.
#[derive(Debug, Clone)]
struct WorkingBin {
    bin_index: usize,
    items: Vec<WorkingItem>,
}

/// Mutable working representation of a partial solution during the
/// local-search improvement phase. `unplaced` is carried through
/// unchanged — local search never picks up or drops items, it only
/// shuffles already-placed ones.
#[derive(Debug, Clone)]
struct WorkingState {
    bins: Vec<WorkingBin>,
    unplaced: Vec<BoxDemand3D>,
}

impl WorkingState {
    /// Reserve exact unplaced demand records before matching ambiguous names.
    /// Failure leaves the incumbent untouched.
    fn from_solution(solution: &ThreeDSolution, problem: &ThreeDProblem) -> Option<Self> {
        let mut remaining: Vec<_> = problem.demands.iter().map(|demand| demand.quantity).collect();
        if !solution.unplaced.is_empty() {
            // Count shortages once, then reserve matching rows in input
            // order. A scan per unplaced copy is quadratic on capped stock.
            fn key(d: &BoxDemand3D) -> (&str, u32, u32, u32, RotationMask3D) {
                (&d.name, d.width, d.height, d.depth, d.allowed_rotations)
            }
            let mut missing = HashMap::new();
            for d in &solution.unplaced {
                // build_solution emits one record per unplaced copy and
                // solution_from_bins consumes the same representation.
                if d.quantity != 1 {
                    return None;
                }
                let n = missing.entry(key(d)).or_insert(0usize);
                *n = n.checked_add(1)?;
            }
            for (d, count) in problem.demands.iter().zip(&mut remaining) {
                if let Some(needed) = missing.get_mut(&key(d)) {
                    let reserved = (*count).min(*needed);
                    *count -= reserved;
                    *needed -= reserved;
                }
            }
            if missing.values().any(|&n| n != 0) {
                return None;
            }
        }
        Self::from_remaining(solution, problem, remaining)
    }

    fn from_remaining(
        solution: &ThreeDSolution,
        problem: &ThreeDProblem,
        mut remaining: Vec<usize>,
    ) -> Option<Self> {
        let mut assigned = Vec::new();
        for p in solution.layouts.iter().flat_map(|layout| &layout.placements) {
            let row = assign_source(p, &problem.demands, &mut remaining, &mut assigned, &mut 0)?;
            assigned.push((row, p));
        }
        let mut sources = assigned.into_iter();
        let mut bins: Vec<WorkingBin> = Vec::with_capacity(solution.layouts.len());
        for layout in &solution.layouts {
            let bin_index = problem.bins.iter().position(|bin| bin.name == layout.bin_name)?;
            let mut items: Vec<WorkingItem> = Vec::with_capacity(layout.placements.len());
            for (demand_index, placement) in sources.by_ref().take(layout.placements.len()) {
                let demand = &problem.demands[demand_index];
                items.push(WorkingItem {
                    demand_index,
                    name: placement.name.clone(),
                    original_w: demand.width,
                    original_h: demand.height,
                    original_d: demand.depth,
                    allowed_rotations: demand.allowed_rotations,
                    placement: placement.clone(),
                });
            }
            bins.push(WorkingBin { bin_index, items });
        }
        Some(Self { bins, unplaced: solution.unplaced.clone() })
    }

    /// Build a [`ThreeDSolution`] snapshot of the current working
    /// state via [`build_solution`]. Returns `None` if
    /// `build_solution` fails.
    fn to_solution(&self, problem: &ThreeDProblem) -> Option<ThreeDSolution> {
        self.solution_from_bins(problem, self.bins.iter())
    }

    /// Build from borrowed bins, including tentative replacements, without copying
    /// the working state. All objective aggregation remains in the shared builder.
    fn solution_from_bins<'a>(
        &self,
        problem: &ThreeDProblem,
        bins: impl Iterator<Item = &'a WorkingBin>,
    ) -> Option<ThreeDSolution> {
        let bin_placements: Vec<(usize, Vec<Placement3D>)> = bins
            .map(|bin| (bin.bin_index, bin.items.iter().map(|it| it.placement.clone()).collect()))
            .collect();
        let unplaced_items = self.unplaced.iter().map(box_demand_to_instance).collect();
        let metrics = SolverMetrics3D::default();
        build_solution(
            "local_search",
            &problem.bins,
            bin_placements,
            unplaced_items,
            metrics,
            false,
        )
        .ok()
    }

    /// Collect all placements in `bin_index` other than `skip_item`.
    fn placements_in_bin_excluding(&self, bin_index: usize, skip_item: usize) -> Vec<Placement3D> {
        self.bins[bin_index]
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, it)| if i == skip_item { None } else { Some(it.placement.clone()) })
            .collect()
    }
}

// Duplicate rows can have different allowed orientations. If a flexible
// row is taken, follow an alternating path to reassign its earlier copy.
// The source name and unrotated dimensions are invariant along this path.
// Hence a rotation identifies a whole class of interchangeable placements.
// Only a conflict scans previous copies, at most once per rotation.
fn assign_source(
    p: &Placement3D,
    rows: &[BoxDemand3D],
    remaining: &mut [usize],
    assigned: &mut [(usize, &Placement3D)],
    seen: &mut u8,
) -> Option<usize> {
    // The initial search starts with an empty set. Recursive calls below
    // select only unvisited rotations, so each step marks a new rotation.
    *seen |= 1 << p.rotation.bit();
    if let Some(i) = rows
        .iter()
        .enumerate()
        .position(|(i, d)| remaining[i] > 0 && placement_matches_demand(p, d))
    {
        remaining[i] -= 1;
        return Some(i);
    }
    while let Some((slot, &(i, other))) = assigned.iter().enumerate().find(|(_, (i, other))| {
        *seen & (1 << other.rotation.bit()) == 0 && placement_matches_demand(p, &rows[*i])
    }) {
        if let Some(replacement) = assign_source(other, rows, remaining, assigned, seen) {
            assigned[slot].0 = replacement;
            return Some(i);
        }
    }
    None
}

fn placement_matches_demand(placement: &Placement3D, demand: &BoxDemand3D) -> bool {
    if placement.name != demand.name || !demand.allowed_rotations.contains(placement.rotation) {
        return false;
    }
    let (width, height, depth) =
        placement.rotation.apply(demand.width, demand.height, demand.depth);
    (placement.width, placement.height, placement.depth) == (width, height, depth)
}

/// Translate a [`BoxDemand3D`] back into an
/// [`ItemInstance3D`] for
/// `build_solution`'s unplaced-list input.
fn box_demand_to_instance(demand: &BoxDemand3D) -> super::model::ItemInstance3D {
    super::model::ItemInstance3D {
        demand_index: 0,
        name: demand.name.clone(),
        width: demand.width,
        height: demand.height,
        depth: demand.depth,
        allowed_rotations: demand.allowed_rotations,
    }
}

/// Collect the extreme points of a bin given its current placements.
///
/// This is a simplified version of the EP projector: it returns
/// `(0, 0, 0)` plus, for every placed box, its three "far-face"
/// corners `(x + w, y, z)`, `(x, y + h, z)`, and `(x, y, z + d)`.
/// That is not a full EP lattice but it is a superset sufficient for
/// local search: the original placement was feasible, so any
/// improvement move either reaches the destination via one of these
/// anchor points or is at least as good under another anchor the FFD
/// seed already explored.
fn candidate_extreme_points(placements: &[Placement3D], bin: &Bin3D) -> Vec<(u32, u32, u32)> {
    let mut eps = Vec::with_capacity(1 + 3 * placements.len());
    eps.push((0, 0, 0));
    for placement in placements {
        let x_end = placement.x.saturating_add(placement.width);
        let y_end = placement.y.saturating_add(placement.height);
        let z_end = placement.z.saturating_add(placement.depth);
        // A box has positive extents, so a point on a far face
        // cannot anchor a feasible move.
        if x_end < bin.width {
            eps.push((x_end, placement.y, placement.z));
        }
        if y_end < bin.height {
            eps.push((placement.x, y_end, placement.z));
        }
        if z_end < bin.depth {
            eps.push((placement.x, placement.y, z_end));
        }
    }
    eps.sort_unstable();
    eps.dedup();
    eps
}

fn working_bin_used_volumes(working: &WorkingState) -> Vec<u64> {
    working
        .bins
        .iter()
        .map(|bin| {
            bin.items
                .iter()
                .map(|it| volume_u64(it.placement.width, it.placement.height, it.placement.depth))
                .sum()
        })
        .collect()
}

/// Lightweight `O(B log B)` pre-filter matching `build_solution`'s layout sort
/// and cost summation order before cloning `WorkingState` or placements.
fn ranking_could_improve(
    working: &WorkingState,
    problem: &ThreeDProblem,
    used_volumes: &[u64],
    current_best: &ThreeDSolution,
    updates: [(usize, u64); 2],
    empties_first: bool,
) -> bool {
    let [(bin_a, new_used_a), (bin_b, new_used_b)] = updates;
    let mut entries: Vec<(u64, &str, f64)> = working
        .bins
        .iter()
        .enumerate()
        .filter(|&(idx, _)| !(empties_first && idx == bin_a))
        .map(|(idx, bin)| {
            let used = if idx == bin_a {
                new_used_a
            } else if idx == bin_b {
                new_used_b
            } else {
                used_volumes[idx]
            };
            let stock = &problem.bins[bin.bin_index];
            (used, stock.name.as_str(), stock.cost)
        })
        .collect();
    entries.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(b.1)));
    let total_cost: f64 = entries.iter().map(|entry| entry.2).sum();
    if !total_cost.is_finite() {
        return false;
    }
    if empties_first {
        return true;
    }
    total_cost.total_cmp(&current_best.total_cost).is_lt()
}

/// When a move must empty its source, only singletons small enough
/// for at least one destination can improve the solution.
fn try_move_once(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
    current_best: &ThreeDSolution,
    must_empty: bool,
) -> Option<ThreeDSolution> {
    let used_volumes = working_bin_used_volumes(working);
    let free_volumes: Vec<u64> = working
        .bins
        .iter()
        .zip(&used_volumes)
        .map(|(bin, &used)| {
            let stock = &problem.bins[bin.bin_index];
            volume_u64(stock.width, stock.height, stock.depth).saturating_sub(used)
        })
        .collect();
    let max_free = free_volumes.iter().copied().max()?;
    let bin_count = working.bins.len();
    type DstCacheEntry = (Vec<Placement3D>, Vec<(u32, u32, u32)>);
    let mut dst_cache: Vec<Option<DstCacheEntry>> = vec![None; bin_count];
    for src_bin in 0..bin_count {
        let item_count = working.bins[src_bin].items.len();
        if must_empty && item_count != 1 {
            continue;
        }
        let empties_src = item_count == 1;
        for src_item in 0..item_count {
            let item_snapshot = &working.bins[src_bin].items[src_item];
            let item_vol = volume_u64(
                item_snapshot.original_w,
                item_snapshot.original_h,
                item_snapshot.original_d,
            );
            if item_vol > max_free {
                continue;
            }
            for dst_bin in 0..bin_count {
                if dst_bin == src_bin || item_vol > free_volumes[dst_bin] {
                    continue;
                }
                if !ranking_could_improve(
                    working,
                    problem,
                    &used_volumes,
                    current_best,
                    [
                        (src_bin, used_volumes[src_bin].saturating_sub(item_vol)),
                        (dst_bin, used_volumes[dst_bin].saturating_add(item_vol)),
                    ],
                    empties_src,
                ) {
                    continue;
                }
                let dst_bin_type = &problem.bins[working.bins[dst_bin].bin_index];
                let (dst_placements, eps) = &*dst_cache[dst_bin].get_or_insert_with(|| {
                    let placements: Vec<Placement3D> =
                        working.bins[dst_bin].items.iter().map(|it| it.placement.clone()).collect();
                    let eps = candidate_extreme_points(&placements, dst_bin_type);
                    (placements, eps)
                });
                for (rotation, w, h, d) in item_snapshot.orientations() {
                    for &(ex, ey, ez) in eps {
                        if !placement_feasible(
                            ex,
                            ey,
                            ez,
                            w,
                            h,
                            d,
                            dst_bin_type.width,
                            dst_bin_type.height,
                            dst_bin_type.depth,
                            dst_placements,
                        ) {
                            continue;
                        }
                        // Tentatively apply the move.
                        let mut trial = working.clone();
                        let moved_item = trial.bins[src_bin].items.swap_remove(src_item);
                        let new_placement = Placement3D {
                            name: moved_item.name.clone(),
                            x: ex,
                            y: ey,
                            z: ez,
                            width: w,
                            height: h,
                            depth: d,
                            rotation,
                        };
                        trial.bins[dst_bin]
                            .items
                            .push(WorkingItem { placement: new_placement, ..moved_item });
                        // Drop any bin that became empty. `ranking_could_improve`
                        // already verified that the sorted cost sum is finite and
                        // strictly improves on `current_best`.
                        trial.bins.retain(|bin| !bin.items.is_empty());
                        let snapshot = trial.to_solution(problem)?;
                        *working = trial;
                        return Some(snapshot);
                    }
                }
            }
        }
    }
    None
}

/// Attempt a single improving *swap* across pairs of items in
/// different bins.
fn try_swap_once(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
    current_best: &ThreeDSolution,
) -> Option<ThreeDSolution> {
    let used_volumes = working_bin_used_volumes(working);
    let bin_count = working.bins.len();
    for bin_a in 0..bin_count {
        for bin_b in (bin_a + 1)..bin_count {
            let items_a = working.bins[bin_a].items.len();
            let items_b = working.bins[bin_b].items.len();
            for ia in 0..items_a {
                for ib in 0..items_b {
                    if let Some(snapshot) = try_apply_swap_with_volumes(
                        working,
                        problem,
                        current_best,
                        &used_volumes,
                        (bin_a, ia),
                        (bin_b, ib),
                    ) {
                        return Some(snapshot);
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
fn try_apply_swap(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
    current_best: &ThreeDSolution,
    bin_a: usize,
    ia: usize,
    bin_b: usize,
    ib: usize,
) -> Option<ThreeDSolution> {
    let used_volumes = working_bin_used_volumes(working);
    try_apply_swap_with_volumes(
        working,
        problem,
        current_best,
        &used_volumes,
        (bin_a, ia),
        (bin_b, ib),
    )
}

fn try_apply_swap_with_volumes(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
    current_best: &ThreeDSolution,
    used_volumes: &[u64],
    (bin_a, ia): (usize, usize),
    (bin_b, ib): (usize, usize),
) -> Option<ThreeDSolution> {
    let item_a = &working.bins[bin_a].items[ia];
    let item_b = &working.bins[bin_b].items[ib];
    let vol_a = volume_u64(item_a.original_w, item_a.original_h, item_a.original_d);
    let vol_b = volume_u64(item_b.original_w, item_b.original_h, item_b.original_d);
    if vol_a == vol_b {
        return None;
    }
    let bin_a_type = &problem.bins[working.bins[bin_a].bin_index];
    let bin_b_type = &problem.bins[working.bins[bin_b].bin_index];
    let new_used_a = used_volumes[bin_a].saturating_sub(vol_a).saturating_add(vol_b);
    let new_used_b = used_volumes[bin_b].saturating_sub(vol_b).saturating_add(vol_a);
    if new_used_a > volume_u64(bin_a_type.width, bin_a_type.height, bin_a_type.depth)
        || new_used_b > volume_u64(bin_b_type.width, bin_b_type.height, bin_b_type.depth)
    {
        return None;
    }
    if !ranking_could_improve(
        working,
        problem,
        used_volumes,
        current_best,
        [(bin_a, new_used_a), (bin_b, new_used_b)],
        false,
    ) {
        return None;
    }
    let item_a = item_a.clone();
    let item_b = item_b.clone();

    // Placements around the swap target (without the outgoing item).
    let others_a: Vec<Placement3D> = working.placements_in_bin_excluding(bin_a, ia);
    let others_b: Vec<Placement3D> = working.placements_in_bin_excluding(bin_b, ib);

    // Anchor point = upper-left-near corner of the item being evicted.
    let anchor_a = (item_a.placement.x, item_a.placement.y, item_a.placement.z);
    let anchor_b = (item_b.placement.x, item_b.placement.y, item_b.placement.z);

    for (rot_b_into_a, w_b, h_b, d_b) in item_b.orientations() {
        if !placement_feasible(
            anchor_a.0,
            anchor_a.1,
            anchor_a.2,
            w_b,
            h_b,
            d_b,
            bin_a_type.width,
            bin_a_type.height,
            bin_a_type.depth,
            &others_a,
        ) {
            continue;
        }
        for (rot_a_into_b, w_a, h_a, d_a) in item_a.orientations() {
            if !placement_feasible(
                anchor_b.0,
                anchor_b.1,
                anchor_b.2,
                w_a,
                h_a,
                d_a,
                bin_b_type.width,
                bin_b_type.height,
                bin_b_type.depth,
                &others_b,
            ) {
                continue;
            }
            // Each feasibility check already tested the incoming item
            // against every placement left in its destination bin.
            let new_a = Placement3D {
                name: item_b.name.clone(),
                x: anchor_a.0,
                y: anchor_a.1,
                z: anchor_a.2,
                width: w_b,
                height: h_b,
                depth: d_b,
                rotation: rot_b_into_a,
            };
            let new_b = Placement3D {
                name: item_a.name.clone(),
                x: anchor_b.0,
                y: anchor_b.1,
                z: anchor_b.2,
                width: w_a,
                height: h_a,
                depth: d_a,
                rotation: rot_a_into_b,
            };
            let mut trial = working.clone();
            trial.bins[bin_a].items[ia] = WorkingItem {
                demand_index: item_b.demand_index,
                name: item_b.name.clone(),
                original_w: item_b.original_w,
                original_h: item_b.original_h,
                original_d: item_b.original_d,
                allowed_rotations: item_b.allowed_rotations,
                placement: new_a,
            };
            trial.bins[bin_b].items[ib] = WorkingItem {
                demand_index: item_a.demand_index,
                name: item_a.name.clone(),
                original_w: item_a.original_w,
                original_h: item_a.original_h,
                original_d: item_a.original_d,
                allowed_rotations: item_a.allowed_rotations,
                placement: new_b,
            };
            // `ranking_could_improve` already verified that the sorted cost sum
            // is finite and strictly improves on `current_best`.
            let snapshot = trial.to_solution(problem)?;
            *working = trial;
            return Some(snapshot);
        }
    }
    None
}

/// Empty the least-used bin by relocating every item. The calling pass
/// has at least two bins. A successful evacuation preserves every demand
/// and strictly reduces the bin count, so it always improves the incumbent.
fn try_bin_elimination(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
) -> Option<ThreeDSolution> {
    // Pick the bin with the smallest total placement volume.
    let target = working
        .bins
        .iter()
        .enumerate()
        .min_by_key(|(_, bin)| {
            bin.items
                .iter()
                .map(|it| volume_u64(it.placement.width, it.placement.height, it.placement.depth))
                .sum::<u64>()
        })
        .map(|(idx, _)| idx);
    let target_bin = target?;
    // The move pass already tried every destination for each singleton.
    if working.bins[target_bin].items.len() == 1 {
        return None;
    }

    // Tentatively work on a clone: if all items from the target bin
    // can be relocated elsewhere, commit the clone.
    let mut trial = working.clone();
    let items_to_move: Vec<WorkingItem> = std::mem::take(&mut trial.bins[target_bin].items);
    let mut destinations: Vec<Option<Destination>> = trial.bins.iter().map(|_| None).collect();

    for item in items_to_move {
        let placed = relocate_item_into_any_other_bin(
            &mut trial,
            problem,
            target_bin,
            &item,
            &mut destinations,
        );
        if !placed {
            // Relocation failed: abandon the trial.
            return None;
        }
    }

    // All items moved — remove the now-empty target bin.
    trial.bins.swap_remove(target_bin);
    let snapshot = trial.to_solution(problem)?;
    *working = trial;
    Some(snapshot)
}

/// A bin's placements and anchors, kept until something is placed in it.
struct Destination {
    placements: Vec<Placement3D>,
    eps: Vec<(u32, u32, u32)>,
    free_volume: u64,
}

impl Destination {
    fn new(bin: &WorkingBin, stock: &Bin3D) -> Self {
        let placements: Vec<_> = bin.items.iter().map(|it| it.placement.clone()).collect();
        let used: u64 = placements.iter().map(|p| volume_u64(p.width, p.height, p.depth)).sum();
        Self {
            eps: candidate_extreme_points(&placements, stock),
            free_volume: volume_u64(stock.width, stock.height, stock.depth).saturating_sub(used),
            placements,
        }
    }
}

/// Find any feasible `(destination bin, extreme point, rotation)` for
/// `item` excluding `skip_bin`, and install it there. Returns `true`
/// on success.
fn relocate_item_into_any_other_bin(
    working: &mut WorkingState,
    problem: &ThreeDProblem,
    skip_bin: usize,
    item: &WorkingItem,
    destinations: &mut [Option<Destination>],
) -> bool {
    let volume = volume_u64(item.original_w, item.original_h, item.original_d);
    let bin_count = working.bins.len();
    for dst_bin in 0..bin_count {
        if dst_bin == skip_bin {
            continue;
        }
        let dst_bin_type = &problem.bins[working.bins[dst_bin].bin_index];
        let destination = destinations[dst_bin]
            .get_or_insert_with(|| Destination::new(&working.bins[dst_bin], dst_bin_type));
        if volume > destination.free_volume {
            continue;
        }
        for (rotation, w, h, d) in item.orientations() {
            for &(ex, ey, ez) in &destination.eps {
                if placement_feasible(
                    ex,
                    ey,
                    ez,
                    w,
                    h,
                    d,
                    dst_bin_type.width,
                    dst_bin_type.height,
                    dst_bin_type.depth,
                    &destination.placements,
                ) {
                    let new_placement = Placement3D {
                        name: item.name.clone(),
                        x: ex,
                        y: ey,
                        z: ez,
                        width: w,
                        height: h,
                        depth: d,
                        rotation,
                    };
                    working.bins[dst_bin].items.push(WorkingItem {
                        demand_index: item.demand_index,
                        name: item.name.clone(),
                        original_w: item.original_w,
                        original_h: item.original_h,
                        original_d: item.original_d,
                        allowed_rotations: item.allowed_rotations,
                        placement: new_placement,
                    });
                    destinations[dst_bin] = None;
                    return true;
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDAlgorithm};

    fn options_with_seed(seed: u64) -> ThreeDOptions {
        ThreeDOptions {
            algorithm: ThreeDAlgorithm::LocalSearch,
            multistart_runs: 2,
            improvement_rounds: 4,
            seed: Some(seed),
            ..ThreeDOptions::default()
        }
    }

    fn trivial_problem() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 4,
                height: 4,
                depth: 4,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        }
    }

    fn multi_bin_problem() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 5,
                height: 5,
                depth: 5,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "cube".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 3,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        }
    }

    #[test]
    fn joint_repair_many_bin_neutral_trials_preserve_incumbent_and_cost_bits() {
        let mut problem = multi_bin_problem();
        problem.bins[0].name = format!("a-{}", "stock".repeat(800));
        problem.bins[0].cost = 0.1;
        problem.bins[0].quantity = Some(64);
        let mut second = problem.bins[0].clone();
        second.name = format!("b-{}", "stock".repeat(800));
        second.cost = 0.2;
        problem.bins.push(second);
        problem.demands[0].name = "demand".repeat(700);
        problem.demands[0].quantity = 128;
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            multistart_runs: 2,
            improvement_rounds: 4,
            seed: Some(7),
            ..ThreeDOptions::default()
        };
        let baseline = crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
        assert_eq!(baseline.bin_count, 128);
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let repaired = repair_target_bins(baseline.clone(), &problem, &options);
            eprintln!("many-bin neutral repair: {:?}", started.elapsed());
            assert_eq!(repaired.layouts, baseline.layouts);
            assert_eq!(repaired.total_cost.to_bits(), baseline.total_cost.to_bits());
            assert!(
                repaired
                    .metrics
                    .notes
                    .iter()
                    .any(|note| { note.contains("neutral_rearrangements=8,") })
            );
            assert_joint_geometry(&problem, &repaired);
        }
    }

    #[test]
    fn joint_repair_eliminates_a_bin_after_repacking_destinations() {
        let problem = joint_repair_problem();
        let options = options_with_seed(7);
        let baseline = solve_local_search(&problem, &options).expect("baseline");
        assert_eq!(baseline.bin_count, 3, "frozen destinations leave one unit each");
        let first_only =
            ThreeDOptions { multistart_runs: 1, improvement_rounds: 1, ..options.clone() };
        let first =
            crate::three_d::solve_3d_repaired(problem.clone(), first_only).expect("first attempt");
        assert_eq!(first.bin_count, 3, "one sorted reconstruction stays trapped");
        let repaired = crate::three_d::solve_3d_repaired(problem.clone(), options).expect("repair");
        assert_eq!(repaired.bin_count, 2, "joint repair must rebuild 6+2+2 and 5+3+2");
        assert_joint_geometry(&problem, &repaired);
    }

    #[test]
    fn joint_repair_seeded_diversification_and_non_regression() {
        let problem = joint_repair_problem();
        let mut layouts = BTreeSet::new();
        for seed in 0..16 {
            let options = ThreeDOptions {
                algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
                multistart_runs: 4,
                improvement_rounds: 8,
                seed: Some(seed),
                ..ThreeDOptions::default()
            };
            let baseline =
                crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
            let repaired = crate::three_d::solve_3d_repaired(problem.clone(), options.clone())
                .expect("repair");
            assert!(!baseline.is_better_than(&repaired));
            assert_eq!(repaired.bin_count, 2);
            assert_joint_geometry(&problem, &repaired);
            assert_eq!(
                repaired,
                crate::three_d::solve_3d_repaired(problem.clone(), options).expect("repeat")
            );
            assert!(
                repaired.metrics.explored_states
                    <= baseline.metrics.explored_states + 32 * 2 * 48 * 4
            );
            layouts.extend([serde_json::to_string(&repaired.layouts).expect("layouts")]);
        }
        assert!(layouts.len() > 1, "different seeds must explore distinct feasible layouts");
    }

    #[test]
    fn joint_repair_work_cap_and_zero_rounds() {
        let problem = joint_repair_problem();
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            multistart_runs: usize::MAX,
            improvement_rounds: usize::MAX,
            seed: Some(7),
            ..ThreeDOptions::default()
        };
        let baseline = crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
        let repaired =
            crate::three_d::solve_3d_repaired(problem.clone(), options.clone()).expect("repair");
        assert!(
            repaired.metrics.explored_states
                <= baseline.metrics.explored_states + 1024 * 2 * 48 * 4
        );
        assert!(repaired.metrics.iterations <= baseline.metrics.iterations + 1024);
        assert_joint_geometry(&problem, &repaired);
        let zero = ThreeDOptions { improvement_rounds: 0, ..options };
        assert_eq!(
            crate::three_d::solve_3d_repaired(problem.clone(), zero.clone()).expect("disabled"),
            crate::three_d::solve_3d(problem, zero).expect("seed")
        );
    }

    #[test]
    fn joint_repair_preserves_rotation_masks_and_inventory_summaries() {
        let mut problem = joint_repair_problem();
        problem.bins[0].quantity = Some(3);
        for demand in &mut problem.demands {
            demand.height = demand.width;
            demand.width = 1;
            demand.allowed_rotations = RotationMask3D::YXZ;
        }
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            seed: Some(7),
            multistart_runs: 4,
            improvement_rounds: 8,
            ..ThreeDOptions::default()
        };
        let repaired = crate::three_d::solve_3d_repaired(problem.clone(), options).expect("repair");
        assert_eq!(repaired.bin_count, 2);
        assert_joint_geometry(&problem, &repaired);
        assert_eq!(repaired.bin_requirements.len(), 1);
        assert_eq!(repaired.bin_requirements[0].used_quantity, 2);
        assert_eq!(repaired.bin_requirements[0].available_quantity, Some(3));
    }

    #[test]
    fn joint_repair_skips_guillotine_required_and_large_neighborhoods() {
        let problem = joint_repair_problem();
        let options = ThreeDOptions {
            guillotine_required: true,
            multistart_runs: 1,
            improvement_rounds: 1,
            ..ThreeDOptions::default()
        };
        let baseline = crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
        assert!(baseline.guillotine);
        assert_eq!(baseline, crate::three_d::solve_3d_repaired(problem, options).expect("skip"));
        let mut large = multi_bin_problem();
        large.bins[0].width = 200;
        large.demands[0].quantity = 80;
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            multistart_runs: 1,
            improvement_rounds: 1,
            ..ThreeDOptions::default()
        };
        let baseline = crate::three_d::solve_3d(large.clone(), options.clone()).expect("seed");
        let repaired =
            crate::three_d::solve_3d_repaired(large.clone(), options).expect("skip large");
        assert_eq!(baseline.layouts, repaired.layouts);
        assert_eq!(baseline.metrics.explored_states, repaired.metrics.explored_states);
        assert_joint_geometry(&large, &repaired);
    }

    #[test]
    fn joint_repair_validates_and_preserves_unplaced_demand() {
        let mut problem = joint_repair_problem();
        problem.bins[0].quantity = Some(1);
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            ..ThreeDOptions::default()
        };
        let baseline = crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
        assert!(!baseline.unplaced.is_empty());
        assert_eq!(
            baseline,
            crate::three_d::solve_3d_repaired(problem.clone(), options.clone()).expect("repair")
        );
        problem.bins[0].width = 0;
        assert!(matches!(
            crate::three_d::solve_3d_repaired(problem, options),
            Err(crate::BinPackingError::InvalidInput(_))
        ));
    }

    #[test]
    fn joint_repair_mixed_three_dimensional_geometry() {
        for rotations in [RotationMask3D::XYZ, RotationMask3D::ALL] {
            for seed in 0..8 {
                let problem = ThreeDProblem {
                    bins: vec![
                        Bin3D {
                            name: "stock_a".into(),
                            width: 9,
                            height: 8,
                            depth: 7,
                            cost: 1.2,
                            quantity: Some(8),
                        },
                        Bin3D {
                            name: "stock_b".into(),
                            width: 7,
                            height: 9,
                            depth: 8,
                            cost: 0.8,
                            quantity: Some(8),
                        },
                    ],
                    demands: [(6, 3, 2), (2, 5, 4), (4, 3, 3), (3, 2, 6), (2, 2, 2)]
                        .into_iter()
                        .map(|(width, height, depth)| BoxDemand3D {
                            name: "same".into(),
                            width,
                            height,
                            depth,
                            quantity: 2,
                            allowed_rotations: rotations,
                        })
                        .collect(),
                };
                let options = ThreeDOptions {
                    algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
                    multistart_runs: 2,
                    improvement_rounds: 4,
                    seed: Some(seed),
                    ..ThreeDOptions::default()
                };
                let baseline =
                    crate::three_d::solve_3d(problem.clone(), options.clone()).expect("seed");
                let repaired =
                    crate::three_d::solve_3d_repaired(problem.clone(), options).expect("repair");
                assert!(!baseline.is_better_than(&repaired));
                assert_joint_geometry(&problem, &repaired);
            }
        }
    }

    #[test]
    fn joint_repair_reserves_duplicate_name_unplaced_identity() {
        let mut problem = trivial_problem();
        problem.demands[0].name = "same".into();
        problem.demands[0].width = 1;
        problem.demands[0].height = 1;
        problem.demands[0].depth = 1;
        problem.demands[0].allowed_rotations = RotationMask3D::XYZ;
        let strict = problem.demands[0].clone();
        let mut flexible = strict.clone();
        flexible.allowed_rotations = RotationMask3D::ALL;
        flexible.quantity = 2;
        problem.demands.push(flexible);
        let placement = Placement3D {
            name: "same".into(),
            x: 0,
            y: 0,
            z: 0,
            width: 1,
            height: 1,
            depth: 1,
            rotation: Rotation3D::Xyz,
        };
        let initial = build_solution(
            "fixture",
            &problem.bins,
            vec![(0, vec![placement.clone()]), (0, vec![placement])],
            vec![box_demand_to_instance(&strict)],
            SolverMetrics3D::default(),
            false,
        )
        .expect("fixture");
        let working = WorkingState::from_solution(&initial, &problem).expect("decompose");
        assert!(
            working.bins.iter().flat_map(|bin| &bin.items).all(|item| item.demand_index == 1),
            "the sole strict demand is already represented by unplaced"
        );
    }

    #[test]
    fn joint_repair_measurement() {
        let problem = joint_repair_problem();
        let options = options_with_seed(7);
        let start = std::time::Instant::now();
        let baseline =
            crate::three_d::solve_3d(problem.clone(), options.clone()).expect("baseline");
        let baseline_us = start.elapsed().as_micros();
        let start = std::time::Instant::now();
        let repaired = crate::three_d::solve_3d_repaired(problem.clone(), options).expect("repair");
        eprintln!(
            "joint repair bins {}->{} baseline_us={} repaired_us={} notes={:?}",
            baseline.bin_count,
            repaired.bin_count,
            baseline_us,
            start.elapsed().as_micros(),
            repaired.metrics.notes
        );
        assert_eq!((baseline.bin_count, repaired.bin_count), (3, 2));
        assert_joint_geometry(&problem, &repaired);
    }

    fn joint_repair_problem() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "strip".into(),
                width: 10,
                height: 1,
                depth: 1,
                cost: 1.0,
                quantity: None,
            }],
            // Repeated names with different dimensions must retain demand identity.
            demands: [6, 5, 3, 2]
                .into_iter()
                .map(|width| BoxDemand3D {
                    name: "same".into(),
                    width,
                    height: 1,
                    depth: 1,
                    quantity: if width == 2 { 3 } else { 1 },
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .collect(),
        }
    }

    fn assert_joint_geometry(problem: &ThreeDProblem, solution: &ThreeDSolution) {
        assert!(solution.unplaced.is_empty());
        let mut remaining: Vec<_> = problem.demands.iter().map(|d| d.quantity).collect();
        let mut inventory = vec![0usize; problem.bins.len()];
        for layout in &solution.layouts {
            let bin_index =
                problem.bins.iter().position(|b| b.name == layout.bin_name).expect("known bin");
            let bin = &problem.bins[bin_index];
            inventory[bin_index] += 1;
            assert_eq!(
                (layout.width, layout.height, layout.depth),
                (bin.width, bin.height, bin.depth)
            );
            for (i, p) in layout.placements.iter().enumerate() {
                let demand_index = problem
                    .demands
                    .iter()
                    .enumerate()
                    .position(|(j, d)| {
                        remaining[j] > 0
                            && d.name == p.name
                            && d.allowed_rotations.contains(p.rotation)
                            && p.rotation.apply(d.width, d.height, d.depth)
                                == (p.width, p.height, p.depth)
                    })
                    .expect("distinct remaining demand instance");
                remaining[demand_index] -= 1;
                assert!(u64::from(p.x) + u64::from(p.width) <= u64::from(bin.width));
                assert!(u64::from(p.y) + u64::from(p.height) <= u64::from(bin.height));
                assert!(u64::from(p.z) + u64::from(p.depth) <= u64::from(bin.depth));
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
        assert!(remaining.iter().all(|&q| q == 0));
        for (bin, used) in problem.bins.iter().zip(inventory) {
            assert!(bin.quantity.is_none_or(|available| used <= available));
        }
    }

    #[test]
    fn local_search_trivial_fit() {
        let problem = trivial_problem();
        let options = options_with_seed(1);
        let solution = solve_local_search(&problem, &options).expect("solve");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
    }

    #[test]
    fn local_search_opens_multiple_bins_when_required() {
        let problem = multi_bin_problem();
        let options = options_with_seed(42);
        let solution = solve_local_search(&problem, &options).expect("solve");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 3);
        assert_eq!(solution.metrics.iterations, 0, "no free volume");
    }

    #[test]
    fn local_search_stops_after_a_deterministic_stall() {
        let mut problem = multi_bin_problem();
        problem.bins[0].width = 9;
        let mut options = options_with_seed(7);
        options.multistart_runs = 100;
        let result = solve_local_search(&problem, &options).expect("solve");
        assert_eq!(result.bin_count, 3);
        assert_eq!(result.metrics.iterations, 1);
        options.improvement_rounds = 0;
        let disabled = solve_local_search(&problem, &options).expect("disabled");
        assert_eq!(disabled.metrics.iterations, 0);
        assert_eq!(disabled.layouts, result.layouts);
    }

    fn strip_placement(name: &str, x: u32, width: u32) -> Placement3D {
        Placement3D {
            name: name.into(),
            x,
            y: 0,
            z: 0,
            width,
            height: 1,
            depth: 1,
            rotation: Rotation3D::Xyz,
        }
    }

    #[test]
    fn local_search_moves_a_whole_bin_at_the_volume_limit() {
        let mut problem = joint_repair_problem();
        problem.demands.retain(|d| d.width == 6 || d.width == 2);
        problem.demands[1].quantity = 2;
        let seed = build_solution(
            "fixture",
            &problem.bins,
            vec![
                (0, vec![strip_placement("same", 0, 6)]),
                (0, vec![strip_placement("same", 0, 2), strip_placement("same", 3, 2)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        // Leave neither a 6-wide gap for the singleton nor enough space for
        // an alternate first move. Both smaller items must move together.
        let (candidate, passes) = improve_passes(&seed, &problem, 4);
        let solution = candidate.expect("evacuate second bin");
        assert_eq!((passes, solution.bin_count), (1, 1));
        assert_eq!(solution.layouts[0].placements[0].width, 6);
        assert_joint_geometry(&problem, &solution);
    }

    #[test]
    fn shortage_reservations_span_duplicate_rows_in_input_order() {
        let mut p = multi_bin_problem();
        p.bins[0].quantity = Some(2);
        let cube = BoxDemand3D { quantity: 1, ..p.demands[0].clone() };
        p.demands = vec![cube; 1024];
        let mut seed = solve_first_fit_decreasing_volume(&p, &options_with_seed(0)).expect("seed");
        assert_eq!(seed.unplaced.len(), 1022);
        let state = WorkingState::from_solution(&seed, &p).expect("reserve duplicates");
        assert_eq!(state.bins[0].items[0].demand_index, 1022);
        assert_eq!(state.bins[1].items[0].demand_index, 1023);
        seed.unplaced[0].quantity = 2;
        assert!(WorkingState::from_solution(&seed, &p).is_none());
        seed.unplaced[0].quantity = 1;
        seed.unplaced[0].name = "unknown".into();
        assert!(WorkingState::from_solution(&seed, &p).is_none());
    }

    #[test]
    fn reassigns_a_flexible_row_when_only_it_allows_a_later_rotation() {
        let mut p = trivial_problem();
        let flexible = &mut p.demands[0];
        (flexible.width, flexible.height, flexible.depth) = (1, 2, 3);
        flexible.allowed_rotations = RotationMask3D::ALL;
        let strict = BoxDemand3D { allowed_rotations: RotationMask3D::XYZ, ..flexible.clone() };
        p.demands.push(strict);
        let a = Placement3D {
            name: p.demands[0].name.clone(),
            x: 0,
            y: 0,
            z: 0,
            width: 1,
            height: 2,
            depth: 3,
            rotation: Rotation3D::Xyz,
        };
        let b = Placement3D { x: 1, width: 3, depth: 1, rotation: Rotation3D::Zyx, ..a.clone() };
        let seed = build_solution(
            "fixture",
            &p.bins,
            vec![(0, vec![a, b])],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        let state = WorkingState::from_solution(&seed, &p).expect("augment matching");
        assert_eq!(state.bins[0].items[0].demand_index, 1);
        assert_eq!(state.bins[0].items[1].demand_index, 0);
    }

    #[test]
    fn local_search_respects_unplaced_rotation_masks_when_moving_singletons() {
        let mut problem = trivial_problem();
        let bin = &mut problem.bins[0];
        (bin.width, bin.height, bin.depth) = (3, 2, 1);
        let item = &mut problem.demands[0];
        (item.width, item.height, item.depth) = (1, 2, 1);
        let mut strict = item.clone();
        strict.allowed_rotations = RotationMask3D::XYZ;
        problem.demands.push(strict);
        problem.demands.push(BoxDemand3D {
            name: "blocker".into(),
            width: 3,
            height: 1,
            depth: 1,
            quantity: 1,
            allowed_rotations: RotationMask3D::XYZ,
        });
        // Only the 2×1 rotation fits above the blocker. The first demand
        // permits that rotation but may already be accounted for as unplaced.
        for unplaced in [0, 1] {
            let seed = build_solution(
                "fixture",
                &problem.bins,
                vec![
                    (0, vec![strip_placement("blocker", 0, 3)]),
                    (0, vec![Placement3D { height: 2, ..strip_placement("a", 0, 1) }]),
                ],
                vec![box_demand_to_instance(&problem.demands[unplaced])],
                SolverMetrics3D::default(),
                false,
            )
            .expect("seed");
            let (candidate, _) = improve_passes(&seed, &problem, 1);
            if unplaced == 0 {
                assert!(candidate.is_none(), "the placed copy cannot rotate");
            } else {
                let moved = candidate.expect("rotate the flexible singleton");
                assert_eq!(moved.bin_count, 1);
                assert_eq!(moved.unplaced, seed.unplaced);
                assert_eq!(moved.layouts[0].placements[1].width, 2);
            }
        }
    }

    #[test]
    fn local_search_preserves_mixed_price_rounding_order() {
        let mut problem = joint_repair_problem();
        let expensive = (1u64 << 53) as f64;
        problem.bins[0].width = 8;
        problem.bins.push(Bin3D {
            name: "expensive".into(),
            width: 10,
            cost: expensive,
            ..problem.bins[0].clone()
        });
        for (demand, width) in problem.demands.iter_mut().zip([4, 4, 7, 6]) {
            demand.width = width;
            demand.quantity = 1;
        }
        let seed = build_solution(
            "fixture",
            &problem.bins,
            vec![
                (0, vec![strip_placement("same", 0, 4), strip_placement("same", 4, 4)]),
                (0, vec![strip_placement("same", 0, 7)]),
                (1, vec![strip_placement("same", 0, 6)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        // Sorting by used volume changes (1 + 1) + 2^53 to (2^53 + 1) + 1.
        let (candidate, _) = improve_passes(&seed, &problem, 1);
        let moved = candidate.expect("cost improved by reordering");
        assert_eq!(moved.bin_count, seed.bin_count);
        assert_eq!(moved.total_waste_volume, seed.total_waste_volume);
        assert_eq!(seed.total_cost, expensive + 2.0);
        assert_eq!(moved.total_cost, expensive);
        assert_joint_geometry(&problem, &moved);
    }

    #[test]
    fn local_search_algorithm_name_is_local_search() {
        let problem = trivial_problem();
        let options = options_with_seed(7);
        let solution = solve_local_search(&problem, &options).expect("solve");
        assert_eq!(solution.algorithm, "local_search");
    }

    #[test]
    fn local_search_never_regresses_versus_ffd_seed() {
        // Hand-crafted workload with mixed box shapes so the initial
        // FFD seed is unlikely to be an immediate local optimum.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![
                BoxDemand3D {
                    name: "big".into(),
                    width: 6,
                    height: 6,
                    depth: 6,
                    quantity: 2,
                    allowed_rotations: RotationMask3D::ALL,
                },
                BoxDemand3D {
                    name: "mid".into(),
                    width: 3,
                    height: 4,
                    depth: 5,
                    quantity: 4,
                    allowed_rotations: RotationMask3D::ALL,
                },
                BoxDemand3D {
                    name: "tile".into(),
                    width: 2,
                    height: 2,
                    depth: 2,
                    quantity: 6,
                    allowed_rotations: RotationMask3D::ALL,
                },
            ],
        };
        let ffd_options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            ..ThreeDOptions::default()
        };
        let ffd = solve_first_fit_decreasing_volume(&problem, &ffd_options).expect("ffd");
        let ls_options = options_with_seed(123);
        let ls = solve_local_search(&problem, &ls_options).expect("ls");
        assert!(!ffd.is_better_than(&ls), "local search must be at least as good as its FFD seed");
    }

    #[test]
    fn local_search_is_deterministic_under_seed() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "mixed".into(),
                width: 3,
                height: 4,
                depth: 5,
                quantity: 6,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let options = options_with_seed(0xC0FFEE);
        let first = solve_local_search(&problem, &options).expect("first");
        let second = solve_local_search(&problem, &options).expect("second");
        let first_json = serde_json::to_string(&first).expect("serialize first");
        let second_json = serde_json::to_string(&second).expect("serialize second");
        assert_eq!(first_json, second_json);
    }

    #[test]
    fn working_state_matches_duplicate_names_by_dimensions_and_rotation() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![
                BoxDemand3D {
                    name: "dup".into(),
                    width: 2,
                    height: 2,
                    depth: 2,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                },
                BoxDemand3D {
                    name: "dup".into(),
                    width: 1,
                    height: 3,
                    depth: 1,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                },
            ],
        };
        let solution = ThreeDSolution {
            algorithm: "seed".into(),
            exact: false,
            lower_bound: None,
            guillotine: false,
            bin_count: 1,
            total_waste_volume: 997,
            total_cost: 1.0,
            layouts: vec![super::super::model::BinLayout3D {
                bin_name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                placements: vec![Placement3D {
                    name: "dup".into(),
                    x: 0,
                    y: 0,
                    z: 0,
                    width: 1,
                    height: 3,
                    depth: 1,
                    rotation: Rotation3D::Xyz,
                }],
                used_volume: 3,
                waste_volume: 997,
            }],
            bin_requirements: Vec::new(),
            unplaced: vec![BoxDemand3D {
                name: "dup".into(),
                width: 2,
                height: 2,
                depth: 2,
                quantity: 1,
                allowed_rotations: RotationMask3D::XYZ,
            }],
            metrics: SolverMetrics3D::default(),
        };

        let working =
            WorkingState::from_solution(&solution, &problem).expect("working state should build");
        let item = &working.bins[0].items[0];
        assert_eq!((item.original_w, item.original_h, item.original_d), (1, 3, 1));
    }

    #[test]
    fn mixed_prices_allow_a_swap_when_no_single_item_can_move() {
        let mut problem = joint_repair_problem();
        let expensive = (1u64 << 53) as f64;
        problem.bins[0].width = 8;
        problem.bins.push(Bin3D {
            name: "premium".into(),
            cost: expensive,
            ..problem.bins[0].clone()
        });
        problem.demands.truncate(3);
        for (demand, width) in problem.demands.iter_mut().zip([8, 7, 6]) {
            demand.width = width;
        }
        let seed = build_solution(
            "fixture",
            &problem.bins,
            vec![
                (0, vec![strip_placement("same", 0, 8)]),
                (0, vec![strip_placement("same", 0, 7)]),
                (1, vec![strip_placement("same", 0, 6)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        let (candidate, _) = improve_passes(&seed, &problem, 1);
        let swapped = candidate.expect("swap the widest item into premium stock");
        assert_eq!(swapped.layouts[0].bin_name, "premium");
        assert_eq!(swapped.total_cost, expensive);
        assert_eq!(seed.total_cost, expensive + 2.0);
        assert_joint_geometry(&problem, &swapped);
    }

    #[test]
    fn failed_rotation_reassignment_keeps_the_incumbent() {
        let mut p = trivial_problem();
        let first = solve_first_fit_decreasing_volume(&p, &options_with_seed(0)).expect("first");
        let a = first.layouts[0].placements[0].clone();
        let b = Placement3D { rotation: Rotation3D::Zyx, ..a.clone() };
        let seed = build_solution(
            "fixture",
            &p.bins,
            vec![(0, vec![a]), (0, vec![b])],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("two sparse layouts");
        // Both placements need the same row, even though their rotations differ.
        let mut other = p.demands[0].clone();
        other.name = "other".into();
        p.demands.push(other);
        assert!(WorkingState::from_solution(&seed, &p).is_none());
        assert_eq!(improve_passes(&seed, &p, 1), (None, 0));
        assert_eq!(repair_target_bins(seed.clone(), &p, &options_with_seed(0)), seed);
    }

    #[test]
    fn extreme_points_skip_faces_flush_with_the_container() {
        let bin = &trivial_problem().bins[0];
        let mut item = strip_placement("a", 9, 1);
        item.y = 9;
        item.z = 9;
        assert_eq!(candidate_extreme_points(&[item], bin), [(0, 0, 0)]);
    }

    #[test]
    fn repair_rejects_reordered_costs_that_increase_or_overflow() {
        // The seed orders the expensive bin second. Repacking leaves
        // the 5-wide item in it, so its cost would be summed last.
        for (large, small) in [((1u64 << 53) as f64, 1.0), (f64::MAX, 2f64.powi(969))] {
            let mut p = joint_repair_problem();
            p.bins[0].width = 8;
            p.bins[0].cost = small;
            p.bins.push(Bin3D { name: "large".into(), cost: large, ..p.bins[0].clone() });
            for (d, width) in p.demands.iter_mut().zip([6, 5, 4, 4]) {
                d.width = width;
                d.quantity = 1;
            }
            let seed = build_solution(
                "fixture",
                &p.bins,
                vec![
                    (0, vec![strip_placement("same", 0, 4), strip_placement("same", 4, 4)]),
                    (1, vec![strip_placement("same", 0, 6)]),
                    (0, vec![strip_placement("same", 0, 5)]),
                ],
                vec![],
                SolverMetrics3D::default(),
                false,
            )
            .expect("seed");
            let opts =
                ThreeDOptions { multistart_runs: 1, improvement_rounds: 1, ..options_with_seed(0) };
            let result = repair_target_bins(seed.clone(), &p, &opts);
            assert_eq!(result.total_cost, large);
            assert_eq!(result.layouts, seed.layouts);
            assert!(result.metrics.notes.iter().any(|n| n.contains("neutral_rearrangements=0")));
        }
    }

    #[test]
    fn move_and_swap_reject_nonfinite_costs_without_mutating_the_source() {
        let mut p = joint_repair_problem();
        p.bins[0].cost = 2f64.powi(969);
        p.bins.push(Bin3D { name: "large".into(), cost: f64::MAX, ..p.bins[0].clone() });
        for (d, width) in p.demands.iter_mut().zip([5, 3, 7, 6]) {
            d.width = width;
            d.quantity = 1;
        }
        let seed = build_solution(
            "fixture",
            &p.bins,
            vec![
                (1, vec![strip_placement("same", 0, 5), strip_placement("same", 5, 3)]),
                (0, vec![strip_placement("same", 0, 7)]),
                (0, vec![strip_placement("same", 0, 6)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        // Moving the 3 leaves the expensive stock last, overflowing
        // the cost. Swapping 7 and 6 is a neutral rearrangement.
        let mut state = WorkingState::from_solution(&seed, &p).expect("working");
        assert!(try_move_once(&mut state, &p, &seed, false).is_none());
        assert_eq!(state.to_solution(&p).expect("unchanged").layouts, seed.layouts);
        // Move the expensive stock to a singleton, then swap it with
        // the smaller singleton. The newly ordered sum also overflows.
        let swap = build_solution(
            "fixture",
            &p.bins,
            vec![
                (0, vec![strip_placement("same", 0, 5), strip_placement("same", 5, 3)]),
                (1, vec![strip_placement("same", 0, 7)]),
                (0, vec![strip_placement("same", 0, 6)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        let mut state = WorkingState::from_solution(&swap, &p).expect("working");
        assert!(try_apply_swap(&mut state, &p, &swap, 1, 0, 2, 0).is_none());
        assert_eq!(state.to_solution(&p).expect("unchanged").layouts, swap.layouts);
    }

    #[test]
    fn repair_target_bins_skips_guillotine_single_bin_and_zero_rounds() {
        let problem = joint_repair_problem();
        let ffd_options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            ..options_with_seed(7)
        };
        let baseline = crate::three_d::solve_3d(problem.clone(), ffd_options.clone()).expect("ffd");
        assert!(baseline.bin_count >= 2);
        let guillotine_opts = ThreeDOptions { guillotine_required: true, ..ffd_options.clone() };
        assert_eq!(repair_target_bins(baseline.clone(), &problem, &guillotine_opts), baseline);
        let zero_round_opts = ThreeDOptions { improvement_rounds: 0, ..ffd_options };
        assert_eq!(repair_target_bins(baseline.clone(), &problem, &zero_round_opts), baseline);
        let single = solve_first_fit_decreasing_volume(&trivial_problem(), &options_with_seed(7))
            .expect("single");
        assert_eq!(single.bin_count, 1);
        assert_eq!(
            repair_target_bins(single.clone(), &trivial_problem(), &options_with_seed(7)),
            single
        );
    }

    #[test]
    fn mixed_cost_prefilter_distinguishes_improving_and_neutral_reorders() {
        let mut problem = joint_repair_problem();
        let expensive = (1u64 << 53) as f64;
        problem.bins[0].width = 8;
        problem.bins.push(Bin3D {
            name: "expensive".into(),
            width: 10,
            cost: expensive,
            ..problem.bins[0].clone()
        });
        for (demand, width) in problem.demands.iter_mut().zip([4, 4, 7, 6]) {
            demand.width = width;
            demand.quantity = 1;
        }
        let seed = build_solution(
            "fixture",
            &problem.bins,
            vec![
                (0, vec![strip_placement("same", 0, 4), strip_placement("same", 4, 4)]),
                (0, vec![strip_placement("same", 0, 7)]),
                (1, vec![strip_placement("same", 0, 6)]),
            ],
            vec![],
            SolverMetrics3D::default(),
            false,
        )
        .expect("seed");
        let working = WorkingState::from_solution(&seed, &problem).expect("working");
        let used = working_bin_used_volumes(&working);
        assert!(ranking_could_improve(&working, &problem, &used, &seed, [(0, 4), (2, 10)], false));
        assert!(!ranking_could_improve(&working, &problem, &used, &seed, [(0, 7), (1, 8)], false));
        assert!(ranking_could_improve(&working, &problem, &used, &seed, [(0, 0), (2, 14)], true));
    }
}
