//! Extreme Points placement engine with six scoring variants.
//!
//! Implements Crainic, Perboli, and Tadei (2008) "Extreme Point-Based
//! Heuristics for Three-Dimensional Bin Packing" (INFORMS Journal on
//! Computing 20(3))
//! generalised to a multi-bin loop. A single shared engine processes the
//! expanded item list, parameterised by an [`ExtremePointsScoring`] enum
//! that selects which of the six candidate rankings to use.
//!
//! The module also exports three helpers ([`BinState`],
//! [`try_place_into_bin`], [`solve_with_scoring_on_items`]) that later
//! tasks (sorted FFD/BFD by volume, multi-start, GRASP, local search)
//! consume to drive the same placement logic from different outer loops.

use std::collections::{BTreeMap, btree_map::Entry};

use super::common::{build_solution, check_bin_count_cap, surface_area_u64, volume_u64};
use super::model::{
    Bin3D, ItemInstance3D, MAX_DIMENSION_3D, Placement3D, Rotation3D, SolverMetrics3D,
    ThreeDOptions, ThreeDProblem, ThreeDSolution,
};
use crate::{BinPackingError, Result};

/// Scoring rules that drive the Extreme Points candidate ranking. All rules
/// are normalised to "lower is better" at storage time — variants whose
/// natural form is "higher is better" (e.g. [`Self::ContactPoint`]) are
/// stored as `u64::MAX - raw` so the comparator stays uniform.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExtremePointsScoring {
    /// Volume-fit residual: `bin_volume - placed_volume - item_volume`.
    /// The default EP scoring rule.
    VolumeFitResidual,
    /// Residual-space: `min(gap_x, gap_y, gap_z)` at the candidate anchor.
    ResidualSpace,
    /// Free-volume: `gap_x * gap_y * gap_z`, the anchored residual cuboid
    /// approximation from CPT08 "FV".
    FreeVolume,
    /// Bottom-left-back: lexicographic `(ep.y, ep.x, ep.z)` tuple.
    BottomLeftBack,
    /// Contact-point: negated area of wall and neighbour contacts.
    /// Neighbours form disjoint patches on each face.
    ContactPoint,
    /// Euclidean: `ep.x^2 + ep.y^2 + ep.z^2`, widened to `u64` before
    /// multiplication.
    Euclidean,
}

// Lift an occupied cuboid to the six coordinates (lo, C - hi). An
// intersection is a single componentwise <= query against the opposite
// corner (hi' - 1, C - lo' - 1). The -1 keeps face contact legal.
// Each 17-bit lane has a guard bit so the subtraction cannot borrow
// between lanes. Its guard survives exactly when that inequality holds.
const C: u32 = MAX_DIMENSION_3D;
const _: () = assert!(C <= 1 << 16);
const GUARDS: u128 = (1 << 16) | (1 << 33) | (1 << 50) | (1 << 67) | (1 << 84) | (1 << 101);

fn pack(x: u32, y: u32, z: u32, a: u32, b: u32, c: u32) -> u128 {
    u128::from(x)
        | (u128::from(y) << 17)
        | (u128::from(z) << 34)
        | (u128::from(a) << 51)
        | (u128::from(b) << 68)
        | (u128::from(c) << 85)
}

fn point(p: &Placement3D) -> u128 {
    pack(p.x, p.y, p.z, C - p.x - p.width, C - p.y - p.height, C - p.z - p.depth)
}

fn collision_limit(bin: &Bin3D, [x, y, z]: [u32; 3], [w, h, d]: [u32; 3]) -> Option<u128> {
    let (right, top, back) = (x.saturating_add(w), y.saturating_add(h), z.saturating_add(d));
    if right > bin.width || top > bin.height || back > bin.depth {
        return None;
    }
    Some(GUARDS | pack(right - 1, top - 1, back - 1, C - x - 1, C - y - 1, C - z - 1))
}

fn overlaps(key: u128, limit: u128) -> bool {
    (limit - key) & GUARDS == GUARDS
}

// Each anchor remembers the index of one obstacle from an earlier collision.
// Recheck the *current* key at that index on every visit. After backtracking
// the index may be absent or may refer to an entirely different placement.
type Anchors = BTreeMap<(u32, u32, u32), Option<usize>>;

/// Snapshot of one open bin during Extreme Points placement.
///
/// Ordering anchors by (y, x, z) makes the first feasible candidate
/// optimal for both bottom-left-back and constant volume-residual scores.
pub(super) struct BinState {
    pub(super) bin_index: usize,
    pub(super) placements: Vec<Placement3D>,
    points: Vec<u128>,
    eps: Anchors,
    used_volume: u64,
    extreme_points_generated: usize,
}

impl BinState {
    pub(super) fn new(bin_index: usize) -> Self {
        Self {
            bin_index,
            placements: Vec::new(),
            points: Vec::new(),
            eps: Anchors::from([((0, 0, 0), None)]),
            used_volume: 0,
            extreme_points_generated: 1,
        }
    }

    /// Undo the most recent placement in O(log anchors) time. Each positive
    /// face adds at most one new point, and duplicate projections add none.
    pub(super) fn undo(&mut self, change: PlacementChange) {
        if let Some(p) = self.placements.pop() {
            let removed_key = self.points.pop();
            debug_assert_eq!(removed_key, Some(point(&p)));
            for anchor in &change.inserted[..change.count] {
                let removed = self.eps.remove(anchor);
                debug_assert!(removed.is_some());
            }
            let previous = self.eps.insert((p.y, p.x, p.z), None);
            debug_assert!(previous.is_none());
            self.extreme_points_generated -= change.count;
            self.used_volume -= volume_u64(p.width, p.height, p.depth);
        } else {
            debug_assert!(false, "undo requires a placement");
        }
    }
}

#[derive(Default)]
pub(super) struct PlacementChange {
    inserted: [(u32, u32, u32); 3],
    count: usize,
}

/// Find and commit the best anchor, retaining just the information needed
/// to reverse the move during the branch-and-bound search.
pub(super) fn try_place_into_bin(
    state: &mut BinState,
    bin: &Bin3D,
    item: &ItemInstance3D,
    scoring: ExtremePointsScoring,
) -> Option<PlacementChange> {
    let chosen = find_candidate(state, bin, item, scoring)?;
    Some(install(state, bin, item, chosen))
}

/// Materialize each permitted orientation once per item, outside the
/// bin and anchor loops. Their coordinatewise minimum is a sub-box of
/// every orientation, even when the rotation mask fixes only one axis.
struct Probes {
    choices: [(Rotation3D, u32, u32, u32); 6],
    len: usize,
    common: [u32; 3],
}

impl Probes {
    fn new(item: &ItemInstance3D) -> Self {
        let mut probes =
            Self { choices: [(Rotation3D::Xyz, 0, 0, 0); 6], len: 0, common: [u32::MAX; 3] };
        for choice @ (_, w, h, d) in item.orientations() {
            probes.choices[probes.len] = choice;
            probes.len += 1;
            for (side, extent) in probes.common.iter_mut().zip([w, h, d]) {
                *side = (*side).min(extent);
            }
        }
        probes
    }

    fn rotations(&self) -> &[(Rotation3D, u32, u32, u32)] {
        &self.choices[..self.len]
    }
}

fn find_candidate(
    state: &mut BinState,
    bin: &Bin3D,
    item: &ItemInstance3D,
    scoring: ExtremePointsScoring,
) -> Option<Candidate> {
    probe_bin(state, bin, item, &Probes::new(item), scoring)
}

/// Search without committing a placement. Only collision hints are updated.
/// Each hint costs O(1) to test before the O(placements) collision scan.
fn probe_bin(
    state: &mut BinState,
    bin: &Bin3D,
    item: &ItemInstance3D,
    probes: &Probes,
    scoring: ExtremePointsScoring,
) -> Option<Candidate> {
    let bin_volume = volume_u64(bin.width, bin.height, bin.depth);
    if volume_u64(item.width, item.height, item.depth) > bin_volume - state.used_volume {
        return None;
    }
    let mut best: Option<Candidate> = None;
    for (&(ep_y, ep_x, ep_z), blocker) in &mut state.eps {
        // A wall or a single obstacle crossing the common sub-box
        // rules out all rotations at this anchor.
        let origin = [ep_x, ep_y, ep_z];
        let Some(common) = collision_limit(bin, origin, probes.common) else {
            continue;
        };
        let mut obstacle = blocker.and_then(|index| state.points.get(index)).copied();
        if obstacle.is_some_and(|key| overlaps(key, common)) {
            continue;
        }
        for &(rotation, w, h, d) in probes.rotations() {
            let Some(limit) = collision_limit(bin, origin, [w, h, d]) else {
                continue;
            };
            if obstacle.is_some_and(|key| overlaps(key, limit)) {
                continue;
            }
            if let Some(index) = state.points.iter().position(|&key| overlaps(key, limit)) {
                *blocker = Some(index);
                let key = state.points[index];
                if overlaps(key, common) {
                    break;
                }
                obstacle = Some(key);
                continue;
            }
            let score = score_candidate(
                scoring,
                bin,
                &state.placements,
                state.used_volume,
                bin_volume,
                ep_x,
                ep_y,
                ep_z,
                w,
                h,
                d,
            );
            let tiebreak = (ep_y, ep_x, ep_z, rotation.bit(), item.demand_index);
            let candidate = Candidate { score, tiebreak, rotation, ep_x, ep_y, ep_z, w, h, d };
            if matches!(
                scoring,
                ExtremePointsScoring::VolumeFitResidual | ExtremePointsScoring::BottomLeftBack
            ) {
                return Some(candidate);
            }
            if best.is_none_or(|current| candidate.is_better_than(&current)) {
                best = Some(candidate);
            }
        }
    }
    best
}

fn install(
    state: &mut BinState,
    bin: &Bin3D,
    item: &ItemInstance3D,
    chosen: Candidate,
) -> PlacementChange {
    let placement = Placement3D {
        name: item.name.clone(),
        x: chosen.ep_x,
        y: chosen.ep_y,
        z: chosen.ep_z,
        width: chosen.w,
        height: chosen.h,
        depth: chosen.d,
        rotation: chosen.rotation,
    };
    let consumed = state.eps.remove(&(chosen.ep_y, chosen.ep_x, chosen.ep_z));
    debug_assert!(consumed.is_some());
    let change = project_extreme_points(&placement, &state.placements, bin, &mut state.eps);
    state.extreme_points_generated = state.extreme_points_generated.saturating_add(change.count);
    state.used_volume += volume_u64(chosen.w, chosen.h, chosen.d);
    state.points.push(point(&placement));
    state.placements.push(placement);
    change
}

#[derive(Clone, Copy)]
pub(super) enum BinPolicy {
    FirstFit,
    BestFit,
}

pub(super) fn solve_volume_sorted(
    problem: &ThreeDProblem,
    policy: BinPolicy,
    name: &'static str,
) -> Result<ThreeDSolution> {
    let mut items = problem.expanded_items();
    items.sort_by_key(|item| std::cmp::Reverse(volume_u64(item.width, item.height, item.depth)));
    solve_with_policy(problem, items, ExtremePointsScoring::VolumeFitResidual, policy, name)
}

/// Run the Extreme Points placement engine against a *pre-ordered* item
/// list. No internal sort is applied, so callers (multi-start, GRASP,
/// local search) can seed the order externally.
///
/// `name` is written verbatim into `ThreeDSolution::algorithm`.
///
/// # Errors
///
/// Returns [`BinPackingError::Unsupported`] when the multi-bin loop would
/// need to open more than [`super::MAX_BIN_COUNT_3D`] bins before placing the
/// next item.
pub(super) fn solve_with_scoring_on_items(
    problem: &ThreeDProblem,
    items: Vec<ItemInstance3D>,
    _options: &ThreeDOptions,
    scoring: ExtremePointsScoring,
    name: &'static str,
) -> Result<ThreeDSolution> {
    solve_with_policy(problem, items, scoring, BinPolicy::FirstFit, name)
}

fn solve_with_policy(
    problem: &ThreeDProblem,
    items: Vec<ItemInstance3D>,
    scoring: ExtremePointsScoring,
    policy: BinPolicy,
    name: &'static str,
) -> Result<ThreeDSolution> {
    let mut states: Vec<BinState> = Vec::new();
    let mut bin_quantity_used = vec![0; problem.bins.len()];
    let mut unplaced = Vec::new();

    // For each repeated demand, remember how many leading bins rejected
    // its last copy. A placement in bin i can create new anchors there,
    // but no earlier bin changes. Clamping all prefixes to i restores
    // that invariant even when the next item has a different shape.
    // Bound the per-placement update to 64 entries and skip unique orders.
    let mut rejected =
        if matches!(policy, BinPolicy::FirstFit) && problem.demands.len() < items.len() {
            vec![0; problem.demands.len().min(64)]
        } else {
            Vec::new()
        };
    for item in items {
        // Synthetic block items may use their own numbering. Only reuse
        // a row if its complete geometry and rotation mask match.
        let row = item.demand_index;
        let cacheable = row < rejected.len() && {
            let d = &problem.demands[row];
            (d.width, d.height, d.depth, d.allowed_rotations)
                == (item.width, item.height, item.depth, item.allowed_rotations)
        };
        let first = if cacheable { rejected[row] } else { 0 };
        let placed = place_item_multi_bin(
            problem,
            &item,
            &mut states,
            &mut bin_quantity_used,
            scoring,
            policy,
            first,
        )?;
        if let Some(index) = placed {
            for prefix in &mut rejected {
                *prefix = (*prefix).min(index);
            }
        }
        if cacheable {
            rejected[row] = placed.unwrap_or(states.len());
        }
        if placed.is_none() {
            unplaced.push(item);
        }
    }

    let bin_count = states.len();
    let metrics = SolverMetrics3D {
        iterations: 1,
        extreme_points_generated: states
            .iter()
            .fold(0usize, |total, state| total.saturating_add(state.extreme_points_generated)),
        notes: vec![format!("{name}: {bin_count} bin(s), {} unplaced", unplaced.len())],
        ..Default::default()
    };
    let placements = states.into_iter().map(|s| (s.bin_index, s.placements)).collect();
    build_solution(name, &problem.bins, placements, unplaced, metrics, false)
}

/// Solve the problem using Extreme Points with volume-fit residual scoring.
///
/// This is the default EP entry point and is used by `ThreeDAlgorithm::ExtremePoints`.
///
/// # Errors
///
/// Propagates [`BinPackingError::Unsupported`] when the multi-bin loop
/// would exceed [`super::MAX_BIN_COUNT_3D`].
pub(super) fn solve_extreme_points(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(problem, options, ExtremePointsScoring::VolumeFitResidual, "extreme_points")
}

/// Solve with the residual-space EP scoring variant.
///
/// # Errors
///
/// See [`solve_extreme_points`].
pub(super) fn solve_extreme_points_residual_space(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        ExtremePointsScoring::ResidualSpace,
        "extreme_points_residual_space",
    )
}

/// Solve with the free-volume EP scoring variant (CPT08 "FV").
///
/// # Errors
///
/// See [`solve_extreme_points`].
pub(super) fn solve_extreme_points_free_volume(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(problem, options, ExtremePointsScoring::FreeVolume, "extreme_points_free_volume")
}

/// Solve with the bottom-left-back EP scoring variant.
///
/// # Errors
///
/// See [`solve_extreme_points`].
pub(super) fn solve_extreme_points_bottom_left_back(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        ExtremePointsScoring::BottomLeftBack,
        "extreme_points_bottom_left_back",
    )
}

/// Solve with the contact-point EP scoring variant.
///
/// # Errors
///
/// See [`solve_extreme_points`].
pub(super) fn solve_extreme_points_contact_point(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(
        problem,
        options,
        ExtremePointsScoring::ContactPoint,
        "extreme_points_contact_point",
    )
}

/// Solve with the Euclidean EP scoring variant (CPT08 "EU").
///
/// # Errors
///
/// See [`solve_extreme_points`].
pub(super) fn solve_extreme_points_euclidean(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    run_variant(problem, options, ExtremePointsScoring::Euclidean, "extreme_points_euclidean")
}

// ---------------------------------------------------------------------------
// Private helpers
// ---------------------------------------------------------------------------

/// Sort items by decreasing volume (stable) and delegate to
/// [`solve_with_scoring_on_items`].
fn run_variant(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    scoring: ExtremePointsScoring,
    name: &'static str,
) -> Result<ThreeDSolution> {
    let mut items = problem.expanded_items();
    items.sort_by(|a, b| {
        let lhs = volume_u64(a.width, a.height, a.depth);
        let rhs = volume_u64(b.width, b.height, b.depth);
        rhs.cmp(&lhs)
    });
    solve_with_scoring_on_items(problem, items, options, scoring, name)
}

/// Candidate `(rotation, ep)` triple evaluated during placement selection.
#[derive(Debug, Clone, Copy)]
struct Candidate {
    score: u64,
    tiebreak: (u32, u32, u32, u8, usize),
    rotation: Rotation3D,
    ep_x: u32,
    ep_y: u32,
    ep_z: u32,
    w: u32,
    h: u32,
    d: u32,
}

impl Candidate {
    fn is_better_than(&self, other: &Self) -> bool {
        match self.score.cmp(&other.score) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Greater => false,
            std::cmp::Ordering::Equal => self.tiebreak < other.tiebreak,
        }
    }
}

/// Try to place `item` in any open bin; if none accept it, open a new bin
/// (best-fit by bin volume, honouring `Bin3D.quantity` caps). Returns
/// the updated bin index or `None` if every feasible bin type is exhausted.
/// Bins before `first` are known to have rejected the same item.
fn place_item_multi_bin(
    problem: &ThreeDProblem,
    item: &ItemInstance3D,
    states: &mut Vec<BinState>,
    bin_quantity_used: &mut [usize],
    scoring: ExtremePointsScoring,
    policy: BinPolicy,
    first: usize,
) -> Result<Option<usize>> {
    let probes = Probes::new(item);
    // Best-fit compares remaining volume, since bin sizes can differ. Both
    // policies keep the first open bin on a tie.
    let mut best: Option<(usize, Candidate)> = None;
    for (index, state) in states.iter_mut().enumerate().skip(first) {
        let bin = &problem.bins[state.bin_index];
        if let Some(candidate) = probe_bin(state, bin, item, &probes, scoring) {
            if best.is_none_or(|(_, current)| candidate.score < current.score) {
                best = Some((index, candidate));
            }
            if matches!(policy, BinPolicy::FirstFit) || candidate.score == 0 {
                break;
            }
        }
    }
    if let Some((index, chosen)) = best {
        let state = &mut states[index];
        install(state, &problem.bins[state.bin_index], item, chosen);
        return Ok(Some(index));
    }

    let Some((index, bin)) = problem
        .bins
        .iter()
        .enumerate()
        .filter(|(index, bin)| {
            bin.quantity.is_none_or(|cap| bin_quantity_used[*index] < cap)
                && probes
                    .rotations()
                    .iter()
                    .any(|&(_, w, h, d)| w <= bin.width && h <= bin.height && d <= bin.depth)
        })
        .min_by_key(|(_, bin)| volume_u64(bin.width, bin.height, bin.depth))
    else {
        return Ok(None);
    };
    check_bin_count_cap(states.len())?;
    let state = open_bin(index, bin, item, &probes, scoring)?;
    bin_quantity_used[index] += 1;
    states.push(state);
    Ok(Some(states.len() - 1))
}

/// Install the first item before consuming the selected inventory.
fn open_bin(
    index: usize,
    bin: &Bin3D,
    item: &ItemInstance3D,
    probes: &Probes,
    scoring: ExtremePointsScoring,
) -> Result<BinState> {
    let mut state = BinState::new(index);
    let Some(chosen) = probe_bin(&mut state, bin, item, probes, scoring) else {
        return Err(BinPackingError::InvalidSolution {
            reason: "compatible empty bin rejected an item".into(),
        });
    };
    install(&mut state, bin, item, chosen);
    Ok(state)
}

/// Score a candidate placement under `scoring`. All results are normalised
/// to "lower is better".
#[expect(
    clippy::too_many_arguments,
    reason = "Score candidate coordinates and dimensions alongside the current bin"
)]
fn score_candidate(
    scoring: ExtremePointsScoring,
    bin: &Bin3D,
    placements: &[Placement3D],
    placed_volume: u64,
    bin_volume: u64,
    ep_x: u32,
    ep_y: u32,
    ep_z: u32,
    w: u32,
    h: u32,
    d: u32,
) -> u64 {
    match scoring {
        ExtremePointsScoring::VolumeFitResidual => {
            let item_volume = volume_u64(w, h, d);
            bin_volume.saturating_sub(placed_volume).saturating_sub(item_volume)
        }
        ExtremePointsScoring::ResidualSpace => {
            let gap_x = bin.width - ep_x - w;
            let gap_y = bin.height - ep_y - h;
            let gap_z = bin.depth - ep_z - d;
            u64::from(gap_x.min(gap_y).min(gap_z))
        }
        ExtremePointsScoring::FreeVolume => {
            let gap_x = bin.width - ep_x - w;
            let gap_y = bin.height - ep_y - h;
            let gap_z = bin.depth - ep_z - d;
            volume_u64(gap_x, gap_y, gap_z)
        }
        ExtremePointsScoring::BottomLeftBack => {
            // Encode `(ep_y, ep_x, ep_z)` into a single `u64`. Each axis
            // is bounded by `MAX_DIMENSION_3D = 1 << 15`, so 16 bits per
            // axis suffices.
            (u64::from(ep_y) << 32) | (u64::from(ep_x) << 16) | u64::from(ep_z)
        }
        ExtremePointsScoring::ContactPoint => {
            let contact = contact_point_score(bin, placements, ep_x, ep_y, ep_z, w, h, d);
            u64::MAX - contact
        }
        ExtremePointsScoring::Euclidean => {
            let dx = u64::from(ep_x);
            let dy = u64::from(ep_y);
            let dz = u64::from(ep_z);
            dx.saturating_mul(dx)
                .saturating_add(dy.saturating_mul(dy))
                .saturating_add(dz.saturating_mul(dz))
        }
    }
}

/// Contact with walls and neighbours in O(placements) time and O(1) space.
/// Two neighbours touching the same face overlap in the normal direction
/// immediately outside it. Positive-area overlap of their contact patches
/// would therefore imply positive-volume overlap of the neighbours.
/// Consequently, the sum of patch areas is exactly their union area.
#[expect(
    clippy::too_many_arguments,
    reason = "Score candidate coordinates and dimensions alongside the current bin"
)]
fn contact_point_score(
    bin: &Bin3D,
    placements: &[Placement3D],
    ep_x: u32,
    ep_y: u32,
    ep_z: u32,
    w: u32,
    h: u32,
    d: u32,
) -> u64 {
    let x_lo = ep_x;
    let x_hi = ep_x + w;
    let y_lo = ep_y;
    let y_hi = ep_y + h;
    let z_lo = ep_z;
    let z_hi = ep_z + d;

    let mut total: u64 = 0;

    // Wall contact (x = 0 and x = bin.width).
    if x_lo == 0 {
        total = total.saturating_add(surface_area_u64(h, d));
    }
    if x_hi == bin.width {
        total = total.saturating_add(surface_area_u64(h, d));
    }
    if y_lo == 0 {
        total = total.saturating_add(surface_area_u64(w, d));
    }
    if y_hi == bin.height {
        total = total.saturating_add(surface_area_u64(w, d));
    }
    if z_lo == 0 {
        total = total.saturating_add(surface_area_u64(w, h));
    }
    if z_hi == bin.depth {
        total = total.saturating_add(surface_area_u64(w, h));
    }

    for p in placements {
        let x_end = p.x + p.width;
        let y_end = p.y + p.height;
        let z_end = p.z + p.depth;
        let dx = x_hi.min(x_end).saturating_sub(x_lo.max(p.x));
        let dy = y_hi.min(y_end).saturating_sub(y_lo.max(p.y));
        let dz = z_hi.min(z_end).saturating_sub(z_lo.max(p.z));
        if x_end == x_lo || x_hi == p.x {
            total += surface_area_u64(dy, dz);
        } else if y_end == y_lo || y_hi == p.y {
            total += surface_area_u64(dx, dz);
        } else if z_end == z_lo || z_hi == p.z {
            total += surface_area_u64(dx, dy);
        }
    }
    total
}

/// Project the three raw new corners generated by placing `placement` and
/// insert them into `eps`. Returns the new extreme points generated
/// (i.e., actually inserted — duplicates retain their collision hints).
///
/// **Projection rule.** Given the placement's far corner
/// `(px+w, py+h, pz+d)`, the three "raw" corners are
/// `(px+w, py, pz)`, `(px, py+h, pz)`, and `(px, py, pz+d)`. For each
/// corner, the two axes that did *not* advance are projected back by
/// walking over existing placements and taking the maximum of the
/// "far face" coordinate on each projected axis, filtered to those
/// placements whose other two axes bracket the unchanged corner
/// coordinates. `{0}` is always included in each max, handling the case
/// where no placement blocks the projection.
fn project_extreme_points(
    placement: &Placement3D,
    placements: &[Placement3D],
    bin: &Bin3D,
    eps: &mut Anchors,
) -> PlacementChange {
    let px = placement.x;
    let py = placement.y;
    let pz = placement.z;
    let w = placement.width;
    let h = placement.height;
    let d = placement.depth;

    let mut generated = PlacementChange::default();
    // Each corner below checks its advancing axis. The remaining
    // coordinates only project back toward zero from an in-bin origin.
    let mut insert_anchor = |eps: &mut Anchors, x: u32, y: u32, z: u32| {
        if let Entry::Vacant(slot) = eps.entry((y, x, z)) {
            slot.insert(None);
            generated.inserted[generated.count] = (y, x, z);
            generated.count += 1;
        }
    };

    // Corner (px + w, py, pz): project down in y, back in z.
    let corner_x = px.saturating_add(w);
    if corner_x < bin.width {
        let mut proj_y: u32 = 0;
        let mut proj_z: u32 = 0;
        for other in placements {
            let o_x_end = other.x.saturating_add(other.width);
            let o_y_end = other.y.saturating_add(other.height);
            let o_z_end = other.z.saturating_add(other.depth);
            // proj_y: max { o_y_end : o_y_end <= py, o.x..o_x_end covers corner_x, o.z..o_z_end covers pz }
            if o_y_end <= py
                && other.x <= corner_x
                && corner_x < o_x_end
                && other.z <= pz
                && pz < o_z_end
                && o_y_end > proj_y
            {
                proj_y = o_y_end;
            }
            if o_z_end <= pz
                && other.x <= corner_x
                && corner_x < o_x_end
                && other.y <= py
                && py < o_y_end
                && o_z_end > proj_z
            {
                proj_z = o_z_end;
            }
        }
        insert_anchor(eps, corner_x, proj_y, proj_z);
    }

    // Corner (px, py + h, pz): project back in x, back in z.
    let corner_y = py.saturating_add(h);
    if corner_y < bin.height {
        let mut proj_x: u32 = 0;
        let mut proj_z: u32 = 0;
        for other in placements {
            let o_x_end = other.x.saturating_add(other.width);
            let o_y_end = other.y.saturating_add(other.height);
            let o_z_end = other.z.saturating_add(other.depth);
            if o_x_end <= px
                && other.y <= corner_y
                && corner_y < o_y_end
                && other.z <= pz
                && pz < o_z_end
                && o_x_end > proj_x
            {
                proj_x = o_x_end;
            }
            if o_z_end <= pz
                && other.y <= corner_y
                && corner_y < o_y_end
                && other.x <= px
                && px < o_x_end
                && o_z_end > proj_z
            {
                proj_z = o_z_end;
            }
        }
        insert_anchor(eps, proj_x, corner_y, proj_z);
    }

    // Corner (px, py, pz + d): project back in x, down in y.
    let corner_z = pz.saturating_add(d);
    if corner_z < bin.depth {
        let mut proj_x: u32 = 0;
        let mut proj_y: u32 = 0;
        for other in placements {
            let o_x_end = other.x.saturating_add(other.width);
            let o_y_end = other.y.saturating_add(other.height);
            let o_z_end = other.z.saturating_add(other.depth);
            if o_x_end <= px
                && other.y <= py
                && py < o_y_end
                && other.z <= corner_z
                && corner_z < o_z_end
                && o_x_end > proj_x
            {
                proj_x = o_x_end;
            }
            if o_y_end <= py
                && other.x <= px
                && px < o_x_end
                && other.z <= corner_z
                && corner_z < o_z_end
                && o_y_end > proj_y
            {
                proj_y = o_y_end;
            }
        }
        insert_anchor(eps, proj_x, proj_y, corner_z);
    }

    generated
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDOptions, ThreeDProblem};

    fn problem_one_box() -> ThreeDProblem {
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

    #[test]
    fn six_coordinates_match_interval_intersection_at_both_scales() {
        let bin = Bin3D { width: C, height: C, depth: C, ..problem_one_box().bins.remove(0) };
        for step in [1, C / 2] {
            let intervals = [(0, step), (step, step), (0, step * 2)];
            let mut boxes = Vec::new();
            for (x, width) in intervals {
                for (y, height) in intervals {
                    for (z, depth) in intervals {
                        boxes.push(Placement3D {
                            name: String::new(),
                            x,
                            y,
                            z,
                            width,
                            height,
                            depth,
                            rotation: Rotation3D::Xyz,
                        });
                    }
                }
            }
            for p in &boxes {
                for q in &boxes {
                    assert_eq!(
                        overlaps(
                            point(p),
                            collision_limit(&bin, [q.x, q.y, q.z], [q.width, q.height, q.depth])
                                .expect("in bounds")
                        ),
                        crate::three_d::common::placements_overlap(p, q)
                    );
                }
            }
        }
        assert!(collision_limit(&bin, [0, 0, C], [1, 1, 1]).is_none());
    }

    #[test]
    fn collision_hint_survives_smaller_rotations_and_backtracking() {
        let bin = Bin3D { width: 6, height: 6, depth: 3, ..problem_one_box().bins.remove(0) };
        let item = |width, height| ItemInstance3D {
            demand_index: 0,
            name: String::new(),
            width,
            height,
            depth: 3,
            allowed_rotations: RotationMask3D::XYZ,
        };
        let mut state = BinState::new(0);
        let rule = ExtremePointsScoring::VolumeFitResidual;
        let base = try_place_into_bin(&mut state, &bin, &item(2, 1), rule).expect("base");
        let tall = try_place_into_bin(&mut state, &bin, &item(3, 2), rule).expect("tall step");
        let probe = item(5, 3);
        // The step at x=2 intersects the probe's 3x3x3 cube at (0,1,0).
        for _ in 0..2 {
            let choice = find_candidate(&mut state, &bin, &probe, rule).expect("above step");
            assert_eq!((choice.ep_x, choice.ep_y, choice.ep_z), (0, 2, 0));
            assert_eq!(state.eps[&(1, 0, 0)], Some(1));
        }
        // A narrower rotation touches the step without overlapping.
        let narrow = ItemInstance3D { allowed_rotations: RotationMask3D::ALL, ..item(5, 2) };
        let choice = find_candidate(&mut state, &bin, &narrow, rule).expect("beside step");
        assert_eq!((choice.ep_x, choice.ep_y, choice.ep_z), (0, 1, 0));
        assert_eq!(choice.rotation, Rotation3D::Yxz);

        state.undo(tall);
        // The hint first points past the end, then to a shorter replacement.
        let choice = find_candidate(&mut state, &bin, &probe, rule).expect("step removed");
        assert_eq!((choice.ep_x, choice.ep_y, choice.ep_z), (0, 1, 0));
        let short = try_place_into_bin(&mut state, &bin, &item(3, 1), rule).expect("short step");
        let choice = find_candidate(&mut state, &bin, &probe, rule).expect("above short step");
        assert_eq!((choice.ep_x, choice.ep_y, choice.ep_z), (0, 1, 0));
        state.undo(short);
        state.undo(base);
    }

    #[test]
    fn rejected_prefix_matches_rescanning_every_bin_for_interleaved_copies() {
        let mut problem = problem_one_box();
        let bin = &mut problem.bins[0];
        bin.quantity = Some(6);
        let mut large = bin.clone();
        large.name = "large".into();
        large.width = 13;
        problem.bins.push(large);
        problem.demands = [(7, 8, 4), (3, 5, 6), (4, 2, 2), (6, 6, 4)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height, depth))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity: 32,
                allowed_rotations: if i % 2 == 0 {
                    RotationMask3D::UPRIGHT
                } else {
                    RotationMask3D::ALL
                },
            })
            .collect();
        let mut ungrouped = problem.clone();
        ungrouped.demands = (0..32)
            .flat_map(|_| problem.demands.iter().map(|d| BoxDemand3D { quantity: 1, ..d.clone() }))
            .collect();
        let interleaved = ungrouped.expanded_items();
        let items: Vec<_> = interleaved
            .iter()
            .map(|source| ItemInstance3D {
                demand_index: source.demand_index % problem.demands.len(),
                ..source.clone()
            })
            .collect();
        for scoring in [
            ExtremePointsScoring::VolumeFitResidual,
            ExtremePointsScoring::ResidualSpace,
            ExtremePointsScoring::ContactPoint,
        ] {
            let solve = |p, items| {
                solve_with_policy(p, items, scoring, BinPolicy::FirstFit, "probe")
                    .expect("placement")
            };
            assert_eq!(solve(&problem, items.clone()), solve(&ungrouped, interleaved.clone()));
        }
    }

    #[test]
    fn contact_patches_on_every_face_match_unit_surface_count() {
        let bin = &problem_one_box().bins[0];
        let mut neighbours = Vec::new();
        // Tile the exterior of the candidate [1,5) x [1,4) x [1,3)
        // with unit cubes. Edge and vertex contacts have zero area.
        for x in 0..6 {
            for y in 0..5 {
                for z in 0..4 {
                    if (1..5).contains(&x) && (1..4).contains(&y) && (1..3).contains(&z) {
                        continue;
                    }
                    neighbours.push(Placement3D {
                        name: String::new(),
                        x,
                        y,
                        z,
                        width: 1,
                        height: 1,
                        depth: 1,
                        rotation: Rotation3D::Xyz,
                    });
                }
            }
        }
        assert_eq!(contact_point_score(bin, &neighbours, 1, 1, 1, 4, 3, 2), 52);
        assert_eq!(contact_point_score(bin, &[], 0, 0, 0, 4, 3, 2), 26);
    }

    #[test]
    fn contact_patches_are_clipped_to_the_candidate_face() {
        let bin = &problem_one_box().bins[0];
        let neighbour = Placement3D {
            name: String::new(),
            x: 0,
            y: 0,
            z: 0,
            width: 2,
            height: 6,
            depth: 4,
            rotation: Rotation3D::Xyz,
        };
        let other = Placement3D { y: 6, height: 4, depth: 10, ..neighbour.clone() };
        assert_eq!(contact_point_score(bin, &[neighbour, other], 2, 4, 3, 4, 5, 5), 2 + 15);
    }

    #[test]
    fn extreme_points_count_new_anchors_only_and_reverse_moves() {
        let problem = problem_one_box();
        let item = &problem.expanded_items()[0];
        let bin = &problem.bins[0];
        let mut state = BinState::new(0);
        let rule = ExtremePointsScoring::VolumeFitResidual;
        let first = try_place_into_bin(&mut state, bin, item, rule).expect("first placement");
        assert_eq!(state.extreme_points_generated, 4);
        let before = state.eps.clone();
        let second = try_place_into_bin(&mut state, bin, item, rule).expect("second placement");
        // The second cube is at (0, 0, 4). Its x and y projections
        // coincide with pre-existing points, and only z=8 is new.
        assert_eq!(state.extreme_points_generated, 5);
        state.undo(second);
        assert_eq!(state.eps, before);
        assert_eq!(state.used_volume, 64);
        state.undo(first);
        assert!(state.points.is_empty());
        assert_eq!(state.eps, Anchors::from([((0, 0, 0), None)]));
        assert_eq!(state.used_volume, 0);
        assert_eq!(state.extreme_points_generated, 1);
        let mut repeated = problem;
        repeated.demands[0].quantity = 2;
        let result = solve_extreme_points(&repeated, &ThreeDOptions::default()).expect("solve");
        assert_eq!(result.metrics.extreme_points_generated, 5);
    }

    #[test]
    fn refuses_a_nonfinite_total_even_when_each_bin_cost_is_finite() {
        let mut problem = problem_one_box();
        problem.bins[0].cost = f64::MAX;
        problem.bins[0].width = 4;
        problem.bins[0].height = 4;
        problem.bins[0].depth = 4;
        problem.demands[0].quantity = 2;
        assert!(matches!(
            solve_extreme_points(&problem, &ThreeDOptions::default()),
            Err(BinPackingError::Unsupported(_))
        ));
    }

    #[test]
    fn opening_a_bin_requires_a_compatible_first_item() {
        let mut p = problem_one_box();
        let item = &p.expanded_items()[0];
        p.bins[0].width = 1;
        let state = open_bin(
            0,
            &p.bins[0],
            item,
            &Probes::new(item),
            ExtremePointsScoring::VolumeFitResidual,
        );
        assert!(matches!(state, Err(BinPackingError::InvalidSolution { .. })));
    }

    #[test]
    fn extreme_points_places_single_box() {
        let solution =
            solve_extreme_points(&problem_one_box(), &ThreeDOptions::default()).expect("solve");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.algorithm, "extreme_points");
    }

    #[test]
    fn extreme_points_opens_second_bin_when_full() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 5,
                height: 5,
                depth: 5,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 2,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution = solve_extreme_points(&problem, &ThreeDOptions::default()).expect("solve");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 2);
    }

    #[test]
    fn extreme_points_respects_rotation_mask() {
        // 6x1x1 box in a 1x6x1 bin: only rotations that put 6 on the y-axis fit.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 1,
                height: 6,
                depth: 1,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 6,
                height: 1,
                depth: 1,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let solution = solve_extreme_points(&problem, &ThreeDOptions::default()).expect("solve");
        assert!(solution.unplaced.is_empty());
    }

    #[test]
    fn each_scoring_variant_produces_a_valid_solution() {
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
                name: "a".into(),
                width: 3,
                height: 3,
                depth: 3,
                quantity: 5,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        type Solver = fn(&ThreeDProblem, &ThreeDOptions) -> Result<ThreeDSolution>;
        let cases: [(&str, Solver); 6] = [
            ("extreme_points", solve_extreme_points),
            ("extreme_points_residual_space", solve_extreme_points_residual_space),
            ("extreme_points_free_volume", solve_extreme_points_free_volume),
            ("extreme_points_bottom_left_back", solve_extreme_points_bottom_left_back),
            ("extreme_points_contact_point", solve_extreme_points_contact_point),
            ("extreme_points_euclidean", solve_extreme_points_euclidean),
        ];
        for (name, solver) in cases {
            let solution = solver(&problem, &ThreeDOptions::default()).expect("solve");
            assert_eq!(solution.algorithm, name);
            assert!(solution.unplaced.is_empty(), "{name}");
            assert!(solution.bin_count >= 1, "{name}");
        }
    }

    #[test]
    fn extreme_points_honours_bin_quantity_cap() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 5,
                height: 5,
                depth: 5,
                cost: 1.0,
                quantity: Some(1),
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 2,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution = solve_extreme_points(&problem, &ThreeDOptions::default()).expect("solve");
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.unplaced.len(), 1);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "undo requires a placement")]
    fn an_undo_record_cannot_be_applied_to_a_fresh_bin() {
        let p = problem_one_box();
        let item = &p.expanded_items()[0];
        let mut occupied = BinState::new(0);
        let change = try_place_into_bin(
            &mut occupied,
            &p.bins[0],
            item,
            ExtremePointsScoring::VolumeFitResidual,
        )
        .expect("placement");
        BinState::new(0).undo(change);
    }
}
