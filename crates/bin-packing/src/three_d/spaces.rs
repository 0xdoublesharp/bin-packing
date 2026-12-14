//! Adaptive empty-space 3D packing with 6-lane 21-bit SWAR `u128` dominance
//! algebra, dynamic 3-axis `Rays3D` dead-space pricing, DFTRC wall-snapped
//! corner anchoring, Squeaky-Wheel Optimization (SWO), Goal-Driven
//! Ruin-and-Recreate (SWAR maximal spaces for unrestricted, Lazy Slicing Tree
//! for guillotine), and deterministic plateau-walk acceptance.
//!
//! All heuristic priorities and local moves preserve exact feasibility and
//! never contribute to a lower bound.

use std::cmp::Reverse;

use rand::{Rng, SeedableRng, rngs::SmallRng};

use super::common::{build_solution, check_bin_count_cap, surface_area_u64, volume_u64};
use super::model::ItemInstance3D;
use super::{
    Placement3D, Rotation3D, SolverMetrics3D, ThreeDOptions, ThreeDProblem, ThreeDSolution,
};

const MAX_BOXES: usize = 512;
const MAX_PROBES: usize = 262_144;
const MAX_RR_PROBES: usize = 262_144;

/// Maximum coordinate per axis for 6-lane 21-bit SWAR `u128` packing (`2^20 - 1`).
/// Each 21-bit lane stores a payload in `0..=SWAR3_LANE_MAX` with bit 20 reserved
/// as a borrow-preventing guard bit (`6 * 21 = 126 <= 128`).
pub(super) const SWAR3_LANE_MAX: u32 = (1u32 << 20) - 1;
const _: () = assert!(super::model::MAX_DIMENSION_3D <= SWAR3_LANE_MAX);
const SWAR3_GUARD: u128 =
    (1u128 << 20) | (1u128 << 41) | (1u128 << 62) | (1u128 << 83) | (1u128 << 104) | (1u128 << 125);

#[inline(always)]
fn pack_space_swar(lo: [u32; 3], hi: [u32; 3]) -> u128 {
    u128::from(hi[0])
        | (u128::from(hi[1]) << 21)
        | (u128::from(hi[2]) << 42)
        | (u128::from(SWAR3_LANE_MAX - lo[0]) << 63)
        | (u128::from(SWAR3_LANE_MAX - lo[1]) << 84)
        | (u128::from(SWAR3_LANE_MAX - lo[2]) << 105)
}

/// Pack the intersection dual `[lo[a] + 1, LANE_MAX - hi[a] + 1]` for a positive-volume
/// box so `swar3_contains(pack_space_swar(s.lo, s.hi), dual)` iff `s.overlaps(used)`.
#[inline(always)]
fn pack_space_overlap_dual(used: Space) -> u128 {
    u128::from(used.lo[0] + 1)
        | (u128::from(used.lo[1] + 1) << 21)
        | (u128::from(used.lo[2] + 1) << 42)
        | (u128::from(SWAR3_LANE_MAX - used.hi[0] + 1) << 63)
        | (u128::from(SWAR3_LANE_MAX - used.hi[1] + 1) << 84)
        | (u128::from(SWAR3_LANE_MAX - used.hi[2] + 1) << 105)
}

#[inline(always)]
fn swar3_contains(outer: u128, inner: u128) -> bool {
    (((outer | SWAR3_GUARD) - inner) & SWAR3_GUARD) == SWAR3_GUARD
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn icbrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut lo = 1u64;
    let mut hi = (1u64 << ((64 - n.leading_zeros()).div_ceil(3))).min(2_642_245);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if mid.saturating_mul(mid).saturating_mul(mid) <= n {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Space {
    lo: [u32; 3],
    hi: [u32; 3],
    key: u128,
}

impl Space {
    #[inline(always)]
    fn new(lo: [u32; 3], hi: [u32; 3]) -> Self {
        let key = pack_space_swar(lo, hi);
        Self { lo, hi, key }
    }

    #[inline(always)]
    fn contains(self, other: Self) -> bool {
        (0..3).all(|a| self.lo[a] <= other.lo[a] && other.hi[a] <= self.hi[a])
    }
}

/// Dynamic 3-axis 128-bit reachable-sum rays for irreducible dead-strip pricing.
#[derive(Clone, Copy)]
struct Rays3D {
    bits: [u128; 3],
    step: [u32; 3],
    min_side: [u32; 3],
}

impl Rays3D {
    fn min_sides_from_counts(shapes: &[Shape], counts: &[usize], bin: [u32; 3]) -> [u32; 3] {
        let mut min_side = bin;
        for (row, &cnt) in counts.iter().enumerate() {
            if cnt == 0 {
                continue;
            }
            for &(_, sz) in &shapes[row].rotations {
                for a in 0..3 {
                    min_side[a] = min_side[a].min(sz[a]);
                }
            }
        }
        min_side
    }

    fn from_counts(shapes: &[Shape], counts: &[usize], bin: [u32; 3], step: [u32; 3]) -> Self {
        let mut bits = [1u128; 3];
        let mut min_side = bin;
        let mut lim = [0u32; 3];
        for a in 0..3 {
            lim[a] = (bin[a] / step[a]).min(127);
        }
        for (row, &cnt) in counts.iter().enumerate() {
            if cnt == 0 {
                continue;
            }
            let sh = &shapes[row];
            let mut per_axis = [[0u32; 6]; 3];
            let mut n_axis = [0usize; 3];
            for &(_, sz) in &sh.rotations {
                for a in 0..3 {
                    min_side[a] = min_side[a].min(sz[a]);
                    let v = sz[a];
                    if !per_axis[a][..n_axis[a]].contains(&v) {
                        per_axis[a][n_axis[a]] = v;
                        n_axis[a] += 1;
                    }
                }
            }
            for a in 0..3 {
                let st = step[a];
                let mask_lim = lim[a];
                for &v in &per_axis[a][..n_axis[a]] {
                    // The step is the GCD of these positive sides, so s >= 1.
                    // A side beyond the mask contributes zero copies.
                    let s = v / st;
                    let mut rem = cnt.min((mask_lim / s) as usize);
                    let mut k = 1usize;
                    while rem > 0 {
                        let take = k.min(rem);
                        // take <= rem <= mask_lim / s and mask_lim <= 127.
                        bits[a] |= bits[a] << (s as usize * take);
                        rem -= take;
                        k <<= 1;
                    }
                }
            }
        }
        Self { bits, step, min_side }
    }

    #[inline(always)]
    fn deficit(&self, axis: usize, gap: u32) -> u32 {
        if gap == 0 {
            return 0;
        }
        if gap < self.min_side[axis] {
            return gap;
        }
        let s = gap / self.step[axis];
        if s >= 128 {
            return 0;
        }
        let mask = if s == 127 { u128::MAX } else { (1u128 << (s + 1)) - 1 };
        let masked = self.bits[axis] & mask;
        // Every mask retains bit zero, the empty sum.
        let best_s = 127 - masked.leading_zeros();
        gap.saturating_sub(best_s.saturating_mul(self.step[axis]))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PlaceMode {
    Tight,
    Spectral,
}

struct Shape {
    rotations: Vec<(Rotation3D, [u32; 3])>,
    volume: u64,
    area: u64,
    cbrt_vol: u64,
    sqrt_max_face: u64,
    max_side: u64,
    sum_sides: u64,
}

#[derive(Clone, Copy)]
struct Placed {
    row: usize,
    rotation: Rotation3D,
    occupied: Space,
}

struct Search<'a> {
    stock: Space,
    bin: [u32; 3],
    bin_vol: u64,
    step: [u32; 3],
    shapes: &'a [Shape],
    unchanged: Vec<Space>,
    fragments: Vec<Space>,
    budget: usize,
}

type PlaceScore = (u64, u64, [u32; 3]);
type MaterializedBins = Vec<(usize, Vec<Placement3D>)>;

#[derive(Clone, Copy)]
struct RrMove3D {
    k: usize,
    rule: u8,
    blink: bool,
}

impl<'a> Search<'a> {
    fn new(bin: [u32; 3], step: [u32; 3], shapes: &'a [Shape], budget: usize) -> Self {
        let stock = Space::new([0; 3], bin);
        Self {
            stock,
            bin,
            bin_vol: volume_u64(bin[0], bin[1], bin[2]),
            step,
            shapes,
            unchanged: Vec::with_capacity(64),
            fragments: Vec::with_capacity(64),
            budget,
        }
    }

    /// Partitioned 3D empty-space subtraction using 6-lane 21-bit SWAR `u128`
    /// dominance & overlap algebra. Since `spaces` is maximal prior to subtraction,
    /// no split fragment can strictly contain an unchanged space.
    fn subtract(&mut self, spaces: &mut Vec<Space>, used: Space, min_side: [u32; 3]) -> Option<()> {
        self.unchanged.clear();
        self.fragments.clear();
        let dual = pack_space_overlap_dual(used);
        for &s in spaces.iter() {
            let hits = swar3_contains(s.key, dual);
            if !hits {
                self.unchanged.push(s);
                continue;
            }
            for a in 0..3 {
                if used.lo[a].saturating_sub(s.lo[a]) >= min_side[a] {
                    let mut hi = s.hi;
                    hi[a] = used.lo[a];
                    self.fragments.push(Space::new(s.lo, hi));
                }
                if s.hi[a].saturating_sub(used.hi[a]) >= min_side[a] {
                    let mut lo = s.lo;
                    lo[a] = used.hi[a];
                    self.fragments.push(Space::new(lo, s.hi));
                }
            }
        }
        let u_len = self.unchanged.len();
        let f_len = self.fragments.len();
        let sub_cost = (f_len.saturating_mul(u_len + f_len) / 6).max(1);
        self.budget = self.budget.checked_sub(sub_cost)?;

        let mut kept = 0usize;
        for i in 0..f_len {
            let g = self.fragments[i];
            let covered = self.unchanged[..u_len].iter().any(|u| swar3_contains(u.key, g.key));
            if !covered {
                self.fragments[kept] = g;
                kept += 1;
            }
        }
        self.fragments.truncate(kept);

        for i in 0..self.fragments.len() {
            let g = self.fragments[i];
            let dominated =
                self.fragments.iter().enumerate().any(|(j, o)| {
                    j != i && swar3_contains(o.key, g.key) && (o.key != g.key || j < i)
                });
            if !dominated {
                self.unchanged.push(g);
            }
        }
        std::mem::swap(spaces, &mut self.unchanged);
        Some(())
    }

    fn choose_in_bin(
        &mut self,
        spaces: &[Space],
        row: usize,
        rays: &Rays3D,
        mode: PlaceMode,
    ) -> Option<Option<(Placed, PlaceScore)>> {
        let rotations = &self.shapes[row].rotations;
        self.budget = self.budget.checked_sub(spaces.len().saturating_mul(rotations.len()))?;
        let mut best_score = (u64::MAX, u64::MAX, [u32::MAX; 3]);
        let mut best: Option<Placed> = None;
        for &Space { lo, hi, .. } in spaces {
            let span = [hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]];
            for &(rotation, size) in rotations {
                if size[0] > span[0] || size[1] > span[1] || size[2] > span[2] {
                    continue;
                }
                let mut gap = [span[0] - size[0], span[1] - size[1], span[2] - size[2]];
                let occ_hi = [lo[0] + size[0], lo[1] + size[1], lo[2] + size[2]];

                let loss = match mode {
                    PlaceMode::Tight => 0u64,
                    PlaceMode::Spectral => {
                        let dx = rays.deficit(0, gap[0]);
                        let dy = rays.deficit(1, gap[1]);
                        let dz = rays.deficit(2, gap[2]);
                        volume_u64(dx, size[1], size[2])
                            .saturating_add(volume_u64(dy, size[0], size[2]))
                            .saturating_add(volume_u64(dz, size[0], size[1]))
                    }
                };
                gap.sort_unstable();
                let sc = (loss, 0u64, gap);
                if sc < best_score {
                    best_score = sc;
                    best = Some(Placed { row, rotation, occupied: Space::new(lo, occ_hi) });
                }
            }
        }
        Some(best.map(|p| (p, best_score)))
    }

    /// Bin-at-a-time packing with dynamic `Rays3D`, cumulative-waste early abort
    /// (on the final pass so earlier SWO blame signals stay exact), and SWO.
    fn pack_bin_at_a_time(
        &mut self,
        order: &mut [usize],
        target: usize,
        mode: PlaceMode,
        last_pass: bool,
    ) -> Option<Vec<Vec<Placed>>> {
        let mut counts = vec![0usize; self.shapes.len()];
        let mut total_vol = 0u128;
        for &r in order.iter() {
            counts[r] += 1;
            total_vol += u128::from(self.shapes[r].volume);
        }
        let max_vol = u128::from(self.bin_vol).saturating_mul(target as u128);
        if total_vol > max_vol {
            return Some(Vec::new());
        }
        let total_slack = max_vol - total_vol;
        let mut waste_so_far = 0u128;

        let mut spaces = Vec::with_capacity(64);
        let mut bins = Vec::with_capacity(target);
        let mut pending: Vec<_> = order.iter().copied().enumerate().collect();
        let mut misses = Vec::with_capacity(order.len());
        let mut priorities = Vec::with_capacity(order.len());
        let mut rays = if mode == PlaceMode::Tight {
            Rays3D {
                bits: [1u128; 3],
                step: self.step,
                min_side: Rays3D::min_sides_from_counts(self.shapes, &counts, self.bin),
            }
        } else {
            Rays3D::from_counts(self.shapes, &counts, self.bin, self.step)
        };
        while !pending.is_empty() && bins.len() < target {
            check_bin_count_cap(bins.len()).ok()?;
            rays.min_side = Rays3D::min_sides_from_counts(self.shapes, &counts, self.bin);
            spaces.clear();
            spaces.push(self.stock);
            let mut placements = Vec::new();
            let mut bin_used = 0u64;
            for (i, row) in pending.drain(..) {
                if let Some((p, _)) = self.choose_in_bin(&spaces, row, &rays, mode)? {
                    self.subtract(&mut spaces, p.occupied, rays.min_side)?;
                    counts[row] -= 1;
                    bin_used = bin_used.saturating_add(self.shapes[row].volume);
                    priorities.push((2 * i + 1, row));
                    placements.push(p);
                } else {
                    misses.push((i, row));
                }
            }
            if placements.is_empty() {
                return None;
            }
            bins.push(placements);
            std::mem::swap(&mut pending, &mut misses);
            waste_so_far += u128::from(self.bin_vol.saturating_sub(bin_used));
            if last_pass && !pending.is_empty() && waste_so_far > total_slack {
                break;
            }
        }
        if !pending.is_empty() {
            priorities.extend(pending);
            priorities.sort_unstable();
            for (row, (_, id)) in order.iter_mut().zip(priorities) {
                *row = id;
            }
            bins.clear();
        }
        Some(bins)
    }

    /// Recreate `k` bins simultaneously for Goal-Driven Ruin-and-Recreate,
    /// returning `(rebuilt_bins, unplaced_rows)`. Supports 4 scoring rules
    /// (tight gap, volume fit, DFTRC corner distance, DBL) + 5% integer blink.
    fn recreate_k_spaces(
        &mut self,
        order: &[usize],
        k: usize,
        min_side: [u32; 3],
        rule: u8,
        blink: bool,
        rng: &mut SmallRng,
    ) -> Option<(Vec<Vec<Placed>>, Vec<usize>)> {
        let mut spaces: Vec<Vec<Space>> = vec![vec![self.stock]; k];
        let mut out: Vec<Vec<Placed>> = vec![Vec::new(); k];
        let mut left = Vec::new();
        for &row in order {
            let sh = &self.shapes[row];
            let mut best_k: (i128, u64, u64) = (i128::MAX, u64::MAX, u64::MAX);
            let mut best: Option<(usize, Placed)> = None;
            for (bi, sp) in spaces.iter().enumerate() {
                self.budget =
                    self.budget.checked_sub(sp.len().saturating_mul(sh.rotations.len()))?;
                for &Space { lo, hi, .. } in sp {
                    let span = [hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]];
                    let sp_vol = volume_u64(span[0], span[1], span[2]);
                    for &(rotation, size) in &sh.rotations {
                        if size[0] > span[0] || size[1] > span[1] || size[2] > span[2] {
                            continue;
                        }
                        if blink && rng.next_u32().is_multiple_of(20) {
                            continue;
                        }
                        let mut q = [span[0] - size[0], span[1] - size[1], span[2] - size[2]];
                        q.sort_unstable();
                        let sc: (i128, u64, u64) = match rule {
                            0 => (i128::from(q[0]), u64::from(q[1]), u64::from(q[2])),
                            1 => (
                                i128::from(sp_vol.saturating_sub(sh.volume)),
                                u64::from(q[0]),
                                u64::from(q[1]),
                            ),
                            2 => {
                                // DFTRC: maximize squared distance to far corner (negated).
                                let dx = i128::from(self.bin[0] - (lo[0] + size[0]));
                                let dy = i128::from(self.bin[1] - (lo[1] + size[1]));
                                let dz = i128::from(self.bin[2] - (lo[2] + size[2]));
                                (-(dx * dx + dy * dy + dz * dz), u64::from(q[0]), u64::from(q[1]))
                            }
                            _ => (
                                i128::from(lo[2] + size[2]),
                                u64::from(lo[1] + size[1]),
                                u64::from(lo[0] + size[0]),
                            ),
                        };
                        if sc < best_k {
                            best_k = sc;
                            let occ =
                                Space::new(lo, [lo[0] + size[0], lo[1] + size[1], lo[2] + size[2]]);
                            best = Some((bi, Placed { row, rotation, occupied: occ }));
                        }
                    }
                }
            }
            if let Some((bi, p)) = best {
                out[bi].push(p);
                self.subtract(&mut spaces[bi], p.occupied, min_side)?;
            } else {
                left.push(row);
            }
        }
        Some((out, left))
    }
}

/// 3D Lazy Slicing Tree with exact O(1) per-node slack (`room`) propagation.
/// Uses explicit stacks for room updates and emission so deep trees never overflow.
#[derive(Clone, Copy)]
struct SliceNode3D {
    /// `0`, `1`, `2` for X/Y/Z split; `u8::MAX` for leaf.
    axis: u8,
    left: usize,
    right: usize,
    parent: usize,
    size: [u32; 3],
    room: [u32; 3],
    row: usize,
    rotation: Rotation3D,
}

struct SlicingTree3D {
    nodes: Vec<SliceNode3D>,
    root: usize,
    stack: Vec<(usize, [u32; 3])>,
}

const NO_NODE: usize = usize::MAX;

impl SlicingTree3D {
    fn new() -> Self {
        Self { nodes: Vec::with_capacity(32), root: NO_NODE, stack: Vec::with_capacity(32) }
    }

    fn clear(&mut self) {
        self.nodes.clear();
        self.root = NO_NODE;
    }

    fn push_room(&mut self, bin: [u32; 3]) {
        if self.root == NO_NODE {
            return;
        }
        self.stack.clear();
        self.stack.push((self.root, bin));
        while let Some((v, avail)) = self.stack.pop() {
            self.nodes[v].room = avail;
            let ax = self.nodes[v].axis;
            if ax == u8::MAX {
                continue;
            }
            let axis = ax as usize;
            let a = self.nodes[v].left;
            let b = self.nodes[v].right;
            let mut ra = avail;
            let mut rb = avail;
            ra[axis] = avail[axis].saturating_sub(self.nodes[b].size[axis]);
            rb[axis] = avail[axis].saturating_sub(self.nodes[a].size[axis]);
            self.stack.push((b, rb));
            self.stack.push((a, ra));
        }
    }

    fn insert(
        &mut self,
        target: usize,
        axis: u8,
        row: usize,
        rotation: Rotation3D,
        size: [u32; 3],
        bin: [u32; 3],
    ) {
        let leaf = self.nodes.len();
        self.nodes.push(SliceNode3D {
            axis: u8::MAX,
            left: NO_NODE,
            right: NO_NODE,
            parent: NO_NODE,
            size,
            room: bin,
            row,
            rotation,
        });
        if target == NO_NODE {
            self.root = leaf;
            return;
        }
        let join = self.nodes.len();
        let parent = self.nodes[target].parent;
        self.nodes.push(SliceNode3D {
            axis,
            left: target,
            right: leaf,
            parent,
            size: [0; 3],
            room: [0; 3],
            row: 0,
            rotation: Rotation3D::Xyz,
        });
        self.nodes[target].parent = join;
        self.nodes[leaf].parent = join;
        if parent == NO_NODE {
            self.root = join;
        } else if self.nodes[parent].left == target {
            self.nodes[parent].left = join;
        } else {
            self.nodes[parent].right = join;
        }
        let mut cur = join;
        while cur != NO_NODE {
            let ax = self.nodes[cur].axis as usize;
            let la = self.nodes[self.nodes[cur].left].size;
            let lb = self.nodes[self.nodes[cur].right].size;
            let mut sz = [la[0].max(lb[0]), la[1].max(lb[1]), la[2].max(lb[2])];
            sz[ax] = la[ax] + lb[ax];
            self.nodes[cur].size = sz;
            cur = self.nodes[cur].parent;
        }
        self.push_room(bin);
    }

    fn emit(&mut self, out: &mut Vec<Placed>) {
        if self.root == NO_NODE {
            return;
        }
        self.stack.clear();
        self.stack.push((self.root, [0, 0, 0]));
        while let Some((v, origin)) = self.stack.pop() {
            let n = self.nodes[v];
            if n.axis == u8::MAX {
                let hi = [origin[0] + n.size[0], origin[1] + n.size[1], origin[2] + n.size[2]];
                out.push(Placed {
                    row: n.row,
                    rotation: n.rotation,
                    occupied: Space { lo: origin, hi, key: 0 },
                });
                continue;
            }
            let ax = n.axis as usize;
            let mut right_origin = origin;
            right_origin[ax] += self.nodes[n.left].size[ax];
            self.stack.push((n.right, right_origin));
            self.stack.push((n.left, origin));
        }
    }
}

fn recreate_k_guillotine(
    trees: &mut Vec<SlicingTree3D>,
    cfg: &Rr3DConfig<'_>,
    order: &[usize],
    mv: RrMove3D,
    rng: &mut SmallRng,
    budget: &mut usize,
) -> Option<(Vec<Vec<Placed>>, Vec<usize>)> {
    let Rr3DConfig { shapes, bin_dims: bin, .. } = *cfg;
    let RrMove3D { k, rule, blink } = mv;
    if trees.len() < k {
        trees.resize_with(k, SlicingTree3D::new);
    }
    for tree in trees.iter_mut().take(k) {
        tree.clear();
    }
    let mut left = Vec::new();
    for &row in order {
        let sh = &shapes[row];
        let mut best_k = (u64::MAX, u64::MAX);
        let mut best: Option<(usize, usize, u8, Rotation3D, [u32; 3])> = None;
        for (bi, tree) in trees.iter().take(k).enumerate() {
            if tree.nodes.is_empty() {
                for &(rotation, size) in &sh.rotations {
                    let gap = (bin[0] - size[0]).min(bin[1] - size[1]).min(bin[2] - size[2]);
                    let sc = (u64::MAX - 2, u64::from(gap));
                    if sc < best_k {
                        best_k = sc;
                        best = Some((bi, NO_NODE, 0, rotation, size));
                    }
                }
                continue;
            }
            *budget = budget.checked_sub(tree.nodes.len().saturating_mul(sh.rotations.len()))?;
            for (vi, node) in tree.nodes.iter().enumerate() {
                for &(rotation, size) in &sh.rotations {
                    if size[0] > node.room[0] || size[1] > node.room[1] || size[2] > node.room[2] {
                        continue;
                    }
                    for ax in 0..3usize {
                        let sum_ax = node.size[ax].saturating_add(size[ax]);
                        if sum_ax > node.room[ax] {
                            continue;
                        }
                        if blink && rng.next_u32().is_multiple_of(20) {
                            continue;
                        }
                        let rem = node.room[ax] - sum_ax;
                        let a1 = (ax + 1) % 3;
                        let a2 = (ax + 2) % 3;
                        let b1 = node.size[a1].max(size[a1]);
                        let b2 = node.size[a2].max(size[a2]);
                        let bbox = volume_u64(sum_ax, b1, b2);
                        let vn = volume_u64(node.size[0], node.size[1], node.size[2]);
                        let dead = bbox.saturating_sub(vn).saturating_sub(sh.volume);
                        let min_diff =
                            node.size[a1].abs_diff(size[a1]).min(node.size[a2].abs_diff(size[a2]));
                        let sc = if rule.is_multiple_of(2) {
                            (dead, u64::from(rem))
                        } else {
                            (u64::from(rem.min(min_diff)), dead)
                        };
                        if sc < best_k {
                            best_k = sc;
                            best = Some((bi, vi, ax as u8, rotation, size));
                        }
                    }
                }
            }
        }
        if let Some((bi, vi, ax, rotation, size)) = best {
            trees[bi].insert(vi, ax, row, rotation, size, bin);
        } else {
            left.push(row);
        }
    }
    let mut out = Vec::with_capacity(k);
    for tree in trees.iter_mut().take(k) {
        let mut placements = Vec::new();
        tree.emit(&mut placements);
        out.push(placements);
    }
    Some((out, left))
}

fn materialize_bin(problem: &ThreeDProblem, bin: Vec<Placed>) -> (usize, Vec<Placement3D>) {
    let placements = bin
        .into_iter()
        .map(|p| {
            let Space { lo: [x, y, z], hi, .. } = p.occupied;
            Placement3D {
                name: problem.demands[p.row].name.clone(),
                x,
                y,
                z,
                width: hi[0] - x,
                height: hi[1] - y,
                depth: hi[2] - z,
                rotation: p.rotation,
            }
        })
        .collect();
    (0, placements)
}

fn materialize_bins(problem: &ThreeDProblem, bins: Vec<Vec<Placed>>) -> MaterializedBins {
    bins.into_iter().map(|bin| materialize_bin(problem, bin)).collect()
}

fn extract_bin_rows(problem: &ThreeDProblem, solution: &ThreeDSolution) -> Option<Vec<Vec<usize>>> {
    if !solution.unplaced.is_empty() {
        return None;
    }
    let mut remaining: Vec<usize> = problem.demands.iter().map(|d| d.quantity).collect();
    let mut bin_rows = Vec::with_capacity(solution.layouts.len());
    for layout in &solution.layouts {
        let mut rows = Vec::with_capacity(layout.placements.len());
        for p in &layout.placements {
            let row = problem.demands.iter().enumerate().position(|(idx, d)| {
                remaining[idx] > 0
                    && d.name == p.name
                    && d.allowed_rotations.contains(p.rotation)
                    && p.rotation.apply(d.width, d.height, d.depth) == (p.width, p.height, p.depth)
            })?;
            remaining[row] -= 1;
            rows.push(row);
        }
        bin_rows.push(rows);
    }
    remaining.into_iter().all(|q| q == 0).then_some(bin_rows)
}

#[derive(Clone)]
enum BinData {
    Seed(Vec<Placement3D>),
    Packed(Vec<Placed>),
}

#[derive(Clone)]
struct RrBin {
    data: BinData,
    rows: Vec<usize>,
    used: u64,
}

/// Both the initial seed and each successful rebuild have at least two
/// bins before we try to remove another one.
fn dissolve_emptiest(bins: &mut Vec<RrBin>) -> (Vec<usize>, u128) {
    let index =
        (1..bins.len()).fold(0, |best, i| if bins[i].used < bins[best].used { i } else { best });
    let bin = bins.swap_remove(index);
    (bin.rows, u128::from(bin.used))
}

fn finalize_bins(problem: &ThreeDProblem, bins: Vec<BinData>) -> MaterializedBins {
    bins.into_iter()
        .map(|data| match data {
            BinData::Seed(placements) => (0usize, placements),
            BinData::Packed(placed) => materialize_bin(problem, placed),
        })
        .collect()
}

struct Rr3DConfig<'a> {
    bin_dims: [u32; 3],
    step: [u32; 3],
    min_side: [u32; 3],
    shapes: &'a [Shape],
    lower: usize,
    guillotine: bool,
    probe_budget: usize,
}

/// Goal-Driven Ruin-and-Recreate for 3D packing: dissolves the emptiest bin into
/// an unplaced pool and iteratively ruins 1..=3 bins, rebuilding them with SWAR
/// maximal empty spaces (unrestricted) or 3D Lazy Slicing Trees (guillotine).
/// Pure deterministic integer plateau-walk acceptance (`new_pool_vol <= cur_pool_vol`).
fn goal_driven_rr_3d(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    cfg: &Rr3DConfig<'_>,
    seed_layouts: MaterializedBins,
    seed_rows: Vec<Vec<usize>>,
) -> (Option<MaterializedBins>, usize, usize) {
    let Rr3DConfig { bin_dims, step, min_side, shapes, lower, guillotine, probe_budget } = *cfg;
    let lower = lower.max(1);
    let mut cur: Vec<RrBin> = seed_layouts
        .into_iter()
        .zip(seed_rows)
        .map(|((_, placements), rows)| {
            let used = rows.iter().map(|&r| shapes[r].volume).sum();
            RrBin { data: BinData::Seed(placements), rows, used }
        })
        .collect();

    let start_bins = cur.len();
    if start_bins <= lower {
        return (None, 0, 0);
    }
    let mut best_bins: Option<Vec<BinData>> = None;

    // Dissolve the emptiest bin into the initial pool to target `start_bins - 1`.
    let (mut pool, mut pool_vol) = dissolve_emptiest(&mut cur);
    let mut best_pool_vol = pool_vol;
    let mut since_improve = 0usize;

    let seed = options.seed.unwrap_or(0x4355_424F_4944_3344) ^ (start_bins as u64);
    let mut rng = SmallRng::seed_from_u64(seed);
    let max_iters = (start_bins.saturating_mul(20)).clamp(100, 360);
    let stall_limit = (max_iters / 2).max(45);
    let mut search = Search::new(bin_dims, step, shapes, probe_budget);
    let mut trees: Vec<SlicingTree3D> = Vec::new();
    let mut pick = Vec::with_capacity(4);
    let mut combined = Vec::with_capacity(128);
    let mut keyed: Vec<(u64, usize)> = Vec::with_capacity(128);
    let mut iters = 0usize;

    for _ in 0..max_iters {
        if search.budget < 256 || since_improve >= stall_limit {
            break;
        }
        if pool.is_empty() {
            if cur.len() <= lower {
                break;
            }
            // Each attempt removes one bin. Rebuilding only replaces or
            // removes bins, so every completed layout strictly improves.
            best_bins = Some(cur.iter().map(|b| b.data.clone()).collect());
            (pool, pool_vol) = dissolve_emptiest(&mut cur);
            best_pool_vol = pool_vol;
            since_improve = 0;
            continue;
        }
        iters += 1;

        let k = ((rng.next_u32() % 3) as usize + 1).min(cur.len());
        pick.clear();
        while pick.len() < k {
            let mut c = (rng.next_u32() as usize) % cur.len();
            let c2 = (rng.next_u32() as usize) % cur.len();
            if cur[c2].used < cur[c].used && (rng.next_u32() & 1) == 0 {
                c = c2;
            }
            if !pick.contains(&c) {
                pick.push(c);
            }
        }

        combined.clear();
        combined.extend_from_slice(&pool);
        for &c in &pick {
            combined.extend_from_slice(&cur[c].rows);
        }

        let mode = rng.next_u32() % 4;
        let noise_band: u64 = match rng.next_u32() % 3 {
            0 => 0,
            1 => 150,
            _ => 300,
        };
        keyed.clear();
        for &row in &combined {
            let sh = &shapes[row];
            let base = match mode {
                0 => sh.cbrt_vol,
                1 => sh.max_side,
                2 => sh.sqrt_max_face,
                _ => sh.sum_sides,
            };
            let factor = if noise_band == 0 {
                1000
            } else {
                let delta = u64::from(rng.next_u32()) % (2 * noise_band + 1);
                1000 - noise_band + delta
            };
            keyed.push((base.saturating_mul(factor), row));
        }
        keyed.sort_unstable_by_key(|&(k, row)| (Reverse(k), row));
        combined.clear();
        combined.extend(keyed.iter().map(|&(_, r)| r));

        let mv = RrMove3D { k, rule: (rng.next_u32() % 4) as u8, blink: (rng.next_u32() & 1) == 1 };
        let rebuilt = if guillotine {
            recreate_k_guillotine(&mut trees, cfg, &combined, mv, &mut rng, &mut search.budget)
        } else {
            search.recreate_k_spaces(&combined, k, min_side, mv.rule, mv.blink, &mut rng)
        };
        let Some((bins_out, left)) = rebuilt else {
            break;
        };

        let new_vol: u128 = left.iter().map(|&r| u128::from(shapes[r].volume)).sum();
        if new_vol <= pool_vol {
            for (j, placed) in bins_out.into_iter().enumerate() {
                let rows: Vec<usize> = placed.iter().map(|p| p.row).collect();
                let used = rows.iter().map(|&r| shapes[r].volume).sum();
                cur[pick[j]] = RrBin { data: BinData::Packed(placed), rows, used };
            }
            // Drop any emptied bins immediately so R&R never bills an empty bin.
            cur.retain(|b| !b.rows.is_empty());
            pool = left;
            pool_vol = new_vol;
            if new_vol < best_pool_vol {
                best_pool_vol = new_vol;
                since_improve = 0;
            } else {
                since_improve += 1;
            }
        } else {
            since_improve += 1;
        }
    }

    cur.retain(|b| !b.rows.is_empty());
    // Also retain a successful last move when the probe or iteration cap hit.
    if pool.is_empty() {
        best_bins = Some(cur.into_iter().map(|b| b.data).collect());
    }
    let best_layouts = best_bins.map(|bins| finalize_bins(problem, bins));
    let used_probes = probe_budget.saturating_sub(search.budget);
    (best_layouts, iters, used_probes)
}

fn prepare_shapes(
    problem: &ThreeDProblem,
    bin_dims: [u32; 3],
) -> (Vec<Shape>, Vec<usize>, [u32; 3], [u32; 3]) {
    let count: usize = problem.demands.iter().map(|d| d.quantity).sum();
    let stock = Space::new([0; 3], bin_dims);
    let mut step = [0u32; 3];
    let mut min_side = bin_dims;
    let mut shapes = Vec::with_capacity(problem.demands.len());
    let mut order = Vec::with_capacity(count);
    for (row, d) in problem.demands.iter().enumerate() {
        let item = ItemInstance3D {
            demand_index: row,
            name: String::new(),
            width: d.width,
            height: d.height,
            depth: d.depth,
            allowed_rotations: d.allowed_rotations,
        };
        let mut rotations = Vec::new();
        for (r, x, y, z) in item.orientations() {
            let size = [x, y, z];
            if stock.contains(Space::new([0; 3], size)) {
                for a in 0..3 {
                    step[a] = gcd(step[a], size[a]);
                    min_side[a] = min_side[a].min(size[a]);
                }
                rotations.push((r, size));
            }
        }
        let (x, y, z) = (d.width, d.height, d.depth);
        let volume = volume_u64(x, y, z);
        let area = surface_area_u64(x, y) + surface_area_u64(x, z) + surface_area_u64(y, z);
        let max_face =
            surface_area_u64(x, y).max(surface_area_u64(x, z)).max(surface_area_u64(y, z));
        shapes.push(Shape {
            rotations,
            volume,
            area,
            cbrt_vol: icbrt_u64(volume).max(1),
            sqrt_max_face: max_face.isqrt().max(1),
            max_side: u64::from(x.max(y).max(z)),
            sum_sides: u64::from(x) + u64::from(y) + u64::from(z),
        });
        order.extend(std::iter::repeat_n(row, d.quantity));
    }
    for s in &mut step {
        *s = (*s).max(1);
    }
    (shapes, order, step, min_side)
}

/// Challenge a single-stock unrestricted incumbent with SWAR-accelerated empty-space
/// SWO (`Rays3D` + DFTRC) followed by Goal-Driven Ruin-and-Recreate.
pub(super) fn candidate(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    incumbent: &ThreeDSolution,
    lower: u64,
) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else { return None };
    if options.guillotine_required || !(2..=MAX_BOXES).contains(&problem.demands.len()) {
        return None;
    }
    let count: usize = problem.demands.iter().map(|d| d.quantity).sum();
    let mut target = bin.quantity.unwrap_or(count).min(count);
    if incumbent.unplaced.is_empty() {
        target = target.min(incumbent.bin_count.saturating_sub(1));
    }
    if count > MAX_BOXES || (target as u64) < lower.max(1) {
        return None;
    }
    let bin_dims = [bin.width, bin.height, bin.depth];
    let (shapes, mut order, step, min_side) = prepare_shapes(problem, bin_dims);

    // Phase 1: Constructive SWO across classic Volume/Area x Tight/Spectral passes
    // (accelerated by 6-lane SWAR u128 dominance and cumulative-waste early abort).
    let phase1_cap = MAX_PROBES;
    let mut search = Search::new(bin_dims, step, &shapes, phase1_cap);
    let mut best: Option<Vec<Vec<Placed>>> = None;
    let mut iterations = 0usize;

    let schedules: [(bool, PlaceMode, usize); 4] = [
        (false, PlaceMode::Tight, 4),
        (false, PlaceMode::Spectral, 4),
        (true, PlaceMode::Tight, 4),
        (true, PlaceMode::Spectral, 4),
    ];

    'phase1: for (by_area, mode, passes) in schedules {
        order.sort_unstable_by_key(|&row| {
            let s = &shapes[row];
            let key = if by_area { s.area } else { s.volume };
            (Reverse(key), Reverse(s.volume), row)
        });
        for pass in 0..passes {
            iterations += 1;
            let Some(bins) =
                search.pack_bin_at_a_time(&mut order, target, mode, pass + 1 == passes)
            else {
                break 'phase1;
            };
            if !bins.is_empty() {
                target = bins.len().saturating_sub(1);
                best = Some(bins);
                if (target as u64) < lower.max(1) {
                    break 'phase1;
                }
            }
        }
    }
    let mut explored = phase1_cap.saturating_sub(search.budget);

    // Phase 2: Goal-Driven Ruin-and-Recreate starting from the best complete layout.
    let (mut layouts, seed_rows, already_better) = if let Some(bins) = best {
        let rows: Vec<Vec<usize>> =
            bins.iter().map(|b| b.iter().map(|p| p.row).collect()).collect();
        let mats = materialize_bins(problem, bins);
        (Some(mats), Some(rows), true)
    } else if let Some(rows) = extract_bin_rows(problem, incumbent) {
        let mats: Vec<(usize, Vec<Placement3D>)> =
            incumbent.layouts.iter().map(|b| (0, b.placements.clone())).collect();
        (Some(mats), Some(rows), false)
    } else {
        (None, None, false)
    };

    let lb = lower.max(1) as usize;
    if let (Some(cur_layouts), Some(cur_rows)) = (layouts.as_ref(), seed_rows)
        && cur_layouts.len() > lb
    {
        let cfg = Rr3DConfig {
            bin_dims,
            step,
            min_side,
            shapes: &shapes,
            lower: lb,
            guillotine: false,
            probe_budget: MAX_RR_PROBES,
        };
        let (rr_best, rr_iters, rr_probes) =
            goal_driven_rr_3d(problem, options, &cfg, cur_layouts.clone(), cur_rows);
        iterations += rr_iters;
        explored += rr_probes;
        if let Some(better) = rr_best {
            debug_assert!(better.len() < cur_layouts.len());
            layouts = Some(better);
        } else if !already_better {
            layouts = None;
        }
    } else if !already_better {
        layouts = None;
    }

    let metrics = SolverMetrics3D { iterations, explored_states: explored, ..Default::default() };
    let next =
        build_solution("adaptive_spaces", &problem.bins, layouts?, vec![], metrics, false).ok()?;
    next.is_better_than(incumbent).then_some(next)
}

/// Challenge a single-stock guillotine 3D incumbent using 3D Lazy Slicing Trees
/// inside Goal-Driven Ruin-and-Recreate. Every emitted bin is strictly guillotine.
pub(super) fn guillotine_candidate(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    incumbent: &ThreeDSolution,
    lower: u64,
) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else { return None };
    if !options.guillotine_required
        || !incumbent.unplaced.is_empty()
        || !(2..=MAX_BOXES).contains(&problem.demands.len())
    {
        return None;
    }
    let count: usize = problem.demands.iter().map(|d| d.quantity).sum();
    let lb = lower.max(1) as usize;
    if count > MAX_BOXES || incumbent.bin_count <= lb {
        return None;
    }
    let bin_dims = [bin.width, bin.height, bin.depth];
    let (shapes, _, step, min_side) = prepare_shapes(problem, bin_dims);
    let seed_rows = extract_bin_rows(problem, incumbent)?;
    let seed_layouts: Vec<(usize, Vec<Placement3D>)> =
        incumbent.layouts.iter().map(|b| (0, b.placements.clone())).collect();
    let cfg = Rr3DConfig {
        bin_dims,
        step,
        min_side,
        shapes: &shapes,
        lower: lb,
        guillotine: true,
        probe_budget: MAX_RR_PROBES,
    };
    let (rr_best, rr_iters, rr_probes) =
        goal_driven_rr_3d(problem, options, &cfg, seed_layouts, seed_rows);
    let best_layouts = rr_best?;
    if bin.quantity.is_some_and(|q| best_layouts.len() > q) {
        return None;
    }
    let metrics = SolverMetrics3D {
        iterations: rr_iters.max(1),
        explored_states: rr_probes,
        notes: vec!["3D lazy slicing-tree goal-driven ruin-and-recreate".into()],
        ..Default::default()
    };
    let next =
        build_solution("slicing_tree_rr_3d", &problem.bins, best_layouts, vec![], metrics, true)
            .ok()?;
    next.is_better_than(incumbent).then_some(next)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::{
        Bin3D, BoxDemand3D, RotationMask3D, auto::solve_auto, common::placements_overlap,
        extreme_points::solve_extreme_points,
    };

    impl Space {
        fn overlaps(self, other: Self) -> bool {
            (0..3).all(|a| self.lo[a] < other.hi[a] && other.lo[a] < self.hi[a])
        }
    }

    #[test]
    fn swar3_u128_containment_and_overlap_match_scalar_geometry() {
        let mut rng = SmallRng::seed_from_u64(0x3D57_4152);
        let max_c = 1_000_000u32;
        for _ in 0..5_000 {
            let lo1 = [
                rng.next_u32() % (max_c - 1),
                rng.next_u32() % (max_c - 1),
                rng.next_u32() % (max_c - 1),
            ];
            let hi1 = [
                lo1[0] + 1 + (rng.next_u32() % (max_c - lo1[0])),
                lo1[1] + 1 + (rng.next_u32() % (max_c - lo1[1])),
                lo1[2] + 1 + (rng.next_u32() % (max_c - lo1[2])),
            ];
            let lo2 = [
                rng.next_u32() % (max_c - 1),
                rng.next_u32() % (max_c - 1),
                rng.next_u32() % (max_c - 1),
            ];
            let hi2 = [
                lo2[0] + 1 + (rng.next_u32() % (max_c - lo2[0])),
                lo2[1] + 1 + (rng.next_u32() % (max_c - lo2[1])),
                lo2[2] + 1 + (rng.next_u32() % (max_c - lo2[2])),
            ];
            let a = Space::new(lo1, hi1);
            let b = Space::new(lo2, hi2);
            assert_eq!(swar3_contains(a.key, b.key), a.contains(b));
            assert_eq!(swar3_contains(b.key, a.key), b.contains(a));
            assert_eq!(swar3_contains(a.key, pack_space_overlap_dual(b)), a.overlaps(b));
            assert_eq!(swar3_contains(b.key, pack_space_overlap_dual(a)), b.overlaps(a));
        }
        let full = Space::new([0, 0, 0], [SWAR3_LANE_MAX; 3]);
        let corner = Space::new([SWAR3_LANE_MAX - 1; 3], [SWAR3_LANE_MAX; 3]);
        let origin = Space::new([0, 0, 0], [1, 1, 1]);
        assert!(swar3_contains(full.key, corner.key));
        assert!(swar3_contains(full.key, origin.key));
        assert!(!swar3_contains(corner.key, pack_space_overlap_dual(origin)));
        assert!(swar3_contains(full.key, pack_space_overlap_dual(corner)));
    }

    fn mixed() -> ThreeDProblem {
        let masks = [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL];
        let sizes = [[8, 3, 3], [6, 3, 2], [5, 4, 5], [2, 3, 4], [8, 6, 5], [5, 5, 7]];
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "bin".into(),
                width: 10,
                height: 9,
                depth: 8,
                cost: 1.0,
                quantity: Some(1),
            }],
            demands: sizes
                .into_iter()
                .enumerate()
                .map(|(i, [width, height, depth])| BoxDemand3D {
                    name: i.to_string(),
                    width,
                    height,
                    depth,
                    quantity: 1,
                    allowed_rotations: masks[i % 3],
                })
                .collect(),
        }
    }

    #[test]
    fn promoting_a_stranded_box_recovers_a_complete_mixed_rotation_layout() {
        let p = mixed();
        let opts = ThreeDOptions { multistart_runs: 0, ..Default::default() };
        let first = solve_extreme_points(&p, &opts).expect("ordinary construction");
        assert!(!first.unplaced.is_empty());
        let s = candidate(&p, &opts, &first, 1).expect("complete second attempt");
        assert_eq!((s.bin_count, s.metrics.iterations), (1, 2));
        assert!(!s.guillotine && !s.exact && s.unplaced.is_empty());
        assert!((1..=MAX_PROBES).contains(&s.metrics.explored_states));
        let pieces = &s.layouts[0].placements;
        let mut seen = [false; 6];
        for (i, a) in pieces.iter().enumerate() {
            let j = a.name.parse::<usize>().expect("row number");
            assert!(!std::mem::replace(&mut seen[j], true));
            let d = &p.demands[j];
            assert!(d.allowed_rotations.contains(a.rotation));
            assert_eq!(a.rotation.apply(d.width, d.height, d.depth), (a.width, a.height, a.depth));
            assert!(a.x + a.width <= 10 && a.y + a.height <= 9 && a.z + a.depth <= 8);
            assert!(pieces[..i].iter().all(|b| !placements_overlap(a, b)));
        }
        assert!(seen.into_iter().all(|v| v));
        assert!(candidate(&p, &opts, &s, 1).is_none());
        let auto = solve_auto(&p, &opts).expect("portfolio");
        assert!(auto.exact && auto.unplaced.is_empty());
        assert_eq!((auto.bin_count, auto.lower_bound), (1, Some(1.0)));
    }

    #[test]
    fn keeps_a_strict_improvement_after_tighter_attempts_with_duplicate_labels() {
        let mut p = mixed();
        p.demands = p.demands.split_off(4);
        for d in &mut p.demands {
            d.name = "same".into();
            d.quantity = 4;
        }
        p.bins[0].quantity = None;
        let opts = ThreeDOptions::default();
        let first = solve_extreme_points(&p, &opts).expect("ordinary construction");
        let s = candidate(&p, &opts, &first, 3).expect("pairs in four bins");
        assert!(s.bin_count < first.bin_count && s.unplaced.is_empty());
        assert_eq!(s.bin_count, 4);
        let mut copies = [0; 2];
        for bin in &s.layouts {
            for (i, a) in bin.placements.iter().enumerate() {
                assert_eq!(a.name, "same");
                let row = p
                    .demands
                    .iter()
                    .position(|d| {
                        d.allowed_rotations.contains(a.rotation)
                            && a.rotation.apply(d.width, d.height, d.depth)
                                == (a.width, a.height, a.depth)
                    })
                    .expect("original row");
                copies[row] += 1;
                assert!(bin.placements[..i].iter().all(|b| !placements_overlap(a, b)));
            }
        }
        assert_eq!(copies, [4, 4]);
        assert!(candidate(&p, &opts, &s, 3).is_none(), "retain the incumbent on a tie");
    }

    #[test]
    fn three_axis_gaps_match_bounded_sums_through_the_top_bit() {
        let mut p = mixed();
        p.demands.truncate(3);
        p.demands[0].width = 129;
        for d in &mut p.demands {
            d.allowed_rotations = RotationMask3D::XYZ;
        }
        let bin = [512; 3];
        let (shapes, _, step, _) = prepare_shapes(&p, bin);
        for counts in [[0, 1, 3], [1, 35, 0], [1, 1, 1]] {
            let rays = Rays3D::from_counts(&shapes, &counts, bin, step);
            for (axis, &unit) in step.iter().enumerate() {
                let mut sums = std::collections::BTreeSet::from([0]);
                for (shape, &copies) in shapes.iter().zip(&counts) {
                    let side = shape.rotations[0].1[axis];
                    for _ in 0..copies {
                        let new = sums.iter().map(|s| s + side).collect::<Vec<_>>();
                        sums.extend(new);
                    }
                }
                for gap in 0..128 * unit {
                    let nearest = sums.range(..=gap).next_back().expect("empty sum");
                    assert_eq!(rays.deficit(axis, gap), gap - nearest);
                }
                assert_eq!(rays.deficit(axis, 128 * unit), 0, "beyond the ray, charge no loss");
            }
        }
    }

    #[test]
    fn subtract_coalesces_equal_fragments_without_losing_both_copies() {
        let mut search = Search::new([4; 3], [1; 3], &[], 32);
        let mut spaces = vec![search.stock; 2];
        search.subtract(&mut spaces, Space::new([1; 3], [3; 3]), [1; 3]).expect("split");
        assert_eq!(spaces.len(), 6);
        for axis in 0..3 {
            let mut hi = [4; 3];
            hi[axis] = 1;
            let mut lo = [0; 3];
            lo[axis] = 3;
            assert!(spaces.contains(&Space::new([0; 3], hi)));
            assert!(spaces.contains(&Space::new(lo, [4; 3])));
        }
    }

    #[test]
    fn seed_rows_distinguish_identical_labels_by_allowed_rotation_and_quantity() {
        let mut p = mixed();
        p.demands.truncate(2);
        for d in &mut p.demands {
            d.name = "cube".into();
            (d.width, d.height, d.depth) = (2, 2, 2);
        }
        p.demands[1].allowed_rotations = RotationMask3D::ZYX;
        let mut seed = solve_extreme_points(&p, &ThreeDOptions::default()).expect("two cubes");
        let placements = &mut seed.layouts[0].placements;
        placements.sort_by_key(|item| Reverse(item.rotation.bit()));
        assert_eq!(extract_bin_rows(&p, &seed), Some(vec![vec![1, 0]]));
        seed.layouts[0].placements[0].rotation = Rotation3D::Xyz;
        assert!(extract_bin_rows(&p, &seed).is_none(), "identity copy exhausted");
        seed.layouts[0].placements.truncate(1);
        assert!(extract_bin_rows(&p, &seed).is_none(), "one copy absent");
        seed.unplaced.push(p.demands[1].clone());
        assert!(extract_bin_rows(&p, &seed).is_none(), "incomplete seed");
    }

    #[test]
    fn construction_aborts_when_a_remaining_box_has_no_fitting_orientation() {
        let mut p = mixed();
        p.demands.truncate(2);
        p.demands[0].width = 11;
        p.bins[0].quantity = None;
        let bin = [10, 9, 8];
        let (shapes, mut order, step, _) = prepare_shapes(&p, bin);
        let mut search = Search::new(bin, step, &shapes, MAX_PROBES);
        assert!(search.pack_bin_at_a_time(&mut order, 2, PlaceMode::Spectral, false).is_none());
        let opts = ThreeDOptions::default();
        let seed = solve_extreme_points(&p, &opts).expect("partial solution");
        assert!(!seed.unplaced.is_empty());
        assert!(candidate(&p, &opts, &seed, 1).is_none());
    }

    #[test]
    fn clearing_a_slicing_tree_leaves_no_stale_placements_or_room() {
        let mut tree = SlicingTree3D::new();
        let mut out = Vec::new();
        tree.insert(NO_NODE, 0, 0, Rotation3D::Xyz, [1; 3], [2; 3]);
        tree.insert(0, 0, 1, Rotation3D::Xyz, [1; 3], [2; 3]);
        tree.clear();
        tree.push_room([4; 3]);
        tree.emit(&mut out);
        assert!(out.is_empty());
        tree.insert(NO_NODE, 0, 2, Rotation3D::Xyz, [3; 3], [4; 3]);
        tree.emit(&mut out);
        assert_eq!(out.len(), 1);
        assert_eq!((out[0].row, out[0].occupied.hi), (2, [3; 3]));
        assert_eq!(tree.nodes[tree.root].room, [4; 3]);
    }

    #[test]
    fn exhausting_probes_partway_through_a_slicing_move_discards_the_partial_tree() {
        let mut p = mixed();
        p.demands.truncate(1);
        let d = &mut p.demands[0];
        (d.width, d.height, d.depth, d.quantity) = (1, 1, 1, 18);
        let bin_dims = [18, 1, 1];
        let bin = &mut p.bins[0];
        (bin.width, bin.height, bin.depth, bin.quantity) = (18, 1, 1, Some(2));
        let (shapes, _, step, min_side) = prepare_shapes(&p, bin_dims);
        let cfg = Rr3DConfig {
            bin_dims,
            step,
            min_side,
            shapes: &shapes,
            lower: 1,
            guillotine: true,
            probe_budget: 256,
        };
        let half = (0..9)
            .map(|x| Placed {
                row: 0,
                rotation: Rotation3D::Xyz,
                occupied: Space::new([x, 0, 0], [x + 1, 1, 1]),
            })
            .collect::<Vec<_>>();
        let seed = materialize_bins(&p, vec![half; 2]);
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let (best, iters, probes) = goal_driven_rr_3d(&p, &opts, &cfg, seed, vec![vec![0; 9]; 2]);
        // Successive insertions cost 1, 3, ..., 31 probes. The last box needs 33 more.
        assert!(best.is_none());
        assert_eq!((iters, probes), (1, 256));
    }

    #[test]
    fn slicing_rebuild_keeps_the_last_complete_pair_at_the_probe_limit() {
        let mut p = mixed();
        p.demands.truncate(2);
        p.bins[0].quantity = None;
        let bin_dims = [10, 9, 8];
        let (shapes, _, step, min_side) = prepare_shapes(&p, bin_dims);
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let seed = materialize_bins(
            &p,
            (0..2)
                .map(|row| {
                    vec![Placed {
                        row,
                        rotation: Rotation3D::Xyz,
                        occupied: Space::new([0; 3], shapes[row].rotations[0].1),
                    }]
                })
                .collect(),
        );
        let rows = vec![vec![0], vec![1]];
        let mut cfg = Rr3DConfig {
            bin_dims,
            step,
            min_side,
            shapes: &shapes,
            lower: 1,
            guillotine: true,
            probe_budget: 255,
        };
        let (best, iters, probes) = goal_driven_rr_3d(&p, &opts, &cfg, seed.clone(), rows.clone());
        assert!(best.is_none());
        assert_eq!((iters, probes), (0, 0));

        cfg.probe_budget = 256;
        cfg.lower = 2;
        let (best, iters, probes) = goal_driven_rr_3d(&p, &opts, &cfg, seed.clone(), rows.clone());
        assert!(best.is_none());
        assert_eq!((iters, probes), (0, 0), "the seed is already at the lower bound");
        cfg.lower = 1;
        let (best, iters, probes) = goal_driven_rr_3d(&p, &opts, &cfg, seed, rows);
        let bins = best.expect("the last permitted move joins both boxes");
        assert_eq!((iters, probes), (1, shapes[1].rotations.len()));
        assert_eq!(bins.len(), 1);
        let placed = &bins[0].1;
        assert_eq!(placed.len(), 2);
        assert!(!placements_overlap(&placed[0], &placed[1]));
    }

    #[test]
    fn slicing_rebuild_repeatedly_dissolves_bins_and_respects_stock() {
        let mut p = mixed();
        p.bins[0].quantity = None;
        p.demands.truncate(4);
        for d in &mut p.demands {
            (d.width, d.height, d.depth) = (5, 9, 8);
            d.allowed_rotations = RotationMask3D::XYZ;
        }
        let singles = (0..4)
            .map(|row| {
                vec![Placed {
                    row,
                    rotation: Rotation3D::Xyz,
                    occupied: Space::new([0; 3], [5, 9, 8]),
                }]
            })
            .collect();
        let seed = build_solution(
            "singles",
            &p.bins,
            materialize_bins(&p, singles),
            vec![],
            SolverMetrics3D::default(),
            true,
        )
        .expect("one box per bin");
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let pairs = guillotine_candidate(&p, &opts, &seed, 2).expect("two exact pairs");
        assert_eq!(pairs.bin_count, 2);
        assert!(pairs.guillotine);
        let mut rows = extract_bin_rows(&p, &pairs).expect("all copies").concat();
        rows.sort_unstable();
        assert_eq!(rows, [0, 1, 2, 3]);
        for layout in &pairs.layouts {
            assert_eq!(layout.waste_volume, 0);
            assert!(!placements_overlap(&layout.placements[0], &layout.placements[1]));
        }
        assert!(guillotine_candidate(&p, &opts, &pairs, 2).is_none());
        p.bins[0].quantity = Some(1);
        assert!(guillotine_candidate(&p, &opts, &seed, 2).is_none());
        p.bins[0].quantity = None;
        p.demands[0].quantity = MAX_BOXES;
        assert!(guillotine_candidate(&p, &opts, &seed, 2).is_none());
        p.demands.truncate(1);
        p.demands[0].quantity = 4;
        assert!(guillotine_candidate(&p, &opts, &seed, 2).is_none());
        assert!(candidate(&p, &ThreeDOptions::default(), &seed, 2).is_none());
    }

    #[test]
    fn skips_unsupported_modes_and_never_returns_a_partial() {
        let mut p = mixed();
        let opts = ThreeDOptions::default();
        let first = solve_extreme_points(&p, &opts).expect("ordinary construction");
        let slicing = ThreeDOptions { guillotine_required: true, ..Default::default() };
        assert!(candidate(&p, &slicing, &first, 1).is_none());
        assert!(guillotine_candidate(&p, &opts, &first, 1).is_none());
        assert!(guillotine_candidate(&p, &slicing, &first, first.bin_count as u64).is_none());
        let extra = Bin3D { name: "other".into(), ..p.bins[0].clone() };
        p.bins.push(extra);
        assert!(guillotine_candidate(&p, &slicing, &first, 1).is_none());
        assert!(candidate(&p, &opts, &first, 1).is_none());
        p.bins.truncate(1);
        p.demands[0].quantity = 3;
        assert!(candidate(&p, &opts, &first, 1).is_none(), "only one bin in stock");
        p.bins[0].quantity = None;
        p.demands[0].quantity = MAX_BOXES;
        assert!(candidate(&p, &opts, &first, 1).is_none(), "expansion budget");
    }
}
