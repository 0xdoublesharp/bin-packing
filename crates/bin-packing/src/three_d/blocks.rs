//! Recover slicing subtrees from pairs of boxes with matching faces.
//!
//! Uses shape-multiset quotienting (eliminating copy-permutation symmetry),
//! exact S3 group-action rotation closure for rotatable composite blocks,
//! scarce-face best-first joining, and slack-tolerant multiset exact cover.
//! Each join fills its bounding box exactly. Packing composite blocks is a
//! monotone restriction, so a miss or poor layout says nothing about optimality.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use super::common::{build_solution, surface_area_u64, volume_u64};
use super::extreme_points::{ExtremePointsScoring, solve_with_scoring_on_items};
use super::model::ItemInstance3D;
use super::{
    Placement3D, Rotation3D, RotationMask3D, SolverMetrics3D, ThreeDOptions, ThreeDProblem,
    ThreeDSolution,
};

const MAX_BOXES: usize = 512;
const MAX_PAIRS: usize = 32_768;
const MAX_ROUNDS: usize = 16;
const MAX_NODES: usize = 6_144;
const MAX_PROBES: usize = 65_536;
const MAX_COVER_BINS: usize = 64;
const MAX_FACE_PARTNERS_FIXED: usize = 128;
const MAX_FACE_PARTNERS_ROT: usize = 64;

const ALL_ROTATIONS: [Rotation3D; 6] = [
    Rotation3D::Xyz,
    Rotation3D::Xzy,
    Rotation3D::Yxz,
    Rotation3D::Yzx,
    Rotation3D::Zxy,
    Rotation3D::Zyx,
];

/// Axis permutation `[a, b, c]` such that `r.apply(v[0], v[1], v[2]) == (v[a], v[b], v[c])`.
pub(crate) fn perm(r: Rotation3D) -> [usize; 3] {
    match r {
        Rotation3D::Xyz => [0, 1, 2],
        Rotation3D::Xzy => [0, 2, 1],
        Rotation3D::Yxz => [1, 0, 2],
        Rotation3D::Yzx => [1, 2, 0],
        Rotation3D::Zxy => [2, 0, 1],
        Rotation3D::Zyx => [2, 1, 0],
    }
}

fn from_perm(p: [usize; 3]) -> Rotation3D {
    match p {
        [0, 1, 2] => Rotation3D::Xyz,
        [0, 2, 1] => Rotation3D::Xzy,
        [1, 0, 2] => Rotation3D::Yxz,
        [1, 2, 0] => Rotation3D::Yzx,
        [2, 0, 1] => Rotation3D::Zxy,
        _ => Rotation3D::Zyx,
    }
}

/// Group multiplication in S3: `compose(outer, inner).apply(v) == outer.apply(inner.apply(v))`.
pub(crate) fn compose(outer: Rotation3D, inner: Rotation3D) -> Rotation3D {
    let po = perm(outer);
    let pi = perm(inner);
    from_perm([pi[po[0]], pi[po[1]], pi[po[2]]])
}

/// Group inverse in S3: `compose(inv(r), r) == Xyz`.
pub(crate) fn inv(r: Rotation3D) -> Rotation3D {
    match r {
        Rotation3D::Yzx => Rotation3D::Zxy,
        Rotation3D::Zxy => Rotation3D::Yzx,
        other => other,
    }
}

fn apply_size(r: Rotation3D, s: [u32; 3]) -> [u32; 3] {
    let (w, h, d) = r.apply(s[0], s[1], s[2]);
    [w, h, d]
}

/// Exact S3 rotation subset stored as a 6-bit u8 mask internally for O(1) group algebra.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct RotSet(u8);

impl RotSet {
    const ALL: Self = Self(0b0011_1111);

    fn from_mask(m: RotationMask3D) -> Self {
        let mut bits = 0u8;
        for r in m.iter() {
            bits |= 1 << r.bit();
        }
        Self(bits)
    }

    fn contains(self, r: Rotation3D) -> bool {
        self.0 & (1 << r.bit()) != 0
    }

    fn iter(self) -> impl Iterator<Item = Rotation3D> {
        ALL_ROTATIONS.into_iter().filter(move |&r| self.contains(r))
    }

    /// All outer rotations `h` such that `compose(h, base)` lies in `self`.
    fn right_shift(self, base: Rotation3D) -> Self {
        if base == Rotation3D::Xyz || self == Self::ALL {
            return self;
        }
        let mut bits = 0u8;
        for h in ALL_ROTATIONS {
            if self.contains(compose(h, base)) {
                bits |= 1 << h.bit();
            }
        }
        Self(bits)
    }

    fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    fn count(self) -> u32 {
        self.0.count_ones()
    }
}

fn sorted3(mut s: [u32; 3]) -> [u32; 3] {
    if s[0] > s[1] {
        s.swap(0, 1);
    }
    if s[1] > s[2] {
        s.swap(1, 2);
    }
    if s[0] > s[1] {
        s.swap(0, 1);
    }
    s
}

/// Maximum third dimension `t` such that `sorted([t, u, v]) <= bs` (with `u <= v` and `bs` sorted).
/// A face that cannot fit in any orientation has zero available thickness.
fn max_thick_s3(u: u32, v: u32, bs: [u32; 3]) -> u32 {
    if u > bs[1] || v > bs[2] {
        0
    } else if u <= bs[0] && v <= bs[1] {
        bs[2]
    } else if u <= bs[0] {
        bs[1]
    } else {
        bs[0]
    }
}

/// Rotate `size` so axis `ax` becomes axis `0` (the join axis) and the other two
/// dimensions are ordered `u <= v`. Returns `(thick, u, v, g)`.
fn orient_face_s3(size: [u32; 3], ax: usize) -> (u32, u32, u32, Rotation3D) {
    let a1 = (ax + 1) % 3;
    let a2 = (ax + 2) % 3;
    if size[a1] <= size[a2] {
        (size[ax], size[a1], size[a2], from_perm([ax, a1, a2]))
    } else {
        (size[ax], size[a2], size[a1], from_perm([ax, a2, a1]))
    }
}

/// With all permutations allowed, equal thicknesses leave the same two
/// face dimensions. Keep the first orientation of each distinct thickness.
fn joinable_faces_s3(
    size: [u32; 3],
    bs: [u32; 3],
) -> impl Iterator<Item = (u32, u32, u32, u32, Rotation3D)> {
    (0..3).filter_map(move |axis| {
        let (thick, u, v, rotation) = orient_face_s3(size, axis);
        let limit = max_thick_s3(u, v, bs);
        (thick < limit && !size[..axis].contains(&thick)).then_some((u, v, thick, limit, rotation))
    })
}

fn face(size: [u32; 3], axis: usize) -> (usize, u32, u32) {
    (axis, size[(axis + 1) % 3], size[(axis + 2) % 3])
}

fn fits_bin(size: [u32; 3], bin: [u32; 3]) -> bool {
    size[0] <= bin[0] && size[1] <= bin[1] && size[2] <= bin[2]
}

fn fitting_rotation(size: [u32; 3], allowed: RotSet, bin: [u32; 3]) -> Option<Rotation3D> {
    if allowed.contains(Rotation3D::Xyz) && fits_bin(size, bin) {
        return Some(Rotation3D::Xyz);
    }
    allowed.iter().find(|&r| fits_bin(apply_size(r, size), bin))
}

/// Fast O(shapes) count of how many boxes participate in at least one valid fitting
/// matching-face join. Used to skip face-block search on unstructured orders.
fn face_match_count(
    shapes: &[ShapeInfo],
    bin: [u32; 3],
    s3_mode: bool,
    use_rotations: bool,
) -> usize {
    let bs = sorted3(bin);
    let mut bucket: BTreeMap<FaceKey, (u32, usize)> = BTreeMap::new();
    let mut matched = vec![false; shapes.len()];
    // The thinnest earlier block gives the most room for the next partner.
    let mut record = |key: FaceKey, thick: u32, limit: u32, i: usize| {
        if shapes[i].items.len() >= 2 && thick * 2 <= limit {
            matched[i] = true;
        }
        let first = bucket.entry(key).or_insert((thick, i));
        if first.1 != i && first.0 + thick <= limit {
            matched[i] = true;
            matched[first.1] = true;
        }
        if thick < first.0 {
            *first = (thick, i);
        }
    };
    for (si, sh) in shapes.iter().enumerate() {
        if s3_mode {
            for (u, v, thick, max_t, _) in joinable_faces_s3(sh.size, bs) {
                record((0, u, v), thick, max_t, si);
            }
        } else {
            let rots: Vec<Rotation3D> =
                if use_rotations { sh.allowed.iter().collect() } else { vec![Rotation3D::Xyz] };
            let mut seen_f: Vec<(usize, u32, u32, u32)> = Vec::new();
            for g in rots {
                let s = apply_size(g, sh.size);
                if !fits_bin(s, bin) {
                    continue;
                }
                for axis in 0..3 {
                    if s[axis] >= bin[axis] {
                        continue;
                    }
                    let (_, u, v) = face(s, axis);
                    let fkey = (axis, u, v, s[axis]);
                    if seen_f.contains(&fkey) {
                        continue;
                    }
                    seen_f.push(fkey);
                    record((axis, u, v), s[axis], bin[axis], si);
                }
            }
        }
    }
    shapes.iter().enumerate().filter(|&(i, _)| matched[i]).map(|(_, s)| s.items.len()).sum()
}

/// Sparse sorted multiset of `(shape_id, count)`.
type Counts = Vec<(u16, u16)>;

/// Merge two sparse count multisets if their sum stays within `supply`.
fn add_counts(a: &[(u16, u16)], b: &[(u16, u16)], supply: &[u16]) -> Option<Counts> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        let (sa, ca) = a[i];
        let (sb, cb) = b[j];
        if sa == sb {
            let sum = ca.checked_add(cb)?;
            if sum > supply[sa as usize] {
                return None;
            }
            out.push((sa, sum));
            i += 1;
            j += 1;
        } else if sa < sb {
            out.push((sa, ca));
            i += 1;
        } else {
            out.push((sb, cb));
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    Some(out)
}

#[derive(Clone)]
struct Block {
    size: [u32; 3],
    allowed: RotSet,
    counts: Counts,
    volume: u64,
    leaves: u16,
    source: Source,
}

impl Block {
    /// Every candidate list uses the same preferred fitting orientation.
    fn append_candidate(&self, id: usize, bin: [u32; 3], out: &mut Vec<(usize, Rotation3D)>) {
        if let Some(rotation) = fitting_rotation(self.size, self.allowed, bin) {
            out.push((id, rotation));
        }
    }
}

#[derive(Clone, Copy)]
enum Source {
    Shape(u16),
    Split {
        left: usize,
        g_left: Rotation3D,
        right: usize,
        g_right: Rotation3D,
        axis: usize,
        left_span: u32,
    },
}

struct ShapeInfo {
    size: [u32; 3],
    allowed: RotSet,
    /// Original `(demand_index, base_rotation)` identities belonging to this shape class.
    items: Vec<(usize, Rotation3D)>,
}

/// Build shape equivalence classes from the problem demands.
/// Each demand row chooses a canonical fitting rotation (`Xyz` preferred) and
/// retains its exact S3 right-shifted legal outer-rotation set.
fn build_shapes(problem: &ThreeDProblem, bin: [u32; 3]) -> Option<(Vec<ShapeInfo>, usize)> {
    let mut n = 0usize;
    let mut index: BTreeMap<([u32; 3], RotSet), usize> = BTreeMap::new();
    let mut shapes: Vec<ShapeInfo> = Vec::new();
    for (i, d) in problem.demands.iter().enumerate() {
        n = n.checked_add(d.quantity)?;
        if n > MAX_BOXES {
            return None;
        }
        let raw_set = RotSet::from_mask(d.allowed_rotations);
        let raw_size = [d.width, d.height, d.depth];
        let base_rot = fitting_rotation(raw_size, raw_set, bin)?;
        let size = apply_size(base_rot, raw_size);
        let allowed = raw_set.right_shift(base_rot);
        debug_assert!(allowed.contains(Rotation3D::Xyz));
        let key = (size, allowed);
        let shape_id = match index.get(&key) {
            Some(&id) => id,
            None => {
                let id = shapes.len();
                index.insert(key, id);
                shapes.push(ShapeInfo { size, allowed, items: Vec::new() });
                id
            }
        };
        shapes[shape_id].items.extend(std::iter::repeat_n((i, base_rot), d.quantity));
    }
    Some((shapes, n))
}

/// Exact-and-maximal 1D slab partition of a homogeneous face bucket `(axis, u, v)`.
/// Handles both exact bin spans (`== capacity`) and widened bins (`<= capacity`).
fn slab_pack_bucket(
    group: &[(u32, usize, Rotation3D)],
    blocks: &[Block],
    supply: &[u16],
    capacity: u32,
    exact_only: bool,
) -> Vec<Vec<(usize, Rotation3D)>> {
    // Fast thickest-first greedy pass over all copies in this bucket when they cover all items.
    let mut out = Vec::new();
    let mut rem = supply.to_vec();
    let mut avail = group.to_vec();
    avail.sort_unstable_by_key(|&(w, id, _)| (Reverse(w), id));

    // Greedily assemble tight slabs (thickest-first) without exceeding `supply`.
    let mut start_idx = 0usize;
    while start_idx < avail.len() {
        let (aw, aid, ag) = avail[start_idx];
        let can_anchor = blocks[aid].counts.iter().all(|&(s, c)| rem[s as usize] >= c);
        debug_assert!(aw < capacity);
        if !can_anchor {
            start_idx += 1;
            continue;
        }
        let mut row: Vec<(usize, Rotation3D)> = Vec::new();
        for &(s, c) in &blocks[aid].counts {
            rem[s as usize] -= c;
        }
        let mut room = capacity - aw;
        row.push((aid, ag));
        for &(w, id, g) in &avail[start_idx..] {
            if room == 0 {
                break;
            }
            while w <= room {
                let can = blocks[id].counts.iter().all(|&(s, c)| rem[s as usize] >= c);
                if !can {
                    break;
                }
                for &(s, c) in &blocks[id].counts {
                    rem[s as usize] -= c;
                }
                room -= w;
                row.push((id, g));
                if room == 0 {
                    break;
                }
            }
        }
        if (!exact_only || room == 0) && row.len() >= 2 {
            out.push(row);
        } else {
            for &(id, _) in &row {
                for &(s, c) in &blocks[id].counts {
                    rem[s as usize] += c;
                }
            }
            start_idx += 1;
        }
    }
    out
}

struct CoverCtx<'a> {
    candidates: &'a [(usize, Rotation3D)],
    by_shape: &'a [Vec<usize>],
    target: usize,
    max_cand_vol: u64,
    max_cand_leaves: usize,
}

/// A lossless multiset key. Single-copy shapes need just one bit.
/// For supply s > 1, let G be the first power of two greater than s.
/// Allocate a field of width log2(G) + 1 with guard bit G. Two valid
/// counts sum to at most 2s. Adding G - s - 1 sets the guard precisely
/// when their sum exceeds s, without reaching 2G or carrying into an
/// adjacent field. Singletons must be checked before the addition.
struct PackedCounts {
    singletons: u128,
    guards: u128,
    bias: u128,
    /// One word per forest node, initially the unit vectors for leaves.
    words: Vec<u128>,
}

impl PackedCounts {
    fn new(supply: &[u16]) -> Option<Self> {
        let mut bits = 0;
        let mut singletons = 0;
        let mut guards = 0;
        let mut bias = 0;
        let mut words = Vec::with_capacity(supply.len());
        for &n in supply {
            let width = if n == 1 { 1 } else { n.checked_ilog2()? + 2 };
            if bits + width > u128::BITS {
                return None;
            }
            let unit = 1u128 << bits;
            words.push(unit);
            if n == 1 {
                singletons |= unit;
            } else {
                let guard = 1u128 << (width - 1);
                guards |= guard << bits;
                bias |= (guard - u128::from(n) - 1) << bits;
            }
            bits += width;
        }
        Some(Self { singletons, guards, bias, words })
    }

    fn combine(&self, left: u128, right: u128) -> Option<u128> {
        if left & right & self.singletons != 0 {
            return None;
        }
        let sum = left + right;
        ((sum + self.bias) & self.guards == 0).then_some(sum)
    }
}

#[derive(Eq, Hash, PartialEq)]
enum Inventory {
    Packed(u128),
    Sparse(Counts),
}

struct MultisetForest {
    blocks: Vec<Block>,
    supply: Vec<u16>,
    packed: Option<PackedCounts>,
    /// Only queried by key. Traversal order is independent of the hash seed.
    seen: HashMap<([u32; 3], Inventory), (usize, RotSet)>,
    budget: usize,
    s3_mode: bool,
}

impl MultisetForest {
    fn can_join(&self) -> bool {
        self.budget > 0 && self.blocks.len() < MAX_NODES
    }

    fn new(shapes: &[ShapeInfo], budget: usize, s3_mode: bool) -> Self {
        let mut blocks = Vec::with_capacity(shapes.len() * 4);
        let supply: Vec<_> = shapes.iter().map(|sh| sh.items.len() as u16).collect();
        let packed = PackedCounts::new(&supply);
        let mut seen = HashMap::with_capacity(shapes.len());
        for (id, sh) in shapes.iter().enumerate() {
            let counts = vec![(id as u16, 1u16)];
            let vol = volume_u64(sh.size[0], sh.size[1], sh.size[2]);
            let canon_size = if s3_mode { sorted3(sh.size) } else { sh.size };
            let inventory = match &packed {
                Some(p) => Inventory::Packed(p.words[id]),
                None => Inventory::Sparse(counts.clone()),
            };
            seen.insert((canon_size, inventory), (id, sh.allowed));
            blocks.push(Block {
                size: sh.size,
                allowed: sh.allowed,
                counts,
                volume: vol,
                leaves: 1,
                source: Source::Shape(id as u16),
            });
        }
        Self { blocks, supply, packed, seen, budget, s3_mode }
    }

    fn try_join_inner(
        &mut self,
        pair: JoinPair,
        bin: [u32; 3],
        allow_existing: bool,
    ) -> Option<(usize, Rotation3D)> {
        let JoinPair { left, g_left, right, g_right, axis } = pair;
        if !self.can_join() {
            return None;
        }
        self.budget -= 1;
        let merged =
            || add_counts(&self.blocks[left].counts, &self.blocks[right].counts, &self.supply);
        let inventory = match &self.packed {
            Some(p) => Inventory::Packed(p.combine(p.words[left], p.words[right])?),
            None => Inventory::Sparse(merged()?),
        };
        let sl = apply_size(g_left, self.blocks[left].size);
        let sr = apply_size(g_right, self.blocks[right].size);
        if sl[(axis + 1) % 3] != sr[(axis + 1) % 3] || sl[(axis + 2) % 3] != sr[(axis + 2) % 3] {
            return None;
        }
        let mut size = sl;
        size[axis] = size[axis].checked_add(sr[axis])?;
        let allowed = if self.s3_mode {
            RotSet::ALL
        } else {
            self.blocks[left]
                .allowed
                .right_shift(g_left)
                .intersect(self.blocks[right].allowed.right_shift(g_right))
        };
        fitting_rotation(size, allowed, bin)?;
        let canon_size = if self.s3_mode { sorted3(size) } else { size };
        let entry = self.seen.entry((canon_size, inventory));
        if let std::collections::hash_map::Entry::Occupied(old) = &entry {
            let &(old_id, old_rot) = old.get();
            if (old_rot.0 & allowed.0) == allowed.0 {
                // Canonical S3 keys forget the axis on which the slab was built.
                // Continue on the requested face even when a different join built it.
                if !allow_existing {
                    return None;
                }
                let old_size = self.blocks[old_id].size;
                let rotation = old_rot.iter().find(|&r| apply_size(r, old_size) == size)?;
                return Some((old_id, rotation));
            }
        }
        // Only materialize sparse counts for surviving blocks. The cover
        // search still verifies those counts against the original supply.
        let counts = match &entry.key().1 {
            Inventory::Packed(word) => {
                let counts = merged()?;
                self.packed.as_mut()?.words.push(*word);
                counts
            }
            Inventory::Sparse(counts) => counts.clone(),
        };
        let id = self.blocks.len();
        let vol = volume_u64(size[0], size[1], size[2]);
        let leaves = self.blocks[left].leaves.saturating_add(self.blocks[right].leaves);
        entry.insert_entry((id, allowed));
        self.blocks.push(Block {
            size,
            allowed,
            counts,
            volume: vol,
            leaves,
            source: Source::Split { left, g_left, right, g_right, axis, left_span: sl[axis] },
        });
        Some((id, Rotation3D::Xyz))
    }

    fn try_join(
        &mut self,
        left: usize,
        g_left: Rotation3D,
        right: usize,
        g_right: Rotation3D,
        axis: usize,
        bin: [u32; 3],
    ) -> Option<usize> {
        self.try_join_inner(JoinPair { left, g_left, right, g_right, axis }, bin, false)
            .map(|(id, _)| id)
    }

    /// Level-order (BFS) block merging with shape-multiset quotienting, S3 orbit
    /// canonicalization (when all boxes allow all 6 rotations), and slab completion.
    fn explore(&mut self, bin: [u32; 3], use_rotations: bool) -> Vec<(usize, Rotation3D)> {
        let bs = sorted3(bin);
        let mut faces: BTreeMap<FaceKey, Vec<SlabEntry>> = BTreeMap::new();
        let mut queue: VecDeque<usize> = (0..self.blocks.len()).collect();
        let mut extended = vec![false; MAX_NODES];
        let mut exact_roots: Vec<(usize, Rotation3D)> = Vec::new();
        let mut exact_seen = BTreeSet::new();
        let bin_volume = volume_u64(bin[0], bin[1], bin[2]);
        // Every leaf and join has a fitting rotation. Equality of volumes
        // therefore implies an exact fill, including axis permutations.
        let mut record_exact = |id: usize, block: &Block| {
            if block.volume != bin_volume {
                return false;
            }
            if exact_seen.insert(id) {
                block.append_candidate(id, bin, &mut exact_roots);
            }
            true
        };
        let s3_mode = self.s3_mode;
        let is_full_face = |(axis, u, v): FaceKey| {
            if s3_mode {
                (u, v) == (bs[0], bs[1]) || (u, v) == (bs[0], bs[2]) || (u, v) == (bs[1], bs[2])
            } else {
                (axis, u, v) == face(bin, axis)
            }
        };

        while let Some(id) = queue.pop_front() {
            if !self.can_join() {
                break;
            }
            let b_size = self.blocks[id].size;
            let b_allowed = self.blocks[id].allowed;
            if record_exact(id, &self.blocks[id]) {
                continue;
            }

            let mut my_faces: Vec<(usize, u32, u32, u32, u32, Rotation3D)> = Vec::new();
            if self.s3_mode {
                for (u, v, thick, max_t, g) in joinable_faces_s3(b_size, bs) {
                    my_faces.push((0, u, v, thick, max_t, g));
                }
            } else {
                let rots: Vec<Rotation3D> =
                    if use_rotations { b_allowed.iter().collect() } else { vec![Rotation3D::Xyz] };
                for g in rots {
                    let s = apply_size(g, b_size);
                    if !fits_bin(s, bin) {
                        continue;
                    }
                    for axis in 0..3 {
                        if s[axis] >= bin[axis] {
                            continue;
                        }
                        let (_, u, v) = face(s, axis);
                        if !my_faces.iter().any(|&(a, fu, fv, thick, _, _)| {
                            a == axis && fu == u && fv == v && thick == s[axis]
                        }) {
                            my_faces.push((axis, u, v, s[axis], bin[axis], g));
                        }
                    }
                }
            }

            for (axis, u, v, thick, max_t, g) in my_faces {
                if !self.can_join() {
                    break;
                }
                let key = (axis, u, v);
                // Defer full-bin-face slabs directly to the 1D slab packer / subset-sum
                // so crowded slab faces never saturate MAX_NODES during pairwise BFS.
                if is_full_face(key) {
                    let bucket = faces.entry(key).or_default();
                    if bucket.len() < 256 {
                        bucket.push((thick, id, g));
                    }
                    continue;
                }
                let limit = max_t - thick;
                let max_partners =
                    if use_rotations { MAX_FACE_PARTNERS_ROT } else { MAX_FACE_PARTNERS_FIXED };
                // Pair against existing blocks in this face bucket (including self if supply >= 2!).
                let partners: Vec<(u32, usize, Rotation3D)> = faces
                    .get(&key)
                    .map(|bucket| {
                        let mut cands: Vec<_> =
                            bucket.iter().copied().filter(|&(ow, _, _)| ow <= limit).collect();
                        if cands.len() > max_partners {
                            cands.sort_unstable_by_key(|&(ow, oid, _)| {
                                (ow != limit, Reverse(ow), oid)
                            });
                            cands.truncate(max_partners);
                        }
                        cands
                    })
                    .unwrap_or_default();

                let bucket = faces.entry(key).or_default();
                let mut try_self = false;
                if bucket.len() < 256 {
                    if thick.saturating_mul(2) <= max_t {
                        try_self = true;
                    }
                    bucket.push((thick, id, g));
                }

                for (_, other, g_other) in partners {
                    if let Some(next) = self.try_join(id, g, other, g_other, axis, bin) {
                        extended[id] = true;
                        extended[other] = true;
                        queue.push_back(next);
                    }
                }
                if try_self && let Some(next) = self.try_join(id, g, id, g, axis, bin) {
                    extended[id] = true;
                    queue.push_back(next);
                }
            }
        }

        // Slab-pack any multi-block face buckets. Always process full-bin faces first
        // so smaller-area full bin faces (e.g. H*D when W >> H, D) are never evicted by
        // larger partial faces on another axis.
        let mut slab_buckets: Vec<SlabBucket> = faces
            .into_iter()
            .filter(|(key, bucket)| {
                // Full faces bypass pairwise joins. A single shape can still
                // tile the bin when its inventory supplies multiple copies.
                let [(_, id, _)] = bucket.as_slice() else { return true };
                is_full_face(*key)
                    && self.blocks[*id]
                        .counts
                        .iter()
                        .all(|&(s, n)| self.supply[s as usize] >= 2 * n)
            })
            .map(|(k, bucket)| (!is_full_face(k), surface_area_u64(k.1, k.2), k, bucket))
            .collect();
        slab_buckets.sort_unstable_by_key(|&(not_full, area, k, _)| (not_full, Reverse(area), k));

        for (_, _, (axis, u, v), bucket) in slab_buckets.into_iter().take(32) {
            if !self.can_join() {
                break;
            }
            let cap = if self.s3_mode {
                // Only faces with a positive thickness limit enter a bucket.
                max_thick_s3(u, v, bs)
            } else {
                bin[axis]
            };
            // Run bounded 1D subset-sum FIRST on slab buckets (up to 256 slabs!) before
            // non-exact greedy packing so `self.seen` never hides intermediate slabs that
            // complete 3-slab or 4-slab exact bins.
            let mut b_sorted = bucket.clone();
            b_sorted.sort_unstable_by_key(|&(w, id, _)| (w, id));
            {
                let mut stack: Vec<(usize, usize, Rotation3D)> =
                    b_sorted.iter().enumerate().map(|(j, &(_, id, g))| (j, id, g)).collect();
                let mut slab_probes = self.budget.min(6_144);
                let mut visited_partials: BTreeSet<(usize, usize)> = BTreeSet::new();
                while let Some((start, id, g_id)) = stack.pop() {
                    if slab_probes == 0 || self.blocks.len() >= MAX_NODES {
                        break;
                    }
                    let cur_s = apply_size(g_id, self.blocks[id].size);
                    // Initial slabs have thickness < cap. Only additions up to
                    // half the remaining room are pushed back on the stack.
                    debug_assert!(cur_s[axis] < cap);
                    let room = cap - cur_s[axis];
                    let rest = &b_sorted[start..];
                    let short = rest.partition_point(|&(w, _, _)| w <= room / 2);
                    for (j, &(_, other, g_other)) in rest[..short].iter().enumerate() {
                        if slab_probes == 0 {
                            break;
                        }
                        if other == id
                            && self.blocks[id]
                                .counts
                                .iter()
                                .any(|&(s, c)| c.saturating_mul(2) > self.supply[s as usize])
                        {
                            continue;
                        }
                        slab_probes -= 1;
                        if let Some((next, rotation)) = self.try_join_inner(
                            JoinPair {
                                left: id,
                                g_left: g_id,
                                right: other,
                                g_right: g_other,
                                axis,
                            },
                            bin,
                            true,
                        ) {
                            extended[id] = true;
                            extended[other] = true;
                            let next_start = start + j;
                            if visited_partials.insert((next_start, next)) {
                                stack.push((next_start, next, rotation));
                            }
                        }
                    }
                    let matching = rest.partition_point(|&(w, _, _)| w < room);
                    for &(w, other, g_other) in &rest[matching..] {
                        if w != room || slab_probes == 0 {
                            break;
                        }
                        if other == id
                            && self.blocks[id]
                                .counts
                                .iter()
                                .any(|&(s, c)| c.saturating_mul(2) > self.supply[s as usize])
                        {
                            continue;
                        }
                        slab_probes -= 1;
                        if let Some((next, _)) = self.try_join_inner(
                            JoinPair {
                                left: id,
                                g_left: g_id,
                                right: other,
                                g_right: g_other,
                                axis,
                            },
                            bin,
                            true,
                        ) {
                            extended[id] = true;
                            extended[other] = true;
                            record_exact(next, &self.blocks[next]);
                        }
                    }
                }
            }

            // Greedy thickest-first slab assembly (exact then maximal for widened bins).
            for exact_only in [true, false] {
                let rows = slab_pack_bucket(&bucket, &self.blocks, &self.supply, cap, exact_only);
                'row: for row in rows {
                    let mut root = row[0].0;
                    let mut g_root = row[0].1;
                    for &(other, g_other) in &row[1..] {
                        if let Some((next, rotation)) = self.try_join_inner(
                            JoinPair {
                                left: root,
                                g_left: g_root,
                                right: other,
                                g_right: g_other,
                                axis,
                            },
                            bin,
                            true,
                        ) {
                            extended[root] = true;
                            extended[other] = true;
                            root = next;
                            g_root = rotation;
                        } else {
                            continue 'row;
                        }
                    }
                    if exact_only {
                        record_exact(root, &self.blocks[root]);
                    }
                }
            }
        }

        // The probe budget can expire with exact fills still in the BFS queue.
        let mut maximal = Vec::new();
        for (id, b) in self.blocks.iter().enumerate() {
            if !extended[id] && !record_exact(id, b) {
                b.append_candidate(id, bin, &mut maximal);
            }
        }
        let mut candidates = exact_roots;
        // Sort maximal candidates descending by volume (fullest sub-bins first!).
        maximal.sort_unstable_by_key(|&(id, _)| (Reverse(self.blocks[id].volume), id));
        candidates.extend(maximal);
        candidates
    }

    /// Multiset exact cover: find `<= ctx.target` candidate blocks whose shape counts
    /// sum to `supply` exactly. Branches on the scarcest uncovered shape class.
    fn cover(
        &mut self,
        ctx: &CoverCtx<'_>,
        rem: &mut [u16],
        rem_vol: u64,
        rem_leaves: usize,
        chosen: &mut Vec<(usize, Rotation3D)>,
    ) -> bool {
        if rem_vol == 0 {
            return true;
        }
        let bins_left = ctx.target.saturating_sub(chosen.len());
        if bins_left == 0
            || rem_vol > ctx.max_cand_vol.saturating_mul(bins_left as u64)
            || rem_leaves > ctx.max_cand_leaves.saturating_mul(bins_left)
        {
            return false;
        }

        // Choose the uncovered shape with the fewest currently-feasible candidates (MRV).
        let mut best_shape: Option<(usize, usize)> = None;
        for (s, &need) in rem.iter().enumerate() {
            if need == 0 {
                continue;
            }
            if self.budget == 0 {
                return false;
            }
            let scan_cost = ctx.by_shape[s].len().max(1);
            self.budget = self.budget.saturating_sub(scan_cost);
            let mut feasible = 0usize;
            for &ci in &ctx.by_shape[s] {
                let blk = &self.blocks[ctx.candidates[ci].0];
                if blk.counts.iter().all(|&(sh, cnt)| rem[sh as usize] >= cnt) {
                    feasible += 1;
                }
            }
            if feasible == 0 {
                return false;
            }
            if best_shape.is_none_or(|(best_f, _)| feasible < best_f) {
                best_shape = Some((feasible, s));
                if feasible == 1 {
                    break;
                }
            }
        }
        // A nonzero remaining volume needs at least one copy. Every such
        // shape either supplied a pivot or caused an early failure above.
        let Some((_, pivot)) = best_shape else { return false };

        for &ci in &ctx.by_shape[pivot] {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            let (bid, rot) = ctx.candidates[ci];
            let blk = &self.blocks[bid];
            if !blk.counts.iter().all(|&(sh, cnt)| rem[sh as usize] >= cnt) {
                continue;
            }
            let bvol = blk.volume;
            let bleaves = blk.leaves as usize;
            let counts = blk.counts.clone();
            for &(sh, cnt) in &counts {
                rem[sh as usize] -= cnt;
            }
            chosen.push((bid, rot));
            if self.cover(ctx, rem, rem_vol - bvol, rem_leaves - bleaves, chosen) {
                return true;
            }
            chosen.pop();
            for &(sh, cnt) in &counts {
                rem[sh as usize] += cnt;
            }
        }
        false
    }
}

/// Replay a block tree under outer S3 rotation `outer_rot` at `origin`, popping
/// exact demand identities from `queues`.
fn expand_multiset(
    problem: &ThreeDProblem,
    blocks: &[Block],
    queues: &mut [Vec<(usize, Rotation3D)>],
    root: usize,
    origin: [u32; 3],
    outer_rot: Rotation3D,
    output: &mut Vec<Placement3D>,
) -> Option<()> {
    let mut stack = vec![(root, origin, outer_rot)];
    while let Some((id, origin, h)) = stack.pop() {
        let block = &blocks[id];
        match block.source {
            Source::Shape(shape_id) => {
                let (demand_idx, base_rot) = queues[shape_id as usize].pop()?;
                let d = &problem.demands[demand_idx];
                let rotation = compose(h, base_rot);
                if !d.allowed_rotations.contains(rotation) {
                    return None;
                }
                let (width, height, depth) = rotation.apply(d.width, d.height, d.depth);
                output.push(Placement3D {
                    name: d.name.clone(),
                    x: origin[0],
                    y: origin[1],
                    z: origin[2],
                    width,
                    height,
                    depth,
                    rotation,
                });
            }
            Source::Split { left, g_left, right, g_right, axis, left_span } => {
                let bin_axis = perm(inv(h))[axis];
                let mut right_origin = origin;
                right_origin[bin_axis] = right_origin[bin_axis].checked_add(left_span)?;
                stack.push((right, right_origin, compose(h, g_right)));
                stack.push((left, origin, compose(h, g_left)));
            }
        }
    }
    Some(())
}

/// Expand a meta-forest root into `(leaf_root_id, origin, composed_rotation)` triples.
fn expand_meta_leaves(
    blocks: &[Block],
    queues: &mut [Vec<(usize, Rotation3D)>],
    root: usize,
    origin: [u32; 3],
    outer_rot: Rotation3D,
    out: &mut Vec<(usize, [u32; 3], Rotation3D)>,
) -> Option<()> {
    let mut stack = vec![(root, origin, outer_rot)];
    while let Some((id, origin, h)) = stack.pop() {
        let block = &blocks[id];
        match block.source {
            Source::Shape(shape_id) => {
                let (leaf_root_id, base_rot) = queues[shape_id as usize].pop()?;
                out.push((leaf_root_id, origin, compose(h, base_rot)));
            }
            Source::Split { left, g_left, right, g_right, axis, left_span } => {
                let bin_axis = perm(inv(h))[axis];
                let mut right_origin = origin;
                right_origin[bin_axis] = right_origin[bin_axis].checked_add(left_span)?;
                stack.push((right, right_origin, compose(h, g_right)));
                stack.push((left, origin, compose(h, g_left)));
            }
        }
    }
    Some(())
}

/// Core multiset cover search over `shapes`, returning `(forest_blocks, chosen_roots, explored)`.
fn search_multiset_cover(
    shapes: &[ShapeInfo],
    bin: [u32; 3],
    min_bins: usize,
    max_bins: usize,
    use_rotations: bool,
    s3_mode: bool,
    probe_budget: usize,
) -> Option<MultisetCover> {
    if min_bins > max_bins || max_bins == 0 || min_bins > MAX_COVER_BINS || probe_budget == 0 {
        return None;
    }
    let total_leaves: usize = shapes.iter().map(|s| s.items.len()).sum();
    let total_vol: u64 = shapes
        .iter()
        .map(|s| volume_u64(s.size[0], s.size[1], s.size[2]).saturating_mul(s.items.len() as u64))
        .sum();
    let bin_vol = volume_u64(bin[0], bin[1], bin[2]);
    let mut forest = MultisetForest::new(shapes, probe_budget, s3_mode);
    let mut candidates = forest.explore(bin, use_rotations);
    if candidates.is_empty() {
        return None;
    }
    // If no merges happened and individual boxes exceed max_bins, no cover exists.
    if forest.blocks.len() == shapes.len() && total_leaves > max_bins {
        return None;
    }

    // Check if exact-bin roots alone cover every shape class; if so, try them first.
    let exact_end = candidates
        .iter()
        .position(|&(id, rot)| apply_size(rot, forest.blocks[id].size) != bin)
        .unwrap_or(candidates.len());
    // Also add non-maximal blocks with high fill (>= 75% of average bin load) to handle
    // cases where one spurious join extended a genuine bin block.
    let avg_load = total_vol / min_bins.max(1) as u64;
    let high_thresh = avg_load.saturating_mul(3) / 4;
    let existing: BTreeSet<usize> = candidates.iter().map(|&(id, _)| id).collect();
    let mut extra_high: Vec<(usize, Rotation3D)> = Vec::new();
    for (id, b) in forest.blocks.iter().enumerate() {
        if !existing.contains(&id) && b.volume >= high_thresh {
            b.append_candidate(id, bin, &mut extra_high);
        }
    }
    extra_high.sort_unstable_by_key(|&(id, _)| (Reverse(forest.blocks[id].volume), id));
    candidates.extend(extra_high);
    candidates.truncate(2048);
    let exact_end = exact_end.min(candidates.len());

    let max_cand_vol =
        candidates.iter().map(|&(id, _)| forest.blocks[id].volume).max().unwrap_or(0);
    let max_cand_leaves =
        candidates.iter().map(|&(id, _)| forest.blocks[id].leaves as usize).max().unwrap_or(0);

    let build_index = |cands: &[(usize, Rotation3D)], blocks: &[Block], num_shapes: usize| {
        let mut by_shape = vec![Vec::new(); num_shapes];
        for (ci, &(bid, _)) in cands.iter().enumerate() {
            for &(sh, _) in &blocks[bid].counts {
                by_shape[sh as usize].push(ci);
            }
        }
        for list in &mut by_shape {
            list.sort_unstable_by_key(|&ci| (Reverse(blocks[cands[ci].0].volume), ci));
        }
        by_shape
    };

    let target_cap = max_bins.min(MAX_COVER_BINS);
    let mut chosen: Option<Vec<(usize, Rotation3D)>> = None;

    // Pass 1: exact-bin roots only (when total volume is an exact multiple of bin volume).
    if total_vol == bin_vol.saturating_mul(min_bins as u64) && exact_end > 0 {
        let exact_cands = &candidates[..exact_end];
        let exact_max_leaves =
            exact_cands.iter().map(|&(id, _)| forest.blocks[id].leaves as usize).max().unwrap_or(0);
        if exact_max_leaves.saturating_mul(min_bins) >= total_leaves {
            let by_shape = build_index(exact_cands, &forest.blocks, shapes.len());
            let mut rem = forest.supply.clone();
            let mut roots = Vec::with_capacity(min_bins);
            let ctx = CoverCtx {
                candidates: exact_cands,
                by_shape: &by_shape,
                target: min_bins,
                max_cand_vol: bin_vol,
                max_cand_leaves: exact_max_leaves,
            };
            if forest.cover(&ctx, &mut rem, total_vol, total_leaves, &mut roots) {
                chosen = Some(roots);
            }
        }
    }

    // Pass 2: generalized cover with exact + maximal + high-fill blocks (widened bins & slack).
    if chosen.is_none() && forest.budget > 0 {
        let hi = target_cap.min(min_bins + 3);
        if max_cand_leaves.saturating_mul(hi) >= total_leaves
            && max_cand_vol.saturating_mul(hi as u64) >= total_vol
        {
            let by_shape = build_index(&candidates, &forest.blocks, shapes.len());
            if by_shape.iter().all(|list| !list.is_empty()) {
                for target in min_bins..=hi {
                    if forest.budget == 0 {
                        break;
                    }
                    if max_cand_leaves.saturating_mul(target) < total_leaves
                        || max_cand_vol.saturating_mul(target as u64) < total_vol
                    {
                        continue;
                    }
                    let mut rem = forest.supply.clone();
                    let mut roots = Vec::with_capacity(target);
                    let step_cap = forest.budget.min(MAX_PROBES / 3);
                    let saved = forest.budget - step_cap;
                    forest.budget = step_cap;
                    let ctx = CoverCtx {
                        candidates: &candidates,
                        by_shape: &by_shape,
                        target,
                        max_cand_vol,
                        max_cand_leaves,
                    };
                    let ok = forest.cover(&ctx, &mut rem, total_vol, total_leaves, &mut roots);
                    forest.budget += saved;
                    if ok {
                        chosen = Some(roots);
                        break;
                    }
                }
            }
        }
    }

    let roots = chosen?;
    let explored = probe_budget.saturating_sub(forest.budget);
    Some((forest.blocks, roots, explored))
}

/// Run multiset block recovery directly over the raw shape classes.
fn recover_multiset(
    problem: &ThreeDProblem,
    shapes: &[ShapeInfo],
    mode: RecoveryMode,
    probe_budget: usize,
) -> Option<ThreeDSolution> {
    let RecoveryMode { bin, min_bins, max_bins, use_rotations, s3_mode } = mode;
    let (blocks, roots, explored) = search_multiset_cover(
        shapes,
        bin,
        min_bins,
        max_bins,
        use_rotations,
        s3_mode,
        probe_budget,
    )?;
    let note = if use_rotations {
        "exact cover of S3-rotatable slicing blocks"
    } else {
        "exact cover of slicing blocks"
    };
    replay_roots(problem, shapes, &blocks, roots, explored, note)
}

/// Both the cover search and the direct one-root-per-bin path must consume
/// every demand copy exactly once, including copies sharing a shape class.
fn replay_roots(
    problem: &ThreeDProblem,
    shapes: &[ShapeInfo],
    blocks: &[Block],
    roots: Vec<(usize, Rotation3D)>,
    explored: usize,
    note: &str,
) -> Option<ThreeDSolution> {
    let mut queues: Vec<Vec<(usize, Rotation3D)>> =
        shapes.iter().map(|s| s.items.clone()).collect();
    let mut layouts = Vec::with_capacity(roots.len());
    for (root, rot) in roots {
        let mut output = Vec::new();
        expand_multiset(problem, blocks, &mut queues, root, [0; 3], rot, &mut output)?;
        layouts.push((0, output));
    }
    if queues.iter().any(|q| !q.is_empty()) {
        return None;
    }
    let metrics = SolverMetrics3D {
        iterations: 1,
        explored_states: explored,
        notes: vec![note.into()],
        ..Default::default()
    };
    build_solution("face_blocks", &problem.bins, layouts, Vec::new(), metrics, true).ok()
}

#[derive(Clone, Copy)]
struct RecoveryMode {
    bin: [u32; 3],
    min_bins: usize,
    max_bins: usize,
    use_rotations: bool,
    s3_mode: bool,
}

/// Hierarchical two-level block recovery: peel already-exact bins from compressed `roots`,
/// then run `search_multiset_cover` on the much smaller residual composite blocks.
fn recover_on_compressed(
    problem: &ThreeDProblem,
    shapes: &[ShapeInfo],
    leaf_blocks: &[Block],
    roots: &[usize],
    mode: RecoveryMode,
) -> Option<ThreeDSolution> {
    let RecoveryMode { bin, min_bins, max_bins, use_rotations, s3_mode } = mode;
    let bs = sorted3(bin);
    let mut done_bins: Vec<(usize, Rotation3D)> = Vec::new();
    let mut rem_roots: Vec<usize> = Vec::new();
    for &r in roots {
        let b = &leaf_blocks[r];
        let is_exact = if s3_mode { sorted3(b.size) == bs } else { b.size == bin };
        if is_exact {
            let rot = fitting_rotation(b.size, b.allowed, bin)?;
            done_bins.push((r, rot));
        } else {
            rem_roots.push(r);
        }
    }
    if rem_roots.is_empty() {
        return direct_roots_solution(
            problem,
            shapes,
            DirectRoots {
                blocks: leaf_blocks,
                roots,
                bin,
                max_bins,
                explored: roots.len(),
                note: "exact peeled slicing blocks",
            },
        );
    }
    if done_bins.len() >= max_bins {
        return None;
    }
    let rem_min = min_bins.saturating_sub(done_bins.len()).max(1);
    let rem_max = max_bins - done_bins.len();
    // Build synthetic ShapeInfo over the remaining composite roots.
    let mut index: BTreeMap<([u32; 3], RotSet), usize> = BTreeMap::new();
    let mut meta_shapes: Vec<ShapeInfo> = Vec::new();
    for &r in &rem_roots {
        let b = &leaf_blocks[r];
        let base_rot = fitting_rotation(b.size, b.allowed, bin)?;
        let msize = apply_size(base_rot, b.size);
        let mallowed = b.allowed.right_shift(base_rot);
        let key = (msize, mallowed);
        let sid = match index.get(&key) {
            Some(&id) => id,
            None => {
                let id = meta_shapes.len();
                index.insert(key, id);
                meta_shapes.push(ShapeInfo { size: msize, allowed: mallowed, items: Vec::new() });
                id
            }
        };
        meta_shapes[sid].items.push((r, base_rot));
    }
    let (meta_blocks, meta_roots, explored) = search_multiset_cover(
        &meta_shapes,
        bin,
        rem_min,
        rem_max,
        use_rotations,
        s3_mode,
        MAX_PROBES,
    )?;

    let mut leaf_queues: Vec<Vec<(usize, Rotation3D)>> =
        shapes.iter().map(|s| s.items.clone()).collect();
    let mut meta_queues: Vec<Vec<(usize, Rotation3D)>> =
        meta_shapes.iter().map(|s| s.items.clone()).collect();
    let mut layouts = Vec::with_capacity(done_bins.len() + meta_roots.len());
    for (r, rot) in done_bins {
        let mut output = Vec::new();
        expand_multiset(problem, leaf_blocks, &mut leaf_queues, r, [0; 3], rot, &mut output)?;
        layouts.push((0, output));
    }
    for (mroot, mrot) in meta_roots {
        let mut sub_roots = Vec::new();
        expand_meta_leaves(&meta_blocks, &mut meta_queues, mroot, [0; 3], mrot, &mut sub_roots)?;
        let mut output = Vec::new();
        for (lroot, origin, h_leaf) in sub_roots {
            expand_multiset(
                problem,
                leaf_blocks,
                &mut leaf_queues,
                lroot,
                origin,
                h_leaf,
                &mut output,
            )?;
        }
        layouts.push((0, output));
    }
    if leaf_queues.iter().chain(&meta_queues).any(|q| !q.is_empty()) {
        return None;
    }
    let metrics = SolverMetrics3D {
        iterations: 1,
        explored_states: explored,
        notes: vec!["hierarchical compressed-block exact cover".into()],
        ..Default::default()
    };
    build_solution("face_blocks", &problem.bins, layouts, Vec::new(), metrics, true).ok()
}

// Greedy scarce-face compression (canonical, general-rotation, and S3-orbit modes).
struct Join {
    not_exact_bin: bool,
    not_unique_face: bool,
    isolated: bool,
    partial: bool,
    frequency: usize,
    area: Reverse<u64>,
    span: Reverse<u32>,
    i: usize,
    j: usize,
    axis: usize,
    g_left: Rotation3D,
    g_right: Rotation3D,
    left_span: u32,
    merged: [u32; 3],
}

fn build_leaf_blocks(shapes: &[ShapeInfo], n: usize) -> Vec<Block> {
    let mut leaf_blocks = Vec::with_capacity(2 * n);
    for (shape_id, sh) in shapes.iter().enumerate() {
        let vol = volume_u64(sh.size[0], sh.size[1], sh.size[2]);
        for _ in 0..sh.items.len() {
            leaf_blocks.push(Block {
                size: sh.size,
                allowed: sh.allowed,
                counts: Vec::new(),
                volume: vol,
                leaves: 1,
                source: Source::Shape(shape_id as u16),
            });
        }
    }
    leaf_blocks
}

fn compress(
    blocks: &mut Vec<Block>,
    bin: [u32; 3],
    use_rotations: bool,
    s3_mode: bool,
    conservative: bool,
    budget: &mut usize,
) -> Option<Vec<usize>> {
    let bs = sorted3(bin);
    let mut roots: Vec<_> = (0..blocks.len()).collect();
    for _ in 0..MAX_ROUNDS {
        let mut faces: BTreeMap<FaceKey, Vec<CompressFaceEntry>> = BTreeMap::new();
        for (i, &root) in roots.iter().enumerate() {
            let size = blocks[root].size;
            let allowed = blocks[root].allowed;
            if s3_mode {
                if sorted3(size) == bs {
                    continue;
                }
                for (u, v, thick, _, g) in joinable_faces_s3(size, bs) {
                    faces.entry((0, u, v)).or_default().push((i, thick, g));
                }
            } else if use_rotations {
                if allowed.iter().any(|r| apply_size(r, size) == bin) {
                    continue;
                }
                let mut seen_f: Vec<(usize, u32, u32, u32)> = Vec::new();
                for g in allowed.iter() {
                    let s = apply_size(g, size);
                    if !fits_bin(s, bin) {
                        continue;
                    }
                    for axis in 0..3 {
                        if s[axis] >= bin[axis] {
                            continue;
                        }
                        let (_, u, v) = face(s, axis);
                        let fkey = (axis, u, v, s[axis]);
                        if seen_f.contains(&fkey) {
                            continue;
                        }
                        seen_f.push(fkey);
                        faces.entry((axis, u, v)).or_default().push((i, s[axis], g));
                    }
                }
            } else {
                if size == bin {
                    continue;
                }
                for axis in 0..3 {
                    if size[axis] < bin[axis] {
                        faces.entry(face(size, axis)).or_default().push((
                            i,
                            size[axis],
                            Rotation3D::Xyz,
                        ));
                    }
                }
            }
        }
        let mut joins = Vec::new();
        for (&(axis, u, v), ids) in &faces {
            if ids.len() < 2 || (conservative && ids.len() > 2) {
                continue;
            }
            let max_t = if s3_mode { max_thick_s3(u, v, bs) } else { bin[axis] };
            // Bound pair inspection for crowded identical-face buckets so repeated shapes stay O(n log n).
            let mut sorted_ids = ids.clone();
            if sorted_ids.len() > 32 {
                sorted_ids.sort_unstable_by_key(|&(idx, thick, _)| (Reverse(thick), idx));
            }
            let window = if sorted_ids.len() > 32 { 16 } else { sorted_ids.len() };
            for a in 0..sorted_ids.len() {
                let (i, ti, gi) = sorted_ids[a];
                let end = (a + 1 + window).min(sorted_ids.len());
                for &(j, tj, gj) in &sorted_ids[(a + 1)..end] {
                    // A face fixes the remaining dimension of a given root.
                    // Equal orientations were deduplicated when indexing it.
                    debug_assert_ne!(i, j);
                    if *budget == 0 {
                        return None;
                    }
                    *budget -= 1;
                    let sum = ti.saturating_add(tj);
                    if sum > max_t {
                        continue;
                    }
                    let merged = if s3_mode {
                        [sum, u, v]
                    } else {
                        let mut m = apply_size(gi, blocks[roots[i]].size);
                        m[axis] = sum;
                        m
                    };
                    let exact_bin = if s3_mode { sorted3(merged) == bs } else { merged == bin };
                    let next = if s3_mode {
                        (0..3).any(|ax| {
                            let (mt, mu, mv, _) = orient_face_s3(merged, ax);
                            (mu, mv) != (u, v)
                                && mt < max_thick_s3(mu, mv, bs)
                                && faces.contains_key(&(0, mu, mv))
                        })
                    } else {
                        (0..3).any(|a2| {
                            a2 != axis
                                && merged[a2] < bin[a2]
                                && faces.contains_key(&face(merged, a2))
                        })
                    };
                    joins.push(Join {
                        not_exact_bin: !exact_bin,
                        not_unique_face: ids.len() > 2,
                        isolated: !next && sum < max_t,
                        partial: sum < max_t,
                        frequency: ids.len(),
                        area: Reverse(surface_area_u64(u, v)),
                        span: Reverse(sum),
                        i,
                        j,
                        axis,
                        g_left: gi,
                        g_right: gj,
                        left_span: ti,
                        merged,
                    });
                }
            }
        }
        joins.sort_unstable_by_key(|j| {
            (
                j.not_exact_bin,
                j.not_unique_face,
                j.isolated,
                j.partial,
                j.frequency,
                j.area,
                j.span,
                j.i,
                j.j,
                j.axis,
                j.g_left.bit(),
                j.g_right.bit(),
            )
        });
        let mut paired = vec![false; roots.len()];
        let start = blocks.len();
        for Join { i, j, axis, g_left, g_right, left_span, merged, .. } in joins {
            if paired[i] || paired[j] {
                continue;
            }
            let (left, right) = (roots[i], roots[j]);
            let allowed = if s3_mode {
                RotSet::ALL
            } else {
                blocks[left]
                    .allowed
                    .right_shift(g_left)
                    .intersect(blocks[right].allowed.right_shift(g_right))
            };
            if fitting_rotation(merged, allowed, bin).is_none() {
                continue;
            }
            paired[i] = true;
            paired[j] = true;
            let vol = volume_u64(merged[0], merged[1], merged[2]);
            blocks.push(Block {
                size: merged,
                allowed,
                counts: Vec::new(),
                volume: vol,
                leaves: blocks[left].leaves.saturating_add(blocks[right].leaves),
                source: Source::Split { left, g_left, right, g_right, axis, left_span },
            });
        }
        if blocks.len() == start {
            break;
        }
        roots = roots
            .into_iter()
            .zip(paired)
            .filter_map(|(id, used)| (!used).then_some(id))
            .chain(start..blocks.len())
            .collect();
    }
    Some(roots)
}

type FaceKey = (usize, u32, u32);
type SlabEntry = (u32, usize, Rotation3D);
type SlabBucket = (bool, u64, FaceKey, Vec<SlabEntry>);
type CompressFaceEntry = (usize, u32, Rotation3D);
type MultisetCover = (Vec<Block>, Vec<(usize, Rotation3D)>, usize);

#[derive(Clone, Copy)]
struct JoinPair {
    left: usize,
    g_left: Rotation3D,
    right: usize,
    g_right: Rotation3D,
    axis: usize,
}

struct DirectRoots<'a> {
    blocks: &'a [Block],
    roots: &'a [usize],
    bin: [u32; 3],
    max_bins: usize,
    explored: usize,
    note: &'a str,
}

/// If every root block fits directly into one bin and `roots.len() <= max_bins`,
/// assemble a valid 1-block-per-bin guillotine solution directly.
fn direct_roots_solution(
    problem: &ThreeDProblem,
    shapes: &[ShapeInfo],
    spec: DirectRoots<'_>,
) -> Option<ThreeDSolution> {
    let DirectRoots { blocks, roots, bin, max_bins, explored, note } = spec;
    if roots.is_empty() || roots.len() > max_bins {
        return None;
    }
    let mut root_rots = Vec::with_capacity(roots.len());
    for &r in roots {
        let rot = fitting_rotation(blocks[r].size, blocks[r].allowed, bin)?;
        root_rots.push((r, rot));
    }
    replay_roots(problem, shapes, blocks, root_rots, explored, note)
}

/// The extreme-points solver labels each compressed root by its index.
/// Verify that mapping before returning the original demand identities.
fn replay_compressed_layouts(
    problem: &ThreeDProblem,
    shapes: &[ShapeInfo],
    blocks: &[Block],
    roots: &[usize],
    mut solution: ThreeDSolution,
) -> Option<ThreeDSolution> {
    let mut queues: Vec<Vec<(usize, Rotation3D)>> =
        shapes.iter().map(|s| s.items.clone()).collect();
    let mut seen = vec![false; roots.len()];
    for layout in &mut solution.layouts {
        let mut output = Vec::new();
        for p in &layout.placements {
            let id = p.name.parse::<usize>().ok()?;
            if std::mem::replace(seen.get_mut(id)?, true) {
                return None;
            }
            expand_multiset(
                problem,
                blocks,
                &mut queues,
                roots[id],
                [p.x, p.y, p.z],
                p.rotation,
                &mut output,
            )?;
        }
        layout.placements = output;
    }
    (seen.into_iter().all(|placed| placed) && queues.iter().all(Vec::is_empty)).then_some(solution)
}

/// Return only a complete challenger that strictly improves the incumbent.
pub(super) fn candidate(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    incumbent: Option<&ThreeDSolution>,
) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else { return None };
    if !(2..=MAX_BOXES).contains(&problem.demands.len()) {
        return None;
    }
    let size = [bin.width, bin.height, bin.depth];
    let (shapes, n) = build_shapes(problem, size)?;
    // Each validated demand contributes at least one copy. build_shapes caps the sum.
    debug_assert!((2..=MAX_BOXES).contains(&n));

    let total_vol: u64 = shapes
        .iter()
        .map(|s| volume_u64(s.size[0], s.size[1], s.size[2]).saturating_mul(s.items.len() as u64))
        .sum();
    let capacity = volume_u64(bin.width, bin.height, bin.depth);
    let min_bins = total_vol.div_ceil(capacity) as usize;
    let exact_vol = total_vol.is_multiple_of(capacity);
    let mut max_bins = bin.quantity.unwrap_or(n).min(n);
    if let Some(old) = incumbent.filter(|s| s.unplaced.is_empty()) {
        max_bins = max_bins.min(old.bin_count.saturating_sub(1));
    }
    // All recovery paths require a complete layout. At every subsequent
    // step a successful cover tightens the cap or reaches the volume bound.
    if min_bins > max_bins {
        return None;
    }
    let has_rotations = shapes.iter().any(|s| s.allowed.count() > 1);
    let all_rot_free = shapes.iter().all(|s| s.allowed == RotSet::ALL);
    let mut best_recovered = None;
    let mut saved = Vec::new();
    let mut canon_compressed_well = false;
    let mid_size = (9..=16).contains(&shapes.len());

    let mut accept = |solution: ThreeDSolution, cap: &mut usize| {
        debug_assert!((min_bins..=*cap).contains(&solution.bin_count));
        *cap = solution.bin_count - 1;
        best_recovered = Some(solution);
        *cap < min_bins
    };

    // Try canonical faces first. Rotation-aware recovery uses the same
    // passes with stricter density limits to bound its larger search.
    'rotation: for rotate in [false, true] {
        if rotate && !has_rotations {
            break;
        }
        let s3_mode = rotate && all_rot_free;
        let matched = face_match_count(&shapes, size, s3_mode, rotate);
        if matched < 2 {
            continue;
        }
        let dense = matched * 4 >= n * 3
            || ((mid_size || (rotate && shapes.len() <= 8)) && matched * 2 >= n);
        if rotate && !exact_vol && !canon_compressed_well && !dense {
            continue;
        }
        let mode = |max_bins| RecoveryMode {
            bin: size,
            min_bins,
            max_bins,
            use_rotations: rotate,
            s3_mode,
        };

        // The greedy pass can prove the bound directly. A second pass
        // with unique faces only avoids committing to ambiguous joins.
        let mut compressed_well = false;
        for conservative in [false, true] {
            if conservative && !exact_vol && !compressed_well {
                break;
            }
            let mut blocks = build_leaf_blocks(&shapes, n);
            let mut budget = MAX_PAIRS;
            let Some(roots) =
                compress(&mut blocks, size, rotate, s3_mode, conservative, &mut budget)
            else {
                continue;
            };
            let explored = MAX_PAIRS - budget;
            let (dense_roots, max_extra) = if conservative {
                (rotate || roots.len() * 4 <= n * 3, 128)
            } else {
                compressed_well = if rotate && !exact_vol {
                    roots.len() * 2 <= n
                } else {
                    roots.len() * 4 <= n * 3
                };
                if !rotate {
                    canon_compressed_well = compressed_well;
                }
                let note = if rotate {
                    "rotation-aware scarce-face slicing recovery"
                } else {
                    "scarce-face greedy slicing recovery"
                };
                let direct = DirectRoots {
                    blocks: &blocks,
                    roots: &roots,
                    bin: size,
                    max_bins,
                    explored,
                    note,
                };
                if let Some(s) = direct_roots_solution(problem, &shapes, direct)
                    && accept(s, &mut max_bins)
                {
                    break 'rotation;
                }
                (compressed_well, 96)
            };
            if roots.len() < n
                && (dense_roots || roots.len() <= max_bins * 2 + 16)
                && roots.len() <= max_bins + max_extra
                && let Some(s) =
                    recover_on_compressed(problem, &shapes, &blocks, &roots, mode(max_bins))
                && accept(s, &mut max_bins)
            {
                break 'rotation;
            }
            if !conservative && compressed_well {
                saved.push((blocks, roots, explored));
            }
        }

        let strong = exact_vol || compressed_well;
        let raw =
            if rotate { shapes.len() <= 256 && (strong || mid_size) } else { strong || dense };
        if raw
            && let Some(s) = recover_multiset(
                problem,
                &shapes,
                mode(max_bins),
                if strong { MAX_PROBES } else { MAX_PROBES / 16 },
            )
            && accept(s, &mut max_bins)
        {
            break;
        }
    }

    if let Some(s) = best_recovered {
        return incumbent.is_none_or(|old| s.is_better_than(old)).then_some(s);
    }

    if options.guillotine_required {
        return None;
    }

    // 3. Greedy matching-face compression + Extreme Points fallback for partial/slack orders.
    let pack_compressed = |leaf_blocks: &Vec<Block>, roots: &[usize], explored: usize| {
        let mut items = Vec::with_capacity(roots.len());
        for (id, &root) in roots.iter().enumerate() {
            let [width, height, depth] = leaf_blocks[root].size;
            let allowed_rotations = RotationMask3D::from_bits(leaf_blocks[root].allowed.0);
            items.push(ItemInstance3D {
                demand_index: id,
                name: id.to_string(),
                width,
                height,
                depth,
                allowed_rotations,
            });
        }
        items.sort_by_key(|p| Reverse(volume_u64(p.width, p.height, p.depth)));
        let mut solution = solve_with_scoring_on_items(
            problem,
            items,
            options,
            ExtremePointsScoring::VolumeFitResidual,
            "face_blocks",
        )
        .ok()?;
        if !solution.unplaced.is_empty() || incumbent.is_some_and(|s| !solution.is_better_than(s)) {
            return None;
        }
        solution.guillotine = solution.layouts.iter().all(|layout| layout.placements.len() == 1);
        solution.metrics.explored_states = explored;
        replay_compressed_layouts(problem, &shapes, leaf_blocks, roots, solution)
    };

    let mut ep_best: Option<ThreeDSolution> = None;
    for saved in saved {
        if let Some(sol) = pack_compressed(&saved.0, &saved.1, saved.2)
            && ep_best.as_ref().is_none_or(|old| sol.is_better_than(old))
        {
            ep_best = Some(sol);
        }
    }
    ep_best
}

#[cfg(test)]
use super::{Bin3D, BoxDemand3D};
#[cfg(test)]
#[path = "../../tests/support/box_partitions.rs"]
mod box_partitions;

#[cfg(test)]
mod tests {
    use super::box_partitions::problem;
    use super::*;
    use crate::three_d::{
        auto::solve_auto, common::placements_overlap, extreme_points::solve_extreme_points,
    };

    fn verify_layout(p: &ThreeDProblem, s: &ThreeDSolution) {
        assert!(s.unplaced.is_empty());
        verify_inventory(p, s);
    }

    fn verify_inventory(p: &ThreeDProblem, s: &ThreeDSolution) {
        let mut expected = vec![0usize; p.demands.len()];
        for (i, d) in p.demands.iter().enumerate() {
            expected[i] = d.quantity;
        }
        for unplaced in &s.unplaced {
            let id = unplaced.name.parse::<usize>().expect("unplaced demand index");
            expected[id] -= unplaced.quantity;
        }
        let mut supply =
            p.bins.iter().map(|bin| bin.quantity.unwrap_or(usize::MAX)).collect::<Vec<_>>();
        for layout in &s.layouts {
            let index =
                p.bins.iter().position(|bin| bin.name == layout.bin_name).expect("source bin");
            let bin = &p.bins[index];
            assert!(supply[index] > 0);
            supply[index] -= 1;
            for (i, item) in layout.placements.iter().enumerate() {
                let id = item.name.parse::<usize>().expect("demand index");
                let d = &p.demands[id];
                assert!(expected[id] > 0);
                expected[id] -= 1;
                assert!(d.allowed_rotations.contains(item.rotation));
                assert_eq!(
                    item.rotation.apply(d.width, d.height, d.depth),
                    (item.width, item.height, item.depth)
                );
                assert!(
                    item.x + item.width <= bin.width
                        && item.y + item.height <= bin.height
                        && item.z + item.depth <= bin.depth
                );
                assert!(layout.placements[..i].iter().all(|q| !placements_overlap(item, q)));
            }
        }
        assert!(expected.into_iter().all(|q| q == 0));
    }

    #[test]
    fn mixed_bin_shortages_preserve_every_copy_in_both_stock_orders() {
        use crate::three_d::{ThreeDAlgorithm::*, solve_3d};
        for reverse in [false, true] {
            let mut p = problem(&[[10, 10, 9], [11, 4, 4], [5, 3, 4], [4, 4, 4]]);
            p.bins[0].quantity = Some(1);
            p.bins.push(Bin3D {
                name: "long".into(),
                width: 12,
                height: 5,
                depth: 5,
                cost: 2.,
                quantity: Some(1),
            });
            if reverse {
                p.bins.reverse();
            }
            for d in &mut p.demands {
                d.quantity = 3;
                d.allowed_rotations = RotationMask3D::ALL;
            }
            for algorithm in [
                Auto,
                WallBuilding,
                ColumnBuilding,
                LayerBuilding,
                Guillotine3D,
                DeepestBottomLeftFill,
                Grasp,
                LocalSearch,
                MultiStart,
                ExtremePoints,
            ] {
                let opts = ThreeDOptions {
                    algorithm,
                    seed: Some(7),
                    multistart_runs: 3,
                    ..Default::default()
                };
                let s = solve_3d(p.clone(), opts).expect("partial layout");
                verify_inventory(&p, &s);
                assert_eq!(s.bin_count, 2);
                assert_eq!(s.total_cost, 3.);
                assert!(!s.exact && !s.unplaced.is_empty());
            }
        }
    }

    #[test]
    fn recovery_preserves_planted_partitions_and_rotation_masks() {
        use crate::three_d::{solve_3d, spaces};

        let mut recovered = 0;
        for (case, (mut p, options, bins)) in box_partitions::planted().enumerate() {
            let stock = &p.bins[0];
            let capacity = volume_u64(stock.width, stock.height, stock.depth);
            let required: u64 = p
                .demands
                .iter()
                .map(|d| volume_u64(d.width, d.height, d.depth) * d.quantity as u64)
                .sum();
            assert_eq!(required.div_ceil(capacity), bins as u64, "case {case}");
            let result = solve_3d(p.clone(), options.clone()).expect("Auto partition");
            verify_layout(&p, &result);
            assert_eq!(result.bin_count, bins, "case {case}");
            assert!(result.exact, "case {case}");
            assert_eq!(result.lower_bound, Some(bins as f64), "case {case}");
            assert!(!options.guillotine_required || result.guillotine, "case {case}");

            if let Some(s) = candidate(&p, &options, None) {
                verify_layout(&p, &s);
                assert!(s.bin_count <= bins && s.unplaced.is_empty());
                assert!(!options.guillotine_required || s.guillotine);
                recovered += 1;
            }
            if case < 8 {
                p.bins[0].quantity = None;
                let inc = solve_extreme_points(&p, &ThreeDOptions::default()).expect("incumbent");
                let packed = if options.guillotine_required {
                    spaces::guillotine_candidate(&p, &options, &inc, 1)
                } else {
                    spaces::candidate(&p, &options, &inc, 1)
                };
                if let Some(s) = packed {
                    assert!(s.bin_count < inc.bin_count);
                    verify_layout(&p, &s);
                }
            }
        }
        assert!(recovered > 0);
    }

    #[test]
    fn slack_block_recovery_only_returns_complete_improvements() {
        use rand::{Rng, SeedableRng, rngs::SmallRng};
        let mut rng = SmallRng::seed_from_u64(0x424c_4f43);
        let mut wins = 0;
        for case in 0..48 {
            let mut sizes = Vec::new();
            for _ in 0..(3 + case % 8) {
                let x = 1 + rng.next_u32() % 9;
                let y = 3 + rng.next_u32() % 8;
                let z = 1 + rng.next_u32() % 9;
                sizes.extend([[x, y, z], [10 - x, y, z]]);
            }
            let mut p = problem(&sizes);
            for (i, d) in p.demands.iter_mut().enumerate() {
                d.allowed_rotations = match case % 3 {
                    0 => RotationMask3D::ALL,
                    1 if i % 2 == 0 => RotationMask3D::UPRIGHT,
                    _ => RotationMask3D::XYZ,
                };
            }
            let options = ThreeDOptions::default();
            let inc = solve_extreme_points(&p, &options).expect("baseline");
            if let Some(s) = candidate(&p, &options, Some(&inc)) {
                assert!(s.is_better_than(&inc));
                verify_layout(&p, &s);
                wins += 1;
            }
            p.bins[0].quantity = Some(1);
            if let Some(s) = candidate(&p, &options, None) {
                verify_layout(&p, &s);
                assert!(s.unplaced.is_empty());
                assert_eq!(s.bin_count, 1);
            }
        }
        assert!(wins > 0);
    }

    #[test]
    fn mixed_inventory_survives_local_search_and_automatic_portfolios() {
        use crate::three_d::{auto, local_search};
        use rand::{Rng, SeedableRng, rngs::SmallRng};
        let mut rng = SmallRng::seed_from_u64(0x4d49_5845);
        for seed in 0..12 {
            let sizes: Vec<_> = (0..9)
                .map(|_| [2 + rng.next_u32() % 7, 2 + rng.next_u32() % 7, 2 + rng.next_u32() % 6])
                .collect();
            let mut p = problem(&sizes);
            for (i, d) in p.demands.iter_mut().enumerate() {
                d.quantity = 1 + (i + seed) % 3;
                d.allowed_rotations = match i % 3 {
                    0 => RotationMask3D::XYZ,
                    1 => RotationMask3D::UPRIGHT,
                    _ => RotationMask3D::ALL,
                };
            }
            let options = ThreeDOptions {
                seed: Some(seed as u64),
                multistart_runs: 2,
                improvement_rounds: 3,
                ..Default::default()
            };
            for solve in [local_search::solve_local_search, auto::solve_auto] {
                let s = solve(&p, &options).expect("mixed boxes");
                verify_layout(&p, &s);
                assert!(s.unplaced.is_empty());
            }
        }
    }

    #[test]
    fn mixed_bin_constructors_obey_rotation_masks_and_limited_stock() {
        use crate::three_d::{ThreeDAlgorithm::*, solve_3d};
        let mut p = problem(&[[9, 7, 8], [3, 2, 5], [7, 6, 4], [3, 3, 4], [2, 3, 7]]);
        p.bins[0].quantity = Some(1);
        p.bins.push(Bin3D {
            name: "narrow".into(),
            width: 3,
            height: 8,
            depth: 6,
            quantity: Some(2),
            cost: 0.5,
        });
        p.demands[0].quantity = 2;
        p.demands[1].quantity = 3;
        p.demands[2].allowed_rotations = RotationMask3D::ALL;
        p.demands[4].allowed_rotations = RotationMask3D::UPRIGHT;
        for algorithm in [
            Auto,
            LayerBuilding,
            WallBuilding,
            ColumnBuilding,
            DeepestBottomLeft,
            DeepestBottomLeftFill,
            ExtremePoints,
            Grasp,
            LocalSearch,
        ] {
            let options = ThreeDOptions {
                algorithm,
                seed: Some(14),
                multistart_runs: 2,
                ..Default::default()
            };
            let result = solve_3d(p.clone(), options).expect("limited stock");
            verify_inventory(&p, &result);
            assert!(!result.unplaced.is_empty());
            assert!(result.bin_count <= 3);
        }
    }

    #[test]
    fn reused_rotated_slab_can_continue_on_the_requested_face() {
        use Rotation3D::{Xyz, Yzx};
        let bin = [4, 2, 1];
        let cubes = ShapeInfo { size: [1; 3], allowed: RotSet::ALL, items: vec![(0, Xyz); 8] };
        let mut forest = MultisetForest::new(&[cubes], 32, true);
        let pair = forest.try_join(0, Xyz, 0, Xyz, 0, bin).expect("pair");
        let triple = forest.try_join(pair, Xyz, 0, Xyz, 0, bin).expect("triple");
        // Two triples and three pairs have the same inventory and sorted dimensions.
        let two_triples = forest.try_join(triple, Yzx, triple, Yzx, 0, bin).expect("two triples");
        let square = forest.try_join(pair, Yzx, pair, Yzx, 0, bin).expect("square");
        let join = JoinPair { left: square, g_left: Xyz, right: pair, g_right: Yzx, axis: 0 };
        let (root, rotation) = forest.try_join_inner(join, bin, true).expect("reused slab");
        assert_eq!(root, two_triples);
        let full = forest
            .try_join(root, rotation, pair, Yzx, 0, bin)
            .expect("extend three pairs with one more pair");
        assert_eq!(forest.blocks[full].leaves, 8);
        assert_eq!(forest.blocks[full].size, [4, 1, 2]);
    }

    #[test]
    fn full_rotation_face_capacity_matches_enumerating_all_orientations() {
        for bin in [[2, 4, 6], [4, 2, 2], [3; 3]] {
            for u in 1..=7 {
                for v in u..=7 {
                    let max_thickness = (1..=7).rev().find(|&t| {
                        ALL_ROTATIONS.into_iter().any(|r| fits_bin(apply_size(r, [t, u, v]), bin))
                    });
                    assert_eq!(
                        max_thick_s3(u, v, sorted3(bin)),
                        max_thickness.unwrap_or(0),
                        "face {u} by {v} in {bin:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn identical_join_geometry_can_admit_more_rotations() {
        use Rotation3D::{Xyz, Yzx};
        let mut p = problem(&[[1; 3]]);
        p.demands[0].quantity = 2;
        p.demands[0].allowed_rotations =
            RotationMask3D::from_bits((1 << Xyz.bit()) | (1 << Yzx.bit()));
        let bin = [2; 3];
        let (shapes, _) = build_shapes(&p, bin).expect("two cubes");
        let mut forest = MultisetForest::new(&shapes, 3, false);
        let mixed = forest.try_join(0, Xyz, 0, Yzx, 0, bin).expect("different bases");
        let aligned = forest.try_join(0, Xyz, 0, Xyz, 0, bin).expect("aligned bases");
        assert_eq!(forest.blocks[mixed].size, forest.blocks[aligned].size);
        assert!(!forest.blocks[mixed].allowed.contains(Yzx));
        assert!(forest.blocks[aligned].allowed.contains(Yzx));
        assert!(forest.try_join(0, Xyz, 0, Yzx, 0, bin).is_none(), "now dominated");
        let mut candidates = Vec::new();
        for id in [mixed, aligned] {
            forest.blocks[id].append_candidate(id, [1, 1, 2], &mut candidates);
        }
        assert_eq!(candidates, [(aligned, Yzx)], "only the aligned pair fits standing up");

        let mut queues = vec![shapes[0].items.clone()];
        let mut output = Vec::new();
        assert!(
            expand_multiset(&p, &forest.blocks, &mut queues, mixed, [0; 3], Yzx, &mut output)
                .is_none(),
            "the second leaf would need a forbidden second turn"
        );
    }

    #[test]
    fn sparse_and_packed_joins_enforce_the_same_inventory_and_face_constraints() {
        use Rotation3D::Xyz;
        let bin = [130, 2, 1];
        for kinds in [2, 129] {
            let sizes: Vec<_> = (1..=kinds).map(|x| [x, 1, 1]).collect();
            let p = problem(&sizes);
            let (shapes, _) = build_shapes(&p, bin).expect("distinct widths");
            let mut f = MultisetForest::new(&shapes, 5, false);
            let last = shapes.len() - 1;
            assert!(f.try_join(0, Xyz, last, Xyz, 1, bin).is_none());
            assert!(f.try_join(0, Xyz, last, Xyz, 2, bin).is_none());
            let root = f.try_join(0, Xyz, last, Xyz, 0, bin).expect("end to end");
            assert_eq!(f.blocks[root].size, [kinds + 1, 1, 1]);
            assert_eq!(f.blocks[root].counts, [(0, 1), (last as u16, 1)]);
            // A second copy of the first item would still fit the wider bin.
            assert!(f.try_join(root, Xyz, 0, Xyz, 0, [132, 2, 1]).is_none());
            assert!(f.try_join(last, Xyz, 0, Xyz, 0, bin).is_none());
            assert_eq!(f.blocks.len(), shapes.len() + 1);
        }
    }

    #[test]
    fn crowded_face_keeps_the_tightest_partners_for_a_late_thin_box() {
        // All thick boxes are mutually incompatible. The last box can pair with
        // every one, including the exact complement at the end of the bucket.
        let bin = [800, 2, 1];
        let mut sizes: Vec<_> = (500..=755).map(|w| [w, 1, 1]).collect();
        sizes.push([45, 1, 1]);
        let p = problem(&sizes);
        let (shapes, _) = build_shapes(&p, bin).expect("257 distinct widths");
        // The first 256 boxes each attempt one self-join along Y. Stop after
        // the late box's X partners, before exploring the resulting blocks.
        let mut f = MultisetForest::new(&shapes, 256 + MAX_FACE_PARTNERS_FIXED, false);
        let candidates = f.explore(bin, false);
        let pairs = &f.blocks[shapes.len()..];
        assert_eq!(pairs.len(), MAX_FACE_PARTNERS_FIXED);
        assert_eq!(pairs[0].size, [800, 1, 1]);
        assert_eq!(pairs[0].counts, [(255, 1), (256, 1)]);
        assert_eq!(candidates[0], (shapes.len(), Rotation3D::Xyz));
        assert!(pairs.windows(2).all(|p| p[0].size[0] > p[1].size[0]));
    }

    #[test]
    fn hierarchical_search_finishes_a_chain_beyond_the_greedy_round_limit() {
        // Each successive strip matches only the previous composite. Alternate
        // axes and keep strip thicknesses distinct from all composite spans.
        let mut size = [100, 200, 1];
        let mut pieces = vec![size];
        for i in 0..=MAX_ROUNDS {
            let axis = i % 2;
            let mut strip = size;
            strip[axis] = i as u32 + 1;
            size[axis] += strip[axis];
            pieces.push(strip);
        }
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        for depth in [1, 2] {
            if depth == 2 {
                // This extra piece cannot join a strip. The volume bound is
                // still one, so recovery must retain a two-bin improvement.
                pieces.push([1, 1, 2]);
            }
            let mut p = problem(&pieces);
            let b = &mut p.bins[0];
            (b.width, b.height, b.depth, b.quantity) =
                (size[0], size[1], depth, Some(depth as usize));
            let solution = candidate(&p, &opts, None).expect("finish the last join");
            assert_eq!(solution.bin_count, depth as usize);
            assert_eq!(solution.metrics.notes, ["hierarchical compressed-block exact cover"]);
            verify_layout(&p, &solution);
        }
    }

    #[test]
    fn unique_faces_keep_a_slack_cover_that_greedy_pairing_loses() {
        // Greedy width pairs form 9, 7 and 4. Keeping the ambiguous strips
        // separate permits (6+2+2) and (5+3+2) instead. The short pair has a
        // unique face and needs its own bin despite the two-bin volume bound.
        let mut pieces = [6, 5, 3, 2, 2, 2].map(|w| [w, 6, 9]).to_vec();
        pieces.extend([[1, 4, 3], [3, 4, 3]]);
        let mut p = problem(&pieces);
        p.bins[0].quantity = Some(3);
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let plan = candidate(&p, &opts, None).expect("conservative compression");
        assert_eq!(plan.bin_count, 3);
        assert_eq!(plan.metrics.notes, ["hierarchical compressed-block exact cover"]);
        verify_layout(&p, &plan);
    }

    #[test]
    fn oversized_compression_falls_back_to_a_complete_multiset_cover() {
        let mut p = problem(&[[1; 3], [1; 3]]);
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let b = &mut p.bins[0];
        (b.width, b.height, b.depth) = (2, 2, 2);
        for d in &mut p.demands {
            d.quantity = MAX_BOXES / 2;
        }
        let solution = candidate(&p, &opts, None).expect("one shape class fills 64 bins");
        assert_eq!(solution.bin_count, MAX_BOXES / 8);
        verify_layout(&p, &solution);
        p.demands.truncate(1);
        assert!(candidate(&p, &opts, None).is_none());
    }

    #[test]
    fn sparse_and_fragmented_orders_do_not_exceed_a_single_stock_bin() {
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        // A single matched pair leaves too many unrelated roots to reach
        // the stock target. Even the rotation pass has very few matches.
        let mut sparse: Vec<_> = (2..=24).map(|i| [i, 1000 + i, 1]).collect();
        sparse.push([302, 1002, 1]);
        // Every pair can join, but the 130 resulting roots are incompatible.
        let fragmented: Vec<_> =
            (2..=131).flat_map(|i| [[i, 1000 + i, 1], [300 + i, 1000 + i, 1]]).collect();
        for sizes in [sparse, fragmented] {
            let mut p = problem(&sizes);
            let b = &mut p.bins[0];
            (b.width, b.height, b.depth, b.quantity) = (20_000, 20_000, 1, Some(1));
            for d in &mut p.demands {
                d.allowed_rotations = RotationMask3D::UPRIGHT;
            }
            assert!(candidate(&p, &opts, None).is_none());
        }
        // Greedy pairing can merge all identical strips. The unique-face
        // pass can only join the two little pieces.
        let mut p = problem(&[[5, 9, 9], [1, 2, 1], [3, 2, 1]]);
        p.demands[0].quantity = 20;
        p.bins[0].width = 100;
        p.bins[0].quantity = Some(1);
        assert!(candidate(&p, &opts, None).is_none());
    }

    #[test]
    fn compression_never_commits_a_merge_that_fails_the_outer_rotation_check() {
        // A shortened bin still accepts the combined width but cannot
        // accept the height in the only permitted outer rotation.
        let p = problem(&[[5, 10, 9], [5, 10, 9]]);
        let (shapes, n) = build_shapes(&p, [10, 10, 9]).expect("original dimensions");
        let mut blocks = build_leaf_blocks(&shapes, n);
        let mut budget = MAX_PAIRS;
        let roots = compress(&mut blocks, [10, 9, 9], false, false, false, &mut budget)
            .expect("one attempted join");
        assert_eq!(roots, [0, 1]);
        assert_eq!(blocks.len(), n);
        assert_eq!(budget, MAX_PAIRS - 1);
    }

    #[test]
    fn cover_rejects_positive_remaining_volume_without_inventory() {
        let mut forest = MultisetForest::new(&[], 10, false);
        let ctx = CoverCtx {
            candidates: &[],
            by_shape: &[],
            target: 1,
            max_cand_vol: 1,
            max_cand_leaves: 1,
        };
        assert!(!forest.cover(&ctx, &mut [], 1, 0, &mut vec![]));
    }

    #[test]
    fn crowded_slab_search_keeps_the_global_limit_inside_a_bucket() {
        let bin = [513, 1, 1];
        let sizes: Vec<_> = (1..=512).map(|w| [w, 1, 1]).collect();
        let p = problem(&sizes);
        let (shapes, _) = build_shapes(&p, bin).expect("distinct widths");
        let mut forest = MultisetForest::new(&shapes, MAX_PROBES, false);
        let candidates = forest.explore(bin, false);
        assert_eq!(forest.blocks.len(), MAX_NODES);
        assert!(forest.budget > 0);
        assert!(candidates.contains(&(511, Rotation3D::Xyz)));
    }

    #[test]
    fn full_face_search_stops_at_the_node_cap_and_keeps_unindexed_leaves() {
        let bin = [258, 1, 1];
        let sizes: Vec<_> = (1..=257).map(|w| [w, 1, 1]).collect();
        let p = problem(&sizes);
        let (shapes, _) = build_shapes(&p, bin).expect("distinct widths");
        let mut f = MultisetForest::new(&shapes, MAX_PROBES, false);
        let candidates = f.explore(bin, false);
        assert_eq!(f.blocks.len(), MAX_NODES);
        assert!(f.budget > 0, "the node cap should bind first");
        assert_eq!(f.blocks[candidates[0].0].size, bin, "retain exact fills");
        // The 257th width is beyond the bucket limit. It must remain a
        // standalone candidate, never a copy inside a composite block.
        assert!(candidates.contains(&(256, Rotation3D::Xyz)));
        assert!(f.blocks[shapes.len()..].iter().all(|b| b.counts.iter().all(|&(id, _)| id < 256)));
    }

    #[test]
    fn compressed_layout_replay_requires_a_bijection_even_for_identical_roots() {
        let p = problem(&[[5, 10, 9], [5, 10, 9]]);
        let seed = solve_extreme_points(&p, &ThreeDOptions::default()).expect("two halves");
        assert_eq!(seed.layouts.len(), 1);
        let (shapes, n) = build_shapes(&p, [10, 10, 9]).expect("shared shape");
        let blocks = build_leaf_blocks(&shapes, n);
        let replay = |solution| replay_compressed_layouts(&p, &shapes, &blocks, &[0, 1], solution);
        verify_layout(&p, &replay(seed.clone()).expect("distinct roots"));
        let mut invalid = seed;
        let items = &mut invalid.layouts[0].placements;
        items[1].name = items[0].name.clone();
        assert!(replay(invalid.clone()).is_none(), "the same root cannot be placed twice");
        invalid.layouts[0].placements.truncate(1);
        assert!(replay(invalid).is_none(), "a missing root leaves a partial layout");
    }

    #[test]
    fn compressed_replay_rejects_incomplete_or_reused_leaf_sets() {
        let bin = [10, 10, 9];
        let p = problem(&[bin, [5, 10, 9], [5, 10, 9]]);
        let (shapes, n) = build_shapes(&p, bin).expect("one whole and two halves");
        let blocks = build_leaf_blocks(&shapes, n);
        let direct = |roots| {
            direct_roots_solution(
                &p,
                &shapes,
                DirectRoots {
                    blocks: &blocks,
                    roots,
                    bin,
                    max_bins: 3,
                    explored: 0,
                    note: "test replay",
                },
            )
        };
        assert!(direct(&[]).is_none());
        assert!(direct(&[0, 1]).is_none(), "one half is missing");
        assert!(direct(&[0, 0, 2]).is_none(), "only one whole bin exists");
        verify_layout(&p, &direct(&[0, 1, 2]).expect("all leaves"));

        let mode =
            RecoveryMode { bin, min_bins: 2, max_bins: 2, use_rotations: false, s3_mode: false };
        let recover =
            |roots: &[usize], mode| recover_on_compressed(&p, &shapes, &blocks, roots, mode);
        assert!(recover(&[0, 1, 2], RecoveryMode { max_bins: 1, ..mode }).is_none());
        assert!(recover(&[0, 1], mode).is_none(), "peeling must still account for both halves");
        let solution = recover(&[0, 1, 2], mode).expect("peel then join the halves");
        assert_eq!(solution.bin_count, 2);
        verify_layout(&p, &solution);
        let mut compressed = blocks.clone();
        let exact = compress(&mut compressed, bin, false, false, false, &mut 1).expect("one pair");
        let peeled = recover_on_compressed(&p, &shapes, &compressed, &exact, mode)
            .expect("both roots fill their own bins");
        assert_eq!(peeled.bin_count, 2);
        verify_layout(&p, &peeled);
    }

    #[test]
    fn block_search_replays_only_whole_orders_at_probe_boundaries() {
        let bin = [10, 10, 9];
        let mut recovered = 0;
        for width in [1, 3, 5, 7] {
            let mut p = problem(&[[width, 10, 9], [10 - width, 4, 9], [10 - width, 6, 9]]);
            for d in &mut p.demands {
                d.quantity = 2;
            }
            for rotations in [false, true] {
                for d in &mut p.demands {
                    d.allowed_rotations =
                        if rotations { RotationMask3D::ALL } else { RotationMask3D::XYZ };
                }
                let (shapes, _) = build_shapes(&p, bin).expect("fitting pieces");
                for max_bins in [1, 2] {
                    let mode = RecoveryMode {
                        bin,
                        min_bins: 1,
                        max_bins,
                        use_rotations: rotations,
                        s3_mode: rotations,
                    };
                    for probes in [1, 3, 9, 31, 128, 1024, MAX_PROBES] {
                        if let Some(plan) = recover_multiset(&p, &shapes, mode, probes) {
                            assert_eq!(max_bins, 2);
                            assert_eq!(plan.bin_count, 2);
                            verify_layout(&p, &plan);
                            recovered += 1;
                        }
                    }
                }
            }
        }
        assert!(recovered > 0);
    }

    #[test]
    fn multiset_search_obeys_probe_and_inventory_caps() {
        let mut p = problem(&[[5, 10, 9], [5, 10, 9]]);
        let size = [10, 10, 9];
        let (shapes, _) = build_shapes(&p, size).expect("two halves");
        for (min, max, budget) in
            [(0, 0, 10), (2, 1, 10), (1, 1, 0), (MAX_COVER_BINS + 1, 100, 100)]
        {
            assert!(search_multiset_cover(&shapes, size, min, max, false, false, budget).is_none());
        }
        assert!(search_multiset_cover(&[], size, 1, 1, false, false, 10).is_none());
        let (_, roots, used) =
            search_multiset_cover(&shapes, size, 1, 1, false, false, 100).expect("exact join");
        assert_eq!(roots.len(), 1);
        assert!(used <= 100);
        let mut single = shapes;
        single[0].items.truncate(1);
        // The only probe goes to the first target's pivot scan. A looser
        // target must not be attempted with a fresh budget.
        assert!(search_multiset_cover(&single, size, 1, 2, false, false, 1).is_none());
        let (blocks, roots, _) =
            search_multiset_cover(&single, size, 1, 1, false, false, 100).expect("single half");
        assert_eq!(blocks[roots[0].0].leaves, 1);
        p.demands[0].quantity = MAX_BOXES;
        assert!(build_shapes(&p, size).is_none());
    }

    #[test]
    fn packed_inventory_matches_all_small_component_sums() {
        let packed = PackedCounts::new(&[1, 2, 1, 4, 3]).expect("compact counts");
        let mut inventories = Vec::new();
        for i in 0..240 {
            let counts = [i % 2, i / 2 % 3, i / 6 % 2, i / 12 % 5, i / 60 % 4];
            let word = counts.iter().zip(&packed.words).map(|(n, unit)| n * unit).sum::<u128>();
            inventories.push((counts, word));
        }
        for (a, left) in &inventories {
            for (b, right) in &inventories {
                let valid = a.iter().zip(b).zip([1, 2, 1, 4, 3]).all(|((x, y), s)| x + y <= s);
                assert_eq!(packed.combine(*left, *right), valid.then_some(left + right));
            }
        }
    }

    #[test]
    fn packed_inventory_handles_the_top_bit_and_falls_back_when_full() {
        let single = PackedCounts::new(&[1; 128]).expect("all bits used");
        assert_eq!(single.combine(u128::MAX, 0), Some(u128::MAX));
        assert_eq!(single.combine(u128::MAX, 1 << 127), None);
        let mut supply = vec![1; 125];
        supply.push(2);
        let mixed = PackedCounts::new(&supply).expect("top bit is the last guard");
        assert_eq!(mixed.combine(1 << 126, 1 << 126), None);
        assert_eq!(mixed.combine(1 << 125, 1 << 125), Some(1 << 126));
        supply.push(1);
        assert!(PackedCounts::new(&supply).is_none());
    }

    #[test]
    fn s3_group_action_composition_and_inverse_laws_hold() {
        let sample = [3u32, 5, 7];
        for a in ALL_ROTATIONS {
            assert_eq!(compose(a, inv(a)), Rotation3D::Xyz);
            assert_eq!(compose(inv(a), a), Rotation3D::Xyz);
            for b in ALL_ROTATIONS {
                assert_eq!(apply_size(compose(a, b), sample), apply_size(a, apply_size(b, sample)));
            }
        }
    }

    #[test]
    fn widened_bin_and_rotatable_tiling_preserve_optimal_recovery() {
        let mut sizes = vec![[6, 6, 9], [7, 4, 9], [3, 4, 9]];
        sizes.extend([[2, 6, 3]; 6]);
        // Widened bin: 11x11x9 instead of 10x10x9, still packs into 1 bin!
        let mut p_wide = problem(&sizes);
        p_wide.bins[0].width = 11;
        p_wide.bins[0].height = 11;
        let s_wide = candidate(&p_wide, &ThreeDOptions::default(), None).expect("widened recovery");
        assert_eq!(s_wide.bin_count, 1);
        verify_layout(&p_wide, &s_wide);

        // Rotatable AND pre-rotated items with ALL rotations enabled!
        let mut p_rot = problem(&sizes);
        for (idx, d) in p_rot.demands.iter_mut().enumerate() {
            d.allowed_rotations = RotationMask3D::ALL;
            if idx % 2 == 1 {
                (d.width, d.height, d.depth) = (d.height, d.depth, d.width);
            }
        }
        let s_rot = candidate(&p_rot, &ThreeDOptions::default(), None).expect("rotatable recovery");
        assert_eq!(s_rot.bin_count, 1);
        verify_layout(&p_rot, &s_rot);
    }

    #[test]
    fn full_face_slabs_can_fill_bins_before_enumerating_all_subsets() {
        let sizes: Vec<_> = (1..=24).map(|width| [width, 10, 9]).collect();
        let mut p = problem(&sizes);
        p.bins[0].width = 100;
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let s = candidate(&p, &opts, None).expect("three complete slab partitions");
        assert_eq!((s.bin_count, s.total_waste_volume), (3, 0));
        verify_layout(&p, &s);
        assert!(s.guillotine);
    }

    #[test]
    fn full_cover_keeps_slab_alternatives_and_checks_disjointness() {
        let mut p = problem(&[[6, 10, 9], [3, 10, 9], [1, 10, 9]]);
        for d in &mut p.demands {
            d.quantity = 2;
        }
        p.bins[0].quantity = Some(2);
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let s = candidate(&p, &opts, None).expect("two exact slab covers");
        assert!(s.guillotine && !s.exact && s.unplaced.is_empty());
        assert_eq!((s.bin_count, s.total_waste_volume), (2, 0));
        verify_layout(&p, &s);
        assert!(candidate(&p, &opts, Some(&s)).is_none());
        p.bins[0].quantity = Some(1);
        assert!(candidate(&p, &opts, None).is_none());

        let p = problem(&[6, 5, 3, 2, 2, 2].map(|w| [w, 10, 9]));
        let s = candidate(&p, &opts, None).expect("subset fallback");
        assert_eq!((s.bin_count, s.total_waste_volume), (2, 0));
        verify_layout(&p, &s);

        let mut impossible = problem(&[1, 2, 2, 7, 9, 9].map(|w| [w, 10, 9]));
        impossible.bins[0].quantity = Some(3);
        assert!(candidate(&impossible, &opts, None).is_none());
    }

    #[test]
    fn cover_preserves_identity_across_many_bins_and_different_cut_axes() {
        let mut sizes = vec![[10, 10, 9]; MAX_COVER_BINS - 1];
        sizes.extend([[4, 8, 9], [4, 2, 9], [6, 10, 5], [6, 10, 4]]);
        let mut p = problem(&sizes);
        let rotated = &mut p.demands[MAX_COVER_BINS - 1];
        (rotated.width, rotated.height, rotated.depth) = (8, 9, 4);
        rotated.allowed_rotations = RotationMask3D::ZXY;
        let opts = ThreeDOptions { guillotine_required: true, ..Default::default() };
        let s = candidate(&p, &opts, None).expect("every copy covered once");
        assert_eq!((s.bin_count, s.total_waste_volume), (MAX_COVER_BINS, 0));
        verify_layout(&p, &s);
    }

    #[test]
    fn multiset_quotient_handles_64_identical_unit_cubes_cleanly() {
        let mut p = problem(&[[1, 1, 1]; 64]);
        let bin = &mut p.bins[0];
        (bin.width, bin.height, bin.depth) = (4, 4, 4);
        let s = candidate(&p, &Default::default(), None).expect("exact cube recovery");
        assert_eq!((s.bin_count, s.layouts[0].placements.len()), (1, 64));
        assert_eq!(s.total_waste_volume, 0);
        verify_layout(&p, &s);
    }

    #[test]
    fn auto_recovers_a_tiling_when_extreme_points_fragments_it() {
        let mut sizes = vec![[6, 6, 9], [7, 4, 9], [3, 4, 9]];
        sizes.extend([[2, 6, 3]; 6]);
        let p = problem(&sizes);
        let opts = ThreeDOptions::default();
        assert_eq!(solve_extreme_points(&p, &opts).expect("ordinary EP").bin_count, 2);
        let s = solve_auto(&p, &opts).expect("joined solution");
        assert_eq!(s.algorithm, "face_blocks");
        assert!(s.exact && s.guillotine && s.unplaced.is_empty());
        assert_eq!((s.bin_count, s.lower_bound, s.total_waste_volume), (1, Some(1.0), 0));
        verify_layout(&p, &s);
    }

    #[test]
    fn fixed_rotations_quantities_duplicate_labels_and_strict_ties() {
        let mut p = problem(&[[8, 9, 5], [1, 1, 1]]);
        p.demands[0].allowed_rotations = RotationMask3D::ZXY;
        p.demands[0].quantity = 2;
        p.demands[1].name = "0".into();
        p.bins[0].quantity = Some(1);
        let opts = ThreeDOptions::default();
        let s = candidate(&p, &opts, None).expect("one pair and one singleton");
        assert!(!s.guillotine && !s.exact && s.unplaced.is_empty());
        assert_eq!((s.bin_count, s.layouts[0].used_volume), (1, 721));
        assert_eq!(s.layouts[0].placements.len(), 3);
        assert!(candidate(&p, &opts, Some(&s)).is_none());
        let guillotine = ThreeDOptions { guillotine_required: true, ..Default::default() };
        assert!(candidate(&p, &guillotine, None).is_none());
        p.demands[1].height = 10;
        assert!(candidate(&p, &opts, None).is_none(), "cannot exceed inventory");
    }

    #[test]
    fn exact_root_truncation_never_panics_in_public_auto() {
        // 26 distinct 1x6x5 demands with distinct rotation masks generate C(26, 3) = 2,600
        // exact-bin roots (> 2,048 candidate truncation limit). Slicing exact_end must clamp.
        let mut demands: Vec<BoxDemand3D> = (0u8..26)
            .map(|i| BoxDemand3D {
                name: i.to_string(),
                width: 1,
                height: 6,
                depth: 5,
                quantity: 1,
                allowed_rotations: RotationMask3D::from_bits(1 + 2 * i),
            })
            .collect();
        demands.push(BoxDemand3D {
            name: "26".into(),
            width: 3,
            height: 2,
            depth: 5,
            quantity: 1,
            allowed_rotations: RotationMask3D::XYZ,
        });
        let mut p = ThreeDProblem {
            bins: vec![Bin3D {
                name: "bin".into(),
                width: 3,
                height: 6,
                depth: 5,
                cost: 1.0,
                quantity: Some(9),
            }],
            demands,
        };
        // 9 bins is geometrically infeasible (last bin cannot hold two 1x6x5 slabs plus 3x2x5),
        // yet total volume equals 9 bins so Pass 1 executes exact_end slicing without panicking.
        let capped = solve_auto(&p, &ThreeDOptions::default()).expect("capped auto must not panic");
        assert!(capped.bin_count <= 9);
        // With uncapped inventory, Pass 1 still triggers exact_end truncation and Auto packs all 27 boxes.
        p.bins[0].quantity = None;
        let sol = solve_auto(&p, &ThreeDOptions::default()).expect("uncapped auto must not panic");
        assert!(sol.unplaced.is_empty());
        assert_eq!(sol.bin_count, 10);
        verify_layout(&p, &sol);
    }
}
