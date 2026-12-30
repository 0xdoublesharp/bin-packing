//! Assemble a slicing layout from the bottom up. A join may waste space
//! on both transverse axes. Gaps are charged once, when the smaller
//! bounding blocks are replaced by their enclosure (BoxRecovery.budget).

mod split;

/// Source rows for a layout repeated across identical bins. Store individual
/// labels only when a slot draws its copies from different demand rows.
pub(crate) struct Assignments {
    pub(crate) slots: usize,
    copies: usize,
    labels: Vec<usize>,
}

impl Assignments {
    pub(crate) fn mixed(&self) -> bool {
        !self.labels.is_empty()
    }

    /// (Representative row, number of pieces in one layout).
    pub(crate) fn groups(
        &self,
        quantities: impl Iterator<Item = usize>,
    ) -> impl Iterator<Item = (usize, usize)> {
        quantities
            .enumerate()
            .take_while(|_| !self.mixed())
            .map(|(i, n)| (i, n / self.copies))
            .chain(self.labels.chunks_exact(self.copies).map(|g| (g[0], 1)))
    }

    // The first layout already uses the representative of each slot.
    // Only labels vary across copies (Contour.replicate_layout, BoxRecovery.assign_slots).
    pub(crate) fn layouts<P: Clone>(
        &self,
        placements: Vec<P>,
        slots: impl Iterator<Item = usize> + Clone,
        relabel: impl Fn(&mut P, usize),
    ) -> Vec<(usize, Vec<P>)> {
        let mut layouts: Vec<_> = std::iter::repeat_n((0, placements), self.copies).collect();
        if self.mixed() {
            for (copy, (_, layout)) in layouts.iter_mut().enumerate().skip(1) {
                for (p, slot) in layout.iter_mut().zip(slots.clone()) {
                    relabel(p, self.labels[slot * self.copies + copy]);
                }
            }
        }
        layouts
    }
}

// Each slot in a layout must have one identical physical piece for
// every bin. Keep the actual source indices, even when labels differ.
// BoxRecovery.split_copies and BoxRecovery.assign_slots.
pub(crate) fn assignments<T, K: Eq>(
    rows: &[T],
    copies: usize,
    max_slots: usize,
    quantity: impl Fn(&T) -> usize,
    shape: impl Fn(&T) -> K,
) -> Option<Assignments> {
    if copies == 0 || rows.len() > max_slots.saturating_mul(copies) {
        return None;
    }
    let total: usize = rows.iter().map(&quantity).sum();
    let slots = total / copies;
    if !total.is_multiple_of(copies) || !(2..=max_slots).contains(&slots) {
        return None;
    }
    // BoxRecovery.uniform_slots: the same row supplies every copy.
    if copies == 1 || rows.iter().all(|d| quantity(d).is_multiple_of(copies)) {
        return Some(Assignments { slots, copies, labels: Vec::new() });
    }
    // Group in first-occurrence order. Keep quantities compressed until
    // every shape divides evenly, including rows with different labels.
    let mut groups: Vec<(K, Vec<usize>)> = Vec::new();
    for (i, d) in rows.iter().enumerate() {
        let key = shape(d);
        if let Some((_, group)) = groups.iter_mut().find(|(k, _)| *k == key) {
            group.push(i);
        } else if groups.len() < max_slots {
            groups.push((key, vec![i]));
        } else {
            return None;
        }
    }
    if groups.iter().any(|(_, group)| {
        !group.iter().map(|&i| quantity(&rows[i])).sum::<usize>().is_multiple_of(copies)
    }) {
        return None;
    }
    let mut labels = Vec::with_capacity(total);
    for (_, group) in groups {
        for i in group {
            labels.extend(std::iter::repeat_n(i, quantity(&rows[i])));
        }
    }
    Some(Assignments { slots, copies, labels })
}

// Axis permutations for 2D (0=id, 1=swap) and 3D (matching Rotation3D::bit).
const PERMS3: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
const INV3: [u8; 6] = [0, 1, 2, 4, 3, 5];
const COMPOSE3: [[u8; 6]; 6] = [
    [0, 1, 2, 3, 4, 5],
    [1, 0, 3, 2, 5, 4],
    [2, 4, 0, 5, 1, 3],
    [3, 5, 1, 4, 0, 2],
    [4, 2, 5, 0, 3, 1],
    [5, 3, 4, 1, 2, 0],
];

#[inline]
const fn perm_count<const D: usize>() -> u8 {
    if D == 2 { 2 } else { 6 }
}

#[inline]
const fn perm_axis<const D: usize>(perm: u8, axis: usize) -> usize {
    if D == 2 { axis ^ perm as usize } else { PERMS3[perm as usize][axis] }
}

#[inline]
const fn compose<const D: usize>(outer: u8, inner: u8) -> u8 {
    if D == 2 { outer ^ inner } else { COMPOSE3[outer as usize][inner as usize] }
}

#[inline]
const fn inverse<const D: usize>(perm: u8) -> u8 {
    if D == 2 { perm } else { INV3[perm as usize] }
}

#[inline]
fn apply<const D: usize>(perm: u8, size: [u32; D]) -> [u32; D] {
    std::array::from_fn(|k| size[perm_axis::<D>(perm, k)])
}

// A mask containing identity is closed under inverse and composition when
// it is a subgroup of S_D (for D=2 both 0b01 and 0b11 match this table).
#[inline]
const fn is_subgroup(mask: u8) -> bool {
    matches!(mask, 0b000001 | 0b000011 | 0b000101 | 0b100001 | 0b011001 | 0b111111)
}

// Relative permutations r that keep both children within their masks.
#[inline]
fn merged_mask<const D: usize>(ma: u8, ra: u8, mb: u8, rb: u8) -> u8 {
    let mut mp = 0u8;
    for r in 0..perm_count::<D>() {
        if ((ma >> compose::<D>(r, ra)) & 1) != 0 && ((mb >> compose::<D>(r, rb)) & 1) != 0 {
            mp |= 1 << r;
        }
    }
    mp
}

// Compute the coordinate-wise minimum extent over all fitting rotations in
// `mask`, returning `None` if no legal rotation fits inside `cap`.
#[inline]
fn fit_extents<const D: usize>(size: [u32; D], mask: u8, cap: [u32; D]) -> Option<([u32; D], u8)> {
    let mut min_size = [u32::MAX; D];
    let mut first = None;
    for r in 0..perm_count::<D>() {
        if (mask >> r) & 1 == 0 {
            continue;
        }
        let s = apply::<D>(r, size);
        if (0..D).all(|k| s[k] <= cap[k]) {
            if first.is_none() {
                first = Some(r);
            }
            for k in 0..D {
                min_size[k] = min_size[k].min(s[k]);
            }
        }
    }
    first.map(|r| (min_size, r))
}

#[derive(Clone, Copy)]
struct Block<const D: usize> {
    size: [u32; D],
    min_size: [u32; D],
    volume: u64,
    mask: u8,
    fit_rot: u8,
    node: u8,
    copies: u32,
}

#[derive(Clone, Copy)]
struct Node {
    left: u8,
    right: u8,
    ra: u8,
    rb: u8,
    axis: u8,
    offset: u32,
}

#[derive(Clone, Copy)]
enum Order {
    Fraction,
    Absolute,
    Face,
}

struct Join<const D: usize> {
    pair: [usize; 2],
    node: Node,
    parent: Block<D>,
    loss: u64,
    score: [u64; 2],
}

// BoxRecovery.volume_le establishes the subtraction precondition.
fn enclosure_loss(joined: u64, left: u64, right: u64) -> u64 {
    joined - left - right
}

// Callers pass padded 2D extents fitting u32, or 3D extents bounded
// by 2^15. Both the stock and every block therefore fit in u64.
fn volume<const D: usize>(size: [u32; D]) -> u64 {
    size.into_iter().map(u64::from).product()
}

// Exclude the cut axis. The transverse product is a single u32 in 2D
// or at most 2^30 in 3D (BoxRecovery.face_score).
fn face<const D: usize>(mut size: [u32; D], axis: usize) -> u64 {
    size[axis] = 1;
    volume(size)
}

impl<const D: usize> Join<D> {
    fn better(&self, other: &Self) -> bool {
        let [a, b] = self.score;
        let [c, d] = other.score;
        let order = (u128::from(a) * u128::from(d)).cmp(&(u128::from(c) * u128::from(b)));
        order
            .then(other.parent.volume.cmp(&self.parent.volume))
            .then(other.parent.mask.count_ones().cmp(&self.parent.mask.count_ones()))
            .is_lt()
    }
}

/// Placed origin and chosen orientation bit for a single leaf.
pub(crate) type Placed<const D: usize> = ([u32; D], u8);

struct Search<const D: usize> {
    cap: [u32; D],
    max_cap: u32,
    leaves: usize,
    base_orient: Vec<u8>,
    remap: Vec<[u8; 6]>,
    nodes: Vec<Node>,
    result: Vec<Placed<D>>,
    visits: usize,
    limit: usize,
}

/// Try to build a slicing tree of through-cuts respecting each item's
/// permitted orientation mask (`0b01`/`0b11` in 2D, 6-bit mask in 3D).
/// Each item's mask is expanded to all permutations yielding a permitted
/// physical size and canonicalized by `(size, rel_mask)` so re-orienting
/// inputs preserves the exact search trajectory. A miss changes no bounds.
pub(crate) fn layout<const D: usize>(
    cap: [u32; D],
    items: impl ExactSizeIterator<Item = Placed<D>>,
    spare: u64,
    top_down: bool,
) -> Option<(Vec<Placed<D>>, usize)> {
    let n = items.len();
    if !(2..=u32::BITS as usize).contains(&n) {
        return None;
    }
    let full = (1u8 << perm_count::<D>()) - 1;
    let mut blocks = Vec::with_capacity(n);
    let mut base_orient = Vec::with_capacity(n);
    let mut remaps = Vec::with_capacity(n);
    let mut all_fixed = true;
    for (row, (raw_size, allowed_raw)) in items.enumerate() {
        let allowed = allowed_raw & full;
        if allowed == 0 {
            return None;
        }
        // Expand to all permutations matching a permitted physical size
        // (so squares and cubes do not lock merged blocks) while mapping
        // each expanded permutation back to an originally allowed bit.
        let mut eff_allowed = 0u8;
        let mut remap = [0u8; 6];
        let mut distinct = [[0u32; D]; 6];
        let mut unique = 0usize;
        for p in 0..perm_count::<D>() {
            let s = apply::<D>(p, raw_size);
            for q in 0..perm_count::<D>() {
                if (allowed >> q) & 1 != 0 && apply::<D>(q, raw_size) == s {
                    eff_allowed |= 1 << p;
                    remap[usize::from(p)] = q;
                    if !distinct[..unique].contains(&s) {
                        distinct[unique] = s;
                        unique += 1;
                    }
                    break;
                }
            }
        }
        let mut best: Option<([u32; D], u8, u8)> = None;
        for p in 0..perm_count::<D>() {
            if (eff_allowed >> p) & 1 == 0 {
                continue;
            }
            let s = apply::<D>(p, raw_size);
            let mut rel = 0u8;
            for r in 0..perm_count::<D>() {
                if (eff_allowed >> compose::<D>(r, p)) & 1 != 0 {
                    rel |= 1 << r;
                }
            }
            if best.is_none_or(|(prev_s, prev_rel, _)| (s, rel) < (prev_s, prev_rel)) {
                best = Some((s, rel, p));
            }
        }
        let (size, rel_mask, base) = best?;
        let (min_size, fit_rot) = fit_extents(size, rel_mask, cap)?;
        all_fixed &= unique == 1;
        base_orient.push(base);
        remaps.push(remap);
        blocks.push(Block {
            size,
            min_size,
            volume: volume(size),
            mask: rel_mask,
            fit_rot,
            node: row as u8,
            copies: 1 << row,
        });
    }
    if top_down {
        // Top-down cuts fix each leaf's orientation. Only run when every
        // piece has a single distinct physical size so rotatable inputs stay
        // invariant and misses do not waste budget on arbitrary orientations.
        if !all_fixed {
            return None;
        }
        let (origins, visits) = split::search(cap, blocks)?;
        let placed = origins
            .into_iter()
            .enumerate()
            .map(|(i, o)| (o, remaps[i][usize::from(base_orient[i])]))
            .collect();
        return Some((placed, visits));
    }
    // Each greedy pass visits at most (n³ - n) / 6 pairs and never backtracks.
    // Give the branching passes a reserve scaled to `pass` (skipped when `pass`
    // exceeds the cap) so backtracking can finish complete descents without
    // burning unbounded time on large dense misses.
    let pass = (n * n * n - n) / 6;
    let max_cap = cap.into_iter().fold(0, u32::max);
    let mut search = Search {
        cap,
        max_cap,
        leaves: n,
        base_orient,
        remap: remaps,
        nodes: Vec::with_capacity(n - 1),
        result: vec![([0; D], 0); n],
        visits: 0,
        limit: 3 * pass,
    };
    let branch_cap = if spare == 0 {
        3072
    } else if D == 2 {
        2048
    } else {
        768
    };
    let (branch_order, width) = if D == 2 { (Order::Fraction, 4) } else { (Order::Face, 2) };
    // Fractional loss avoids burying small parts in much larger blocks.
    // Absolute loss and face contact provide complementary orderings.
    let found = search.combine(&mut blocks, spare, Order::Fraction, 1)
        || search.combine(&mut blocks, spare, Order::Absolute, 1)
        || search.combine(&mut blocks, spare, Order::Face, 1)
        || (pass <= branch_cap && {
            search.limit = search.visits + (2 * pass).min(branch_cap);
            search.combine(&mut blocks, spare, branch_order, width)
        });
    found.then_some((search.result, search.visits))
}

impl<const D: usize> Search<D> {
    fn emit(&mut self, root: Block<D>) {
        let mut stack = Vec::with_capacity(self.leaves);
        stack.push((root.node, [0; D], root.fit_rot));
        while let Some((id, origin, r_acc)) = stack.pop() {
            let idx = usize::from(id);
            if idx < self.leaves {
                let raw = compose::<D>(r_acc, self.base_orient[idx]);
                self.result[idx] = (origin, self.remap[idx][usize::from(raw)]);
            } else {
                let join = self.nodes[idx - self.leaves];
                stack.push((join.right, origin, compose::<D>(r_acc, join.rb)));
                let mut left_origin = origin;
                let phys_axis = perm_axis::<D>(inverse::<D>(r_acc), usize::from(join.axis));
                left_origin[phys_axis] += join.offset;
                stack.push((join.left, left_origin, compose::<D>(r_acc, join.ra)));
            }
        }
    }

    fn combine(&mut self, blocks: &mut [Block<D>], spare: u64, order: Order, width: usize) -> bool {
        let last = blocks.len() - 1;
        if last == 0 {
            self.emit(blocks[0]);
            return true;
        }
        let work = last * blocks.len() / 2;
        if self.visits + work > self.limit {
            return false;
        }
        self.visits += work;
        let full = (1u8 << perm_count::<D>()) - 1;
        let next_node = (self.leaves + self.nodes.len()) as u8;
        let mut choices: Vec<Join<D>> = Vec::with_capacity(width);
        for (i, &a) in blocks.iter().enumerate() {
            for (j, &b) in blocks[..i].iter().enumerate() {
                // Factor out shared subgroup symmetry so standard masks
                // (XYZ, UPRIGHT, ALL) evaluate at most 6 relative orientations.
                let a_fixed =
                    a.mask == 1 || b.mask == full || (a.mask == b.mask && is_subgroup(a.mask));
                let b_fixed = !a_fixed && a.mask == full;
                let ra_mask = if a_fixed { 1 } else { a.mask };
                let rb_mask = if b_fixed { 1 } else { b.mask };
                let mut best_pair: Option<Join<D>> = None;
                for ra in 0..perm_count::<D>() {
                    if (ra_mask >> ra) & 1 == 0 {
                        continue;
                    }
                    let sa = apply::<D>(ra, a.size);
                    let mut seen_b = [([0u32; D], 0u8); 6];
                    let mut nb = 0usize;
                    for rb in 0..perm_count::<D>() {
                        if (rb_mask >> rb) & 1 == 0 {
                            continue;
                        }
                        let mp = merged_mask::<D>(a.mask, ra, b.mask, rb);
                        let sb = apply::<D>(rb, b.size);
                        if seen_b[..nb].iter().any(|&(s, m)| s == sb && m == mp) {
                            continue;
                        }
                        seen_b[nb] = (sb, mp);
                        nb += 1;
                        for axis in 0..D {
                            if sa[axis] > self.max_cap - sb[axis] {
                                continue;
                            }
                            let mut size = std::array::from_fn(|k| sa[k].max(sb[k]));
                            size[axis] = sa[axis] + sb[axis];
                            let total = volume(size);
                            let loss = enclosure_loss(total, a.volume, b.volume);
                            if loss > spare {
                                continue;
                            }
                            let score = match order {
                                Order::Fraction => [loss, total],
                                Order::Absolute => [loss, 1],
                                Order::Face => {
                                    let overlap: [u32; D] =
                                        std::array::from_fn(|k| sa[k].min(sb[k]));
                                    let area = face(size, axis);
                                    [area - face(overlap, axis), area]
                                }
                            };
                            let beats = |old: &Join<D>| {
                                let [s0, s1] = score;
                                let [o0, o1] = old.score;
                                (u128::from(s0) * u128::from(o1))
                                    .cmp(&(u128::from(o0) * u128::from(s1)))
                                    .then(old.parent.volume.cmp(&total))
                                    .then(old.parent.mask.count_ones().cmp(&mp.count_ones()))
                                    .is_lt()
                            };
                            if best_pair.as_ref().is_some_and(|old| !beats(old))
                                || (choices.len() == width && !beats(&choices[width - 1]))
                            {
                                continue;
                            }
                            let Some((min_size, fit_rot)) = fit_extents(size, mp, self.cap) else {
                                continue;
                            };
                            let copies = a.copies | b.copies;
                            if !blocks.iter().all(|other| {
                                // Remaining blocks must be separable from this
                                // enclosure on some axis (Bounds.forced_axis_of_minima).
                                other.copies & copies != 0
                                    || (0..D)
                                        .any(|k| min_size[k] <= self.cap[k] - other.min_size[k])
                            }) {
                                continue;
                            }
                            best_pair = Some(Join {
                                score,
                                pair: [i, j],
                                node: Node {
                                    left: a.node,
                                    right: b.node,
                                    ra,
                                    rb,
                                    axis: axis as u8,
                                    offset: sb[axis],
                                },
                                parent: Block {
                                    size,
                                    min_size,
                                    volume: total,
                                    mask: mp,
                                    fit_rot,
                                    node: next_node,
                                    copies,
                                },
                                loss,
                            });
                        }
                    }
                }
                if let Some(join) = best_pair {
                    let rank = choices.partition_point(|old| !join.better(old));
                    choices.truncate(width - 1);
                    choices.insert(rank, join);
                }
            }
        }
        for Join { pair: [i, j], node, parent, loss, .. } in choices {
            let b = blocks[j];
            blocks[j] = parent;
            blocks.swap(i, last);
            self.nodes.push(node);
            let success = self.combine(&mut blocks[..last], spare - loss, order, width);
            self.nodes.pop();
            blocks.swap(i, last);
            blocks[j] = b;
            if success {
                return true;
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_masks_and_copy_counts_have_hard_limits() {
        assert!(assignments(&[2], 0, 2, |&n| n, |_| ()).is_none());
        for n in [0, 1, 33] {
            assert!(layout([32, 1], std::iter::repeat_n(([1, 1], 1), n), 0, true).is_none());
        }
        let (placements, _) =
            layout([32, 1], std::iter::repeat_n(([1, 1], 1), 32), 0, true).expect("32 leaves");
        let mut columns: Vec<_> = placements.into_iter().map(|(p, _)| p[0]).collect();
        columns.sort_unstable();
        assert_eq!(columns, (0..32).collect::<Vec<_>>());
    }

    #[test]
    fn uniform_rows_need_no_label_table_even_at_the_copy_limit() {
        let copies = 1 << 15;
        let rows = [copies * 31, copies];
        let plan = assignments(&rows, copies, 32, |&n| n, |_| ()).expect("uniform rows");
        assert!(!plan.mixed());
        assert_eq!(plan.groups(rows.into_iter()).collect::<Vec<_>>(), [(0, 31), (1, 1)]);
    }

    #[test]
    fn split_labels_follow_slots_in_placement_order() {
        let rows = [(0, 1), (1, 3), (0, 4), (0, 1)];
        let plan = assignments(&rows, 3, 3, |d| d.1, |d| d.0).expect("split rows");
        let groups = plan.groups(rows.iter().map(|d| d.1)).collect::<Vec<_>>();
        assert_eq!(groups, [(0, 1), (2, 1), (1, 1)]);
        let order = [2, 0, 1];
        let first = order.map(|i| groups[i].0).to_vec();
        let layouts = plan.layouts(first, order.into_iter(), |p, row| *p = row);
        assert_eq!(layouts, [(0, vec![1, 0, 2]), (0, vec![1, 2, 2]), (0, vec![1, 2, 3])]);
        assert!(assignments(&rows, 3, 3, |d| d.1, |d| *d).is_none());
    }

    #[test]
    fn face_score_matches_wide_division_at_both_limits() {
        fn check<const D: usize>(cap: [u32; D], size: [u32; D]) {
            for axis in 0..D {
                let old = |s: [u32; D]| u128::from(volume(s) / u64::from(s[axis]));
                let score = (face(size, axis) << 32) / face(cap, axis);
                assert_eq!(u128::from(score), (old(size) << 32) / old(cap));
            }
        }
        check([u32::MAX; 2], [u32::MAX, u32::MAX - 1]);
        check([1 << 15; 3], [1 << 15, 1 << 15, 1777]);
    }

    #[test]
    fn rotation_group_tables_satisfy_composition_and_inverse_laws() {
        let sample = [11u32, 23, 37];
        for a in 0..6u8 {
            assert_eq!(apply::<3>(compose::<3>(a, inverse::<3>(a)), sample), sample);
            assert_eq!(apply::<3>(compose::<3>(inverse::<3>(a), a), sample), sample);
            for b in 0..6u8 {
                assert_eq!(
                    apply::<3>(compose::<3>(a, b), sample),
                    apply::<3>(a, apply::<3>(b, sample))
                );
            }
        }
    }

    #[test]
    fn block_join_is_invariant_under_legal_input_reorientations() {
        let cap = [12, 10, 8];
        let base = [([6, 5, 8], 0b111111u8), ([6, 5, 8], 0b100001u8), ([5, 10, 7], 0b000001u8)];
        let (orig, orig_visits) = layout(cap, base.into_iter(), 130, false).expect("orig");
        let rotated = [([8, 6, 5], 0b111111u8), ([8, 5, 6], 0b100001u8), ([5, 10, 7], 0b000001u8)];
        let (rot, rot_visits) = layout(cap, rotated.into_iter(), 130, false).expect("rotated");
        assert_eq!(orig_visits, rot_visits);
        for (i, ((p1, o1), (p2, o2))) in orig.into_iter().zip(rot).enumerate() {
            assert_eq!(p1, p2);
            assert_eq!(apply::<3>(o1, base[i].0), apply::<3>(o2, rotated[i].0));
        }
        // Top-down declines when rotatable pieces are present.
        assert!(layout(cap, base.into_iter(), 130, true).is_none());
        // Empty mask or oversized leaf declines cleanly.
        assert!(
            layout(cap, [([4, 4, 4], 0u8), ([4, 4, 4], 1u8)].into_iter(), 999, false).is_none()
        );
        assert!(
            layout(cap, [([13, 13, 13], 0b111111u8), ([1, 1, 1], 1u8)].into_iter(), 999, false)
                .is_none()
        );
        // Non-subgroup masks and mixed ALL/fixed pairs exercise full symmetry branches.
        let custom = [([6, 4, 5], 0b001001u8), ([4, 6, 5], 0b000011u8), ([5, 4, 6], 0b111111u8)];
        assert!(layout([12, 10, 10], custom.into_iter(), 800, false).is_some());
        // Overflowing sum and incompatible remaining block prune cleanly.
        assert!(
            layout([10, 10, 10], [([6, 8, 10], 1), ([7, 7, 10], 1)].into_iter(), 500, false)
                .is_none()
        );
        assert!(
            layout([10, 10], [([6, 5], 1), ([5, 6], 1), ([6, 6], 1)].into_iter(), 100, false)
                .is_none()
        );
        // Top-down skips a cut that forces every remaining block onto one side,
        // and respects its visit budget, reserve sharing, and memoization on dense 2D misses.
        let forced =
            [([8, 4, 4], 1), ([3, 6, 6], 1), ([3, 6, 6], 1), ([3, 6, 6], 1), ([3, 6, 6], 1)];
        assert!(layout([10, 10, 10], forced.into_iter(), 440, true).is_none());
        let dense_2d = [
            ([37, 29], 1),
            ([35, 31], 1),
            ([33, 27], 1),
            ([31, 25], 1),
            ([29, 23], 1),
            ([27, 21], 1),
            ([25, 19], 1),
            ([23, 19], 1),
            ([21, 17], 1),
            ([19, 17], 1),
            ([17, 15], 1),
            ([15, 15], 1),
            ([14, 14], 1),
            ([13, 13], 1),
        ];
        assert!(layout([88, 88], dense_2d.into_iter(), 500, true).is_none());
        // Deficit pruning rejects a 2D subset whose reachable lengths leave too much area.
        assert!(
            layout(
                [11, 11],
                [([6, 6], 1), ([6, 6], 1), ([4, 6], 1), ([4, 5], 1)].into_iter(),
                5,
                true
            )
            .is_none()
        );
        // Non-subgroup masks with repeated dimensions stay orientation-invariant.
        let (a_res, a_vis) =
            layout([2, 3, 2], [([1, 2, 3], 3), ([1, 1, 2], 13)].into_iter(), 4, false)
                .expect("a_res");
        let (b_res, b_vis) =
            layout([2, 3, 2], [([1, 2, 3], 3), ([1, 2, 1], 19)].into_iter(), 4, false)
                .expect("b_res");
        assert_eq!(a_vis, b_vis);
        assert_eq!(apply::<3>(a_res[1].1, [1, 1, 2]), apply::<3>(b_res[1].1, [1, 2, 1]));
        // 2D squares do not lock merged blocks when joined with a rotatable rectangle.
        let sq = [([7, 7], 1), ([3, 3], 1), ([4, 4], 1), ([2, 3], 3)];
        let (sq_res, _) = layout([7, 12], sq.into_iter(), 4, false).expect("rotated square block");
        assert!(sq_res[..3].iter().all(|&(_, rot)| rot == 0));
        // Cubes with ALL or XYZ both have one distinct size and permit top-down search.
        let cubes = [([4, 4, 4], 0b111111), ([4, 4, 4], 1)];
        assert!(layout([8, 4, 4], cubes.into_iter(), 0, true).is_some());
    }
}
