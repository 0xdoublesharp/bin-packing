//! Assemble a slicing layout from the bottom up. A join may waste space
//! on both transverse axes. Gaps are charged once, when the smaller
//! bounding blocks are replaced by their enclosure (BoxRecovery.budget).

use crate::axis::bits;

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

#[derive(Clone, Copy)]
struct Block<const D: usize> {
    size: [u32; D],
    volume: u64,
    copies: u32,
}

#[derive(Clone, Copy)]
enum Order {
    Fraction,
    Absolute,
    Face,
}

struct Join<const D: usize> {
    pair: [usize; 2],
    axis: usize,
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
        order.then(other.parent.volume.cmp(&self.parent.volume)).is_lt()
    }
}

struct Search<const D: usize> {
    cap: [u32; D],
    positions: Vec<[u32; D]>,
    visits: usize,
    limit: usize,
}

/// For a fixed orientation of each part, try to build a tree of
/// through-cuts. The mask identifies individual leaves, even when
/// their labels or extents coincide. A miss has no effect on bounds.
pub(crate) fn layout<const D: usize>(
    cap: [u32; D],
    sizes: impl ExactSizeIterator<Item = [u32; D]>,
    spare: u64,
    top_down: bool,
) -> Option<(Vec<[u32; D]>, usize)> {
    let n = sizes.len();
    if !(2..=u32::BITS as usize).contains(&n) {
        return None;
    }
    let mut blocks: Vec<_> = sizes
        .enumerate()
        .map(|(row, size)| Block { size, volume: volume(size), copies: 1 << row })
        .collect();
    if top_down {
        return split::search(cap, blocks);
    }
    // A greedy pass inspects at most (n³ - n) / 6 pairs. Share a
    // separate fixed reserve across all alternatives on a miss.
    let pass = (n * n * n - n) / 6;
    let mut search = Search { cap, positions: vec![[0; D]; n], visits: 0, limit: 3 * pass + 2048 };
    // Fractional loss avoids burying small parts in much larger blocks.
    // Absolute loss provides a second ordering when space is tight.
    (search.combine(&mut blocks, spare, Order::Fraction, 1)
        || search.combine(&mut blocks, spare, Order::Absolute, 1)
        || search.combine(&mut blocks, spare, Order::Face, 1)
        || search.combine(&mut blocks, spare, Order::Fraction, 4))
    .then_some((search.positions, search.visits))
}

impl<const D: usize> Search<D> {
    fn combine(&mut self, blocks: &mut [Block<D>], spare: u64, order: Order, width: usize) -> bool {
        let last = blocks.len() - 1;
        if last == 0 {
            return true;
        }
        let work = last * blocks.len() / 2;
        if self.visits + work > self.limit {
            return false;
        }
        self.visits += work;
        let mut choices: Vec<Join<D>> = Vec::with_capacity(width);
        for (i, &a) in blocks.iter().enumerate() {
            for (j, &b) in blocks[..i].iter().enumerate() {
                for axis in 0..D {
                    if a.size[axis] > self.cap[axis] - b.size[axis] {
                        continue;
                    }
                    let mut size = std::array::from_fn(|k| a.size[k].max(b.size[k]));
                    size[axis] = a.size[axis] + b.size[axis];
                    let total = volume(size);
                    let loss = enclosure_loss(total, a.volume, b.volume);
                    if loss > spare {
                        continue;
                    }
                    let score = match order {
                        Order::Fraction => [loss, total],
                        Order::Absolute => [loss, 1],
                        // Maximize the fraction of the two faces in contact.
                        // This avoids absorbing a thin but poorly matched part.
                        Order::Face => {
                            let overlap: [u32; D] =
                                std::array::from_fn(|k| a.size[k].min(b.size[k]));
                            let area = face(size, axis);
                            [area - face(overlap, axis), area]
                        }
                    };
                    let join = Join {
                        score,
                        pair: [i, j],
                        axis,
                        parent: Block { size, volume: total, copies: a.copies | b.copies },
                        loss,
                    };
                    let rank = choices.partition_point(|old| !join.better(old));
                    if rank < width
                        && blocks.iter().all(|b| {
                            // Remaining blocks must be separable from this
                            // enclosure on some axis (Bounds.incompatible_bins).
                            b.copies & join.parent.copies != 0
                                || (0..D).any(|k| size[k] <= self.cap[k] - b.size[k])
                        })
                    {
                        choices.truncate(width - 1);
                        choices.insert(rank, join);
                    }
                }
            }
        }
        for Join { pair: [i, j], axis, parent, loss, .. } in choices {
            let (a, b) = (blocks[i], blocks[j]);
            blocks[j] = parent;
            blocks.swap(i, last);
            let success = self.combine(&mut blocks[..last], spare - loss, order, width);
            blocks.swap(i, last);
            blocks[j] = b;
            if success {
                // Only commit offsets for a complete tree. Translating a
                // child adds to all its descendants (BoxRecovery.Tree.emit).
                for i in bits(a.copies) {
                    self.positions[i][axis] += b.size[axis];
                }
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
            assert!(layout([32, 1], std::iter::repeat_n([1, 1], n), 0, true).is_none());
        }
        let (positions, _) =
            layout([32, 1], std::iter::repeat_n([1, 1], 32), 0, true).expect("32 leaves");
        let mut columns: Vec<_> = positions.into_iter().map(|p| p[0]).collect();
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
}
