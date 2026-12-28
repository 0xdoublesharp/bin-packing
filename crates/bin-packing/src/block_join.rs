//! Assemble a slicing layout from the bottom up. A join may waste space
//! on both transverse axes. Gaps are charged once, when the smaller
//! bounding blocks are replaced by their enclosure (BoxRecovery.budget).

mod split;

// Each slot in a layout must have one identical physical piece for
// every bin. Keep the actual source indices, even when labels differ.
// BoxRecovery.split_copies and BoxRecovery.assign_slots.
pub(crate) fn assignments<T, K: Eq>(
    rows: &[T],
    copies: usize,
    max_slots: usize,
    quantity: impl Fn(&T) -> usize,
    shape: impl Fn(&T) -> K,
) -> Option<Vec<usize>> {
    if copies == 0 || rows.len() > max_slots.saturating_mul(copies) {
        return None;
    }
    let total: usize = rows.iter().map(&quantity).sum();
    if !total.is_multiple_of(copies) || !(2..=max_slots).contains(&(total / copies)) {
        return None;
    }
    if rows.iter().all(|d| quantity(d).is_multiple_of(copies)) {
        return Some(
            rows.iter()
                .enumerate()
                .flat_map(|(i, d)| std::iter::repeat_n(i, quantity(d)))
                .collect(),
        );
    }
    let key = |i: usize| shape(&rows[i]);
    let first = key(0);
    if !rows
        .iter()
        .filter(|d| shape(d) == first)
        .map(&quantity)
        .sum::<usize>()
        .is_multiple_of(copies)
    {
        return None;
    }
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (i, d) in rows.iter().enumerate() {
        if quantity(d) == 0 {
            continue;
        }
        let slot = groups.iter().position(|g| key(g[0]) == key(i)).unwrap_or(groups.len());
        if slot == groups.len() {
            if slot == max_slots {
                return None;
            }
            groups.push(Vec::new());
        }
        groups[slot].extend(std::iter::repeat_n(i, quantity(d)));
    }
    groups.iter().all(|g| g.len().is_multiple_of(copies)).then(|| groups.concat())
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
                            let mut face = 1;
                            let mut contact = 1;
                            for (k, &extent) in size.iter().enumerate() {
                                if k != axis {
                                    face *= u64::from(extent);
                                    contact *= u64::from(a.size[k].min(b.size[k]));
                                }
                            }
                            [face - contact, face]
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
                let mut leaves = a.copies;
                while leaves != 0 {
                    self.positions[leaves.trailing_zeros() as usize][axis] += b.size[axis];
                    leaves &= leaves - 1;
                }
                return true;
            }
        }
        false
    }
}
