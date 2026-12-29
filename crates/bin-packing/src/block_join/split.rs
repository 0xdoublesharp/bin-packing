//! A second construction for dense slicing layouts. Split the available
//! stock first, assign whole blocks to the two children and recurse.
//! Exact complementary spans and absolute leaf origins implement
//! BoxRecovery.partition. Only failures are memoized, never coordinates.
use super::{Block, face, volume};
use crate::axis::{bits, deficit};
use std::collections::HashSet;

const LIMIT: usize = 1 << 15;

pub(super) fn search<const D: usize>(
    cap: [u32; D],
    mut blocks: Vec<Block<D>>,
) -> Option<(Vec<[u32; D]>, usize)> {
    blocks.sort_unstable_by_key(|b| std::cmp::Reverse(b.volume));
    let n = blocks.len();
    let all = u32::MAX >> (u32::BITS as usize - n);
    let mut solver = Splitter {
        items: &blocks,
        origins: vec![[0; D]; n],
        left: LIMIT,
        missed: HashSet::new(),
        share: false,
    };
    if solver.pack(cap, all, [0; D]) {
        return Some((solver.origins, LIMIT - solver.left));
    }
    // A complete traversal already considered all proposed cuts. On
    // exhaustion, divide a second budget across competing positions.
    if solver.left != 0 {
        return None;
    }
    solver.share = true;
    solver.missed.clear();
    solver.left = LIMIT;
    solver.pack(cap, all, [0; D]).then_some((solver.origins, 2 * LIMIT - solver.left))
}

struct Splitter<'a, const D: usize> {
    items: &'a [Block<D>],
    origins: Vec<[u32; D]>,
    left: usize,
    share: bool,
    missed: HashSet<(u32, [u32; D])>,
}

#[derive(Clone, Copy)]
struct Division {
    sides: [u32; 2],
    room: [u64; 2],
    free: u32,
    strips: [[u32; 2]; 2],
}

impl<const D: usize> Splitter<'_, D> {
    fn pack(&mut self, cap: [u32; D], mask: u32, origin: [u32; D]) -> bool {
        if mask.is_power_of_two() {
            let item = self.items[mask.trailing_zeros() as usize];
            self.origins[item.copies.trailing_zeros() as usize] = origin;
            return true;
        }
        if self.left == 0 || self.missed.contains(&(mask, cap)) {
            return false;
        }
        self.left -= 1;
        // Each row and column of a fixed sheet uses a subset of the
        // remaining lengths. Even the best such row repeated at every
        // height must have enough area (Contour.section_projection).
        // Residues only relax the test on spans of 128 and above.
        if D == 2 {
            let mut rays = [1u128; 2];
            let mut load = 0;
            for i in bits(mask) {
                let item = self.items[i];
                load += item.volume;
                for (k, ray) in rays.iter_mut().enumerate() {
                    *ray |= ray.rotate_left(item.size[k]);
                }
            }
            for (k, ray) in rays.iter().enumerate() {
                let gap = deficit(*ray, cap[k]);
                if load > u64::from(cap[k] - gap) * u64::from(cap[1 - k]) {
                    self.missed.insert((mask, cap));
                    return false;
                }
            }
        }
        // Candidate cuts align a leaf to either side of a stock face.
        // Favor large contact areas. Only the ordering uses this score.
        let mut cuts = Vec::new();
        for (k, &span) in cap.iter().enumerate() {
            let max = bits(mask).map(|i| self.items[i].size[k]).max().unwrap_or(span);
            let allowed = (span / 2).min(span - max);
            if allowed == 0 {
                continue;
            }
            let area = face(cap, k);
            for i in bits(mask) {
                let a = self.items[i];
                let cut = a.size[k].min(span - a.size[k]);
                // All spans are positive and allowed > 0 implies max < span.
                if cut <= allowed {
                    let score = (face(a.size, k) << 32) / area;
                    cuts.push((std::cmp::Reverse(score), k, cut));
                }
            }
        }
        cuts.sort_unstable();
        let mut stack = Vec::new();
        for (at, &(_, k, cut)) in cuts.iter().enumerate() {
            if self.left == 0 {
                return false;
            }
            if cuts[..at].iter().any(|&(_, d, c)| k == d && c == cut) {
                continue;
            }
            self.left -= 1;
            let mut parts = [cap; 2];
            parts[0][k] = cut;
            parts[1][k] -= cut;
            // Keep part of the budget for other cut positions. For
            // short branches, allow a full descent (Contour.sweep_share).
            let reserve = if self.share && self.left > LIMIT / 16 { self.left * 2 / 3 } else { 0 };
            self.left -= reserve;
            let found = self.divide(parts, k, mask, origin, &mut stack);
            self.left += reserve;
            if found {
                return true;
            }
        }
        self.missed.insert((mask, cap));
        false
    }

    fn assign(&self, cap: [u32; D], mut plan: Division, i: usize, side: usize) -> Option<Division> {
        let a = self.items[i];
        // In a sheet, all parts wider than half must stack vertically,
        // and conversely for tall parts (Bounds.forced_axis_of_self,
        // Bounds.forced_axis_count with unit depth). Charge these two
        // independent lengths before scanning the other parts.
        if D == 2 {
            for k in 0..2 {
                if a.size[1 - k] > cap[1 - k] / 2 {
                    plan.strips[side][k] = plan.strips[side][k].checked_sub(a.size[k])?;
                }
            }
        }
        if a.volume > plan.room[side]
            || bits(plan.sides[side])
                .any(|j| (0..D).all(|k| a.size[k] > cap[k] - self.items[j].size[k]))
        {
            return None;
        }
        plan.sides[side] |= 1 << i;
        plan.room[side] -= a.volume;
        plan.free ^= 1 << i;
        Some(plan)
    }

    fn divide(
        &mut self,
        cap: [[u32; D]; 2],
        axis: usize,
        mask: u32,
        origin: [u32; D],
        stack: &mut Vec<Division>,
    ) -> bool {
        // The longer child fits every remaining item individually.
        // Force oversize pieces into it before branching on smaller ones.
        let mut root = Division {
            sides: [0; 2],
            room: cap.map(volume),
            free: mask,
            strips: cap.map(|s| [s[0], s[1]]),
        };
        // At a symmetric cut every leaf fits either half because the cut
        // is bounded by span - max. Fix only the first leaf to the left
        // to avoid exploring both translations of the same partition.
        let symmetric = cap[0] == cap[1];
        let side = usize::from(!symmetric);
        for i in bits(mask) {
            if symmetric || self.items[i].size[axis] > cap[0][axis] {
                let Some(next) = self.assign(cap[side], root, i, side) else { return false };
                root = next;
                if symmetric {
                    break;
                }
            }
        }
        if root.free == 0 {
            return false;
        }
        // Sibling cuts reuse capacity. A budget stop can leave pending plans.
        stack.clear();
        stack.push(root);
        while let Some(plan) = stack.pop() {
            if self.left == 0 {
                return false;
            }
            self.left -= 1;
            if plan.free != 0 {
                let i = plan.free.trailing_zeros() as usize;
                for side in [1, 0] {
                    if let Some(next) = self.assign(cap[side], plan, i, side) {
                        stack.push(next);
                    }
                }
            } else if !plan.sides.contains(&0) {
                let mut right = origin;
                right[axis] += cap[0][axis];
                if self.pack(cap[0], plan.sides[0], origin)
                    && self.pack(cap[1], plan.sides[1], right)
                {
                    return true;
                }
            }
        }
        false
    }
}
