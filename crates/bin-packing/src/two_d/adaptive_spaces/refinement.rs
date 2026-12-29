//! Bounded repairs for complete single-stock slicing layouts with at most 128 pieces.
//! A search state may leave parts out temporarily. Only complete improvements
//! are returned to the caller.

use super::{
    MaterializedSheets, NO_NODE, RepairAttempt, Rr2DConfig, RrMove, RrScratch, SlicingTree2D,
    TwoDProblem, area_u64, goal_driven_rr_2d, materialize_placements, try_insert,
};
use rand::{Rng, SeedableRng, rngs::SmallRng};
use std::cmp::Reverse;

type RepairResult = (Option<MaterializedSheets>, usize, usize);

pub(super) fn repair(
    problem: &TwoDProblem,
    seed: u64,
    cfg: &Rr2DConfig<'_>,
    layouts: &MaterializedSheets,
    rows: &[Vec<usize>],
) -> RepairResult {
    let target = layouts.len().saturating_sub(1);
    let count = rows.iter().map(Vec::len).sum::<usize>();
    if target == 0 || count > 128 || !cfg.guillotine {
        return (None, 0, 0);
    }
    // Destroying a whole sheet is disruptive when it holds many small parts.
    if count >= 10 * target {
        return partial_repair(problem, seed, cfg, target, 12_000, 24_000_000);
    }
    // First use ordinary monotone acceptance with longer searches. Then
    // allow a temporary increase in leftover weight, always measured from
    // the best state so far so that the permitted drift cannot accumulate.
    let mut iterations = 0;
    let mut probes = 0;
    // Use raw sheet area as a fixed heuristic scale. This is a score
    // increment, not a percentage of the transformed part weights.
    let allowance = u128::from(area_u64(cfg.cap_w, cfg.cap_h)) / 100;
    for (half_runs, margin) in [(7, 0), (6, allowance)] {
        for pass in 0..2 {
            let attempt = RepairAttempt {
                seed: seed.wrapping_add(8 + pass) ^ (1_u64 << 62),
                half_runs,
                margin,
            };
            let (result, steps, cost) =
                goal_driven_rr_2d(problem, attempt, cfg, layouts, rows.to_vec());
            iterations += steps;
            probes += cost;
            if result.is_some() {
                return (result, iterations, probes);
            }
        }
    }
    (None, iterations, probes)
}

impl SlicingTree2D {
    /// Copy the surviving subtree in postorder and collapse unary joins.
    /// The recursion depth is bounded by the 128 physical copies in this pass.
    /// O(nodes) time and space, including the following top-down slack pass.
    fn prune_into(
        &self,
        id: u32,
        dst: &mut Self,
        pool: &mut Vec<usize>,
        rng: &mut SmallRng,
        rate: u32,
    ) -> u32 {
        if id == NO_NODE {
            return NO_NODE;
        }
        let mut m = self.meta[id as usize];
        let mut g = self.hot[id as usize];
        m.live_pos = NO_NODE;
        m.parent = NO_NODE;
        if m.axis == u8::MAX {
            if rng.next_u32() % 100 < rate {
                pool.push(m.row as usize);
                return NO_NODE;
            }
            dst.used_area += area_u64(g.w, g.h);
        } else {
            m.left = self.prune_into(m.left, dst, pool, rng, rate);
            m.right = self.prune_into(m.right, dst, pool, rng, rate);
            if m.left == NO_NODE {
                return m.right;
            }
            if m.right == NO_NODE {
                return m.left;
            }
            let l = dst.hot[m.left as usize];
            let r = dst.hot[m.right as usize];
            (g.w, g.h) =
                if m.axis == 0 { (l.w + r.w, l.h.max(r.h)) } else { (l.w.max(r.w), l.h + r.h) };
            let par = dst.hot.len() as u32;
            dst.meta[m.left as usize].parent = par;
            dst.meta[m.right as usize].parent = par;
        }
        dst.meta.push(m);
        dst.hot.push(g);
        (dst.hot.len() - 1) as u32
    }

    /// Removing a sibling can make a previously full node available again.
    fn restore_slack(&mut self) {
        if self.root == NO_NODE {
            return;
        }
        self.stack.clear();
        self.stack.push((self.root, self.cap_w, self.cap_h));
        while let Some((v, aw, ah)) = self.stack.pop() {
            self.hot[v as usize].aw = aw;
            self.hot[v as usize].ah = ah;
            self.live_add(v);
            let m = self.meta[v as usize];
            if m.axis == u8::MAX {
                continue;
            }
            let l = self.hot[m.left as usize];
            let r = self.hot[m.right as usize];
            if m.axis == 0 {
                self.stack.push((m.left, aw - r.w, ah));
                self.stack.push((m.right, aw - l.w, ah))
            } else {
                self.stack.push((m.left, aw, ah - r.h));
                self.stack.push((m.right, aw, ah - l.h))
            }
        }
    }
}

/// Search directly on one fewer sheet, keeping groups of pieces together
/// between attempts. Late acceptance compares against the state 32 moves
/// ago. Failed repairs and probe exhaustion provide no evidence of infeasibility.
fn partial_repair(
    problem: &TwoDProblem,
    seed: u64,
    cfg: &Rr2DConfig<'_>,
    target: usize,
    limit: usize,
    probes: usize,
) -> RepairResult {
    let make = || {
        (0..target)
            .map(|_| SlicingTree2D::new(cfg.cap_w, cfg.cap_h, cfg.min_w, cfg.min_h))
            .collect::<Vec<_>>()
    };
    let mut current = make();
    let mut trial = make();
    let mut left = Vec::<usize>::new();
    let mut pool = Vec::new();
    let mut order = Vec::new();
    let mut best = u128::MAX;
    let mut best_iter = 0;
    let mut history = [u128::MAX; 32];
    let mut cur_cost = u128::MAX;
    let mut scratch = RrScratch {
        rng: SmallRng::seed_from_u64(seed),
        budget: probes,
        out: Vec::new(),
        left: Vec::new(),
    };
    for it in 0..limit {
        pool.clear();
        if it == 0 || it - best_iter >= 5000 {
            best = u128::MAX;
            best_iter = it;
            cur_cost = u128::MAX;
            history.fill(u128::MAX);
            for (row, d) in problem.demands.iter().enumerate() {
                pool.extend(std::iter::repeat_n(row, d.quantity));
            }
            for t in &mut trial {
                t.clear()
            }
        } else {
            pool.extend_from_slice(&left);
            let pct = [5, 8, 14, 20, 30][(scratch.rng.next_u32() % 5) as usize];
            let anchor = (scratch.rng.next_u32() as usize) % target;
            for (i, (t, dst)) in current.iter().zip(&mut trial).enumerate() {
                dst.clear();
                // A saved trial has at least one unplaced part, and
                // try_insert always accepts a fitting shape on an empty
                // sheet. Thus every saved sheet has a root.
                let rate = if i == anchor && target > 2 { pct * 2 } else { pct };
                dst.root = t.prune_into(t.root, dst, &mut pool, &mut scratch.rng, rate);
                dst.restore_slack();
            }
            if pool.len() == left.len() {
                continue;
            }
        }
        order.clear();
        let mode = scratch.rng.next_u32() % 7;
        for &row in &pool {
            let s = &cfg.shapes[row];
            let base = match mode {
                0 => u64::from(s.width),
                1 => u64::from(s.height),
                2 => u64::from(s.max_side),
                3 | 4 => s.area,
                _ => s.sqrt_area,
            };
            let key = u128::from(base) * u128::from(750 + scratch.rng.next_u32() % 501);
            order.push((Reverse(key), row));
        }
        order.sort_unstable();
        pool.clear();
        let rule = match scratch.rng.next_u32() % 8 {
            0 => 1,
            1 => 2,
            2 => 3,
            _ => 0,
        };
        let mv = RrMove { k: target, rule, blink: false };
        let ptr = it % history.len();
        let allowed = history[ptr].max(cur_cost);
        history[ptr] = cur_cost;
        let mut cost = 0;
        for &(_, row) in &order {
            let Some(inserted) = try_insert(&mut trial, cfg, row, mv, &mut scratch) else {
                return (None, it + 1, probes - scratch.budget);
            };
            if !inserted {
                cost += u128::from(cfg.shapes[row].area);
                pool.push(row);
                if cost > allowed {
                    break;
                }
            }
        }
        if pool.is_empty() {
            let mut bins = Vec::new();
            for t in &mut trial {
                if t.root != NO_NODE {
                    let mut placed = Vec::new();
                    t.emit(&mut placed);
                    bins.push(placed);
                }
            }
            return (
                Some(materialize_placements(problem, cfg.kerf, bins)),
                it + 1,
                probes - scratch.budget,
            );
        }
        if cost <= allowed {
            cur_cost = cost;
            std::mem::swap(&mut trial, &mut current);
            std::mem::swap(&mut pool, &mut left);
            if cost < best {
                best = cost;
                best_iter = it
            }
        }
    }
    (None, limit, probes - scratch.budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::RectDemand2D;

    #[test]
    fn interrupted_partial_repairs_do_not_emit_incomplete_sheets() {
        let p = TwoDProblem {
            sheets: vec![],
            demands: vec![RectDemand2D {
                name: "tile".into(),
                width: 3,
                height: 3,
                quantity: 30,
                can_rotate: false,
            }],
        };
        let (shapes, min_w, min_h) = super::super::fitting_shapes(&p, 0, 8, 8).expect("fits");
        let cfg = Rr2DConfig {
            cap_w: 8,
            cap_h: 8,
            min_w,
            min_h,
            kerf: 0,
            guillotine: true,
            lower: 1,
            shapes: &shapes,
            probe_budget: 1000,
        };
        let (empty, iterations, probes) = partial_repair(&p, 2, &cfg, 3, 100, 0);
        assert!(empty.is_none());
        assert_eq!((iterations, probes), (1, 0));
        let (empty, iterations, probes) = partial_repair(&p, 2, &cfg, 3, 100, 100_000);
        assert!(empty.is_none());
        assert_eq!(iterations, 100);
        assert!(probes > 0 && probes < 100_000);
        let mut tree = SlicingTree2D::new(8, 8, 3, 3);
        tree.restore_slack();
        assert!(tree.live.is_empty());
        let mut dst = SlicingTree2D::new(8, 8, 3, 3);
        let mut pool = vec![0];
        let mut rng = SmallRng::seed_from_u64(7);
        assert_eq!(tree.prune_into(tree.root, &mut dst, &mut pool, &mut rng, 100), NO_NODE);
        assert_eq!(pool, [0]);
        assert!(dst.hot.is_empty());
    }
}
