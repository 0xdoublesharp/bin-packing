//! Factor the exhaustive orientation sweep into shared MaxRects prefixes.
//! On one stock, a fixed part always makes the same move on a given sheet.
//! A node represents one sheet, so even unrelated branches can reuse a move.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::{
    FreeBounds, MaxRectsStrategy, Oriented, Rect, SheetState, build_candidate, carved_free_rects,
    compare_candidates, min_side_for,
};
use crate::two_d::{TwoDProblem, drops::usable_drop_metrics_rects, model::effective_bounds};

// Costs are identical at a given sheet count. The last key restores the
// original traversal's earliest mask even though branching follows area order.
type Rank = (usize, u64, Reverse<u64>, Reverse<u128>, usize);
type Fit = (u64, u32, u32);

const CACHE_NODES: usize = 4096;
const CACHE_GEOMETRY: usize = 262_144;

#[derive(Clone, Copy)]
enum Edge {
    Unknown,
    Blocked,
    Fits { score: Fit, rect: Rect, child: Option<usize> },
}

struct Node {
    // Each cached state has exactly one incoming transition. Many sheets
    // can point to the state, but only this edge needs clearing on eviction.
    incoming: (usize, usize),
    sheet: SheetState,
    placed: Vec<Rect>,
    waste: u64,
    drops: Option<(u64, u128)>,
    edges: Vec<Edge>,
}

#[derive(Clone, Copy)]
struct SuffixBounds {
    area: u128,
    min_area: u64,
    min_short: u32,
    min_long: u32,
    next_area: u64,
    next_short: u32,
    next_long: u32,
}

/// Outcome of an incumbent-pruned sheet-count improvement search in `rotation_tree`.
pub(in crate::two_d) enum ImprovementSearch {
    Found(usize),
    ProvedNone,
    Unsupported,
}

struct Tree<'a> {
    problem: &'a TwoDProblem,
    min_side: u32,
    sheet_area: u64,
    edge_relief: bool,
    suffix: Vec<SuffixBounds>,
    nodes: Vec<Node>,
    remaining: usize,
    best: Option<Rank>,
    /// When set, search strictly for fewer sheets than `strict_cap + 1` (skipping
    /// drop computation on ties) and stop immediately upon reaching `stop_at`.
    strict_cap: Option<usize>,
    stop_at: usize,
    stopped: bool,
}

impl Tree<'_> {
    // Cache the best free rectangle including the original free-index tie.
    // One column per (row, orientation). Failed fits are cached as well.
    fn score(&mut self, id: usize, col: usize, item: Oriented) -> Option<Fit> {
        let node = &mut self.nodes[id];
        let edge = &mut node.edges[col];
        if matches!(edge, Edge::Unknown) {
            let item_area = u64::from(item.width) * u64::from(item.height);
            if (!self.edge_relief && node.waste < item_area)
                || !node.sheet.bounds.permits_oriented(item.width, item.height)
            {
                *edge = Edge::Blocked;
                return None;
            }
            let strategy = MaxRectsStrategy::BestAreaFit;
            let winner = node
                .sheet
                .free_rects
                .iter()
                .enumerate()
                .filter(|(_, r)| r.fits(item.width, item.height))
                .map(|(i, _)| build_candidate(strategy, self.problem, &node.sheet, 0, i, item))
                .min_by(|a, b| compare_candidates(strategy, a, b));
            *edge = winner.map_or(Edge::Blocked, |c| Edge::Fits {
                score: (c.area_waste, c.short_side_fit, c.long_side_fit),
                rect: Rect { x: c.x, y: c.y, width: c.width, height: c.height },
                child: None,
            });
        }
        match *edge {
            Edge::Fits { score, .. } => Some(score),
            _ => None,
        }
    }

    // Materialize an edge only if this sheet actually won the global comparison.
    fn advance(&mut self, id: usize, col: usize) -> Option<usize> {
        let next = self.nodes.len();
        let node = &mut self.nodes[id];
        let Edge::Fits { rect, child, .. } = &mut node.edges[col] else { return None };
        if let Some(idx) = *child {
            return Some(idx);
        }
        // Between two evictions a path adds at most one node per part.
        debug_assert!(next <= CACHE_NODES + 4096);
        let stock = &self.problem.sheets[0];
        let (w, h) = effective_bounds(stock);
        let free_rects =
            carved_free_rects(&node.sheet.free_rects, *rect, w, h, stock.kerf, min_side_for(stock));
        self.remaining = self.remaining.checked_sub(free_rects.len() + node.placed.len() + 1)?;
        let waste = node.waste.checked_sub(rect.on_sheet_area(stock))?;
        let mut placed = Vec::with_capacity(node.placed.len() + 1);
        placed.extend_from_slice(&node.placed);
        // Only physical geometry enters drop scoring. The ordinary MaxRects
        // replay recovers names, orientation flags and all reporting fields.
        placed.push(*rect);
        *child = Some(next);
        let edges = vec![Edge::Unknown; node.edges.len()];
        self.nodes.push(Node {
            incoming: (id, col),
            sheet: SheetState {
                stock_index: 0,
                bounds: FreeBounds::of(&free_rects),
                free_rects,
                placements: Vec::new(),
            },
            placed,
            waste,
            drops: None,
            edges,
        });
        Some(next)
    }

    // Sheet IDs live only on the current DFS path. If a completed branch
    // crosses the cache watermark, undo its new edges in reverse order.
    // Ancestors keep their states, and evicted moves can be recomputed.
    fn release(&mut self, start: usize) {
        if self.nodes.len() <= CACHE_NODES && self.remaining >= CACHE_GEOMETRY {
            return;
        }
        while self.nodes.len() > start {
            let Some(node) = self.nodes.pop() else { break };
            let (id, col) = node.incoming;
            self.remaining += node.sheet.free_rects.len() + node.placed.len();
            self.nodes[id].edges[col] = Edge::Unknown;
        }
    }

    // Once no old sheet can take another copy, every new sheet follows
    // the same path from node zero. Walk it once, repeat its final node,
    // and follow parent edges back to the partial last sheet. For q copies
    // this costs m MaxRects advances (including geometry copies on cache
    // misses), then O(q/m + m) ID operations for a sheet holding m copies.
    fn fresh(
        &mut self,
        ids: &mut Vec<usize>,
        copies: usize,
        col: usize,
        item: Oriented,
    ) -> Option<bool> {
        let max_allowed = self.strict_cap.or_else(|| self.best.map(|rank| rank.0));
        if max_allowed.is_some_and(|cap| ids.len() >= cap) {
            return Some(false);
        }
        let (mut id, mut filled) = (0, 0);
        while filled < copies && self.score(id, col, item).is_some() {
            id = self.advance(id, col)?;
            filled += 1;
        }
        if filled == 0 {
            return None;
        }
        let needed = copies.div_ceil(filled);
        if max_allowed.is_some_and(|cap| ids.len() + needed > cap) {
            return Some(false);
        }
        ids.extend(std::iter::repeat_n(id, copies / filled));
        let tail = copies % filled;
        if tail != 0 {
            for _ in tail..filled {
                id = self.nodes[id].incoming.0;
            }
            ids.push(id);
        }
        Some(true)
    }

    /// Exact lower-bound check:
    /// 1. Count only open sheets whose free bounds can still accommodate at least one
    ///    remaining item in `rows[depth..]`; prune if remaining area forces > `best_cnt`.
    /// 2. At `sheets.len() == best_cnt`, no new sheet may be opened: prune if no open
    ///    sheet can fit the next item, OR (when `kerf == 0`) if every open sheet's max
    ///    free rectangle area is already strictly below `best_largest` (since free-rect
    ///    areas can only shrink monotonically as more items are placed).
    fn can_reach_best(&self, depth: usize, sheets: &[usize]) -> bool {
        if self.stopped {
            return false;
        }
        if self.edge_relief {
            return true;
        }
        let (best_cnt, best_largest) = if let Some(cap) = self.strict_cap {
            (cap, 0u64)
        } else if let Some((cnt, _, Reverse(largest), _, _)) = self.best {
            (cnt, largest)
        } else {
            return true;
        };
        if sheets.len() > best_cnt {
            return false;
        }
        let rem = &self.suffix[depth];
        if rem.area == 0 {
            return true;
        }
        if sheets.len() == best_cnt {
            if self.strict_cap.is_none()
                && self.problem.sheets[0].kerf == 0
                && best_largest > 0
                && sheets.iter().all(|&id| {
                    let n = &self.nodes[id];
                    n.sheet.bounds.area < best_largest || n.waste < best_largest
                })
            {
                return false;
            }
            if !sheets.iter().any(|&id| {
                let n = &self.nodes[id];
                n.waste >= rem.next_area
                    && n.sheet.bounds.area >= rem.next_area
                    && n.sheet.bounds.short >= rem.next_short
                    && n.sheet.bounds.long >= rem.next_long
            }) {
                return false;
            }
        }
        let mut live_empty = 0u128;
        for &id in sheets {
            let node = &self.nodes[id];
            if node.waste >= rem.min_area
                && node.sheet.bounds.area >= rem.min_area
                && node.sheet.bounds.short >= rem.min_short
                && node.sheet.bounds.long >= rem.min_long
            {
                live_empty += u128::from(node.waste);
            }
        }
        let extra = rem.area.saturating_sub(live_empty).div_ceil(u128::from(self.sheet_area));
        (sheets.len() as u128) + extra <= best_cnt as u128
    }

    fn visit(
        &mut self,
        rows: &[(usize, usize)],
        depth: usize,
        mask: usize,
        sheets: &[usize],
    ) -> Option<()> {
        if self.stopped {
            return Some(());
        }
        let Some((&(i, bit), tail)) = rows.split_first() else {
            if let Some(cap) = self.strict_cap {
                if sheets.len() <= cap {
                    let waste: u64 = sheets.iter().map(|&id| self.nodes[id].waste).sum();
                    self.best = Some((sheets.len(), waste, Reverse(0), Reverse(0), mask));
                    if sheets.len() <= self.stop_at {
                        self.stopped = true;
                    } else {
                        self.strict_cap = Some(sheets.len().saturating_sub(1));
                    }
                }
                return Some(());
            }
            // Without kerf, every empty rectangle lies inside some free
            // rectangle. Each split preserves it in at least one child
            // and pruning removes only subsets. Equal sheet counts fix waste,
            // so a strict loss on largest offcut rules out the whole mask.
            if self.problem.sheets[0].kerf == 0
                && let Some((count, _, Reverse(best_largest), _, _)) = self.best
                && sheets.len() == count
            {
                // First evaluate ONLY sheets that could possibly match `best_largest`.
                // If none of them reaches `best_largest`, skip drop computation on the rest!
                let mut hit_largest = best_largest == 0;
                for &id in sheets {
                    let node = &mut self.nodes[id];
                    if node.waste < best_largest || node.sheet.bounds.area < best_largest {
                        continue;
                    }
                    let (area, _) = *node.drops.get_or_insert_with(|| {
                        usable_drop_metrics_rects(
                            &self.problem.sheets[0],
                            &node.placed,
                            self.min_side,
                        )
                    });
                    if area >= best_largest {
                        hit_largest = true;
                        break;
                    }
                }
                if !hit_largest {
                    return Some(());
                }
            }
            let (mut waste, mut largest, mut sum) = (0, 0, 0u128);
            for &id in sheets {
                let node = &mut self.nodes[id];
                waste += node.waste;
                if node.waste == 0 {
                    continue;
                }
                let (area, squared) = *node.drops.get_or_insert_with(|| {
                    usable_drop_metrics_rects(&self.problem.sheets[0], &node.placed, self.min_side)
                });
                largest = largest.max(area);
                sum = sum.saturating_add(squared);
            }
            let rank = (sheets.len(), waste, Reverse(largest), Reverse(sum), mask);
            if self.best.is_none_or(|best| rank < best) {
                self.best = Some(rank);
            }
            return Some(());
        };
        let row = &self.problem.demands[i];
        let stock = &self.problem.sheets[0];
        for rotated in [false, true] {
            if self.stopped {
                break;
            }
            if rotated && bit == 0 {
                continue;
            }
            let (width, height) =
                if rotated { (row.height, row.width) } else { (row.width, row.height) };
            if width > stock.width || height > stock.height {
                continue;
            }
            let item = Oriented { width, height, rotated };
            let col = 2 * i + usize::from(rotated);
            let start = self.nodes.len();
            let mut ids = sheets.to_vec();
            // During this run of identical copies, only the winning sheet
            // changes. Heap order includes sheet index, exactly as MaxRects.
            let mut queue: BinaryHeap<_> = sheets
                .iter()
                .enumerate()
                .filter_map(|(j, &id)| self.score(id, col, item).map(|score| Reverse((score, j))))
                .collect();
            let mut copies = row.quantity;
            while copies > 0 {
                let Some(Reverse((_, j))) = queue.pop() else { break };
                ids[j] = self.advance(ids[j], col)?;
                copies -= 1;
                if copies > 0
                    && let Some(score) = self.score(ids[j], col, item)
                {
                    queue.push(Reverse((score, j)));
                }
            }
            if (copies == 0 || self.fresh(&mut ids, copies, col, item)?)
                && self.can_reach_best(depth + 1, &ids)
            {
                self.visit(tail, depth + 1, if rotated { mask | bit } else { mask }, &ids)?;
            }
            self.release(start);
        }
        Some(())
    }
}

/// Return the winning assignment, or defer to the ordinary sweep. A feasible
/// orientation always exists for every row, and one sheet per piece suffices.
/// This makes partial masks dominated and allows sheet-count pruning. Bound
/// aggregate waste and cost up front so a complete mask cannot fail reporting.
pub(in crate::two_d) fn winning_mask(
    problem: &TwoDProblem,
    rotatable: &[usize],
    min_side: u32,
) -> Option<usize> {
    let [stock] = problem.sheets.as_slice() else { return None };
    if !(3..=16).contains(&rotatable.len()) || problem.demands.len() > 32 {
        return None;
    }
    let n: usize = problem.demands.iter().map(|r| r.quantity).sum();
    let area = u64::from(stock.width) * u64::from(stock.height);
    if n > 4096 || stock.quantity.is_some_and(|q| q < n) || stock.cost > f64::MAX / (2 * n) as f64 {
        return None;
    }
    area.checked_mul(n as u64)?;
    let mut rows: Vec<_> = (0..problem.demands.len()).map(|i| (i, 0)).collect();
    for (bit, &i) in rotatable.iter().enumerate() {
        rows[i].1 = 1 << bit;
    }
    // Stable sorting before expansion gives the same contiguous runs as
    // sort_items_descending, independent of the orientation assignment.
    rows.sort_by_key(|&(i, _)| {
        let d = &problem.demands[i];
        Reverse((u64::from(d.width) * u64::from(d.height), d.width.max(d.height)))
    });
    // From the last rotation onwards every mask has its own branch.
    // If most copies occur there and the order could fit a single sheet,
    // reusing *other* sheets is unlikely to recover the lost parallelism.
    #[cfg(feature = "parallel")]
    if crate::parallel::use_parallel() && rayon::current_num_threads() > 1 {
        let last = rows.iter().rposition(|&(_, bit)| bit != 0)?;
        let tail: usize = rows[last..].iter().map(|&(i, _)| problem.demands[i].quantity).sum();
        if tail > n / 2 {
            let load: u128 = problem
                .demands
                .iter()
                .map(|d| u128::from(d.width) * u128::from(d.height) * d.quantity as u128)
                .sum();
            if load <= u128::from(area) {
                return None;
            }
        }
    }
    let (width, height) = effective_bounds(stock);
    let free_rects = vec![Rect { x: 0, y: 0, width, height }];
    let empty = Node {
        incoming: (0, 0),
        sheet: SheetState {
            stock_index: 0,
            bounds: FreeBounds::of(&free_rects),
            free_rects,
            placements: Vec::new(),
        },
        placed: Vec::new(),
        waste: area,
        drops: None,
        edges: vec![Edge::Unknown; 2 * rows.len()],
    };
    let mut suffix = vec![
        SuffixBounds {
            area: 0,
            min_area: u64::MAX,
            min_short: u32::MAX,
            min_long: u32::MAX,
            next_area: 0,
            next_short: 0,
            next_long: 0,
        };
        rows.len() + 1
    ];
    for idx in (0..rows.len()).rev() {
        let d = &problem.demands[rows[idx].0];
        let a = u64::from(d.width) * u64::from(d.height);
        let prev = &suffix[idx + 1];
        suffix[idx] = SuffixBounds {
            area: prev.area + u128::from(a) * d.quantity as u128,
            min_area: prev.min_area.min(a),
            min_short: prev.min_short.min(d.width.min(d.height)),
            min_long: prev.min_long.min(d.width.max(d.height)),
            next_area: a,
            next_short: d.width.min(d.height),
            next_long: d.width.max(d.height),
        };
    }
    let mut tree = Tree {
        problem,
        min_side,
        sheet_area: area,
        edge_relief: stock.edge_kerf_relief,
        suffix,
        nodes: vec![empty],
        remaining: 2 * CACHE_GEOMETRY,
        best: None,
        strict_cap: None,
        stop_at: 0,
        stopped: false,
    };
    tree.visit(&rows, 0, 0, &[])?;
    tree.best.map(|rank| rank.4)
}

/// Fast incumbent-pruned rotation search for `solve_auto`: searches strictly for
/// masks achieving `< incumbent_sheets` (pruning all tying masks without computing
/// drop metrics) and stops immediately upon hitting `lower_bound`.
pub(in crate::two_d) fn winning_mask_improving(
    problem: &TwoDProblem,
    rotatable: &[usize],
    min_side: u32,
    incumbent_sheets: usize,
    lower_bound: usize,
) -> ImprovementSearch {
    if incumbent_sheets <= lower_bound.max(1) {
        return ImprovementSearch::ProvedNone;
    }
    let [stock] = problem.sheets.as_slice() else { return ImprovementSearch::Unsupported };
    if !(1..=16).contains(&rotatable.len()) || problem.demands.len() > 32 {
        return ImprovementSearch::Unsupported;
    }
    let n: usize = problem.demands.iter().map(|r| r.quantity).sum();
    let area = u64::from(stock.width) * u64::from(stock.height);
    if n > 4096
        || stock.edge_kerf_relief
        || stock.quantity.is_some_and(|q| q < n)
        || stock.cost > f64::MAX / (2 * n) as f64
        || area.checked_mul(n as u64).is_none()
    {
        return ImprovementSearch::Unsupported;
    }
    let mut rows: Vec<_> = (0..problem.demands.len()).map(|i| (i, 0)).collect();
    for (bit, &i) in rotatable.iter().enumerate() {
        rows[i].1 = 1 << bit;
    }
    rows.sort_by_key(|&(i, _)| {
        let d = &problem.demands[i];
        Reverse((u64::from(d.width) * u64::from(d.height), d.width.max(d.height)))
    });
    let (width, height) = effective_bounds(stock);
    let free_rects = vec![Rect { x: 0, y: 0, width, height }];
    let empty = Node {
        incoming: (0, 0),
        sheet: SheetState {
            stock_index: 0,
            bounds: FreeBounds::of(&free_rects),
            free_rects,
            placements: Vec::new(),
        },
        placed: Vec::new(),
        waste: area,
        drops: None,
        edges: vec![Edge::Unknown; 2 * rows.len()],
    };
    let mut suffix = vec![
        SuffixBounds {
            area: 0,
            min_area: u64::MAX,
            min_short: u32::MAX,
            min_long: u32::MAX,
            next_area: 0,
            next_short: 0,
            next_long: 0,
        };
        rows.len() + 1
    ];
    for idx in (0..rows.len()).rev() {
        let d = &problem.demands[rows[idx].0];
        let a = u64::from(d.width) * u64::from(d.height);
        let prev = &suffix[idx + 1];
        suffix[idx] = SuffixBounds {
            area: prev.area + u128::from(a) * d.quantity as u128,
            min_area: prev.min_area.min(a),
            min_short: prev.min_short.min(d.width.min(d.height)),
            min_long: prev.min_long.min(d.width.max(d.height)),
            next_area: a,
            next_short: d.width.min(d.height),
            next_long: d.width.max(d.height),
        };
    }
    let mut tree = Tree {
        problem,
        min_side,
        sheet_area: area,
        edge_relief: false,
        suffix,
        nodes: vec![empty],
        remaining: 2 * CACHE_GEOMETRY,
        best: None,
        strict_cap: Some(incumbent_sheets - 1),
        stop_at: lower_bound.max(1),
        stopped: false,
    };
    if tree.visit(&rows, 0, 0, &[]).is_none() {
        return ImprovementSearch::Unsupported;
    }
    match tree.best {
        Some(rank) => ImprovementSearch::Found(rank.4),
        None => ImprovementSearch::ProvedNone,
    }
}
