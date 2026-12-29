//! Fast one-sheet construction from the projections of the empty region.
//! A failed construction says nothing about feasibility. The shape of a
//! completed layout, rather than any pruning decision, proves that it fits.

use std::cmp::Reverse;

use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution, geometry};
use crate::axis::{area_u64, bits, deficit, gcd};

#[cfg(test)]
#[path = "../../tests/support/contour_ablation.rs"]
mod ablation;

const MAX_PARTS: usize = 24;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Tile {
    w: u32,
    h: u32,
    rotated: bool,
}

#[derive(Clone, Copy)]
struct Piece {
    demand: usize,
    tiles: [Tile; 2],
}

// The unoccupied region is a histogram, with each run extending from
// its top edge to the bottom of the sheet. Adjacent equal runs coalesce.
#[derive(Clone, Copy, Default, Debug)]
struct Run {
    x: u32,
    w: u32,
    h: u32,
}

// Covering a run adds at most one step. Dropping a void can only
// coalesce runs, so a depth-first path never needs more than n+1.
#[derive(Default)]
struct Profile {
    runs: [Run; MAX_PARTS + 1],
    len: usize,
}

impl Profile {
    fn push(&mut self, run: Run) {
        if let Some(prev) = self.runs[..self.len].last_mut().filter(|prev| prev.h == run.h) {
            prev.w += run.w;
        } else {
            self.runs[self.len] = run;
            self.len += 1;
        }
    }

    fn as_slice(&self) -> &[Run] {
        &self.runs[..self.len]
    }

    fn cover(runs: &[Run], at: usize, w: u32, h: u32) -> Self {
        let mut next = Self { len: at, ..Self::default() };
        next.runs[..at].copy_from_slice(&runs[..at]);
        let run = runs[at];
        next.push(Run { h: run.h - h, w, ..run });
        if w < run.w {
            next.push(Run { x: run.x + w, w: run.w - w, ..run });
        }
        for &neighbor in &runs[at + 1..] {
            next.push(neighbor);
        }
        next
    }
}

// Bit j represents a possible occupied length j on short axes, or a
// residue modulo 128 on large sheets. A piece can be skipped or used in
// ONE orientation. Aliasing admits extra sums but cannot hide a valid one.
#[derive(Clone, Copy)]
struct Rays {
    x: u128,
    y: u128,
}

impl Rays {
    fn add<const EXACT: bool>(self, tiles: [Tile; 2]) -> Self {
        let [a, b] = tiles;
        let shift = |mask: u128, len| if EXACT { mask << len } else { mask.rotate_left(len) };
        Self {
            x: self.x | shift(self.x, a.w) | shift(self.x, b.w),
            y: self.y | shift(self.y, a.h) | shift(self.y, b.h),
        }
    }
}

// Compute two independent lower bounds on unavoidable empty area in O(r)
// for r runs. Vertical lines have constant headroom within each run. For
// horizontal lines a monotone stack groups equally wide connected intervals
// until they merge with a neighbor. Each level is pushed and popped once.
// Take the maximum: both bounds may charge the same empty cells.
fn scan(
    runs: &[Run],
    mut rows: impl FnMut(u32, u32, u32) -> u64,
    mut columns: impl FnMut(u32, u32) -> u64,
) -> (u64, u64) {
    let mut vertical = 0;
    let mut horizontal = 0;
    let mut stack = [(0u32, 0u32); MAX_PARTS + 2];
    let mut top = 0;
    let mut x = 0;
    for run in runs.iter().copied().chain([Run::default()]) {
        vertical += columns(run.h, run.w);
        let mut start = x;
        while stack[top].1 > run.h {
            let (left, height) = stack[top];
            top -= 1;
            let thickness = height - run.h.max(stack[top].1);
            horizontal += rows(x - left, thickness, height);
            start = left;
        }
        if stack[top].1 < run.h {
            top += 1;
            stack[top] = (start, run.h);
        }
        x += run.w;
    }
    (vertical, horizontal)
}

// In the mixed retry, many corners leave narrow channels. Use each
// stack pop's full headroom, not just the thickness billed by the area
// bound. Every remaining piece needs at least one span big enough to
// contain an allowed orientation (Contour.available_span).
fn spans_available(runs: &[Run], pieces: &[Piece], mut missing: u32) -> bool {
    scan(
        runs,
        |w, _, h| {
            for i in bits(missing) {
                if pieces[i].tiles.iter().any(|t| t.w != 0 && t.w <= w && t.h <= h) {
                    missing ^= 1 << i;
                }
            }
            0
        },
        |_, _| 0,
    );
    missing == 0
}

#[derive(Clone, Copy)]
struct Projection {
    rays: Rays,
    vertical: u64,
    minimum: u64,
}

impl Projection {
    fn new(runs: &[Run], rays: Rays) -> Self {
        let (vertical, horizontal) = scan(
            runs,
            |len, count, _| area_u64(count, deficit(rays.x, len)),
            |len, count| area_u64(count, deficit(rays.y, len)),
        );
        Self { rays, vertical, minimum: vertical.max(horizontal) }
    }

    // The left part of the run loses headroom. In the right part,
    // the tile blocks one end and the next step blocks the other down
    // to depth min(tile.h, run.h - right). Every row there has exactly
    // the same gap. The vertical and horizontal losses on that side
    // can overlap, but *neither* intersects the other columns. Charge
    // the larger, in O(1) before building the successor. Including the
    // proposed tile in both masks can only underestimate the loss.
    fn after(self, run: Run, right: u32, tile: Tile) -> u64 {
        let dy = deficit(self.rays.y, run.h);
        let outside = self.vertical - area_u64(run.w, dy);
        let below = area_u64(tile.w, deficit(self.rays.y, run.h - tile.h));
        let gap = run.w - tile.w;
        let rows = tile.h.min(run.h - right);
        outside + below + area_u64(gap, dy).max(area_u64(rows, deficit(self.rays.x, gap)))
    }
}

fn subset_rays<const EXACT: bool>(pieces: &[Piece], remaining: u32) -> Rays {
    let mut rays = Rays { x: 1, y: 1 };
    for i in bits(remaining) {
        rays = rays.add::<EXACT>(pieces[i].tiles);
    }
    rays
}

#[inline]
fn project<const EXACT: bool>(pieces: &[Piece], remaining: u32, runs: &[Run]) -> Projection {
    Projection::new(runs, subset_rays::<EXACT>(pieces, remaining))
}

#[derive(Clone, Copy)]
enum Preference {
    Supported,
    Shallow,
    Large,
    Small,
}

#[derive(Clone, Copy)]
enum SpanOrder {
    Wide,
    ShortSide,
    Large,
}

#[derive(Clone, Copy)]
enum Order {
    Contact,
    LowLoss,
    // A separate witness search. Try to close this span with the unused
    // pieces, allowing empty space between levels instead of within a row.
    Aligned(u32, Preference),
    // Project each axis separately, without requiring either to tile.
    Mixed(SpanOrder),
}

impl Order {
    fn next(self, span: u32) -> Self {
        match self {
            Self::Aligned(_, preference) => Self::Aligned(span, preference),
            other => other,
        }
    }
}

#[derive(Clone, Copy)]
struct Sweep<F> {
    project: F,
    limit: usize,
    order: Order,
}

// The piece index fits in the remaining-piece bit mask. Keep the sort key
// alone on the search stack, since the tile is fixed throughout a sweep.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Choice {
    contacts: Reverse<u8>,
    penalty: u64,
    area: Reverse<u64>,
    piece: u8,
    rotated: bool,
}

struct Builder {
    pieces: Vec<Piece>,
    path: Vec<(usize, u32, u32, Tile)>,
    choices: Vec<Choice>,
    height: u32,
    probes: usize,
    require_slicing: bool,
}

// A through-cut combines any two blocks whose outer rectangle fits.
// Charge the unmatched part of the edge even when both children contain
// earlier cuts. The children occupy disjoint halves (Contour.join_blocks).
struct Join {
    children: [(usize, Tile); 2],
    outer: Tile,
    beside: bool,
    waste: u64,
    contact: u32,
}

impl Join {
    fn new(children: [(usize, Tile); 2], beside: bool, width: u32, height: u32) -> Option<Self> {
        let [(_, a), (_, b)] = children;
        let (w, h, contact) = if beside {
            (a.w.checked_add(b.w)?, a.h.max(b.h), a.h.min(b.h))
        } else {
            (a.w.max(b.w), a.h.checked_add(b.h)?, a.w.min(b.w))
        };
        if w > width || h > height {
            return None;
        }
        let waste = area_u64(w, h) - area_u64(a.w, a.h) - area_u64(b.w, b.h);
        Some(Self { children, outer: Tile { w, h, rotated: false }, beside, waste, contact })
    }

    fn better_than(&self, other: &Self) -> bool {
        // Compare waste fractions without rounding or division.
        let cross =
            |a: &Self, b: &Self| u128::from(a.waste) * u128::from(area_u64(b.outer.w, b.outer.h));
        (cross(self, other), Reverse(self.contact)) < (cross(other, self), Reverse(other.contact))
    }
}

impl Builder {
    fn search(&mut self, width: u32, slack: u64) -> bool {
        // The normal direction keeps the existing contact and area order.
        // Slack can force a gap along the middle of a run, which this
        // constructor cannot skip. From the perpendicular direction the
        // same gap may be a whole short step, removable in one operation.
        if self.sweep(width, slack, Order::Contact) {
            return true;
        }
        if slack == 0 || self.probes == 1 {
            return false;
        }
        self.perpendicular(width, slack, Order::LowLoss)
    }

    fn aligned(&mut self, width: u32, slack: u64) -> bool {
        // With zero slack the ordinary search already requires exact fills.
        if slack == 0 {
            return false;
        }
        // Try a shallow step first to leave headroom. Restart with the
        // largest or smallest piece instead of exploring one deep subtree.
        let orders = [Preference::Shallow, Preference::Large, Preference::Small];
        orders.into_iter().any(|p| self.perpendicular(width, slack, Order::Aligned(self.height, p)))
            || orders.into_iter().any(|p| self.sweep(width, slack, Order::Aligned(width, p)))
    }

    fn mixed(&mut self, width: u32, slack: u64, preference: SpanOrder) -> bool {
        let order = Order::Mixed(preference);
        self.sweep(width, slack, order) || self.perpendicular(width, slack, order)
    }

    // A wide first tile can block an interlocking layout on both sweeps.
    fn alternate(&mut self, width: u32, slack: u64) -> bool {
        self.mixed(width, slack, SpanOrder::ShortSide) || self.mixed(width, slack, SpanOrder::Large)
    }

    // If a line through a tile is filled completely, the other parts
    // must supply its complement (BoxRecovery.transverse_support).
    // Restrict only the final aligned attempt. Failure tells us nothing
    // about other layouts, including those with gaps on every axis.
    fn supported(&mut self, width: u32, slack: u64) -> bool {
        let all = (1 << self.pieces.len()) - 1;
        let original = self.pieces.clone();
        'direction: for transpose in [false, true] {
            if transpose {
                self.pieces.clone_from(&original);
            }
            for i in bits(all) {
                let others = all ^ (1 << i);
                let rays = if width < 128 && self.height < 128 {
                    subset_rays::<true>(&self.pieces, others)
                } else {
                    subset_rays::<false>(&self.pieces, others)
                };
                for t in &mut self.pieces[i].tiles {
                    let missing = if transpose {
                        deficit(rays.y, self.height - t.h)
                    } else {
                        deficit(rays.x, width - t.w)
                    };
                    if missing != 0 {
                        *t = Tile::default();
                    }
                }
                if self.pieces[i].tiles.iter().all(|t| t.w == 0) {
                    continue 'direction;
                }
            }
            let found = if transpose {
                self.perpendicular(width, slack, Order::Aligned(self.height, Preference::Supported))
            } else {
                self.sweep(width, slack, Order::Aligned(width, Preference::Supported))
            };
            if found {
                return true;
            }
        }
        self.pieces = original;
        false
    }

    // Try fixed legal orientations before mixing rotations. This permits
    // backtracking on the grouping of parts without enumerating all masks.
    fn fixed_joins(&mut self, width: u32, slack: u64, top_down: bool) -> bool {
        let first = |p: &Piece| if p.tiles[0].w > 0 { p.tiles[0] } else { p.tiles[1] };
        let sizes = self.pieces.iter().map(|p| {
            let t = first(p);
            [t.w, t.h]
        });
        let Some((positions, visits)) =
            crate::block_join::layout([width, self.height], sizes, slack, top_down)
        else {
            return false;
        };
        self.probes += visits;
        self.path.extend(
            positions.into_iter().enumerate().map(|(i, [x, y])| (i, x, y, first(&self.pieces[i]))),
        );
        true
    }

    // Build a slicing tree from the leaves up. Each round merges two
    // blocks and never backtracks. At most n-1 visits and four orientation
    // pairs per unordered pair of active blocks in each visit.
    fn joined(&mut self, width: u32, mut slack: u64) -> bool {
        let n = self.pieces.len();
        let mut blocks: Vec<_> = self.pieces.iter().map(|p| p.tiles).collect();
        let mut active = (1u32 << n) - 1;
        let mut joins = Vec::with_capacity(n - 1);
        while !active.is_power_of_two() {
            self.probes += 1;
            let mut best: Option<Join> = None;
            let mut left = active;
            while left != 0 {
                let i = left.trailing_zeros() as usize;
                left &= left - 1;
                for j in bits(left) {
                    for a in blocks[i].into_iter().filter(|t| t.w != 0) {
                        for b in blocks[j].into_iter().filter(|t| t.w != 0) {
                            for beside in [true, false] {
                                let children = [(i, a), (j, b)];
                                if let Some(next) = Join::new(children, beside, width, self.height)
                                    && next.waste <= slack
                                    && best.as_ref().is_none_or(|old| next.better_than(old))
                                {
                                    best = Some(next);
                                }
                            }
                        }
                    }
                }
            }
            let Some(join) = best else { return false };
            let [(i, _), (j, _)] = join.children;
            blocks[i] = [join.outer, Tile::default()];
            active ^= 1 << j;
            slack -= join.waste;
            joins.push(join);
        }
        // Each parent used its first child's slot. Expand in reverse
        // order, inheriting its origin and offsetting the second child.
        self.path.extend((0..n).map(|i| (i, 0, 0, Tile::default())));
        for join in joins.into_iter().rev() {
            let [(i, a), (j, b)] = join.children;
            let (_, x, y, _) = self.path[i];
            let (dx, dy) = if join.beside { (a.w, 0) } else { (0, a.h) };
            self.path[i].3 = a;
            self.path[j] = (j, x + dx, y + dy, b);
        }
        true
    }

    // Check the actual kerf-padded tiles, without the extra reservations.
    // Axis normalization and transposition preserve the through-cuts.
    fn slicing(&self, width: u32) -> bool {
        let tiles: Vec<_> = self
            .path
            .iter()
            .map(|&(_, x, y, tile)| Placement2D {
                name: String::new(),
                x,
                y,
                width: tile.w,
                height: tile.h,
                rotated: tile.rotated,
            })
            .collect();
        geometry::is_slicing(&tiles, width, self.height)
    }

    fn transpose(&mut self, width: &mut u32) {
        std::mem::swap(width, &mut self.height);
        for p in &mut self.pieces {
            for tile in &mut p.tiles {
                std::mem::swap(&mut tile.w, &mut tile.h);
            }
        }
    }

    fn perpendicular(&mut self, mut width: u32, slack: u64, order: Order) -> bool {
        self.transpose(&mut width);
        let found = self.sweep(width, slack, order);
        self.transpose(&mut width);
        if !found {
            return false;
        }
        for (_, x, y, tile) in &mut self.path {
            std::mem::swap(x, y);
            std::mem::swap(&mut tile.w, &mut tile.h);
        }
        true
    }

    fn sweep(&mut self, width: u32, slack: u64, order: Order) -> bool {
        let limit = self.probes
            + match order {
                Order::Contact => 4 * self.pieces.len(),
                Order::LowLoss => 2 * self.pieces.len(),
                Order::Aligned(_, Preference::Supported) => 128 * self.pieces.len(),
                Order::Aligned(..) => 256,
                // Exact fills skip all six aligned sweeps.
                Order::Mixed(SpanOrder::Wide) => {
                    (if slack == 0 { 32 } else { 16 }) * self.pieces.len()
                }
                Order::Mixed(_) => 8 * self.pieces.len(),
            };
        let root = Run { x: 0, w: width, h: self.height };
        let all = (1 << self.pieces.len()) - 1;
        // Every allowed tile fits within these axes. For targets below
        // 128, larger sums can never contribute to any predecessor.
        if width < u128::BITS && self.height < u128::BITS {
            self.fill::<true>(
                &[root],
                all,
                slack,
                Sweep { project: project::<true>, limit, order },
                None,
            )
        } else {
            self.fill::<true>(
                &[root],
                all,
                slack,
                Sweep { project: project::<false>, limit, order },
                None,
            )
        }
    }

    // The highest headroom is the topmost unfilled row. In a tiling, the
    // leftmost cell in this run forces its tile's top-left corner. No
    // coordinate choices remain. Bound *all* visits, including failures,
    // by the sweep limit. A standard visit costs O(n log n) including
    // sorting. The extra mixed-retry span check costs at most O(n²).
    fn fill<const SPLIT: bool>(
        &mut self,
        runs: &[Run],
        remaining: u32,
        slack: u64,
        sweep: Sweep<impl Fn(&[Piece], u32, &[Run]) -> Projection + Copy>,
        known: Option<&Rays>,
    ) -> bool {
        if remaining == 0 {
            return !self.require_slicing || self.slicing(runs.last().map_or(0, |r| r.x + r.w));
        }
        // Even a perfect suffix needs one visit per remaining piece.
        let reserve = if SPLIT { remaining.count_ones() as usize - 1 } else { 0 };
        if self.probes + reserve >= sweep.limit {
            return false;
        }
        self.probes += 1;
        // The rays depend only on the unused pieces. A paid corner and
        // its ordinary alternative have different runs but the same rays.
        let projection = match known {
            Some(&rays) => Projection::new(runs, rays),
            None => (sweep.project)(&self.pieces, remaining, runs),
        };
        if projection.minimum > slack {
            return false;
        }
        if matches!(sweep.order, Order::Mixed(_)) && !spans_available(runs, &self.pieces, remaining)
        {
            return false;
        }
        // The child mask excludes the tile just placed. On a short axis
        // this tests exact subset reachability (Contour.aligned_exact).
        // A residue collision only admits more branches on wide sheets.
        if let Order::Aligned(span, _) = sweep.order
            && deficit(projection.rays.x, span) != 0
        {
            return false;
        }
        let Some((at, &run)) = runs.iter().enumerate().min_by_key(|(_, r)| (Reverse(r.h), r.w))
        else {
            return false;
        };
        let left = at.checked_sub(1).map_or(0, |i| runs[i].h);
        let right = runs.get(at + 1).map_or(0, |r| r.h);
        // Each call owns a suffix. Descending can grow the vector but
        // cannot change the caller's order (Contour.choice_frame).
        let base = self.choices.len();
        let mut previous = None;
        for i in bits(remaining) {
            let piece = &self.pieces[i];
            if previous == Some(piece.tiles) {
                continue;
            }
            previous = Some(piece.tiles);
            for tile in piece.tiles {
                if tile.w == 0 || tile.w > run.w || tile.h > run.h {
                    continue;
                }
                let estimate = if SPLIT { projection.after(run, right, tile) } else { 0 };
                if estimate > slack {
                    continue;
                }
                let area = area_u64(tile.w, tile.h);
                let penalty = match sweep.order {
                    Order::Contact
                    | Order::Aligned(_, Preference::Large)
                    | Order::Mixed(SpanOrder::Large) => 0,
                    Order::LowLoss => estimate,
                    // Prefer closing the current span sooner. Transposing
                    // the sweep gives long vertical pieces the same chance.
                    Order::Mixed(SpanOrder::Wide) => u64::from(u32::MAX - tile.w),
                    Order::Aligned(_, Preference::Supported)
                    | Order::Mixed(SpanOrder::ShortSide) => {
                        u64::from((run.w - tile.w).min(run.h - tile.h))
                    }
                    Order::Aligned(_, Preference::Shallow) => u64::from(tile.h),
                    Order::Aligned(_, Preference::Small) => area,
                };
                let edge = run.h - tile.h;
                let contacts = u8::from(tile.w == run.w)
                    + u8::from(edge == left)
                    + u8::from(tile.w == run.w && edge == right);
                self.choices.push(Choice {
                    contacts: Reverse(contacts),
                    penalty,
                    area: Reverse(area),
                    piece: i as u8,
                    rotated: tile.rotated,
                });
            }
        }
        self.choices[base..].sort_unstable();
        let count = self.choices.len() - base;
        for rank in 0..count {
            if (SPLIT && self.probes + reserve > sweep.limit)
                || (!SPLIT && self.probes >= sweep.limit)
            {
                break;
            }
            let choice = self.choices[base + rank];
            let i = usize::from(choice.piece);
            let tile = self.pieces[i].tiles[usize::from(choice.rotated)];
            let rest = remaining ^ (1 << i);
            // Keep enough probes for a complete suffix, but avoid spending
            // all the spare probes at the first corner. On the shorter
            // restarts divide them evenly among the remaining choices
            // (Contour.sweep_share, Contour.branch_share).
            let sweep = if let Order::Mixed(preference) = sweep.order {
                let shares = if matches!(preference, SpanOrder::Wide) { 3 } else { count - rank };
                let minimum = self.probes + reserve;
                let limit = minimum + (sweep.limit - minimum) / shares;
                Sweep { limit, ..sweep }
            } else {
                sweep
            };
            self.path.push((i, run.x, self.height - run.h, tile));
            let child = (matches!(sweep.order, Order::Mixed(_)) && rest != 0 && slack != 0)
                .then(|| (sweep.project)(&self.pieces, rest, &[]).rays);
            if let Some(rays) = &child {
                // Leave room to align the next row and column independently.
                // Use only unplaced tiles. Neither deficit exceeds the free
                // span, even on cyclic masks (Contour.reservation_span).
                let w = tile.w + deficit(rays.x, run.w - tile.w);
                let h = tile.h + deficit(rays.y, run.h - tile.h);
                let cost = area_u64(w, h) - area_u64(tile.w, tile.h);
                // Pay the corner only once, and retain just the physical
                // tile on the path (reservation_budget, release_reservations).
                if cost > 0
                    && cost <= slack
                    && self.fill::<SPLIT>(
                        Profile::cover(runs, at, w, h).as_slice(),
                        rest,
                        slack - cost,
                        sweep,
                        Some(rays),
                    )
                {
                    self.choices.truncate(base);
                    return true;
                }
            }
            let next = Profile::cover(runs, at, tile.w, tile.h);
            let order = sweep.order.next(run.w - tile.w);
            if self.fill::<SPLIT>(
                next.as_slice(),
                rest,
                slack,
                Sweep { order, ..sweep },
                child.as_ref(),
            ) {
                self.choices.truncate(base);
                return true;
            }
            self.path.pop();
        }
        self.choices.truncate(base);
        // If the gap is narrower than the remaining pieces, advance it to
        // the first neighbor. Charge every discarded cell to the slack.
        let h = run.h - left.max(right);
        let void = area_u64(run.w, h);
        h > 0
            && void <= slack
            && self.fill::<SPLIT>(
                Profile::cover(runs, at, run.w, h).as_slice(),
                remaining,
                slack - void,
                Sweep { order: sweep.order.next(0), ..sweep },
                SPLIT.then_some(&projection.rays),
            )
    }
}

/// A one-sheet witness certifies sheet count. The boolean additionally
/// certifies the remaining objectives, permitting an early return in Auto.
pub(super) fn candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Option<(TwoDSolution, bool)> {
    candidate_with(problem, options, 1, Builder::search)
}

/// An equal-share layout need not exist, even at the proven minimum.
/// Only use this retry when Auto can still improve the sheet count.
pub(super) fn retry_candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    copies: usize,
) -> Option<TwoDSolution> {
    candidate_with(problem, options, copies, |builder, width, slack| {
        // A pair that cannot separate in any allowed orientation rules
        // out this template before the more expensive retries. Padding
        // accounts for the kerf (Bounds.incompatible_bins with unit depth).
        for (i, a) in builder.pieces.iter().enumerate() {
            for b in &builder.pieces[..i] {
                if !a.tiles.iter().any(|u| {
                    u.w > 0
                        && b.tiles
                            .iter()
                            .any(|v| v.w > 0 && (u.w <= width - v.w || u.h <= builder.height - v.h))
                }) {
                    return false;
                }
            }
        }
        builder.require_slicing = options.guillotine_required;
        (copies > 1 && builder.search(width, slack))
            || (slack > 0 && builder.fixed_joins(width, slack, false))
            || builder.aligned(width, slack)
            || builder.mixed(width, slack, SpanOrder::Wide)
            || builder.joined(width, slack)
            || (slack == 0 && builder.fixed_joins(width, slack, false))
            || (!options.guillotine_required
                && (builder.alternate(width, slack) || builder.supported(width, slack)))
            || (slack > 0 && builder.fixed_joins(width, slack, true))
    })
    .map(|(layout, _)| layout)
}

// Static dispatch lets tests vary only the pruning rule, including on failed searches.
fn candidate_with(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    copies: usize,
    search: impl FnOnce(&mut Builder, u32, u64) -> bool,
) -> Option<(TwoDSolution, bool)> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    // Bound the extra allocation for this optional materialized retry.
    if !(1..=1 << 15).contains(&copies) || sheet.quantity.is_some_and(|n| n < copies) {
        return None;
    }
    let sources = crate::block_join::assignments(
        &problem.demands,
        copies,
        MAX_PARTS,
        |d| d.quantity,
        |d| (d.width, d.height, d.can_rotate),
    )?;
    let groups = sources.groups(problem.demands.iter().map(|d| d.quantity));
    let mut slots = Vec::new();
    let fit = fit_padded(
        sheet,
        &problem.demands,
        sources.slots,
        groups,
        true,
        |builder, width, slack| {
            let found = search(builder, width, slack);
            if found && sources.mixed() {
                slots.extend(builder.path.iter().map(|entry| entry.0));
            }
            found
        },
    )?;
    let guillotine = fit.slicing();
    if options.guillotine_required && !guillotine {
        return None;
    }
    let k = sheet.kerf;
    // In an exact padded tiling the last cell of every (k+1)-square
    // lies within k cells of material in both axes, excluding larger drops.
    let optimal = fit.spare == 0 && (k == 0 || options.min_usable_side > k);
    let explored_states = fit.probes;
    let placements = fit.unpad(k);
    let note = if copies == 1 {
        "one sheet proves the minimum sheet count"
    } else {
        "repeated layout reaches the sheet count lower bound"
    };
    let layouts = sources.layouts(placements, slots.iter().copied(), |p, row| {
        p.name.clone_from(&problem.demands[row].name);
    });
    let solution = TwoDSolution::from_layouts(
        "contour",
        guillotine,
        &problem.sheets,
        layouts,
        Vec::new(),
        SolverMetrics2D { iterations: 1, explored_states, notes: vec![note.into()] },
        options.min_usable_side,
    )
    .ok()?;
    Some((solution, optimal))
}

struct PaddedFit {
    placements: Vec<Placement2D>,
    width: u32,
    height: u32,
    spare: u64,
    probes: usize,
}

impl PaddedFit {
    fn slicing(&self) -> bool {
        geometry::is_slicing(&self.placements, self.width, self.height)
    }

    fn unpad(mut self, kerf: u32) -> Vec<Placement2D> {
        for p in &mut self.placements {
            p.width -= kerf;
            p.height -= kerf;
        }
        self.placements
    }
}

// Pad once on each axis. A blade-wide corridor must exist before removing
// the padding, including when packing just a subset of the demand rows.
fn fit_padded(
    sheet: &super::Sheet2D,
    demands: &[super::RectDemand2D],
    n: usize,
    groups: impl Iterator<Item = (usize, usize)>,
    dense_only: bool,
    search: impl FnOnce(&mut Builder, u32, u64) -> bool,
) -> Option<PaddedFit> {
    if sheet.edge_kerf_relief || !(2..=MAX_PARTS).contains(&n) {
        return None;
    }
    let k = sheet.kerf;
    let width = sheet.width.checked_add(k)?;
    let height = sheet.height.checked_add(k)?;
    let capacity = area_u64(width, height);
    let mut spare = capacity;
    let mut pieces = Vec::with_capacity(n);
    let (mut gx, mut gy) = (0u32, 0u32);
    for (row, quantity) in groups {
        let d = &demands[row];
        let w = d.width.checked_add(k)?;
        let h = d.height.checked_add(k)?;
        spare = spare.checked_sub(area_u64(w, h).checked_mul(quantity as u64)?)?;
        let mut tiles = [Tile::default(); 2];
        if w <= width && h <= height {
            tiles[0] = Tile { w, h, rotated: false };
        }
        if d.can_rotate && w != h && h <= width && w <= height {
            tiles[1] = Tile { w: h, h: w, rotated: true };
        }
        if tiles[0].w == 0 && tiles[1].w == 0 {
            return None;
        }
        for t in tiles {
            gx = gcd(gx, t.w);
            gy = gcd(gy, t.h);
        }
        pieces.extend(std::iter::repeat_n(Piece { demand: row, tiles }, quantity));
    }
    if dense_only && spare > capacity / 8 {
        return None;
    }
    // At least two pieces with positive dimensions and a fitting orientation.
    for piece in &mut pieces {
        for tile in &mut piece.tiles {
            tile.w /= gx;
            tile.h /= gy;
        }
    }
    let (w, h) = (width / gx, height / gy);
    let slack = area_u64(w, h).checked_sub((capacity - spare) / area_u64(gx, gy))?;
    let mut builder = Builder {
        pieces,
        path: Vec::with_capacity(n),
        choices: Vec::new(),
        height: h,
        probes: 0,
        require_slicing: false,
    };
    if !search(&mut builder, w, slack) {
        return None;
    }
    let placements = builder
        .path
        .into_iter()
        .map(|(index, x, y, t)| Placement2D {
            name: demands[builder.pieces[index].demand].name.clone(),
            x: x * gx,
            y: y * gy,
            width: t.w * gx,
            height: t.h * gy,
            rotated: t.rotated,
        })
        .collect();
    Some(PaddedFit { placements, width, height, spare, probes: builder.probes })
}

/// Try to pack a subset of demand rows (`rows`, length `2..=24`) onto a single
/// sheet using exact contour projection (handling kerf, rotations, and optional
/// guillotine validation). Used by 2-to-1 sheet consolidation in `adaptive_spaces`.
pub(super) fn pack_one_sheet(
    sheet: &super::Sheet2D,
    demands: &[super::RectDemand2D],
    rows: &[usize],
    guillotine_required: bool,
) -> Option<Vec<Placement2D>> {
    let groups = rows.iter().map(|&row| (row, 1));
    let fit = fit_padded(sheet, demands, rows.len(), groups, false, Builder::search)?;
    if guillotine_required && !fit.slicing() {
        return None;
    }
    Some(fit.unpad(sheet.kerf))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{
        RectDemand2D, Sheet2D, adaptive::solve_2d_adaptive, bounded_search::validate_solution,
    };

    // The same fixed inputs and outputs are proved in Contour.aliasing_example.
    #[test]
    fn sums_larger_than_the_mask_do_not_wrap_on_small_sheets() {
        let mut exact = Rays { x: 1, y: 1 };
        let mut cyclic = exact;
        for w in [71, 73, 74] {
            let tiles = [Tile { w, h: 1, rotated: false }, Tile::default()];
            exact = exact.add::<true>(tiles);
            cyclic = cyclic.add::<false>(tiles);
        }
        assert_eq!(deficit(cyclic.x, 90), 0);
        assert_eq!(deficit(exact.x, 90), 16);
    }

    #[test]
    fn residue_collisions_can_only_reduce_the_predicted_loss() {
        let choices = [(3, 7), (129, 2), (259, 258), (5, 601)];
        let mut sums = vec![0];
        let mut mask = Rays { x: 1, y: 1 };
        for (w, h) in choices {
            let mut next = sums.clone();
            for &s in &sums {
                next.extend([s + w, s + h]);
            }
            sums = next;
            mask = mask
                .add::<false>([Tile { w, h, rotated: false }, Tile { w: h, h: w, rotated: true }]);
        }
        for target in 0..=1200 {
            let best = sums.iter().copied().filter(|&s| s <= target).max().expect("empty sum");
            assert!(deficit(mask.x, target) <= target - best);
            assert_eq!(mask.x, mask.y);
        }
    }

    #[test]
    fn disjoint_columns_can_pay_more_than_either_single_axis() {
        let tile = Tile { w: 3, h: 3, rotated: false };
        let rays = Rays { x: 1, y: 1 }.add::<true>([tile, Tile::default()]);
        let run = Run { x: 0, w: 5, h: 5 };
        let projection = Projection::new(&[run], rays);
        // A 3x3 tile leaves an L. Each single-axis bound gives ten.
        let residual = Profile::cover(&[run], 0, tile.w, tile.h);
        assert_eq!(Projection::new(residual.as_slice(), rays).minimum, 10);
        // Six below the tile plus six to the right. The right columns'
        // charge of four overlaps the latter and must not be added.
        assert_eq!(projection.after(run, 0, tile), 12);
        // A taller neighbor opens up the right end after just one row.
        let next = Run { x: 5, w: 1, h: 4 };
        assert_eq!(Projection::new(&[run, next], rays).after(run, 4, tile), 11);
    }

    #[test]
    fn stack_integral_matches_independent_unit_line_scan() {
        let rays = Rays { x: 1 | (1 << 3) | (1 << 5), y: 1 | (1 << 2) };
        for mut code in 0..5_i32.pow(5) {
            let mut profile = Profile::default();
            let mut x = 0;
            for w in [1, 3, 1, 2, 4] {
                let h = (code % 5) as u32;
                profile.push(Run { x, w, h });
                x += w;
                code /= 5;
            }
            let runs = profile.as_slice();
            let mut cols = 0;
            let mut rows = 0;
            for r in runs {
                cols += area_u64(r.w, deficit(rays.y, r.h));
            }
            for level in 1..=4 {
                for interval in runs.split(|r| r.h < level) {
                    rows += u64::from(deficit(rays.x, interval.iter().map(|r| r.w).sum()));
                }
            }
            assert_eq!(Projection::new(runs, rays).minimum, rows.max(cols), "{runs:?}");
        }
    }

    #[test]
    fn span_filter_matches_all_unit_column_windows() {
        for code in 0..256u32 {
            let columns: [u32; 4] = std::array::from_fn(|i| (code >> (2 * i)) & 3);
            let mut profile = Profile::default();
            for (x, h) in columns.into_iter().enumerate() {
                profile.push(Run { x: x as u32, w: 1, h });
            }
            let fits = |w: u32, h| columns.windows(w as usize).any(|c| c.iter().all(|&y| y >= h));
            for w in 1..=5 {
                for h in 1..=4 {
                    let mut p = Piece {
                        demand: 0,
                        tiles: [Tile { w, h, rotated: false }, Tile::default()],
                    };
                    assert_eq!(spans_available(profile.as_slice(), &[p], 1), fits(w, h));
                    p.tiles[1] = Tile { w: h, h: w, rotated: true };
                    assert_eq!(
                        spans_available(profile.as_slice(), &[p], 1),
                        fits(w, h) || fits(h, w)
                    );
                }
            }
        }
    }

    fn ring(unit: u32, kerf: u32) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "panel".into(),
                width: 5_u32.saturating_mul(unit) - kerf,
                height: 5_u32.saturating_mul(unit) - kerf,
                cost: 2.0,
                quantity: Some(1),
                kerf,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "tile".into(),
                width: 3_u32.saturating_mul(unit) - kerf,
                height: 2_u32.saturating_mul(unit) - kerf,
                quantity: 4,
                can_rotate: true,
            }],
        }
    }

    #[test]
    fn interlocking_rotations_require_no_coordinate_grid() {
        for (unit, k) in [(1, 0), (10, 1), (200_000_000, 2)] {
            let p = ring(unit, k);
            let (solution, all_keys) = candidate(&p, &Default::default()).expect("ring");
            assert!(!all_keys);
            assert!(!solution.guillotine);
            assert!(solution.metrics.explored_states <= 16);
            validate_solution(&p, &solution).expect("kerf and identity");
            assert!(
                candidate(&p, &TwoDOptions { guillotine_required: true, ..Default::default() })
                    .is_none()
            );
            assert!(
                retry_candidate(
                    &p,
                    &TwoDOptions { guillotine_required: true, ..Default::default() },
                    1
                )
                .is_none()
            );
            let adaptive = solve_2d_adaptive(p, Default::default()).expect("one sheet");
            assert!(adaptive.count_optimal && adaptive.stopped_on_bound);
            assert_eq!(adaptive.solution.sheet_count, 1);
        }
    }

    #[test]
    fn subset_contours_preserve_rotation_and_kerf_corridors() {
        let mut p = ring(10, 1);
        let s = &mut p.sheets[0];
        let rows = [0; 4];
        assert!(pack_one_sheet(s, &p.demands, &rows, false).is_some());
        assert!(pack_one_sheet(s, &p.demands, &rows, true).is_none());
        s.height = 19;
        s.width = 59;
        assert!(pack_one_sheet(s, &p.demands, &[0, 0], true).is_some());
        std::mem::swap(&mut s.height, &mut s.width);
        let vertical = pack_one_sheet(s, &p.demands, &[0, 0], true).expect("forced rotation");
        assert!(vertical.iter().all(|p| p.rotated && p.width == 19 && p.height == 29));
        p.demands[0].can_rotate = false;
        assert!(pack_one_sheet(s, &p.demands, &[0, 0], true).is_none());
    }

    #[test]
    fn filling_the_center_of_a_pinwheel_still_leaves_no_through_cut() {
        let mut p = ring(1, 0);
        p.demands.push(RectDemand2D {
            name: "center".into(),
            width: 1,
            height: 1,
            quantity: 1,
            can_rotate: false,
        });
        let fit = retry_candidate(&p, &TwoDOptions::default(), 1).expect("full pinwheel");
        validate_solution(&p, &fit).expect("complete tiling");
        assert!(!fit.guillotine);
        let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
        assert!(retry_candidate(&p, &opts, 1).is_none());
    }

    #[test]
    fn retry_respects_forced_rotation_and_copy_limits() {
        let mut p = ring(1, 0);
        let opts = TwoDOptions::default();
        let stock = &mut p.sheets[0];
        stock.width = 2;
        stock.height = 13;
        assert!(pack_one_sheet(stock, &p.demands, &[0], false).is_none());
        assert!(retry_candidate(&p, &opts, 0).is_none());
        let fit = retry_candidate(&p, &opts, 1).expect("four vertical pieces");
        assert!(fit.layouts[0].placements.iter().all(|t| t.rotated));
        validate_solution(&p, &fit).expect("forced rotation fits");
    }

    #[test]
    fn reports_slicing_even_without_a_cut_requirement() {
        let mut p = ring(2, 0);
        p.demands = [4, 6]
            .map(|height| RectDemand2D {
                name: height.to_string(),
                width: 10,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .to_vec();
        let (solution, _) = candidate(&p, &Default::default()).expect("two strips");
        assert!(solution.guillotine);
        crate::two_d::geometry::assert_slicing(&solution);
    }

    #[test]
    fn shortcuts_respect_rotation_stock_and_relief() {
        let mut p = ring(3, 1);
        p.demands[0].can_rotate = false;
        assert!(candidate(&p, &Default::default()).is_none());
        p.demands[0].can_rotate = true;
        p.sheets[0].quantity = Some(0);
        assert!(candidate(&p, &Default::default()).is_none());
        p.sheets[0].quantity = Some(1);
        p.sheets[0].edge_kerf_relief = true;
        assert!(candidate(&p, &Default::default()).is_none());
    }

    #[test]
    fn a_full_contour_cannot_cover_another_piece_or_discard_a_zero_height_gap() {
        let mut builder = Builder {
            pieces: vec![Piece { demand: 0, tiles: [Tile { w: 1, h: 1, rotated: false }; 2] }],
            path: vec![],
            choices: vec![],
            height: 1,
            probes: 0,
            require_slicing: false,
        };
        for runs in [&[][..], &[Run { x: 0, w: 1, h: 0 }][..]] {
            let sweep = Sweep { project: project::<true>, limit: 5, order: Order::Contact };
            assert!(!builder.fill::<true>(runs, 1, 0, sweep, None));
            assert!(builder.path.is_empty());
        }
        assert_eq!(builder.probes, 2);
    }

    #[test]
    fn an_exact_pair_of_bands_is_a_valid_through_cut_candidate() {
        let mut p = ring(2, 0);
        p.demands[0].width = 5;
        p.demands[0].height = 10;
        p.demands[0].quantity = 2;
        let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
        let (s, optimal) = candidate(&p, &opts).expect("two halves");
        assert!(optimal && s.guillotine);
        crate::two_d::geometry::assert_slicing(&s);
    }
}
