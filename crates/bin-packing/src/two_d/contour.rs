//! Fast one-sheet construction from the projections of the empty region.
//! A failed construction says nothing about feasibility. The shape of a
//! completed layout, rather than any pruning decision, proves that it fits.

use std::cmp::Reverse;

use super::model::gcd;
use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution, cut_plan};
use crate::axis::area_u64;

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

fn deficit(mask: u128, target: u32) -> u32 {
    // The zero-length subset is always reachable, so this cannot exceed t.
    mask.rotate_left(127 - target % 128).leading_zeros()
}

// Compute two independent lower bounds on unavoidable empty area in O(r)
// for r runs. Vertical lines have constant headroom within each run. For
// horizontal lines a monotone stack groups equally wide connected intervals
// until they merge with a neighbor. Each level is pushed and popped once.
// Take the maximum: both bounds may charge the same empty cells.
fn scan(
    runs: &[Run],
    mut rows: impl FnMut(u32, u32) -> u64,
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
            horizontal += rows(x - left, thickness);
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
            |len, count| area_u64(count, deficit(rays.x, len)),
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

fn project<const EXACT: bool>(pieces: &[Piece], mut remaining: u32, runs: &[Run]) -> Projection {
    let mut rays = Rays { x: 1, y: 1 };
    while remaining != 0 {
        let i = remaining.trailing_zeros() as usize;
        remaining &= remaining - 1;
        rays = rays.add::<EXACT>(pieces[i].tiles);
    }
    Projection::new(runs, rays)
}

#[derive(Clone, Copy)]
struct Sweep<F> {
    project: F,
    limit: usize,
    prefer_low_loss: bool,
}

struct Builder {
    pieces: Vec<Piece>,
    path: Vec<(usize, u32, u32, Tile)>,
    height: u32,
    probes: usize,
}

impl Builder {
    fn search(&mut self, width: u32, slack: u64) -> bool {
        // The normal direction keeps the existing contact and area order.
        // Slack can force a gap along the middle of a run, which this
        // constructor cannot skip. From the perpendicular direction the
        // same gap may be a whole short step, removable in one operation.
        if self.sweep(width, slack, false) {
            return true;
        }
        if slack == 0 || self.probes == 1 {
            return false;
        }
        let old_height = self.height;
        self.height = width;
        for p in &mut self.pieces {
            for tile in &mut p.tiles {
                std::mem::swap(&mut tile.w, &mut tile.h);
            }
        }
        if !self.sweep(old_height, slack, true) {
            return false;
        }
        for (_, x, y, tile) in &mut self.path {
            std::mem::swap(x, y);
            std::mem::swap(&mut tile.w, &mut tile.h);
        }
        true
    }

    fn sweep(&mut self, width: u32, slack: u64, perpendicular: bool) -> bool {
        let limit = self.probes + (if perpendicular { 2 } else { 4 }) * self.pieces.len();
        let root = Run { x: 0, w: width, h: self.height };
        let all = (1 << self.pieces.len()) - 1;
        // Every allowed tile fits within these axes. For targets below
        // 128, larger sums can never contribute to any predecessor.
        if width < u128::BITS && self.height < u128::BITS {
            self.fill::<true>(
                &[root],
                all,
                slack,
                Sweep { project: project::<true>, limit, prefer_low_loss: perpendicular },
            )
        } else {
            self.fill::<true>(
                &[root],
                all,
                slack,
                Sweep { project: project::<false>, limit, prefer_low_loss: perpendicular },
            )
        }
    }

    // The highest headroom is the topmost unfilled row. In a tiling, the
    // leftmost cell in this run forces its tile's top-left corner. No
    // coordinate choices remain. Bound *all* visits, including failures,
    // linearly in n. O(n² log n) time including sorting, O(n²) stack data.
    fn fill<const SPLIT: bool>(
        &mut self,
        runs: &[Run],
        remaining: u32,
        slack: u64,
        sweep: Sweep<impl Fn(&[Piece], u32, &[Run]) -> Projection + Copy>,
    ) -> bool {
        if remaining == 0 {
            return true;
        }
        // Even a perfect suffix needs one visit per remaining piece.
        let reserve = if SPLIT { remaining.count_ones() as usize - 1 } else { 0 };
        if self.probes + reserve >= sweep.limit {
            return false;
        }
        self.probes += 1;
        let projection = (sweep.project)(&self.pieces, remaining, runs);
        if projection.minimum > slack {
            return false;
        }
        let Some((at, &run)) = runs.iter().enumerate().min_by_key(|(_, r)| (Reverse(r.h), r.w))
        else {
            return false;
        };
        let left = at.checked_sub(1).map_or(0, |i| runs[i].h);
        let right = runs.get(at + 1).map_or(0, |r| r.h);
        let mut choices = Vec::with_capacity(2 * remaining.count_ones() as usize);
        let mut previous = None;
        for (i, piece) in self.pieces.iter().enumerate() {
            if remaining & (1 << i) == 0 || previous == Some(piece.tiles) {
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
                let penalty = if sweep.prefer_low_loss { estimate } else { 0 };
                let edge = run.h - tile.h;
                let contacts = u8::from(tile.w == run.w)
                    + u8::from(edge == left)
                    + u8::from(tile.w == run.w && edge == right);
                choices.push((
                    Reverse((contacts, Reverse(penalty), area_u64(tile.w, tile.h))),
                    i,
                    tile,
                ));
            }
        }
        choices.sort_unstable_by_key(|&(score, i, tile)| (score, i, tile.rotated));
        for (_, i, tile) in choices {
            if (SPLIT && self.probes + reserve > sweep.limit)
                || (!SPLIT && self.probes >= sweep.limit)
            {
                break;
            }
            let next = Profile::cover(runs, at, tile.w, tile.h);
            self.path.push((i, run.x, self.height - run.h, tile));
            if self.fill::<SPLIT>(next.as_slice(), remaining ^ (1 << i), slack, sweep) {
                return true;
            }
            self.path.pop();
        }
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
                sweep,
            )
    }
}

/// A one-sheet witness certifies sheet count. The boolean additionally
/// certifies the remaining objectives, permitting an early return in Auto.
pub(super) fn candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Option<(TwoDSolution, bool)> {
    candidate_with(problem, options, Builder::search)
}

// Static dispatch lets tests vary only the pruning rule, including on failed searches.
fn candidate_with(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    search: impl FnOnce(&mut Builder, u32, u64) -> bool,
) -> Option<(TwoDSolution, bool)> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    if sheet.quantity == Some(0) || sheet.edge_kerf_relief || problem.demands.len() > MAX_PARTS {
        return None;
    }
    let n: usize = problem.demands.iter().map(|d| d.quantity).sum();
    if !(2..=MAX_PARTS).contains(&n) {
        return None;
    }
    // Padding every rectangle and the sheet once enforces kerf on either
    // separating axis, without charging it against the outer boundary.
    let k = sheet.kerf;
    let (width, height) = (sheet.width + k, sheet.height + k);
    let capacity = area_u64(width, height);
    let mut spare = capacity;
    let mut pieces = Vec::with_capacity(n);
    let (mut gx, mut gy) = (0, 0);
    for (i, d) in problem.demands.iter().enumerate() {
        let (w, h) = (d.width + k, d.height + k);
        spare = spare.checked_sub(area_u64(w, h).checked_mul(d.quantity as u64)?)?;
        let mut tiles = [Tile::default(); 2];
        if w <= width && h <= height {
            tiles[0] = Tile { w, h, rotated: false };
        }
        if d.can_rotate && w != h && h <= width && w <= height {
            tiles[1] = Tile { w: h, h: w, rotated: true };
        }
        for t in tiles {
            gx = gcd(gx, t.w);
            gy = gcd(gy, t.h);
        }
        pieces.extend(std::iter::repeat_n(Piece { demand: i, tiles }, d.quantity));
    }
    // Sparse jobs generally need no interlocking, so leave them to the
    // ordinary constructors. Each prepared item has a fitting orientation.
    if spare > capacity / 8 || gx == 0 || gy == 0 {
        return None;
    }
    for piece in &mut pieces {
        for t in &mut piece.tiles {
            t.w /= gx;
            t.h /= gy;
        }
    }
    // Every line's occupied length is a multiple of its axis unit.
    let (w, h) = (width / gx, height / gy);
    let slack = area_u64(w, h).checked_sub((capacity - spare) / area_u64(gx, gy))?;
    let mut builder = Builder { pieces, path: Vec::with_capacity(n), height: h, probes: 0 };
    if !search(&mut builder, w, slack) {
        return None;
    }
    let mut placements: Vec<_> = builder
        .path
        .into_iter()
        .map(|(index, x, y, t)| Placement2D {
            name: problem.demands[builder.pieces[index].demand].name.clone(),
            x: x.saturating_mul(gx),
            y: y.saturating_mul(gy),
            width: t.w.saturating_mul(gx),
            height: t.h.saturating_mul(gy),
            rotated: t.rotated,
        })
        .collect();
    let guillotine = cut_plan::is_slicing(&placements, width, height);
    if options.guillotine_required && !guillotine {
        return None;
    }
    for part in &mut placements {
        part.width -= k;
        part.height -= k;
    }
    let solution = TwoDSolution::from_layouts(
        "contour",
        guillotine,
        &problem.sheets,
        vec![(0, placements)],
        Vec::new(),
        SolverMetrics2D {
            iterations: 1,
            explored_states: builder.probes,
            notes: vec!["one sheet proves the minimum sheet count".into()],
        },
        options.min_usable_side,
    )
    .ok()?;
    // In an exact padded tiling every (k+1)-square contains material:
    // the tile at its last cell has material at most k cells up and left.
    let optimal = spare == 0 && (k == 0 || options.min_usable_side > k);
    Some((solution, optimal))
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
    if sheet.edge_kerf_relief || !(2..=MAX_PARTS).contains(&rows.len()) {
        return None;
    }
    let k = sheet.kerf;
    let width = sheet.width.checked_add(k)?;
    let height = sheet.height.checked_add(k)?;
    let capacity = area_u64(width, height);
    let mut spare = capacity;
    let mut pieces = Vec::with_capacity(rows.len());
    let (mut gx, mut gy) = (0u32, 0u32);
    for &row in rows {
        let d = &demands[row];
        let w = d.width.checked_add(k)?;
        let h = d.height.checked_add(k)?;
        spare = spare.checked_sub(area_u64(w, h))?;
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
        pieces.push(Piece { demand: row, tiles });
    }
    if gx == 0 || gy == 0 {
        return None;
    }
    for piece in &mut pieces {
        for t in &mut piece.tiles {
            t.w /= gx;
            t.h /= gy;
        }
    }
    let (w, h) = (width / gx, height / gy);
    let slack = area_u64(w, h).checked_sub((capacity - spare) / area_u64(gx, gy))?;
    let mut builder =
        Builder { pieces, path: Vec::with_capacity(rows.len()), height: h, probes: 0 };
    if !builder.search(w, slack) {
        return None;
    }
    let mut placements: Vec<_> = builder
        .path
        .into_iter()
        .map(|(index, x, y, t)| Placement2D {
            name: demands[builder.pieces[index].demand].name.clone(),
            x: x.saturating_mul(gx),
            y: y.saturating_mul(gy),
            width: t.w.saturating_mul(gx),
            height: t.h.saturating_mul(gy),
            rotated: t.rotated,
        })
        .collect();
    if guillotine_required && !cut_plan::is_slicing(&placements, width, height) {
        return None;
    }
    for part in &mut placements {
        part.width -= k;
        part.height -= k;
    }
    Some(placements)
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
            let adaptive = solve_2d_adaptive(p, Default::default()).expect("one sheet");
            assert!(adaptive.count_optimal && adaptive.stopped_on_bound);
            assert_eq!(adaptive.solution.sheet_count, 1);
        }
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
        cut_plan::plan_cuts(&solution, &Default::default()).expect("cut between strips");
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
}
