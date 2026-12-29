//! Compact a strip by relocating one part at a time. A pose fixes the
//! orientation and transverse coordinate, but leaves its longitudinal
//! coordinate free. The order of the parts induces a directed acyclic
//! graph of separation constraints on those remaining coordinates.

use super::profile::Step;

// The most expensive operation is the first contact query for a pair of
// poses. Keep both the cache and the number of edge tests bounded, even
// when a caller supplies detailed outlines or many allowed angles.
const MAX_PIECES: usize = 20;
pub(super) const MAX_RELOCATION: usize = 128;
const MAX_POSES: usize = 256;
const MAX_VERTICES: usize = 1200;
// A path crosses at most 128 items. Each separation is bounded above
// by one width plus the gap (at most 2^19 ticks), so an absent edge can
// never contribute to a longest path. EMPTY marks a cache miss only.
const EMPTY: i64 = i64::MIN;
const SEPARATE: i64 = -(1 << 50);

pub(super) fn eligible(count: usize, edge_counts: impl Iterator<Item = usize>) -> bool {
    count <= MAX_PIECES && edge_counts.sum::<usize>() <= 256
}

#[derive(Clone, Copy)]
pub(super) struct Position {
    pub variant: usize,
    pub x: f64,
    pub y: f64,
}

struct Side {
    x: f64,
    y: f64,
    end_x: f64,
    end_y: f64,
    slope: f64,
    shift: f64,
}

impl Side {
    fn new((x, y): (f64, f64), (end_x, end_y): (f64, f64), gap: f64) -> Self {
        let dy = end_y - y;
        let dx = end_x - x;
        let slope = if dy == 0. { 0. } else { dx / dy };
        let shift = if gap == 0. || dy == 0. { 0. } else { gap * dx / dx.hypot(dy) * dy.signum() };
        Self { x, y, end_x, end_y, slope, shift }
    }

    // Only called for a non-horizontal edge. Use its original endpoints
    // exactly, including when the edge is nearly horizontal.
    fn x_at(&self, y: f64) -> f64 {
        if y == self.y {
            self.x
        } else if y == self.end_y {
            self.end_x
        } else if !self.slope.is_finite() {
            f64::INFINITY
        } else {
            self.x + (y - self.y) * self.slope
        }
    }
}

pub(super) struct Piece {
    row: usize,
    w: f64,
    h: f64,
    edges: Vec<Side>,
}

impl Piece {
    pub(super) fn new(row: usize, outline: &[(f64, f64)], gap: f64) -> Self {
        let w = outline.iter().map(|p| p.0).fold(0., f64::max);
        let h = outline.iter().map(|p| p.1).fold(0., f64::max);
        let edges = outline.windows(2).map(|w| Side::new(w[0], w[1], gap)).collect();
        Self { row, w, h, edges }
    }

    pub(super) fn height(&self) -> f64 {
        self.h
    }
}

/// With no gap, only the open overlap of two edge spans matters. A
/// horizontal edge on the boundary of a notch need not block the notch.
/// On the shared interval the difference in x is affine, so its supremum
/// is one of the two one-sided limits. O(left edges × right edges).
fn flush_contacts(left: &Piece, right: &Piece, dy: f64) -> f64 {
    let mut best = f64::NEG_INFINITY;
    for a in &left.edges {
        for b in &right.edges {
            let low = (a.y.min(a.end_y) + dy).max(b.y.min(b.end_y));
            let high = (a.y.max(a.end_y) + dy).min(b.y.max(b.end_y));
            if low < high {
                let at = if a.slope > b.slope { high } else { low };
                let contact = a.x_at(at - dy) - b.x_at(at);
                if !contact.is_finite() {
                    return f64::INFINITY;
                }
                best = best.max(contact);
            }
        }
    }
    best
}

/// Join two complementary profiles into a rectangle before searching individual
/// placements. A matching bounding area is only a hint. The original geometry
/// must still pass the solver's placement validator.
pub(super) fn paired_rows(
    pieces: &[Piece],
    areas: &[f64],
    counts: &[usize],
    height: f64,
    gap: f64,
) -> Option<Vec<Position>> {
    let mut left = counts.to_vec();
    let mut shelves = Vec::<(f64, f64, f64)>::new();
    let mut result = Vec::new();
    let mut top = 0.;
    while let Some(row) = left.iter().position(|&n| n > 0) {
        left[row] -= 1;
        let mut pair = None;
        'search: for (i, a) in pieces.iter().enumerate().filter(|(_, p)| p.row == row) {
            if !shelves.iter().any(|s| s.0 == a.h) && top + a.h > height {
                continue;
            }
            for (j, b) in pieces.iter().enumerate() {
                if left[b.row] == 0 || b.h != a.h {
                    continue;
                }
                let width = (areas[row] + areas[b.row]) / a.h;
                if width < a.w.max(b.w) || width >= a.w + b.w {
                    continue;
                }
                for (l, r) in [(i, j), (j, i)] {
                    let (p, q) = (&pieces[l], &pieces[r]);
                    let offset = flush_contacts(p, q, 0.);
                    if offset >= 0. && (offset + q.w - width).abs() <= width * 1e-12 {
                        let x = if gap == 0. {
                            offset
                        } else {
                            vertex_contacts(p, q, 0., gap, 1.)
                                .max(vertex_contacts(q, p, 0., gap, -1.))
                        };
                        if x.is_finite() {
                            pair = Some((l, r, b.row, x));
                            break 'search;
                        }
                    }
                }
            }
        }
        let (l, r, mate, dx) = pair?;
        left[mate] -= 1;
        let h = pieces[l].h;
        let idx = shelves.iter().position(|s| s.0 == h).unwrap_or_else(|| {
            shelves.push((h, 0., top));
            top += h + gap;
            shelves.len() - 1
        });
        let (_, x, y) = &mut shelves[idx];
        result.push(Position { variant: l, x: *x, y: *y });
        result.push(Position { variant: r, x: *x + dx, y: *y });
        *x += pieces[l].w.max(dx + pieces[r].w) + gap;
    }
    Some(result)
}

/// Contact of a vertex with a segment at fixed transverse offset. For
/// clearance g and vertical distance t, the longitudinal exclusion radius
/// is sqrt(g² - t²). On a segment x = m*y + c the unconstrained maximum
/// occurs at t = ±g*m/hypot(1,m). Clamp that point to the segment.
/// At fixed t, sliding two boundary points together along their segments
/// gives a linear function until one reaches an endpoint. Testing vertices
/// of both polygons therefore covers both ends of each edge pair.
fn vertex_contacts(vertices: &Piece, edges: &Piece, dy: f64, gap: f64, sign: f64) -> f64 {
    let mut best = f64::NEG_INFINITY;
    for p in &vertices.edges {
        let y = p.y + dy;
        for e in &edges.edges {
            let low = e.y.min(e.end_y);
            let high = e.y.max(e.end_y);
            // At exactly the positive gap there is no forbidden interval.
            if y + gap <= low || y - gap >= high {
                continue;
            }
            let at = (y - sign * e.shift).clamp(low, high);
            let x = if e.y == e.end_y {
                if sign > 0. { e.x.min(e.end_x) } else { e.x.max(e.end_x) }
            } else {
                e.x_at(at)
            };
            let radius = (gap * gap - (y - at) * (y - at)).max(0.).sqrt();
            let contact = sign * (p.x - x) + radius;
            if !contact.is_finite() {
                return f64::INFINITY;
            }
            best = best.max(contact);
        }
    }
    best
}

#[derive(Clone, Copy)]
struct Pose {
    variant: usize,
    y: f64,
    width: i64,
}

struct Graph<'a> {
    pieces: &'a [Piece],
    poses: Vec<Pose>,
    by_row: Vec<Vec<usize>>,
    cache: Vec<i64>,
    tick: f64,
    gap: f64,
}

impl Graph<'_> {
    /// Signed horizontal offset that moves b entirely past a. For concave
    /// parts this intentionally ignores any earlier, disconnected pockets.
    #[inline]
    fn distance(&mut self, a: usize, b: usize) -> i64 {
        let key = a * self.poses.len() + b;
        if self.cache[key] != EMPTY {
            return self.cache[key];
        }
        let offset = self.offset(a, b);
        self.cache[key] = offset;
        offset
    }

    fn offset(&self, a: usize, b: usize) -> i64 {
        let (p, q) = (self.poses[a], self.poses[b]);
        let (left, right) = (&self.pieces[p.variant], &self.pieces[q.variant]);
        let dy = p.y - q.y;
        let g = self.gap;
        if dy + left.h + g <= 0. || right.h + g <= dy {
            SEPARATE
        } else {
            let x = if g == 0. {
                flush_contacts(left, right, dy)
            } else {
                vertex_contacts(left, right, dy, g, 1.)
                    .max(vertex_contacts(right, left, -dy, g, -1.))
            };
            if x.is_finite() {
                (x.clamp(-right.w, left.w + g) / self.tick).ceil() as i64
            } else {
                p.width + (g / self.tick).ceil() as i64
            }
        }
    }

    /// Longest paths in topological order. The dual recurrence gives the
    /// width required to the right of each origin, including its own piece.
    fn bounds(&mut self, order: &[usize]) -> Bounds {
        let mut b = Bounds::default();
        for (i, &item) in order.iter().enumerate() {
            let mut x = 0;
            for (k, &prev) in order[..i].iter().enumerate() {
                x = x.max(b.left[k] + self.distance(prev, item));
            }
            b.left[i] = x;
            b.width = b.width.max(x + self.poses[item].width);
        }
        for (i, &item) in order.iter().enumerate().rev() {
            let mut x = self.poses[item].width;
            for (k, &next) in order.iter().enumerate().skip(i + 1) {
                x = x.max(b.right[k] + self.distance(item, next));
            }
            b.right[i] = x;
        }
        b
    }

    /// Every new path either bypasses the inserted part or passes through
    /// it. For one pose a prefix and suffix sweep price all n insertion
    /// points in O(n) cached queries. No candidate placement is materialized.
    fn insert(&mut self, order: &mut Vec<usize>, row: usize, random: &mut u64) -> i64 {
        let bound = self.bounds(order);
        let mut best = (i64::MAX, i64::MAX, u64::MAX, 0, 0);
        let mut suffix = [0; MAX_RELOCATION + 1];
        for j in 0..self.by_row[row].len() {
            let pose = self.by_row[row][j];
            suffix[order.len()] = self.poses[pose].width;
            for (i, &other) in order.iter().enumerate().rev() {
                suffix[i] = suffix[i + 1].max(bound.right[i] + self.distance(pose, other));
            }
            let mut left = 0;
            for (i, &right) in suffix[..=order.len()].iter().enumerate() {
                let through = left + right;
                let width = bound.width.max(through);
                if width <= best.0 {
                    best = best.min((width, through, next(random), i, pose));
                }
                if let Some(&other) = order.get(i) {
                    left = left.max(bound.left[i] + self.distance(other, pose));
                }
            }
        }
        order.insert(best.3, best.4);
        best.0
    }
}

struct Bounds {
    left: [i64; MAX_RELOCATION],
    right: [i64; MAX_RELOCATION],
    width: i64,
}

impl Default for Bounds {
    fn default() -> Self {
        Self { left: [0; MAX_RELOCATION], right: [0; MAX_RELOCATION], width: 0 }
    }
}

fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state
}

/// Reposition copies on a long strip without constructing the Cartesian
/// product of inventories. Reserve all starting poses first. Wall, stack and
/// opposite-wall contacts share the remaining space in a bounded cache.
pub(super) fn relocate(
    pieces: &[Piece],
    seed: &[Position],
    height: f64,
    gap: f64,
    limit: usize,
    moves: usize,
) -> Option<Vec<Position>> {
    if seed.is_empty() || seed.len() > MAX_RELOCATION || pieces.len() > 32 || moves == 0 {
        return None;
    }
    let scale = pieces.iter().map(|p| p.w).fold(height, f64::max).max(gap);
    let tick = super::strip_tick(scale, 18)?;
    let mut graph = Graph {
        pieces,
        poses: Vec::new(),
        by_row: vec![Vec::new(); pieces.iter().map(|p| p.row).max()? + 1],
        cache: Vec::new(),
        tick,
        gap,
    };
    // At most 3.125 MiB of offsets and 4096² edge comparisons. Do not let
    // extra orientations displace legal positions from the incumbent.
    let mut edges = 0;
    let mut ys = vec![Vec::new(); pieces.len()];
    let mut add = |v: usize, y: f64| {
        let p = &pieces[v];
        if let Some(&(_, id)) = ys[v].iter().find(|&&(at, _)| at == y) {
            return Some(id);
        }
        if ys[v].len() >= limit
            || graph.poses.len() >= 640
            || edges + p.edges.len() > 4096
            || y < 0.
            || y + p.h > height
        {
            return None;
        }
        let id = graph.poses.len();
        edges += p.edges.len();
        ys[v].push((y, id));
        graph.poses.push(Pose { variant: v, y, width: (p.w / tick).ceil() as i64 });
        graph.by_row[p.row].push(id);
        Some(id)
    };
    let mut order = Vec::with_capacity(seed.len());
    for p in seed {
        order.push(add(p.variant, p.y)?);
    }
    for (v, p) in pieces.iter().enumerate() {
        add(v, 0.);
        add(v, height - p.h);
    }
    for other in pieces {
        for (v, p) in pieces.iter().enumerate() {
            add(v, other.h + gap);
            add(v, height - p.h - other.h - gap);
        }
    }
    // Fill in the middle of the strip, including contacts inside the seed.
    for other in seed {
        for (v, p) in pieces.iter().enumerate() {
            add(v, other.y + pieces[other.variant].h + gap);
            add(v, other.y - p.h - gap);
        }
    }
    graph.cache = vec![EMPTY; graph.poses.len().pow(2)];
    let mut random = 0x2876ca15;
    let mut best = graph.bounds(&order).width;
    let mut winner = order.clone();
    let mut spent = 0;
    while spent < moves {
        let step = spent;
        spent += 1;
        if step > 0 && step.is_multiple_of(2 * seed.len()) {
            order.clone_from(&winner);
        }
        // Removing a part on a longest path can immediately reduce width.
        // Occasionally move a different one to free up a new pocket.
        let mut at = (next(&mut random) >> 32) as usize % order.len();
        if !step.is_multiple_of(3) {
            let bounds = graph.bounds(&order);
            at = (0..order.len())
                .map(|i| (at + i) % order.len())
                .find(|&i| bounds.left[i] + bounds.right[i] == bounds.width)?;
        }
        let pose = order.remove(at);
        let row = pieces[graph.poses[pose].variant].row;
        if step % 17 == 16 && step < 5 * seed.len() {
            let choices = &graph.by_row[row];
            let replacement = choices[(next(&mut random) >> 32) as usize % choices.len()];
            order.insert(at, replacement);
            continue;
        }
        // Later passes remove a small group before restoring it. This lets
        // two or more blocking parts exchange places across a tight channel.
        if spent < moves && step >= 5 * seed.len() && step.is_multiple_of(7) && order.len() >= 3 {
            let removed = order.remove((next(&mut random) >> 32) as usize % order.len());
            let other_row = pieces[graph.poses[removed].variant].row;
            graph.insert(&mut order, other_row, &mut random);
            spent += 1;
        }
        let width = graph.insert(&mut order, row, &mut random);
        if width < best {
            best = width;
            winner.clone_from(&order);
        }
    }
    let bounds = graph.bounds(&winner);
    Some(
        winner
            .into_iter()
            .enumerate()
            .map(|(i, k)| {
                let p = graph.poses[k];
                Position { variant: p.variant, x: bounds.left[i] as f64 * tick, y: p.y }
            })
            .collect(),
    )
}

/// Keep wall and stack heights in the original units. Rounding the stock
/// down and the part up on the longitudinal grid loses exact fits, even
/// a single full-height part. Prefer walls, then seed positions, then
/// contacts with parts at opposite walls and the middle of the span.
fn transverse_positions(
    pieces: &[Piece],
    path: &[Step],
    pitch: f64,
    height: f64,
    gap: f64,
    limit: usize,
) -> Vec<Vec<f64>> {
    let mut positions = Vec::with_capacity(pieces.len());
    for (v, p) in pieces.iter().enumerate() {
        let top = height - p.h;
        let mut ys = Vec::new();
        let mut add = |y: f64| {
            if ys.len() < limit.min(16) && (0.0..=top).contains(&y) && !ys.contains(&y) {
                ys.push(y);
            }
        };
        add(0.);
        add(top);
        for step in path.iter().filter(|s| s.variant == v) {
            add((step.band as f64 * pitch).min(top));
        }
        for other in pieces {
            let span = other.h + gap;
            add(span);
            add(top - span);
        }
        add(top * 0.5);
        positions.push(ys);
    }
    // Allocate one choice per variant per round. More proposed positions
    // cannot evict earlier rounds or disable the whole refinement.
    let mut slots = MAX_POSES;
    let mut edges = MAX_VERTICES;
    for round in 0..limit.min(16) {
        for (piece, ys) in pieces.iter().zip(&mut positions) {
            if round < ys.len() {
                if slots == 0 || piece.edges.len() > edges {
                    ys.truncate(round);
                } else {
                    slots -= 1;
                    edges -= piece.edges.len();
                }
            }
        }
    }
    positions
}

/// With n copies and k poses for the relocated row, one move takes
/// O(n² + nk) cached queries. Each distinct ordered pose pair incurs
/// at most one scan of its two sets of edges across all moves.
pub(super) fn improve(
    pieces: &[Piece],
    path: &[Step],
    pitch: f64,
    height: f64,
    gap: f64,
    budget: usize,
    limit: usize,
) -> Option<Vec<Position>> {
    if limit == 0
        || budget < path.len()
        || !eligible(path.len(), pieces.iter().map(|p| p.edges.len()))
    {
        return None;
    }
    let scale = pieces.iter().map(|p| p.w).fold(height, f64::max).max(gap);
    // Leave enough significant digits for the integer part of a sheet
    // coordinate. With a 256 mm scale this is 1/1024 mm. Finer binary
    // ticks can turn an exact contact into a shortfall when the two
    // origins are independently printed as shortest JSON decimals.
    let tick = super::strip_tick(scale, 18)?;
    let positions = transverse_positions(pieces, path, pitch, height, gap, limit);
    let mut graph = Graph {
        pieces,
        poses: Vec::new(),
        by_row: vec![Vec::new(); pieces.iter().map(|p| p.row).max()? + 1],
        cache: Vec::new(),
        tick,
        gap,
    };
    let mut initial = vec![0; path.len()];
    for (v, (p, mut ys)) in pieces.iter().zip(positions).enumerate() {
        ys.sort_unstable_by(f64::total_cmp);
        let start = graph.poses.len();
        for y in ys {
            graph.by_row[p.row].push(graph.poses.len());
            graph.poses.push(Pose { variant: v, y, width: (p.w / tick).ceil() as i64 });
        }
        for (idx, step) in path.iter().enumerate().filter(|(_, s)| s.variant == v) {
            let y = step.band as f64 * pitch;
            let nearest = graph.poses[start..]
                .iter()
                .enumerate()
                .min_by(|(_, a), (_, b)| (a.y - y).abs().total_cmp(&(b.y - y).abs()))?;
            initial[idx] = start + nearest.0;
        }
    }
    graph.cache = vec![EMPTY; graph.poses.len() * graph.poses.len()];
    initial[path.len() / 2..].reverse();
    let mut order = initial;
    let mut best = graph.bounds(&order).width;
    let mut winner = order.clone();
    // Vary tied choices reproducibly. A periodic forced move can break
    // a local minimum. Restart before the next sweep so that even a
    // forced move on the last step cannot skip the restart.
    let mut random = 0x431ee61d;
    let mut partial = Vec::with_capacity(path.len());
    for i in 0..budget.min(24 * path.len()) {
        if i != 0 && i.is_multiple_of(6 * path.len()) {
            order.clone_from(&winner);
        }
        let at = (next(&mut random) >> 32) as usize % order.len();
        let row = pieces[graph.poses[order[at]].variant].row;
        partial.clear();
        partial.extend_from_slice(&order[..at]);
        partial.extend_from_slice(&order[at + 1..]);
        std::mem::swap(&mut order, &mut partial);
        if i % 9 == 8 {
            let entries = &graph.by_row[row];
            let replacement = entries[(next(&mut random) >> 32) as usize % entries.len()];
            let slot = (next(&mut random) >> 32) as usize % (order.len() + 1);
            order.insert(slot, replacement);
            continue;
        }
        let width = graph.insert(&mut order, row, &mut random);
        if width < best {
            best = width;
            winner.clone_from(&order);
        }
    }
    let bound = graph.bounds(&winner);
    Some(
        winner
            .into_iter()
            .enumerate()
            .map(|(i, k)| {
                let p = graph.poses[k];
                Position { variant: p.variant, x: bound.left[i] as f64 * tick, y: p.y }
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flush_notch_only_blocks_the_overlapping_arm() {
        for gap in [0., 1.] {
            let elbow = [(0., 0.), (8., 0.), (8., 2.), (2., 2.), (2., 10.), (0., 10.), (0., 0.)];
            let rect = [(0., 0.), (6., 0.), (6., 4.), (0., 4.), (0., 0.)];
            let pieces = [Piece::new(0, &elbow, gap), Piece::new(1, &rect, gap)];
            let mut graph = Graph {
                pieces: &pieces,
                poses: vec![
                    Pose { variant: 0, y: 0., width: 8 },
                    Pose { variant: 1, y: 2. + gap, width: 6 },
                    Pose { variant: 1, y: 0., width: 6 },
                ],
                by_row: vec![vec![0], vec![1, 2]],
                cache: vec![EMPTY; 9],
                tick: 1.,
                gap,
            };
            assert_eq!(graph.distance(0, 1), 2 + gap as i64);
            assert_eq!(graph.distance(0, 2), 8 + gap as i64);
            assert_eq!(graph.distance(2, 0), 6 + gap as i64);
        }
    }

    #[test]
    fn a_negative_pair_translation_cannot_cross_the_left_wall() {
        // Even a sub-tolerance displacement matters at a hard stock edge.
        // Translate the first triangle's local frame slightly to the left.
        let d = 1e-13;
        let a = [(-d, 0.), (3. - d, 0.), (-d, 4.), (-d, 0.)];
        let b = [(3., 0.), (3., 4.), (0., 4.), (3., 0.)];
        let pieces = [Piece::new(0, &a, 0.), Piece::new(1, &b, 0.)];
        assert!(flush_contacts(&pieces[0], &pieces[1], 0.) < 0.);
        assert!(paired_rows(&pieces, &[6., 6.], &[1, 1], 4., 0.).is_none());
    }

    #[test]
    fn complementary_triangles_need_normal_clearance_and_room_between_shelves() {
        let mut pieces = Vec::new();
        for (row, scale) in [(0, 1.), (2, 2.)] {
            let (w, h) = (3. * scale, 4. * scale);
            pieces.push(Piece::new(row, &[(0., 0.), (w, 0.), (0., h), (0., 0.)], 1.));
            pieces.push(Piece::new(row + 1, &[(w, 0.), (w, h), (0., h), (w, 0.)], 1.));
        }
        let rows = |height| paired_rows(&pieces, &[6., 6., 24., 24.], &[1; 4], height, 1.);
        assert!(rows(12.).is_none(), "the two shelves need a gap too");
        let packed = rows(13.).expect("two shelves with clearance");
        assert_eq!(packed.len(), 4);
        for ([left, right], y) in packed.as_chunks::<2>().0.iter().zip([0., 5.]) {
            assert_eq!((left.y, right.y), (y, y));
            // Horizontal separation along a 3:4 slope projects to 4/5
            // of its length in the normal direction.
            assert!((right.x - left.x - 1.25).abs() < 1e-12);
        }
    }

    #[test]
    fn a_nearly_horizontal_bevel_cannot_certify_a_nonfinite_contact() {
        // The two edges coincide at zero clearance. With a positive gap
        // the contact moves inside a bevel whose dx/dy overflows.
        let rise = 1e-310;
        let gap = rise / 2.;
        let left = [(0., 0.), (3., 0.), (2., rise), (2., 4.), (0., 4.), (0., 0.)];
        let right = [(1., 0.), (0., rise), (0., 4.), (2., 4.), (2., 0.), (1., 0.)];
        let pieces = [Piece::new(0, &left, gap), Piece::new(1, &right, gap)];
        assert_eq!(flush_contacts(&pieces[0], &pieces[1], 0.), 2.);
        assert!(paired_rows(&pieces, &[8., 8.], &[1, 1], 4., gap).is_none());
        let mut graph = Graph {
            pieces: &pieces,
            poses: vec![Pose { variant: 0, y: 0., width: 3 }, Pose { variant: 1, y: 0., width: 2 }],
            by_row: vec![vec![0], vec![1]],
            cache: vec![EMPTY; 4],
            tick: 1.,
            gap,
        };
        // Conservative fallback separates the two bounding boxes by at
        // least one tick even though the requested clearance is tiny.
        assert_eq!(graph.distance(0, 1), 4);
        assert_eq!(graph.bounds(&[0, 1]).width, 6);
    }

    #[test]
    fn wall_and_stack_contacts_survive_non_grid_heights() {
        let piece = |h| Piece::new(0, &[(0., 0.), (4., 0.), (4., h), (0., h), (0., 0.)], 0.);
        let pieces = [piece(100.3), piece(50.15)];
        let path = [Step { variant: 1, band: 0, x: 0 }; 2];
        let poses = transverse_positions(&pieces, &path, 50.15, 100.3, 0., 2);
        assert_eq!(poses, [vec![0.], vec![0., 50.15]]);
        let result = improve(&pieces, &path, 50.15, 100.3, 0., 48, 2).expect("exact stack");
        assert!(result.iter().all(|p| p.x == 0.));
        assert_eq!((result[0].y - result[1].y).abs(), 50.15);
    }

    #[test]
    fn detailed_orders_keep_seed_and_wall_choices_within_the_cache_limits() {
        let pieces = (1..=32)
            .map(|i| {
                let h = f64::from(i);
                Piece::new(0, &[(0., 0.), (1., 0.), (1., h), (0., h), (0., 0.)], 0.)
            })
            .collect::<Vec<_>>();
        let seed = [Step { variant: 31, band: 3, x: 0 }];
        let poses = transverse_positions(&pieces, &seed, 1.25, 90., 0., 128);
        assert!(poses.iter().all(|ys| ys.len() >= 2));
        assert!(poses[31].starts_with(&[0., 58., 3.75]));
        let total = poses.iter().map(Vec::len).sum::<usize>();
        assert!(total <= MAX_POSES && 4 * total <= MAX_VERTICES);
    }

    #[test]
    fn chamfered_parts_run_out_of_edges_before_pose_slots() {
        let pieces = (1..=32)
            .map(|i| {
                let h = f64::from(i) + 2.;
                let outline = [
                    (1., 0.),
                    (3., 0.),
                    (4., 1.),
                    (4., h - 1.),
                    (3., h),
                    (1., h),
                    (0., h - 1.),
                    (0., 1.),
                    (1., 0.),
                ];
                Piece::new(0, &outline, 0.)
            })
            .collect::<Vec<_>>();
        let poses = transverse_positions(&pieces, &[], 1., 100., 0., 16);
        assert_eq!(poses.iter().map(Vec::len).sum::<usize>(), MAX_VERTICES / 8);
        assert!(poses.iter().all(|ys| (4..=5).contains(&ys.len())));
    }

    #[test]
    fn sloping_contacts_use_normal_clearance_and_respect_a_transverse_gap() {
        // Parallel edges with dx/dy = 3/4 require 5/4 times the normal
        // clearance horizontally. The closest point lies inside an edge.
        let outline = [(0., 0.), (10., 0.), (16., 8.), (6., 8.), (0., 0.)];
        let pieces = [Piece::new(0, &outline, 2.)];
        let mut graph = Graph {
            pieces: &pieces,
            poses: [0., 10.].map(|y| Pose { variant: 0, y, width: 32 }).to_vec(),
            by_row: vec![vec![0, 1]],
            cache: vec![EMPTY; 4],
            tick: 0.5,
            gap: 2.,
        };
        assert_eq!(graph.distance(0, 0), 25);
        assert_eq!(graph.distance(0, 1), SEPARATE);
        assert_eq!(graph.distance(1, 0), SEPARATE);
        assert_eq!(graph.bounds(&[0, 1, 0]).width, 57);
    }

    #[test]
    fn all_insertion_scores_match_rebuilding_the_order() {
        // This matrix includes absent edges, negative offsets and copies
        // sharing a pose. Recompute the entire longest path at every cut.
        let mut graph = Graph {
            pieces: &[],
            poses: [7, 5, 4, 6].map(|width| Pose { variant: 0, y: 0., width }).to_vec(),
            by_row: vec![vec![2, 3]],
            cache: vec![
                7, -2, 1, SEPARATE, 5, 5, SEPARATE, -1, 2, SEPARATE, 4, 3, SEPARATE, 5, -3, 6,
            ],
            tick: 1.,
            gap: 0.,
        };
        let mut random = 42;
        for n in 0..=6 {
            for mask in 0..(1 << n) {
                let mut order = (0..n).map(|i| (mask >> i) & 1).collect::<Vec<usize>>();
                let mut optimum = i64::MAX;
                for choice in [2, 3] {
                    for cut in 0..=n {
                        let mut trial = order.clone();
                        trial.insert(cut, choice);
                        optimum = optimum.min(graph.bounds(&trial).width);
                    }
                }
                assert_eq!(graph.insert(&mut order, 0, &mut random), optimum);
                assert_eq!(graph.bounds(&order).width, optimum);
            }
        }
    }

    #[test]
    fn relocation_caps_extra_poses_and_edges_without_losing_starting_positions() {
        let square = [(0., 0.), (1., 0.), (1., 1.), (0., 1.), (0., 0.)];
        let mut pieces: Vec<_> = (0..33).map(|_| Piece::new(0, &square, 0.)).collect();
        let seed: Vec<_> =
            (0..32).map(|i| Position { variant: i, x: 0., y: i as f64 * 3. }).collect();
        assert!(relocate(&pieces, &seed, 100., 0., 128, 1).is_none());
        pieces.pop();
        assert!(relocate(&pieces, &seed, 100., 0., 128, 0).is_none());
        let result = relocate(&pieces, &seed, 100., 0., 128, 32).expect("pose cap");
        assert_eq!(result.len(), 32);
        assert!(result.iter().all(|p| p.x == 0.));
        let outline = (0..=64)
            .map(|i| {
                let a = f64::from(i) * std::f64::consts::TAU / 64.;
                (1. + a.cos(), 1. + a.sin())
            })
            .collect::<Vec<_>>();
        let detailed: Vec<_> = (0..32).map(|_| Piece::new(0, &outline, 0.)).collect();
        let result = relocate(&detailed, &seed, 100., 0., 128, 32).expect("edge cap");
        assert_eq!(result.len(), 32);
        assert!(relocate(&pieces, &seed[..2], 100., 0., 128, 20).is_some());
    }

    #[test]
    fn relocation_keeps_clearance_and_respects_pose_and_order_limits() {
        let square = [(0., 0.), (1., 0.), (1., 1.), (0., 1.), (0., 0.)];
        let pieces = [Piece::new(0, &square, 0.5)];
        let seed = (0..MAX_RELOCATION)
            .map(|i| Position { variant: 0, x: i as f64 * 1.5, y: 0. })
            .collect::<Vec<_>>();
        let run = |path: &[Position], limit| relocate(&pieces, path, 2.5, 0.5, limit, 128);
        let result = run(&seed, 2).expect("second row is reachable");
        assert_eq!(result.len(), MAX_RELOCATION);
        assert!(result.iter().any(|p| p.y == 1.5));
        assert!(result.iter().all(|p| p.x < seed.last().expect("nonempty").x));
        for (i, p) in result.iter().enumerate() {
            assert!(p.variant == 0 && (p.y == 0. || p.y == 1.5));
            for other in &result[..i] {
                assert!(p.y != other.y || (p.x - other.x).abs() >= 1.5);
            }
        }
        assert!(run(&result, 1).is_none(), "never evict a seed pose");
        assert!(run(&[], 2).is_none());
        assert!(run(&[seed[0]; MAX_RELOCATION + 1], 2).is_none());
    }

    #[test]
    fn bounded_search_can_decline_without_losing_the_seed() {
        assert!(!eligible(21, [4].into_iter()));
        assert!(!eligible(2, [120, 137].into_iter()));
        let square = [(0., 0.), (1., 0.), (1., 1.), (0., 1.), (0., 0.)];
        let pieces = [Piece::new(0, &square, 0.)];
        let path = [Step { variant: 0, band: 0, x: 0 }; 2];
        assert!(improve(&pieces, &path, 1., 2., 0., 2, 0).is_none());
        assert!(improve(&pieces, &path, 1., 2., 0., 1, 1).is_none());
        let long_order = [path[0]; MAX_PIECES + 1];
        assert!(improve(&pieces, &long_order, 1., 2., 0., long_order.len(), 2).is_none());
        let one = improve(&pieces, &path, 1., 2., 0., 2, 1).expect("one pose");
        assert_eq!(one.len(), 2);
        assert!(one.iter().all(|p| p.y == 0.));
        assert_eq!(one[1].x, 1.);
    }

    #[test]
    fn a_positive_infinity_slope_bevel_takes_the_conservative_fallback() {
        let rise = 1e-310;
        let gap = rise / 2.;
        let left = [(0., 0.), (2., 0.), (3., rise), (3., 4.), (0., 4.), (0., 0.)];
        let right = [(0., 0.), (1., rise), (1., 4.), (2., 4.), (2., 0.), (0., 0.)];
        let pieces = [Piece::new(0, &left, gap), Piece::new(1, &right, gap)];
        assert!(flush_contacts(&pieces[0], &pieces[1], rise / 2.).is_infinite());
        assert!(vertex_contacts(&pieces[0], &pieces[1], 0., gap, 1.).is_infinite());
        let mut graph = Graph {
            pieces: &pieces,
            poses: vec![Pose { variant: 0, y: 0., width: 3 }, Pose { variant: 1, y: 0., width: 2 }],
            by_row: vec![vec![0], vec![1]],
            cache: vec![EMPTY; 4],
            tick: 1.,
            gap,
        };
        assert_eq!(graph.distance(0, 1), 4);
    }
}
