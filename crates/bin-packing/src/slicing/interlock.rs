//! Non-slicing alternatives for a complete catalogue of repeated parts.
//! Use prices from the cutting-stock relaxation to look for a pattern
//! worth more than any through-cut pattern. Only concrete layouts can
//! improve the result. This module never contributes to a lower bound.

use super::{Grid, Pattern, integer_prices, lane, select_via_lp, solve_master_lp};

type Point = [u32; 3];
/// Index into the slicing arena (followed by the leaves), and translation.
pub(super) type Assembly = Vec<(usize, Point)>;

/// Try three centrally reflected pairs at corners of the bin. The first
/// corner is fixed by reflection symmetry. Different rotations of the same
/// item are allowed only when present in the input grid.
fn corners(grid: &Grid, size: Point, start: usize, kind: usize) -> Option<Assembly> {
    let mut pairs = Vec::new();
    for (index, (&edge, leaf)) in grid.edges.iter().zip(&grid.leaves).enumerate() {
        if lane(leaf.counts, kind) == 0 {
            continue;
        }
        let room: Point = std::array::from_fn(|a| size[a] - edge[a]);
        if (0..3).all(|a| room[a] < edge[a]) {
            continue;
        }
        // Opposite corners represent the same pair. Keep the four on x=0.
        for mask in 0..4 {
            let p = [
                0,
                if mask & 1 == 0 { 0 } else { room[1] },
                if mask & 2 == 0 { 0 } else { room[2] },
            ];
            let other: Point = std::array::from_fn(|a| room[a] - p[a]);
            pairs.push((start + index, edge, [p, other]));
        }
    }
    let disjoint = |i: usize, j: usize| {
        let (_, a, [p, _]) = pairs[i];
        let (_, b, others) = pairs[j];
        // The reflected first box has exactly the two reflected tests.
        others.into_iter().all(|q| (0..3).any(|k| p[k] + a[k] <= q[k] || q[k] + b[k] <= p[k]))
    };
    for i in (0..pairs.len()).step_by(4) {
        for j in 0..pairs.len() {
            if !disjoint(i, j) {
                continue;
            }
            for k in j + 1..pairs.len() {
                if disjoint(i, k) && disjoint(j, k) {
                    return Some(
                        [i, j, k]
                            .into_iter()
                            .flat_map(|r| {
                                let (index, _, points) = pairs[r];
                                points.map(|p| (index, p))
                            })
                            .collect(),
                    );
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Default)]
struct Cell {
    value: u64,
    id: usize,
}

/// Arrange four disjoint strips in a pinwheel on a face, leaving a central
/// hole. A fifth layer can occupy the rest of the bin behind that face.
/// For fixed left and right thicknesses the two upper arms depend only on
/// top thickness, the two lower arms only on bottom thickness. Sweeping the
/// latter backwards lets us maintain the best compatible upper pair so far.
fn pinwheel(grid: &Grid, size: Point, cells: &[Cell], minimum: u64) -> Option<Assembly> {
    let mut best = minimum;
    let mut winner = None;
    let mut work = 0;
    for z in 0..3 {
        let (x, y) = ((z + 1) % 3, (z + 2) % 3);
        let (u, v) = (size[x], size[y]);
        let point = |a, b, c| {
            let mut p = [0; 3];
            p[x] = a;
            p[y] = b;
            p[z] = c;
            p
        };
        let get = |a, b, c| {
            let mut id = 0;
            for (axis, side) in point(a, b, c).into_iter().enumerate() {
                let pos = grid.axes[axis].partition_point(|&s| s <= side);
                if pos == 0 {
                    return Cell::default();
                }
                id += (pos - 1) * grid.stride[axis];
            }
            cells[id]
        };
        for &depth in &grid.axes[z] {
            let back = get(u, v, size[z] - depth);
            for &l in &grid.axes[x] {
                for &r in grid.axes[x].iter().take_while(|&&r| r <= u - l) {
                    let mut tops = grid.axes[y].iter().copied().peekable();
                    let mut upper = (0, 0, Cell::default(), Cell::default());
                    for &b in grid.axes[y].iter().rev() {
                        work += 1;
                        if work > 16_384 {
                            return winner;
                        }
                        while let Some(t) = tops.next_if(|&t| t <= v - b) {
                            let left = get(l, v - t, depth);
                            let top = get(u - r, t, depth);
                            if left.value + top.value > upper.0 {
                                upper = (left.value + top.value, t, left, top);
                            }
                        }
                        if upper.0 == 0 {
                            continue;
                        }
                        let right = get(r, v - b, depth);
                        let bottom = get(u - l, b, depth);
                        let value = upper.0 + right.value + bottom.value + back.value;
                        if value <= best {
                            continue;
                        }
                        let (_, t, left, top) = upper;
                        best = value;
                        winner = Some(
                            [
                                (left, point(0, 0, 0)),
                                (top, point(0, v - t, 0)),
                                (right, point(u - r, b, 0)),
                                (bottom, point(l, 0, 0)),
                                (back, point(0, 0, depth)),
                            ]
                            .into_iter()
                            .filter(|(c, _)| c.value > 0)
                            .map(|(c, p)| (c.id, p))
                            .collect(),
                        );
                    }
                }
            }
        }
    }
    winner
}

/// At most one extra pattern per type plus one pinwheel. LP prices
/// select templates only. Replaying the chosen trees enforces demand.
pub(super) fn improve(
    grid: &Grid,
    size: Point,
    starts: &[usize],
    arena: &[Pattern],
    demand: &[usize],
    lower: u64,
    limit: usize,
) -> Option<(Vec<usize>, Vec<Assembly>)> {
    let mut counts: Vec<_> = arena[starts[grid.cells - 1]..].iter().map(|p| p.counts).collect();
    let lp = solve_master_lp(&counts, demand)?;
    let (prices, maximum) = integer_prices(&lp, &counts, demand.len());
    let mut extra = Vec::new();
    for (i, &price) in prices.iter().take(demand.len()).enumerate() {
        if 6 * price > maximum
            && let Some(stencil) = corners(grid, size, arena.len(), i)
        {
            counts.push(6 << (8 * i));
            extra.push(stencil);
        }
    }
    let cells: Vec<_> = starts
        .windows(2)
        .map(|range| {
            (range[0]..range[1])
                .map(|id| {
                    let value = (0..demand.len())
                        .map(|i| prices[i] * lane(arena[id].counts, i) as u64)
                        .sum();
                    Cell { value, id }
                })
                .max_by_key(|c| c.value)
                .unwrap_or_default()
        })
        .collect();
    if let Some(stencil) = pinwheel(grid, size, &cells, maximum) {
        counts.push(stencil.iter().map(|&(i, _)| arena[i].counts).sum());
        extra.push(stencil);
    }
    if extra.is_empty() {
        return None;
    }
    let picked = select_via_lp(&counts, demand, lower, limit)?;
    Some((picked, extra))
}
