//! Pack repeated types in count space, then reconstruct the chosen layouts.
//! Every count vector has a geometric witness. Deleting leaves realizes any
//! smaller vector. If the full set of maximal vectors costs too much, keep
//! one tree per score in each smaller cuboid and mix scores at the final
//! split. Search for a three-bin to two-bin exchange before placing boxes.
//! When through-cuts are optional, the full catalogue can also supply the
//! arms of a pinwheel or individual leaves for reflected corner pairs.

mod interlock;

use std::collections::BTreeSet;

/// Legal orientations for a single demand row. R carries the original
/// rotation tag even if two orientations have the same extents.
pub(crate) struct Part<R> {
    pub quantity: usize,
    pub orientations: Vec<([u32; 3], R)>,
}

pub(crate) struct Packing<T> {
    pub layouts: Vec<(usize, Vec<T>)>,
    pub explored: usize,
    pub sampled: Option<usize>,
    pub interlocked: bool,
}

fn volume([x, y, z]: [u32; 3]) -> u64 {
    u64::from(x).saturating_mul(u64::from(y)).saturating_mul(u64::from(z))
}

// One byte per type. Volume limits the sum of *all* lanes of any tree to
// 127, even before deleting surplus leaves. Thus addition has no carries
// and subtraction with a sentinel in each byte has no borrows.
const HIGH: u64 = 0x8080_8080_8080_8080;
pub(crate) const MAX_TYPES: usize = 8;
const MAX_SIDE_VALUES: usize = 64;
const MAX_CELLS: usize = 4096;
const MAX_NODES: usize = 32_768;
const MAX_WORK: usize = 2_000_000;
const MAX_PRICED_CELLS: usize = 32_768;
const MAX_PIVOTS: usize = 256;

pub(crate) fn covers(a: u64, b: u64) -> bool {
    ((a | HIGH) - b) & HIGH == HIGH
}

#[derive(Clone, Copy)]
enum Witness {
    Box(usize, usize),
    Cut { axis: usize, offset: u32, left: usize, right: usize },
}

#[derive(Clone, Copy)]
struct Pattern {
    counts: u64,
    witness: Witness,
}

// Reject before mutating. Exhausting this budget drops the full catalogue
// and lets the caller try the smaller sample.
fn insert(front: &mut Vec<Pattern>, p: Pattern, budget: &mut usize) -> Option<()> {
    *budget = budget.checked_sub(1 + front.len())?;
    if !front.iter().any(|other| covers(other.counts, p.counts)) {
        front.retain(|other| !covers(p.counts, other.counts));
        front.push(p);
    }
    Some(())
}

// Only attainable lengths matter for compact slicing trees. The smaller
// child uses one such length. Round the remainder down to another one.
// Work and space depend on distinct sums, never the numeric bin dimensions.
fn lengths(cap: u32, edges: &[[u32; 3]], axis: usize) -> Option<Vec<u32>> {
    let mut sums = Vec::new();
    let mut pending = BTreeSet::from([0u32]);
    while let Some(s) = pending.pop_first() {
        if s > 0 {
            sums.push(s);
        }
        for size in edges {
            // At u32::MAX, saturating addition would reinsert the current sum.
            if size[axis] <= cap - s
                && pending.insert(s + size[axis])
                && sums.len() + pending.len() > MAX_SIDE_VALUES
            {
                return None;
            }
        }
    }
    Some(raster(cap, &sums))
}

// Two attainable widths with the same largest possible complement offer
// identical cuts to the rest of the tree. Keep only the largest such width.
// If a parent of width floor_S(cap - u) contains children a,b, grow a to
// x = floor_S(cap - (u+b)), then b to floor_S(cap - (u+x)). Both complements
// are attainable sums, and the grown pair still fits the parent. Applying
// this at each split preserves a witness for every slicing pattern.
// The two indices move in opposite directions, so this costs O(|S|).
fn raster(cap: u32, sums: &[u32]) -> Vec<u32> {
    let mut values = Vec::new();
    let mut end = sums.len();
    for outside in std::iter::once(0).chain(sums.iter().copied()) {
        while end > 0 && sums[end - 1] > cap - outside {
            end -= 1;
        }
        if end == 0 {
            break;
        }
        let width = sums[end - 1];
        if values.last() != Some(&width) {
            values.push(width);
        }
    }
    values.reverse();
    values
}

// A child never references the same or a later cell. Both the full and
// the priced catalogue use the same axis grid and legal splits.
struct Grid {
    edges: Vec<[u32; 3]>,
    leaves: Vec<Pattern>,
    axes: [Vec<u32>; 3],
    stride: [usize; 3],
    cells: usize,
}

impl Grid {
    fn new<R>(parts: &[Part<R>], size: [u32; 3]) -> Option<Self> {
        let mut edges = Vec::new();
        let mut leaves = Vec::new();
        for (i, d) in parts.iter().enumerate() {
            let start = edges.len();
            for (r, &(dims, _)) in d.orientations.iter().enumerate() {
                if (0..3).all(|a| dims[a] <= size[a]) && !edges[start..].contains(&dims) {
                    edges.push(dims);
                    leaves.push(Pattern { counts: 1 << (8 * i), witness: Witness::Box(i, r) });
                }
            }
            if start == edges.len() {
                return None;
            }
        }
        let axes = [
            lengths(size[0], &edges, 0)?,
            lengths(size[1], &edges, 1)?,
            lengths(size[2], &edges, 2)?,
        ];
        let stride = [1, axes[0].len(), axes[0].len() * axes[1].len()];
        let cells = stride[2] * axes[2].len();

        Some(Self { edges, leaves, axes, stride, cells })
    }

    fn fitting(&self, cell: usize) -> impl Iterator<Item = Pattern> + '_ {
        let dims: [u32; 3] =
            std::array::from_fn(|a| self.axes[a][cell / self.stride[a] % self.axes[a].len()]);
        self.edges
            .iter()
            .zip(&self.leaves)
            .filter_map(move |(edge, leaf)| (0..3).all(|a| edge[a] <= dims[a]).then_some(*leaf))
    }

    fn splits(&self, cell: usize) -> impl Iterator<Item = (usize, u32, usize, usize)> + '_ {
        self.axes.iter().enumerate().flat_map(move |(axis, values)| {
            let step = self.stride[axis];
            let pos = cell / step % values.len();
            let len = values[pos];
            let base = cell - pos * step;
            values.iter().enumerate().take_while(move |&(_, x)| *x <= len / 2).map(
                move |(l, &offset)| {
                    let r = values.partition_point(|&x| x <= len - offset) - 1;
                    (axis, offset, base + l * step, base + r * step)
                },
            )
        })
    }
}

// Cartesian product of axis lengths, shortest first on each axis.
// The flat arena stores child witnesses once, even when reused by many
// parents. With F patterns per cell and S lengths per axis, constructing
// a cell costs O(S F³) worst case. MAX_WORK limits the total scan work.
fn catalogue(grid: &Grid, node_limit: usize) -> Option<(Vec<Pattern>, Vec<usize>)> {
    let cells = grid.cells;
    if cells > MAX_CELLS {
        return None;
    }
    let mut budget = MAX_WORK;
    let mut arena: Vec<Pattern> = Vec::new();
    let mut starts = vec![0];
    let mut front = Vec::new();
    for cell in 0..cells {
        for leaf in grid.fitting(cell) {
            insert(&mut front, leaf, &mut budget)?;
        }
        for (axis, offset, a, b) in grid.splits(cell) {
            if starts[b] == starts[b + 1] {
                continue;
            }
            for left in starts[a]..starts[a + 1] {
                // Swapping equal children leaves the same count vector.
                let first = if a == b { left } else { starts[b] };
                for right in first..starts[b + 1] {
                    let counts = arena[left].counts + arena[right].counts;
                    let witness = Witness::Cut { axis, offset, left, right };
                    insert(&mut front, Pattern { counts, witness }, &mut budget)?;
                }
            }
        }
        if arena.len() + front.len() > node_limit {
            return None;
        }
        arena.append(&mut front);
        starts.push(arena.len());
    }
    Some((arena, starts))
}

// When a full frontier is too costly, keep one winning tree per direction.
// Direction zero maximizes volume. Each other direction first maximizes
// copies of one type, breaking ties by volume. All scores are additive:
// one extra copy outweighs an entire bin. At most 127 bonuses plus one
// bin's volume (<= 2^45) fit comfortably in u64.
#[derive(Clone, Copy, Default)]
struct Winner {
    score: u64,
    id: usize,
}

// O(D * (E + S) * C) time, O(D * C) storage for D directions,
// E orientations, S distinct sums per axis and C cuboids. No search
// failure or score from this approximation is used as a lower bound.
fn priced<R>(
    grid: &Grid,
    parts: &[Part<R>],
    capacity: u64,
) -> Option<(Vec<Pattern>, usize, usize)> {
    let directions = parts.len() + 1;
    if grid.cells > MAX_PRICED_CELLS {
        return None;
    }
    let mut arena: Vec<Pattern> = Vec::new();
    let mut states = Vec::<Winner>::with_capacity(grid.cells * directions);
    let mut roots = vec![Vec::new(); directions];
    // Charge nonempty split scores. Leaf proposals have a separate bound
    // of 48 orientations times 9 directions per cell.
    let mut work = MAX_WORK;
    for cell in 0..grid.cells {
        let last = cell + 1 == grid.cells;
        let mut winners = [None; MAX_TYPES + 1];
        let mut propose = |j: usize, score: u64, p: Pattern| {
            if last {
                roots[j].push(p);
            } else if winners[j].is_none_or(|(s, _)| s < score) {
                winners[j] = Some((score, p));
            }
        };
        for leaf in grid.fitting(cell) {
            let i = leaf.counts.trailing_zeros() as usize / 8;
            let v = volume(parts[i].orientations[0].0);
            for j in 0..directions {
                propose(j, if j == i + 1 { v + capacity + 1 } else { v }, leaf);
            }
        }
        for (axis, offset, a, b) in grid.splits(cell) {
            // The second child is at least as wide along the split axis.
            // If a leaf fits the first, it fits both in every scoring direction.
            if states[a * directions].score == 0 {
                continue;
            }
            work = work.checked_sub(directions)?;
            for j in 0..directions {
                let x = states[a * directions + j];
                let y = states[b * directions + j];
                let counts = arena[x.id].counts + arena[y.id].counts;
                let witness = Witness::Cut { axis, offset, left: x.id, right: y.id };
                propose(j, x.score + y.score, Pattern { counts, witness });
            }
        }
        if last {
            break;
        }
        let start = arena.len();
        for winner in &winners[..directions] {
            if let Some((score, p)) = *winner {
                // Equal counts in this cuboid have the same price in every
                // direction. Share one witness even if the cuts differ.
                let id = match arena[start..].iter().position(|s| s.counts == p.counts) {
                    Some(i) => start + i,
                    None => {
                        arena.push(p);
                        arena.len() - 1
                    }
                };
                states.push(Winner { score, id });
            } else {
                states.push(Winner::default());
            }
        }
    }
    // A suboptimal last cut may supply a much better mix for the other
    // bins. Keep all distinct count vectors, with one concrete witness.
    let start = arena.len();
    let mut seen = BTreeSet::new();
    for p in roots.into_iter().flatten() {
        if seen.insert(p.counts) {
            arena.push(p);
        }
    }
    // A cut separates its children physically. They can optimize different
    // scores, too. Only do this at the root (at most 3 * 32 * 9² pairs).
    // If m positive sums fit in half a side, adding the largest of
    // these to each gives m more distinct attainable sums above it.
    // The 64-sum cap applies before raster reduction, so m <= 32.
    // Preserve the original prefix so the greedy mix can never get worse.
    let original = arena.len() - start;
    for (axis, offset, a, b) in grid.splits(grid.cells - 1) {
        // Both children have the full cross-section of the bin and an
        // attainable length, so each holds at least one of the input leaves.
        let children = |cell: usize| &states[cell * directions..(cell + 1) * directions];
        for x in children(a) {
            for y in children(b) {
                let counts = arena[x.id].counts + arena[y.id].counts;
                if seen.insert(counts) {
                    let witness = Witness::Cut { axis, offset, left: x.id, right: y.id };
                    arena.push(Pattern { counts, witness });
                }
            }
        }
    }
    Some((arena, start, original))
}

fn emit<R: Copy, T>(
    tree: &[Pattern],
    id: usize,
    parts: &[Part<R>],
    mut at: [u32; 3],
    left: &mut [usize],
    out: &mut Vec<T>,
    place: &impl Fn(usize, [u32; 3], R) -> T,
) {
    match tree[id].witness {
        Witness::Box(i, rotation) if left[i] > 0 => {
            out.push(place(i, at, parts[i].orientations[rotation].1));
            left[i] -= 1;
        }
        Witness::Box(..) => {}
        Witness::Cut { axis, offset, left: a, right: b } => {
            emit(tree, a, parts, at, left, out, place);
            at[axis] += offset;
            emit(tree, b, parts, at, left, out, place);
        }
    }
}

pub(crate) fn lane(counts: u64, i: usize) -> usize {
    ((counts >> (8 * i)) & 127) as usize
}

// Eight 16-bit lanes. The high bit in each is reserved for comparisons.
// Three bins need at most 381 in a lane, even with a single repeated type.
const GUARDS: u128 = 0x8000_8000_8000_8000_8000_8000_8000_8000;

struct Choice {
    plan: usize,
    // Counts actually assigned, which can be smaller than the pattern.
    taken: u128,
}

// Greedily reduce a weighted sum of squares of outstanding quantities.
// Stop a challenger as soon as it cannot tie the incumbent.
fn choose(plans: &[Pattern], demand: &[usize], limit: usize) -> Option<Vec<Choice>> {
    let mut left = demand.to_vec();
    let mut weights = Vec::with_capacity(left.len());
    for (i, &q) in left.iter().enumerate() {
        let cap = plans.iter().map(|p| lane(p.counts, i)).max()?;
        if cap == 0 {
            return None;
        }
        weights.push((1u64 << 32) / (cap * q) as u64);
    }
    let mut choices = Vec::new();
    while left.iter().any(|&q| q != 0) {
        if choices.len() == limit {
            return None;
        }
        let (plan, p) = plans.iter().enumerate().max_by_key(|(_, p)| {
            left.iter()
                .enumerate()
                .map(|(i, &q)| {
                    let take = q.min(lane(p.counts, i));
                    weights[i] * (take * (2 * q - take)) as u64
                })
                .sum::<u64>()
        })?;
        let mut taken = 0;
        for (i, q) in left.iter_mut().enumerate() {
            let take = (*q).min(lane(p.counts, i));
            taken |= (take as u128) << (16 * i);
            *q -= take;
        }
        choices.push(Choice { plan, taken });
    }
    Some(choices)
}

// Can two real patterns cover the last bin plus two earlier loads? A
// guard in every lane prevents borrowing between types. Search the tail
// first and cap comparisons independently of the number of bins.
fn exchange(
    choices: &[Choice],
    supply: &[u128],
    budget: &mut usize,
) -> Option<[(usize, usize); 2]> {
    let (tail, prior) = choices.split_last()?;
    for (i, a) in prior.iter().enumerate().rev() {
        for (j, b) in prior[..i].iter().enumerate().rev() {
            let need = tail.taken + a.taken + b.taken;
            for (x, &s) in supply.iter().enumerate() {
                for (y, &t) in supply[..=x].iter().enumerate() {
                    *budget = budget.checked_sub(1)?;
                    if (((s + t) | GUARDS) - need) & GUARDS == GUARDS {
                        return Some([(i, x), (j, y)]);
                    }
                }
            }
        }
    }
    None
}

// Single-direction exact DP over the reduced raster grid for dual-priced
// column generation. Keeps only O(grid.cells) local witnesses and materializes
// solely the winning root slicing tree into `arena`. O((E + S) * C) time.
fn price_one(
    grid: &Grid,
    weights: &[u64],
    volumes: &[u64],
    arena: &mut Vec<Pattern>,
    budget: &mut usize,
) -> Option<(usize, u64)> {
    #[derive(Clone, Copy)]
    enum Local {
        Leaf(Pattern),
        Split { axis: usize, offset: u32, a: usize, b: usize, counts: u64 },
    }
    impl Local {
        fn counts(self) -> u64 {
            match self {
                Self::Leaf(p) => p.counts,
                Self::Split { counts, .. } => counts,
            }
        }
    }
    #[derive(Clone, Copy, Default)]
    struct CellState {
        score: u64,
        vol: u64,
        node: Option<Local>,
    }

    fn materialize(
        states: &[CellState],
        cell: usize,
        memo: &mut [Option<usize>],
        arena: &mut Vec<Pattern>,
    ) -> Option<usize> {
        if let Some(id) = memo[cell] {
            return Some(id);
        }
        let node = states[cell].node?;
        let pat = match node {
            Local::Leaf(p) => p,
            Local::Split { axis, offset, a, b, counts } => {
                let left = materialize(states, a, memo, arena)?;
                let right = materialize(states, b, memo, arena)?;
                Pattern { counts, witness: Witness::Cut { axis, offset, left, right } }
            }
        };
        let id = arena.len();
        arena.push(pat);
        memo[cell] = Some(id);
        Some(id)
    }

    if grid.cells > MAX_PRICED_CELLS {
        return None;
    }
    let mut states = vec![CellState::default(); grid.cells];
    for cell in 0..grid.cells {
        let mut best = CellState::default();
        for leaf in grid.fitting(cell) {
            let i = leaf.counts.trailing_zeros() as usize / 8;
            let score = weights[i];
            let vol = volumes[i];
            if (score, vol) > (best.score, best.vol) {
                best = CellState { score, vol, node: Some(Local::Leaf(leaf)) };
            }
        }
        for (axis, offset, a, b) in grid.splits(cell) {
            let sa = states[a];
            let sb = states[b];
            let (Some(left), Some(right)) = (sa.node, sb.node) else {
                continue;
            };
            *budget = budget.checked_sub(1)?;
            let score = sa.score.saturating_add(sb.score);
            let vol = sa.vol.saturating_add(sb.vol);
            if (score, vol) > (best.score, best.vol) {
                let counts = left.counts() + right.counts();
                best = CellState {
                    score,
                    vol,
                    node: Some(Local::Split { axis, offset, a, b, counts }),
                };
            }
        }
        states[cell] = best;
    }
    let root_cell = grid.cells - 1;
    let best_score = states[root_cell].score;
    if best_score == 0 {
        return None;
    }
    let mut memo = vec![None; grid.cells];
    let root_id = materialize(&states, root_cell, &mut memo, arena)?;
    Some((root_id, best_score))
}

struct MasterLp {
    duals: [f64; MAX_TYPES],
    primal: Vec<(usize, f64)>,
    objective: f64,
}

/// Solve the T-row (T <= 8) dual cutting-stock LP via dense simplex on an
/// (m + 1) x (T + 1) tableau. Used solely as heuristic pricing/rounding guidance;
/// physical feasibility is guaranteed by concrete slicing trees.
fn solve_master_lp(counts: &[u64], demand: &[usize]) -> Option<MasterLp> {
    let t = demand.len();
    let m = counts.len();
    if t == 0 || t > MAX_TYPES || m == 0 || m > 1024 {
        return None;
    }
    let mut table = vec![[0.0f64; MAX_TYPES + 1]; m + 1];
    for (r, &c) in counts.iter().enumerate() {
        for (i, cell) in table[r][..t].iter_mut().enumerate() {
            *cell = lane(c, i) as f64;
        }
        table[r][t] = 1.0;
    }
    for (i, &q) in demand.iter().enumerate() {
        table[m][i] = -(q as f64);
    }
    simplex(table, t, MAX_PIVOTS)
}

// The final row is the negated objective, column t the right-hand side.
// Start with the slack variables basic and abandon numerically unsafe guidance.
fn simplex(mut table: Vec<[f64; MAX_TYPES + 1]>, t: usize, pivot_limit: usize) -> Option<MasterLp> {
    let m = table.len() - 1;
    let mut basic: Vec<usize> = (t..t + m).collect();
    let mut cols: [usize; MAX_TYPES] = std::array::from_fn(|i| i);

    const EPS: f64 = 1e-9;
    for pivot_step in 0..pivot_limit {
        // Use Dantzig's rule initially, switching to Bland's rule after 96 pivots.
        let entering = if pivot_step < 96 {
            (0..t)
                .filter(|&j| table[m][j] < -EPS)
                .min_by(|&a, &b| table[m][a].total_cmp(&table[m][b]))
        } else {
            (0..t).filter(|&j| table[m][j] < -EPS).min_by_key(|&j| cols[j])
        };
        let Some(col) = entering else {
            let mut duals = [0.0f64; MAX_TYPES];
            for (&id, row) in basic.iter().zip(&table[..m]) {
                if id < t {
                    let v = row[t];
                    if !v.is_finite() {
                        return None;
                    }
                    duals[id] = v.max(0.0);
                }
            }
            let mut primal = Vec::new();
            for (&id, &v) in cols[..t].iter().zip(&table[m][..t]) {
                if !v.is_finite() {
                    return None;
                }
                if id >= t && v > EPS {
                    primal.push((id - t, v));
                }
            }
            let objective = table[m][t];
            if !objective.is_finite() || objective < -EPS {
                return None;
            }
            return Some(MasterLp { duals, primal, objective: objective.max(0.0) });
        };

        let mut leaving: Option<(usize, f64)> = None;
        for (r, row) in table[..m].iter().enumerate() {
            let a = row[col];
            if a <= EPS {
                continue;
            }
            let ratio = row[t] / a;
            if !ratio.is_finite() {
                return None;
            }
            let better = match leaving {
                None => true,
                Some((best_r, best_ratio)) => {
                    ratio < best_ratio - 1e-12
                        || ((ratio - best_ratio).abs() <= 1e-12 && basic[r] < basic[best_r])
                }
            };
            if better {
                leaving = Some((r, ratio));
            }
        }
        let (leave, _) = leaving?;

        // The chosen coefficient exceeds EPS and its ratio is finite.
        let inv = 1.0 / table[leave][col];
        for cell in &mut table[leave][..=t] {
            *cell *= inv;
        }
        table[leave][col] = inv;
        let pivot_row = table[leave];
        for (r, row) in table.iter_mut().enumerate() {
            if r == leave {
                continue;
            }
            let factor = row[col];
            if factor.abs() <= 1e-15 {
                continue;
            }
            for (j, cell) in row[..=t].iter_mut().enumerate() {
                if j == col {
                    *cell = -factor * inv;
                } else {
                    *cell -= factor * pivot_row[j];
                }
            }
        }
        std::mem::swap(&mut basic[leave], &mut cols[col]);
    }
    None
}

/// The LP proposes prices. The maximum charge over the supplied patterns
/// is recomputed with integers, so rounding only affects their strength.
fn integer_prices(lp: &MasterLp, counts: &[u64], t: usize) -> ([u64; MAX_TYPES], u64) {
    let mut prices = [0u64; MAX_TYPES];
    for (price, &dual) in prices[..t].iter_mut().zip(&lp.duals[..t]) {
        *price = (dual * 1_048_576.0).round().clamp(0.0, (1u64 << 30) as f64) as u64;
    }
    let per_bar = counts
        .iter()
        .map(|&c| (0..t).map(|i| prices[i].saturating_mul(lane(c, i) as u64)).sum::<u64>())
        .max()
        .unwrap_or(0);

    (prices, per_bar)
}

/// Integer charges per type and the highest charge among the supplied
/// patterns. A separate relaxation can reuse the charges as an objective.
#[cfg(feature = "three-d")]
pub(crate) fn cover_prices(counts: &[u64], demand: &[usize]) -> Option<([u64; MAX_TYPES], u64)> {
    let lp = solve_master_lp(counts, demand)?;
    Some(integer_prices(&lp, counts, demand.len()))
}

/// A count lower bound requires a set that covers **every** feasible bin
/// vector, including non-slicing layouts. An ordinary cutting catalogue
/// is a subset of the feasible set and cannot be used here.
#[cfg(feature = "three-d")]
pub(crate) fn cover_bound(counts: &[u64], demand: &[usize]) -> Option<u64> {
    let (prices, capacity) = cover_prices(counts, demand)?;
    // Each price is at most 2^30 and total validated demand fits in u32.
    let load = demand.iter().zip(prices).map(|(&q, p)| q as u64 * p).sum::<u64>();
    (capacity > 0).then(|| load.div_ceil(capacity))
}

struct ResidualCtx<'a> {
    counts: &'a [u64],
    t: usize,
    prices: &'a [u64; MAX_TYPES],
    per_bar: u64,
}

impl ResidualCtx<'_> {
    fn lower_bound(&self, rem: &[usize; MAX_TYPES]) -> usize {
        if self.per_bar == 0 {
            return 0;
        }
        // The packer admits at most 4096 copies priced at most 2^30 each.
        let charge: u64 = (0..self.t).map(|i| self.prices[i] * rem[i] as u64).sum();
        charge.div_ceil(self.per_bar) as usize
    }
}

/// Bounded dual-guided residual branch-and-bound over pattern counts.
/// Anchors on the first uncovered type and prunes with exact integer dual prices.
fn solve_residual(
    ctx: &ResidualCtx<'_>,
    rem: [usize; MAX_TYPES],
    max_bars: usize,
    out: &mut Vec<usize>,
    probes: &mut usize,
) -> bool {
    let ResidualCtx { counts, t, prices, .. } = *ctx;
    let Some(anchor) = (0..t).find(|&i| rem[i] > 0) else {
        return true;
    };
    if max_bars == 0 || *probes == 0 {
        return false;
    }
    if ctx.lower_bound(&rem) > max_bars {
        return false;
    }
    // Rank patterns covering `anchor` by clamped dual value on `rem`.
    let mut cands: Vec<(u64, usize)> = Vec::new();
    for (p, &c) in counts.iter().enumerate() {
        if lane(c, anchor) == 0 {
            continue;
        }
        let score: u64 = (0..t)
            .map(|i| {
                let take = rem[i].min(lane(c, i)) as u64;
                take.saturating_mul(prices[i].max(1))
            })
            .sum();
        cands.push((score, p));
    }
    cands.sort_unstable_by_key(|&(score, p)| (std::cmp::Reverse(score), p));
    for (_, p) in cands {
        if *probes == 0 {
            return false;
        }
        *probes -= 1;
        let c = counts[p];
        let mut next = rem;
        for (i, q) in next[..t].iter_mut().enumerate() {
            *q = q.saturating_sub(lane(c, i));
        }
        out.push(p);
        if solve_residual(ctx, next, max_bars - 1, out, probes) {
            return true;
        }
        out.pop();
    }
    false
}

/// Preserve the first witness for each maximal count vector.
fn maximal_indices(
    indices: impl ExactSizeIterator<Item = usize>,
    counts: impl Fn(usize) -> u64,
) -> Vec<usize> {
    let mut front = Vec::with_capacity(indices.len().min(256));
    for id in indices {
        let c = counts(id);
        if !front.iter().any(|&other| covers(counts(other), c)) {
            front.retain(|&other| !covers(c, counts(other)));
            front.push(id);
        }
    }
    front
}

/// Grow the restricted master with at most 24 priced columns. The original
/// root prefix stays in greedy tie-break order even when a new column dominates it.
fn add_priced_roots(
    grid: &Grid,
    arena: &mut Vec<Pattern>,
    roots: &mut Vec<usize>,
    demand: &[usize],
    volumes: &[u64],
    mut budget: usize,
) {
    let initial = arena.len();
    let mut front = maximal_indices(roots.iter().copied(), |i| arena[i].counts);
    if front.len() > 512 {
        return;
    }
    for _ in 0..24 {
        let counts: Vec<_> = front.iter().map(|&id| arena[id].counts).collect();
        let Some(lp) = solve_master_lp(&counts, demand) else { break };
        let duals = &lp.duals[..demand.len()];
        let max_pi = duals.iter().copied().fold(0.0f64, f64::max);
        if max_pi <= 1e-12 {
            break;
        }
        let scale = (1u64 << 22) as f64 / max_pi;
        let weights: Vec<_> = duals
            .iter()
            .map(|&pi| (pi * scale).round().clamp(0.0, (1u64 << 22) as f64) as u64)
            .collect();
        let Some((id, _)) = price_one(grid, &weights, volumes, arena, &mut budget) else {
            break;
        };
        // An unchanged frontier would yield the same prices on every iteration.
        if !insert_priced(&mut front, arena, id, duals) {
            break;
        }
    }
    roots.extend(front.into_iter().filter(|&id| id >= initial));
}

/// A new root must both improve the dual objective and extend the frontier.
fn insert_priced(front: &mut Vec<usize>, arena: &[Pattern], id: usize, duals: &[f64]) -> bool {
    let c = arena[id].counts;
    let value: f64 = duals.iter().enumerate().map(|(i, pi)| pi * lane(c, i) as f64).sum();
    if value <= 1.0 + 1e-6 || front.iter().any(|&other| covers(arena[other].counts, c)) {
        return false;
    }
    front.retain(|&other| !covers(c, arena[other].counts));
    front.push(id);
    true
}

/// Try LP-floor rounding (plus 1-unit basic-pattern backoffs) with bounded
/// residual branch-and-bound to improve on `best_len`.
fn select_via_lp(
    counts: &[u64],
    demand: &[usize],
    lower: u64,
    best_len: usize,
) -> Option<Vec<usize>> {
    // Pareto-prune dominated patterns so the simplex tableau stays compact.
    let keep = maximal_indices(0..counts.len(), |i| counts[i]);
    let pruned: Vec<u64> = keep.iter().map(|&idx| counts[idx]).collect();
    let lp = solve_master_lp(&pruned, demand)?;
    round_cover(&lp, &pruned, &keep, demand, lower, best_len)
}

fn round_cover(
    lp: &MasterLp,
    pruned: &[u64],
    keep: &[usize],
    demand: &[usize],
    lower: u64,
    best_len: usize,
) -> Option<Vec<usize>> {
    let t = demand.len();
    let lp_lb = (lp.objective - 1e-9).ceil().max(0.0) as usize;
    let target_lo = lp_lb.max(lower as usize);
    if target_lo >= best_len {
        return None;
    }

    let (prices, per_bar) = integer_prices(lp, pruned, t);
    let ctx = ResidualCtx { counts: pruned, t, prices: &prices, per_bar };

    // Base integer floor of primal basic variables (indices into `pruned`).
    let mut base_runs: Vec<(usize, usize)> = lp
        .primal
        .iter()
        .filter_map(|&(p, x)| {
            let f = x.floor() as usize;
            (f > 0).then_some((p, f))
        })
        .collect();
    base_runs.sort_by(|&(a, _), &(b, _)| {
        let fa = lp.primal.iter().find(|&&(p, _)| p == a).map_or(0.0, |&(_, x)| x.fract());
        let fb = lp.primal.iter().find(|&&(p, _)| p == b).map_or(0.0, |&(_, x)| x.fract());
        fb.total_cmp(&fa)
    });

    let mut total_probes = 32_768usize;
    let mut winner: Option<Vec<usize>> = None;
    let mut cap_len = best_len;

    let variants = 1 + base_runs.len().min(MAX_TYPES);
    for v in 0..variants {
        if cap_len <= target_lo || total_probes == 0 {
            break;
        }
        let mut runs = base_runs.clone();
        if v > 0 {
            runs[v - 1].1 -= 1;
        }
        let base_bins: usize = runs.iter().map(|&(_, c)| c).sum();
        if base_bins >= cap_len {
            continue;
        }
        let mut rem = [0usize; MAX_TYPES];
        for i in 0..t {
            let covered: usize = runs.iter().map(|&(p, c)| lane(pruned[p], i) * c).sum();
            rem[i] = demand[i].saturating_sub(covered);
        }
        let max_extra = (cap_len - 1) - base_bins;
        if max_extra > t + 3 {
            continue;
        }
        for extra in ctx.lower_bound(&rem)..=max_extra {
            if total_probes == 0 {
                break;
            }
            let mut tail = Vec::with_capacity(extra);
            let mut step_probes = total_probes.min(8_192);
            let before = step_probes;
            let found = solve_residual(&ctx, rem, extra, &mut tail, &mut step_probes);
            total_probes = total_probes.saturating_sub(before - step_probes);
            if found {
                let mut plan = Vec::with_capacity(base_bins + tail.len());
                for &(p, c) in &runs {
                    plan.extend(std::iter::repeat_n(keep[p], c));
                }
                plan.extend(tail.into_iter().map(|p| keep[p]));
                cap_len = plan.len();
                winner = Some(plan);
                break;
            }
        }
    }
    winner
}

/// Apply 3-to-2 pattern exchanges repeatedly until no further reduction fits the budget.
fn refine_exchanges(
    mut chosen: Vec<usize>,
    plans_counts: &[u64],
    supply: &[u128],
    demand: &[usize],
    lower: u64,
    budget: &mut usize,
) -> Vec<usize> {
    while chosen.len() as u64 > lower && chosen.len() >= 3 && *budget > 0 {
        let mut left = demand.to_vec();
        let mut choices = Vec::with_capacity(chosen.len());
        for &plan in &chosen {
            let c = plans_counts[plan];
            let mut taken = 0u128;
            for (i, q) in left.iter_mut().enumerate() {
                let take = (*q).min(lane(c, i));
                taken |= (take as u128) << (16 * i);
                *q -= take;
            }
            if taken != 0 {
                choices.push(Choice { plan, taken });
            }
        }
        if choices.len() < chosen.len() {
            chosen = choices.iter().map(|c| c.plan).collect();
            continue;
        }
        let Some([(i, x), (j, y)]) = exchange(&choices, supply, budget) else {
            break;
        };
        chosen.truncate(choices.len() - 1);
        chosen[i] = x;
        chosen[j] = y;
    }
    chosen
}

fn select(plans: &[Pattern], original: usize, demand: &[usize], lower: u64) -> Option<Vec<usize>> {
    let first = choose(&plans[..original], demand, usize::MAX)?;
    let mut best: Vec<_> = first.iter().map(|c| c.plan).collect();
    if best.len() as u64 <= lower {
        return Some(best);
    }
    // The larger catalogue only needs to compete on short orders. Bound
    // its extra greedy scoring even when a bin can hold only one item.
    let mixed = if original < plans.len() && plans.len() * best.len() <= 131_072 {
        choose(plans, demand, best.len())
    } else {
        None
    };
    let counts: Vec<u64> = plans.iter().map(|p| p.counts).collect();
    let supply: Vec<u128> = plans
        .iter()
        .map(|p| (0..demand.len()).map(|i| (lane(p.counts, i) as u128) << (16 * i)).sum())
        .collect();
    let mut budget = MAX_WORK;
    if mixed.as_ref().is_some_and(|m| m.len() == first.len()) {
        let allowance = MAX_WORK / 8;
        let mut left = allowance;
        if let Some([(i, x), (j, y)]) = exchange(&first, &supply[..original], &mut left) {
            best.truncate(first.len() - 1);
            best[i] = x;
            best[j] = y;
            if best.len() as u64 <= lower {
                return Some(best);
            }
        }
        budget -= allowance - left;
    }
    for choices in mixed.iter().chain(std::iter::once(&first)) {
        if choices.len() < best.len() {
            best = choices.iter().map(|c| c.plan).collect();
        }
        if best.len() as u64 <= lower {
            return Some(best);
        }
        if best.len() < choices.len() {
            break;
        }
        if let Some([(i, x), (j, y)]) = exchange(choices, &supply, &mut budget) {
            best = choices[..choices.len() - 1].iter().map(|c| c.plan).collect();
            best[i] = x;
            best[j] = y;
            break;
        }
    }
    if best.len() as u64 > lower {
        best = refine_exchanges(best, &counts, &supply, demand, lower, &mut budget);
    }
    if best.len() as u64 > lower
        && let Some(lp_plan) = select_via_lp(&counts, demand, lower, best.len())
    {
        best = refine_exchanges(lp_plan, &counts, &supply, demand, lower, &mut budget);
    }
    Some(best)
}

/// Choose patterns and replay only the selected slicing trees. A sheet
/// uses the same catalogue as a box with one fixed unit-depth layer.
pub(crate) fn pack<R: Copy, T>(
    parts: &[Part<R>],
    size: [u32; 3],
    lower: u64,
    limit: usize,
    allow_interlock: bool,
    place: impl Fn(usize, [u32; 3], R) -> T,
) -> Option<Packing<T>> {
    let vol = volume(size);
    if !(2..=MAX_TYPES).contains(&parts.len()) || vol > (1 << 45) {
        return None;
    }
    let n = parts.iter().map(|d| d.quantity).sum::<usize>();
    if !(16..=4096).contains(&n) {
        return None;
    }
    // Limit every rotation, including when the consumer uses padded sizes.
    for part in parts {
        if part.quantity == 0 {
            return None;
        }
        for &(dims, _) in &part.orientations {
            if vol.checked_div(volume(dims))? > 127 {
                return None;
            }
        }
    }
    let grid = Grid::new(parts, size)?;
    let mut cells = Vec::new();
    let full = catalogue(&grid, MAX_NODES);
    let reduced = full.is_none();
    let (mut arena, start, original) = match full {
        Some((arena, starts)) => {
            cells = starts;
            let start = cells[grid.cells - 1];
            let count = arena.len() - start;
            (arena, start, count)
        }
        None => priced(&grid, parts, vol)?,
    };
    let demand: Vec<usize> = parts.iter().map(|d| d.quantity).collect();

    // Collect root pattern indices; Pareto-prune dominated count vectors before
    // LP/CG so mixed root splits never crowd out dual-priced column generation.
    let mut root_ids: Vec<usize> = (start..arena.len()).collect();
    if reduced {
        let volumes: Vec<_> = parts.iter().map(|p| volume(p.orientations[0].0)).collect();
        add_priced_roots(&grid, &mut arena, &mut root_ids, &demand, &volumes, MAX_WORK);
    }

    let plans: Vec<Pattern> = root_ids.iter().map(|&id| arena[id]).collect();
    let mut selected = select(&plans, original, &demand, lower)?;
    let mut extras = Vec::new();
    if allow_interlock
        && !reduced
        && selected.len() as u64 > lower
        && let Some((solution, additions)) =
            interlock::improve(&grid, size, &cells, &arena, &demand, lower, selected.len())
    {
        selected = solution;
        extras = additions;
        // Corner templates use individual leaves after the slicing arena.
        arena.extend_from_slice(&grid.leaves);
    }
    let trees = Trees {
        arena: &arena,
        root_ids: &root_ids,
        extras: &extras,
        sampled: reduced.then_some(plans.len()),
    };
    replay(trees, parts, demand, &selected, limit, place)
}

struct Trees<'a> {
    arena: &'a [Pattern],
    root_ids: &'a [usize],
    extras: &'a [interlock::Assembly],
    sampled: Option<usize>,
}

/// Drop surplus leaves, but never accept a plan that omits a requested copy.
fn replay<R: Copy, T>(
    trees: Trees<'_>,
    parts: &[Part<R>],
    mut left: Vec<usize>,
    selected: &[usize],
    limit: usize,
    place: impl Fn(usize, [u32; 3], R) -> T,
) -> Option<Packing<T>> {
    let Trees { arena, root_ids, extras, sampled } = trees;
    let mut layouts = Vec::with_capacity(selected.len());
    let mut interlocked = false;
    for &j in selected {
        let mut placements = Vec::new();
        if let Some(&id) = root_ids.get(j) {
            emit(arena, id, parts, [0; 3], &mut left, &mut placements, &place);
        } else {
            for &(id, offset) in extras.get(j - root_ids.len())? {
                emit(arena, id, parts, offset, &mut left, &mut placements, &place);
            }
            interlocked |= !placements.is_empty();
        }
        if placements.is_empty() {
            continue;
        }
        if layouts.len() >= limit {
            return None;
        }
        layouts.push((0, placements));
    }
    if left.iter().any(|&q| q != 0) {
        return None;
    }
    Some(Packing { layouts, explored: arena.len(), sampled, interlocked })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_skips_surplus_trees_but_rejects_short_covers() {
        let parts = [1, 2].map(|w| Part { quantity: 1, orientations: vec![([w, 1, 1], ())] });
        let grid = Grid::new(&parts, [2, 1, 1]).expect("grid");
        let run = |selected: &[usize]| {
            let trees =
                Trees { arena: &grid.leaves, root_ids: &[0, 1], extras: &[], sampled: None };
            replay(trees, &parts, vec![1, 1], selected, 2, |i, _, _| i)
        };
        assert!(run(&[0, 0]).is_none());
        let result = run(&[0, 0, 1]).expect("only two trees consume stock");
        assert_eq!(result.layouts, [(0, vec![0]), (0, vec![1])]);
    }

    #[test]
    fn maximum_width_does_not_turn_overflow_into_an_attainable_sum() {
        let edges = [[u32::MAX / 2 + 1, 1, 1]];
        assert_eq!(lengths(u32::MAX, &edges, 0), Some(vec![edges[0][0]]));
        assert_eq!(lengths(u32::MAX, &[[u32::MAX, 1, 1]], 0), Some(vec![u32::MAX]));
    }

    #[test]
    fn bland_pivots_break_a_degenerate_simplex_cycle() {
        // Beale's cycling example. Dantzig's rule revisits the initial
        // basis every six pivots. Bland's rule reaches x1 = x3 = 1.
        let mut table = vec![[0.; MAX_TYPES + 1]; 4];
        table[0][..5].copy_from_slice(&[0.5, -5.5, -2.5, 9., 0.]);
        table[1][..5].copy_from_slice(&[0.5, -1.5, -0.5, 1., 0.]);
        table[2][..5].copy_from_slice(&[1., 0., 0., 0., 1.]);
        table[3][..5].copy_from_slice(&[-10., 57., 9., 24., 0.]);
        assert!(simplex(table.clone(), 4, 96).is_none(), "the cycling prefix is not a solution");
        let solution = simplex(table, 4, MAX_PIVOTS).expect("Bland's rule breaks the cycle");
        assert_eq!(solution.objective, 1.);
        assert_eq!(solution.duals[..4], [1., 0., 1., 0.]);
    }

    #[test]
    fn simplex_rejects_invalid_prices_ratios_and_objectives() {
        let solve = |a, rhs, cost, offset| {
            let mut table = vec![[0.; MAX_TYPES + 1]; 2];
            table[0][..2].copy_from_slice(&[a, rhs]);
            table[1][..2].copy_from_slice(&[cost, offset]);
            simplex(table, 1, MAX_PIVOTS)
        };
        assert!(solve(1., 1., f64::NAN, 0.).is_none());
        assert!(solve(1e-8, f64::MAX, -1., 0.).is_none());
        // A finite ratio can still overflow when the pivot row is scaled
        // by the rounded reciprocal. Reject the nonfinite basic price.
        let a = 105. / 512.;
        let rhs = f64::MAX * a;
        assert!((rhs / a).is_finite() && (rhs * (1. / a)).is_infinite());
        assert!(solve(a, rhs, -1., 0.).is_none());
        assert!(solve(1., 2., -f64::MAX, 0.).is_none());
        assert!(solve(1., 1., 0., -1.).is_none());
        assert_eq!(solve(1., 1., 0., -1e-12).expect("tolerate rounding noise").objective, 0.);
    }

    #[test]
    fn catalogue_rejects_only_excess_nodes_and_keeps_complete_frontiers() {
        let parts = [1, 2].map(|w| Part { quantity: 8, orientations: vec![([w, 1, 1], ())] });
        let grid = Grid::new(&parts, [2, 1, 1]).expect("grid");
        let (arena, starts) = catalogue(&grid, 3).expect("one leaf plus two root patterns");
        assert_eq!(starts, [0, 1, 3]);
        assert!(catalogue(&grid, 2).is_none());
        // A noisy price cannot reinsert a leaf dominated by the full two-cut bar.
        let mut front = vec![1, 2];
        assert!(!insert_priced(&mut front, &arena, 0, &[1.1, 0.]));
        assert_eq!(front, [1, 2]);
    }

    #[test]
    fn optimistic_lp_objective_cannot_let_an_oversized_floor_underflow_the_budget() {
        let lp = MasterLp { duals: [1.; MAX_TYPES], primal: vec![(0, 3.)], objective: 1. };
        assert!(round_cover(&lp, &[1], &[0], &[3], 1, 3).is_none());
    }

    #[test]
    fn column_generation_preserves_the_incumbent_when_pricing_stops() {
        let parts = [1, 2].map(|w| Part { quantity: 8, orientations: vec![([w, 1, 1], ())] });
        let grid = Grid::new(&parts, [4, 1, 1]).expect("grid");
        for (roots, demand, budget) in [(1, [8, 8], 20), (2, [0, 0], 20), (2, [8, 8], 0)] {
            let mut arena = grid.leaves.clone();
            let mut ids: Vec<_> = (0..roots).collect();
            add_priced_roots(&grid, &mut arena, &mut ids, &demand, &[1, 2], budget);
            assert_eq!(ids, (0..roots).collect::<Vec<_>>());
            assert_eq!(arena.len(), 2);
        }
        let mut arena = grid.leaves.clone();
        let mut ids = vec![0, 1];
        add_priced_roots(&grid, &mut arena, &mut ids, &[8, 8], &[1, 2], 100);
        assert_eq!(ids[..2], [0, 1]);
        assert!(ids.iter().any(|&i| arena[i].counts == 4));
        assert!(ids.iter().any(|&i| arena[i].counts == 0x0200));
    }

    #[test]
    fn a_large_mixed_frontier_keeps_all_existing_witnesses_without_more_pricing() {
        let parts =
            [(); MAX_TYPES].map(|()| Part { quantity: 32, orientations: vec![([1, 1, 1], ())] });
        let grid = Grid::new(&parts, [32, 1, 1]).expect("unit grid");
        let (mut arena, start, _) = priced(&grid, &parts, 32).expect("priced patterns");
        let mut roots: Vec<_> = (start..arena.len()).collect();
        let original = roots.clone();
        let nodes = arena.len();
        add_priced_roots(
            &grid,
            &mut arena,
            &mut roots,
            &[32; MAX_TYPES],
            &[1; MAX_TYPES],
            MAX_WORK,
        );
        assert!(original.len() > 512);
        assert_eq!(roots, original);
        assert_eq!(arena.len(), nodes);
    }

    #[test]
    fn exchange_replaces_greedy_mixed_sheets_and_drops_unused_patterns() {
        // Six units of stock fit two threes, three twos or a mixed pair.
        // Greedy takes two mixed pairs and needs a third sheet for one two.
        let counts = [0x0200, 0x0101, 3, 1];
        let plans = counts.map(|counts| Pattern { counts, witness: Witness::Box(0, 0) });
        let supply = [2 << 16, (1 << 16) + 1, 3, 1];
        let demand = [3, 2];
        assert_eq!(choose(&plans, &demand, 3).expect("greedy cover").len(), 3);
        assert!(choose(&plans, &demand, 2).is_none());
        assert!(choose(&plans[..1], &demand, 3).is_none());
        for lower in [1, 2] {
            assert_eq!(select(&plans, 3, &demand, lower), Some(vec![0, 2]));
            assert_eq!(select(&plans[..3], 3, &demand, lower), Some(vec![0, 2]));
        }
        let optimum = vec![0, 2];
        let mut budget = 10;
        assert_eq!(
            refine_exchanges(optimum.clone(), &counts, &supply, &demand, 2, &mut budget),
            optimum
        );
        assert_eq!(budget, 10);
        let refine = |mut budget| {
            refine_exchanges(vec![1, 1, 2, 2], &counts, &supply, &demand, 1, &mut budget)
        };
        assert_eq!(refine(0), [1, 1, 2, 2]);
        assert_eq!(refine(1), [1, 1, 2]);
        assert_eq!(refine(100), [0, 2]);
    }

    #[test]
    fn large_mixed_catalogue_preserves_a_cover_of_the_long_order() {
        // Every pattern takes at most one large item. The smaller items can
        // share its leftover space. Scoring every mix on each of 256 sheets
        // exceeds the greedy work limit, but an exchange still fits.
        let plans: Vec<_> = [1, 1 << 8, 1 << 16]
            .into_iter()
            .chain((1..=23).flat_map(|a| (1..=23).map(move |b| 1 | (a << 8) | (b << 16))))
            .map(|counts| Pattern { counts, witness: Witness::Box(0, 0) })
            .collect();
        let demand = [254, 1, 1];
        let picked = select(&plans, 3, &demand, 254).expect("complete cover");
        assert_eq!(picked.len(), 254);
        for (i, need) in demand.into_iter().enumerate() {
            assert!(picked.iter().map(|&id| lane(plans[id].counts, i)).sum::<usize>() >= need);
        }
    }

    #[test]
    fn bounded_lp_cannot_merge_residuals_from_disjoint_pairs() {
        // Four independent pairs each need 256 slots. Each pattern holds
        // 127 slots of one pair, so no rounding can beat twelve sheets.
        let counts: Vec<_> = (0..4)
            .flat_map(|i| (0..=32u64).chain([127]).map(move |n| (n + ((127 - n) << 8)) << (16 * i)))
            .collect();
        assert!(select_via_lp(&counts, &[128; 8], 9, 12).is_none());
        // A very loose incumbent does not justify an unbounded tail search.
        assert!(select_via_lp(&[2, 0x0200], &[3, 3], 1, 100).is_none());
    }

    #[test]
    fn zero_prices_still_allow_a_residual_cover_but_no_priced_column() {
        let counts = [2, 0x0101];
        let ctx = ResidualCtx { counts: &counts, t: 2, prices: &[0; MAX_TYPES], per_bar: 0 };
        let mut rem = [0; MAX_TYPES];
        rem[..2].copy_from_slice(&[3, 1]);
        let mut plan = Vec::new();
        assert!(solve_residual(&ctx, rem, 2, &mut plan, &mut 4));
        assert_eq!(plan, [0, 1]);
        let parts = [Part { quantity: 2, orientations: vec![([1, 1, 1], ())] }];
        let grid = Grid::new(&parts, [2, 1, 1]).expect("unit grid");
        let mut arena = Vec::new();
        assert!(price_one(&grid, &[0], &[1], &mut arena, &mut 1).is_none());
        assert!(price_one(&grid, &[1], &[1], &mut arena, &mut 0).is_none());
        assert!(arena.is_empty());
        assert_eq!(price_one(&grid, &[1], &[1], &mut arena, &mut 1), Some((1, 2)));
        assert_eq!(arena.len(), 2);
    }

    #[test]
    fn pricing_limits_the_product_of_individually_small_axes() {
        let parts = [[1, 33, 33], [33, 1, 33], [33, 33, 1]]
            .map(|dims| Part { quantity: 8, orientations: vec![(dims, ())] });
        let grid = Grid::new(&parts, [33; 3]).expect("dense grid");
        assert_eq!(grid.cells, 33 * 33 * 33);
        assert!(priced(&grid, &parts, 33 * 33 * 33).is_none());
        assert!(price_one(&grid, &[1; 3], &[1089; 3], &mut Vec::new(), &mut 10).is_none());
        assert!(Grid::new(&parts, [32, 33, 33]).is_none());
    }

    #[test]
    fn master_prices_bound_every_pattern_and_reject_incomplete_catalogues() {
        for (rows, cols) in [(0, 1), (1, 0), (1, 9), (1025, 1)] {
            assert!(solve_master_lp(&vec![1; rows], &vec![1; cols]).is_none());
        }
        assert!(solve_master_lp(&[1], &[1, 1]).is_none());
        for types in 2..=MAX_TYPES {
            // Every pair and singleton is legal, so the relaxed cost is
            // half the demand. Check the actual integer prices independently.
            let patterns: Vec<_> = (0..types)
                .flat_map(|i| (i..types).map(move |j| (1u64 << (8 * i)) + (1u64 << (8 * j))))
                .collect();
            let demand: Vec<_> = (1..=types).collect();
            let lp = solve_master_lp(&patterns, &demand).expect("pair patterns");
            let total = demand.iter().sum::<usize>();
            assert!((lp.objective - total as f64 / 2.).abs() < 1e-8);
            let (prices, cap) = integer_prices(&lp, &patterns, types);
            assert!(cap > 0);
            for &p in &patterns {
                let load = (0..types).map(|i| lane(p, i) as u64 * prices[i]).sum::<u64>();
                assert!(load <= cap);
            }
            let value = (0..types).map(|i| demand[i] as u64 * prices[i]).sum::<u64>();
            assert_eq!(value.div_ceil(cap), total.div_ceil(2) as u64);
        }
    }

    #[test]
    fn residual_search_matches_exhaustive_two_type_covers_and_rolls_back_on_exhaustion() {
        // Counts are stored in byte lanes. The first pattern is deliberately
        // dominated, so LP selection has to map back to the original indices.
        for counts in [[1, 3, 0x0101, 0x0200], [1, 2, 0x0102, 0x0300]] {
            for a in 1..=7 {
                for b in 1..=7 {
                    let demand = [a, b];
                    let mut rem = [0; MAX_TYPES];
                    rem[..2].copy_from_slice(&demand);
                    let lp = solve_master_lp(&counts, &demand).expect("bounded");
                    let (prices, per_bar) = integer_prices(&lp, &counts, 2);
                    let ctx = ResidualCtx { counts: &counts, t: 2, prices: &prices, per_bar };
                    // Enumerate the number of mixed sheets. Fill the rest
                    // with the largest single-type pattern for each type.
                    let optimum = (0..=b)
                        .map(|mixed| {
                            mixed
                                + a.saturating_sub(mixed * lane(counts[2], 0))
                                    .div_ceil(lane(counts[1], 0))
                                + (b - mixed).div_ceil(lane(counts[3], 1))
                        })
                        .min()
                        .expect("zero mixed");
                    let replay = |plan: &[usize]| {
                        assert_eq!(plan.len(), optimum);
                        for (i, &need) in demand.iter().enumerate() {
                            assert!(
                                plan.iter().map(|&p| lane(counts[p], i)).sum::<usize>() >= need
                            );
                        }
                    };
                    for limit in [optimum - 1, optimum] {
                        for mut probes in [0, 1, 3, 8192] {
                            let mut plan = Vec::new();
                            let full = probes == 8192;
                            let found = solve_residual(&ctx, rem, limit, &mut plan, &mut probes);
                            if full {
                                assert_eq!(found, limit == optimum);
                            }
                            if found {
                                replay(&plan);
                            } else {
                                assert!(plan.is_empty());
                            }
                        }
                    }
                    assert!(select_via_lp(&counts, &demand, 1, optimum).is_none());
                    replay(&select_via_lp(&counts, &demand, 1, optimum + 1).expect("small cover"));
                }
            }
        }
    }

    #[test]
    fn slicing_replays_mixed_pattern_counts_and_respects_stock_limits() {
        let run = |parts: &[Part<[u32; 3]>], size, limit| {
            pack(parts, size, 1, limit, true, |i, p, d| (i, p, d))
        };
        let mut recovered = 0;
        for n in 2..=MAX_TYPES {
            let parts: Vec<_> = (0..n)
                .map(|i| {
                    let w = 2 + (i as u32 * 3 + n as u32) % 7;
                    let h = 2 + (i as u32 * 5) % 6;
                    Part {
                        quantity: 8 + i,
                        orientations: [[w, h, 1], [h, w, 1]].map(|d| (d, d)).to_vec(),
                    }
                })
                .collect();
            let size = [12, 10, 1];
            let Some(result) = run(&parts, size, 100) else { continue };
            let mut count = vec![0; n];
            for (_, sheet) in &result.layouts {
                let mut used = [[false; 12]; 10];
                for &(id, [x, y, z], [w, h, d]) in sheet {
                    assert!(parts[id].orientations.iter().any(|&(s, _)| s == [w, h, d]));
                    assert_eq!((z, d), (0, 1));
                    count[id] += 1;
                    for y in y..y + h {
                        for x in x..x + w {
                            assert!(!std::mem::replace(&mut used[y as usize][x as usize], true));
                        }
                    }
                }
            }
            assert!(count.into_iter().eq(parts.iter().map(|p| p.quantity)));
            assert!(run(&parts, size, result.layouts.len() - 1).is_none());
            recovered += 1;
        }
        assert!(recovered > 0);
        let mut parts: Vec<_> = (0..=MAX_TYPES)
            .map(|_| Part { quantity: 12, orientations: vec![([2, 2, 1], [2, 2, 1])] })
            .collect();
        assert!(run(&parts, [10, 10, 1], 64).is_none());
        parts.truncate(2);
        assert!(run(&parts, [1 << 16, 1 << 16, 1 << 16], 64).is_none());
        assert!(run(&parts, [32, 32, 1], 64).is_none());
        parts[0].quantity = 0;
        parts[1].quantity = 16;
        assert!(run(&parts, [10, 10, 1], 64).is_none());
    }

    #[test]
    fn raster_keeps_a_dominating_split_for_every_attainable_pair() {
        for cap in 1..=18 {
            for a in 1..=cap {
                for b in a..=cap {
                    let mut sums = vec![0];
                    for s in 1..=cap {
                        if [a, b].into_iter().any(|x| x <= s && sums.contains(&(s - x))) {
                            sums.push(s);
                        }
                    }
                    let grid = raster(cap, &sums[1..]);
                    assert_eq!(grid.last(), sums.last());
                    for &parent in &grid {
                        for &left in &sums[1..] {
                            let Some(right) = sums.iter().rev().find(|&&r| r + left <= parent)
                            else {
                                continue;
                            };
                            if *right != 0 {
                                let grow =
                                    |x| grid.iter().copied().find(|&t| t >= x).expect("width");
                                assert!(grow(left) + grow(*right) <= parent);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn exchange_compares_all_lanes_without_carry_and_respects_budget() {
        for i in 0..MAX_TYPES {
            let unit = 1u128 << (16 * i);
            let adjacent = 1u128 << (16 * ((i + 1) % MAX_TYPES));
            let mut loads = [127, 127, 127].map(|n| Choice { plan: 0, taken: n * unit });
            let supply = [127 * unit, 126 * unit + adjacent];
            // Surplus of a different type cannot cover a missing slot.
            let mut budget = 3;
            assert!(exchange(&loads, &supply, &mut budget).is_none());
            assert_eq!(budget, 0);
            loads[1].taken = 126 * unit;
            loads[2].taken = unit;
            assert!(exchange(&loads, &supply, &mut budget).is_none());
            budget = 1;
            assert!(exchange(&loads, &supply, &mut budget).is_some());
            loads[2].taken = 2 * unit;
            budget = 3;
            assert!(exchange(&loads, &supply, &mut budget).is_none());
        }
    }

    #[test]
    fn each_byte_including_the_highest_can_reject_dominance() {
        for i in 0..8 {
            let one = 1u64 << (8 * i);
            assert!(covers(127 * one, one));
            assert!(!covers(one, 127 * one));
            assert!(!covers(!HIGH ^ (127 * one), one));
        }
    }
}

#[cfg(all(test, feature = "three-d"))]
mod box_tests {
    use super::*;
    use crate::three_d::{
        ThreeDProblem,
        patterns::{candidate, parts},
    };

    fn box_volume(w: u32, h: u32, d: u32) -> u64 {
        volume([w, h, d])
    }

    // THPACK9 orders 21 and 22 have the same demand but different bins.
    fn mixed_order([width, height, depth]: [u32; 3], limit: usize) -> ThreeDProblem {
        use crate::three_d::{Bin3D, BoxDemand3D, RotationMask3D};
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "stock".into(),
                width,
                height,
                depth,
                quantity: Some(limit),
                cost: 1.0,
            }],
            demands: [
                (6, 8, 11, 20),
                (5, 15, 9, 17),
                (4, 13, 7, 13),
                (12, 13, 8, 24),
                (10, 14, 11, 21),
            ]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height, depth, quantity))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity,
                allowed_rotations: RotationMask3D::ALL,
            })
            .collect(),
        }
    }

    #[test]
    fn compression_fits_a_mixed_catalogue_within_the_scan_budget() {
        let problem = mixed_order([17, 16, 20], 20);
        let solution = candidate(&problem, 0, false).expect("THPACK9 order 21");
        assert!(solution.unplaced.is_empty());
        assert!(solution.bin_count <= 20);
        assert_eq!(solution.layouts.iter().map(|b| b.placements.len()).sum::<usize>(), 95);
    }

    #[test]
    fn priced_patterns_preserve_inventory_and_stock_limits_beyond_the_full_grid() {
        let size = [23, 18, 30];
        let mut problem = mixed_order(size, 9);
        let grid = Grid::new(&parts(&problem), size).expect("order 22");
        assert_eq!(grid.cells, 4896);
        assert!(catalogue(&grid, MAX_NODES).is_none());
        let solution = candidate(&problem, 0, false).expect("eight containers");
        assert!(solution.guillotine && !solution.exact);
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 8);
        assert!(solution.metrics.notes[0].contains("Slicing search combined"));
        let mut left: Vec<_> = problem.demands.iter().map(|d| d.quantity).collect();
        for layout in &solution.layouts {
            for (i, p) in layout.placements.iter().enumerate() {
                let source = p.name.parse::<usize>().expect("row index");
                let d = &problem.demands[source];
                left[source] -= 1;
                assert!(d.allowed_rotations.contains(p.rotation));
                assert_eq!(
                    p.rotation.apply(d.width, d.height, d.depth),
                    (p.width, p.height, p.depth)
                );
                assert!(
                    p.x + p.width <= size[0]
                        && p.y + p.height <= size[1]
                        && p.z + p.depth <= size[2]
                );
                assert!(!layout.placements[..i].iter().any(|q| p.x < q.x + q.width
                    && q.x < p.x + p.width
                    && p.y < q.y + q.height
                    && q.y < p.y + p.height
                    && p.z < q.z + q.depth
                    && q.z < p.z + p.depth));
            }
        }
        assert!(left.iter().all(|&n| n == 0));
        problem.bins[0].quantity = Some(7);
        assert!(candidate(&problem, 0, false).is_none());
    }

    #[test]
    fn full_catalogue_exhaustion_keeps_the_small_sample_available() {
        let size = [4; 3];
        let mut problem = mixed_order(size, MAX_TYPES);
        let mut d = problem.demands[0].clone();
        (d.width, d.height, d.depth, d.quantity) = (1, 1, 1, 64);
        problem.demands = vec![d; MAX_TYPES];
        let grid = Grid::new(&parts(&problem), size).expect("unit grid");
        assert_eq!(grid.cells, 64);
        assert!(catalogue(&grid, MAX_NODES).is_none());
        let solution = candidate(&problem, 0, false).expect("one bin per type");
        assert_eq!(solution.bin_count, MAX_TYPES);
        assert!(solution.metrics.notes[0].contains("Slicing search combined"));
    }

    #[test]
    fn priced_rejects_excess_split_work_and_oversized_grids() {
        for side in [32, 33] {
            let size = [side; 3];
            let mut problem = mixed_order(size, 20);
            let mut d = problem.demands[0].clone();
            (d.width, d.height, d.depth) = (6, 7, 7);
            problem.demands = vec![d; MAX_TYPES];
            // The unit edge makes every axis length attainable. At 32
            // the grid fits exactly but the nonempty cuts cost too much.
            let thin = &mut problem.demands[0];
            (thin.width, thin.height, thin.depth) = (1, 17, 17);
            let grid = Grid::new(&parts(&problem), size).expect("dense raster");
            assert_eq!(grid.cells, (side as usize).pow(3));
            assert_eq!(grid.cells > MAX_PRICED_CELLS, side == 33);
            assert!(priced(&grid, &parts(&problem), box_volume(side, side, side)).is_none());
        }
    }

    #[test]
    fn mixed_root_recovers_a_pattern_that_neither_score_selects() {
        let size = [4, 1, 1];
        let mut problem = mixed_order(size, 9);
        problem.demands.truncate(2);
        for d in &mut problem.demands {
            (d.width, d.height, d.depth, d.quantity) = (2, 1, 1, 9);
        }
        let grid = Grid::new(&parts(&problem), size).expect("two slots");
        let (arena, start, original) = priced(&grid, &parts(&problem), 4).expect("root");
        let plans = &arena[start..];
        assert!(plans[..original].iter().all(|p| p.counts != 0x0101));
        assert!(plans[original..].iter().any(|p| p.counts == 0x0101));
        assert_eq!(choose(&plans[..original], &[9, 9], 10).expect("uniform").len(), 10);
        assert_eq!(select(plans, original, &[9, 9], 9).expect("mixed").len(), 9);
    }

    #[test]
    fn mixed_tie_cannot_starve_a_quick_original_exchange() {
        use crate::three_d::{BoxDemand3D, RotationMask3D};
        let size = [23, 22, 18];
        let mut problem = mixed_order(size, 25);
        problem.demands = [
            (5, 6, 14, 59),
            (14, 13, 10, 54),
            (14, 11, 8, 38),
            (4, 10, 4, 28),
            (4, 9, 7, 31),
            (6, 7, 6, 15),
        ]
        .into_iter()
        .enumerate()
        .map(|(i, (width, height, depth, quantity))| BoxDemand3D {
            name: i.to_string(),
            width,
            height,
            depth,
            quantity,
            allowed_rotations: RotationMask3D::ALL,
        })
        .collect();
        let grid = Grid::new(&parts(&problem), size).expect("grid");
        let (arena, start, original) =
            priced(&grid, &parts(&problem), box_volume(23, 22, 18)).expect("sample");
        let plans = &arena[start..];
        let demand: Vec<_> = problem.demands.iter().map(|d| d.quantity).collect();
        for set in [&plans[..original], plans] {
            assert_eq!(choose(set, &demand, 26).expect("greedy").len(), 26);
        }
        assert_eq!(select(plans, original, &demand, 25).expect("quick exchange").len(), 25);
        let solution = candidate(&problem, 0, false).expect("exchange at stock limit");
        assert!(solution.bin_count <= 25);
        assert!(solution.unplaced.is_empty());
    }

    #[test]
    fn projected_scores_match_full_frontiers_with_fixed_and_rotated_boxes() {
        use crate::three_d::RotationMask3D;

        for width in 4..=9 {
            for height in 4..=8 {
                let size = [width, height, 5];
                let mut problem = mixed_order(size, 20);
                problem.demands.truncate(3);
                for (d, (w, h, z)) in
                    problem.demands.iter_mut().zip([(3, 2, 2), (2, 4, 3), (2, 2, 5)])
                {
                    (d.width, d.height, d.depth) = (w, h, z);
                }
                problem.demands[1].allowed_rotations = RotationMask3D::XYZ;
                let grid = Grid::new(&parts(&problem), size).expect("small grid");
                let volume = box_volume(width, height, 5);
                let (full, starts) = catalogue(&grid, MAX_NODES).expect("full");
                for (_, _, a, b) in grid.splits(grid.cells - 1) {
                    assert!(grid.fitting(a).next().is_some());
                    assert!(grid.fitting(b).next().is_some());
                }
                let f = starts[grid.cells - 1];
                let (sample, s, _) = priced(&grid, &parts(&problem), volume).expect("priced");
                for j in 0..=problem.demands.len() {
                    let score = |p: &Pattern| {
                        let used = problem
                            .demands
                            .iter()
                            .enumerate()
                            .map(|(i, d)| {
                                lane(p.counts, i) as u64 * box_volume(d.width, d.height, d.depth)
                            })
                            .sum::<u64>();
                        let copies = j.checked_sub(1).map_or(0, |i| lane(p.counts, i));
                        (copies, used)
                    };
                    assert_eq!(
                        sample[s..].iter().map(score).max(),
                        full[f..].iter().map(score).max()
                    );
                }
            }
        }
    }
}
