//! Bounded construction of a perfect slicing tiling. Geometry is cheap enough
//! to propagate first. Expand actual part subsets only for rectangles that
//! can occur in a full sheet, then solve one exact cover across *all* sheets.
//! A miss, including budget exhaustion, is never evidence of infeasibility.

use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution};
use crate::axis::area_u64;
use crate::axis::gcd;

const MAX_PARTS: usize = u128::BITS as usize;
const MAX_SIDE: usize = 2 * MAX_PARTS;
const MAX_SPLITS: usize = 131_072;
const MAX_PAIRS: usize = 262_144;
const MAX_BLOCKS: usize = 65_536;
const MAX_MEMBERSHIPS: usize = 524_288;
const MAX_COVER_PROBES: usize = 4_000_000;

/// At length L, bit k-1 of the intersection says both k and L-k are
/// attainable. The shorter child fits in 128 bits even on a 256-unit axis.
#[derive(Default, Clone, Copy)]
struct Axis {
    forward: u128,
    backward: u128,
}

impl Axis {
    fn cuts(self, len: usize, balanced: bool) -> u128 {
        let min_len = if balanced { len.div_ceil(4) } else { 1 };
        let half = 1_u128.checked_shl((len / 2) as u32).unwrap_or(0).wrapping_sub(1);
        self.forward & self.backward & half & (u128::MAX << (min_len - 1))
    }

    fn advance(&mut self, len: usize, possible: bool) {
        if possible && len <= MAX_PARTS {
            self.forward |= 1 << (len - 1);
        }
        self.backward = (self.backward << 1) | u128::from(possible);
    }
}

#[derive(Default, Clone)]
struct Shape {
    // Intersection of leaf sets over every possible construction. A zero
    // mask can mean many alternatives, so reachability is a separate bit.
    required: u128,
    possible: bool,
    leaves: u128,
    supported: bool,
    cuts: std::ops::Range<usize>,
    blocks: std::ops::Range<usize>,
}

#[derive(Clone, Copy)]
struct Block {
    mask: u128,
    // Global block indices. Singleton masks are leaves and need no children.
    children: [usize; 2],
    offset: (u32, u32),
}

struct Grid {
    stride: usize,
    unit: (u32, u32),
    shapes: Vec<Shape>,
    cuts: Vec<[usize; 2]>,
}

impl Grid {
    /// Row-major order is topological on both axes. O(W H + C) time and
    /// space on the normalized grid with C candidate cuts.
    fn build(w: usize, h: usize, unit: (u32, u32), leaves: &[usize]) -> Option<Self> {
        let stride = h + 1;
        let root = w * stride + h;
        let mut shapes = vec![Shape::default(); root + 1];
        let mut cuts = Vec::new();
        let mut columns = vec![Axis::default(); stride];
        let mut largest = 0;
        let mut total = 0;
        let mut widths = [false; MAX_SIDE + 1];
        let mut heights = [false; MAX_SIDE + 1];
        widths[w] = true;
        heights[h] = true;
        for (i, &id) in leaves.iter().enumerate() {
            let s = &mut shapes[id];
            s.required = if s.possible { 0 } else { 1 << i };
            s.possible = true;
            s.leaves |= 1 << i;
            let (x, y) = (id / stride, id % stride);
            widths[x] = true;
            widths[w - x] = true;
            heights[y] = true;
            heights[h - y] = true;
            largest = largest.max(x * y);
            total += x * y;
        }

        // Bias dense searches toward balanced subdivisions. This restricts
        // the witness search only. Never use it to raise a lower bound.
        // Uneven cuts often leave a part spanning one side of the cut
        // or the complementary length on the far side. On smaller jobs
        // with a large outlier, use that clue instead of a split ratio.
        let uneven = leaves.len() <= 64 && largest * leaves.len() > 3 * total;
        let balanced = leaves.len() > 32 && !uneven;
        for (x, &known_width) in widths.iter().enumerate().take(w + 1).skip(1) {
            let mut row = Axis::default();
            for (y, column) in columns.iter_mut().enumerate().skip(1) {
                let id = x * stride + y;
                let (prior, current) = shapes.split_at_mut(id);
                let s = &mut current[0];
                let start = cuts.len();
                if (!balanced || x * y >= largest) && (!uneven || known_width || heights[y]) {
                    for (line, len, step) in [(*column, x, stride), (row, y, 1)] {
                        let mut positions = line.cuts(len, balanced);
                        while positions != 0 {
                            let k = positions.trailing_zeros() as usize + 1;
                            positions &= positions - 1;
                            let a = id - k * step;
                            let b = id - (len - k) * step;
                            let (left, right) = (prior[a].required, prior[b].required);
                            if left & right != 0 {
                                continue;
                            }
                            if cuts.len() == MAX_SPLITS {
                                return None;
                            }
                            cuts.push([a, b]);
                            let required = left | right;
                            s.required = if s.possible { s.required & required } else { required };
                            s.possible = true;
                        }
                    }
                }
                s.cuts = start..cuts.len();
                column.advance(x, s.possible);
                row.advance(y, s.possible);
            }
        }
        if !shapes[root].possible {
            return None;
        }
        shapes[root].supported = true;
        for id in (0..=root).rev() {
            if shapes[id].supported {
                for &[a, b] in &cuts[shapes[id].cuts.clone()] {
                    shapes[a].supported = true;
                    shapes[b].supported = true;
                }
            }
        }
        leaves.iter().all(|&id| shapes[id].supported).then_some(Self { stride, unit, shapes, cuts })
    }

    /// One witness per (shape, subset) suffices. Future joins only inspect
    /// dimensions and disjointness. Bound the full Cartesian products before
    /// iterating, including rejected pairs, and cap retained witnesses.
    /// With P pairs, B retained blocks, and C cuts, the work is
    /// O(W H + C + P log(P + 1)) and the extra storage is O(B + P).
    fn expand(mut self) -> Option<(Vec<Block>, usize, usize)> {
        let mut blocks: Vec<Block> = Vec::new();
        let mut next = Vec::new();
        let mut pairs = 0usize;
        for id in 0..self.shapes.len() {
            let (prior, current) = self.shapes.split_at_mut(id);
            let s = &mut current[0];
            if !s.supported {
                continue;
            }
            let mut leaves = s.leaves;
            while leaves != 0 {
                let mask = 1u128 << leaves.trailing_zeros();
                next.push(Block { mask, children: [0; 2], offset: (0, 0) });
                leaves ^= mask;
            }
            for &[a, b] in &self.cuts[s.cuts.clone()] {
                let left = prior[a].blocks.clone();
                let right = prior[b].blocks.clone();
                pairs = pairs.checked_add(left.len().checked_mul(right.len())?)?;
                if pairs > MAX_PAIRS {
                    return None;
                }
                let offset = if id - a < self.stride {
                    (0, ((a % self.stride) as u32).checked_mul(self.unit.1)?)
                } else {
                    (((a / self.stride) as u32).checked_mul(self.unit.0)?, 0)
                };
                for i in left {
                    for j in right.clone() {
                        let (l, r) = (blocks[i].mask, blocks[j].mask);
                        if l & r == 0 {
                            if next.len() >= MAX_BLOCKS {
                                return None;
                            }
                            next.push(Block { mask: l | r, children: [i, j], offset });
                        }
                    }
                }
            }
            next.sort_unstable_by_key(|b| b.mask);
            next.dedup_by_key(|b| b.mask);
            let start = blocks.len();
            if start + next.len() > MAX_BLOCKS {
                return None;
            }
            blocks.append(&mut next);
            s.blocks = start..blocks.len();
        }
        Some((blocks, self.shapes.last()?.blocks.start, pairs))
    }
}

/// Branch on the remaining part with the fewest still compatible sheets.
/// Each step removes at least one copy. Depth is bounded by MAX_PARTS.
fn cover(
    remaining: u128,
    blocks: &[Block],
    by_part: &[Vec<usize>],
    chosen: &mut Vec<usize>,
    probes: &mut usize,
) -> Option<bool> {
    if remaining == 0 {
        return Some(true);
    }
    let mut parts = remaining;
    let mut fewest = usize::MAX;
    let mut choices = &[][..];
    while parts != 0 {
        let list = &by_part[parts.trailing_zeros() as usize];
        let mut count = 0;
        for &i in list {
            *probes = probes.checked_sub(1)?;
            if blocks[i].mask & !remaining == 0 {
                count += 1;
                if count >= fewest {
                    break;
                }
            }
        }
        if count == 0 {
            return Some(false);
        }
        if count < fewest {
            choices = list;
            fewest = count;
            if count == 1 {
                break;
            }
        }
        parts &= parts - 1;
    }
    for &i in choices {
        *probes = probes.checked_sub(1)?;
        let mask = blocks[i].mask;
        if mask & !remaining == 0 && cover(remaining ^ mask, blocks, by_part, chosen, probes)? {
            chosen.push(i);
            return Some(true);
        }
    }
    Some(false)
}

// Only accept a witness that covers every input part in the requested
// sheet budget. An arbitrary exact cover may use a different number.
fn batch_cover(
    blocks: &[Block],
    by_part: &[Vec<usize>],
    per_batch: usize,
) -> Option<(Vec<usize>, usize)> {
    let mut chosen = Vec::with_capacity(per_batch);
    let mut probes = MAX_COVER_PROBES;
    let remaining = u128::MAX >> (MAX_PARTS - by_part.len());
    if !cover(remaining, blocks, by_part, &mut chosen, &mut probes)? || chosen.len() != per_batch {
        return None;
    }
    Some((chosen, MAX_COVER_PROBES - probes))
}

pub(super) fn candidate(problem: &TwoDProblem, options: &TwoDOptions) -> Option<TwoDSolution> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    if sheet.edge_kerf_relief || problem.demands.len() > MAX_PARTS {
        return None;
    }
    let k = sheet.kerf;
    let capacity = u128::from(area_u64(sheet.width + k, sheet.height + k));
    let mut area = 0u128;
    let (mut gx, mut gy) = (0, 0);
    let (mut widest, mut tallest) = (0, 0);
    let mut common_quantity = 0;
    let mut quantity = 0;
    // Look for a witness in the supplied orientation. All other allowed
    // orientations remain available on fallback. Padding one trailing gap
    // on both parts and stock gives an area bound independent of rotation.
    for d in &problem.demands {
        if d.width > sheet.width || d.height > sheet.height {
            return None;
        }
        let (pw, ph) = (d.width + k, d.height + k);
        gx = gcd(gx, pw);
        gy = gcd(gy, ph);
        widest = widest.max(pw);
        tallest = tallest.max(ph);
        area += u128::from(area_u64(pw, ph)) * d.quantity as u128;
        quantity += d.quantity;
        common_quantity = gcd(common_quantity, u32::try_from(d.quantity).ok()?);
    }
    let target = u32::try_from(area.div_ceil(capacity)).ok()?;
    if target == 0 || sheet.quantity.is_some_and(|q| q < target as usize) {
        return None;
    }
    // A common divisor of demand counts and the target lets us solve a
    // smaller job once and repeat it without rounding any quantity.
    let repeats = gcd(common_quantity, target) as usize;
    let n = quantity / repeats;
    if !(2..=MAX_PARTS).contains(&n) {
        return None;
    }
    // All sheets must have the same *occupied* rectangle in this search.
    // Its area fixes the product of the normalized sides. Try the widest
    // fitting factorization, allowing a clean remnant beyond its edges.
    let denominator = u128::from(target) * u128::from(area_u64(gx, gy));
    if !area.is_multiple_of(denominator) {
        return None;
    }
    let cells = usize::try_from(area / denominator).ok()?;
    let max_w = MAX_SIDE.min(((sheet.width + k) / gx) as usize);
    let max_h = MAX_SIDE.min(((sheet.height + k) / gy) as usize);
    let (w, h) = ((widest / gx) as usize..=max_w).rev().find_map(|w| {
        let h = cells / w;
        (cells.is_multiple_of(w) && h >= (tallest / gy) as usize && h <= max_h).then_some((w, h))
    })?;
    let copies: Vec<_> =
        problem.demands.iter().flat_map(|d| std::iter::repeat_n(d, d.quantity / repeats)).collect();
    let leaves: Vec<_> = copies
        .iter()
        .map(|d| ((d.width + k) / gx) as usize * (h + 1) + ((d.height + k) / gy) as usize)
        .collect();
    let per_batch = target as usize / repeats;
    let grid = Grid::build(w, h, (gx, gy), &leaves)?;
    let (blocks, start, pairs) = grid.expand()?;
    let mut by_part = vec![vec![]; n];
    let mut slots = MAX_MEMBERSHIPS;
    for (id, block) in blocks.iter().enumerate().skip(start) {
        let mut mask = block.mask;
        slots = slots.checked_sub(mask.count_ones() as usize)?;
        while mask != 0 {
            by_part[mask.trailing_zeros() as usize].push(id);
            mask &= mask - 1;
        }
    }
    let (chosen, probes) = batch_cover(&blocks, &by_part, per_batch)?;
    let mut layouts = Vec::with_capacity(target as usize);
    let mut stack = Vec::new();
    for id in chosen {
        let mut placements = Vec::new();
        stack.push((id, 0u32, 0u32));
        while let Some((i, x, y)) = stack.pop() {
            let b = blocks[i];
            if b.mask.is_power_of_two() {
                let d = copies[b.mask.trailing_zeros() as usize];
                placements.push(Placement2D {
                    name: d.name.clone(),
                    x,
                    y,
                    width: d.width,
                    height: d.height,
                    rotated: false,
                });
            } else {
                let [a, b_id] = b.children;
                stack.push((b_id, x.checked_add(b.offset.0)?, y.checked_add(b.offset.1)?));
                stack.push((a, x, y));
            }
        }
        layouts.extend(std::iter::repeat_n((0, placements), repeats));
    }
    TwoDSolution::from_layouts(
        "slicing_cover",
        true,
        &problem.sheets,
        layouts,
        Vec::new(),
        SolverMetrics2D {
            iterations: 1,
            explored_states: pairs + probes,
            notes: vec!["Guillotine tiling at the padded area bound".into()],
        },
        options.min_usable_side,
    )
    .ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D, bounded_search::validate_solution, solve_2d};

    fn order(w: u32, h: u32, kerf: u32, items: &[(u32, u32, usize)]) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: w,
                height: h,
                cost: 1.0,
                quantity: None,
                kerf,
                edge_kerf_relief: false,
            }],
            demands: items
                .iter()
                .enumerate()
                .map(|(i, &(width, height, quantity))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity,
                    can_rotate: false,
                })
                .collect(),
        }
    }

    fn check(p: &TwoDProblem, count: usize) {
        let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
        let sol = candidate(p, &opts).expect("slicing cover");
        assert_eq!(sol.sheet_count, count);
        assert!(sol.guillotine && sol.unplaced.is_empty());
        validate_solution(p, &sol).expect("valid geometry and inventory");
        crate::two_d::geometry::assert_slicing(&sol);
        let auto = solve_2d(p.clone(), opts).expect("Auto");
        assert_eq!(auto.sheet_count, count);
        assert!(auto.unplaced.is_empty());
        validate_solution(p, &auto).expect("Auto geometry and inventory");
    }

    #[test]
    fn reflected_cuts_match_scalar_pairs_through_the_word_boundary() {
        let mut axis = Axis::default();
        let possible = |i: usize| i % 5 == 3 || i % 11 == 7 || i == 128;
        for len in 1..=MAX_SIDE {
            for balanced in [false, true] {
                let mut expected = 0u128;
                for k in 1..=len / 2 {
                    if (!balanced || k >= len.div_ceil(4)) && possible(k) && possible(len - k) {
                        expected |= 1 << (k - 1);
                    }
                }
                assert_eq!(axis.cuts(len, balanced), expected, "length {len}");
            }
            axis.advance(len, possible(len));
        }
    }

    #[test]
    fn joins_both_axes_and_preserves_each_named_copy() {
        let p = order(
            120,
            90,
            0,
            &[(70, 90, 1), (50, 40, 1), (50, 50, 1), (120, 30, 1), (50, 60, 1), (70, 60, 1)],
        );
        check(&p, 2);
        let repeated =
            order(120, 90, 0, &[(70, 90, 1), (50, 40, 2), (50, 50, 1), (70, 90, 1), (50, 50, 1)]);
        check(&repeated, 2);
    }

    #[test]
    fn scaled_batches_preserve_blade_gaps_and_allow_a_margin() {
        // Padded tiles 70x90, 50x50 and 50x40 tile 120x90 exactly.
        // Sheet padding gives 121x90 and fewer than 80 sheets cannot fit.
        let mut p = order(118, 87, 3, &[(67, 87, 80), (47, 47, 80), (47, 37, 80)]);
        p.sheets[0].quantity = Some(80);
        check(&p, 80);
        p.sheets[0].quantity = Some(79);
        assert!(candidate(&p, &TwoDOptions::default()).is_none());
        p.sheets[0].quantity = None;
        p.sheets[0].edge_kerf_relief = true;
        assert!(candidate(&p, &TwoDOptions::default()).is_none());
    }

    #[test]
    fn covers_all_128_bits_and_large_scaled_coordinates() {
        let parts: Vec<_> = (1..=64u32)
            .flat_map(|i| {
                let w = i + 63;
                [(w.saturating_mul(4_000_000), 20, 1), ((256 - w).saturating_mul(4_000_000), 20, 1)]
            })
            .collect();
        let p = order(1_024_000_000, 20, 0, &parts);
        check(&p, 64);
    }

    #[test]
    fn uneven_splits_keep_the_complementary_edges_of_an_outlier() {
        // The large tile needs a 1x10 strip at its side and three pieces
        // across the top. Neither cut would pass a quarter-side threshold.
        let input = order(10, 11, 0, &[(9, 10, 1), (1, 10, 1), (2, 1, 1), (3, 1, 1), (5, 1, 1)]);
        check(&input, 1);
    }

    #[test]
    fn only_nontrivial_batches_that_fit_the_bit_mask_enter_the_grid() {
        let options = TwoDOptions::default();
        for input in [
            order(1, 1, 0, &[]),
            order(1, 1, 0, &[(1, 1, 5)]), // reduces to a single part
            order(129, 1, 0, &[(1, 1, 129)]),
            order(129, 1, 0, &[(1, 1, 1); MAX_PARTS + 1]),
        ] {
            assert!(candidate(&input, &options).is_none());
        }
    }

    #[test]
    fn dense_grid_stops_at_the_split_limit_before_expanding_subsets() {
        // Duplicate unit tiles make every cut attainable on both axes.
        // 64 * 2 * sum(floor(k / 2), k=1..64) is exactly MAX_SPLITS.
        let square = |side| Grid::build(side, side, (1, 1), &[side + 2; 2]);
        let grid = square(64).expect("inclusive split budget");
        assert_eq!(grid.cuts.len(), MAX_SPLITS);
        assert!(square(65).is_none());
    }

    #[test]
    fn expansion_bounds_duplicate_witnesses_and_rejected_pairs() {
        let strip = |width, copies| {
            Grid::build(width, 1, (1, 1), &vec![3; copies]).expect("unit strip").expand()
        };
        // Each triple occurs three times before deduplication.
        let (blocks, start, _) = strip(3, 51).expect("below the temporary block limit");
        assert_eq!(blocks.len() - start, 51 * 50 * 49 / 6);
        assert!(strip(3, 52).is_none());

        // With twelve units, seven-wide strips exceed the Cartesian product
        // budget even though very few pairs have disjoint part masks.
        assert!(strip(6, 12).is_some());
        assert!(strip(7, 12).is_none());
    }

    #[test]
    fn expansion_counts_retained_children_against_the_block_limit() {
        // The only slicing tree joins 7x5 and 4x5, stacks 11x3, then
        // adds 6x8. Each independent choice of copies gives a distinct root.
        let expand = |copies| {
            let leaves: Vec<_> = [(7, 5), (4, 5), (11, 3), (6, 8)]
                .into_iter()
                .flat_map(|(w, h)| std::iter::repeat_n(w * 9 + h, copies))
                .collect();
            Grid::build(17, 8, (1, 1), &leaves).expect("slicing tree").expand()
        };
        let (blocks, start, _) = expand(15).expect("room for children and roots");
        assert_eq!(blocks.len() - start, 15usize.pow(4));
        // 16^4 roots fit on their own, but the children are still needed.
        assert!(expand(16).is_none());
    }

    #[test]
    fn exact_cover_backtracks_before_taking_the_bridge_between_odd_groups() {
        // Joining 0 to 2 strands 1. The only cover uses the 2-3 bridge.
        let masks = [0b000101, 0b000011, 0b000110, 0b001100, 0b011000, 0b101000, 0b110000];
        let blocks = masks.map(|mask| Block { mask, children: [0; 2], offset: (0, 0) });
        let by_part =
            [vec![0, 1], vec![1, 2], vec![0, 2, 3], vec![3, 4, 5], vec![4, 6], vec![5, 6]];
        let mut chosen = Vec::new();
        assert_eq!(cover(0b111111, &blocks, &by_part, &mut chosen, &mut 100), Some(true));
        chosen.sort_unstable();
        assert_eq!(chosen, vec![1, 3, 6]);
        assert!(batch_cover(&blocks, &by_part, 2).is_none());
        chosen.clear();
        assert_eq!(cover(0b111, &blocks, &by_part, &mut chosen, &mut 100), Some(false));
        assert!(chosen.is_empty());
    }

    #[test]
    fn infeasible_inventory_and_exhaustion_never_create_a_witness() {
        let p = order(10, 10, 0, &[(6, 10, 3), (2, 10, 1)]);
        assert!(candidate(&p, &TwoDOptions::default()).is_none());
        let mut chosen = Vec::new();
        assert_eq!(cover(1, &[], &[vec![0]], &mut chosen, &mut 0), None);
        assert!(chosen.is_empty());
        let p = order(10, 9, 0, &[(9, 10, 1), (10, 9, 1)]);
        let mut rot = p;
        rot.demands[0].can_rotate = true;
        assert!(candidate(&rot, &TwoDOptions::default()).is_none());
        let sol = solve_2d(rot.clone(), TwoDOptions::default()).expect("fallback can rotate");
        assert_eq!(sol.sheet_count, 2);
        validate_solution(&rot, &sol).expect("rotating fallback");
    }
}
