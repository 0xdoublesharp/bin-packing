//! Certified sheet counts for one repeated rectangle. The same two-variable
//! integer optimization computes a feasible band pattern and a capacity bound
//! that applies even to non-slicing layouts.

use super::{
    ItemInstance2D, Placement2D, RectDemand2D, Sheet2D, SolverMetrics2D, TwoDOptions, TwoDProblem,
    TwoDSolution,
};
use crate::Result;

// Maximize c*x + d*floor((a*x+b)/m) over integers 0..=n. Reduce the slope
// modulo m. Between jumps the objective is linear, so only one end of
// each plateau matters. Index those ends by plateau number and recurse
// with the Euclidean algorithm's next divisor. O(log m), even for millions
// of bands. Coefficients grow by at most the input Euclidean continuants
// (< 2^31), leaving ample room in i128 for each product with x.
fn best_index(n: i128, c: i128, d: i128, a: i128, b: i128, m: i128) -> i128 {
    let c = c + d * a.div_euclid(m);
    let a = a.rem_euclid(m);
    let b = b.rem_euclid(m);
    if c >= 0 && d >= 0 {
        return n;
    }
    if c <= 0 && d <= 0 {
        return 0;
    }
    let jumps = (a * n + b) / m;
    if jumps == 0 {
        return if c > 0 { n } else { 0 };
    }
    // For increasing plateaus take the last x before each jump, plus n.
    // For decreasing plateaus take the first x after each jump, plus 0.
    let (offset, endpoint) = if c > 0 { (m - b - 1, n) } else { (m - b + a - 1, 0) };
    let k = best_index(jumps - 1, d, c, m, offset, a);
    let x = (m * k + offset) / a;
    let value = |x| c * x + d * ((a * x + b) / m);
    if value(x) > value(endpoint) { x } else { endpoint }
}

// Fixing the first count x leaves room for floor((limit - p*x)/q)
// bands of the other kind. Both rewards are positive.
pub(crate) fn pair(limit: u64, [p, q]: [u64; 2], [u, v]: [u64; 2]) -> [u64; 2] {
    let x = best_index(
        i128::from(limit / p),
        i128::from(u),
        i128::from(v),
        -i128::from(p),
        i128::from(limit),
        i128::from(q),
    ) as u64;
    [x, (limit - p * x) / q]
}

// Compact every part against its predecessors in each axis separately.
// Each compacted extent is the length of a chain of padded sides, so it
// cannot exceed the best attainable sum on that axis. The original
// separating axis of every pair is preserved. Thus even a packing with
// interlocked orientations fits inside this smaller rectangle.
fn projection(limit: u64, sides: [u64; 2]) -> u64 {
    let [x, y] = pair(limit, sides, sides);
    x * sides[0] + y * sides[1]
}

// Barnes's pallet-loading bound on the compacted, padded sheet.
// Count empty unit cells by their two residues modulo p, either padded
// tile side. On each axis some residues occur once more than the rest.
// Choose a frequent and a rare residue per axis. The alternating sum
// FF + RR - FR - RF of stock cell counts is (1 * 1) = 1. Every tile
// spans a full period on one axis, contributing zero in either rotation.
// Hence at least one FF or RR cell must remain empty per quartet.
//
// There are a*b quartets, where a and b count the FF and RR residue
// pairs. Each FF hole serves b quartets and each RR hole serves a.
// Dividing by max(a,b) gives the bound in O(1), including zero when an
// axis has no frequent residues. The padded dimensions are below 2^31.
fn residue_waste(width: u64, height: u64, p: u64) -> u64 {
    let (x, y) = (width % p, height % p);
    (x * y).min((p - x) * (p - y))
}

struct Bands {
    transpose: bool,
    first_rotated: bool,
    per_band: [u64; 2],
    counts: [u64; 2],
}

impl Bands {
    fn capacity(&self) -> u64 {
        self.per_band[0] * self.counts[0] + self.per_band[1] * self.counts[1]
    }

    // O(quantity), independent of the number of empty slots on the sheet.
    fn placements(&self, demand: &RectDemand2D, kerf: u32, quantity: usize) -> Vec<Placement2D> {
        let mut result = Vec::with_capacity(quantity);
        let mut offset = 0;
        for (i, &count) in self.counts.iter().enumerate() {
            let rotated = self.first_rotated ^ (i == 1);
            let (width, height) =
                if rotated { (demand.height, demand.width) } else { (demand.width, demand.height) };
            let (across, depth) = if self.transpose { (height, width) } else { (width, height) };
            let pitch = u64::from(across) + u64::from(kerf);
            for _ in 0..count {
                for j in 0..self.per_band[i] {
                    let (x, y) =
                        if self.transpose { (offset, j * pitch) } else { (j * pitch, offset) };
                    result.push(Placement2D {
                        name: demand.name.clone(),
                        x: x as u32,
                        y: y as u32,
                        width,
                        height,
                        rotated,
                    });
                    if result.len() == quantity {
                        return result;
                    }
                }
                offset += u64::from(depth) + u64::from(kerf);
            }
        }
        result
    }
}

// Padded axis limit for a trailing piece of physical length `side`.
// Under edge kerf relief, the trailing piece may extend up to `kerf` past the
// physical edge provided its origin stays strictly on the sheet (`< length`).
fn axis_limit(length: u32, side: u32, kerf: u32, relief: bool) -> u64 {
    u64::from(length)
        + u64::from(kerf)
        + if relief { u64::from(kerf.min(side.saturating_sub(1))) } else { 0 }
}

// Maximize band reward across two band depths `d0 <= d1`, ensuring the last
// placed band respects both the effective bound and the on-sheet origin check.
fn band_counts(
    length: u32,
    [d0, d1]: [u32; 2],
    [u0, u1]: [u64; 2],
    kerf: u32,
    relief: bool,
) -> [u64; 2] {
    debug_assert!(d0 <= d1);
    let p0 = u64::from(d0) + u64::from(kerf);
    let p1 = u64::from(d1) + u64::from(kerf);
    let limit0 = axis_limit(length, d0, kerf, relief);
    let limit1 = axis_limit(length, d1, kerf, relief);
    if limit0 == limit1 {
        return pair(limit0, [p0, p1], [u0, u1]);
    }
    let mut best = [limit0 / p0, 0];
    if limit1 >= p1 {
        let [x, y] = pair(limit1 - p1, [p0, p1], [u0, u1]);
        let with1 = [x, y + 1];
        if u0 * with1[0] + u1 * with1[1] > u0 * best[0] + u1 * best[1] {
            best = with1;
        }
    }
    best
}

fn plan(sheet: &Sheet2D, demand: &RectDemand2D) -> Option<(Bands, u64)> {
    let item = ItemInstance2D {
        name: String::new(),
        width: demand.width,
        height: demand.height,
        can_rotate: demand.can_rotate,
        fixed_rotation: None,
    };
    let mut orientations = item.orientations_on(sheet);
    let (w0, h0, rot0) = orientations.next()?;
    let k = sheet.kerf;
    let relief = sheet.edge_kerf_relief;
    // Inflate both the effective sheet and every item by one trailing
    // kerf. Disjoint inflated rectangles enforce the required axis gap.
    let pad = |length| u64::from(length) + u64::from(k);
    let Some((w1, h1, rot1)) = orientations.next() else {
        // With fixed orientation both chain lengths are exact multiples.
        let grid = Bands {
            transpose: false,
            first_rotated: rot0,
            per_band: [axis_limit(sheet.width, w0, k, relief) / pad(w0), 0],
            counts: [axis_limit(sheet.height, h0, k, relief) / pad(h0), 0],
        };
        let capacity = grid.capacity();
        return Some((grid, capacity));
    };
    let max_side = w0.max(h0);
    let (pw, ph) = (pad(w0), pad(h0));
    let x = projection(axis_limit(sheet.width, max_side, k, relief), [pw, ph]);
    let y = projection(axis_limit(sheet.height, max_side, k, relief), [pw, ph]);
    let mut upper = x * y / (pw * ph);
    let (row_a, row_b) =
        if h0 <= h1 { ((w0, h0, rot0), (w1, h1, rot1)) } else { ((w1, h1, rot1), (w0, h0, rot0)) };
    let rows = [
        axis_limit(sheet.width, row_a.0, k, relief) / pad(row_a.0),
        axis_limit(sheet.width, row_b.0, k, relief) / pad(row_b.0),
    ];
    let mut best = Bands {
        transpose: false,
        first_rotated: row_a.2,
        per_band: rows,
        counts: band_counts(sheet.height, [row_a.1, row_b.1], rows, k, relief),
    };
    if best.capacity() < upper {
        // The two periods can charge the same empty cells.
        let waste = residue_waste(x, y, pw).max(residue_waste(x, y, ph));
        upper = (x * y - waste) / (pw * ph);
    }
    if best.capacity() < upper {
        let (col_a, col_b) = if w0 <= w1 {
            ((w0, h0, rot0), (w1, h1, rot1))
        } else {
            ((w1, h1, rot1), (w0, h0, rot0))
        };
        let columns = [
            axis_limit(sheet.height, col_a.1, k, relief) / pad(col_a.1),
            axis_limit(sheet.height, col_b.1, k, relief) / pad(col_b.1),
        ];
        let vertical = Bands {
            transpose: true,
            first_rotated: col_a.2,
            per_band: columns,
            counts: band_counts(sheet.width, [col_a.0, col_b.0], columns, k, relief),
        };
        if vertical.capacity() > best.capacity() {
            best = vertical;
        }
    }
    Some((best, upper))
}

// For fixed count on a single stock type, unclipped material minimizes
// waste. Of the layouts tied on that objective, concentrating as many
// parts as possible onto all but the last sheet maximizes both the largest
// waste and the sum of squared wastes (convexity). These bound both drop
// metrics because the canonical free regions are disjoint.
fn all_keys_optimal(
    solution: &TwoDSolution,
    sheet: &Sheet2D,
    demand: &RectDemand2D,
    upper: u64,
    min_usable_side: u32,
) -> bool {
    if solution.total_waste_area == 0 {
        return true;
    }
    // Equality forces a padded tiling on every sheet, regardless of
    // orientation. As in contour, no empty square can exceed the kerf.
    if !sheet.edge_kerf_relief && min_usable_side > sheet.kerf {
        let pad = |side| u128::from(side) + u128::from(sheet.kerf);
        if pad(sheet.width) * pad(sheet.height) * solution.sheet_count as u128
            == pad(demand.width) * pad(demand.height) * demand.quantity as u128
        {
            return true;
        }
    }
    let area = u64::from(sheet.width) * u64::from(sheet.height);
    let part = u64::from(demand.width) * u64::from(demand.height);
    if solution.layouts.iter().any(|layout| {
        u128::from(layout.used_area) != layout.placements.len() as u128 * u128::from(part)
    }) {
        return false;
    }
    let capacity = upper.min(area / part);
    let full = solution.sheet_count as u64 - 1;
    let tail = demand.quantity as u64 - full * capacity;
    let small = u128::from(area - capacity * part);
    let large = area - tail * part;
    let sum = (small * small)
        .saturating_mul(u128::from(full))
        .saturating_add(u128::from(large) * u128::from(large));
    solution.max_usable_drop_area == large && solution.total_sum_sq_usable_drop_areas == sum
}

/// The boolean certifies the secondary ranking keys as well as the count.
/// A count-only certificate must still compete with the ordinary ensemble.
pub(super) fn candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<Option<(TwoDSolution, bool)>> {
    let ([sheet], [demand]) = (problem.sheets.as_slice(), problem.demands.as_slice()) else {
        return Ok(None);
    };
    let Some((bands, upper)) = plan(sheet, demand) else {
        return Ok(None);
    };
    let quantity = demand.quantity as u64;
    let capacity = bands.capacity();
    let required = quantity.div_ceil(capacity);
    if required != quantity.div_ceil(upper) || sheet.quantity.is_some_and(|q| required > q as u64) {
        return Ok(None);
    }
    let layouts = (0..required)
        .map(|index| {
            let count = capacity.min(quantity - index * capacity) as usize;
            (0, bands.placements(demand, sheet.kerf, count))
        })
        .collect();
    let solution = TwoDSolution::from_layouts(
        "regular_bands",
        true,
        &problem.sheets,
        layouts,
        Vec::new(),
        SolverMetrics2D {
            iterations: 1,
            explored_states: 0,
            notes: vec![format!(
                "minimum sheet count proven by a capacity of at most {upper} parts per sheet"
            )],
        },
        options.min_usable_side,
    )?;
    let proven = all_keys_optimal(&solution, sheet, demand, upper, options.min_usable_side);
    Ok(Some((solution, proven)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::bounded_search::validate_solution;

    fn repeated(width: u32, height: u32, w: u32, h: u32, quantity: usize) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width,
                height,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "tile".into(),
                width: w,
                height: h,
                quantity,
                can_rotate: true,
            }],
        }
    }

    #[test]
    fn a_deeper_band_cannot_start_beyond_the_relieved_edge() {
        assert_eq!(band_counts(5, [1, 9], [2, 4], 2, true), [2, 0]);
        let p = repeated(8, 4, 4, 4, 3);
        let (bands, _) = plan(&p.sheets[0], &p.demands[0]).expect("two full slots");
        let parts = bands.placements(&p.demands[0], 0, 3);
        assert_eq!(parts.len(), 2);
        assert_eq!((parts[1].x, parts[1].y), (4, 0));
    }

    #[test]
    fn euclidean_steps_match_exhaustive_band_counts() {
        for p in 1..=8 {
            for q in 1..=8 {
                for u in 1..=8 {
                    for v in 1..=8 {
                        for limit in 0..=45 {
                            let [x, y] = pair(limit, [p, q], [u, v]);
                            let expected = (0..=limit / p)
                                .map(|i| u * i + v * ((limit - p * i) / q))
                                .max()
                                .expect("zero bands fit");
                            assert!(p * x + q * y <= limit);
                            assert_eq!(u * x + v * y, expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn mixed_bands_fill_with_guillotine_cuts_in_either_direction() {
        for (width, height) in [(6, 5), (5, 6)] {
            let problem = repeated(width, height, 3, 2, 10);
            let (solution, proven) =
                candidate(&problem, &TwoDOptions::default()).expect("layout").expect("certificate");
            assert!(proven && solution.guillotine);
            assert_eq!((solution.sheet_count, solution.total_waste_area), (2, 0));
            assert_eq!(solution.metrics.explored_states, 0);
            validate_solution(&problem, &solution).expect("valid mixed rotations");
            crate::two_d::geometry::assert_slicing(&solution);
        }
    }

    #[test]
    fn kerf_only_waste_settles_offcuts_above_the_kerf_width() {
        let mut p = repeated(11, 11, 5, 5, 8);
        p.sheets[0].kerf = 1;
        for (min_usable_side, expected) in [(1, false), (2, true)] {
            let options = TwoDOptions { min_usable_side, ..Default::default() };
            let (solution, proven) = candidate(&p, &options).expect("layout").expect("full grid");
            assert_eq!(solution.total_waste_area, 42);
            assert_eq!(proven, expected);
        }
    }

    #[test]
    fn projection_improves_area_without_claiming_secondary_objectives() {
        // Raw area admits six parts but height 15 compacts to 14.
        let problem = repeated(10, 15, 4, 6, 11);
        let (solution, proven) =
            candidate(&problem, &TwoDOptions::default()).expect("layout").expect("capacity proof");
        assert_eq!(solution.sheet_count, 3);
        assert!(!proven);
        validate_solution(&problem, &solution).expect("column pattern");
        let adaptive =
            crate::two_d::adaptive::solve_2d_adaptive(problem.clone(), Default::default())
                .expect("projected capacity");
        assert!(adaptive.count_optimal && adaptive.stopped_on_bound);
        assert_eq!(adaptive.lower_bound, 3);
        assert_eq!(adaptive.candidates_run, 1);
        assert_eq!(adaptive.solution.metrics.explored_states, 0);
        let mut scarce = problem;
        scarce.sheets[0].quantity = Some(2);
        assert!(candidate(&scarce, &TwoDOptions::default()).expect("scarce stock").is_none());
        // Four 3x2 parts need a nonslicing pattern on a 5x5.
        let ring = repeated(5, 5, 3, 2, 4);
        assert!(candidate(&ring, &TwoDOptions::default()).expect("interlock").is_none());
    }

    #[test]
    fn residue_pairs_close_gaps_left_by_both_projections() {
        // Nine bars would fill the area, but at least four cells must
        // stay empty even if the bars interlock.
        let p = repeated(6, 6, 4, 1, 17);
        assert_eq!(exhaustive_capacity(&p.sheets[0], &p.demands[0]), 8);
        for (width, height, w, h, capacity) in [(6, 6, 4, 1, 8), (14, 26, 8, 3, 14)] {
            let p = repeated(width, height, w, h, 2 * capacity + 1);
            let sides = [u64::from(w), u64::from(h)];
            let area = projection(u64::from(width), sides) * projection(u64::from(height), sides);
            assert_eq!(area / (sides[0] * sides[1]), capacity as u64 + 1);
            let (bands, upper) = plan(&p.sheets[0], &p.demands[0]).expect("fit");
            assert_eq!((bands.capacity(), upper), (capacity as u64, capacity as u64));
            let result = crate::two_d::adaptive::solve_2d_adaptive(p.clone(), Default::default())
                .expect("joint residue proof");
            assert_eq!((result.lower_bound, result.solution.sheet_count), (3, 3));
            assert!(result.count_optimal && result.stopped_on_bound);
            assert_eq!(result.candidates_run, 1);
            assert_eq!(result.solution.metrics.explored_states, 0);
            validate_solution(&p, &result.solution).expect("valid mixed bands");
        }
        // Both effective sheets pad to 14×26 and each tile pads to 8×3.
        for (width, height, relief) in [(13, 25, false), (12, 24, true)] {
            let mut p = repeated(width, height, 7, 2, 29);
            p.sheets[0].kerf = 1;
            p.sheets[0].edge_kerf_relief = relief;
            let (solution, _) =
                candidate(&p, &Default::default()).expect("layout").expect("padded bound");
            assert_eq!(solution.sheet_count, 3);
            validate_solution(&p, &solution).expect("valid padded mixed bands");
        }
    }

    #[test]
    fn exact_last_drop_and_large_capacity_need_no_slot_expansion() {
        let problem = repeated(6, 6, 2, 2, 15);
        let (solution, proven) =
            candidate(&problem, &TwoDOptions::default()).expect("layout").expect("certificate");
        assert_eq!(solution.max_usable_drop_area, 12);
        assert!(proven);
        let huge = repeated(1 << 30, 1 << 30, 1, 2, 3);
        let (solution, _) =
            candidate(&huge, &TwoDOptions::default()).expect("layout").expect("certificate");
        assert_eq!(solution.layouts[0].placements.len(), 3);
    }

    // Independent integer-coordinate oracle. The first remaining placement
    // is either skipped or taken, in which case all conflicting choices
    // disappear. At most 40 possible placements on these tiny sheets.
    fn exhaustive_capacity(sheet: &Sheet2D, demand: &RectDemand2D) -> u64 {
        let gap = u64::from(sheet.kerf);
        let relief = if sheet.edge_kerf_relief { gap } else { 0 };
        let (width, height) = (u64::from(sheet.width), u64::from(sheet.height));
        let (w, h) = (u64::from(demand.width), u64::from(demand.height));
        let mut choices = Vec::new();
        for (dx, dy) in [(w, h), (h, w)] {
            if dx > width || dy > height {
                continue;
            }
            let max_x = (width - 1).min(width + relief - dx);
            let max_y = (height - 1).min(height + relief - dy);
            for x in 0..=max_x {
                for y in 0..=max_y {
                    choices.push((x, y, x + dx, y + dy));
                }
            }
            if !demand.can_rotate || w == h {
                break;
            }
        }
        let compatible: Vec<u64> = choices
            .iter()
            .map(|&(x, y, r, b)| {
                choices.iter().enumerate().fold(0, |mask, (index, &(xx, yy, rr, bb))| {
                    if r + gap <= xx || rr + gap <= x || b + gap <= yy || bb + gap <= y {
                        mask | (1 << index)
                    } else {
                        mask
                    }
                })
            })
            .collect();
        fn visit(mut choices: u64, compatible: &[u64], count: u64, best: &mut u64) {
            *best = (*best).max(count);
            while count + u64::from(choices.count_ones()) > *best {
                let index = choices.trailing_zeros() as usize;
                choices &= choices - 1;
                visit(choices & compatible[index], compatible, count + 1, best);
            }
        }
        let mut best = 0;
        visit((1 << choices.len()) - 1, &compatible, 0, &mut best);
        best
    }

    #[test]
    fn tiny_capacity_bounds_cover_rotations_gaps_and_relief() {
        for (width, height) in [(3, 3), (4, 3), (3, 4), (4, 4)] {
            for w in 1..=width {
                for h in 1..=height {
                    for (kerf, relief) in [(0, false), (1, false), (1, true)] {
                        for rotate in [false, true] {
                            let mut problem = repeated(width, height, w, h, 1);
                            problem.sheets[0].kerf = kerf;
                            problem.sheets[0].edge_kerf_relief = relief;
                            problem.demands[0].can_rotate = rotate;
                            let sheet = &problem.sheets[0];
                            let demand = &problem.demands[0];
                            let (bands, upper) = plan(sheet, demand).expect("fit");
                            let best = exhaustive_capacity(sheet, demand);
                            assert!(bands.capacity() <= best && best <= upper, "{problem:?}");
                            problem.demands[0].quantity = bands.capacity() as usize;
                            let (solution, _) = candidate(&problem, &TwoDOptions::default())
                                .expect("layout")
                                .expect("one sheet");
                            validate_solution(&problem, &solution).expect("valid bands");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn repeated_stock_candidate_declines_parts_that_fit_neither_orientation() {
        let p = repeated(5, 7, 8, 3, 2);
        assert!(candidate(&p, &TwoDOptions::default()).expect("unsupported geometry").is_none());
    }
}
