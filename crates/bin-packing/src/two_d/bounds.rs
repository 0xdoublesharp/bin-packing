//! Conservative lower bounds on the sheets needed to place every demanded part.
//!
//! The single-stock geometric bounds use original integer implementations of
//! conservative scales. PackingSolver's description of dual feasible functions
//! is a useful reference: <https://fontanf.github.io/packingsolver/internals/rectangle/dual_feasible_functions.html>.

use super::{ItemInstance2D, TwoDProblem, model::effective_bounds};
use crate::Result;

mod lift;
mod loads;
mod pricing;

/// Return a lower bound on the number of sheets needed to place every part.
///
/// The area bound divides total part area by the largest effective sheet area,
/// ignoring stock limits and blade gaps. With one stock type and no edge relief,
/// the geometric bound also pads parts and the sheet by the kerf on each axis.
/// It combines floor, threshold and Fekete-Schepers scales, including thresholds
/// sampled from the demand dimensions. Each scale pair uses the smallest
/// transformed area among each part's fitting orientations, so mixed rotations
/// remain valid. Neither bound guarantees that enough stock is available.
///
/// Quantities stay compressed. For D demand rows and at most 47 scales per
/// axis, the geometric calculation takes O(D log D + D × Sx × Sy) time and
/// O(D) space, including the sorted breakpoints and fitting orientations.
///
/// # Errors
/// Returns public problem validation or individual-fit errors.
pub fn lower_bound_2d(problem: &TwoDProblem) -> Result<usize> {
    problem.validate()?;
    problem.ensure_feasible_demands()?;
    let total_area: u128 = problem
        .demands
        .iter()
        .map(|demand| {
            u128::from(demand.width) * u128::from(demand.height) * demand.quantity as u128
        })
        .sum();
    let capacity = problem.sheets.iter().fold(1u128, |largest, sheet| {
        let (width, height) = effective_bounds(sheet);
        largest.max(u128::from(width) * u128::from(height))
    });
    // Validation bounds total quantity by u32::MAX. An individually fitting
    // item occupies at most the largest sheet, so this quotient fits usize on
    // both native and wasm32 targets. u128 covers the full weighted area.
    let area_bound = total_area.div_ceil(capacity) as usize;
    if problem.sheets.len() != 1 || problem.sheets[0].edge_kerf_relief {
        return Ok(area_bound);
    }
    Ok(area_bound.max(geometric_bound(problem, false).lower))
}

// Checked against dev and release MIR (RustProduction.exceeds_sheet_count_refines).
fn exceeds_sheet_count(load: u128, best: u128, capacity: u128) -> bool {
    best * capacity < load
}

// Compare the full cross-products as (high, low). Large padded sheets
// can exceed u128 here, even when both loads and both capacities fit.
fn denser(load: u128, capacity: u128, best_load: u128, best_capacity: u128) -> bool {
    let (lo, hi) = load.carrying_mul(best_capacity, 0);
    let (best_lo, best_hi) = best_load.carrying_mul(capacity, 0);
    (hi, lo) > (best_hi, best_lo)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AxisScale {
    Identity,
    Floor(u32),
    Threshold(u32),
    /// Fekete-Schepers `u^(k)` conservative scale (`k >= 1`), scaled to integer units
    /// with capacity `k * C` (formally proved in `proofs/Bounds.lean::fs_preserves_chain`).
    FeketeSchepers(u32),
}

impl AxisScale {
    fn apply(self, length: u32, capacity: u32) -> u64 {
        match self {
            Self::Identity => u64::from(length),
            Self::Floor(divisor) => u64::from(scale_floor(length, divisor)),
            Self::Threshold(threshold) => u64::from(scale_threshold(length, threshold, capacity)),
            Self::FeketeSchepers(k) => scale_fs(length, k, capacity),
        }
    }
}

fn scale_floor(length: u32, divisor: u32) -> u32 {
    length / divisor
}

fn scale_threshold(length: u32, threshold: u32, capacity: u32) -> u32 {
    if length < threshold {
        0
    } else if length > capacity - threshold {
        capacity
    } else {
        length
    }
}

/// Fekete-Schepers conservative scale `u^(k)` in exact `u64` arithmetic.
///
/// For `k >= 1`, `C > 0`, `x <= C`:
/// - if `(k + 1) * x % C == 0` -> `k * x`
/// - else -> `C * ((k + 1) * x / C)`
///
/// Satisfies `scale_fs(C, k, C) == k * C` and preserves every feasible 1D chain.
fn scale_fs(length: u32, k: u32, capacity: u32) -> u64 {
    let x = u64::from(length);
    let c = u64::from(capacity);
    let ku = u64::from(k);
    let prod = (ku + 1).saturating_mul(x);
    if prod % c == 0 { ku.saturating_mul(x) } else { c.saturating_mul(prod / c) }
}

// At most 17 scales regardless of dimensions or quantity. Floor scales satisfy
// sum(floor(x/q)) <= floor(C/q) whenever sum(x) <= C. Threshold scale f0 is
// identity except x<k becomes 0 and x>C-k becomes C, for 1<=k<=C/2. If a long
// interval exists, all other intervals total less than k and map to 0;
// otherwise no interval is enlarged. Thus both preserve all feasible chains.
fn axis_scales(capacity: u32) -> Vec<AxisScale> {
    let mut scales = vec![AxisScale::Identity];
    for slots in 1..=8 {
        let divisor = capacity / (slots + 1) + 1;
        let floor = AxisScale::Floor(divisor);
        if divisor > 1 && !scales.contains(&floor) {
            scales.push(floor);
        }
        let threshold = capacity / (slots + 1);
        let scale = AxisScale::Threshold(threshold);
        if threshold > 0 && !scales.contains(&scale) {
            scales.push(scale);
        }
    }
    scales
}

/// Enriched conservative scales for 2D bounds and DFF-shadow guidance:
/// combines the baseline `axis_scales` with Fekete-Schepers `u^(1..=6)` and up to
/// 24 exact item-dimension threshold breakpoints in `[1, capacity / 2]`.
fn enhanced_axis_scales(capacity: u32, item_dims: &[u32]) -> Vec<AxisScale> {
    let mut scales = axis_scales(capacity);
    for k in 1..=6 {
        scales.push(AxisScale::FeketeSchepers(k));
    }
    let half = capacity / 2;
    let mut breakpoints: Vec<u32> = Vec::with_capacity(item_dims.len().min(64) * 2);
    for &d in item_dims {
        if d >= 1 && d <= half {
            breakpoints.push(d);
        } else if d > half && d < capacity {
            let t = capacity - d + 1;
            if t <= half {
                breakpoints.push(t);
            }
        }
    }
    breakpoints.sort_unstable();
    breakpoints.dedup();
    // Sampling caps the number of scale pairs after sorting the breakpoints.
    const MAX_BREAKPOINTS: usize = 24;
    if breakpoints.len() > MAX_BREAKPOINTS {
        let step = breakpoints.len();
        let mut sampled = Vec::with_capacity(MAX_BREAKPOINTS);
        for i in 0..MAX_BREAKPOINTS {
            sampled.push(breakpoints[i * step / MAX_BREAKPOINTS]);
        }
        breakpoints = sampled;
    }
    for t in breakpoints {
        let scale = AxisScale::Threshold(t);
        if !scales.contains(&scale) {
            scales.push(scale);
        }
    }
    scales
}

struct DemandOrientations {
    dimensions: [(u32, u32); 2],
    count: usize,
    quantity: usize,
}

// Applying a chain-preserving scale on each axis preserves any feasible packing
// (including kerf-padded coordinates `(w + k, h + k)` inside `(W + k, H + k)` when
// edge kerf relief is off): compact each axis along the separating-interval
// precedence graph, whose paths still fit in the transformed capacity.
fn geometric_bound(problem: &TwoDProblem, with_guide: bool) -> RefinementGuide {
    let count_only = |lower| RefinementGuide {
        lower,
        weights: Vec::new(),
        pair: (AxisScale::Identity, AxisScale::Identity),
    };
    let sheet = &problem.sheets[0];
    let k = sheet.kerf;
    let Some((cap_w, cap_h)) = sheet.width.checked_add(k).zip(sheet.height.checked_add(k)) else {
        return count_only(0);
    };
    let mut x_dims = Vec::with_capacity(problem.demands.len() * 2);
    let mut y_dims = Vec::with_capacity(problem.demands.len() * 2);
    let demands: Vec<_> = problem
        .demands
        .iter()
        .map(|demand| {
            let item = ItemInstance2D {
                name: String::new(),
                width: demand.width,
                height: demand.height,
                can_rotate: demand.can_rotate,
                fixed_rotation: None,
            };
            let mut orientations =
                DemandOrientations { dimensions: [(0, 0); 2], count: 0, quantity: demand.quantity };
            for (width, height, _) in item.orientations_on(sheet) {
                let pw = width + k;
                let ph = height + k;
                orientations.dimensions[orientations.count] = (pw, ph);
                orientations.count += 1;
                x_dims.push(pw);
                y_dims.push(ph);
            }
            debug_assert!(orientations.count > 0);
            orientations
        })
        .collect();
    let x_scales = enhanced_axis_scales(cap_w, &x_dims);
    let y_scales = enhanced_axis_scales(cap_h, &y_dims);
    // All generated scales have positive capacity. Identity and threshold
    // preserve C, floor divisors are at most C, and FS gives k*C for k >= 1.
    let x_caps: Vec<u64> = x_scales.iter().map(|s| s.apply(cap_w, cap_w)).collect();
    let y_caps: Vec<u64> = y_scales.iter().map(|s| s.apply(cap_h, cap_h)).collect();

    let loads = loads::table(&demands, (cap_w, &x_scales), (cap_h, &y_scales));
    let pairs = x_caps.iter().enumerate().flat_map(|(xi, &cx)| {
        y_caps.iter().enumerate().map(move |(yi, &cy)| ((xi, yi), u128::from(cx) * u128::from(cy)))
    });
    let cells = pairs.zip(loads);
    if !with_guide {
        // Bounds.sheet_count_scan: only a load above best * capacity can raise
        // the count. Each copy fits, so best <= u32::MAX. Capacity is at
        // most 36 * u32::MAX², keeping the product within u128.
        let mut best = 0;
        for ((_, capacity), load) in cells {
            if exceeds_sheet_count(load, best, capacity) {
                best = load.div_ceil(capacity);
            }
        }
        return count_only(best as usize);
    }

    // The densest scale pair also maximizes the ceiling of the density
    // (Bounds.density_ceiling). Divide only once and keep the first tie.
    let mut best_load = 0;
    let mut best_capacity = 1;
    let mut best_pair = (0usize, 0usize);
    for ((pair, capacity), load) in cells {
        if denser(load, capacity, best_load, best_capacity) {
            best_load = load;
            best_capacity = capacity;
            best_pair = pair;
        }
    }
    let best_lb = best_load.div_ceil(best_capacity) as usize;
    let (bxi, byi) = best_pair;
    let sx = x_scales[bxi];
    let sy = y_scales[byi];
    // Normalize winning DFF shadow weights into u64 for item prioritization.
    let weights: Vec<u64> = demands
        .iter()
        .map(|d| {
            d.dimensions[..d.count]
                .iter()
                .map(|&(w, h)| u128::from(sx.apply(w, cap_w)) * u128::from(sy.apply(h, cap_h)))
                .min()
                .unwrap_or(0)
                .min(u128::from(u64::MAX)) as u64
        })
        .collect();
    RefinementGuide { lower: best_lb, weights, pair: (sx, sy) }
}

/// Cached scales for a validated, single-stock problem without edge relief.
/// The identity pair includes the padded area bound.
pub(super) struct RefinementGuide {
    pub(super) lower: usize,
    weights: Vec<u64>,
    pair: (AxisScale, AxisScale),
}

impl RefinementGuide {
    pub(super) fn new(problem: &TwoDProblem) -> Self {
        debug_assert!(matches!(problem.sheets.as_slice(), [s] if !s.edge_kerf_relief));
        geometric_bound(problem, true)
    }

    /// Share the unlifted lower bound and dual weights with the first start.
    pub(super) fn base_guide(&self) -> (usize, Vec<u64>) {
        (self.lower, self.weights.clone())
    }

    /// Retain the search weights. Lifted weights depend on individual copies
    /// and cannot in general be represented by one weight per demand.
    pub(super) fn strengthen(self, problem: &TwoDProblem, incumbent: usize) -> (usize, Vec<u64>) {
        (lift::strengthen(problem, incumbent, self.lower, self.pair), self.weights)
    }
}

/// Compute the strongest single-stock DFF lower bound together with per-demand
/// dual shadow weights `v*(i) = f_x*(w_i) * f_y*(h_i)` for bottleneck-first packing.
/// Skip the weights if the padded area exceeds available stock or already
/// certifies a complete seed (Bounds.defer_sheet_prices).
pub(super) fn best_dff_guide(
    problem: &TwoDProblem,
    complete: Option<usize>,
) -> Option<(usize, Vec<u64>)> {
    if problem.sheets.len() != 1 || problem.sheets[0].edge_kerf_relief {
        return None;
    }
    let sheet = &problem.sheets[0];
    let k = sheet.kerf;
    let cap_w = u128::from(sheet.width) + u128::from(k);
    let cap_h = u128::from(sheet.height) + u128::from(k);
    let area_total: u128 = problem
        .demands
        .iter()
        .map(|d| {
            (u128::from(d.width) + u128::from(k))
                * (u128::from(d.height) + u128::from(k))
                * d.quantity as u128
        })
        .sum();
    let area_lb = area_total.div_ceil(cap_w * cap_h) as usize;
    // Layer construction in 3D often requests just one sheet from an
    // oversized pool of parts. Prices only guide complete-layout searches.
    if sheet.quantity.is_some_and(|limit| limit < area_lb)
        || complete.is_some_and(|count| count <= area_lb)
    {
        return Some((area_lb, Vec::new()));
    }
    let guide = RefinementGuide::new(problem);
    Some((area_lb.max(guide.lower), guide.weights))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D};

    fn problem(width: u32, height: u32, shapes: &[(u32, u32, bool)]) -> TwoDProblem {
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
            demands: shapes
                .iter()
                .enumerate()
                .map(|(index, &(width, height, can_rotate))| RectDemand2D {
                    name: index.to_string(),
                    width,
                    height,
                    quantity: 1,
                    can_rotate,
                })
                .collect(),
        }
    }

    // Independent unit-cell oracle. Each recursive step enumerates every
    // integer position, allowed rotation and bin assignment for the next item.
    // Integer sizes admit integer compaction of a feasible rectangular packing.
    fn brute_force_count(width: u32, height: u32, shapes: &[(u32, u32, bool)]) -> usize {
        fn visit(
            width: u32,
            height: u32,
            shapes: &[(u32, u32, bool)],
            occupied: &mut [u32],
        ) -> bool {
            let Some((&(item_width, item_height, rotate), rest)) = shapes.split_first() else {
                return true;
            };
            let orientations = [(item_width, item_height), (item_height, item_width)];
            let snapshots: Vec<_> = occupied.iter().copied().enumerate().collect();
            for (index, old) in snapshots {
                for &(w, h) in &orientations[..if rotate { 2 } else { 1 }] {
                    if w > width || h > height {
                        continue;
                    }
                    for x in 0..=width - w {
                        for y in 0..=height - h {
                            let mut mask = 0u32;
                            for dx in 0..w {
                                for dy in 0..h {
                                    let cell =
                                        u64::from(x + dx) + u64::from(width) * u64::from(y + dy);
                                    mask |= 1 << cell;
                                }
                            }
                            if old & mask == 0 {
                                occupied[index] = old | mask;
                                if visit(width, height, rest, occupied) {
                                    return true;
                                }
                                occupied[index] = old;
                            }
                        }
                    }
                }
                if old == 0 {
                    break;
                }
            }
            false
        }

        (1..=shapes.len())
            .find(|&count| visit(width, height, shapes, &mut vec![0; count]))
            .expect("one bin per individually fitting item is feasible")
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "edge_kerf_relief")]
    fn refinement_guide_requires_an_unrelieved_sheet() {
        let mut p = problem(10, 8, &[(6, 4, true)]);
        p.sheets[0].edge_kerf_relief = true;
        RefinementGuide::new(&p);
    }

    #[test]
    fn geometric_bound_improves_naive_area_bound() {
        let shapes = [(6, 4, false), (4, 6, false), (4, 3, false)];
        let mut input = problem(10, 6, &shapes);
        for demand in &mut input.demands {
            demand.quantity = 2;
        }
        assert_eq!(lower_bound_2d(&input).expect("valid input"), 3);
    }

    #[test]
    fn count_matches_priced_bound_with_kerf_and_mixed_rotations() {
        let mut input = problem(17, 11, &[(8, 5, true), (4, 14, true), (7, 6, false)]);
        for kerf in 0..=5 {
            input.sheets[0].kerf = kerf;
            for copies in [1, 9, u32::MAX as usize - 2] {
                input.demands[0].quantity = copies;
                let guide = RefinementGuide::new(&input);
                assert_eq!(lower_bound_2d(&input).expect("fitting orientations"), guide.lower);
                assert_eq!(guide.weights.len(), input.demands.len());
            }
        }
    }

    #[test]
    fn only_the_guide_breaks_count_ties_by_density() {
        let input = problem(4, 4, &[(3, 3, false)]);
        let count = geometric_bound(&input, false);
        let guide = RefinementGuide::new(&input);
        assert_eq!(count.lower, guide.lower);
        assert!(count.weights.is_empty());
        // The identity pair already gives one sheet. The first pair to
        // reach full density wins over all subsequent equally dense pairs.
        assert_eq!(guide.pair, (AxisScale::Floor(3), AxisScale::Floor(3)));
        assert_eq!(guide.weights, [1]);
    }

    #[test]
    fn guide_density_keeps_low_bits_even_when_cross_products_overflow() {
        let cap = 36 * u128::from(u32::MAX).pow(2);
        let load = cap * 3 - 1;
        assert!(load.checked_mul(cap).is_none());
        assert!(denser(load + 1, cap, load, cap));
        assert!(!denser(load, cap, load + 1, cap));
        assert!(!denser(2 * load, 2 * cap, load, cap));
        assert!(denser(load, cap - 1, load, cap));
    }

    #[test]
    fn scale_sampling_uses_distinct_breakpoints_in_dimension_order() {
        let mut dims: Vec<_> = (1..=48).rev().collect();
        // Endpoints add no breakpoint. A long dimension of 190 produces
        // the same threshold as 3 at C=192.
        dims.extend([0, 3, 190, 192]);
        let scales = enhanced_axis_scales(192, &dims);
        let mut expected = axis_scales(192);
        expected.extend((1..=6).map(AxisScale::FeketeSchepers));
        for threshold in (1..=48).step_by(2).map(AxisScale::Threshold) {
            if !expected.contains(&threshold) {
                expected.push(threshold);
            }
        }
        assert_eq!(scales, expected);
    }

    #[test]
    fn unrepresentable_padded_axes_disable_the_geometric_guide() {
        for (width, height) in [(u32::MAX, 8), (8, u32::MAX)] {
            let mut p = problem(width, height, &[(4, 4, false)]);
            p.sheets[0].kerf = 1;
            // The public limits reject this stock. The internal guide
            // must also avoid wrapping a padded dimension into a price.
            assert!(p.validate().is_err());
            assert_eq!(geometric_bound(&p, false).lower, 0);
            assert_eq!(best_dff_guide(&p, None), Some((1, Vec::new())));
        }
    }

    #[test]
    fn generated_scales_always_have_positive_capacity() {
        for c in (1..=64).chain([1 << 30, (1 << 30) + (1 << 29) - 1]) {
            for s in enhanced_axis_scales(c, &[1, c.div_ceil(2), c]) {
                assert_ne!(s.apply(c, c), 0, "{s:?} on {c}");
            }
        }
    }

    #[test]
    fn scales_preserve_all_tiny_feasible_interval_chains() {
        fn check(capacity: u32, remaining: u32, chain: &mut Vec<u32>) {
            for scale in axis_scales(capacity) {
                let load: u64 = chain.iter().map(|&length| scale.apply(length, capacity)).sum();
                assert!(load <= scale.apply(capacity, capacity), "{capacity}: {scale:?} {chain:?}");
            }
            for scale in enhanced_axis_scales(capacity, chain) {
                let load: u64 = chain.iter().map(|&length| scale.apply(length, capacity)).sum();
                assert!(load <= scale.apply(capacity, capacity), "{capacity}: {scale:?} {chain:?}");
            }
            for length in 1..=remaining {
                chain.push(length);
                check(capacity, remaining - length, chain);
                assert_eq!(chain.pop(), Some(length));
            }
        }

        for capacity in 1..=10 {
            assert!(axis_scales(capacity).len() <= 17);
            check(capacity, capacity, &mut Vec::new());
        }
    }

    #[test]
    fn axis_pricing_finds_a_minimum_missed_by_area_and_ordinary_scales() {
        // The first three parts are pairwise too wide to sit side by side.
        // They need nine rows in total, even though all four cover only 57 cells.
        let parts = [(8, 3, false), (7, 4, false), (2, 2, false), (1, 1, false)];
        let input = problem(8, 8, &parts);
        let guide = RefinementGuide::new(&input);
        assert_eq!(guide.lower, 1);
        assert_eq!(pricing::improve((&[8, 7, 2, 1], 8), (&[3, 4, 2, 1], 8), 1), 2);
        assert_eq!(guide.strengthen(&input, 2).0, 2);
    }

    #[test]
    fn projected_prices_prove_the_scaled_kerfed_minimum() {
        let parts = [(799, 299, false), (699, 399, false), (199, 199, false), (99, 99, false)];
        let mut input = problem(799, 799, &parts);
        input.sheets[0].kerf = 1;
        let scales = (AxisScale::Identity, AxisScale::Identity);
        assert_eq!(lift::strengthen(&input, 2, 1, scales), 2);
        input.demands[0].can_rotate = true;
        assert_eq!(lift::strengthen(&input, 2, 1, scales), 1);
    }

    #[test]
    fn only_a_complete_seed_at_the_area_bound_can_omit_prices() {
        let input = problem(10, 10, &[(5, 10, false), (5, 10, false)]);
        let full = best_dff_guide(&input, None).expect("guide");
        assert_eq!(full.1.len(), 2);
        assert_eq!(best_dff_guide(&input, Some(2)), Some(full));
        assert_eq!(best_dff_guide(&input, Some(1)), Some((1, Vec::new())));
    }

    #[test]
    fn insufficient_inventory_needs_no_prices_but_still_has_a_count_bound() {
        let mut input = problem(10, 10, &[(5, 10, false), (5, 10, false)]);
        input.sheets[0].quantity = Some(1);
        assert_eq!(best_dff_guide(&input, None).expect("guide").1.len(), 2);
        input.sheets[0].kerf = 1;
        assert_eq!(best_dff_guide(&input, None), Some((2, Vec::new())));
        assert_eq!(lower_bound_2d(&input).expect("public bound"), 2);
    }

    #[test]
    fn all_tiny_triples_stay_below_independent_optimum() {
        for (width, height) in [(3, 3), (4, 2), (2, 3)] {
            let shapes: Vec<_> = (1..=width.max(height))
                .flat_map(|w| {
                    (1..=width.max(height)).flat_map(move |h| {
                        [false, true]
                            .into_iter()
                            .filter(move |&rotate| {
                                (w <= width && h <= height) || (rotate && h <= width && w <= height)
                            })
                            .map(move |rotate| (w, h, rotate))
                    })
                })
                .collect();
            for (i, &a) in shapes.iter().enumerate() {
                for (j, &b) in shapes.iter().enumerate().skip(i) {
                    for &c in shapes.iter().skip(j) {
                        let parts = [a, b, c];
                        let input = problem(width, height, &parts);
                        let base = lower_bound_2d(&input).expect("individually fitting parts");
                        let guide = RefinementGuide::new(&input);
                        assert_eq!(base, guide.lower);
                        let (bound, _) = guide.strengthen(&input, 3);
                        assert!(bound >= base);
                        assert!(
                            bound <= brute_force_count(width, height, &parts),
                            "{width}x{height} {parts:?}: {bound}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn rotated_fit_is_used_even_when_declared_orientation_does_not_fit() {
        let input = problem(2, 5, &[(5, 2, true)]);
        assert_eq!(lower_bound_2d(&input).expect("rotated fit"), 1);
    }

    #[test]
    fn mixed_stock_and_exhausted_inventory_remain_relaxations() {
        let mut input = problem(3, 3, &[(2, 2, false), (2, 2, false)]);
        input.sheets[0].quantity = Some(0);
        assert_eq!(lower_bound_2d(&input).expect("inventory is relaxed"), 2);
        let mut larger = input.sheets[0].clone();
        larger.name = "larger".into();
        larger.width = 4;
        larger.height = 4;
        input.sheets.push(larger);
        assert_eq!(lower_bound_2d(&input).expect("mixed stock area bound"), 1);
    }

    #[test]
    fn aggregate_area_stays_wide_at_maximum_dimensions_and_quantity() {
        let mut input = problem(1 << 30, 1 << 30, &[(1 << 30, 1 << 30, false)]);
        input.demands[0].quantity = u32::MAX as usize;
        for kerf in [0, (1 << 29) - 1] {
            input.sheets[0].kerf = kerf;
            let bound = lower_bound_2d(&input).expect("wide aggregate");
            assert_eq!(bound, u32::MAX as usize);
            assert_eq!(bound, RefinementGuide::new(&input).lower);
        }
    }

    #[test]
    fn invalid_and_individually_infeasible_inputs_fail_at_boundary() {
        let mut input = problem(2, 2, &[(1, 1, false)]);
        input.demands[0].quantity = 0;
        assert!(matches!(lower_bound_2d(&input), Err(crate::BinPackingError::InvalidInput(_))));
        input.demands.clear();
        assert!(matches!(lower_bound_2d(&input), Err(crate::BinPackingError::InvalidInput(_))));
        input.demands.push(RectDemand2D {
            name: "too large".into(),
            width: 3,
            height: 3,
            quantity: 1,
            can_rotate: false,
        });
        assert!(matches!(lower_bound_2d(&input), Err(crate::BinPackingError::Infeasible2D { .. })));
    }

    #[test]
    fn edge_relief_uses_effective_area_instead_of_unsupported_physical_area() {
        let mut input = problem(10, 10, &[(4, 4, false)]);
        input.sheets[0].kerf = 2;
        input.sheets[0].edge_kerf_relief = true;
        input.demands[0].quantity = 9;
        assert_eq!(lower_bound_2d(&input).expect("relaxed effective bounds"), 1);
    }
}
