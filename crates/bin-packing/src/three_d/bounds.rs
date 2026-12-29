//! Single-stock lower bounds from forced separation with rotations and
//! integer conservative scales for fixed orientations.
//!
//! For an axis of length C and integer q >= 1, replace each item length x
//! by floor(x/q), and the bin length by floor(C/q). Any disjoint interval
//! chain still fits, since sum(floor(x/q)) <= floor(sum(x)/q). Compact each
//! axis along its original interval precedence graph using longest paths.
//! Each path fits the transformed axis, and every pair of boxes retains
//! at least one separating axis. The transformed boxes therefore still
//! pack. Their total transformed volume divided by transformed bin volume
//! is a valid lower bound. Zero transformed lengths contribute zero.
//!
//! We combine the identity scale with eight threshold scales per axis.
//! The threshold q = floor(C/(k+1)) + 1 detects k-slot restrictions, such
//! as 40-cubes in a 100-cube having at most 2 slots on each axis. This is a
//! bounded family, not the strongest possible conservative-scale bound.

use super::model::{Bin3D, BoxDemand3D, ThreeDProblem};

/// One bit per *shape*, not per physical copy. The linear bounds apply to
/// every order, even if the optional graph would need multiple words per row.
const WORD: usize = u64::BITS as usize;

#[derive(Clone, Copy, Default)]
struct Shape {
    size: [u32; 3],
    quantity: u32,
    // Axes along which two copies might separate.
    self_axes: u8,
}

fn separating_axes(a: [u32; 3], b: [u32; 3], cap: [u32; 3]) -> u8 {
    (0..3).fold(0, |mask, k| mask | (u8::from(a[k] + b[k] <= cap[k]) << k))
}

/// All sizes are coordinate-wise minima over the fitting rotations. They
/// may come from different rotations. If they already force separation,
/// so do the physical extents (Bounds.forced_axis_of_minima).
fn minimum_shape(bin: &Bin3D, d: &BoxDemand3D, cap: [u32; 3]) -> Option<Shape> {
    let mut choices = super::conditional::fitting(bin, d);
    let mut size = choices.next()?;
    for other in choices {
        for k in 0..3 {
            size[k] = size[k].min(other[k]);
        }
    }
    Some(Shape { size, quantity: d.quantity as u32, self_axes: separating_axes(size, size, cap) })
}

/// Strengthen an existing lower bound, skipping the graph when it could
/// only prove a count already reached by a cheaper bound.
pub(super) fn separation_lower(problem: &ThreeDProblem, lower: u64) -> u64 {
    let [bin] = problem.bins.as_slice() else { return lower };
    let cap = [bin.width, bin.height, bin.depth];
    let mut rows = [Shape::default(); WORD];
    let mut largest = [0; 3];
    let mut isolated = 0u64;
    let mut projected = [0u64; 3];

    for (i, d) in problem.demands.iter().enumerate() {
        let Some(row) = minimum_shape(bin, d, cap) else { return lower };
        let Shape { size, quantity, self_axes } = row;
        if lower < 3 {
            if problem.demands.len() <= WORD {
                rows[i] = row;
            } else {
                for k in 0..3 {
                    largest[k] = largest[k].max(size[k]);
                }
            }
        }
        // Every copy larger than half on all axes needs its own bin.
        // If two axes exceed half, those copies must occupy disjoint
        // intervals on the third axis in each bin. Sum their minimum
        // lengths there, including all copies, without expanding orders.
        // See Bounds.incompatible_of_self, Bounds.forced_axis_of_self
        // and Bounds.separation_sum_fits for the u64 accumulation limit.
        if self_axes == 0 {
            isolated += u64::from(quantity);
        }
        for (k, sum) in projected.iter_mut().enumerate() {
            if self_axes & !(1 << k) == 0 {
                *sum += u64::from(size[k]) * u64::from(quantity);
            }
        }
    }

    // Bounds.incompatible_count, Bounds.forced_axis_count and
    // Bounds.separation_copies. Skip divisions for trivial bounds.
    let mut bound = if isolated > 1 { isolated.max(lower) } else { lower };
    for (sum, side) in projected.into_iter().zip(cap) {
        if sum > u64::from(side) {
            bound = bound.max(sum.div_ceil(u64::from(side)));
        }
    }
    if bound >= 3 {
        return bound;
    }
    if problem.demands.len() <= WORD {
        return embedded_triples(&rows[..problem.demands.len()], cap, bound);
    }

    // A row that can separate from even the largest possible partner on
    // two axes cannot be in a conflict or forced-axis triangle. If just
    // one axis remains, the two largest partners must overload it.
    // Only merge equal minima after this filter. The work and storage
    // per input row stay bounded, independent of the physical copy count.
    let relevant = |size: [u32; 3]| {
        let axes = separating_axes(size, largest, cap);
        if axes == 0 {
            return true;
        }
        let k = axes.trailing_zeros() as usize;
        bound < 2 && axes.is_power_of_two() && size[k] + 2 * largest[k] > cap[k]
    };
    if !relevant(largest) {
        return bound;
    }
    let mut n = 0;
    // The first pass already checked that each row has a fitting orientation.
    for row in problem.demands.iter().filter_map(|d| minimum_shape(bin, d, cap)) {
        if !relevant(row.size) {
            continue;
        }
        if let Some(existing) = rows[..n].iter_mut().find(|r| r.size == row.size) {
            existing.quantity += row.quantity;
        } else if n < WORD {
            rows[n] = row;
            n += 1;
        } else {
            return bound;
        }
    }
    embedded_triples(&rows[..n], cap, bound)
}

/// Each graph edge denotes either an incompatible pair or one whose
/// separation is forced onto a single axis. Intersecting earlier neighbors
/// finds every triangle exactly once, independent of row order. No graph
/// or failed search is ever used to infer that a packing is feasible.
fn embedded_triples(rows: &[Shape], cap: [u32; 3], mut bound: u64) -> u64 {
    let mut conflicts = [0u64; WORD];
    let mut forced = [[0u64; 3]; WORD];
    for (i, a) in rows.iter().enumerate() {
        for (j, b) in rows[..i].iter().enumerate() {
            let axes = separating_axes(a.size, b.size, cap);
            if axes == 0 {
                if conflicts[i] & conflicts[j] != 0
                    || (a.self_axes == 0 && a.quantity >= 2)
                    || (b.self_axes == 0 && b.quantity >= 2)
                {
                    return 3;
                }
                conflicts[i] |= 1 << j;
                bound = 2;
            } else if bound < 2 && axes.is_power_of_two() {
                let k = axes.trailing_zeros() as usize;
                let total = a.size[k] + b.size[k];
                // The third copy can come from either endpoint's row.
                let repeated = |r: &Shape| {
                    r.quantity >= 2 && r.self_axes == axes && total + r.size[k] > cap[k]
                };
                if repeated(a) || repeated(b) {
                    bound = 2;
                    continue;
                }
                let mut common = forced[i][k] & forced[j][k];
                while common != 0 {
                    let third = common.trailing_zeros() as usize;
                    if total + rows[third].size[k] > cap[k] {
                        bound = 2;
                        break;
                    }
                    common &= common - 1;
                }
                forced[i][k] |= 1 << j;
            }
        }
    }
    bound
}

/// Maximum of the conditional bound and at most 9^3 floor-scale bounds.
/// O(9^3 * demand types)
/// work, independent of demand quantity. Caller must have checked the exact
/// backend's single-stock, uncapped, XYZ-only orientation restrictions.
pub(super) fn geometric_lower_bound(problem: &ThreeDProblem) -> u64 {
    floor_bound(problem).max(super::conditional::lower_bound(problem))
}

pub(super) fn floor_bound(problem: &ThreeDProblem) -> u64 {
    debug_assert_eq!(problem.bins.len(), 1);
    debug_assert!(problem.bins[0].quantity.is_none());
    debug_assert!(
        problem.demands.iter().all(|d| d.allowed_rotations == super::model::RotationMask3D::XYZ)
    );
    let bin = &problem.bins[0];
    let mut best = 0;
    let y_scales = axis_scales(bin.height);
    let z_scales = axis_scales(bin.depth);
    for x_scale in axis_scales(bin.width) {
        for &y_scale in &y_scales {
            for &z_scale in &z_scales {
                let capacity = u128::from(bin.width / x_scale)
                    * u128::from(bin.height / y_scale)
                    * u128::from(bin.depth / z_scale);
                let load: u128 = problem
                    .demands
                    .iter()
                    .map(|item| {
                        u128::from(item.width / x_scale)
                            * u128::from(item.height / y_scale)
                            * u128::from(item.depth / z_scale)
                            * item.quantity as u128
                    })
                    .sum();
                // Validated quantities sum to at most u32::MAX, so this
                // quotient cannot exceed u32::MAX. u128 also holds the
                // full quantity-weighted volume for maximum dimensions.
                best = best.max(load.div_ceil(capacity) as u64);
            }
        }
    }
    best
}

fn axis_scales(extent: u32) -> Vec<u32> {
    let mut scales = vec![1];
    for slots in 1..=8 {
        let scale = extent / (slots + 1) + 1;
        if !scales.contains(&scale) {
            scales.push(scale);
        }
    }
    scales
}

#[cfg(test)]
use crate::three_d::RotationMask3D;
#[cfg(test)]
#[path = "../../tests/support/box_triples.rs"]
mod box_triples;

#[cfg(test)]
mod tests {
    use super::*;

    use super::box_triples::problem;

    fn separation_bound(problem: &ThreeDProblem) -> u64 {
        separation_lower(problem, 0)
    }

    /// Independent unit-cell occupancy oracle. Enumerates every integer
    /// placement and bin assignment. Integral box sizes admit integral
    /// compaction along each original separating-axis precedence graph.
    fn brute_force_count(shapes: &[(u32, u32, u32)]) -> usize {
        fn visit(shapes: &[(u32, u32, u32)], occupied: &mut [u32]) -> bool {
            let Some((&(w, h, d), rest)) = shapes.split_first() else {
                return true;
            };
            let snapshots: Vec<_> = occupied.iter().copied().enumerate().collect();
            for (index, old) in snapshots {
                for x in 0..=3 - w {
                    for y in 0..=3 - h {
                        for z in 0..=2 - d {
                            let mut mask = 0u32;
                            for dx in 0..w {
                                for dy in 0..h {
                                    for dz in 0..d {
                                        mask |= 1 << ((x + dx) + 3 * (y + dy) + 9 * (z + dz));
                                    }
                                }
                            }
                            if old & mask == 0 {
                                occupied[index] = old | mask;
                                if visit(rest, occupied) {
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
            .find(|&count| visit(shapes, &mut vec![0; count]))
            .expect("one bin per individually fitting item is feasible")
    }

    #[test]
    fn scales_obey_every_small_one_dimensional_partition() {
        fn check_partitions(capacity: u32, remaining: u32, loads: &mut Vec<u32>) {
            for scale in axis_scales(capacity) {
                assert!(loads.iter().map(|x| x / scale).sum::<u32>() <= capacity / scale);
            }
            for next in 1..=remaining {
                loads.push(next);
                check_partitions(capacity, remaining - next, loads);
                assert_eq!(loads.pop(), Some(next));
            }
        }
        for capacity in 1..=12 {
            check_partitions(capacity, capacity, &mut Vec::new());
        }
    }

    #[test]
    fn auto_certifies_the_brute_force_optimum_for_all_tiny_triples() {
        for (instance, input) in box_triples::instances() {
            let optimum = brute_force_count(&instance);
            for bound in [geometric_lower_bound(&input), separation_bound(&input)] {
                assert!(bound <= optimum as u64, "{instance:?}: {bound}");
            }
            let s = crate::three_d::solve_3d(input, Default::default()).expect("tiny triple");
            assert!(s.exact && s.unplaced.is_empty(), "{instance:?}");
            assert_eq!(s.bin_count, optimum, "{instance:?}");
            assert_eq!(s.lower_bound, Some(optimum as f64), "{instance:?}");
        }
    }

    #[test]
    fn a_forced_subset_survives_extra_rows_inventory_and_axis_changes() {
        let mut p = problem(&[(4, 10, 4), (7, 10, 4), (7, 10, 3), (1, 1, 1)]);
        p.bins[0].width = 10;
        p.bins[0].height = 10;
        p.bins[0].depth = 10;
        assert_eq!(super::super::conditional::lower_bound(&p), 1);
        for _ in 0..3 {
            // Neither row position nor the loose filler should affect the proof.
            for _ in 0..4 {
                assert_eq!(separation_bound(&p), 2);
                p.demands.rotate_left(1);
            }
            for stock in [None, Some(2), Some(1)] {
                p.bins[0].quantity = stock;
                let result =
                    crate::three_d::solve_3d(p.clone(), Default::default()).expect("order");
                let complete = stock.is_none_or(|n| n >= 2);
                assert_eq!(result.exact, complete);
                assert_eq!(result.unplaced.is_empty(), complete);
                if complete {
                    assert_eq!(result.bin_count, 2);
                    assert_eq!(result.lower_bound, Some(2.0));
                }
            }
            p.bins[0].quantity = Some(0);
            assert!(matches!(
                crate::three_d::solve_3d(p.clone(), Default::default()),
                Err(crate::BinPackingError::InvalidInput(_))
            ));
            p.bins[0].quantity = None;
            for d in &mut p.demands {
                (d.width, d.height, d.depth) = (d.depth, d.width, d.height);
            }
        }
    }

    #[test]
    fn sparse_graph_keeps_the_linear_bound_when_inapplicable() {
        let unfit = problem(&[(4, 1, 1), (1, 1, 1)]);
        assert_eq!(separation_lower(&unfit, 2), 2);

        // The full-bin item conflicts with all rods, so every row is
        // relevant. The linear bound survives a spill past the graph cap.
        let mut rows: Vec<_> = (1..=65).map(|x| (x, 1, 1)).collect();
        rows.push((100, 100, 100));
        let mut p = problem(&rows);
        p.bins[0].width = 100;
        p.bins[0].height = 100;
        p.bins[0].depth = 100;
        assert_eq!(separation_lower(&p, 1), 1);
        assert_eq!(separation_lower(&p, 2), 2);
        p.demands.pop();
        assert_eq!(separation_lower(&p, 2), 2);
    }

    #[test]
    fn a_repeated_incompatible_endpoint_requires_three_bins_in_either_order() {
        let mut p = problem(&[(6, 6, 6), (5, 5, 5)]);
        p.bins[0].width = 10;
        p.bins[0].height = 10;
        p.bins[0].depth = 10;
        p.demands[0].quantity = 2;
        assert_eq!(separation_lower(&p, 1), 3);
        p.demands.reverse();
        assert_eq!(separation_lower(&p, 1), 3);
    }

    #[test]
    fn sparse_graph_skips_distinct_shapes_that_cannot_participate() {
        let mut rows: Vec<_> = (1..=100).map(|w| (w, 1, 1)).collect();
        rows.extend([(40, 100, 40), (70, 100, 40), (70, 100, 30)]);
        let mut p = problem(&rows);
        p.bins[0].width = 100;
        p.bins[0].height = 100;
        p.bins[0].depth = 100;
        assert_eq!(separation_lower(&p, 1), 2);
        p.demands.reverse();
        assert_eq!(separation_lower(&p, 1), 2);
        p.demands.drain(..3);
        assert_eq!(separation_lower(&p, 1), 1);
    }

    #[test]
    fn projection_loads_are_independent_of_quantity_encoding() {
        let mut many = problem(&[(2, 2, 1), (1, 1, 1)]);
        many.demands[0].quantity = 65;
        assert_eq!(separation_bound(&many), 33);
        assert_eq!(separation_lower(&many, 30), 33);
        let mut singles = vec![(2, 2, 1); 65];
        singles.push((1, 1, 1));
        assert_eq!(separation_bound(&problem(&singles)), 33);
        many.demands[0].quantity = u32::MAX as usize - 1;
        assert_eq!(separation_bound(&many), u64::from(u32::MAX) / 2);
        many.demands[0].depth = 2;
        assert_eq!(separation_bound(&many), u64::from(u32::MAX) - 1);
        many.bins.push(many.bins[0].clone());
        assert_eq!(separation_bound(&many), 0);
    }

    #[test]
    fn repeated_endpoint_can_force_a_triple_across_rotation_choices() {
        // The two copies may swap width and height. Their componentwise
        // minima (7,7,4) force separation from (4,10,3) on depth alone.
        let mut pair = problem(&[(4, 10, 3), (7, 10, 4), (1, 1, 1)]);
        pair.bins[0].width = 10;
        pair.bins[0].height = 10;
        pair.bins[0].depth = 10;
        pair.demands[1].quantity = 2;
        pair.demands[1].allowed_rotations = RotationMask3D::XYZ.union(RotationMask3D::YXZ);
        pair.demands[2].quantity = 100;
        assert_eq!(separation_bound(&pair), 2);
        pair.demands.reverse();
        assert_eq!(separation_bound(&pair), 2);

        let mut filled = vec![(1, 1, 1); 100];
        filled.extend([(7, 10, 4), (4, 10, 3), (7, 10, 4)]);
        let mut split = problem(&filled);
        split.bins = pair.bins;
        assert_eq!(separation_bound(&split), 2);
    }

    #[test]
    fn projected_minima_never_overstate_rotated_four_box_optima() {
        for ([a, b, c], _) in box_triples::instances() {
            let mut p = problem(&[a, b, c, (1, 1, 1)]);
            p.demands[0].allowed_rotations = RotationMask3D::ALL;
            let bound = separation_bound(&p);
            if bound > 1 {
                for rotation in RotationMask3D::ALL.iter() {
                    let (x, y, z) = rotation.apply(a.0, a.1, a.2);
                    if x <= 3 && y <= 3 && z <= 2 {
                        let shapes = [(x, y, z), b, c, (1, 1, 1)];
                        assert!(bound <= brute_force_count(&shapes) as u64, "{shapes:?}: {bound}");
                    }
                }
            }
        }
    }

    #[test]
    fn incompatible_rotatable_copies_can_be_part_of_a_larger_order() {
        let mut input = problem(&[(1, 1, 1), (3, 2, 2), (2, 2, 2)]);
        input.demands[1].allowed_rotations = RotationMask3D::ALL;
        input.demands[1].quantity = 2;
        assert_eq!(separation_bound(&input), 3);
        input.demands[1].quantity = 1;
        assert_eq!(separation_bound(&input), 2);
        input.demands[1].quantity = 16;
        assert_eq!(separation_bound(&input), 17);
    }

    #[test]
    fn a_choice_of_extents_cannot_be_treated_as_a_forced_axis() {
        let mut input = problem(&[(2, 2, 1), (2, 2, 1), (2, 2, 1)]);
        assert_eq!(separation_bound(&input), 2);
        input.demands[2].allowed_rotations = RotationMask3D::ALL;
        assert_eq!(separation_bound(&input), 0);
        let result = crate::three_d::solve_3d(input, Default::default()).expect("rotated");
        assert!(result.exact && result.bin_count == 1);
    }

    #[test]
    fn maximum_quantity_volume_uses_wide_accumulation() {
        let mut input = problem(&[(1, 1, 1)]);
        input.bins[0].width = 32768;
        input.bins[0].height = 32768;
        input.bins[0].depth = 32768;
        input.demands[0].width = 32768;
        input.demands[0].height = 32768;
        input.demands[0].depth = 32768;
        input.demands[0].quantity = u32::MAX as usize;
        assert_eq!(geometric_lower_bound(&input), u64::from(u32::MAX));
    }
}
