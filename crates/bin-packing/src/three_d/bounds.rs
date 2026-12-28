//! Integer conservative-scale bounds for fixed-orientation, single-stock packing.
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

use super::model::ThreeDProblem;

/// Incompatible pairs require distinct bins, and three mutually
/// incompatible copies require three bins. Coordinate-wise minima cover
/// *all* fitting rotations, even when no one rotation realizes all three
/// minima (Bounds.incompatible_of_minima and Bounds.three_box_count).
pub(super) fn separation_bound(problem: &ThreeDProblem) -> u64 {
    const MAX: usize = 16;
    let [bin] = problem.bins.as_slice() else { return 0 };
    if problem.demands.len() > MAX {
        return 0;
    }
    let cap = [bin.width, bin.height, bin.depth];
    let mut sizes = [[0; 3]; MAX];
    let mut n = 0;
    let mut fixed = true;
    for d in &problem.demands {
        if d.quantity > MAX - n {
            return 0;
        }
        let mut choices = super::conditional::fitting(bin, d);
        let Some(mut size) = choices.next() else { return 0 };
        for other in choices {
            fixed &= other == size;
            for i in 0..3 {
                size[i] = size[i].min(other[i]);
            }
        }
        sizes[n..n + d.quantity].fill(size);
        n += d.quantity;
    }
    let mut prior = [0u16; MAX];
    let mut bound = 0;
    let mut axes = 0u8;
    for i in 0..n {
        let mut mask = 0;
        for j in 0..i {
            let pair = (0..3)
                .fold(0u8, |bits, k| bits | (u8::from(sizes[i][k] + sizes[j][k] <= cap[k]) << k));
            if pair == 0 {
                // An earlier common neighbor closes an incompatible triple.
                if prior[j] & mask != 0 {
                    return 3;
                }
                mask |= 1 << j;
                bound = 2;
            }
            axes |= pair;
        }
        prior[i] = mask;
    }
    // If every pair can separate only on the same axis, the three
    // intervals must fit together. Use the actual forced extents here.
    if bound == 0 && n == 3 && fixed && axes.is_power_of_two() {
        let k = axes.trailing_zeros() as usize;
        if sizes[0][k] + sizes[1][k] + sizes[2][k] > cap[k] {
            return 2;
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
use crate::three_d::{Bin3D, BoxDemand3D, RotationMask3D};
#[cfg(test)]
#[path = "../../tests/support/box_triples.rs"]
mod box_triples;

#[cfg(test)]
mod tests {
    use super::*;

    use super::box_triples::problem;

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
    fn incompatible_rotatable_copies_can_be_part_of_a_larger_order() {
        let mut input = problem(&[(1, 1, 1), (3, 2, 2), (2, 2, 2)]);
        input.demands[1].allowed_rotations = RotationMask3D::ALL;
        input.demands[1].quantity = 2;
        assert_eq!(separation_bound(&input), 3);
        input.demands[1].quantity = 1;
        assert_eq!(separation_bound(&input), 2);
        input.demands[1].quantity = 16;
        assert_eq!(separation_bound(&input), 0);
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
