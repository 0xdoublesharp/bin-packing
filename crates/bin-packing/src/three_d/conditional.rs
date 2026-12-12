//! Item-specific volume bounds using a single 128-bit set per axis.
//!
//! Round an edge down in units q = ceil(C/127). Every feasible chain of
//! edges still sums to at most c = floor(C/q). If a chain contains a,
//! its other lengths sum to at most prev(c-a), the largest attainable
//! residual. Thus U(a) = a + prev(c-a) bounds *that chain's* length L.
//! Simultaneously charge each member a/U(a): the charges sum to at most
//! sum(a/L) = 1. A zero-length member costs zero. Unlike stretching a
//! single item by its slack, these proportional charges can be combined.
//!
//! Axis compaction now gives a valid volume bound, taking the least charge
//! product over each copy's fitting rotations. See Conditional.lean and
//! Bounds.lean. The raw volume bound protects against rounding losses.

use super::common::volume_u64;
use super::model::{Bin3D, BoxDemand3D, ThreeDProblem};

const ONE: u128 = 1 << 30;

#[derive(Clone, Copy)]
struct Axis {
    unit: u32,
    capacity: u32,
    mask: u128,
}

impl Axis {
    fn new(length: u32) -> Self {
        let unit = length.div_ceil(127);
        let capacity = length / unit;
        // High sentinels let the closure test ignore sums past capacity.
        Self { unit, capacity, mask: 1 | (u128::MAX << capacity) }
    }

    fn include(&mut self, length: u32) {
        let mut step = length / self.unit;
        if self.mask & (1 << step) != 0 {
            return;
        }
        // Allow unlimited copies. Doubling the stride adds every multiple,
        // even when the actual inventory permits only one copy.
        while step <= self.capacity {
            self.mask |= self.mask << step;
            step *= 2;
        }
    }

    fn charge(self, length: u32) -> u128 {
        let a = length / self.unit;
        if a == 0 || (self.mask << a) & !self.mask != 0 {
            // The closure check is the proof's guard. An unsupported edge
            // can only weaken the bound, even if mask preparation changes.
            return 0;
        }
        let remaining = self.capacity - a;
        let loss = (self.mask << (127 - remaining)).leading_zeros();
        ONE * u128::from(a) / u128::from(self.capacity - loss)
    }
}

pub(super) fn fitting<'a>(
    bin: &'a Bin3D,
    item: &'a BoxDemand3D,
) -> impl Iterator<Item = [u32; 3]> + 'a {
    item.allowed_rotations.iter().filter_map(|r| {
        let (w, h, d) = r.apply(item.width, item.height, item.depth);
        (w <= bin.width && h <= bin.height && d <= bin.depth).then_some([w, h, d])
    })
}

/// Two passes over demand rows, at most six rotations each. Independent
/// of the number of copies. Applies to one bin type including limited stock.
pub(super) fn lower_bound(problem: &ThreeDProblem) -> u64 {
    let [bin] = problem.bins.as_slice() else { return 0 };
    let mut axes = [bin.width, bin.height, bin.depth].map(Axis::new);
    let mut volume = 0u128;
    for item in &problem.demands {
        volume +=
            u128::from(volume_u64(item.width, item.height, item.depth)) * item.quantity as u128;
        for size in fitting(bin, item) {
            for (axis, edge) in axes.iter_mut().zip(size) {
                axis.include(edge);
            }
        }
    }
    // Products are at most 2^90. Even u32::MAX copies fit into u128.
    let mut load = 0u128;
    for item in &problem.demands {
        let min_volume = fitting(bin, item)
            .map(|[w, h, d]| axes[0].charge(w) * axes[1].charge(h) * axes[2].charge(d))
            .min()
            .unwrap_or(0);
        load += min_volume * item.quantity as u128;
    }
    let raw = volume.div_ceil(u128::from(volume_u64(bin.width, bin.height, bin.depth)));
    raw.max(load.div_ceil(ONE * ONE * ONE)) as u64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::{RotationMask3D, ThreeDOptions, auto, bounds};

    #[test]
    fn all_single_axis_charges_match_an_independent_unbounded_fill() {
        for capacity in (1..=128).chain([129, 191, 255, 256, 257, 1024, 32768]) {
            let mut axis = Axis::new(capacity);
            let mut reachable = [false; 128];
            reachable[0] = true;
            for divisor in [1, 2, 3, 5, 11, 127, 32768] {
                let x = (capacity / divisor).max(1);
                axis.include(x);
                let step = (x / axis.unit) as usize;
                for i in step..=axis.capacity as usize {
                    reachable[i] |= reachable[i - step];
                }
                for a in 1..=axis.capacity {
                    let expected = if reachable[a as usize] || a == axis.capacity {
                        let extra = (0..=axis.capacity - a)
                            .rev()
                            .find(|&i| reachable[i as usize])
                            .expect("empty sum");
                        ONE * u128::from(a) / u128::from(a + extra)
                    } else {
                        0
                    };
                    assert_eq!(axis.charge(a.saturating_mul(axis.unit)), expected);
                }
            }
        }
    }

    #[test]
    fn item_specific_load_beats_all_fixed_floor_scales() {
        let cube = |side, quantity| BoxDemand3D {
            name: format!("cube {side}"),
            width: side,
            height: side,
            depth: side,
            quantity,
            allowed_rotations: RotationMask3D::XYZ,
        };
        let mut p = ThreeDProblem {
            bins: vec![Bin3D {
                name: "stock".into(),
                width: 9,
                height: 9,
                depth: 9,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![cube(4, 7), cube(3, 4)],
        };
        assert_eq!(bounds::floor_bound(&p), 1);
        assert_eq!(lower_bound(&p), 2);
        for guillotine_required in [false, true] {
            let s =
                auto::solve_auto(&p, &ThreeDOptions { guillotine_required, ..Default::default() })
                    .expect("two bins");
            assert!(s.unplaced.is_empty() && s.exact && s.bin_count == 2);
            assert!(!guillotine_required || s.guillotine);
            assert_eq!(s.lower_bound, Some(2.0));
        }
        p.bins[0].quantity = Some(1);
        let s = auto::solve_auto(&p, &Default::default()).expect("short stock");
        assert!(!s.exact && !s.unplaced.is_empty());
    }
}
