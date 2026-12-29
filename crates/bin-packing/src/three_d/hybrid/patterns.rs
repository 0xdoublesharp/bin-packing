//! A relaxation in count space for orders with few distinct box types.
//!
//! Each bin must satisfy every conservative volume inequality separately.
//! Applying the inequalities to the **integer** contents of one bin before
//! pooling capacities can expose unavoidable waste that rounding a global
//! sum misses. The surviving vectors need not have a geometric realization.
//! It suffices that they dominate every real bin, in any allowed rotation.

use super::{ENVELOPE, Table, charge, projection};
use crate::slicing::{cover_bound, cover_prices, covers, lane};

const MAX_TYPES: usize = 5;
const MAX_PATTERNS: usize = 1_024;
const MAX_MIXES: usize = 24;

/// Enumerate the volume-feasible multisets, one byte per type. Only the
/// lower seven bits are available because dominance uses the high bit.
/// Extending a prefix by zero copies preserves it. If a limit is exceeded,
/// discard the entire calculation rather than certify a partial catalogue.
fn candidates(table: &Table) -> Option<Vec<u64>> {
    let mut partial = vec![(0_u64, table.capacity)];
    for (i, &(end, q)) in table.rows.iter().enumerate() {
        // Identity charges equal physical volumes in the common units,
        // independent of which fitting orientation was used.
        let volume = charge(&table.rotations[end - 1], [0; 3]);
        let mut next = Vec::new();
        for (pattern, room) in partial {
            let copies = (room / volume).min(q as u128);
            if copies >= 128 || next.len() + copies as usize + 1 > MAX_PATTERNS {
                return None;
            }
            for n in 0..=copies {
                next.push((pattern | ((n as u64) << (8 * i)), room - n * volume));
            }
        }
        partial = next;
    }
    let mut patterns: Vec<_> = partial.into_iter().map(|p| p.0).collect();
    patterns.sort_unstable_by(|a, b| b.cmp(a));
    Some(patterns)
}

/// Check each pattern against the lower envelope over rotations for each
/// scale product. Retain only undominated rows of charges. All terms fit in
/// u128 by the same bounds as the global calculation.
fn directions(table: &Table) -> Vec<[u128; MAX_TYPES]> {
    let mut out: Vec<[u128; MAX_TYPES]> = Vec::new();
    let dominates =
        |a: &[u128; MAX_TYPES], b: &[u128; MAX_TYPES]| a.iter().zip(b).all(|(x, y)| x >= y);
    for i in 0..ENVELOPE {
        for j in 0..ENVELOPE {
            for k in 0..ENVELOPE {
                let mut start = 0;
                let mut row = [0; MAX_TYPES];
                for (cost, &(end, _)) in row.iter_mut().zip(&table.rows) {
                    *cost = table.rotations[start..end]
                        .iter()
                        .map(|r| charge(r, [i, j, k]))
                        .min()
                        .unwrap_or(0);
                    start = end;
                }
                if !out.iter().any(|a| dominates(a, &row)) {
                    out.retain(|a| !dominates(&row, a));
                    out.push(row);
                }
            }
        }
    }
    out
}

/// At most 1,024 volume patterns and 729 directions. A dominating vector
/// sorts first. For a few exposed vectors, also try pooled projections
/// that force a copy to use the same rotation across all chosen scales.
/// If the resulting cover still falls short, use its prices to seek one
/// separating inequality across all rotations. A missed cut only enlarges
/// the relaxation.
pub(super) fn bound(mut table: Table, target: u64) -> Option<u64> {
    if !(2..=MAX_TYPES).contains(&table.rows.len()) {
        return None;
    }
    let demand: Vec<_> = table.rows.iter().map(|&(_, q)| q).collect();
    let patterns = candidates(&table)?;
    let tests = directions(&table);
    let mut frontier = Vec::new();
    let mut mixes = 0;
    for &p in &patterns {
        if frontier.iter().any(|&other| covers(other, p)) {
            continue;
        }
        for (i, (_, q)) in table.rows.iter_mut().enumerate() {
            *q = lane(p, i);
        }
        if tests.iter().any(|prices| {
            prices.iter().zip(&table.rows).map(|(cost, &(_, q))| cost * q as u128).sum::<u128>()
                > table.capacity
        }) {
            continue;
        }
        if mixes < MAX_MIXES {
            mixes += 1;
            if table.joint_bound(1, 2, false) > 1 || table.joint_bound(1, 2, true) > 1 {
                continue;
            }
        }
        frontier.push(p);
    }
    let (prices, capacity) = cover_prices(&frontier, &demand)?;
    if capacity == 0 {
        return None;
    }
    // Each price is at most 2^30 and validated demand fits in u32.
    let load = demand.iter().zip(prices).map(|(&q, p)| q as u64 * p).sum::<u64>();
    let base = load.div_ceil(capacity);
    if base >= target || table.rotations.len() == demand.len() {
        return Some(base);
    }
    let (costs, limit) = projection::project(&table, &prices[..demand.len()]);
    let survives =
        |p| costs.iter().enumerate().map(|(i, c)| c * lane(p, i) as u128).sum::<u128>() <= limit;
    if frontier.iter().copied().all(survives) {
        return Some(base);
    }
    // A rejected maximal row may have feasible children. Rebuild from
    // the complete volume catalogue, never just the surviving frontier.
    let mut refined = Vec::new();
    for p in patterns {
        if survives(p) && !refined.iter().any(|&other| covers(other, p)) {
            refined.push(p);
        }
    }
    Some(base.max(cover_bound(&refined, &demand).unwrap_or(0)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDProblem};
    use std::collections::BTreeSet;

    fn order([width, height, depth]: [u32; 3], items: &[([u32; 3], usize)]) -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                width,
                height,
                depth,
                name: "stock".into(),
                quantity: None,
                cost: 1.0,
            }],
            demands: items
                .iter()
                .enumerate()
                .map(|(i, &([width, height, depth], quantity))| BoxDemand3D {
                    name: i.to_string(),
                    width,
                    height,
                    depth,
                    allowed_rotations: RotationMask3D::ALL,
                    quantity,
                })
                .collect(),
        }
    }

    fn rods(width: u32, copies: usize) -> ThreeDProblem {
        order([width, 2, 2], &[([2, 1, 1], copies), ([3, 1, 1], copies)])
    }

    #[test]
    fn zero_demand_does_not_certify_a_bound_from_zero_prices() {
        let table = Table::new(&rods(6, 0)).expect("orientations still fit");
        assert_eq!(bound(table, 2), None);
    }

    #[test]
    fn every_rotation_costs_more_than_one_eighth_of_a_bin() {
        // THPACK9-11, dimensions divided by four. No eight copies fit
        // together, including a mix of sizes in different orientations.
        let problem = order([15, 13, 16], &[([9, 7, 6], 50), ([10, 8, 5], 60)]);
        let table = Table::new(&problem).expect("both sizes fit");
        let (costs, limit) = projection::project(&table, &[1, 1]);
        assert!(costs.iter().all(|c| 8 * c > limit));
        assert_eq!(bound(table, 16), Some(16)); // ceil(110 / 7)
    }

    #[test]
    fn integer_rewards_bound_mixed_rotations_before_pooling_bins() {
        // THPACK9-41. Every form of each type costs strictly more than
        // its reward divided by 33. A whole bin therefore earns at most
        // 32 points. Fourteen bins cannot carry this 455-point order.
        let problem = order(
            [15, 12, 20],
            &[([6, 6, 9], 25), ([12, 10, 8], 25), ([4, 7, 5], 15), ([7, 9, 11], 20)],
        );
        let table = Table::new(&problem).expect("all four sizes fit");
        let rewards = [3, 9, 1, 7];
        let (costs, limit) = projection::project(&table, &rewards);
        assert_eq!(bound(table, 15), Some(15));
        for (cost, reward) in costs.into_iter().zip(rewards) {
            assert!(33 * cost > u128::from(reward) * limit);
        }
    }

    #[test]
    fn exceeding_either_catalogue_limit_discards_the_bound() {
        // 4 × 64 units admit 128 dominoes. With only 64 of each type
        // the lanes fit, but the number of possible pairs exceeds 1,024.
        for copies in [128, 64] {
            let table = Table::new(&rods(64, copies)).expect("two fitting types");
            assert!(bound(table, u64::MAX).is_none());
        }
    }

    #[test]
    fn every_reachable_multiset_of_small_rods_survives_the_relaxation() {
        // Independently enumerate occupied cells in a 3 × 2 × 2 bin.
        // Translations of all axial rods of length two and three suffice.
        let mut states = BTreeSet::from([(0u16, [0usize; 2])]);
        for (kind, length) in [2, 3].into_iter().enumerate() {
            for (stride, side) in [(1, 3), (3, 2), (6, 2)] {
                for start in 0..12 {
                    if start / stride % side + length > side {
                        continue;
                    }
                    let rod = (0..length).fold(0u16, |bits, k| bits | (1 << (start + k * stride)));
                    let more: Vec<_> = states
                        .iter()
                        .filter_map(|&(occupied, mut counts)| {
                            if occupied & rod != 0 {
                                return None;
                            }
                            counts[kind] += 1;
                            Some((occupied | rod, counts))
                        })
                        .collect();
                    states.extend(more);
                }
            }
        }
        let reachable: BTreeSet<_> = states.into_iter().map(|(_, q)| q).collect();
        assert!(reachable.contains(&[3, 2]));
        for [a, b] in reachable {
            if a > 0 && b > 0 {
                let mut problem = rods(3, a);
                problem.demands[1].quantity = b;
                let table = Table::new(&problem).expect("small rods");
                assert_eq!(bound(table, u64::MAX), Some(1), "{a} short and {b} long rods");
            }
        }
    }

    #[test]
    fn fixed_orientation_cover_reaches_target_and_rejects_an_impossible_row() {
        let mut p = order([4; 3], &[([4, 2, 4], 1), ([4, 2, 4], 1)]);
        for row in &mut p.demands {
            row.allowed_rotations = RotationMask3D::XYZ;
        }
        assert_eq!(bound(Table::new(&p).expect("valid rows"), 1), Some(1));
        p.demands[1].width = 5;
        assert!(Table::new(&p).is_none());
    }

    #[test]
    fn tiny_coefficients_cannot_create_a_spurious_projection_bound() {
        // The largest scale of a unit cube in maximum stock is below
        // the simplex pivot tolerance. The safe result is no inequality.
        let p = order([crate::three_d::MAX_DIMENSION_3D; 3], &[([1; 3], 1)]);
        let table = Table::new(&p).expect("fits");
        assert_eq!(projection::project(&table, &[1]), (vec![0], 0));
    }

    #[test]
    fn axis_envelopes_can_overcharge_a_perfect_partition() {
        // Adjacent lengths 6 and 4 tile a length of 10. Independently
        // maximizing each piece's scale across all breakpoints charges
        // more than the available length. Such an envelope can guide
        // pruning, but must never certify a second bin.
        for axis in 0..3 {
            let mut left = [10; 3];
            let mut right = [10; 3];
            left[axis] = 6;
            right[axis] = 4;
            let mut p = order([10; 3], &[(left, 1), (right, 1)]);
            for row in &mut p.demands {
                row.allowed_rotations = RotationMask3D::XYZ;
            }
            let table = Table::new(&p).expect("partition");
            assert_eq!(table.load(0, 0, 0), table.capacity);
            let mut direction = [0; 3];
            direction[axis] = ENVELOPE;
            let [i, j, k] = direction;
            assert!(table.load(i, j, k) > table.capacity);
            assert_eq!(super::super::strengthen::<true>(&p, 1, 2), 1);
            #[cfg(debug_assertions)]
            assert!(std::panic::catch_unwind(|| table.improve(i, j, k, &mut 1)).is_err());
        }
    }
}
