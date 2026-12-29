//! Guillotine packing of one box type by mixing two kinds of full-width slabs.

use super::common::{build_solution, check_bin_count_cap};
use super::{BoxDemand3D, Placement3D, Rotation3D, SolverMetrics3D, ThreeDProblem, ThreeDSolution};
use crate::two_d::regular::pair;

#[derive(Clone, Copy)]
struct Slab {
    rotation: Rotation3D,
    size: [u32; 3],
    across: u32,
    slots: u64,
}

struct Pattern {
    axis: usize,
    runs: [(Slab, u64); 2],
    capacity: u64,
}

// For a fixed thickness, only the densest grid on the other two axes
// matters. At most three thicknesses survive along each axis. Optimizing
// each pair takes O(log(max side)) arithmetic and constant space.
fn best_pattern(bin: [u32; 3], demand: &BoxDemand3D) -> Option<Pattern> {
    let mut best: Option<Pattern> = None;
    let mut slabs: Vec<Slab> = Vec::with_capacity(3);
    for axis in 0..3 {
        let (u, v) = ((axis + 1) % 3, (axis + 2) % 3);
        slabs.clear();
        for rotation in demand.allowed_rotations.iter() {
            let (w, h, d) = rotation.apply(demand.width, demand.height, demand.depth);
            let size = [w, h, d];
            let across = bin[u] / size[u];
            let slots = u64::from(across) * u64::from(bin[v] / size[v]);
            if slots == 0 || size[axis] > bin[axis] {
                continue;
            }
            let slab = Slab { rotation, size, across, slots };
            match slabs.iter_mut().find(|s| s.size[axis] == size[axis]) {
                Some(old) if slots > old.slots => *old = slab,
                Some(_) => {}
                None => slabs.push(slab),
            }
        }
        for (i, &a) in slabs.iter().enumerate() {
            for &b in &slabs[i + 1..] {
                let [x, y] = pair(
                    u64::from(bin[axis]),
                    [u64::from(a.size[axis]), u64::from(b.size[axis])],
                    [a.slots, b.slots],
                );
                let capacity = a.slots * x + b.slots * y;
                if best.as_ref().is_none_or(|p| p.capacity < capacity) {
                    best = Some(Pattern { axis, runs: [(a, x), (b, y)], capacity });
                }
            }
        }
    }
    best
}

impl Pattern {
    // A prefix remains sliceable into slabs, then rows and individual boxes.
    // Generate only occupied slots, including on a partially filled last bin.
    fn placements(&self, name: &str, count: usize) -> Vec<Placement3D> {
        let (u, v) = ((self.axis + 1) % 3, (self.axis + 2) % 3);
        let mut origin = [0u32; 3];
        let mut result = Vec::with_capacity(count);
        'slabs: for (slab, layers) in self.runs {
            let [width, height, depth] = slab.size;
            for _ in 0..layers {
                // A plane holds at most 2^30 slots at the 3D dimension cap.
                let take = slab.slots.min((count - result.len()) as u64) as u32;
                for i in 0..take {
                    origin[u] = (i % slab.across).saturating_mul(slab.size[u]);
                    origin[v] = (i / slab.across).saturating_mul(slab.size[v]);
                    result.push(Placement3D {
                        name: name.to_owned(),
                        x: origin[0],
                        y: origin[1],
                        z: origin[2],
                        width,
                        height,
                        depth,
                        rotation: slab.rotation,
                    });
                }
                if result.len() == count {
                    break 'slabs;
                }
                origin[self.axis] = origin[self.axis].saturating_add(slab.size[self.axis]);
            }
        }
        debug_assert_eq!(result.len(), count);
        result
    }
}

/// Emit the construction only when it meets an independent bin-count bound.
pub(super) fn mixed_slabs(
    problem: &ThreeDProblem,
    lower: u64,
) -> crate::Result<Option<ThreeDSolution>> {
    let ([bin], [demand]) = (problem.bins.as_slice(), problem.demands.as_slice()) else {
        return Ok(None);
    };
    let Some(pattern) = best_pattern([bin.width, bin.height, bin.depth], demand) else {
        return Ok(None);
    };
    let count = (demand.quantity as u64).div_ceil(pattern.capacity);
    if count != lower || bin.quantity.is_some_and(|limit| count > limit as u64) {
        return Ok(None);
    }
    check_bin_count_cap((count as usize).saturating_sub(1))?;
    let mut remaining = demand.quantity;
    let mut layouts = Vec::with_capacity(count as usize);
    for _ in 0..count {
        let n = pattern.capacity.min(remaining as u64) as usize;
        layouts.push((0, pattern.placements(&demand.name, n)));
        remaining -= n;
    }
    let metrics = SolverMetrics3D {
        iterations: 1,
        notes: vec![format!(
            "auto: tried 1 algorithm, mixed_slabs fits {} per bin and meets the count bound",
            pattern.capacity
        )],
        ..Default::default()
    };
    let mut solution =
        build_solution("mixed_slabs", &problem.bins, layouts, vec![], metrics, true)?;
    solution.lower_bound = Some(lower as f64);
    solution.exact = true;
    Ok(Some(solution))
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::three_d::{Bin3D, MAX_BIN_COUNT_3D, MAX_DIMENSION_3D, RotationMask3D};

    fn fixture([width, height, depth]: [u32; 3]) -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "bin".into(),
                width,
                height,
                depth,
                quantity: Some(2),
                cost: 3.0,
            }],
            demands: vec![BoxDemand3D {
                name: "box".into(),
                width: 3,
                height: 2,
                depth: 4,
                allowed_rotations: RotationMask3D::ALL,
                quantity: 19,
            }],
        }
    }

    fn verify(problem: &ThreeDProblem, solution: &ThreeDSolution) {
        let demand = &problem.demands[0];
        let bin = &problem.bins[0];
        let mut total = 0;
        assert!(solution.exact && solution.guillotine && solution.unplaced.is_empty());
        assert_eq!(solution.lower_bound, Some(solution.bin_count as f64));
        for layout in &solution.layouts {
            let mut occupied = HashSet::new();
            for p in &layout.placements {
                total += 1;
                assert_eq!(p.name, demand.name);
                assert!(demand.allowed_rotations.contains(p.rotation));
                assert_eq!(
                    (p.width, p.height, p.depth),
                    p.rotation.apply(demand.width, demand.height, demand.depth)
                );
                for x in p.x..p.x + p.width {
                    for y in p.y..p.y + p.height {
                        for z in p.z..p.z + p.depth {
                            assert!(x < bin.width && y < bin.height && z < bin.depth);
                            assert!(occupied.insert((x, y, z)));
                        }
                    }
                }
            }
            assert_eq!(occupied.len() as u64, layout.used_volume);
        }
        assert_eq!(total, demand.quantity);
    }

    #[test]
    fn mixed_slabs_fill_on_each_axis_with_a_partial_last_bin() {
        // Only a stack along the length-5 axis can tile it with 2+3.
        // A homogeneous grid holds at most eight. Mixed slabs hold ten.
        for dims in [[5, 6, 8], [6, 5, 8], [8, 6, 5]] {
            let problem = fixture(dims);
            let result =
                crate::three_d::solve_3d(problem.clone(), Default::default()).expect("auto");
            verify(&problem, &result);
            assert_eq!(result.layouts[0].placements.len(), 10);
            assert_eq!(result.layouts[0].waste_volume, 0);
            assert_eq!(result.layouts[1].placements.len(), 9);
        }
    }

    #[test]
    fn duplicate_sides_rotation_restrictions_and_shortage() {
        let mut problem = fixture([5, 8, 6]);
        problem.demands[0].depth = 2;
        problem.demands[0].quantity = 21;
        problem.demands[0].allowed_rotations = RotationMask3D::UPRIGHT;
        let result = mixed_slabs(&problem, 2).expect("solve").expect("upright");
        verify(&problem, &result);
        assert_eq!(result.layouts[0].placements.len(), 20);
        assert!(mixed_slabs(&problem, 1).expect("unattained bound").is_none());
        problem.bins[0].quantity = Some(1);
        assert!(mixed_slabs(&problem, 2).expect("shortage").is_none());
        problem.bins[0].quantity = None;
        problem.demands[0].allowed_rotations = RotationMask3D::XYZ;
        assert!(mixed_slabs(&problem, 2).expect("fixed orientation").is_none());
    }

    #[test]
    fn capacity_can_exceed_u32_and_bin_cap_precedes_allocation() {
        let problem = fixture([MAX_DIMENSION_3D; 3]);
        let result = mixed_slabs(&problem, 1).expect("solve").expect("ample space");
        verify(&problem, &result);
        let mut problem = fixture([5, 6, 8]);
        problem.bins[0].quantity = None;
        problem.demands[0].quantity = 10 * MAX_BIN_COUNT_3D + 1;
        assert!(matches!(
            mixed_slabs(&problem, MAX_BIN_COUNT_3D as u64 + 1),
            Err(crate::BinPackingError::Unsupported(_))
        ));
    }

    #[test]
    fn oversized_axes_can_leave_only_one_valid_thickness() {
        let p = fixture([2, 3, 4]);
        assert!(best_pattern([2, 3, 4], &p.demands[0]).is_none());
    }
}
