//! Slicing trees and optional interlocking patterns for repeated 3D boxes.
use super::common::build_solution;
use super::{
    MAX_BIN_COUNT_3D, Placement3D, Rotation3D, SolverMetrics3D, ThreeDProblem, ThreeDSolution,
};
use crate::slicing::{self, Part};

pub(crate) fn parts(problem: &ThreeDProblem) -> Vec<Part<Rotation3D>> {
    problem
        .demands
        .iter()
        .map(|d| Part {
            quantity: d.quantity,
            orientations: d
                .allowed_rotations
                .iter()
                .map(|r| {
                    let (w, h, z) = r.apply(d.width, d.height, d.depth);
                    ([w, h, z], r)
                })
                .collect(),
        })
        .collect()
}

pub(crate) fn candidate(
    problem: &ThreeDProblem,
    lower: u64,
    allow_interlock: bool,
) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else {
        return None;
    };
    if !(2..=slicing::MAX_TYPES).contains(&problem.demands.len()) {
        return None;
    }
    let limit = bin.quantity.unwrap_or(MAX_BIN_COUNT_3D).min(MAX_BIN_COUNT_3D);
    let packing = slicing::pack(
        &parts(problem),
        [bin.width, bin.height, bin.depth],
        lower,
        limit,
        allow_interlock,
        |i, [x, y, z], rotation| {
            let d = &problem.demands[i];
            let (width, height, depth) = rotation.apply(d.width, d.height, d.depth);
            Placement3D { name: d.name.clone(), x, y, z, width, height, depth, rotation }
        },
    )?;
    let mut metrics = SolverMetrics3D {
        iterations: packing.layouts.len(),
        explored_states: packing.explored,
        ..Default::default()
    };
    if let Some(count) = packing.sampled {
        metrics.notes.push(format!(
            "Slicing search combined {} patterns from {} pricing directions",
            count,
            problem.demands.len() + 1
        ));
    }
    let name = if packing.interlocked { "interlocking_patterns" } else { "slicing_patterns" };
    build_solution(name, &problem.bins, packing.layouts, vec![], metrics, !packing.interlocked).ok()
}
