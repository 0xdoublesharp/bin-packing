//! Keep the JS-specific numeric boundary identical for Node and WASM.

use bin_packing::{
    BinPackingError, Result,
    two_d::{CandidateOptions2D, IndexedSolution2D, TwoDOptions, TwoDProblem, solve_2d_candidates},
};

pub(crate) fn solve(
    problem: TwoDProblem,
    options: TwoDOptions,
    limits: &CandidateOptions2D,
) -> Result<Vec<IndexedSolution2D>> {
    // A JS number can lose integer precision before serialization. The Rust
    // solver accepts the full u64 range for callers without that limitation.
    if limits.max_waste_area.is_some_and(|area| area > 9_007_199_254_740_991) {
        return Err(BinPackingError::InvalidConstraint {
            field: "max_waste_area".into(),
            reason: "expected a nonnegative JavaScript safe integer".into(),
        });
    }
    solve_2d_candidates(&problem, options, limits)
}
