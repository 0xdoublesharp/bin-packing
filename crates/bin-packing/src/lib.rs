//! Cut list optimization and bin packing for 1D (linear stock), 2D (sheet
//! stock), 3D (box), and irregular nesting problems.
//!
//! # Choose a solver
//!
//! Default features enable all four modules. The bird names identify the tasks.
//!
//! | Solver | Entry points and strategies |
//! | --- | --- |
//! | ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** · `one_d::solve_1d` packs linear stock with trim and kerf. It can certify repeated patterns, compare first and best fit, improve a layout by local search, or use column generation. |
//! | ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** · `two_d::solve_2d` packs sheets using MaxRects, Skyline, guillotine beam search, shelves and multistart search. Choose `two_d::solve_2d_indexed` to keep repeated labels distinct. |
//! | ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** · `three_d::solve_3d` packs boxes using grids, mixed layers, extreme points, through cuts and local search. Explicit options include wall and column builders, GRASP and restricted exact search. |
//! | ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** · `irregular::solve_irregular_strip` tries a two-sided search on fixed-width stock. For general nesting, `irregular::solve_irregular` supports holes, curved contours, reflection, rotation limits, defects and spacing. |
//!
//! Each dimension also provides explicit material/profit/feasibility/open-size
//! optimization. `two_d::staged` produces physical guillotine cut trees with
//! machine restrictions; `three_d::loading` enforces nested-column loading,
//! weight, axle and unloading rules. Their independent validators reconstruct
//! the geometry and source quantities. Bounded search is explicitly heuristic.
//!
//! The `three-d` feature (enabled by default) provides the 3D rectangular box
//! packing module. `three_d::ThreeDAlgorithm` lists its strategies. The legacy `three-d-preview`
//! alias remains available as a compatibility shim.
//!
//! The 1D and 2D entry points ship an `Auto` mode that runs multiple strategies and
//! returns the best candidate, ranked lexicographically by unplaced count, stock /
//! sheet count, waste, and cost (with `exact` as a secondary tiebreaker for 1D).
//!
//! Additional capabilities:
//!
//! - Multiple stock / sheet types per problem, each with its own cost and optional
//!   inventory cap. When 1D inventory caps are present, `one_d::solve_1d` also
//!   reports a relaxed-inventory procurement estimate per stock type.
//! - Per-item rotation control for 2D demands, plus a `guillotine_required` flag
//!   that restricts the solver to guillotine-compatible layouts.
//! - Kerf for 1D and 2D cuts, and trim for bars, so layouts match physical cut lists.
//! - Reproducible randomized search via an optional `seed`.
//! - Automatic multi-core parallelism via `rayon` when the `parallel` feature
//!   is enabled (on by default). Auto-mode solvers dispatch algorithms in
//!   parallel and multi-start and GRASP meta-strategies run their iterations
//!   concurrently. Falls back to sequential execution on single-core
//!   hosts or when the feature is disabled.
//! - Structured [`BinPackingError`] variants for input validation, infeasible
//!   demands (1D, 2D, and 3D), and unsupported solver configurations.
//! - `metrics` blocks with iteration counts, explored states, and diagnostic notes.
//!
//! All problem, option, solution, and metrics types derive [`serde::Serialize`] and
//! [`serde::Deserialize`] so they can flow through JSON APIs or other wire formats
//! without wrapping.
//!
//! # Example: 1D cutting stock
//!
//! ```no_run
//! # #[cfg(feature = "one-d")]
//! # {
//! use bin_packing::one_d::{CutDemand1D, OneDOptions, OneDProblem, Stock1D, solve_1d};
//!
//! let problem = OneDProblem {
//!     stock: vec![Stock1D {
//!         name: "bar".into(),
//!         length: 96,
//!         kerf: 1,
//!         trim: 0,
//!         cost: 1.0,
//!         available: None,
//!     }],
//!     demands: vec![
//!         CutDemand1D { name: "rail".into(), length: 45, quantity: 2 },
//!         CutDemand1D { name: "brace".into(), length: 30, quantity: 2 },
//!     ],
//! };
//! let solution = solve_1d(problem, OneDOptions::default())?;
//! println!("stock used: {}", solution.stock_count);
//! # Ok::<(), bin_packing::BinPackingError>(())
//! # }
//! # #[cfg(not(feature = "one-d"))]
//! # Ok::<(), bin_packing::BinPackingError>(())
//! ```
//!
//! # Example: 2D rectangular packing
//!
//! ```no_run
//! # #[cfg(feature = "two-d")]
//! # {
//! use bin_packing::two_d::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem, solve_2d};
//!
//! let problem = TwoDProblem {
//!     sheets: vec![Sheet2D {
//!         name: "plywood".into(),
//!         width: 96,
//!         height: 48,
//!         cost: 1.0,
//!         quantity: None,
//!         kerf: 0,
//!         edge_kerf_relief: false,
//!     }],
//!     demands: vec![RectDemand2D {
//!         name: "panel".into(),
//!         width: 24,
//!         height: 18,
//!         quantity: 4,
//!         can_rotate: true,
//!     }],
//! };
//! let solution = solve_2d(problem, TwoDOptions::default())?;
//! println!("sheets used: {}", solution.sheet_count);
//! # Ok::<(), bin_packing::BinPackingError>(())
//! # }
//! # #[cfg(not(feature = "two-d"))]
//! # Ok::<(), bin_packing::BinPackingError>(())
//! ```

#![forbid(unsafe_code)]
#![deny(missing_docs, missing_debug_implementations, unused_must_use)]
#![deny(clippy::allow_attributes, clippy::let_underscore_untyped)]
#![cfg_attr(not(test), deny(clippy::expect_used, clippy::panic))]
#![deny(rustdoc::broken_intra_doc_links)]

#[cfg(any(feature = "one-d", feature = "two-d"))]
mod axis;
#[cfg(any(feature = "two-d", feature = "three-d"))]
mod block_join;
mod error;
#[cfg(feature = "irregular")]
pub mod irregular;
#[cfg(feature = "one-d")]
pub mod one_d;
pub mod optimization;
#[cfg(any(feature = "one-d", feature = "two-d", feature = "three-d"))]
mod parallel;
#[cfg(any(feature = "one-d", feature = "two-d"))]
mod price;
#[cfg(feature = "two-d")]
mod slicing;
#[cfg(feature = "two-d")]
pub mod two_d;

#[cfg(feature = "three-d")]
pub mod three_d;

pub use error::{BinPackingError, Result};

/// Ordinary solvers materialize one item per copy, typically in several
/// candidate layouts at once. Bound that allocation separately from model
/// validation so compressed bounds can still handle all u32 quantities.
#[cfg(any(feature = "one-d", feature = "two-d"))]
fn check_expansion(count: usize) -> Result<()> {
    const MAX_COPIES: usize = 1 << 20;
    if count > MAX_COPIES {
        return Err(BinPackingError::Unsupported(format!(
            "packing supports at most {MAX_COPIES} expanded items, received {count}"
        )));
    }
    Ok(())
}
