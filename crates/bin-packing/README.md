# Bin Packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Find out how much stock you need and where each part fits.** Estimate
cost and waste in safe Rust. For some jobs the solver can also prove
that you can't use fewer bars or sheets.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** fits cuts on boards or tubing, allowing for trim and blade width. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** fits panels on plywood while preserving grain direction. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes layers and orientations to fit more boxes in a container. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** matches complementary edges to nest parts on a roll. |

## Four panels on one sheet with Rust 1.99+

```sh
cargo add bin-packing@0.8
```

```rust
use bin_packing::two_d::{RectDemand2D, Sheet2D, TwoDProblem, solve_2d_indexed};

fn main() -> bin_packing::Result<()> {
    let job = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "Birch".into(), width: 1209, height: 600, kerf: 3,
            quantity: Some(1), cost: 1.0, edge_kerf_relief: false,
        }],
        demands: vec![RectDemand2D {
            name: "Panel".into(), width: 300, height: 600,
            quantity: 4, can_rotate: false,
        }],
    };
    let result = solve_2d_indexed(&job, Default::default())?;
    assert_eq!(result.solution.sheet_count, 1);
    assert!(result.solution.unplaced.is_empty());
    Ok(())
}
```

Allow 3 mm per cut. Check `unplaced` before ordering. Match `stock_indices`
to layouts and `demand_indices` to placements by position.

## Solver options

- `one_d::solve_1d` can certify repeating patterns. Check `exact` for a minimum bar count.
- For through cuts set `guillotine_required`. Check `count_optimal` on `two_d::adaptive::solve_2d_refined`.
- Use `three_d::solve_3d` for boxes or `three_d::loading` for axle and unloading limits.
- `irregular::solve_irregular_strip` falls back to `solve_irregular` for general nesting.

## Cargo features

Defaults include `one-d`, `two-d`, `three-d`, `irregular`, and `parallel` (Rayon).
For sheets only, run
`cargo add bin-packing --no-default-features --features two-d`.

For saw and CNC plans, use [Cut Planning](https://github.com/0xdoublesharp/cut-planning).
To keep the 0.7 import paths, use this alias.

```toml
[dependencies]
bin-packing = { package = "cut-planning", version = "0.1", features = ["three-d", "irregular", "parallel"] }
```

[API](https://docs.rs/bin-packing) · [Examples, proofs, and contributing](https://github.com/0xdoublesharp/bin-packing)
