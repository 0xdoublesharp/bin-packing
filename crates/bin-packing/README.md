# Bin Packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Pack bars, sheets, boxes, and irregular shapes in safe Rust.

[API](https://docs.rs/bin-packing) · [Examples, proofs, and contributing](https://github.com/0xdoublesharp/bin-packing)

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

## Choose a solver

| Solver | How it packs |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** · `one_d::solve_1d` accounts for trim and kerf. For repeated lengths it can prove a minimum bar count by checking a cutting pattern against a lower bound. Read `exact` before relying on that minimum. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** · `two_d::solve_2d_indexed` tries rectangular layouts. Set `guillotine_required` for through cuts. `two_d::adaptive::solve_2d_refined` can certify sheet count via `count_optimal`. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** · `three_d::solve_3d` mixes layers in allowed orientations. Use `three_d::loading` for weight, axle and unloading constraints. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** · `irregular::solve_irregular_strip` matches edges and slides groups of parts together on fixed-width stock. It falls back to `solve_irregular`, the general solver for contours with holes, defects and spacing. |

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
