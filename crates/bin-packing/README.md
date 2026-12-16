# Bin Packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Find out how much stock you need and where each part fits.** Estimate
cost and waste in safe Rust. For some jobs the solver can also prove
that you can't use fewer bars or sheets.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** packs bars with trim and kerf. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** keeps panel grain aligned. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes box orientations across layers. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** nests curves and polygons on sheets or rolls. |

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
- `two_d::solve_2d_candidates` accepts up to 1,048,576 rectangles.
- `irregular::solve_irregular` accepts up to a million parts, 10,000 per sheet.
  Check `feasible` and `unplaced_quantities`. For rolls, try `OpenDimensionX`
  with `max_states: 200_000`. Compare `solve_irregular_strip` on smaller jobs.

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

[API](https://docs.rs/bin-packing) · [Benchmarks and proofs](https://github.com/0xdoublesharp/bin-packing)
