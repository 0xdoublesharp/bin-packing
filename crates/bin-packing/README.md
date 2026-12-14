# Bin Packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Turn parts lists into bar cuts, sheet layouts, box placements, and irregular nests in safe Rust.

[API](https://docs.rs/bin-packing) · [Examples](https://github.com/0xdoublesharp/bin-packing/blob/main/crates/bin-packing/tests/public_examples.rs) · [Lean proofs](https://github.com/0xdoublesharp/bin-packing/tree/main/proofs)

## Fit four panels on one sheet

With Rust 1.99+, run this in your project.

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

The blade removes 3 mm per gap. Check `unplaced` before ordering.
Match `stock_indices` to layouts and `demand_indices` to placements by position.

## Features

Defaults include `one-d`, `two-d`, `three-d`, `irregular`, and `parallel` (Rayon).
For sheets alone use
`cargo add bin-packing --no-default-features --features two-d`.

For saw schedules and CNC routing, see [Cut Planning](https://github.com/0xdoublesharp/cut-planning).
