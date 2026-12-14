<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

[![CI](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml/badge.svg)](.github/workflows/checks.yml)
[![crate](https://img.shields.io/crates/v/bin-packing)](https://crates.io/crates/bin-packing)
[![npm](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing)
[![WASM](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing-wasm?label=wasm)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm)
[![docs](https://docs.rs/bin-packing/badge.svg)](https://docs.rs/bin-packing)
[![MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

**How much stock do you need, and where does each part go?**
Turn stock sizes, prices, and a parts list into layouts and a material quote.
Solve locally in Rust, Node.js, or a browser.

| Quick start | Install |
| --- | --- |
| [Rust 1.99+](crates/bin-packing) | `cargo add bin-packing@0.8` |
| [Node.js 18+](bindings/node) | `npm install @0xdoublesharp/bin-packing` |
| [WebAssembly](bindings/wasm) | `npm install @0xdoublesharp/bin-packing-wasm` |

## Fit four panels on one sheet

Use whole millimeters throughout. Four 300 mm panels plus three 3 mm blade
gaps (`kerf`) fill a 1,209 mm sheet. Disable rotation to preserve the grain.

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')
const problem = {
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}
const { solution, stock_indices, demand_indices } =
  solve2dIndexed(problem, { algorithm: 'guillotine' })
console.log(solution.sheet_count, solution.unplaced.length) // 1 0
```

Check `solution.unplaced` before ordering. Draw each layout's `placements`
at `(x, y)`. Indices distinguish rows with repeated names.

## Choose a solver

| Job | JavaScript | Rust |
| --- | --- | --- |
| Cut bars to length | `solve1d` | `solve_1d` |
| Lay out panels | `solve2dIndexed` | `solve_2d_indexed` |
| Pack cartons | `solve3d` | `solve_3d` |
| Nest shapes with holes | `solveIrregular` | `solve_irregular` |

[Examples](bindings/test/docs-examples.cjs) cover inventory and rotation limits.

## Formal verification and coverage

[![Coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)](.github/workflows/coverage.yml)
[![Rust coverage](https://img.shields.io/badge/Rust_0.8.1-97.65%25_lines_%C2%B7_91.31%25_branches-brightgreen)](scripts/check-coverage.py)
[![Lean](https://img.shields.io/badge/proofs-Lean-6554a4)](proofs)

Lean checks layout certificates and selected Rust calculations for bounds,
trim, and area. Heuristics can be suboptimal. CI requires 97% line and 90%
branch coverage of production Rust.

## Material use and solve time

Bin Packing finished all 106 synthetic jobs.
[PackingSolver](https://github.com/fontanf/packingsolver) finished 105.
On those 105, Bin Packing used less material on 20, the same on 69, and more on 16.

![Material use](docs/benchmark-material.svg)
![Median speed ratios](docs/benchmark-speed.svg)

[Reproduce](scripts/release_graphics.py) with one worker, one warm-up, and
five alternating trials. Per-job medians include Python binding overhead
and exclude startup and validation. At 2×, Bin Packing took half the time.

## Moving from 0.7

For saw schedules, move `plan1dCuts`, `plan2dCuts`, and `plan2dSawCuts` to
[Cut Planning](https://github.com/0xdoublesharp/cut-planning).
Pass `{ problem, layouts: solution.layouts, stock_indices, demand_indices }`
to `plan2dSawCuts`. To keep Rust imports after its release, use this alias.

```toml
[dependencies]
bin-packing = { package = "cut-planning", version = "0.1", features = ["three-d", "irregular", "parallel"] }
```

[Checks](AGENTS.md) · [Releasing](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md)
