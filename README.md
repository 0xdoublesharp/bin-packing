<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

[![CI](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml/badge.svg)](.github/workflows/checks.yml)
[![crate](https://img.shields.io/crates/v/bin-packing)](https://crates.io/crates/bin-packing)
[![npm](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing)
[![WASM](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing-wasm?label=wasm)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm)
[![docs](https://docs.rs/bin-packing/badge.svg)](https://docs.rs/bin-packing)
[![MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

**How much stock do you need, and where does each part go?**
Pack bars, sheets, boxes, or irregular shapes locally. Get layouts,
waste estimates, and costs.

| Quick start | Install |
| --- | --- |
| [Rust 1.99+](crates/bin-packing) | `cargo add bin-packing@0.8` |
| [Node.js 18+](bindings/node) | `npm install @0xdoublesharp/bin-packing` |
| [WebAssembly](bindings/wasm) | `npm install @0xdoublesharp/bin-packing-wasm` |

## Fit four panels on one sheet

Save as `panels.cjs` and run `node panels.cjs`. Four 300 mm panels plus
three 3 mm blade gaps (`kerf`) fill the width. Lock rotation to preserve grain.

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')
const problem = {
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3, cost: 45 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}
const { solution, stock_indices, demand_indices } =
  solve2dIndexed(problem, { algorithm: 'guillotine' })
console.log(solution.sheet_count, solution.total_cost, solution.unplaced.length) // 1 45 0
```

Each guillotine cut crosses the whole piece. Check `unplaced` before
ordering. Draw `placements` at `(x, y)`. Indices distinguish repeated names.

## Choose a solver

The bird names identify the packing tasks. Call the functions below with your
stock and parts list. For lengths, use one unit throughout the job.

| Solver | How it packs |
| --- | --- |
| ![Harrier](docs/solvers/harrier.png) | **Harrier** · **1D bars** — `solve1d` / `solve_1d` groups cuts by length, allowing for end trim and blade width. For repeated orders it can find a pattern to run on many bars. For a nearly empty last bar it can try redistributing three bars of cuts onto two. |
| ![Kestrel](docs/solvers/kestrel.png) | **Kestrel** · **2D sheets** — `solve2dIndexed` / `solve_2d_indexed` keeps each panel tied to its source row. The solver tries layouts such as MaxRects and Skyline. For repeated panels it can use modular arithmetic to bound the space that must stay empty. |
| ![Condor](docs/solvers/condor.png) | **Condor** · **3D boxes** — `solve3d` / `solve_3d` checks permitted rotations and can mix layers of different depths. Ten 2 × 3 × 4 boxes fill a 5 × 6 × 8 bin with layers of depth 2 and 3. A grid with one orientation holds at most eight. |
| ![Osprey](docs/solvers/osprey.png) | **Osprey** · **Irregular strips** — Rust’s `solve_irregular_strip` matches complementary edges and can move a part while sliding its neighbors closer. For general nesting, `solveIrregular` / `solve_irregular` fits contours around holes and defects with spacing and rotation limits. |

### How many sheets are enough?

Nine 1 × 4 panels have the same area as a 6 × 6 sheet. Even with zero
kerf and 90° rotation, only eight fit. Kestrel's illustration shows one
arrangement. The [remainder calculation](crates/bin-packing/src/two_d/regular.rs)
proves that at least four square units must stay empty.

For bars and sheets, `auto` compares strategies by missing parts, stock
count, waste, then cost. To prioritize price, use `solve2dOptimized` with
`objective: 'total_cost'`.

Heuristics can use extra stock. `solve2dRefined` sets `count_optimal`
when all parts fit and the sheet count matches a lower bound.
[Examples](bindings/test/docs-examples.cjs) cover staged cuts and truck loading.

## Formal verification and coverage

[![Coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)](.github/workflows/coverage.yml)
[![Rust coverage](https://img.shields.io/badge/Rust_0.8.1-99.52%25_lines_%C2%B7_99.30%25_branches-brightgreen)](scripts/check-coverage.py)
[![Lean](https://img.shields.io/badge/proofs-Lean-6554a4)](proofs)

Lean checks layout certificates and selected Rust calculations for bounds,
trim, and area. CI requires 99.1% line and branch coverage in production Rust.

## Material use and solve time

Bin Packing finished all 106 synthetic jobs.
[PackingSolver](https://github.com/fontanf/packingsolver) finished 105.
On those 105, Bin Packing used less material on 20, tied on 69,
and used more on 16.

![Material use](docs/benchmark-material.svg)
![Median speed ratios](docs/benchmark-speed.svg)

[Benchmarks](scripts/release_graphics.py) used one worker, one warm-up, and five
alternating trials. Medians include Python binding overhead but exclude startup
and validation. At 2×, Bin Packing took half the time.

## Moving from 0.7

Use [Cut Planning](https://github.com/0xdoublesharp/cut-planning) for
`plan1dCuts`, `plan2dCuts`, and `plan2dSawCuts`.
Pass `{ problem, layouts: solution.layouts, stock_indices, demand_indices }`
to the saw planner.

## Contributing

[Open an issue](https://github.com/0xdoublesharp/bin-packing/issues/new/choose)
with a small input, options, and expected result. Add a regression test
for fixes. Report speedups on identical inputs. Run `./scripts/check-quality.sh`
before opening a pull request.

[Checks](AGENTS.md) · [Releasing](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md)
