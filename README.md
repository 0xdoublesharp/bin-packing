<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

[![CI](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml/badge.svg)](.github/workflows/checks.yml)
[![crate](https://img.shields.io/crates/v/bin-packing)](https://crates.io/crates/bin-packing)
[![npm](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing)
[![WASM](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing-wasm?label=wasm)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm)
[![docs](https://docs.rs/bin-packing/badge.svg)](https://docs.rs/bin-packing)
[![MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

**Know what to buy before you make the first cut.**

Give Bin Packing a parts list and the stock you have on hand. Get a layout
you can draw, a material cost for your quote, and a list of anything that
didn't fit. Run the same Rust solvers on a server or in a browser, so
designs can stay on the device where you made them.

## Choose a solver

| Solver | What you can do |
| --- | --- |
| ![Harrier](docs/solvers/harrier.png) | **Harrier** fits cuts on boards or tubing, allowing for trim and blade width. It can try rearranging three boards of cuts to fit on two. |
| ![Kestrel](docs/solvers/kestrel.png) | **Kestrel** fits panels on plywood while preserving grain direction. Choose layouts you can cut all the way across with a panel saw. |
| ![Condor](docs/solvers/condor.png) | **Condor** mixes layers and orientations to fit more boxes in a container. Ten 2 × 3 × 4 boxes fill a 5 × 6 × 8 bin in two layers. A grid with one orientation holds at most eight. |
| ![Osprey](docs/solvers/osprey.png) | **Osprey** matches complementary edges to nest parts on a roll. The Rust strip solver can move one part and slide its neighbors closer to use less fabric. |

## Get started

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

## Solver entry points

Use the same length unit throughout a job. For repeated labels, keep the
source indices from the indexed sheet solver.

| Task | JavaScript | Rust |
| --- | --- | --- |
| Bars | `solve1d` | `solve_1d` |
| Sheets | `solve2dIndexed` | `solve_2d_indexed` |
| Boxes | `solve3d` | `solve_3d` |
| General nesting with holes and defects | `solveIrregular` | `solve_irregular` |
| Fixed-width strips | Rust only | `solve_irregular_strip` |

### Irregular orders

Check `feasible` and `unplaced_quantities` before using a nest. A partial
result can mean the search ran out of candidates. Through 64 copies, the
solver searches contacts and can improve a layout with a beam. Larger orders
use `native_irregular_frontier`. It tries positions along exposed edges,
inside corners and holes, checks nearby material with a spatial index and
reuses complete sheet patterns while inventory permits. Open dimensions
allow one sheet and use `max_states` for alternative starting orientations.
On rectangular strips without defects, a larger budget also lets the solver
slide stepped and sloping edges together. Try `max_states = 200000` for a
more thorough search. For 65–128 pieces with up to 32 orientations in total,
the solver can also relocate parts that determine strip length. It keeps the
original layout unless a shorter one passes the geometry checks.
The [comparison script](scripts/compare-production-nesting.py) checks
unseen polygon families against PackingSolver and Sparrow.

| Input | Limit |
| --- | --- |
| Order | 1,000,000 pieces across 10,000 demand rows |
| Stock | 64 types, 256 defects per type, 10,000 placements per sheet |
| Part or stock shape | 16 components, 256 holes per component, 8,192 source points |
| Boundary | 2,048 vertices or curve segments including approximation |
| Prepared geometry | 262,144 vertices across sources and defects, 2,097,152 across oriented demands |
| Coordinates and spacing | Absolute source coordinates and gaps up to 1,000,000 units |
| Orientation | Up to 128 samples per row including reflections |

Use local coordinates and a consistent unit. Curves support lines and
circular arcs. Approximation tolerance affects fit. Rotation intervals
are sampled. The result lists every placement, so large orders also
need memory for serialization.

The separate Cut Planning library routes polygon nests on a nonnegative
integer grid. Curves and off-grid transforms need a separate machining
workflow. Rectangular candidate search and directional spacing accept
1,048,576 pieces, 64 rows and 32 stock types. Above 512 pieces the
shortlist uses repeated bands and shelves, and directional spacing uses
shelves. Staged cutting accepts 128 parts. The separate constrained
rectangle solver accepts 512 parts.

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
