<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

[![CI](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml/badge.svg)](.github/workflows/checks.yml)
[![crate](https://img.shields.io/crates/v/bin-packing)](https://crates.io/crates/bin-packing)
[![npm](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing)
[![WASM](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing-wasm?label=wasm)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm)
[![docs](https://docs.rs/bin-packing/badge.svg)](https://docs.rs/bin-packing)
[![MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

**Turn a parts list into a material quote and a layout you can draw.**

Quote a cut list, preview a CAD nest, or plan a truckload. Set stock prices,
inventory, and rotation rules. Get placements, costs, and missing quantities
back. Run offline in a browser, use native Node.js, or embed selected Rust
modules. [Compare material use and speed](#material-use-and-solve-time).

## Choose a solver

| Solver | Use case and entry points |
| --- | --- |
| ![Harrier](docs/solvers/harrier.png) | **Harrier** fits cuts on boards or tubing with trim and blade width. `solve1d` / `solve_1d` |
| ![Kestrel](docs/solvers/kestrel.png) | **Kestrel** packs panels with grain and through-cut constraints. Try `solve2dCandidates` for alternatives. `solve2dIndexed` / `solve_2d_indexed` |
| ![Condor](docs/solvers/condor.png) | **Condor** mixes orientations to fit ten 2 × 3 × 4 boxes in a 5 × 6 × 8 bin. A single-orientation grid holds eight. `solve3d` / `solve_3d` |
| ![Osprey](docs/solvers/osprey.png) | **Osprey** nests brackets and curved parts on sheets or rolls. Fit parts inside holes and avoid defects. `solveIrregular` / `solve_irregular` |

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

Check `unplaced` before ordering. Draw `placements` at `(x, y)`.
`stock_indices[i]` and `demand_indices[i][j]` identify the source rows
for sheet `i` and placement `j`, even with repeated labels.

Use one length unit per job. Irregular contours accept fractional lengths.

## Choose what to minimize

For bars and sheets, `auto` ranks layouts by missing parts, stock count,
waste, then cost. To prioritize price, call
`solve2dOptimized({ packing: problem }, { objective: 'total_cost' })`.
For through cuts set `guillotine_required: true`.
[Examples](bindings/test/docs-examples.cjs)
cover staged saw cuts, loading order, and axle limits.

Check `count_optimal` on `solve2dRefined` for a proven minimum sheet count.
Heuristics can use extra stock.

## Nest irregular parts

Describe each outline and hole with polygons, circles, or closed chains of
lines and circular arcs. Set `curve_tolerance` for chord error, and
`item_spacing`, `bin_spacing`, and `defect_spacing` for separate clearances.
Rotation defaults to 0°. Equal endpoints specify an exact angle. Intervals
are sampled. To draw a placement, reflect local X if `mirrored`, rotate
counterclockwise about the origin, then translate by `(x, y)`.

- **Sheets** use `bin_count` by default. Above 64 copies the solver checks
  nearby parts with a spatial index and reuses patterns while stock lasts.
- **Rolls** use one maximum rectangle and `objective: 'open_dimension_x'`
  to minimize `used_width` at fixed height. Start with the default 4,096
  improvement states. Try `max_states: 200000` for a final quote. On eligible
  defect-free strips with 65–128 pieces and at most 32 orientations in total,
  the solver can move parts that set the strip length and recheck the fit.

Check `feasible` and `unplaced_quantities`. A partial result can mean the
search ran out of candidates. Rust also offers `validate_irregular` and
a [two-sided strip search](https://docs.rs/bin-packing/latest/bin_packing/irregular/)
for smaller jobs, `solve_irregular_strip`.

## Size limits

| Operation | Input limits |
| --- | --- |
| Irregular nesting | 1,000,000 pieces, 10,000 demand rows, 10,000 placements per sheet |
| Irregular stock | 64 types, 256 defects each |
| Shape | 16 components, 256 holes per component, 8,192 source points, 2,048 vertices per boundary after approximation |
| Geometry | 262,144 prepared source and defect vertices, 2,097,152 oriented vertices, 128 orientations per row |
| Coordinates and gaps | Up to 1,000,000 units in magnitude |
| Rectangle candidates and directional spacing | 1,048,576 pieces, 64 rows, 32 stocks |
| Constrained rectangles / staged cutting | 512 / 128 pieces |

Above 512 rectangles, candidates use bands and shelves. Directional spacing
uses shelves. Budget memory for every placement and its serialized form.

## Formal verification and coverage

[![Coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)](.github/workflows/coverage.yml)
[![Rust coverage](https://img.shields.io/badge/Rust_0.8.2-99.47%25_lines_%C2%B7_99.20%25_branches-brightgreen)](scripts/check-coverage.py)
[![Lean](https://img.shields.io/badge/proofs-Lean-6554a4)](proofs)

Lean checks layout certificates and selected Rust calculations for bounds,
trim, and area. CI requires 99.1% line and branch coverage in production Rust.

## Material use and solve time

### Large irregular orders

Across 36 synthetic polygon orders, Bin Packing used **0.81% more
strip area** than [Sparrow](https://pypi.org/project/spyrrow/). Median
solve times were **194 ms vs 2.21 s**. With two seconds of restarts, total area
was within 0.01% of Sparrow’s. Bin Packing won 17 orders and Sparrow won 19.

| Mixed subset (12 orders, 87–109 parts each) | Median solve | Total strip area |
| --- | ---: | ---: |
| Bin Packing | 244 ms | 606,370 |
| Sparrow (spyrrow 0.10.0) | 2,204 ms | 594,621 |
| PackingSolver 0.1.1438 | 2,010 ms | 771,797 |

The [strip benchmark](scripts/compare-production-nesting.py) used quarter
turns, zero gap, and independent GEOS checks. Area sums fixed
height times used width. On an Apple M2, we took the median of three
200,000-state runs per order. Competitors ran once with soft two-second
limits. Use `--challenge --max-states 200000` for the table or `--timed`
for restarts. Results depend on geometry and clearance.

### Four solver families

Bin Packing finished all 106 synthetic jobs.
[PackingSolver](https://github.com/fontanf/packingsolver) finished 105.
On those 105, Bin Packing used less stock on 20, tied on 69, and used
more on 16.

![Material use](docs/benchmark-material.svg)
![Median speed ratios](docs/benchmark-speed.svg)

This [separate benchmark](scripts/release_graphics.py) used one worker,
one warm-up, and five alternating trials. Times include Python binding
overhead and exclude startup and validation. At 2×, Bin Packing took half
the time.

## From packing to cutting

Use [Cut Planning](https://github.com/0xdoublesharp/cut-planning) for
`plan1dCuts`, `plan2dCuts`, and `plan2dSawCuts`.
Pass `{ problem, layouts: solution.layouts, stock_indices, demand_indices }`
to the saw planner. Polygon routing requires nonnegative integer coordinates.

## Contributing

[Open an issue](https://github.com/0xdoublesharp/bin-packing/issues/new/choose)
with input, options, and expected result. Include regression tests for fixes.
Run `./scripts/check-quality.sh` before submitting.

[Checks](AGENTS.md) · [Releasing](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md)
