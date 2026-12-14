<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

Pack bars, sheets, boxes and irregular shapes in Rust, Node.js or a browser.
Use the same problem data across runtimes. A solution reports placements,
unused material and any unplaced parts.

[API reference](https://docs.rs/bin-packing) · [Examples](crates/bin-packing/tests/public_examples.rs) · [Releases](https://github.com/0xdoublesharp/bin-packing/releases)

## Choose a package

| Runtime | Install | Start here |
| --- | --- | --- |
| Rust | `cargo add bin-packing@0.8` | [Rust examples](crates/bin-packing/tests/public_examples.rs) |
| Node.js | `npm install @0xdoublesharp/bin-packing` | [Native package](bindings/node/README.md) |
| Browser, worker or Node.js | `npm install @0xdoublesharp/bin-packing-wasm` | [WebAssembly package](bindings/wasm/README.md) |

## Fit four panels on one sheet

Four 300 mm panels and three 3 mm blade gaps use all 1,209 mm of the sheet.
The indexed solver keeps the original stock and demand rows even when labels repeat.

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

For stock lengths use `solve1d`. For cartons use `solve3d`. For contours
use `solveIrregular`. See [runnable examples](bindings/test/docs-examples.cjs)
and the [TypeScript declarations](bindings/node/wrapper.d.ts).

## Material use and solve time

We ran Bin Packing and [PackingSolver](https://github.com/fontanf/packingsolver)
on 106 synthetic jobs. On the 105 both completed, Bin Packing used less
material on 20 jobs, the same amount on 69 and more on 16. It had a
shorter median solve time in each workload.

![Jobs using less, equal or more material and totals by workload](docs/benchmark-material.svg)
![Median speed ratios for all paired jobs and for jobs with equal material use](docs/benchmark-speed.svg)

<details>
<summary>How to read and reproduce the results</summary>

Bars, sheets and boxes count stock units. Irregular shapes use metres of strip.
The rightmost speed column compares only jobs with equal material use.
A ratio of 2× means Bin Packing took half the time.

Each job ran once to warm up and five times per solver in alternating order
with one worker. PackingSolver used its sequential, non-anytime mode.
Times cover the Rust solve and PackingSolver’s Python optimization call,
including binding overhead. Startup and independent layout checks are
excluded. We report the median of per-job time ratios. Search budgets,
hardware and part mix affect the results.

[Stock cases](scripts/release_bench.py) · [Strip cases](scripts/release_strip.py) · [Run the comparison](scripts/release_graphics.py)

</details>

## Moving from 0.7

Version 0.8 moves machine schedules, CNC routing and physical offcut reuse
to [Cut Planning](https://github.com/0xdoublesharp/cut-planning).
Keep solver imports here. Move `plan1dCuts`, `plan2dCuts` and `plan2dSawCuts`
to `@0xdoublesharp/cut-planning` or `@0xdoublesharp/cut-planning-wasm`.
Pass the indexed result above to the saw planner with
`{ problem, layouts: solution.layouts, stock_indices, demand_indices }`.

Rust applications can import both crates or retain the old module paths
using a dependency alias.

```toml
[dependencies]
bin-packing = { package = "cut-planning", version = "0.1", features = ["three-d", "irregular", "parallel"] }
```

[Checks](AGENTS.md) · [Release operations](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md) · [MIT license](LICENSE)
