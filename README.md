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

## Material use and solve time

![Material used by each solver on jobs both completed](docs/benchmark-material.svg)
![Relative solve speed across the same benchmark suites](docs/benchmark-speed.svg)

[Checks](AGENTS.md) · [Release operations](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md) · [MIT license](LICENSE)
