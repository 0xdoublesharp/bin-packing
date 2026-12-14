<img src="docs/bin-packing.png" width="132" align="right" alt="Bin Packing chipmunk">

# Bin Packing

[![CI](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/0xdoublesharp/bin-packing/actions/workflows/checks.yml)
[![crate](https://img.shields.io/crates/v/bin-packing)](https://crates.io/crates/bin-packing)
[![npm](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing)
[![WASM](https://img.shields.io/npm/v/@0xdoublesharp/bin-packing-wasm?label=wasm)](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm)
[![docs](https://docs.rs/bin-packing/badge.svg)](https://docs.rs/bin-packing)
[![MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

Pack bars, sheets, boxes, and irregular shapes. Get placements, waste, and unplaced parts.

| Quick start | Install |
| --- | --- |
| [Rust 1.99+](crates/bin-packing/README.md) | `cargo add bin-packing@0.8` |
| [Node.js 18+](bindings/node/README.md) | `npm install @0xdoublesharp/bin-packing` |
| [Browser, worker, or Node.js](bindings/wasm/README.md) | `npm install @0xdoublesharp/bin-packing-wasm` |

## Fit four panels on one sheet

Four 300 mm panels and three 3 mm blade gaps use all 1,209 mm.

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

Indices preserve source rows when labels repeat.

## Formal verification and coverage

[![Coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg?branch=main)](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml)
[![Rust coverage](https://img.shields.io/badge/Rust_0.8.0-97.38%25_lines_%C2%B7_90.59%25_branches-brightgreen)](scripts/check-coverage.py)
[![Lean](https://img.shields.io/badge/proofs-Lean-6554a4)](proofs)

[Lean checks](scripts/check-proofs.sh) verify layout certificates and selected
Rust calculations for bounds, trim, and area. Heuristics can be suboptimal.
CI checks production Rust with all features against 97% line and 90% branch coverage.

## Material use and solve time

Bin Packing and [PackingSolver](https://github.com/fontanf/packingsolver)
both finished 105 of 106 synthetic jobs. On those jobs, Bin Packing used
less material on 20, the same on 69, and more on 16.

![Stock units and strip length by workload](docs/benchmark-material.svg)
![Median speed ratios overall and at equal material use](docs/benchmark-speed.svg)

[Reproduce](scripts/release_graphics.py) with one worker, one warm-up,
and five alternating trials per solver. Ratios compare per-job medians including
Python binding overhead, excluding startup and validation. A 2× ratio
means Bin Packing took half the time.

## Moving from 0.7

Move `plan1dCuts`, `plan2dCuts`, and `plan2dSawCuts` to
[Cut Planning](https://github.com/0xdoublesharp/cut-planning)
(`@0xdoublesharp/cut-planning` or its `-wasm` build). Pass
`{ problem, layouts: solution.layouts, stock_indices, demand_indices }`
to `plan2dSawCuts`. To keep Rust module paths, alias the crate.

```toml
[dependencies]
bin-packing = { package = "cut-planning", version = "0.1", features = ["three-d", "irregular", "parallel"] }
```

[Checks](AGENTS.md) · [Releasing](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md)
