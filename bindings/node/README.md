# @0xdoublesharp/bin-packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Turn a parts list into a material quote and layout in Node.js 18+.
Includes TypeScript types. Keep optional dependencies enabled for macOS,
Windows, or glibc Linux (x64/ARM64). On other platforms use
[WASM](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm).

```sh
npm install @0xdoublesharp/bin-packing
```

## Fit four panels on one sheet

Save as `quote.cjs` and run `node quote.cjs`. Dimensions are in mm.

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')
const { solution, demand_indices } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3, cost: 45 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
})
console.log(solution.total_cost, solution.unplaced.length) // 45 0
console.log(demand_indices[0]) // [0, 0, 0, 0]
```

Three blade gaps (`kerf`) use 9 mm. All four panels come from row 0.
Check `unplaced` before quoting. Draw `solution.layouts[0].placements`.

Use `solve1d` for bars, `solve3d` for boxes, and `solveIrregular` for contours.

[Examples](https://github.com/0xdoublesharp/bin-packing/blob/main/bindings/test/docs-examples.cjs) · [Lean proofs](https://github.com/0xdoublesharp/bin-packing#formal-verification-and-coverage)
