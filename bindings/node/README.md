# @0xdoublesharp/bin-packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Quote materials and lay out parts in Node.js 18+ with TypeScript types.
Keep optional dependencies for macOS, Windows, or glibc Linux (x64/ARM64).
Elsewhere use [WASM](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm).

```sh
npm install @0xdoublesharp/bin-packing
```

Save as `quote.cjs` and run `node quote.cjs`.

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')
const { solution, demand_indices } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3, cost: 45 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
})
console.log(solution.total_cost, solution.unplaced.length) // 45 0
console.log(demand_indices[0]) // [0, 0, 0, 0]
```

Four panels from row 0 plus three 3 mm blade gaps (`kerf`) fill one sheet.
Check `unplaced` before quoting. Draw `solution.layouts[0].placements`.

Use `solve1d` for bars, `solve3d` for boxes, and `solveIrregular` for contours.

[Examples, benchmarks, and contributing](https://github.com/0xdoublesharp/bin-packing)
