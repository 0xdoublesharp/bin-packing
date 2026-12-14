# @0xdoublesharp/bin-packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Pack bars, sheets, boxes, and contours in Node.js 18+. Includes TypeScript types.
Keep optional dependencies enabled for the native binary on
macOS, glibc Linux, or Windows (x64 and ARM64). For other platforms use
[WebAssembly](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm).

```sh
npm install @0xdoublesharp/bin-packing
```

## Pack a sheet

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')

const { solution, demand_indices } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}, { algorithm: 'guillotine' })

console.log(solution.sheet_count, solution.unplaced.length) // 1 0
console.log(demand_indices[0]) // [0, 0, 0, 0]
```

Indices distinguish rows with repeated labels.
For bars, boxes, and contours use `solve1d`, `solve3d`, and `solveIrregular`.

[Examples](https://github.com/0xdoublesharp/bin-packing/blob/main/bindings/test/docs-examples.cjs) · [Cut planning in 0.8](https://github.com/0xdoublesharp/bin-packing#moving-from-07)
