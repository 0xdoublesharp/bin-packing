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

## Choose a solver

| Solver | How it packs |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** · `solve1d` groups cuts on bars, allowing for trim and blade width. It can rearrange cuts from three bars to fit two. Check `exact` for a proven bar count. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** · `solve2dIndexed` fits rectangles on sheets. Set `guillotine_required: true` for cuts that cross the whole piece. Keep both index arrays when labels repeat. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** · `solve3d` can mix layers of boxes in different orientations. Use `allowed_rotations` to restrict which faces can be upright. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** · Rust’s strip search slides groups of irregular parts together. In JavaScript, use `solveIrregular` for general nesting with holes, curved edges and spacing. Check `unplaced_quantities`. |

For bars and sheets, `auto` favors placing all parts, then using fewer
stock pieces, then reducing waste and cost. For saw or CNC sequences,
pass layouts to [Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning).

[Examples, benchmarks, and contributing](https://github.com/0xdoublesharp/bin-packing)
