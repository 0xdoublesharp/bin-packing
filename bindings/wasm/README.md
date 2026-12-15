# @0xdoublesharp/bin-packing-wasm

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Pack bars, panels, boxes, or contours locally in browsers, workers, or
Node.js 18+. Includes TypeScript types.

```sh
npm install @0xdoublesharp/bin-packing-wasm
```

Use a bundler or import map. Serve `.wasm` beside its loader. Initialize once.

```js
import init, { solve2dIndexed } from '@0xdoublesharp/bin-packing-wasm/two-d/web'

await init()
const { solution } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
})
console.log(solution.sheet_count, solution.unplaced.length) // 1 0
```

Four panels plus three 3 mm gaps (`kerf`) fill the sheet. Check `unplaced`
and draw each placement at `(x, y)` using its `width` and `height`.

## Choose a solver

| Solver | How it packs |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** · `solve1d` groups cuts on bars, allowing for trim and blade width. It can rearrange cuts from three bars to fit two. Check `exact` for a proven bar count. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** · `solve2dIndexed` fits rectangles on sheets. Set `guillotine_required: true` for cuts that cross the whole piece. Keep both index arrays when labels repeat. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** · `solve3d` can mix layers of boxes in different orientations. Use `allowed_rotations` to restrict which faces can be upright. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** · Rust’s strip search slides groups of irregular parts together. In JavaScript, use `solveIrregular` for general nesting with holes, curved edges and spacing. Check `unplaced_quantities`. |

## Builds

Use all solvers or select `/one-d`, `/two-d`, `/three-d`, or `/irregular`.
Append `/web` for browsers or `/nodejs` for Node. Omit the suffix for
WASM-aware bundlers.

For a saw schedule, pass the indexed sheet layout to
[Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning-wasm).
Its `/planning/web` build can schedule an existing layout without loading
the packing solver again.

[Examples, benchmarks, and contributing](https://github.com/0xdoublesharp/bin-packing)
