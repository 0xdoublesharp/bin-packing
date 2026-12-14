# @0xdoublesharp/bin-packing-wasm

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Preview layouts in a browser or worker without uploading parts to a server.
Includes TypeScript types and Node.js 18+ builds.

```sh
npm install @0xdoublesharp/bin-packing-wasm
```

## Fit four panels in the browser

Use a bundler or import map. Serve the `.wasm` beside its loader and initialize once.

```js
import init, { solve2dIndexed } from '@0xdoublesharp/bin-packing-wasm/two-d/web'

await init()
const { solution } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
})
console.log(solution.sheet_count, solution.unplaced.length) // 1 0
```

Three blade gaps (`kerf`) consume 9 mm. Draw each layout's `placements` using
`x`, `y`, `width`, and `height`. Check `unplaced` for missing parts.

## Choose a build

Use all solvers or select `/one-d` (bars), `/two-d` (sheets), `/three-d` (boxes),
or `/irregular` (contours). Append `/web` as above, omit it for WASM-aware
bundlers, or use `require('@0xdoublesharp/bin-packing-wasm/two-d/nodejs')`.

[Examples and Lean proofs](https://github.com/0xdoublesharp/bin-packing)
