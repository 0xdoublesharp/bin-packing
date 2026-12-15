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

## Builds

Use all solvers or select `/one-d`, `/two-d`, `/three-d`, or `/irregular`.
Append `/web` for browsers or `/nodejs` for Node. Omit the suffix for
WASM-aware bundlers.

[Examples, benchmarks, and contributing](https://github.com/0xdoublesharp/bin-packing)
