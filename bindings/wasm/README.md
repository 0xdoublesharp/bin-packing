# @0xdoublesharp/bin-packing-wasm

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

Pack bars, sheets, boxes, and irregular shapes in browsers, workers, or Node.js 18+.
TypeScript declarations are included.

```sh
npm install @0xdoublesharp/bin-packing-wasm
```

## Pack a sheet in a browser

```js
import init, { solve2dIndexed } from '@0xdoublesharp/bin-packing-wasm/two-d/web'

await init()
const { solution } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}, { algorithm: 'guillotine' })

console.log(solution.sheet_count, solution.unplaced.length) // 1 0
```

## Choose a build

Import all solvers or select `/one-d`, `/two-d`, `/three-d`,
or `/irregular`. Add a loader suffix as needed.

| Suffix | Loading |
| --- | --- |
| `/web` | Use a bundler or import map. Serve the adjacent `.wasm` file and call `await init()` once. |
| `/nodejs` | Load synchronously with `require('@0xdoublesharp/bin-packing-wasm/two-d/nodejs')`. |
| None | Use a WebAssembly-aware bundler. |

[Browser example](https://github.com/0xdoublesharp/bin-packing/blob/main/bindings/test/package-browser.cjs) · [Native Node.js](https://www.npmjs.com/package/@0xdoublesharp/bin-packing) · [Cut planning in 0.8](https://github.com/0xdoublesharp/bin-packing#moving-from-07)
