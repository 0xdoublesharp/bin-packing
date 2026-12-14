# @0xdoublesharp/bin-packing-wasm

Use the full solver or load just one dimension in a browser, worker or Node.js.
TypeScript declarations are included.

```sh
npm install @0xdoublesharp/bin-packing-wasm
```

```js
import init, { solve2dIndexed } from '@0xdoublesharp/bin-packing-wasm/two-d/web'

await init()
const { solution } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}, { algorithm: 'guillotine' })
console.log(solution.sheet_count) // 1
```

Choose the root, `/one-d`, `/two-d`, `/three-d` or `/irregular`. Import that
path directly with a WASM-aware bundler, append `/web` for the async
initializer above, or append `/nodejs` for synchronous Node.js loading.

Starting with 0.8, import cut sequencing from
[`@0xdoublesharp/cut-planning-wasm`](https://github.com/0xdoublesharp/cut-planning).
Use its `/planning/web` build when you already have the layout.

[Browser example](https://github.com/0xdoublesharp/bin-packing/blob/main/bindings/test/package-browser.cjs) · [Native Node.js](https://www.npmjs.com/package/@0xdoublesharp/bin-packing) · [Material and speed](https://github.com/0xdoublesharp/bin-packing#material-use-and-solve-time)
