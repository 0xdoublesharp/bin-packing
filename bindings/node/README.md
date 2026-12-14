# @0xdoublesharp/bin-packing

Pack linear stock, sheets, boxes and irregular shapes in Node.js. Leave optional
dependencies enabled for automatic selection of the native binary on macOS,
glibc Linux or Windows, on x64 or ARM64. TypeScript declarations are included.

```sh
npm install @0xdoublesharp/bin-packing
```

```js
const { solve2dIndexed } = require('@0xdoublesharp/bin-packing')
const { solution } = solve2dIndexed({
  sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
  demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
}, { algorithm: 'guillotine' })
console.log(solution.sheet_count) // 1
```

Starting with 0.8, import cut sequencing from
[`@0xdoublesharp/cut-planning`](https://github.com/0xdoublesharp/cut-planning).

[Examples](https://github.com/0xdoublesharp/bin-packing/blob/main/bindings/test/docs-examples.cjs) · [WebAssembly](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm) · [Material and speed](https://github.com/0xdoublesharp/bin-packing#material-use-and-solve-time)
