# @0xdoublesharp/bin-packing-wasm

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Recalculate a layout as you edit a design.** Run the Rust solvers in a
browser or worker without uploading the parts list. Includes TypeScript
types and Node.js 18+ support.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** fits cuts on boards or tubing, allowing for trim and blade width. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** fits panels on plywood while preserving grain direction. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes layers and orientations to fit more boxes in a container. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Irregular nesting** fits curved parts around holes and defects. |

## Fit four panels in the browser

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

## Solver options

- `solve1d` can try fitting three bars of cuts onto two. Check `exact` for a proven count.
- Set `guillotine_required: true` for through cuts. Keep both index arrays for repeated labels.
- Limit box orientations with `allowed_rotations` in `solve3d`.
- Check `unplaced_quantities` after `solveIrregular`. Osprey strip search is Rust-only.

## Builds

Use all solvers or select `/one-d`, `/two-d`, `/three-d`, or `/irregular`.
Append `/web` for browsers or `/nodejs` for Node. Omit the suffix for
WASM-aware bundlers.

For a saw schedule, pass the indexed sheet layout to
[Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning-wasm).
Its `/planning/web` build can schedule an existing layout without loading
the packing solver again.

[Examples and benchmarks](https://github.com/0xdoublesharp/bin-packing)
