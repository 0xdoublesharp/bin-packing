# @0xdoublesharp/bin-packing-wasm

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Recalculate a layout as you edit a design.** Run the Rust solvers in a
browser or worker without uploading the parts list. Includes TypeScript
types and Node.js 18+ support.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** packs bars with trim and kerf. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** keeps panel grain aligned. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes box orientations across layers. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** nests parts around holes and defects. |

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

- Check `exact` on `solve1d` for a proven count.
- Set `guillotine_required: true` for through cuts. Keep indices for repeated labels.
- Set `allowed_rotations` in `solve3d`.
- Use `solve2dCandidates` for up to 1,048,576 rectangles.
- Use `solveIrregular` with `objective: 'open_dimension_x'` for rolls. Try
  `max_states: 200000` for tighter nests. Check `feasible` and `unplaced_quantities`.

Run large jobs in a worker to keep the page responsive.

## Builds

Use all solvers or select `/one-d`, `/two-d`, `/three-d`, or `/irregular`.
Append `/web` for browsers or `/nodejs` for Node. Omit the suffix for
WASM-aware bundlers.

For a saw schedule, pass the indexed sheet layout to
[Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning-wasm).
Use `/planning/web` to schedule an existing layout.

[Benchmarks](https://github.com/0xdoublesharp/bin-packing#material-use-and-solve-time)
