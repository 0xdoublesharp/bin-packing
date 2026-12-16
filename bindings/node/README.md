# @0xdoublesharp/bin-packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Quote a job from a parts list.** Get material costs, waste, and a layout
for each piece of stock. Run native Rust solvers in Node.js 18+ with TypeScript types.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** packs bars with trim and kerf. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** keeps panel grain aligned. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes box orientations across layers. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Osprey** nests parts around holes and defects. |

## Quote four panels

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

## Solver options

- Check `exact` on `solve1d` for a proven count.
- Set `guillotine_required: true` for through cuts. Keep indices for repeated labels.
- Set `allowed_rotations` in `solve3d`.
- Use `solve2dCandidates` for up to 1,048,576 rectangles.
- Use `solveIrregular` with `objective: 'open_dimension_x'` for rolls. Try
  `max_states: 200000` for tighter nests. Check `feasible` and `unplaced_quantities`.

For bars and sheets, `auto` ranks by missing parts, stock count, waste, then cost.
For saw or CNC sequences, pass layouts to [Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning).

Keep optional dependencies for macOS, Windows, or glibc Linux (x64/ARM64).
Elsewhere use [WASM](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm).

[Benchmarks](https://github.com/0xdoublesharp/bin-packing#material-use-and-solve-time)
