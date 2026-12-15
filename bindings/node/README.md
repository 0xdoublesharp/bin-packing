# @0xdoublesharp/bin-packing

![Rust coverage](https://github.com/0xdoublesharp/bin-packing/actions/workflows/coverage.yml/badge.svg)

**Quote a job from a parts list.** Get material costs, waste, and a layout
for each piece of stock. Run native Rust solvers in Node.js 18+ with TypeScript types.

| Solver | What you can do |
| --- | --- |
| ![Harrier](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/harrier.png) | **Harrier** fits cuts on boards or tubing, allowing for trim and blade width. |
| ![Kestrel](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/kestrel.png) | **Kestrel** fits panels on plywood while preserving grain direction. |
| ![Condor](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/condor.png) | **Condor** mixes layers and orientations to fit more boxes in a container. |
| ![Osprey](https://raw.githubusercontent.com/0xdoublesharp/bin-packing/main/docs/solvers/osprey.png) | **Irregular nesting** fits curved parts around holes and defects. |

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

- `solve1d` can try fitting three bars of cuts onto two. Check `exact` for a proven count.
- Set `guillotine_required: true` for through cuts. Keep both index arrays for repeated labels.
- Limit box orientations with `allowed_rotations` in `solve3d`.
- Check `unplaced_quantities` after `solveIrregular`. Osprey strip search is Rust-only.

For bars and sheets, `auto` favors placing all parts, then using fewer
stock pieces, then reducing waste and cost. For saw or CNC sequences,
pass layouts to [Cut Planning](https://www.npmjs.com/package/@0xdoublesharp/cut-planning).

Keep optional dependencies for macOS, Windows, or glibc Linux (x64/ARM64).
Elsewhere use [WASM](https://www.npmjs.com/package/@0xdoublesharp/bin-packing-wasm).

[Examples and benchmarks](https://github.com/0xdoublesharp/bin-packing)
