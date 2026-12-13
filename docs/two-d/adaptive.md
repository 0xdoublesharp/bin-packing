# Adaptive rectangular packing

Choose how much work to spend on a smaller sheet count. The Rust functions
live in `two_d::adaptive`. The JavaScript functions are available in native
Node.js, combined WebAssembly, and 2D-only WebAssembly.

| Goal | Rust | JavaScript | What one candidate buys |
| --- | --- | --- | --- |
| Try individual algorithms | `solve_2d_adaptive` | `solve2dAdaptive` | One construction |
| Try more cutting directions and seeds | `solve_2d_restarted` | `solve2dRestarted` | One full default solver pass |
| Try to remove a sheet from a through-cut layout | `solve_2d_refined` | `solve2dRefined` | One full pass, with extra work on eligible jobs |

All three return a `solution` and a `lower_bound`. Every complete layout
needs at least that many sheets. For example, a bound of 3 and
a complete layout on 4 sheets leave one possible sheet saving. A complete
layout on 3 sheets proves the minimum and sets `count_optimal` to true.
A partial layout never proves a minimum. The bound counts sheets, while
`candidates_run` counts search attempts.

The [benchmark report](../experiments/2026-12-12-plywood-and-general-packing.md)
uses **𝄪 Kestrel** for one ordinary `solve_2d` pass, **𝄪 Merlin** and
**𝄪 Peregrine** for restarted search with up to 2 and 8 passes, respectively,
and **𝄪 Goshawk** for refined search with up to 8 passes. These names identify
benchmark configurations. Use the functions and options above in code.

## Trying individual algorithms

`two_d::adaptive::solve_2d_adaptive` first tries the
[geometric shortcuts](auto.md#geometric-shortcuts).
A successful construction counts as one candidate. The reported
`lower_bound` comes from the construction's capacity proof and can be
stronger than the standalone `lower_bound_2d`. For example, eleven rotatable
4×6 pieces on 10×15 stock need at least three sheets. Every vertical chain
has even length, so the usable height for this proof is at most 14.

Otherwise the solver uses [`lower_bound_2d`](bounds.md) and tries individual
algorithms in sequence, retaining its best result.

This certifies **sheet count only**. It does not certify stock cost, waste across
different stock sizes, or reusable offcuts. Set `stop_on_count_bound: false` to
keep the construction and its proof while spending the remaining budget on
secondary metrics. For example, with a limit of 11, a successful construction
leaves room for 10 more calls. A through-cut job has only seven individual
algorithms available after the shortcut.

```js
const result = solve2dAdaptive(problem, {
  max_candidates: 4,
  stop_on_count_bound: true,
  solver: { seed: 42, auto_rotation_search_max_types: 4 },
});
console.log(result.solution.layouts, result.lower_bound, result.count_optimal);
```

## Shared controls and limits

All three functions take `AdaptiveOptions2D` and return `AdaptiveSolution2D`
on success. Set `max_candidates` from 1 to 11 (default 11). Leave
`solver.algorithm` at its default of `auto`. The default seed is zero and
`stop_on_count_bound` defaults to true. To compute just the standalone
bound, call `two_d::lower_bound_2d` or `lowerBound2d`.

Each job can have at most 4,096 parts, 128 demand rows, and 32 stock types.
Beam width must be 1–32, multistart runs 1–64, and the rotation-search
threshold at most 16. A candidate call counts even if it returns an error.
A shortcut that produces no layout costs no candidate. The budget places
no limit on elapsed time or the work inside one call.

## Spending a larger search budget in Rust

Use `two_d::adaptive::solve_2d_restarted` to try up to 11 full Auto passes
and keep the best result. It accepts the same `AdaptiveOptions2D` and
returns the same `AdaptiveSolution2D`. Set `max_candidates` to 2 for one
extra attempt or 8 for a deeper search. Each pass increments the seed
with wraparound. On single-stock problems every second pass exchanges
the two axes of the entire job. This changes cut preferences while
preserving grain direction. The solver restores the original coordinates
and recomputes offcut metrics before comparing layouts.

The first call uses the default solver with the specified seed. By default
the search ends when a complete solution matches `lower_bound_2d`.
For jobs that miss the bound, the cost can approach the full number
of passes. Start with `solve_2d` when response time matters most.

## Refining through-cut layouts in Rust

`two_d::adaptive::solve_2d_refined` accepts the same options and return
type as `solve_2d_restarted`. The extra work requires
`solver.guillotine_required = true`, one stock type, no edge kerf relief,
and up to 128 parts. Other jobs follow the ordinary restart path.
For eligible jobs the solver builds the initial layout once per cutting
direction. Each restart reuses that layout and tries a new seed for repair.
Each attempt still counts toward `max_candidates`. The final repair can add
work even with a one-start budget.

When every demand sets `can_rotate = false` and both sheet dimensions
including kerf are at most 320 units, the solver
can tighten the sheet count bound after the first complete layout. It asks
how much space the other parts can occupy beside each copy, using a
knapsack table for the parts before and after that copy. This accounts for
space that the remaining pieces cannot use. For example, on 4×4 stock,
fixed 3×1, 2×2, and 3×2 pieces have area 13. No two fit side by side, so
they need a combined height of 5. Two sheets are both necessary and sufficient.

On unresolved fixed-orientation jobs the solver can also [assign weights
to parts on each axis](bounds.md#pricing-individual-copies). When either
padded sheet dimension exceeds 320 units, it skips the first knapsack step
and tries the weights on a smaller grid for orders with up to 24 demand rows.
This can prove that another sheet saving is impossible before the next restart.

```rust
use bin_packing::two_d::{
    RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem,
    adaptive::{AdaptiveOptions2D, solve_2d_refined, solve_2d_restarted},
};

fn main() -> Result<(), bin_packing::BinPackingError> {
    let job = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "stock".into(),
            width: 4,
            height: 4,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }],
        demands: [(3, 1), (2, 2), (3, 2)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height))| RectDemand2D {
                name: format!("part{i}"),
                width,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .collect(),
    };
    let options = AdaptiveOptions2D {
        solver: TwoDOptions { guillotine_required: true, ..Default::default() },
        max_candidates: 2,
        ..Default::default()
    };
    let restarted = solve_2d_restarted(job.clone(), options.clone())?;
    let refined = solve_2d_refined(job, options)?;

    assert_eq!((restarted.lower_bound, restarted.solution.sheet_count), (1, 2));
    assert_eq!((refined.lower_bound, refined.solution.sheet_count), (2, 2));
    assert!(refined.count_optimal);
    Ok(())
}
```

See the [JavaScript example](../../README.md#nodejs-usage) for the same job.

If a complete layout still exceeds the bound, the solver tries to remove
a sheet. With ten or more parts per target sheet it keeps groups of cuts
intact while moving individual pieces. Otherwise it repacks small sets of
sheets, first requiring steady progress and then allowing limited setbacks.
Only a complete layout using fewer sheets can replace the incumbent. A
failed repair leaves the lower bound unchanged. The reported optimality
flag covers sheet count alone.

Effective option defaults are recorded in the [generated reference](../reference.md).
