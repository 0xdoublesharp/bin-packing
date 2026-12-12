# Adaptive rectangular packing

`two_d::adaptive::solve_2d_adaptive` first tries the
[geometric shortcuts](auto.md#geometric-shortcuts).
A successful construction counts as one candidate. The reported
`lower_bound` comes from the construction's capacity proof and can be
stronger than the standalone `lower_bound_2d`. For example, eleven rotatable
4×6 pieces on 10×15 stock need at least three sheets. Every vertical chain
has even length, so the usable height for this proof is at most 14.

Otherwise the solver uses `lower_bound_2d` and evaluates the ordinary
ensemble sequentially, retaining its best result.

This certifies **sheet count only**. It does not certify stock cost, waste across
different stock sizes, or reusable offcuts. Set `stop_on_count_bound: false` to
keep the construction and its proof while spending the remaining budget on
secondary metrics. For example, with a limit of 11, a successful construction
leaves 10 ordinary calls. Use ordinary Auto to compare count-only
constructions against its full ensemble.

```js
const result = solve2dAdaptive(problem, {
  max_candidates: 4,
  stop_on_count_bound: true,
  solver: { seed: 42, auto_rotation_search_max_types: 4 },
});
console.log(result.solution.layouts, result.lower_bound, result.count_optimal);
```

The JavaScript names are `solve2dAdaptive` and `lowerBound2d` in native Node,
combined WASM and 2D-only WASM. Rust callers use `AdaptiveOptions2D` and
`AdaptiveSolution2D` from `two_d::adaptive`.

The candidate limit is between 1 and 11. Guillotine-required jobs use their
seven-algorithm ensemble. Inputs accept at most 4,096 parts, 128 demand types and
32 stocks; beam width is 1..=32, multistart runs 1..=64, and the rotation-search
threshold is at most 16. Unspecified seeds become zero.

The budget counts complete candidate calls. A shortcut that produces no
layout is part of preprocessing. It is neither a wall-clock deadline
nor a bound on the work inside a candidate. Validation and bound calculation
precede the ensemble. No count certificate is returned for a partial packing,
including when inventory prevents fulfilling the order.

Effective option defaults are recorded in the [generated reference](../reference.md).
