# Conservative sheet-count lower bounds

`two_d::lower_bound_2d(&problem)` in Rust and `lowerBound2d(problem)` in
JavaScript return a lower bound on the sheet count for the whole order.
For example, if the bound is 3, any complete solution needs at least three
sheets. The solver can compute that number without constructing a layout
or expanding the quantities into individual parts.

The first bound divides the total demanded area by the largest effective
sheet area and rounds up. It ignores inventory limits and blade gaps.
When edge kerf relief is enabled, effective area includes the solver's
allowed boundary extension. An individually oversized demand is rejected
using the ordinary fit rules. With multiple stock types or edge relief,
the solver returns this area bound.

## Geometric bound

For one stock type without edge relief, the solver also accounts for blade
gaps. It adds one kerf to each side length of each part and the stock. The
extra space on the sheet lets the last part end at a factory edge. It then
evaluates several conservative scales on each axis and keeps the strongest
bound.

- Identity.
- Integer floor scales map `x` to `floor(x / q)` and axis capacity `C` to
  `floor(C / q)`, using up to eight divisors `q = floor(C / (k + 1)) + 1`.
- Threshold scales map `x < t` to zero, `x > C - t` to `C`, and other
  lengths to themselves for `1 <= t <= C / 2`. The solver tests up to
  eight thresholds from the stock size and up to 24 more from part sizes.
- Six Fekete–Schepers scales use integer arithmetic to account for lengths
  that cannot share an axis. For example, the first scale charges a full
  axis to a part longer than half the stock.

Each scale preserves every feasible one-dimensional interval chain. For a floor
scale, the sum of floors cannot exceed the floor of the original sum. For a
threshold scale, a chain containing a length greater than `C - t` has less than
`t` total length left, so its other intervals disappear. In all other cases
no interval is enlarged. Applying a preserving scale to each axis and compacting along the
original interval precedence graphs preserves a rectangular packing.

The transformed total area divided by transformed sheet area is therefore a
valid lower bound. A rotatable demand contributes the minimum transformed area
over its allowed orientations that fit the original sheet. This is conservative
even when different copies use different rotations.

For example, two copies each of fixed-orientation `6x4`, `4x6`, and `4x3` parts
in `10x6` sheets have an area lower bound of two sheets. The geometric bound
raises this to three. It does not produce a layout or certify feasibility.

For background, see [PackingSolver's explanation of dual feasible functions](https://fontanf.github.io/packingsolver/internals/rectangle/dual_feasible_functions.html).
The Rust implementation uses at most 47 scales per axis, or 2,209 pairs.
For D demand rows and Sx and Sy scales, sorting the thresholds and evaluating
the pairs takes O(D log D + D × Sx × Sy) time and O(D) memory. Aggregate
area uses `u128`.

## Interpreting the result

The bound alone cannot establish that the available stock can fulfill the
order. A complete layout at the bound proves minimum sheet count. It leaves
the cost and quality of leftover material open. [Refined search](adaptive.md#refining-through-cut-layouts-in-rust)
can tighten the bound further on small fixed-orientation jobs. The
[Lean checker](../testing-confidence.md#verify-a-specific-result) for
`lower_bound_2d` recomputes the unpadded base scales. It can reject a
stronger value returned by the solver.

Effective option defaults are recorded in the [generated reference](../reference.md).
