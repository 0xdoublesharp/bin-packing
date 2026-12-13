# Default box solver (`auto`)

`ThreeDAlgorithm::Auto` runs a tiered ensemble of 3D algorithms and returns
the best successful candidate under `ThreeDSolution::is_better_than`. If every
candidate errors, Auto propagates the last error it observed.

## Repeated boxes

With one bin type and one repeated demand, Auto tests up to six legal
orientations. For each it counts grid slots by multiplying the three
whole-number quotients. The best grid is a feasible packing, and each
layer can be separated into rows and then individual boxes.

To bound the capacity of *any* packing, including mixtures of orientations,
take the greatest common divisor of the fitting side lengths on each axis.
A packing can be compacted independently along each axis by moving boxes
up against their predecessors. Each coordinate is then a sum of side lengths
and each pair keeps at least one separating axis. The bin can therefore be
rounded down to a multiple of each divisor. Divide this smaller volume by
the box volume and round down to bound the boxes per bin.

When the grid leaves a gap in this bound, consider each box side `p`.
Write `x,y,z` for the three compacted bin dimensions modulo `p`, and
`X,Y,Z` for their complements to `p`. The bin must leave at least
`min(x*y*z, x*Y*Z, X*y*Z, X*Y*z)` cells empty. Take the largest of
these bounds across sides. For example, six 3 × 4 × 6 boxes fit a
7 × 8 × 9 bin. A seventh would occupy all the remaining volume, yet
period six forces at least six empty cells.

To see why, choose one frequent and one rare residue on each axis.
Frequent residues occur once more than rare ones. Among these eight
residue triples the bin has one extra cell in the four classes with
an even number of rare coordinates. Each box spans an entire period
on some axis, so it contributes equally to both groups. Every such
choice must leave an empty cell on the even side. A hole in a class
with `m` triples covers a fraction `1/m` of the choices. This gives
the minimum above. A zero remainder gives the trivial bound of zero.

When the grid reaches the resulting minimum bin count, Auto returns
`regular_grid` with `exact = true` and the matching `lower_bound`.
With one fitting orientation the grid attains capacity directly. With
limited inventory, a partial grid is returned only when it reaches the
capacity bound per bin. Partial results keep `exact = false`.

When a uniform grid cannot prove the count, Auto also tries pairs of slab
thicknesses along each axis. For a given thickness it chooses the permitted
rotation with the largest grid on the other two axes. The
[band recurrence](../two-d/auto.md#repeated-rectangles-regular_bands)
finds the best mix for each pair in logarithmic time. The solver emits
`mixed_slabs` only for a complete, sliceable layout at a proven minimum.
For example, a 5 × 6 × 8 bin holds eight 3 × 2 × 4 boxes on the best
uniform grid. A slab of thickness 3 holds six and one of thickness 2
holds four, filling the bin.

## Slicing patterns

After the first constructor, Auto can try `slicing_patterns` on a single
stock type with 2–8 box types and 16–4,096 total boxes. This also works
when guillotine cuts are required. Like `mixed_slabs`, the name identifies
the winning layout in the output. Select `auto` to use it.

Each subproblem is a cuboid. A point like (3, 2, 1) represents three
boxes of the first type, two of the second and one of the third. A cut
adds its children's count vectors. Every vector retains a tree of cuts
and legal rotations so the solver can recover physical coordinates.
If (3, 2, 1) fits, it also covers (3, 1, 1) by omitting a box.
The full catalogue keeps only vectors that no other vector covers.

Before building the table, Auto groups attainable widths that leave
room for the same largest attainable complement. It keeps the largest
width in each group. For example, with a span of 11 and edges of 4 and
5, widths 4 and 5 both leave room for at most 5. Keeping 5 covers both.
Doing this on all three axes lets more catalogues fit the work limit.
An equal-scoring pattern may appear in a different order after reduction.

When the full catalogue exceeds its budget, the solver can still build
a smaller sample. For each cuboid it keeps a layout with the
largest occupied volume and one layout per box type that prioritizes
copies of that type. Given bin volume `V`, each type scores a layout as
`copies × (V + 1) + occupied volume`. One more copy beats any difference
in volume. Among layouts with the same count, the fuller layout wins.
The score adds across a cut, so the best children for each score can be
combined directly. At the last cut, the solver also pairs children that
won under different scores. Two equal slots might both prefer type A
under one score and type B under another. Combining the winners allows
one of each. Each pair still uses a real cut and two fitting subtrees.

For each bin, Auto chooses the pattern that reduces the weighted sum of
squared remaining quantities the most. The weight for a type is inversely
proportional to its original quantity times its maximum count in any
retained pattern. The solver keeps the original greedy selection as a
fallback. For up to 131,072 pattern evaluations it also tries the larger
set with mixed cuts, stopping if it would need more bins.

### Replacing three bins with two

When the selected count exceeds the lower bound, the solver checks
whether two known patterns can cover all items in the last bin plus
two earlier bins. The comparison uses actual quantities assigned to the
three bins. Each proposed replacement can supply up to its full pattern.
The same pattern can be used twice. Once a pair covers all box types,
the solver reconstructs placements and trims surplus boxes to demand.

The solver packs eight counts into one 128-bit integer. Each 16-bit
field needs room for at most 381 boxes in the three old bins and 254
in the two replacements. Setting the top bit of each field before
subtracting prevents borrowing between fields. If all eight top bits
survive, every type is covered. The solver stops after one successful
exchange or two million pair comparisons. When both greedy counts tie,
it spends up to one eighth of this budget on the smaller catalogue
first. Unused comparisons stay available. It can miss better combinations
across more bins. Only an independent lower bound certifies a minimum.

Both methods allow 64 positive attainable lengths per axis before
reduction and at most 127 copies of the smallest box by volume.
The full catalogue allows 4,096 cuboids, 32,768 stored patterns and
two million units of scan work. The sample allows 32,768 cuboids and
two million scores for cuts with two nonempty children. The final cut
adds up to 81 combinations at each of at most 96 split positions.
If neither catalogue fits, the other solvers remain available.

[The Lean proofs](../../proofs/Slicing.lean) cover cuts, removal of surplus
leaves, a one-axis reduction step, score ordering, addition across a cut,
the 64-bit score limit, exchange arithmetic and conservation of each
count after trimming. The [benchmark report](../experiments/2026-12-11-same-host.md)
separates the 47 development orders from the additional tests.

### Interlocking patterns

When through-cuts are optional, a full cutting catalogue can help find
layouts that no first cut can separate. The solver assigns a price to
each type from the fractional cutting-stock problem. It looks for a
layout worth more than the highest priced slicing pattern.

- For six copies of a box, try three pairs of opposite corners.
  A pair consists of one legal orientation and its point reflection
  through the bin center. Check that all six boxes are disjoint.
- For a pinwheel, place four rectangular regions around a central
  opening on a face and optionally fill the slab behind it. Each region
  holds a complete slicing tree. For fixed left and right thicknesses,
  sweep the bottom thickness downward. As more top thicknesses fit,
  keep the best compatible top and left regions. This removes one
  nested loop. The sweep stops after 16,384 steps across all faces.

An extra pattern must reduce the selected bin count. The solver replays
the actual placements, trims surplus copies, and checks stock limits.
If a new pattern contributes boxes, the result reports
`interlocking_patterns` and `guillotine = false`. The slicing proofs cover
the component trees. They do not verify the assembly or the search.

## Matching faces

When two boxes have identical faces, joining them along that face fills
a larger block exactly. The solver tries this with one bin type, at least
two demand rows, and at most 512 boxes. A block can rotate only if all its
children permit the resulting orientations.

### Exact cover of full bins

The solver first tries joining boxes with few matching partners. It can
set aside blocks that already fill a bin and search for a cover of the
remaining boxes. If a greedy choice might have hidden a better match,
the solver can repeat the search with fewer forced joins or start again
from individual boxes.

The search groups equivalent boxes and tracks how many copies of each
shape a block contains. Two blocks can join only when their combined
counts fit the available supply. When all rotations are legal, equivalent
rotations can share one entry. Full-face slabs can also combine by adding
their thicknesses along the remaining axis.

When the inventory fits in 128 bits, the solver can check two blocks
for duplicate copies and compare their combined inventory with earlier
blocks before allocating a list of counts. Each single-copy shape takes
one bit. For a shape with supply `s > 1`, choose the next power of two
`G > s` and reserve `G` as the high bit of that shape's field.

First reject any shared single-copy bit. The solver can now add both
words, then add `G − s − 1` in each repeated shape's field. A field's high
bit is set exactly when the sum exceeds `s`. Its largest possible value
is `2s + G − s − 1 < 2G`, so no carry reaches the next field. The original
sum gives an exact key for legal joins. Larger inventories use sorted
lists of shape counts. Both paths check the final cover against demand.

The cover search tries whole-bin blocks first, then allows smaller blocks.
It must account for every copy exactly once. The solver restores original
names and orientations as it expands the chosen trees. If the total volume
fills the bins exactly, volume alone proves that fewer bins are impossible.
A layout with gaps can also prove the count by meeting an independent bound.

Each cover search considers up to 64 bins, 6,144 block nodes, and 2,048
candidate roots, with a budget of up to 65,536 probes. A search that runs
out of work leaves feasibility open.

### Greedy joins

For unrestricted jobs, the solver can also send joined blocks and the
remaining boxes to Extreme Points when joining reduced the number of
objects by at least a quarter. Each compression pass allows up to 16
rounds and 32,768 pair checks.

A `face_blocks` layout must be complete and improve the current result.
Each block has a cutting tree, but different blocks in one bin can
interlock. The Extreme Points fallback therefore marks the result as
guillotine-compatible only when each bin holds one block. Setting
`guillotine_required` skips this fallback.

The [Lean proofs](../../proofs/Slicing.lean) show that a valid matching-face
tree preserves the names, orientations, dimensions, and volume of its
leaves. Expanding the trees of a valid block layout preserves containment
and separation. The Rust search and the mapping of copies to leaves are
tested separately.

## Item-specific volume bound

With one bin type, Auto can certify a minimum count even when individual
copies rotate. On each axis of length `C`, divide lengths by
`q = ceil(C / 127)` and round down. A 128-bit mask records reachable sums
of fitting edge lengths in these units. Repeated shifts by doubling strides
allow unlimited copies, a safe relaxation of the inventory.

For an edge of scaled length `a`, let `U(a)` be `a` plus the largest
reachable sum at most `floor(C / q) − a`. Any disjoint chain of length
`L` containing that edge satisfies `L ≤ U(a)`. The charges `a / U(a)`
therefore sum to at most one along the chain. Zero-length edges contribute
zero. The implementation rounds each charge down to a multiple of 2⁻³⁰.

Multiply the three charges for each orientation. Use the smallest product
over fitting rotations and sum over all requested copies. Rounding up
gives a lower bound on bin count. Auto also keeps the raw volume bound.
Both passes are linear in demand rows and independent of quantity.

For example, seven cubes of side 4 and four cubes of side 3 occupy
556 of 729 volume units in a bin of side 9. A line containing a 4 reaches
at most 8. A line of threes reaches 9. The charges give
`7/8 + 4/27 > 1`, proving that two bins are necessary even after rounding.

[Conditional.lean](../../proofs/Conditional.lean) proves the simultaneous
charges safe. [Bounds.lean](../../proofs/Bounds.lean) lifts them to three
dimensions. This uses the conservative-scale framework of
[Fekete and Schepers](https://arxiv.org/abs/cs/0402044).

## Skipping families of volume bounds

**Scale Envelope** helps Auto prove that a layout uses the fewest possible
bins. It computes an upper envelope of the available scales to rule out
whole groups of bounds at once. The layout keeps the name of the
algorithm that placed the boxes.

When a complete layout still exceeds the single-stock lower bound and
there are at most 512 demand rows, Auto tries independent scales for
each axis. The nine choices are the identity and
[Fekete and Schepers' Proposition 3](https://arxiv.org/pdf/cs/0402044#page=4)
for `k = 1…8`. For a normalized length `x`, keep `x` when `(k+1)x` is
integral and use `floor((k+1)x) / k` otherwise. A denominator of `840C`
on an axis of capacity `C` represents every charge exactly.

Each triple of scales applies to the whole order. For each demand, take
the minimum product over fitting rotations and multiply by the quantity.
The ceiling of their sum bounds the bin count. Auto tries the equal-scale
triples first and stops once a bound reaches the layout count.

To skip choices, temporarily replace a free axis by the largest of its
nine charges for each edge. This can only increase each rotation's product,
so it also bounds the minimum and the sum from above. If that sum cannot
improve the current lower bound, Auto skips nine triples for one free axis
or 81 for two. These maxima serve only to skip work. Using them as a bin
bound could overcharge boxes that fit together.

The table takes at most 360 KiB of charges plus row offsets and quantities.
Above the row cap Auto retains the earlier bounds. The
[Lean checker](../../proofs/Bounds.lean) proves the skipping rule and
independently evaluates all 729 triples for a `hybrid_3d` certificate.

### Combining scales across rotations

A single box must use the same physical orientation in every measurement.
For at most 16 demand rows with a choice of orientations, Auto uses that
constraint to combine up to 16 scale triples. Each round chooses a triple
that scores highly on the current cheapest rotations. Then, for every
box type, it adds the charges for each rotation **before** taking the
minimum across rotations. Dividing the total by the sum of the measured
bin capacities and rounding up gives a valid bin bound after each round.

For example, consider an 8 × 9 × 10 bin and rotatable boxes of sizes
4 × 5 × 4, 6 × 7 × 3 and 6 × 9 × 6. The 729 separate measurements each
give a bound of at most one. Combining measurements proves that two bins
are necessary, and Auto finds a two-bin layout.
[Lean's `combined_fs_3d_sound`](../../proofs/Bounds.lean) proves the
inequality for arbitrary lists of legal triples. The `hybrid_3d` checker
evaluates individual triples. The [joint checker](../testing-confidence.md#lean-verification)
can replay a witness for the combined bound. The five triples
`[1,1,3], [1,2,1], [2,1,1], [1,2,3], [2,1,1]` give a joint load of
91/90 bins. The first four alone give exactly one.

### Integer contents of a single bin

With two to five types, the solver can apply all 729 volume tests
to the contents of **one bin at a time**. For example, the order
of 50 boxes of 36 × 28 × 24 and 60 of 40 × 32 × 20 in 60 × 40 × 72
bins needs 19 bins even with all rotations allowed. Rounding a single
global volume score misses this minimum.

Enumerate integer counts up to the requested quantities that fit by
volume. Abandon this bound if the list would exceed 1,024 vectors or
a count would exceed 127. Reject a vector only when a scale test
proves it impossible. Up to 24 candidates also get the combined
rotation test. Keeping only maximal surviving vectors still covers
every feasible bin, including interlocking layouts.

The fractional cutting-stock solver suggests nonnegative prices.
Round them to integers, then recompute the maximum charge over **all**
surviving maximal vectors. The total charge for the order divided by
this maximum, rounded up, is a lower bound. A missed geometric
obstruction can only weaken it.

### Pricing rotations together

For THPACK9 order 11, the same 110 boxes go into larger 60 × 52 × 64
bins. A weighted combination of the volume tests shows that every box
uses **more than one eighth** of a bin in every permitted orientation.
Eight boxes cannot fit together. Each bin holds at most seven, so
`ceil(110 / 7) = 16` bins are necessary. A 16-bin layout proves the count.

To find such a combination when the first bound falls short, assign
one variable to each fitting orientation, at most 30 in all. The 729
volume tests all constrain the same variables. A linear program tries
to maximize the total price of a bin, allowing fractional counts.
It uses the previous cutting-stock prices, or equal prices if every
type is worth more than half the most expensive type. The search stops
after at most 96 simplex pivots.

The linear program only suggests weights. The solver rounds them to
nonnegative integers and recomputes the weighted capacity and every
orientation's charge with integer arithmetic. For each type, the cheapest
orientation gives a safe minimum charge. If this rules out a maximal
vector, the solver checks the full volume catalogue again. A smaller
vector covered by the rejected one might still fit. The solver keeps the
stronger of the two count bounds.

The Lean scale checkers cover the component inequalities. They do not
replay the catalogue search or the choice of weights.

## Tier 1

If the constructions cannot settle the job, ordinary Auto tries these deterministic constructions:

1. [`extreme_points`](extreme-points.md#extreme_points)
2. [`extreme_points_residual_space`](extreme-points.md#extreme_points_residual_space)
3. [`extreme_points_contact_point`](extreme-points.md#extreme_points_contact_point)
4. [`guillotine_3d`](guillotine.md#guillotine_3d)
5. [`layer_building`](layer-building.md#layer_building)
6. [`first_fit_decreasing_volume`](volume-sorted.md#first_fit_decreasing_volume)

This gives Auto coverage across EP anchors, guillotine slabs, layer
decomposition, and a fast FFD baseline.

## Tier 2

When `ThreeDOptions.multistart_runs > 0`, Auto also runs:

7. [`multi_start`](meta-strategies.md#multi_start)
8. [`local_search`](meta-strategies.md#local_search)

Tier 2 is enabled by the [generated defaults](../reference.md#threedoptions).
Setting `multistart_runs = 0` disables these meta-strategies. The geometric
shortcuts remain available.

For a single stock type, Auto tries the first eligible constructor before
dispatching the others. A complete packing at the lower bound settles all
ranking criteria because the count fixes both waste and cost. In that case
Auto stops. Otherwise it compares the remaining candidates in order.

## Adaptive spaces

If the count remains open after the ensemble, the solver can try a repair
on one bin type with at least two demand rows and up to 512 boxes.

For unrestricted jobs, `adaptive_spaces` starts each bin as one empty
cuboid. Each placement splits every intersecting space at its six faces.
The solver removes contained spaces and strips too narrow for any legal
orientation. Remaining spaces may overlap, so adding their volumes would
overstate capacity.

Trials use both volume and surface-area ordering. Some penalize gaps too
narrow for any box. If the target count strands boxes, the next trial
moves those boxes toward the front. A complete improvement tightens the
target by one bin. Up to 16 construction passes share a budget of 262,144
orientation and containment comparisons.

If a complete layout still exceeds the bound, the solver can dismantle
and rebuild groups of bins with a separate budget of 262,144 probes.
Through-cut jobs go straight to this repair with `slicing_tree_rr_3d`.
Each rebuilt bin has a slicing tree. The [Lean model](../../proofs/Slack.lean)
covers subtree replacement and the packed integer comparisons used to
test containment and overlap. Only a complete improvement replaces the
current layout. A minimum count still requires an independent bound.

## Ranking

Auto keeps the best non-erroring candidate by the 3D solution comparator:

```text
(unplaced.len(), bin_count, total_waste_volume, total_cost)
```

If two candidates tie exactly, the earlier one in the ensemble order remains
selected. The returned solution's `algorithm` field preserves the winning
leaf algorithm name (never the literal `"auto"`). For a proven grid,
`metrics.notes` reports its capacity and upper bound. For an ensemble,
it reports the number of algorithms tried and the winner.

## Options used by Auto

- `multistart_runs`: controls whether tier 2 runs and how many restarts
  MultiStart/LocalSearch perform.
- `improvement_rounds`: forwarded to LocalSearch.
- `beam_width`: forwarded to the Guillotine 3D candidate.
- `seed`: forwarded to randomized tier-2 candidates.

`auto_exact_max_types` and `auto_exact_max_quantity` are not currently
consumed by the 3D Auto implementation.

`guillotine_required`: when `true`, Auto switches to a dedicated
guillotine-only ensemble (see below). `branch_and_bound` must be selected
explicitly.

## Guillotine-required ensemble (`guillotine_required = true`)

When `ThreeDOptions.guillotine_required = true`, Auto replaces both tiers with
a dedicated guillotine-only sweep over eight candidates:

1. [`guillotine_3d`](guillotine.md#guillotine_3d)
2. [`guillotine_3d_best_short_side_fit`](guillotine.md#guillotine_3d_best_short_side_fit)
3. [`guillotine_3d_best_long_side_fit`](guillotine.md#guillotine_3d_best_long_side_fit)
4. [`guillotine_3d_shorter_leftover_axis`](guillotine.md#guillotine_3d_shorter_leftover_axis)
5. [`guillotine_3d_longer_leftover_axis`](guillotine.md#guillotine_3d_longer_leftover_axis)
6. [`guillotine_3d_min_volume_split`](guillotine.md#guillotine_3d_min_volume_split)
7. [`guillotine_3d_max_volume_split`](guillotine.md#guillotine_3d_max_volume_split)
8. [`layer_building_guillotine`](layer-building.md#layer_building_guillotine)

Only candidates that return `ThreeDSolution.guillotine = true` are considered.
The EP, MultiStart, LocalSearch, and non-guillotine layer variants are skipped
entirely. This path always returns a guillotine-compatible solution or an error
if none of the candidates succeed.

## Complexity

The grid takes logarithmic arithmetic work followed by linear output. The default fallback runs eight
candidate strategies; with `multistart_runs = 0`, it runs six. For
latency-sensitive callers that have already profiled their workload, selecting
a single algorithm directly is cheaper and more predictable.

## Rust entry point

```rust
use bin_packing::three_d::{ThreeDOptions, solve_3d};

// Default: Auto is selected for you.
let solution = solve_3d(problem, ThreeDOptions::default())?;

// Guillotine-required mode:
let solution = solve_3d(
    problem,
    ThreeDOptions {
        guillotine_required: true,
        ..Default::default()
    },
)?;
assert!(solution.guillotine);
```

Source: [`crates/bin-packing/src/three_d/auto.rs`](../../crates/bin-packing/src/three_d/auto.rs).

Effective option defaults are recorded in the [generated reference](../reference.md).
