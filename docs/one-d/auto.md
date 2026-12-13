# Default bar solver (`auto`)

`OneDAlgorithm::Auto` checks for a [repeated order](#repeated-orders)
before expanding copies. It also checks for [pairs and full triples](#pairs-and-full-triples),
[groups of similar lengths](#groups-of-similar-lengths), and
[mixed-stock pairs](#mixed-stock-pairs). On mixed stock it can also
[refit a plan from the longest stock](#mixed-stock-refitting).
If these shortcuts miss, it starts with
[FFD](first-fit-decreasing.md). With
one stock type, a complete layout meeting the [material bound](column-generation.md#pattern-model)
settles the count. A [two-bar repair](local-search.md#two-bar-repair) can
reach the same bound or recover cuts that exceeded available stock.
Auto can then try [bin completion](#bin-completion) on the same stock.
If the count remains open, Auto tries [BFD](best-fit-decreasing.md) and
[local search](local-search.md). The three strategies share their sorted
input and each baseline runs once. Small single-stock jobs can also use
[column generation](column-generation.md).

## Mechanism

```
if cover := certified_cover(problem, options.exact_pattern_limit):
    return cover
if matched := match_pairs_triples_or_balanced_groups(problem, options):
    return matched
if refitted := solve_mixed_with_dominant_stock(problem, options):
    return refitted
best := solve_portfolio(problem, options)

if should_attempt_exact(problem, options):
    if exact := solve_with_incumbent(problem, options, best):
        bound := strongest_available(best.lower_bound, exact.lower_bound)
        if exact.is_better_than(best) or exact.exact:
            best := exact
        best.lower_bound := bound
        best.exact := best.exact or bound == best.stock_count

return best
```

### Repeated orders

The repeated-order shortcut works on one stock type, including capped inventory,
with 2–14 demand rows, at least 32 cuts and at least four cuts per row
on average. Each row keeps its own identity, including equal lengths.
The result reports `repeated_patterns` when this shortcut succeeds.

1. Add kerf to each length and to the usable stock capacity. Enumerate all
   fitting combinations of the first rows, filling the remaining space
   with the shortest cut. Allow excess copies. Each legal bar fits under
   one of these patterns, which can be trimmed to the cuts still needed.
2. Use integer simplex pivots to propose a price per cut and a fractional
   count per pattern. Take whole copies of each suggested pattern. Try to
   pack the remaining cuts in at most one extra bar per demand row.
3. Recompute the highest price any pattern earns. Every complete order
   needs at least the total price of its cuts divided by this maximum,
   rounded up. Return only when physical replay meets this count, honors
   stock availability and consumes every requested cut exactly once.

For example, 27 cuts of length 10, 23 of length 7, 25 of length 2 and
31 of length 1 on stock of length 13 with trim 2 and kerf 1 have a
material bound of 52 bars. Assigning prices 8, 6, 2 and 1 gives 435
units in all. A bar can carry at most 8 units, so the 55-bar layout is
optimal.

Auto abandons the shortcut on an arithmetic limit, a missing witness,
or an incomplete catalogue. It considers at most
`min(exact_pattern_limit, 512)` maximal patterns, 128 pivots and 32,768
residual pattern probes. `auto_exact_max_types` can further limit the
number of rows. A positive `auto_exact_max_quantity` limits column
generation only, so long batches can still use the shortcut. Set either
`auto_exact_max_*` option to zero to skip both pattern solvers. Setting
`exact_pattern_limit` to zero skips the shortcut and still allows
column generation to price individual patterns.

The [Lean lemmas](../../proofs/Optimality.lean) prove the bound given
complete prefix pricing, the residual pruning rule and feasibility after
trimming. Rust enumerates the prefixes and checks the physical layout.

### Pairs and full triples

For a single stock type and at least 32 cuts, let `C = length - trim + kerf`
and charge each cut its length plus kerf. This accounts for the gap between
successive cuts. Either shortcut requires enough available stock for its
complete solution. Setting `auto_exact_max_types`, `auto_exact_max_quantity`
or `exact_pattern_limit` to zero disables both. Positive type and quantity
thresholds control the other searches independently.

- **`pair_matching`** applies when the shortest padded cut exceeds C/3
  and is at most C/2.
  At most two cuts can share a bar. Pair the largest remaining cut with
  the smallest if they fit. Otherwise the largest must stand alone. This
  maximizes the number of pairs. When every padded cut exceeds C/2,
  first fit directly assigns a bar to each cut in decreasing order and
  certifies the count without searching for partners.
- **`full_triples`** applies to multiples of three cuts in the range
  [C/4, C/2] whose total padded length equals C times one third of the
  cut count. Index the triples summing to C, then start with the length
  having the fewest available triples per remaining copy. Each move
  updates the affected triples. A dead end restores their previous counts.
  On success the solver replays all cuts with their original identities.
  Every bar is full, so the material bound proves optimality.

Triple search allows up to 3,072 cuts, 768 distinct lengths and
`min(exact_pattern_limit, 25_000)` distinct triples. It makes at most
four passes, each with at most `n/3 + 512` trial placements. Retries
change the order of tied lengths or triples. A miss continues to the
ordinary portfolio without making an infeasibility claim.

The [Lean checker](../../proofs/Optimality.lean) can certify a pairing
even when the material bound is too low. Take the shortest single cut
on a bar whose padded length exceeds C/2 as a threshold. Cuts at least
that long cost two points. Cuts that fit beside the threshold cost zero.
All others cost one. With no such singleton, every cut costs one point.
Because every cut exceeds C/3, no bar can carry more than two points.
The total price divided by two and rounded up gives a lower bound.
The checker recomputes prices from demand and verifies the layout.

### Groups of similar lengths

`cardinality_balance` applies to 32–3,072 cuts of one stock type. Use the
same padded lengths and capacity `C` as for [pairs](#pairs-and-full-triples).
Let `k = floor(C / shortest)`. The shortcut requires `4 ≤ k ≤ 32` and
`(k - 1) × longest ≤ C`. This means no bar holds more than `k` cuts,
and any `k - 1` cuts fit together. The same zero-option switches as for
pair matching disable this shortcut.

For `n` cuts on `B` bars, at least `n - (k - 1) × B` bars must hold
`k` cuts each. To bound how many such bars are possible, find the largest
`t` for which the shortest `k × t` cuts total at most `t × C`.
Any other selection of that many cuts is at least as long. It follows that
at least `ceil((n - t) / (k - 1))` bars are needed.

For example, take capacity 40 and padded lengths 9, 10, 11, 12, and 13
with quantities 7, 8, 2, 5, and 10. The total of 355 suggests nine bars.
That would require five bars with four cuts each. Even the shortest 20
cuts total 201, exceeding the 200 available on those five bars. Ten bars
suffice with two groups of four and eight groups of three.

To reach the bound, the solver reserves the shortest cuts for the required
groups of `k`. It divides them into `k` equal rows in sorted order. For
each row it gives the longest cut to the least loaded group, the next
longest to the next least loaded group, and so on. If a group overflows,
the solver tries up to 16 swaps that reduce the sum of squared group loads.
It packs the remaining cuts in groups of at most `k - 1`. Only a complete
layout that passes physical replay and respects inventory earns a minimum
count. Otherwise the ordinary portfolio still runs.

Balancing can leave shorter offcuts even when the bar count, cost, and
total waste are optimal. For example, take 16 cuts of length 9 and 16 of
length 10 on bars of length 40 with no trim or kerf. Two cuts of each
length on every bar leave eight offcuts of length 2. Grouping cuts by
length instead leaves four offcuts of length 4 on the same eight bars.
Only the second layout leaves pieces long enough for a future cut of
length 3. Mixed-stock refitting skips balancing because concentrating
the spare length can make it easier to substitute cheaper, shorter stock.

### Mixed-stock pairs

For an order of at least 32 cuts and more than one stock type,
`mixed_pair_matching` first checks whether any available bar could hold
the three shortest cuts, including two kerfs. If so, it leaves the job to
the ordinary portfolio. The same zero-option switches as for single-stock
matching disable this shortcut.

When no triple fits, each pair saves one bar. Ignore stock limits and
match cuts using the largest available value of usable length minus kerf.
This gives an upper bound on the number of pairs. A layout attaining that
bound also fixes the number of singletons.

For each pair, waste plus the two cut lengths equals usable length minus
kerf. For a singleton, waste plus cut length equals usable length. The
solver computes the smallest possible contribution of each kind of bar
using the two shortest cuts or the shortest cut, respectively. It breaks
ties by price and tries to build a maximum matching using those stocks.
It returns a certified layout only when all cuts fit, quantities respect
inventory, and the count, waste, and price bounds are attained together.
When a plan needs both kinds of bars, the shortcut also requires the two
shortest cuts together to exceed the longest cut. This keeps the cost
summation order consistent even with fractional prices. Any miss leaves
the ordinary search available.

For example, take bars with usable lengths 94 and 142 and kerf 1.
With sixteen cuts of length 60, twelve of length 81, and four of length
82, the four longest cuts must stand alone. The rest fit in fourteen
pairs on the long stock. Using short stock for the singletons gives the
minimum of 18 bars and 90 units of waste.

### Mixed-stock refitting

When an order of at least 32 cuts uses several unlimited stock types,
the solver checks whether one type can reproduce every other bar's cuts.
It chooses the longest usable stock and breaks ties by the smallest kerf.
A bar of usable length U and kerf k can carry at most U − (q − 1)k
units of actual cut length when it holds q cuts. The difference between
two such capacities is linear in q, so checking the two endpoints
suffices. The shortest cut sets an upper bound on q for each stock.

If the longest stock dominates throughout those ranges, the minimum
bar count for that stock alone equals the mixed-stock minimum. The
solver tries its bounded single-stock constructors, then reassigns each
finished bar to a fitting stock that minimizes waste and then cost.
It compares that candidate with the mixed-stock portfolio. A winning
refit reports `mixed_stock_refit`. A count lower bound still applies
to the full order. Matching that bound proves the bar count, while
`exact` stays false because a different grouping might save waste
or cost. Column generation stays disabled for mixed stock.

The refit also saves search time. Suppose B bars of the longest stock
suffice. Their spare capacity equals B × (U + k) minus the sum of cut
lengths with one k per cut. Opening a different stock consumes at least
the smallest capacity difference over its range of q. A search can stop
as soon as these losses exceed the spare capacity, even after crediting
each remaining elimination round with removing the largest possible
loss. A tie continues so waste and price can still improve.

The same zero-option switches as for matching disable refitting. If
stock is capped, the solver skips refitting on the inventory-limited
pass. The separate procurement estimate can still use it.

### Bin completion

For one stock type and 32–4,096 cuts, Auto can rebuild the order when first
fit and repair leave a count gap. This requires positive improvement rounds,
both Auto exact thresholds above zero and a positive pattern limit. The
result reports `bin_completion` if this construction wins.

First, the solver sets aside bars that can safely appear in a minimum-count
layout. These include cuts that fill a bar, exact pairs, and a longest cut
matched to its largest fitting partner when no two partners could fit.
It compares the lower bound for the full job with the count of bars set
aside plus the lower bound for the rest. It keeps the larger bound.

The remaining cuts can have a useful gap even when the total length
looks feasible. For capacity C, find the smallest unused length in any
fitting pair by scanning inward from both ends of the sorted cuts.
Choose a discount d no larger than this gap, half the unused length
of the longest singleton, or the shortest cut, with 3d < C. Subtract d
from each cut. A bar with one or two cuts now has adjusted load at most
C − 3d. Three or more cuts receive at least three discounts, so the same
limit holds. Divide the adjusted total by C − 3d and round up.

For example, after setting aside 47 exact pairs on Falkenauer U250_13,
156 cuts would leave only six units free in 55 bars of length 150.
No remaining pair fills a bar, so a discount of one is valid. The
adjusted load is 8,088, more than 55 × 147 = 8,085. The last 56 bars
are necessary.

A best-fit pass packs the remaining cuts. If the count is still open, the
solver can try two more ways to fill bars.

- When all padded lengths are between one quarter and half the capacity,
  find the largest number t for which the shortest 3t cuts weigh at most
  t times the capacity. Reserve that prefix for triples. For each long cut
  within it, use two pointers to find the tightest fitting pair. Defer
  cuts that cannot form a triple. Any two leftovers fit together.
- Otherwise start each bar with the longest remaining cut. Compare single
  cuts, pairs and triples to fill the remaining space. At most 20 light
  cuts seed a triple search. The whole construction has a shared budget
  of 262,144 pair probes, O(n²) worst-case time and O(n) space.

In the second case, repeated lengths also allow a compressed search.
This search also competes with triple reservation when the shortest
padded cut is exactly a quarter of the capacity, so four can fit.
Group the remaining cuts by padded length. Starting from the longest
cut, look for a single, pair or triple that fills the bar exactly.
For equally short completions, prefer the one that leaves the fewest
equal-length pairs in inventory. If a length has q copies, taking one
removes q − 1 equal pairs. Taking another removes q − 2. This gives
an integer score that favors using abundant lengths and keeps scarce
ones available for later bars. If no exact complement is found, take
the longest cut that fits and try the smaller gap again.

This additional pass runs when the number of cuts times the number of
distinct lengths is at most 262,144. It has its own 65,536 pair probes.
If it reaches the count bound, the solver skips further completion work.
Otherwise the plans compete on bar count. When the count is still open,
a bounded subset search can fill bars with four or more cuts. The solver
then tries to redistribute cuts and empty a bar. Individual copies keep
their original demand indices even when labels or lengths coincide.

Only a complete replay using fewer bars or resolving a shortage replaces
the incumbent. A failed attempt carries no implication about feasibility.

**Pricing repeated lengths.** After setting aside the fixed bars, a
residual order with at least 64 cuts, at most 64 distinct lengths, at
least two copies per length on average, and adjusted capacity at most
2,048 can use a small cutting-stock relaxation. A revised simplex basis
proposes prices and pattern quantities. At every step the solver rounds
prices to nonnegative integers and computes the maximum price of a bar
by unbounded knapsack. Even a length with just one available copy may
repeat in this calculation. This can weaken the bound but still covers
every feasible bar. The total price of the order divided by that maximum,
rounded up, is a valid count bound.

Whole copies of proposed patterns form a candidate. The solver repacks
the remaining cuts and validates the complete plan with the original
cut identities. Floating-point calculations alone never certify a count.
Each pass allows up to 192 pivots. For 37–64 lengths and capacity at
most 256 it allows up to 256 pivots and tries both length orders.
The number of lengths and capacity further limit the work. Orders
with at most 36 lengths try pricing just after best fit. Larger sets
try it only after the other completion methods leave a gap.

After rounding down the proposed pattern counts, the solver can try
to cover up to 64 leftover cuts with pairs, triples and groups of four.
A bit identifies each cut, including copies of the same length. The
solver starts with the cut that has the fewest compatible groups.
Pairs can spend any available slack. A triple or group of four must
fill a bar or spend the entire original slack. The search stops after
16,384 candidate groups or 256 search nodes. If it misses a cover, the
ordinary repair still runs. Only the independent bound certifies a count.

**A count bound from shortfalls.** For each observed padded length h, write
the lattice-rounded capacity as C = kh + r with 0 ≤ r < h. Ignore cuts of
weight at most r. For the remaining n cuts, sum D = Σ max(0, h − weight).
A bar with k + j of these cuts for j ≥ 1 needs a shortfall of at least
jh − r ≥ j(h − r). Hence B bars can hold at most
kB + floor(D / (h − r)) cuts. The solver evaluates the bounds using a
sorted prefix sum in O(n log n) time. The
[Lean checker](../../proofs/Optimality.lean) independently recomputes them
from the demand lengths for orders up to 4,096 cuts.

For example, take 9, 6, 3, 6, 7 and 5 copies of padded lengths 6 through
11 respectively. At capacity 23 the material bound is 299 / 23 = 13.
For h = 10, k = 2 and r = 3, the shortfall is 66. Thirteen bars can
hold at most 26 + floor(66 / 7) = 35 of the 36 cuts. A feasible
14-bar layout therefore proves optimality.

**Other count bounds.** The solver also checks the Martello–Toth L2
bound. For a threshold α at most half the bar capacity C, each cut longer
than C − α occupies its own bar and leaves no room for any cut of length
at least α. For the cuts between α and C − α inclusive, take the larger
of the material bound and the number longer than half a bar. Add that
many bars to the ones already required by the longest cuts. The solver
also evaluates eight Fekete–Schepers scales. Each scale changes cut lengths
and bar capacity while preserving every feasible combination. Matching
any valid bound with a complete layout proves the count.

### Escalation gate

`should_attempt_exact` is conservative: column generation is attempted
only when every condition holds:

- **Single stock type** — `problem.stock.len() == 1`. Column generation
  does not yet handle mixed stock mixes.
- **Unlimited inventory** — `problem.stock[0].available.is_none()`.
  Column generation does not model capped inventory.
- **Small demand surface** —
  `problem.demands.len() <= options.auto_exact_max_types`.
- **Small total quantity** —
  `problem.total_quantity() <= options.auto_exact_max_quantity`.

When any of these fails, Auto skips column generation. The earlier
pattern and material bounds can still prove the minimum count.
Best fit and the ordered restarts stop as soon as a complete layout
reaches the strongest available count bound. When the gate opens, Auto passes its best
layout and bound to column generation. If a count proof already
settles a gap above the material bound, Auto preserves the winning
constructor and skips pricing and enumeration. Otherwise Auto accepts
a better packing or a proven optimum. When
the heuristic layout wins, it still inherits the certified lower bound.
If the backend fails, Auto retains the heuristic result.

See [1D solution ranking](README.md#solution-ranking).

## Inventory-aware procurement

When any `Stock1D.available` is set, `solve_1d` performs a
**relaxed-inventory re-solve** on top of the Auto result:

1. The first Auto pass runs the full pipeline honoring inventory caps.
   Its returned layouts reflect what can actually be cut; any cuts that
   ran out of inventory appear in `unplaced`.
2. A second Auto pass runs on a cloned problem with every `available =
   None`, using identical `OneDOptions`. The per-stock
   `used_quantity` from that relaxed solve becomes the
   `required_quantity` in the capped solution's
   `stock_requirements`.
3. `additional_quantity_needed = required_quantity -
   available_quantity` (saturating).

The capped-solve layouts and the relaxed `stock_requirements` are
returned together in a single `OneDSolution`, so downstream callers
can see both the feasible cut list and the procurement gap in one
trip. The relaxed pass is skipped when no stock has an inventory cap —
the `stock_requirements` then mirror actual usage.

Metrics for the relaxed re-solve are *not* returned; the metrics block
always reflects the primary (capped) solve. The relaxed path adds one
diagnostic note:
`"stock requirements estimated from a relaxed-inventory auto solve"`.

## Options

Every option inherited from the underlying algorithms applies:

- From [local search](local-search.md): `multistart_runs`,
  `improvement_rounds`, `seed`.
- From [column generation](column-generation.md):
  `column_generation_rounds`, `exact_pattern_limit`,
  `auto_exact_max_types`, `auto_exact_max_quantity`.

`OneDOptions::default()` is equivalent to
`OneDOptions { algorithm: OneDAlgorithm::Auto, ..Default::default() }`.

## Behavior summary

| Instance shape | What Auto runs | Returns |
| --- | --- | --- |
| Single stock with a successful repeated-order shortcut | Pattern pricing and residual search | Certified minimum count, before the remaining branches below |
| Single stock with a successful pairing or full-triple match | Matching and physical replay | Certified minimum count |
| Single stock with similar cut lengths | Balance groups and replay a complete layout at the bound | Certified minimum count on success |
| Single stock, 32–4,096 cuts with a gap | Bin completion when enabled | Complete improvement or prior incumbent, with a proof if the bound matches |
| Mixed stock meeting the pair and singleton bounds | Match using efficient stocks | Certified minimum count, waste, and cost |
| Mixed stock with one dominant type and no caps | Refit and compare with the portfolio | Best complete layout and count bound |
| Other large, multi-stock | FFD + BFD + local | Best of the three heuristics |
| Other small, multi-stock | FFD + BFD + local | Exact gate skipped (multi-stock rejected) |
| Small, single-stock, uncapped, ≤ gate thresholds | FFD + BFD + local + exact | The better of (best heuristic, exact result), with a proof if `exact = true` |
| Small, single-stock, **capped** | FFD + BFD + local | Exact gate skipped (capped inventory) |
| Infeasible (some cut > every stock's usable length) | Returns `BinPackingError::Infeasible1D` without running any algorithm | (error) |

## When to use it

- As the **default**. `OneDOptions::default().algorithm` is Auto
  precisely because Auto is safe across all instance shapes and
  escalates to the exact backend automatically when the instance is
  small enough to benefit.
- When you want **the best answer in the configured Auto portfolio** without
  having to manually pick an algorithm.
- When you want **optimality proofs on small instances** without
  writing gate logic yourself — Auto applies the exact gate for you.

## When to bypass it

- When you know **you don't need the exact backend** and want to skip
  the LP cost on medium instances where Auto would try and reject it.
  Call `LocalSearch` directly.
- When you want less work than the Auto portfolio. Select a particular
  heuristic to omit LP/pattern search, and enforce any application runtime
  deadline outside the synchronous solver.

## Rust entry point

```rust
use bin_packing::one_d::{OneDOptions, OneDProblem, solve_1d};

// Auto is the default algorithm.
let solution = solve_1d(problem, OneDOptions::default())?;

// If you want to tune the escalation thresholds:
let solution = solve_1d(
    problem,
    OneDOptions {
        auto_exact_max_types: 20,
        auto_exact_max_quantity: 200,
        seed: Some(42),
        ..Default::default()
    },
)?;
```

Source: [`crates/bin-packing/src/one_d/mod.rs`](../../crates/bin-packing/src/one_d/mod.rs)
(see `solve_1d`, `solve_auto`, `estimate_required_stock_counts`).

Effective option defaults are recorded in the [generated reference](../reference.md).
