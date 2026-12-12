# Default bar solver (`auto`)

`OneDAlgorithm::Auto` checks for a [repeated order](#repeated-orders)
before expanding copies. It also checks for [pairs and full triples](#pairs-and-full-triples).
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
if matched := match_pairs_or_full_triples(problem, options):
    return matched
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
| Single stock, 32–4,096 cuts with a gap | Bin completion when enabled | Complete improvement or prior incumbent, with a proof if the bound matches |
| Large, multi-stock | FFD + BFD + local | Best of the three heuristics |
| Small, multi-stock | FFD + BFD + local | Exact gate skipped (multi-stock rejected) |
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
