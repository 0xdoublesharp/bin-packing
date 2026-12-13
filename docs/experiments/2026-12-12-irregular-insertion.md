# Reinserting parts on a polygon strip

𝄪 Osprey is the experimental Rust [strip solver](../irregular.md#two-sided-strip-search).
It starts with [𝄪 Kite](2026-12-12-irregular-strip.md), then moves individual
parts and slides their neighbors to close gaps. The default contact solver
and the JavaScript APIs are unchanged.

## What the fast comparison shows

On 36 fresh synthetic orders, 𝄪 Osprey used **1.03% less length** than
PackingSolver's tree search. Median solve time fell from 14.75 to 4.59 ms.
𝄪 Osprey was quicker on 32 orders and both quicker and shorter on 16.
The material advantage depends on the mix of shapes. Removing the six rib
orders would put PackingSolver ahead by 36.24 mm.

| Method on the 36 fresh orders | Total length (m) ↓ | Cropped area (m²) ↓ | Median solve (ms) ↓ | Median process (ms) ↓ |
| --- | ---: | ---: | ---: | ---: |
| 𝄪 Kite | 22.270 | 6.520 | 3.64 | 6.49 |
| 𝄪 Osprey | 20.254 | 5.954 | 4.59 | 7.61 |
| PackingSolver tree, queue 8 | 20.465 | 6.044 | 14.75 | 19.33 |

Compared with 𝄪 Kite, 𝄪 Osprey saved 9.05% of the length and 8.69% of
the area. It shortened 35 layouts and tied one. This extra work cost
0.95 ms at the median. Cropped area weights each length by the full height
of its own stock. Neither measure predicts how many whole panels a shop
will buy or what an offcut will be worth.

### What if the final cut can wait?

PackingSolver's general search with two seconds per job used **19.548 m** on
the same 36 orders. That saved another **707 mm (3.49%)** over 𝄪 Osprey.
It won 27 orders, tied two, and lost seven. It used less total length in
every family, including 5,135.23 mm on the model slices. For previewing a
layout while editing a design, 𝄪 Osprey offers a useful trade-off. For an
expensive final cut, run a longer search too and keep the shorter valid plan.

This separate run used the same binaries and inputs and three measured
processes per method and order. 𝄪 Osprey reproduced every placement and
took 4.78 ms at the median. PackingSolver took 2,000.10 ms at the median.
At least one sample reached the time limit on 33 orders. The length varied
across repeats on orders 06, 21, 29, and 35. The limit is a search budget,
so this timing does not tell us when the best layout was found.

### What if we keep the shorter layout per order?

Taking the smaller of the two median lengths **for each order**, then
summing, gives 19.811 m for 𝄪 Osprey plus the fast tree search. That is
444 mm less than 𝄪 Osprey alone and 263 mm more than the two-second search.
Pairing 𝄪 Osprey with the two-second search gives 19.498 m, another 50 mm
saved over that search alone. These are calculations from the measured
layouts. Running both requires both solvers, and we did not time a combined
implementation. The Rust library has no PackingSolver dependency.

### Which shapes drove the difference?

Each row covers six fresh orders. The percentage compares the two totals
in that row, relative to PackingSolver's tree search. A win means a shorter
complete layout for 𝄪 Osprey.

| Family | 𝄪 Osprey (mm) | PackingSolver tree (mm) | 𝄪 Osprey length | Wins / ties / losses |
| --- | ---: | ---: | ---: | ---: |
| Tapered ribs | 2,870.73 | 3,118.22 | 7.94% less | 5 / 0 / 1 |
| Speaker panels | 4,563.26 | 4,727.80 | 3.48% less | 3 / 0 / 3 |
| Model slices | 5,441.27 | 5,215.05 | 4.34% more | 1 / 0 / 5 |
| Dovetails | 2,245.71 | 2,312.49 | 2.89% less | 4 / 1 / 1 |
| Stands | 3,270.42 | 3,168.58 | 3.21% more | 2 / 0 / 4 |
| Mitered rails | 1,862.81 | 1,923.30 | 3.15% less | 4 / 0 / 2 |

The model slices are synthetic loft sections. For this family, PackingSolver's
tree search used less total length in both sets of 36, winning ten of twelve
jobs. Its median on the six new orders was 68.38 ms against 4.84 ms for
𝄪 Osprey. This is a useful distinction for interactive previews and final cuts.

## Development and replication

The original target was to halve the length gap on the first 24 orders while
keeping the median below 10 ms. The gap fell from 746.99 to 42.78 mm (94.3%).
The most improved rib order, 08, went from 1,025.33 to 741.38 mm. PackingSolver
used 741.31 mm. 𝄪 Osprey lost 0.003125 mm to 𝄪 Kite on order 12, where
𝄪 Kite returned a contact layout. The two contact fallbacks in 𝄪 Kite make
the original batch time misleading. On the other 22 orders the sum of median
solve times increased from 123.73 to 161.84 ms with reinsertion.

| Orders | 𝄪 Kite (mm) | 𝄪 Osprey (mm) | PackingSolver tree (mm) | 𝄪 Osprey vs. tree, wins / ties / losses | 𝄪 Osprey median (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 original, 248 parts | 11,568.48 | 10,864.27 | 10,821.49 | 13 / 3 / 8 | 5.85 |
| 36 replayed, 406 parts | 22,130.21 | 20,378.18 | 20,395.07 | 17 / 5 / 14 | 5.59 |
| 36 fresh, 398 parts | 22,269.74 | 20,254.19 | 20,465.44 | 19 / 1 / 16 | 4.59 |

The [original orders](../../scripts/irregular-strip-fixtures.py) informed
development. We used the second set to diagnose decimal readback and reviewed
the handling of notches, wall contacts, cache limits, and restarts before the
final comparison. The [replication](../../scripts/irregular-strip-holdout.py)
keeps those six families, with a new seed fixed before scoring. The generator
tests pin both outputs by SHA-256. These two sets use integer clearances,
quarter turns, a rectangular panel, and an open X dimension. They do not test
curves, defective stock, large orders, or real CAD exports. No results were
excluded from the tables.

## How reinsertion works

Fix each part's rotation and position across the stock. Choose an order and
let each part slide along the strip. For any earlier part i and later part j,
the search computes a signed offset d so that xⱼ ≥ xᵢ + d. An offset may be
negative when the shapes interlock. Parts separated across the stock impose
no constraint. A concave part may have several disconnected places to fit.
The search uses only the outermost contact and treats holes as filled.

Remove one part. A forward scan finds the earliest origin of each remaining
part. A backward scan gives the length needed to its right. For each proposed
pose of the removed part, the width at any insertion point is the larger of
the unchanged width and the sum of the new part's earliest origin and required
right extent. Sweeping prefix and suffix values scores **all** insertion points
in linear time per pose after a quadratic pass over the remaining order. An
uncached contact costs a scan over pairs of polygon edges. The solver checks
the original and refined layouts against the source geometry.

The [Lean proof](../../proofs/Insertion.lean) establishes this minimum for
a given order, insertion point, and integer constraints. It assumes the
separations are supplied. It does not prove the geometric computation, the
choice of poses, the Rust implementation, or global optimality. Related work
includes [irregular packing geometry](https://www.frontiersin.org/journals/mechanical-engineering/articles/10.3389/fmech.2022.966691/full)
and [insertion acceleration in scheduling](https://www.sciencedirect.com/science/article/pii/S0377221724008956).
We have no evidence of priority for the combination.

## Checks and reproduction

The [benchmark](../../scripts/benchmark-irregular-strip.py) uses the independent
Python geometry checker on every result, including warmups. All three fast
methods placed every requested part, and repeated scores were stable. Rust
also rechecked both searches against the original shapes. The exact Lean
polygon checker accepted all 72 final 𝄪 Osprey layouts on the two sets of 36
and 23 of the original 24. Original order 10 used a 45° rotation outside
the checker's quarter-turn scope. The more conservative curved checker could
not certify it either. All 96 𝄪 Kite layouts passed the exact polygon check.

An earlier grid produced seven layouts where printing binary offsets as
shortest JSON decimals lost a tiny fraction of a required gap. Printing
the full binary values as exact decimals made all seven pass Lean. The
revised search uses fewer fractional bits along the strip and preserves
transverse wall and stack heights. Validation tolerances stayed fixed.

Separately, three older 𝄪 Kite results failed Rust readback with the default
JSON parser. For example, 190.66666666666666 became 190.66666666666663,
which changed a reported extent. All 192 Rust layouts passed readback with
`serde_json`'s `float_roundtrip` feature. The crate's examples and tests now
enable it. Rust applications that parse their own JSON must select it too.

Build the release example `packingsolver_compare` at `42159d7` for 𝄪 Kite
and `7786c98` for 𝄪 Osprey. Use the release build of
[PackingSolver 8a311e8](https://github.com/fontanf/packingsolver/commit/8a311e8711b88ec99c167c614390bd06218ec6b8)
with HiGHS. Set `KITE`, `OSPREY`, and `PEER` to the three executables and
`OUT` to a fresh directory on Scratch. Inside a compute job, run the following.

```sh
python3 -B scripts/benchmark-irregular-strip.py --replication \
  --baseline-binary "$KITE" --baseline-strip --rust-binary "$OSPREY" \
  --packingsolver-binary "$PEER" --cold-interleaved --repeats 7 \
  --tree-queue 8 --time-limit 1 --output "$OUT/replication.json"
```

Replace `--replication` with `--holdout` for the second set, or omit it for
the original orders. Use a different output file each time. Rust uses a
beam of eight, 4,096 retained fronts, and up to 24 relocation attempts per
copy in 𝄪 Osprey. The [tree search](https://fontanf.github.io/packingsolver/internals/irregular/tree_search.html)
uses `not-anytime-sequential`. We raised its time limit from 50 ms after
several slice orders reached that limit. No measured fast run reached one
second. The largest reported tree time was under 150 ms.

To repeat the longer comparison, keep `--replication` and replace
`--repeats 7 --tree-queue 8 --time-limit 1` with `--repeats 3 --time-limit 2`.

For each order in the fast comparison, each method gets a warmup and seven
fresh measured processes in rotating order on one shared Apple M2 Max.
Each cell uses per-order medians, with timing and quality scored separately.
Internal solve timers have different boundaries. Rust includes input cloning
and internal validation. Process times include startup and I/O. Independent
checking runs outside both. Wall times vary with host load. The budgets
differ, so this comparison cannot measure time to reach identical quality.
