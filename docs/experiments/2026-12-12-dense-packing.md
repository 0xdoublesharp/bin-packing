# Matching and strip packing on dense and mixed orders

We compared the [previous working build](2026-12-12-counterpoint.md)
with a build that introduced three changes. The [bar solver](../one-d/auto.md)
tries exact complements that preserve scarce lengths. The
[sheet solver](../two-d/auto.md) selects parts for strips and then
strips for sheets. It can reuse a whole sequence of identical placements
during rotation search. The [box solver](../three-d/auto.md) joins
matching faces, tracks the copies in each block, and searches for
disjoint sets of blocks that fill all bins.

## Quality and solver time

| Workload | Orders | Prior count | Revised count | Fewer / equal / more | Prior seconds | Revised seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Bars | 866 | 354,964 | 354,918 | 36 / 830 / 0 | 1.55 | 1.52 |
| Sheets | 402 | 28,530 | 28,463 | 67 / 335 / 0 | 10.83 | 10.96 |
| Bins | 498 | 10,236 | 9,917 | 128 / 370 / 0 | 13.43 | 10.33 |

Total solver time fell from 25.80 to 22.80 seconds (11.6%). On the
1,535 equal-count orders it changed from 22.04 to 21.68 seconds.
On the 335 equal-count sheet jobs it changed from 9.90 to 10.01 seconds.
The median change per order was a 0.5% reduction in solver time.
Five orders took both 10% and 0.1 ms longer than before.

## How much depends on perfect fits?

We cut full sheets and bins into parts and shuffled them. The original
construction and the matching area or volume bound establish each
minimum independently of either solver.

| Tiling orders | Prior count | Revised count | Minimum total | Orders at minimum, prior → revised |
| --- | ---: | ---: | ---: | ---: |
| 90 sheet orders | 2,140 | 2,089 | 1,956 | 0 → 0 |
| 138 box orders | 1,639 | 1,320 | 1,304 | 5 → 133 |

All 319 bins saved were on 3D tilings. On those jobs, time fell from
2.93 to 0.30 seconds. Excluding all 228 tilings, 52 of the 1,538
orders improved and time changed from 21.56 to 21.15 seconds.
On the public Falkenauer uniform cases with known optima, the number
solved to that minimum rose from 44 to 66 out of 75.

Of 204 additional generated orders, 44 improved and 160 tied. They
included 60 bar orders with varying trim and kerf, and 72 orders each
in 2D and 3D. Each spatial set included 24 new full tilings, 24 with
parts shrunk to leave slack and 24 with slack and mixed rotation permissions.
The box solver recovered 22 of the 24 new minima. All 48 box orders with
slack tied on count. The strip solver saved a sheet on seven new tilings
and 16 orders with slack. All 60 bar counts tied.

## Shared orders with earlier competitor runs

These counts reuse [the same settings and time limits](2026-12-12-counterpoint.md#where-the-comparison-changes-with-the-reference-solver).
Each row compares only orders completed by both solvers. The 2D
PackingSolver tree also used a queue of 16 and a 250 ms limit.
Competitor times were not remeasured.

| Workload | Reference | Completed / attempted | Reference count | 𝄪 Revised build | Fewer / equal / more |
| --- | --- | ---: | ---: | ---: | ---: |
| 1D uniform | PackingSolver | 80 / 80 | 15,048 | 15,060 | 0 / 68 / 12 |
| 1D triplets | PackingSolver | 80 / 80 | 6,312 | 6,200 | 55 / 25 / 0 |
| 1D generated | PackingSolver | 236 / 240 | 186,552 | 186,723 | 0 / 180 / 56 |
| 2D generated | rectpack | 192 / 192 | 14,565 | 14,113 | 113 / 79 / 0 |
| 2D generated | PackingSolver tree | 144 / 240 | 8,885 | 8,725 | 46 / 85 / 13 |
| 3D generated | PackingSolver tree | 176 / 240 | 4,185 | 4,066 | 62 / 85 / 29 |
| 3D generated | PackingSolver3D | 42 / 90 | 1,016 | 994 | 17 / 10 / 15 |

The last result depends on ten completed tilings, where our solver
used 120 bins to the reference's 157. On the other 32 shared jobs
PackingSolver3D led by 859 bins to 874. Missing completions and different
limits prevent a general ranking.

## Method and scope

The 1,562 prior orders and 204 additional orders used one stock type.
Each release build ran three times per order on the same shared M2 Max with
one Rayon worker, shuffled order and alternating first solver.
Times sum per-order medians and exclude parsing, serialization and
independent layout checks. We used the [previous settings](2026-12-12-counterpoint.md#method),
including reduced restart counts for 1D and 3D. We confirmed deterministic
results across all three runs. The additional inputs test related
families and were reused while checking review fixes.

[Layer building](https://www.sciencedirect.com/science/article/pii/S0377221714003464)
and [guillotine cutting with knapsack methods](https://www.sciencedirect.com/science/article/pii/S0305054811000840)
have prior literature. The comparison measures this implementation.
The [Lean theorems](../../proofs/Slicing.lean) prove geometry, volume
and oriented leaf preservation for valid face trees. They assume the
trees as input. Copy selection in Rust is checked separately by tests
and by replaying selected certificates.
