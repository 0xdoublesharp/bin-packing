# Bar completion and space search across 1,562 packing orders

We compared successive working builds of the library. The
earlier build already had 1D pair and triple matching, 2D rotation prefix
sharing and 3D face joins. The next build added
[bar completion](../one-d/auto.md#bin-completion), [sheet fit
checks](../two-d/max-rects.md#complexity) and
[adaptive free spaces](../three-d/auto.md#adaptive-spaces).

## Packing quality and time

| Workload | Orders | Prior count | New count | Improved / tied / worse | Prior seconds | New seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Bars | 806 | 333,434 | 332,302 | 218 / 588 / 0 | 1.96 | 1.44 |
| Sheets | 330 | 27,741 | 27,738 | 2 / 328 / 0 | 17.30 | 10.33 |
| Bins | 426 | 9,477 | 9,323 | 119 / 307 / 0 | 13.98 | 11.89 |

Of 216 new orders, 42 improved and 174 tied. The new orders included
180 fresh seeds across 15 families at three sizes plus 36 orders with
different cut-length ranges, trim and kerf. The families overlap the
development tests. This is an internal comparison.

Hidden tilings remain difficult. We split full sheets
and cuboids into smaller pieces and shuffled them, preserving a known
minimum count. Neither build recovered the minimum on any of the 66
sheet orders. Each recovered it on only four of the 114 box orders
with known counts. The count improvements above do not imply a general
optimality guarantee.

## Method

The full set included 160 [Falkenauer instances](https://people.brunel.ac.uk/~mastjjb/jeb/orlib/binpackinfo.html)
and 1,402 generated orders. Cases included repeated shapes, mixed rotation
permissions, thin parts, skewed quantities, planted triples and cut lengths
without a planted solution. Sizes reached 4,096 cuts, 800 rectangles and
320 boxes. Each order had a single stock type. The generated 2D orders
had zero kerf. We checked the returned layouts outside the timer.

Both release builds ran on the same M2 Max with one Rayon worker.
1D used eight restarts and seed 13. 2D used defaults with seed 13.
3D used four restarts, four improvement rounds, beam width eight and
seed zero. We shuffled the orders each round and alternated which build
ran first. Times sum the median of three solver calls per order and
exclude request parsing and result serialization. Each run had to
reproduce the previously checked solution, including its metadata.
The timing run preceded two further 1D changes. The default solver now stops restarts
when the count is proven and passes the shortfall bound to column
generation. The measured savings exclude those changes.

Total solver time fell from 33.24 to 23.66 seconds (28.8%). For the
1,223 orders with equal counts it fell from 27.25 to 18.57 seconds
(31.9%). On the 216 new cases it fell by 28.2%. The median percentage
reduction across individual orders was 14.1%. Seven cases took both
more than 10% and more than 0.1 ms longer, including six 3D cases.

## Where the comparison changes with the reference solver

The following figures reuse earlier competitor runs on the same inputs.
The totals are only for shared completions, and each row has a different
comparison set. Time limits differ. We compare counts only.

| Cases | Solver | Completed / attempted | Reference count | 𝄪 Revised build |
| --- | --- | ---: | ---: | ---: |
| 1D uniform | PackingSolver | 80 / 80 | 15,048 | 15,082 |
| 1D triplets | PackingSolver | 80 / 80 | 6,312 | 6,200 |
| 1D generated | PackingSolver | 236 / 240 | 186,552 | 186,726 |
| 2D generated | rectpack | 192 / 192 | 14,565 | 14,144 |
| 3D generated | PackingSolver tree | 176 / 240 | 4,185 | 4,066 |
| 3D generated | PackingSolver3D | 42 / 90 | 1,016 | 1,024 |

PackingSolver 0.1.1422 ran sequentially at 250 ms with a queue size of
16 for the 3D tree. The 3D tree missed all 48 tiling orders and 16
varied orders. PackingSolver3D 0.0.1 ran its parallel portfolio at one
second. Its missing 48 results span all five families. The comparison
with rectpack 0.2.2 uses MaxRectsBssf, best bin fit and area sorting,
excluding mixed rotation permissions. The four missing 1D results
were all varied orders.

For the public uniform orders, the gap narrowed from 182 extra bars
to 34. The revised build attained 44 of the 75 minimum counts identified by
OR-Library in that family, up from nine. It retained all 80 triplet
optima. Earlier work on [specialized triplet algorithms](https://www.mdpi.com/1999-4893/18/2/115)
also reaches those optima.
