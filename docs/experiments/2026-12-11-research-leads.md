# Which mathematics could improve packing next?

## Tested in Counterpoint Ensemble

[De Queiroz et al.](https://www.ic.unicamp.br/~fkm/publication/COR11.pdf#page=3)
study three-dimensional guillotine cutting with reduced raster points.
The [December 4 preprint by Jansen, Ohnesorge and Pirotton](https://arxiv.org/abs/2612.07749)
studies how few distinct configurations suffice for 1D bin packing with
one extra bin. Its guarantee applies to 1D. Our 3D experiment asks a
related practical question. Can a small selection of real layouts stand
in for a full catalogue when a table would otherwise be too expensive?

The [scoring method](../three-d/auto.md#slicing-patterns) projects a vector
of box counts onto a small set of directions. Every chosen vector has a
cut tree that reconstructs its coordinates. [Across 47 THPACK9 orders](2026-12-11-same-host.md)
this saved six bins over the reduced raster alone. This comparison tests
the implementation. It does not establish priority for the technique.

## Tested in Counterpoint Remix

For two types of equal-sized boxes and two equal slots, choosing both
children by the same score can produce AA and BB and miss AB. Remix
tries different scores at the final cut, adding at most 81 pairs per
split. It also tests a small instance of the vector-sum proposal below.
Two stored trees can take the place of three loads if the sum of their
slot counts covers every type. Surplus leaves can be omitted.

This is a bounded form of the configuration selection problem in
[Kurpel et al.](https://www.cirrelt.ca/documentstravail/cirrelt-2018-26.pdf).
The [comparison on new orders](2026-12-11-same-host.md#fresh-orders)
found the most benefit on repeated types. It also exposed a limitation
on problems where many distinct boxes form an exact tiling.

## Further experiments

Each proposal below needs an independent placement check or a proof
of the precise inequality used to prune a search.

For exact tilings, [Amossen and Pisinger](https://www.sciencedirect.com/science/article/pii/S0305054810000304)
and [work on bottom-up 3D guillotine cutting](https://www.sciencedirect.com/science/article/pii/S0957417420309726)
suggest another experiment. Index blocks by pairs of equal face lengths.
Try rejoining two blocks along a shared face and keep alternative joins
when the same box could belong to several blocks. A wrong first merge can
destroy a solution. Test on fresh cut trees and on ordinary orders with
space left over, since an exact merge may be rare there.

## 1. Replace interchangeable slots using containment chains

In the [November 3 preprint by de Oliveira Silva, Dell’Arriva and
Miyazawa](https://arxiv.org/abs/2611.04829), one hypothesis groups shapes
into chains under containment. The approximation theorem concerns 2D
polygons and translations. The following 3D proposal uses its grouping
idea.

With all six rotations available, sort each box's three side lengths.
A box fits a slot exactly when its three sorted lengths are no greater
than the slot's. Among the 44 THPACK9 orders in our comparison, **41**
contain a comparable pair of types and **18** form a single chain. These
are counts of eligible inputs. They say nothing yet about runtime gains.

Order a chain from largest to smallest. For each pattern record how many
slots accept the largest type, how many accept the second largest including
all larger slots, and so on. If every prefix count of A is at least that
of B, every box assignment possible in B is possible in A. Match the
largest boxes first. At step k only the earlier, larger assignments have
consumed eligible slots, and the prefix inequality leaves enough slots.
For example, two large slots can replace one large and one small slot.
Ordinary componentwise counts would keep both patterns.

Keep the actual cut tree and instantiate the chosen slots with the correct
source labels and legal rotations. For restricted rotations, check the
oriented slot itself. For incomparable types, a small bipartite matching
test can replace the prefix test. Do not use this substitution where a
smaller box could invalidate support, load or stability requirements.
Measure frontier size, jobs hitting the work cap, bins and elapsed time.

## 2. Choose several bins together using small integer sums

[Koana and Kumabe, September 15](https://arxiv.org/abs/2609.16923) group
one-dimensional bin configurations by their remainders. [Jansen et al.,
revised November 3](https://arxiv.org/abs/2609.31328) study constructive
integer cone optimization. Both are preprints. A practical question is
whether the last few bins can be solved by adding only the reachable
vectors of a small pattern catalogue. Clamp each coordinate at the demand
and retain the witness for each sum. [Vaughn, September 27](https://arxiv.org/abs/2609.37449)
studies computing vector sums inside a target box while avoiding much
larger intermediate sets.

A simple trap rules out blind interpolation. A 5 × 5 sheet fits two fixed
5 × 2 bars or two fixed 2 × 5 bars. Their count vectors (2, 0) and (0, 2)
even agree modulo two. Their midpoint (1, 1) is impossible because the
bars cross. Failure to cover demand with a restricted catalogue also
cannot rule out a better layout outside the catalogue.

The [OpenAI bin packing formalization](https://github.com/openai/math/blob/main/lean/docs/118.md)
describes unbounded additive gaps between fractional and integer solutions.
[Doron-Arad, November 6](https://arxiv.org/abs/2611.09447) reports a related
hardness result even near one third of capacity. A full-height rectangle
or a box spanning two bin axes embeds these 1D examples in higher dimensions.

## 3. Detect unavoidable holes with periodic colorings

[Bian, November 29](https://hexagonmath.org/2611.01326v1) reports a Lean
formalization and AI audits of a square-packing bound. The author states
that human understanding is partial and conventional peer review is
outstanding. The transferable idea is to measure correlations between
axes. The following integer-grid test has its own short proof.

Color cells +1 or −1. Let S be the sum over the free cells and let Mᵢ
bound the absolute color sum of a remaining piece over every allowed
rotation and position. Any completion leaves at least
`max(0, |S| − Σ Mᵢ)` cells uncovered by the triangle inequality. For
separable periodic colorings, a box's sum factors into one interval sum
per axis. Take the maximum across colorings to avoid counting holes twice.

Four bottom-aligned columns of heights 3, 2, 3 and 2 contain ten cells.
Five rotatable dominoes have area ten, and each horizontal or vertical
gap has an attainable length considered in isolation. A checkerboard
counts six cells of one color and four of the other. Every domino covers
one of each, so at least two cells remain empty. Exhaustive placement on
this tiny example confirms that four dominoes fit.

## 4. Allow interlocking groups at the leaves

[Gajjala, Raman and Ray, December 3](https://arxiv.org/pdf/2612.06102#page=2)
allow small, complex leaf problems in a guillotine decomposition of
already positioned rectangles. Try storing verified 2D interlocking
patterns at leaves of a larger cut tree. Extrude a pattern into 3D when
the participating boxes share a depth. Exclude nonslicing patterns
from guillotine-required jobs. The preprint's independent-set guarantee
does not apply to minimizing bin count.

## 5. Use sparse weighted marks to certify a count

The [Squares Project's December news](https://squaremath.org/news.html)
distinguishes [95 replayed bounds](https://squaremath.org/result/t-375.html)
from [a proposed 31-square result awaiting replay](https://squaremath.org/result/t-382.html).
The latter suggests a cheaper test for integer boxes. Choose nonnegative
integer weights on a few cells of a bin, totaling W > 0. If every legal
placement of type i covers weight at least mᵢ, then
`ceil(Σ quantityᵢ × mᵢ / W)` is a valid lower bound. Disjoint boxes cannot
consume the same marked cell. A tiny independent checker could test each
orientation at offsets where a face crosses a mark. A missed offset can
invalidate the bound, so first compare against every integer offset on
small bins. This argument needs no assumption about the 31-square claim.

## 6. Check a witness independently of the search

[DeepMind's AlphaProof Code report](https://google-deepmind.github.io/code-verification/)
describes a machine-code model for selected Signal operations and tests
its specifications against deliberately introduced faults. The useful
separation here is between finding an answer and checking it. A search
can use any heuristic to propose a list of scale triples. The
[joint checker](../../proofs/Bounds.lean) recomputes the charge of every
permitted fitting orientation with natural numbers. In the [three-box
example](../three-d/auto.md#combining-scales-across-rotations), removing
one measurement leaves a physically valid two-bin layout but loses the
proof that two are required.

The [verification guide](../testing-confidence.md#lean-verification)
distinguishes geometry theorems, replay of individual outputs and checks
on extracted Rust compiler representations. Extending those checks to the
compiled overlap and joint-charge calculations remains an open task.
