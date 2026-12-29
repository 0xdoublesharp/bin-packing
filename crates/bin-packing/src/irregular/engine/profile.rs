//! Meet in the middle on two strip fronts. A band stores the ends of an
//! affine envelope, with separate one-sided limits at each transverse step.
//! These are search hints. Only a full check of the original shapes can
//! authorize returning a layout.

pub(super) const MAX_BANDS: usize = 32;
pub(super) const MAX_FRONTS: usize = 8192;

/// Horizontal coordinates are measured in powers of two. Each piece spans
/// at most 2^16 ticks. Even the large sweep's 10,000 pieces and 512 samples
/// fit in i64, including adjacent differences and the length penalty.
type Tick = i64;

#[derive(Debug)]
pub(super) struct Profile {
    pub row: usize,
    pub angle: usize,
    width: Tick,
    left: Vec<Tick>,
    right: Vec<Tick>,
    cost: Tick,
}

impl Profile {
    /// Sweep edges through at most 32 bands. Expand by a square of side
    /// `gap` to guarantee at least the requested Euclidean separation in
    /// exact arithmetic. The common half-gap cancels on reconstruction.
    pub(super) fn new(
        row: usize,
        angle: usize,
        points: &[(f64, f64)],
        pitch: f64,
        unit: f64,
        gap: f64,
    ) -> Option<Self> {
        Self::with_limit(row, angle, points, pitch, unit, gap, MAX_BANDS)
    }

    fn with_limit(
        row: usize,
        angle: usize,
        points: &[(f64, f64)],
        pitch: f64,
        unit: f64,
        gap: f64,
        limit: usize,
    ) -> Option<Self> {
        let high = points.iter().map(|p| p.1).fold(0., f64::max) + gap;
        let width = points.iter().map(|p| p.0).fold(0., f64::max) + gap;
        let bands = (high / pitch).ceil() as usize;
        if !(1..=limit).contains(&bands) || !(0.0..=65_536.0).contains(&(width / unit)) {
            return None;
        }
        let span = (width / unit).ceil() as Tick;
        let mut left = Vec::with_capacity(2 * bands);
        let mut right = Vec::with_capacity(2 * bands);
        for i in 0..bands {
            let y0 = i as f64 * pitch;
            let y1 = (i + 1) as f64 * pitch;
            let mut low = [width; 2];
            let mut upper = [0_f64; 2];
            let mut clipped = false;
            for pair in points.windows(2) {
                let ((x0, a), (x1, b)) = (pair[0], pair[1]);
                let lo = a.min(b);
                let hi = a.max(b);
                if hi + gap <= y0 || lo >= y1 {
                    continue;
                }
                // At an edge endpoint inside the band a new supporting
                // line may appear. Enclose the entire clipped segment in
                // that case. Otherwise its extrema are affine in y.
                clipped |= [lo, hi, lo + gap, hi + gap].iter().any(|&v| y0 < v && v < y1);
                let x_at = |y: f64| {
                    if y == a {
                        x0
                    } else if y == b {
                        x1
                    } else {
                        x0 + (x1 - x0) * ((y - a) / (b - a))
                    }
                };
                for (j, y) in [y0, y1].into_iter().enumerate() {
                    let (u, v) = if a == b {
                        (x0, x1)
                    } else {
                        (x_at((y - gap).clamp(lo, hi)), x_at(y.clamp(lo, hi)))
                    };
                    low[j] = low[j].min(u.min(v));
                    upper[j] = upper[j].max(u.max(v) + gap);
                }
            }
            if clipped {
                low = [low[0].min(low[1]); 2];
                upper = [upper[0].max(upper[1]); 2];
            }
            for (l, r) in low.into_iter().zip(upper) {
                if l > r || !l.is_finite() || !r.is_finite() {
                    return None;
                }
                left.push(((l / unit).floor() as Tick).clamp(0, span));
                right.push(((r / unit).ceil() as Tick).clamp(0, span));
            }
        }
        let cost = cost(&right);
        Some(Self { row, angle, width: span, left, right, cost })
    }

    /// Reverse the direction of the sweep. This is a change of coordinate
    /// frame only. The physical part retains its original legal orientation.
    fn reverse(&self) -> Self {
        let right = self.left.iter().map(|v| self.width - v).collect::<Vec<_>>();
        Self {
            row: self.row,
            angle: self.angle,
            width: self.width,
            left: self.right.iter().map(|v| self.width - v).collect(),
            cost: cost(&right),
            right,
        }
    }
}

/// A single moving front for large strips. Unlike the two-ended search,
/// this needs no table of combinations of remaining quantities.
pub(super) struct Sweep {
    edge: Vec<Tick>,
    prefix: Vec<Tick>,
    profiles: Vec<Vec<Profile>>,
    pitch: f64,
    unit: f64,
    gap: f64,
}

impl Sweep {
    pub fn new(rows: usize, height: f64, widest: f64, gap: f64, limit: usize) -> Option<Self> {
        // Use a binary pitch so stepped edges stay aligned across translations.
        let pitch = super::strip_tick(height + gap, limit.min(256).ilog2() as i32)?;
        let bands = ((height + gap) / pitch).floor() as usize;
        if !(1..=256).contains(&bands) {
            return None;
        }
        Some(Self {
            edge: vec![0; bands * 2],
            prefix: Vec::with_capacity(bands + 1),
            profiles: (0..rows).map(|_| Vec::new()).collect(),
            pitch,
            unit: super::strip_tick(widest + gap, 16)?,
            gap,
        })
    }

    pub fn add(&mut self, row: usize, angle: usize, points: &[(f64, f64)]) {
        if let Some(p) = Profile::with_limit(
            row,
            angle,
            points,
            self.pitch,
            self.unit,
            self.gap,
            self.edge.len() / 2,
        ) {
            self.profiles[row].push(p);
        }
    }

    pub fn probes(&self, row: usize) -> usize {
        self.profiles[row].iter().map(|p| 1 + (self.edge.len() - p.left.len()) / 2).sum()
    }

    pub fn reset(&mut self) {
        self.edge.fill(0);
    }

    /// Charge lost area and new steps on the exposed edge. An additional
    /// length penalty trades a tighter local fit against a shorter strip.
    pub fn place(&mut self, row: usize, penalty: i64) -> Option<(usize, f64, f64)> {
        let edge = &mut self.edge;
        prefix_costs(edge, &mut self.prefix);
        let mut best = None;
        for (id, p) in self.profiles[row].iter().enumerate() {
            // The old edge cost is constant across this entire comparison.
            for (band, x, score) in positions(edge, &self.prefix, p) {
                let length = x + p.width;
                let choice = (score + penalty * length, length, 2 * band, id, x);
                if best.is_none_or(|b| choice < b) {
                    best = Some(choice);
                }
            }
        }
        let (_, _, start, id, x) = best?;
        let p = &self.profiles[row][id];
        for (e, r) in edge[start..].iter_mut().zip(&p.right) {
            *e = x + r;
        }
        Some((p.angle, x as f64 * self.unit, (start / 2) as f64 * self.pitch))
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Step {
    pub variant: usize,
    pub band: usize,
    pub x: Tick,
}

struct Front {
    edge: Vec<Tick>,
    prefix: Vec<Tick>,
    path: Vec<Step>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Choice {
    score: Tick,
    band: usize,
    variant: usize,
    parent: usize,
    offset: Tick,
}

/// For a fixed inventory the total material is constant. Minimize the
/// area behind the front, charging half a band of extra area per unit of
/// exposed variation. This discourages deep, narrow, unusable gaps.
fn cost(edge: &[Tick]) -> Tick {
    edge.iter().sum::<Tick>() + edge.windows(2).map(|w| (w[1] - w[0]).abs()).sum::<Tick>()
}

/// Only band boundaries can be cut. Cache one running cost per boundary
/// and reuse it for every remaining row and orientation of this front.
fn prefix_costs(edge: &[Tick], prefix: &mut Vec<Tick>) {
    prefix.clear();
    prefix.push(0);
    let mut sum = 0;
    let mut previous = edge.first().copied().unwrap_or(0);
    for &[a, b] in edge.as_chunks::<2>().0 {
        sum += a + b + (a - previous).abs() + (b - a).abs();
        prefix.push(sum);
        previous = b;
    }
}

/// Return the first non-overlapping offset and the whole new edge cost
/// at each band. Subtracting two prefix costs also removes the old left
/// junction. The old right junction needs a separate correction (Strip.splice_cost).
fn positions<'a>(
    edge: &'a [Tick],
    prefix: &'a [Tick],
    p: &'a Profile,
) -> impl Iterator<Item = (usize, Tick, Tick)> + 'a {
    let len = p.left.len();
    let total = prefix[edge.len() / 2];
    (0..=(edge.len() - len) / 2).map(move |band| {
        let l = 2 * band;
        let r = l + len;
        let x = edge[l..r].iter().zip(&p.left).map(|(e, l)| e - l).fold(0, Tick::max);
        let mut score = total - prefix[r / 2] + prefix[band] + p.cost + len as Tick * x;
        if l > 0 {
            score += (edge[l - 1] - x - p.right[0]).abs();
        }
        if r < edge.len() {
            score += (edge[r] - x - p.right[len - 1]).abs() - (edge[r] - edge[r - 1]).abs();
        }
        (band, x, score)
    })
}

/// Mixed radix represents the remaining quantities. Consuming one copy
/// subtracts its stride. The opposite group needs the complementary key.
struct Inventory {
    strides: Vec<usize>,
    counts: Vec<usize>,
    depths: Vec<usize>,
    cap: usize,
}

impl Inventory {
    fn new(counts: &[usize], cap: usize, limit: usize) -> Option<Self> {
        let mut strides = vec![1; counts.len()];
        let mut slots = 1usize;
        for (stride, &n) in strides.iter_mut().zip(counts).rev() {
            *stride = slots;
            slots = slots.checked_mul(n + 1)?;
            if slots > limit.min(4096) {
                return None;
            }
        }
        let total = counts.iter().sum::<usize>();
        let depths = (0..slots)
            .map(|key| {
                total - strides.iter().zip(counts).map(|(s, n)| key / s % (n + 1)).sum::<usize>()
            })
            .collect::<Vec<_>>();
        // Complementary layers have equal sizes. Counting all nonempty,
        // non-full keys once plus a middle layer covers both half searches
        // even for odd quantities, where the second half is one step longer.
        let middle = depths.iter().filter(|&&d| d == total.div_ceil(2)).count();
        let cap = cap.min(limit.min(MAX_FRONTS) / (slots + middle - 2));
        (cap > 0).then(|| Self { strides, counts: counts.to_vec(), depths, cap })
    }

    fn parent(&self, key: usize, row: usize) -> Option<usize> {
        let stride = self.strides[row];
        let n = self.counts[row];
        (key / stride % (n + 1) < n).then_some(key + stride)
    }
}

/// Build at most `cap` distinct fronts per inventory. Process one target
/// bucket at a time to bound temporary proposals by variants × rows × cap.
fn extend(
    profiles: &[Profile],
    inv: &Inventory,
    height: usize,
    depth: usize,
    kept: &mut usize,
) -> Vec<Vec<Front>> {
    let slots = inv.depths.len();
    let mut groups: Vec<Vec<Front>> = (0..slots).map(|_| Vec::new()).collect();
    groups[slots - 1].push(Front {
        edge: vec![0; 2 * height],
        prefix: vec![0; height + 1],
        path: Vec::new(),
    });
    let mut choices = vec![];
    for d in 1..=depth {
        for (key, _) in inv.depths.iter().enumerate().filter(|&(_, v)| *v == d) {
            choices.clear();
            for (variant, p) in profiles.iter().enumerate() {
                if let Some(parent) = inv.parent(key, p.row) {
                    for (i, source) in groups[parent].iter().enumerate() {
                        choices.extend(positions(&source.edge, &source.prefix, p).map(
                            |(band, offset, score)| Choice {
                                score,
                                band,
                                variant,
                                parent: i,
                                offset,
                            },
                        ));
                    }
                }
            }
            // Leave room for multiple construction orders that yield the
            // same edge. Missing a distinct edge only reduces search breadth.
            let keep = 6 * inv.cap;
            if choices.len() > keep {
                choices.select_nth_unstable(keep);
                choices.truncate(keep);
            }
            choices.sort_unstable();
            let mut bucket: Vec<Front> = Vec::new();
            for c in &choices {
                let p = &profiles[c.variant];
                let source = &groups[key + inv.strides[p.row]][c.parent];
                let mut edge = source.edge.clone();
                for (v, r) in edge[2 * c.band..].iter_mut().zip(&p.right) {
                    *v = c.offset + r;
                }
                if bucket.iter().any(|s| s.edge == edge) {
                    continue;
                }
                let mut prefix = Vec::new();
                if d < depth {
                    prefix.reserve_exact(height + 1);
                    prefix_costs(&edge, &mut prefix);
                }
                let mut path = Vec::with_capacity(d);
                path.extend_from_slice(&source.path);
                path.push(Step { variant: c.variant, band: c.band, x: c.offset });
                bucket.push(Front { edge, prefix, path });
                if bucket.len() == inv.cap {
                    break;
                }
            }
            *kept += bucket.len();
            groups[key] = bucket;
        }
        for (group, &layer) in groups.iter_mut().zip(&inv.depths) {
            if layer == d - 1 {
                *group = Vec::new();
            }
        }
    }
    groups
}

/// The smallest gap-free separation of two fronts is the maximum of
/// their pointwise sums. Testing a pair costs O(bands), independent of
/// vertex count and group size. No copies are split or rounded.
pub(super) fn build(
    profiles: &[Profile],
    quantities: &[usize],
    height: usize,
    cap: usize,
    limit: usize,
) -> Option<(usize, Vec<Step>)> {
    // The quotient of the full height and its pitch can round above an
    // integer. In that case do not subtract an oversized profile length.
    if !(1..=MAX_BANDS).contains(&height) || profiles.iter().any(|p| p.left.len() > 2 * height) {
        return None;
    }
    let size = quantities.iter().sum::<usize>();
    let inv = Inventory::new(quantities, cap, limit)?;
    let mut kept = 0;
    let left = extend(profiles, &inv, height, size / 2, &mut kept);
    let reverse = profiles.iter().map(Profile::reverse).collect::<Vec<_>>();
    let right = extend(&reverse, &inv, height, size - size / 2, &mut kept);
    let mut best = Tick::MAX;
    let mut path = vec![];
    for (group, others) in left.iter().zip(right.iter().rev()) {
        for a in group {
            for b in others {
                let w = a.edge.iter().zip(&b.edge).map(|(a, b)| a + b).max()?;
                if w < best {
                    best = w;
                    path = a.path.clone();
                    path.extend(
                        b.path
                            .iter()
                            .map(|p| Step { x: w - p.x - profiles[p.variant].width, ..*p }),
                    );
                }
            }
        }
    }
    (path.len() == size).then_some((kept, path))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_band_requires_a_complete_pitch() {
        // With only one candidate, rounding the binary pitch up to four
        // leaves a height-three strip without a usable band.
        assert!(Sweep::new(1, 3., 1., 0., 1).is_none());
        assert!(Sweep::new(1, 4., 1., 0., 1).is_some());
    }

    #[test]
    fn profile_steps_preserve_the_two_limits_at_a_notch() {
        let p = Profile::new(
            0,
            0,
            &[(0., 0.), (4., 0.), (4., 1.), (1., 1.), (1., 2.), (0., 2.), (0., 0.)],
            1.,
            1.,
            0.,
        )
        .expect("L");
        assert_eq!(p.right, [4, 4, 1, 1]);
        assert_eq!(p.reverse().left, [0, 0, 3, 3]);
        assert_eq!(p.reverse().reverse().right, p.right);
        let mut prefix = Vec::new();
        let edge = [5, 4, 7, 6, 2, 0];
        prefix_costs(&edge, &mut prefix);
        let moves: Vec<_> = positions(&edge, &prefix, &p.reverse()).collect();
        assert_eq!(moves.len(), 2);
        for (band, offset, score) in moves {
            let start = 2 * band;
            let mut extended = edge;
            for (v, value) in extended[start..].iter_mut().zip(p.reverse().right) {
                *v = offset + value;
            }
            assert_eq!(score, cost(&extended));
            assert_eq!(offset, if start == 0 { 5 } else { 7 });
        }
    }

    #[test]
    fn cached_band_scores_match_rebuilding_the_whole_front() {
        let mut prefix = Vec::new();
        for bands in [1, 2, 3, 7, MAX_BANDS, 256] {
            let edge: Vec<_> = (0..2 * bands).map(|i| ((i * 73 + 11) % 41) as Tick).collect();
            prefix_costs(&edge, &mut prefix);
            for size in 1..=bands {
                let left: Vec<_> = (0..2 * size).map(|i| (i % 13) as Tick).collect();
                let right: Vec<_> = left.iter().map(|v| 30 - v).collect();
                let p = Profile { row: 0, angle: 0, width: 30, cost: cost(&right), left, right };
                for (band, x, score) in positions(&edge, &prefix, &p) {
                    let mut full = edge.clone();
                    for (v, r) in full[2 * band..].iter_mut().zip(&p.right) {
                        *v = x + r;
                    }
                    assert_eq!(score, cost(&full));
                }
            }
        }
    }

    #[test]
    fn odd_and_even_half_searches_obey_the_total_front_limit() {
        for qty in [vec![1, 1], vec![2, 1], vec![3, 1, 1], vec![4, 4, 3, 3], vec![64]] {
            let inv = Inventory::new(&qty, 8, 4096).expect("small inventory");
            let n = qty.iter().sum::<usize>();
            let total = [n / 2, n.div_ceil(2)]
                .into_iter()
                .map(|d| inv.depths.iter().filter(|&&k| k > 0 && k <= d).count())
                .sum::<usize>();
            assert!(total * inv.cap <= 4096);
            for (key, depth) in inv.depths.iter().enumerate() {
                assert_eq!(depth + inv.depths[inv.depths.len() - 1 - key], n);
                for i in 0..qty.len() {
                    if let Some(parent) = inv.parent(key, i) {
                        assert_eq!(inv.depths[parent] + 1, *depth);
                    }
                }
            }
        }
        assert!(Inventory::new(&[1; 32], 8, 200_000).is_none());
        assert!(Inventory::new(&[4, 4, 3, 3], 8, 400).is_none());
    }

    #[test]
    fn profile_grid_must_cover_the_entire_outline() {
        let outline = [(0., 0.), (2., 0.), (0., 2.), (0., 0.)];
        let pitch = 2. / MAX_BANDS as f64;
        let unit = 2. / 65_536.;
        let part = Profile::new(0, 0, &outline, pitch, unit, 0.).expect("both limits inclusive");
        assert_eq!(part.width, 65_536);
        assert_eq!(part.right.len(), 2 * MAX_BANDS);
        assert!(Profile::new(0, 0, &outline, pitch / 2., unit, 0.).is_none());
        assert!(Profile::new(0, 0, &outline, pitch, unit / 2., 0.).is_none());
        // Missing the translation to the bottom wall leaves an empty band.
        let shifted = outline.map(|(x, y)| (x, y + 1.));
        assert!(Profile::new(0, 0, &shifted, 1., 1., 0.).is_none());
        for height in [0, MAX_BANDS + 1] {
            assert!(build(std::slice::from_ref(&part), &[2], height, 8, 4096).is_none());
        }
    }

    #[test]
    fn overflowing_interpolation_cannot_be_clamped_to_a_valid_profile() {
        // The endpoints and grid scale can all be finite even when the
        // difference of two opposing x coordinates overflows. Reversing
        // the winding changes which side of the envelope overflows.
        let x = 2_f64.powi(1023);
        let unit = x / 32_768.;
        let mut outline = [(-x, 0.), (x, 2.), (x, 0.), (-x, 0.)];
        for _ in 0..2 {
            assert!(Profile::new(0, 0, &outline, 1., unit, 0.).is_none());
            // A single band needs only the original finite endpoints.
            assert!(Profile::new(0, 0, &outline, 2., unit, 0.).is_some());
            outline.reverse();
        }
    }

    #[test]
    fn oversized_profile_declines_before_unsigned_subtraction() {
        let part = Profile::new(0, 0, &[(0., 0.), (1., 0.), (0., 2.), (0., 0.)], 1., 1., 0.)
            .expect("part");
        assert!(build(&[part], &[2], 1, 8, 4096).is_none());
    }
}
