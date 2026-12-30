//! Check every held-out output, including misses, independently of the solver.
//! Pairwise checks scale with the number of parts, not with stock dimensions.

use super::*;
#[cfg(feature = "one-d")]
use bin_packing::one_d::{OneDOptions, OneDProblem, solve_1d};

// Containers, count certificate and solve-only duration. The standalone
// revision check uses the same validation as the ordinary tests.
pub(super) type Measurement = (usize, bool, Duration);

// Absolute low and high corners of the physical pieces, without kerf.
type Footprint<const D: usize> = ([u32; D], [u32; D]);

// Replay the geometry independently of both the solver and its cut flags.
// A prefix ending at 'edge' can be cut off when the next start leaves room
// for the blade. It suffices to try the first such partition since a subset
// of a slicing layout inherits its cuts (Packing.Slicing.Sliced.trim).
fn through_cuts<const D: usize>(parts: &mut [Footprint<D>], gap: u32) -> bool {
    if parts.len() < 2 {
        return true;
    }
    for axis in 0..D {
        parts.sort_unstable_by_key(|(lo, _)| lo[axis]);
        let mut edge = parts[0].1[axis];
        for i in 1..parts.len() {
            if u64::from(edge) + u64::from(gap) <= u64::from(parts[i].0[axis]) {
                let (left, right) = parts.split_at_mut(i);
                return through_cuts(left, gap) && through_cuts(right, gap);
            }
            edge = edge.max(parts[i].1[axis]);
        }
    }
    false
}

fn layout<const D: usize>(
    size: [u32; D],
    gap: u32,
    guillotine: bool,
    pieces: impl Iterator<Item = ([u32; D], [u32; D])>,
) {
    let mut occupied: Vec<Footprint<D>> = Vec::new();
    for (start, span) in pieces {
        let end: [u32; D] = std::array::from_fn(|i| start[i].checked_add(span[i]).expect("extent"));
        assert!((0..D).all(|i| span[i] > 0 && end[i] <= size[i]));
        for &(lo, hi) in &occupied {
            assert!((0..D).any(|i| u64::from(end[i]) + u64::from(gap) <= u64::from(lo[i])
                || u64::from(hi[i]) + u64::from(gap) <= u64::from(start[i])));
        }
        occupied.push((start, end));
    }
    assert!(!occupied.is_empty());
    assert!(!guillotine || through_cuts(&mut occupied, gap), "no complete through-cut sequence");
}

#[test]
fn holdout_through_cuts_require_clearance_across_the_entire_sheet() {
    // Each pair has a unit of clearance on some axis. The only possible
    // first cut is at x=2, where the horizontal arms leave no blade room.
    let mut arms = [([0, 0], [2, 1]), ([4, 0], [5, 3]), ([2, 4], [5, 5]), ([0, 2], [1, 5])];
    let physical = arms.map(|([x, y], [u, v])| ([x, y], [u - x, v - y]));
    layout([5, 5], 1, false, physical.into_iter());
    assert!(through_cuts(&mut arms, 0));
    assert!(!through_cuts(&mut arms, 1));
}

#[test]
#[should_panic(expected = "no complete through-cut sequence")]
fn holdout_through_cuts_reject_a_pinwheel_below_a_separable_layer() {
    // A first cut on z is legal. The five pieces beneath it tile a
    // 3 × 3 layer with no complete cut on x or y.
    let pieces = [
        ([0, 0, 0], [2, 1, 1]),
        ([2, 0, 0], [1, 2, 1]),
        ([1, 2, 0], [2, 1, 1]),
        ([0, 1, 0], [1, 2, 1]),
        ([1, 1, 0], [1, 1, 1]),
        ([0, 0, 1], [3, 3, 1]),
    ];
    layout([3, 3, 2], 0, true, pieces.into_iter());
}

#[cfg(feature = "one-d")]
pub(super) fn bars(p: OneDProblem, opts: OneDOptions, optimum: Option<usize>) -> Measurement {
    let target = optimum.expect("padded triple count");
    let data = p.clone();
    let start = Instant::now();
    let s = solve_1d(data, opts).expect("bar order");
    let elapsed = start.elapsed();
    assert!(s.unplaced.is_empty() && s.stock_count == s.layouts.len());
    assert!(s.stock_count >= target && (!s.exact || s.stock_count == target));
    assert!(s.lower_bound.is_none_or(|lb| lb <= target as f64));
    let b = &p.stock[0];
    let mut left: Vec<_> = p.demands.iter().map(|d| d.quantity).collect();
    for layout in &s.layouts {
        assert_eq!((&layout.stock_name, layout.stock_length), (&b.name, b.length));
        assert!(!layout.cuts.is_empty());
        let mut used = (layout.cuts.len() as u32 - 1) * b.kerf;
        for cut in &layout.cuts {
            let i = cut.name.parse::<usize>().expect("row");
            assert_eq!(cut.length, p.demands[i].length);
            left[i] = left[i].checked_sub(1).expect("duplicate cut");
            used += cut.length;
        }
        assert_eq!(used, layout.used_length);
        assert!(used <= b.length - b.trim);
        assert_eq!(layout.remaining_length, b.length - b.trim - used);
    }
    assert!(left.into_iter().all(|n| n == 0));
    (s.stock_count, s.exact, elapsed)
}

pub(super) fn sheets(p: TwoDProblem, opts: TwoDOptions, optimum: Option<usize>) -> Measurement {
    let data = p.clone();
    let slicing = opts.guillotine_required;
    let start = Instant::now();
    let s = solve_2d(data, opts).expect("sheet order");
    let elapsed = start.elapsed();
    assert_eq!(s.sheet_count, s.layouts.len());
    assert!(s.unplaced.is_empty() && (!slicing || s.guillotine));
    let lower = bin_packing::two_d::lower_bound_2d(&p).expect("sheet bound");
    let target = optimum.unwrap_or(s.sheet_count);
    assert!(lower <= target && target <= s.sheet_count);
    let b = &p.sheets[0];
    let mut left: Vec<_> = p.demands.iter().map(|d| d.quantity).collect();
    for l in &s.layouts {
        assert_eq!((&l.sheet_name, l.width, l.height), (&b.name, b.width, b.height));
        layout(
            [b.width, b.height],
            b.kerf,
            s.guillotine,
            l.placements.iter().map(|t| {
                let i = t.name.parse::<usize>().expect("row");
                let d = &p.demands[i];
                left[i] = left[i].checked_sub(1).expect("duplicate panel");
                assert!(d.can_rotate || !t.rotated);
                let size = if t.rotated { [d.height, d.width] } else { [d.width, d.height] };
                assert_eq!([t.width, t.height], size);
                ([t.x, t.y], size)
            }),
        );
    }
    assert!(left.into_iter().all(|n| n == 0));
    (s.sheet_count, lower == s.sheet_count, elapsed)
}

#[cfg(feature = "three-d")]
pub(super) fn boxes(p: ThreeDProblem, opts: ThreeDOptions, optimum: Option<usize>) -> Measurement {
    let data = p.clone();
    let slicing = opts.guillotine_required;
    let start = Instant::now();
    let s = solve_3d(data, opts).expect("box order");
    let elapsed = start.elapsed();
    assert_eq!(s.bin_count, s.layouts.len());
    assert!(s.unplaced.is_empty() && (!slicing || s.guillotine));
    let target = optimum.unwrap_or(s.bin_count);
    assert!(s.lower_bound.is_none_or(|lb| lb <= target as f64));
    assert!(target <= s.bin_count && (!s.exact || s.bin_count == target));
    let b = &p.bins[0];
    let mut left: Vec<_> = p.demands.iter().map(|d| d.quantity).collect();
    for l in &s.layouts {
        assert_eq!(
            (&l.bin_name, l.width, l.height, l.depth),
            (&b.name, b.width, b.height, b.depth)
        );
        layout(
            [b.width, b.height, b.depth],
            0,
            s.guillotine,
            l.placements.iter().map(|t| {
                let i = t.name.parse::<usize>().expect("row");
                let d = &p.demands[i];
                left[i] = left[i].checked_sub(1).expect("duplicate carton");
                assert!(d.allowed_rotations.contains(t.rotation));
                assert_eq!(
                    (t.width, t.height, t.depth),
                    t.rotation.apply(d.width, d.height, d.depth)
                );
                ([t.x, t.y, t.z], [t.width, t.height, t.depth])
            }),
        );
    }
    assert!(left.into_iter().all(|n| n == 0));
    (s.bin_count, s.exact, elapsed)
}

#[cfg(test)]
fn holdout<P, O>(
    expected: usize,
    cases: impl Iterator<Item = (P, O, usize)>,
    solve: fn(P, O, Option<usize>) -> Measurement,
) {
    let mut total = 0;
    let mut hits = 0;
    let mut elapsed = Duration::ZERO;
    for (p, opts, target) in cases {
        let (used, _, time) = solve(p, opts, Some(target));
        hits += usize::from(used == target);
        total += 1;
        elapsed += time;
    }
    assert_eq!(total, expected);
    eprintln!("Held-out optima {hits}/{total}, solve time {elapsed:?}");
}

#[cfg(feature = "one-d")]
#[test]
fn holdout_bars() {
    holdout(24, holdout::bars(), bars);
}

#[cfg(feature = "three-d")]
#[test]
fn holdout_expanded() {
    let cases =
        holdout::boxes().filter_map(|(p, opts, n)| holdout::expanded(&p).map(|e| (e, opts, n)));
    holdout(16, cases, boxes);
}

#[test]
fn holdout_sheets() {
    holdout(64, holdout::sheets(), sheets);
    holdout(64, holdout::reoriented_sheets(), sheets);
    for (p, opts, n) in holdout::sheet_negatives() {
        assert_eq!(sheets(p, opts, Some(n)).0, n);
    }
    for (p, opts, n) in holdout::dense_sheet_misses() {
        assert_eq!(bin_packing::two_d::lower_bound_2d(&p).expect("dense miss lb"), 1);
        assert_eq!(sheets(p, opts, Some(n)).0, n);
    }
}

#[cfg(feature = "three-d")]
#[test]
fn holdout_boxes() {
    holdout(64, holdout::boxes(), boxes);
    holdout(64, holdout::reoriented_boxes(), boxes);
    for (p, opts, n) in holdout::box_negatives() {
        assert_eq!(boxes(p, opts, Some(n)).0, n);
    }
    for (p, opts) in holdout::dense_box_misses() {
        let sol = solve_3d(p.clone(), opts.clone()).expect("dense 3d miss");
        assert_eq!(sol.lower_bound, Some(1.0), "dense miss must stay at LB=1 to exercise recovery");
        assert!(!sol.exact);
        assert!(boxes(p, opts, None).0 >= 2);
    }
}

#[cfg(test)]
fn replay<P, O>(cases: Vec<(P, O)>, solve: fn(P, O, Option<usize>) -> Measurement) {
    let total = cases.len();
    let mut containers = 0;
    let mut elapsed = Duration::ZERO;
    for (p, opts) in cases {
        let (used, _, time) = solve(p, opts, None);
        containers += used;
        elapsed += time;
    }
    eprintln!(
        "Industrial geometry, {total} orders, {containers} containers, solve time {elapsed:?}"
    );
}

#[test]
#[ignore = "set BIN_PACKING_GLASS_DIR to the extracted ROADEF/EURO dataset_A directory"]
fn holdout_glass() {
    let path = std::env::var_os("BIN_PACKING_GLASS_DIR").expect("dataset_A directory");
    replay(holdout::industrial_sheets(std::path::Path::new(&path)), sheets);
}

#[cfg(feature = "three-d")]
#[test]
#[ignore = "set BIN_PACKING_SHELF_DIR to the OR-Library product and bay data directory"]
fn holdout_shelf() {
    let path = std::env::var_os("BIN_PACKING_SHELF_DIR").expect("stockroom data directory");
    replay(holdout::industrial_boxes(std::path::Path::new(&path)), boxes);
}
