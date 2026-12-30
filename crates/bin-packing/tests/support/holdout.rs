//! Frozen evaluation inputs, independent of the contour and section development cases.
//! Keep all seeds, including misses. The solver neither generates nor filters these orders.

#[cfg(feature = "one-d")]
use bin_packing::one_d::{CutDemand1D, OneDOptions, OneDProblem, Stock1D};
#[cfg(feature = "three-d")]
use bin_packing::three_d::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDOptions, ThreeDProblem};
use bin_packing::two_d::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};
use std::path::Path;

// Each bar can hold exactly one padded triple. Total padded load matches
// the same number of bars, so the repetition count is optimal.
#[cfg(feature = "one-d")]
pub(super) fn bars() -> impl Iterator<Item = (OneDProblem, OneDOptions, usize)> {
    (0..24).map(|id| {
        let n = 18 + id * 3;
        let (kerf, trim) = (id as u32 % 4, id as u32 % 5);
        let a = 20 + id as u32 % 17;
        let b = 31 + (id as u32 * 3) % 16;
        let demands = [a, b, 109 - a - b]
            .into_iter()
            .enumerate()
            .map(|(i, padded)| CutDemand1D {
                name: i.to_string(),
                length: padded - kerf,
                quantity: n,
            })
            .collect();
        let stock = vec![Stock1D {
            name: "bar".into(),
            length: 109 + trim - kerf,
            kerf,
            trim,
            cost: 1.0,
            available: None,
        }];
        let options = OneDOptions { seed: Some(0x6917_0000 + id as u64), ..Default::default() };
        (OneDProblem { stock, demands }, options, n)
    })
}

// Use an explicit sequence independent of library RNG changes and pointer width.
struct Sequence(u64);
impl Sequence {
    fn next(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 32) % n as u64) as usize
    }
}

type Tile<const D: usize> = ([u32; D], [u32; D]);
pub(super) const SEED: u64 = 0x84a5_0fe8_d572_b61d;

// Sample a splittable leaf and direction uniformly among eligible pairs.
// The smallest side is 8, and all remaining leaves would have sides <= 15 if none
// could split again. At most 20 such leaves cannot cover the initial stock.
// Only the certificate checker needs the original placement coordinates.
pub(super) fn partition<const D: usize>(id: usize, seed: u64) -> ([u32; D], Vec<Tile<D>>, usize) {
    let mut rng = Sequence(seed ^ (D as u64 * 173 + id as u64));
    let stock = std::array::from_fn(|_| 72 + rng.next(122) as u32);
    let n = [6, 9, 14, 5, 15, 16, 17, 8, 18, 19, 20, 9, 7, 10, 13, 11][id % 16];
    let mut leaves = vec![([0; D], stock)];
    while leaves.len() < n {
        let cuts: Vec<_> = leaves
            .iter()
            .enumerate()
            .flat_map(|(i, (_, size))| {
                (0..D).filter_map(move |a| (size[a] >= 16).then_some((i, a)))
            })
            .collect();
        let (i, a) = cuts[rng.next(cuts.len())];
        let (mut origin, mut size) = leaves[i];
        let cut = 8 + rng.next(size[a] as usize - 15) as u32;
        leaves[i].1[a] = cut;
        origin[a] += cut;
        size[a] -= cut;
        leaves.push((origin, size));
    }
    for i in (1..n).rev() {
        leaves.swap(i, rng.next(i + 1));
    }
    // Remove material along every axis, changing the axis even within one order.
    // A second copy of each row reuses the same witness in a second container.
    let copies = if id % 4 == 3 { 2 } else { 1 };
    let mut load = 0;
    for i in 0..n {
        let axis = (i + id) % D;
        let side = &mut leaves[i].1[axis];
        *side -= (*side / (8 + rng.next(19) as u32)).max(1);
        let (lo, size) = leaves[i];
        assert!((0..D).all(|a| size[a] > 0 && lo[a] + size[a] <= stock[a]));
        for &(other, extent) in &leaves[..i] {
            assert!((0..D).any(|a| lo[a] + size[a] <= other[a] || other[a] + extent[a] <= lo[a]));
        }
        load += size.iter().product::<u32>();
    }
    // The physical volume bound is tight. Two-copy orders use zero kerf.
    assert_eq!((load * copies as u32).div_ceil(stock.iter().product()), copies as u32);
    (stock, leaves, copies)
}

fn sheet(width: u32, height: u32, kerf: u32) -> Sheet2D {
    Sheet2D {
        name: "stock".into(),
        width,
        height,
        kerf,
        edge_kerf_relief: false,
        cost: 1.0,
        quantity: None,
    }
}

pub(super) fn sheets() -> impl Iterator<Item = (TwoDProblem, TwoDOptions, usize)> {
    sheets_with(SEED, 64)
}

pub(super) fn sheets_with(
    seed: u64,
    count: usize,
) -> impl Iterator<Item = (TwoDProblem, TwoDOptions, usize)> {
    (0..count).map(move |id| {
        let ([w, h], parts, copies) = partition::<2>(id, seed);
        let kerf = if copies == 2 { 0 } else { (id % 4) as u32 };
        let sheets = vec![sheet(w - kerf, h - kerf, kerf)];
        let demands = parts
            .into_iter()
            .enumerate()
            .map(|(i, (_, [x, y]))| RectDemand2D {
                name: i.to_string(),
                width: x - kerf,
                height: y - kerf,
                can_rotate: (i + id) % 5 < 2,
                quantity: copies,
            })
            .collect();
        let opts = TwoDOptions {
            seed: Some(0x5f43_1000 + id as u64),
            guillotine_required: id % 5 == 0,
            ..Default::default()
        };
        (TwoDProblem { sheets, demands }, opts, copies)
    })
}

#[cfg(feature = "three-d")]
fn bin([width, height, depth]: [u32; 3]) -> Bin3D {
    Bin3D { name: "stock".into(), width, height, depth, quantity: None, cost: 1.0 }
}

#[cfg(feature = "three-d")]
pub(super) fn boxes() -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions, usize)> {
    boxes_with(SEED, 64)
}

#[cfg(feature = "three-d")]
pub(super) fn boxes_with(
    seed: u64,
    count: usize,
) -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions, usize)> {
    (0..count).map(move |id| {
        let (stock, parts, copies) = partition::<3>(id, seed);
        let demands = parts
            .into_iter()
            .enumerate()
            .map(|(i, (_, [width, height, depth]))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity: copies,
                allowed_rotations: if id % 5 == 0 || i % 4 == 1 {
                    RotationMask3D::ALL
                } else if i % 4 == 2 {
                    RotationMask3D::UPRIGHT
                } else {
                    RotationMask3D::XYZ
                },
            })
            .collect();
        let opts = ThreeDOptions {
            seed: Some(0x7e23_0000 + id as u64),
            guillotine_required: id % 7 == 0,
            ..Default::default()
        };
        (ThreeDProblem { bins: vec![bin(stock)], demands }, opts, copies)
    })
}

// Preserve inventory, orientation masks and item order while expanding
// grouped quantities into independently named rows.
#[cfg(feature = "three-d")]
pub(super) fn expanded(problem: &ThreeDProblem) -> Option<ThreeDProblem> {
    if problem.demands.iter().all(|d| d.quantity == 1) {
        return None;
    }
    let demands = problem
        .demands
        .iter()
        .flat_map(|d| std::iter::repeat_n(d, d.quantity))
        .enumerate()
        .map(|(i, d)| BoxDemand3D { name: i.to_string(), quantity: 1, ..d.clone() })
        .collect();
    Some(ThreeDProblem { bins: problem.bins.clone(), demands })
}

#[allow(dead_code, reason = "Used by packing_challenges and holdout_timing")]
pub(super) fn reoriented_sheets() -> impl Iterator<Item = (TwoDProblem, TwoDOptions, usize)> {
    sheets().enumerate().map(|(id, (mut problem, opts, copies))| {
        let mut rng = Sequence(0x2d00_dead_beef ^ id as u64);
        for d in &mut problem.demands {
            if d.can_rotate && rng.next(2) == 1 {
                std::mem::swap(&mut d.width, &mut d.height);
            }
        }
        (problem, opts, copies)
    })
}

#[cfg(feature = "three-d")]
#[allow(dead_code, reason = "Used by packing_challenges and holdout_timing")]
pub(super) fn reoriented_boxes() -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions, usize)> {
    boxes().enumerate().map(|(id, (mut problem, opts, copies))| {
        let mut rng = Sequence(0x3d00_dead_beef ^ id as u64);
        for d in &mut problem.demands {
            let rots: Vec<_> = d.allowed_rotations.iter().collect();
            if rots.len() > 1 {
                let r = rots[rng.next(rots.len())];
                (d.width, d.height, d.depth) = r.apply(d.width, d.height, d.depth);
            }
        }
        (problem, opts, copies)
    })
}

// Small negative controls for exhaustive Lean exclusion. Each has area or
// volume bound one but requires two containers via a conflicting pair or
// forced-axis triple.
pub(super) fn sheet_negatives() -> impl Iterator<Item = (TwoDProblem, TwoDOptions, usize)> {
    [([10, 10], vec![[6, 8], [7, 7]]), ([3, 5], vec![[2, 2], [2, 2], [3, 2]])].into_iter().map(
        |([w, h], parts)| {
            let demands = parts
                .into_iter()
                .enumerate()
                .map(|(i, [width, height])| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity: 1,
                    can_rotate: false,
                })
                .collect();
            (TwoDProblem { sheets: vec![sheet(w, h, 0)], demands }, TwoDOptions::default(), 2)
        },
    )
}

// Dense pairwise-feasible negative controls with LB=1 that exercise the full
// 2D recovery miss path (too large for exhaustive unit-grid Lean exclusion).
#[allow(dead_code, reason = "Used by packing_challenges and holdout_timing")]
pub(super) fn dense_sheet_misses() -> impl Iterator<Item = (TwoDProblem, TwoDOptions, usize)> {
    // 99.4% fill, pairwise-feasible, LB=1; the four 60x40/40x60 blocks force a
    // 20x20 central hole so 21x10 cannot fit on one sheet.
    let mut codex_pinwheel = vec![[60, 40], [60, 40], [40, 60], [40, 60], [21, 10]];
    for w in 1..=5u32 {
        for h in 1..=4u32 {
            if !(w == 5 && h == 4) {
                codex_pinwheel.push([w, h]);
            }
        }
    }
    std::iter::once(([100, 100], codex_pinwheel)).map(|([w, h], parts)| {
        let demands = parts
            .into_iter()
            .enumerate()
            .map(|(i, [width, height])| RectDemand2D {
                name: i.to_string(),
                width,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .collect();
        (TwoDProblem { sheets: vec![sheet(w, h, 0)], demands }, TwoDOptions::default(), 2)
    })
}

#[cfg(feature = "three-d")]
pub(super) fn box_negatives() -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions, usize)> {
    [([10, 10, 2], vec![[6, 8, 2], [7, 7, 2]]), ([3, 3, 4], vec![[3, 3, 1], [2, 2, 2], [3, 3, 2]])]
        .into_iter()
        .map(|(stock, parts)| {
            let demands = parts
                .into_iter()
                .enumerate()
                .map(|(i, [width, height, depth])| BoxDemand3D {
                    name: i.to_string(),
                    width,
                    height,
                    depth,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .collect();
            (ThreeDProblem { bins: vec![bin(stock)], demands }, ThreeDOptions::default(), 2)
        })
}

// Dense pairwise-feasible 3D miss controls with true strengthened LB=1 that
// pass `restrict()` and exercise both `block_join` branching and `section_sweep`
// in `sections::recover`.
#[cfg(feature = "three-d")]
#[allow(dead_code, reason = "Used by packing_challenges and holdout_timing")]
pub(super) fn dense_box_misses() -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions)> {
    // 16 boxes in 100^3 (95.1% volume, slack * 16 <= 10^6, pass = 680 <= 768,
    // y/z in {25, 35, 40} so axis-0 `restrict()` passes, strengthened LB = 1;
    // unproven timing control where current solvers use 2 bins).
    let boxes = [
        (52, 40, 35, false),
        (52, 35, 40, false),
        (48, 40, 35, true),
        (48, 35, 40, true),
        (55, 40, 25, false),
        (55, 25, 40, false),
        (55, 35, 25, true),
        (55, 25, 35, true),
        (54, 40, 25, false),
        (54, 25, 40, false),
        (53, 40, 25, true),
        (53, 25, 40, true),
        (49, 40, 35, false),
        (49, 35, 40, false),
        (57, 40, 25, false),
        (57, 25, 40, false),
    ];
    let demands = boxes
        .into_iter()
        .enumerate()
        .map(|(i, (width, height, depth, all_rot))| BoxDemand3D {
            name: i.to_string(),
            width,
            height,
            depth,
            quantity: 1,
            allowed_rotations: if all_rot { RotationMask3D::ALL } else { RotationMask3D::XYZ },
        })
        .collect();
    std::iter::once((
        ThreeDProblem { bins: vec![bin([100, 100, 100])], demands },
        ThreeDOptions { seed: Some(1200), ..Default::default() },
    ))
}

/// Saint-Gobain ROADEF/EURO glass cutting challenge, set A, Table 5 stock dimensions.
/// https://roadef.org/challenge/2018/en/instances.php
/// https://roadef.org/challenge/2018/files/Challenge_Rules.pdf
/// Extract https://roadef.org/challenge/2018/files/dataset_A.zip
/// (SHA-256 f9e2f3c9c89fe41cde377225cbfe47fedd60b203d7c51f33e6b920e8b9caec67)
/// and point BIN_PACKING_GLASS_DIR at the directory containing A1_batch.csv.
/// Geometry only. Keep guillotine cuts and rotations, omit defects, stack
/// sequence and machine-specific spacing. Counts do not score the original challenge.
pub(super) fn industrial_sheets(path: &Path) -> Vec<(TwoDProblem, TwoDOptions)> {
    let mut total = 0;
    let mut cases = Vec::new();
    for batch in 1..=20 {
        let raw =
            std::fs::read_to_string(path.join(format!("A{batch}_batch.csv"))).expect("glass order");
        let mut lines = raw.lines();
        assert_eq!(lines.next(), Some("ITEM_ID;LENGTH_ITEM;WIDTH_ITEM;STACK;SEQUENCE"));
        let demands: Vec<_> = lines
            .enumerate()
            .map(|(i, line)| {
                let [id, width, height, _, _] = fields(line.split(';'));
                assert_eq!(id as usize, i);
                RectDemand2D { name: i.to_string(), width, height, quantity: 1, can_rotate: true }
            })
            .collect();
        total += demands.len();
        let problem = TwoDProblem { sheets: vec![sheet(6000, 3210, 0)], demands };
        let options =
            TwoDOptions { seed: Some(1), guillotine_required: true, ..Default::default() };
        cases.push((problem, options));
    }
    assert_eq!(total, 2039);
    cases
}

fn fields<'a, const N: usize>(mut words: impl Iterator<Item = &'a str>) -> [u32; N] {
    let result = std::array::from_fn(|_| {
        words.next().expect("missing column").parse().expect("integer column")
    });
    assert!(words.next().is_none());
    result
}

/// N. P. Hoare & J. E. Beasley, Placing boxes on shelves, OR-Library.
/// https://people.brunel.ac.uk/~mastjjb/jeb/orlib/boxinfo.html
/// Set BIN_PACKING_SHELF_DIR to a directory with the following files from
/// https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/ (SHA-256)
/// products.txt f814947ad7f2cfe2bf43fa3a5ee8d087ecf35f442376a25afa50f72f6147e52e
/// baytp1.txt 9a9b06a40628e87d03fbe36e6a0db220043e4fe45891cc9c2d7498b394621c63
/// Use all product quantities and the full available bay height. For repeatable
/// runtime, partition each family into consecutive groups of up to 24 product
/// rows. Allow all axis permutations and unlimited identical bays per group.
/// Omit shelf partitions, handling gaps and bay order.
#[cfg(feature = "three-d")]
pub(super) fn industrial_boxes(path: &Path) -> Vec<(ThreeDProblem, ThreeDOptions)> {
    let read =
        |name: &str| std::fs::read_to_string(path.join(name)).expect("OR-Library stockroom data");
    let bays = read("baytp1.txt");
    let bays: Vec<_> = bays
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| fields::<4>(l.split_whitespace()))
        .collect();
    assert_eq!(bays.len(), 350);
    assert!(bays.iter().all(|b| *b == bays[0]));
    let [w, _, d, h] = bays[0];
    let mut families = std::collections::BTreeMap::new();
    let mut copies = 0;
    for line in read("products.txt").lines().filter(|l| !l.trim().is_empty()) {
        let [family, q, width, height, depth] = fields(line.split_whitespace());
        copies += q;
        families.entry(family).or_insert_with(Vec::new).push((width, height, depth, q));
    }
    assert_eq!(families.len(), 67);
    assert_eq!(families.values().map(Vec::len).sum::<usize>(), 6000);
    assert_eq!(copies, 17793);
    let mut cases = Vec::new();
    for family in families.values() {
        for chunk in family.chunks(24) {
            let demands = chunk
                .iter()
                .enumerate()
                .map(|(i, &(width, height, depth, q))| BoxDemand3D {
                    name: i.to_string(),
                    width,
                    height,
                    depth,
                    quantity: q as usize,
                    allowed_rotations: RotationMask3D::ALL,
                })
                .collect();
            let problem = ThreeDProblem { bins: vec![bin([w, h, d])], demands };
            let options = ThreeDOptions { seed: Some(1), ..Default::default() };
            cases.push((problem, options));
        }
    }
    cases
}
