//! Shared constructive tilings and independent cell-by-cell verification.

use super::{Placement2D, RectDemand2D, Sheet2D, TwoDProblem};

pub(super) const PER_FAMILY: u32 = 40;
pub(super) const FAMILIES: [&str; 4] =
    ["split", "pinwheel", "split with slack", "pinwheel with slack"];

pub(super) fn challenge(id: u32) -> (TwoDProblem, Vec<Placement2D>) {
    let seed = id % PER_FAMILY;
    let pinwheel = (id / PER_FAMILY) % 2 == 1;
    let slack = id >= 2 * PER_FAMILY;
    // A specified generator keeps the same dataset across platforms and rand versions.
    let mut state = seed + 1;
    let mut draw = |limit: u32| {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state % limit
    };
    let (w, h) = (64 + draw(25), 56 + draw(25));
    let kerf = seed % 2;
    let sheet = Sheet2D {
        name: "stock".into(),
        width: w - kerf,
        height: h - kerf,
        kerf,
        cost: 1.0,
        quantity: None,
        edge_kerf_relief: false,
    };
    // Tile the padded stock. Trimming one kerf off each tile's right and bottom
    // edges gives a witness on the physical sheet, even at diagonal contacts.
    let mut tiles = if pinwheel {
        let (a, b) = (12 + draw(10), w - 12 - draw(10));
        let (c, d) = (11 + draw(9), h - 11 - draw(9));
        vec![
            (0, 0, b, c),
            (b, 0, w - b, d),
            (a, d, w - a, h - d),
            (0, c, a, h - c),
            (a, c, b - a, d - c),
        ]
    } else {
        vec![(0, 0, w, h)]
    };
    while tiles.len() < 6 + (seed % 7) as usize {
        let i = tiles
            .iter()
            .enumerate()
            .max_by_key(|&(_, &(_, _, w, h))| u64::from(w) * u64::from(h))
            .expect("nonempty partition")
            .0;
        let (x, y, w, h) = tiles.swap_remove(i);
        if w >= 2 * h || (h < 2 * w && draw(2) == 0) {
            let cut = w / 3 + draw(w / 3);
            tiles.extend([(x, y, cut, h), (x + cut, y, w - cut, h)]);
        } else {
            let cut = h / 3 + draw(h / 3);
            tiles.extend([(x, y, w, cut), (x, y + cut, w, h - cut)]);
        }
    }
    for i in (1..tiles.len()).rev() {
        tiles.swap(i, draw((i + 1) as u32) as usize);
    }
    let mut demands = Vec::new();
    let mut witness = Vec::new();
    for (i, (x, y, w, h)) in tiles.into_iter().enumerate() {
        let shrink = if slack && i.is_multiple_of(2) { w.div_ceil(16) } else { 0 };
        let (width, height) = (w - kerf - shrink, h - kerf);
        let can_rotate = seed & 2 != 0 && i.is_multiple_of(2);
        let rotated = can_rotate && width != height && draw(2) == 0;
        demands.push(RectDemand2D {
            name: i.to_string(),
            width: if rotated { height } else { width },
            height: if rotated { width } else { height },
            quantity: 1,
            can_rotate,
        });
        witness.push(Placement2D { name: i.to_string(), x, y, width, height, rotated });
    }
    (TwoDProblem { sheets: vec![sheet], demands }, witness)
}

// Independently rasterize the padded pieces and account for each source row.
pub(super) fn verify<'a>(
    problem: &TwoDProblem,
    sheets: impl Iterator<Item = &'a [Placement2D]>,
    tight: bool,
) {
    let s = &problem.sheets[0];
    let stride = (s.width + s.kerf) as usize;
    let mut counts = vec![0; problem.demands.len()];
    for placements in sheets {
        assert!(!placements.is_empty());
        let mut cells = vec![false; stride * (s.height + s.kerf) as usize];
        for p in placements {
            let i = p.name.parse::<usize>().expect("source row");
            counts[i] += 1;
            let d = &problem.demands[i];
            assert!(!p.rotated || d.can_rotate);
            let size = if p.rotated { (d.height, d.width) } else { (d.width, d.height) };
            assert_eq!((p.width, p.height), size);
            assert!(p.width > 0 && p.height > 0);
            assert!(u64::from(p.x) + u64::from(p.width) <= u64::from(s.width));
            assert!(u64::from(p.y) + u64::from(p.height) <= u64::from(s.height));
            for row in p.y..p.y + p.height + s.kerf {
                let start = row as usize * stride + p.x as usize;
                let span = &mut cells[start..start + (p.width + s.kerf) as usize];
                assert!(!span.contains(&true), "overlap or missing kerf");
                span.fill(true);
            }
        }
        assert!(!tight || cells.iter().all(|&used| used));
    }
    for (count, d) in counts.iter().zip(&problem.demands) {
        assert_eq!(*count, d.quantity);
    }
}

pub(super) fn verified_problem(id: u32) -> TwoDProblem {
    let (problem, witness) = challenge(id);
    verify(&problem, std::iter::once(witness.as_slice()), id < 2 * PER_FAMILY);
    problem
}
