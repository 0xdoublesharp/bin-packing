//! Constructive one-bin instances independent of the 3D constructors.

use bin_packing::three_d::{
    Bin3D, BoxDemand3D, Placement3D, Rotation3D, RotationMask3D, ThreeDProblem,
};

pub(super) const PER_FAMILY: u32 = 40;
pub(super) const FAMILIES: [&str; 4] =
    ["split", "pinwheel", "split with slack", "pinwheel with slack"];

pub(super) fn verified_problem(id: u32) -> ThreeDProblem {
    let seed = id % PER_FAMILY;
    let pinwheel = (id / PER_FAMILY) % 2 == 1;
    let slack = id >= 2 * PER_FAMILY;
    let mut state = seed + 1;
    let mut draw = |limit: u32| {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state % limit
    };
    let [w, h, d] = [24 + draw(21), 24 + draw(21), 24 + draw(21)];
    // Start with a solid bin or five interlocked prisms. Every instance
    // splits at least one prism in depth, then cuts the largest box.
    let mut blocks = if pinwheel {
        let (a, b) = (w / 5 + draw(w / 6), w - w / 5 - draw(w / 6));
        let (c, e) = (h / 5 + draw(h / 6), h - h / 5 - draw(h / 6));
        vec![
            ([0, 0, 0], [b, c, d]),
            ([b, 0, 0], [w - b, e, d]),
            ([a, e, 0], [w - a, h - e, d]),
            ([0, c, 0], [a, h - c, d]),
            ([a, c, 0], [b - a, e - c, d]),
        ]
    } else {
        vec![([0; 3], [w, h, d])]
    };
    let initial = blocks.len();
    while blocks.len() < 6 + (seed % 7) as usize {
        let i = blocks
            .iter()
            .enumerate()
            .max_by_key(|(_, (_, size))| size.iter().product::<u32>())
            .expect("nonempty partition")
            .0;
        let (mut origin, mut size) = blocks[i];
        let axis = if blocks.len() == initial {
            2
        } else {
            (0..3).max_by_key(|&axis| size[axis]).expect("three axes")
        };
        let cut = size[axis] / 3 + draw(size[axis] / 3);
        blocks[i].1[axis] = cut;
        origin[axis] += cut;
        size[axis] -= cut;
        blocks.push((origin, size));
    }
    for i in (1..blocks.len()).rev() {
        blocks.swap(i, draw((i + 1) as u32) as usize);
    }
    let mut demands = Vec::new();
    let mut witness = Vec::new();
    for (i, ([x, y, z], [mut width, height, depth])) in blocks.into_iter().enumerate() {
        if slack && i.is_multiple_of(2) {
            width -= width.div_ceil(16);
        }
        let mask = [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL][i % 3];
        let rotation =
            mask.iter().nth(draw(mask.iter().count() as u32) as usize).expect("rotation");
        let inverse = match rotation {
            Rotation3D::Yzx => Rotation3D::Zxy,
            Rotation3D::Zxy => Rotation3D::Yzx,
            other => other,
        };
        let (a, b, c) = inverse.apply(width, height, depth);
        demands.push(BoxDemand3D {
            name: i.to_string(),
            width: a,
            height: b,
            depth: c,
            quantity: 1,
            allowed_rotations: mask,
        });
        witness.push(Placement3D { name: i.to_string(), x, y, z, width, height, depth, rotation });
    }
    let bin =
        Bin3D { name: "stock".into(), width: w, height: h, depth: d, cost: 1.0, quantity: None };
    let problem = ThreeDProblem { bins: vec![bin], demands };
    verify(&problem, std::iter::once(witness.as_slice()), !slack);
    problem
}

// Replay each occupied unit cell without consulting the solver's free spaces.
pub(super) fn verify<'a>(
    problem: &ThreeDProblem,
    layouts: impl Iterator<Item = &'a [Placement3D]>,
    tight: bool,
) {
    let b = &problem.bins[0];
    let mut counts = vec![0; problem.demands.len()];
    for placements in layouts {
        assert!(!placements.is_empty());
        let mut cells = vec![false; (b.width * b.height * b.depth) as usize];
        for p in placements {
            let i = p.name.parse::<usize>().expect("source row");
            let row = &problem.demands[i];
            counts[i] += 1;
            assert!(row.allowed_rotations.contains(p.rotation));
            assert_eq!(
                p.rotation.apply(row.width, row.height, row.depth),
                (p.width, p.height, p.depth)
            );
            assert!(p.width > 0 && p.height > 0 && p.depth > 0);
            assert!(u64::from(p.x) + u64::from(p.width) <= u64::from(b.width));
            assert!(u64::from(p.y) + u64::from(p.height) <= u64::from(b.height));
            assert!(u64::from(p.z) + u64::from(p.depth) <= u64::from(b.depth));
            for z in p.z..p.z + p.depth {
                for y in p.y..p.y + p.height {
                    let start = ((z * b.height + y) * b.width + p.x) as usize;
                    let span = &mut cells[start..start + p.width as usize];
                    assert!(!span.contains(&true), "overlapping boxes");
                    span.fill(true);
                }
            }
        }
        assert!(!tight || cells.iter().all(|&occupied| occupied));
    }
    for (count, d) in counts.into_iter().zip(&problem.demands) {
        assert_eq!(count, d.quantity);
    }
}
