//! Planted partitions shared by the face-block tests and Lean certificates.

use super::{Bin3D, BoxDemand3D, Rotation3D, RotationMask3D, ThreeDOptions, ThreeDProblem};
use rand::{Rng, SeedableRng, rngs::SmallRng};

pub(super) fn problem(sizes: &[[u32; 3]]) -> ThreeDProblem {
    ThreeDProblem {
        bins: vec![Bin3D {
            name: "stock".into(),
            width: 10,
            height: 10,
            depth: 9,
            quantity: None,
            cost: 1.0,
        }],
        demands: sizes
            .iter()
            .enumerate()
            .map(|(i, &[width, height, depth])| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                allowed_rotations: RotationMask3D::XYZ,
                quantity: 1,
            })
            .collect(),
    }
}

pub(super) fn planted() -> impl Iterator<Item = (ThreeDProblem, ThreeDOptions, usize)> {
    // Keep one RNG stream across all 32 partitions, including the rotation draws.
    let mut rng = SmallRng::seed_from_u64(0x534c_4142);
    (0..32).map(move |case| {
        // Split one or two bins, permute the source axes, and sometimes
        // remove a leaf. The original partition witnesses feasibility.
        let bins = 1 + case % 2;
        let mut leaves = vec![[10, 10, 9]; bins];
        while leaves.len() < 9 + case % 9 {
            let i = rng.next_u32() as usize % leaves.len();
            let axis = rng.next_u32() as usize % 3;
            let span = leaves[i][axis];
            if span < 2 {
                continue;
            }
            let mut right = leaves[i];
            leaves[i][axis] = 1 + rng.next_u32() % (span - 1);
            right[axis] -= leaves[i][axis];
            leaves.push(right);
        }
        if case % 3 == 0 {
            leaves.swap_remove(0);
        }
        let mut p = problem(&leaves);
        p.bins[0].quantity = Some(bins);
        for d in &mut p.demands {
            let rotation =
                RotationMask3D::ALL.iter().nth(rng.next_u32() as usize % 6).expect("six rotations");
            let inverse = match rotation {
                Rotation3D::Yzx => Rotation3D::Zxy,
                Rotation3D::Zxy => Rotation3D::Yzx,
                other => other,
            };
            (d.width, d.height, d.depth) = inverse.apply(d.width, d.height, d.depth);
            d.allowed_rotations = if case % 4 < 2 {
                RotationMask3D::ALL
            } else {
                RotationMask3D::XYZ.union(RotationMask3D::from_rotation(rotation))
            };
        }
        let options = ThreeDOptions {
            guillotine_required: case % 3 == 1,
            seed: Some(13),
            ..Default::default()
        };
        (p, options, bins)
    })
}
