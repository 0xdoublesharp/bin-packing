//! Every unordered triple of fixed-axis boxes fitting a 3 × 3 × 2 bin.
use super::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDProblem};

type Size = (u32, u32, u32);

pub(super) fn instances() -> impl Iterator<Item = ([Size; 3], ThreeDProblem)> {
    let shape = |i: u32| (1 + i / 6, 1 + i / 2 % 3, 1 + i % 2);
    (0..18).flat_map(move |a| {
        (a..18).flat_map(move |b| {
            (b..18).map(move |c| {
                let sizes = [shape(a), shape(b), shape(c)];
                (sizes, problem(&sizes))
            })
        })
    })
}

pub(super) fn problem(shapes: &[Size]) -> ThreeDProblem {
    ThreeDProblem {
        bins: vec![Bin3D {
            name: "B".into(),
            width: 3,
            height: 3,
            depth: 2,
            cost: 1.0,
            quantity: None,
        }],
        demands: shapes
            .iter()
            .enumerate()
            .map(|(i, &(width, height, depth))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity: 1,
                allowed_rotations: RotationMask3D::XYZ,
            })
            .collect(),
    }
}
