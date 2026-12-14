use bin_packing::three_d::{BoxDemand3D, Placement3D};

pub const MAX_DEMAND_TYPES: usize = 7;

fn eligible(rows: &[BoxDemand3D], matches: impl Fn(&BoxDemand3D) -> bool) -> usize {
    rows.iter().enumerate().filter(|(_, row)| matches(row)).fold(0, |mask, (i, _)| mask | (1 << i))
}

pub fn demands_match<'a>(
    rows: &[BoxDemand3D],
    placements: impl Iterator<Item = &'a Placement3D>,
    unplaced: &[BoxDemand3D],
) -> bool {
    assert!(rows.len() <= MAX_DEMAND_TYPES);
    let total = rows.iter().map(|row| row.quantity).sum::<usize>();
    let mut choices = Vec::with_capacity(total);
    for p in placements {
        choices.push(eligible(rows, |row| {
            row.name == p.name
                && row.allowed_rotations.contains(p.rotation)
                && p.rotation.apply(row.width, row.height, row.depth)
                    == (p.width, p.height, p.depth)
        }));
    }
    for item in unplaced {
        if item.quantity == 0 || item.quantity > total.saturating_sub(choices.len()) {
            return false;
        }
        let mask = eligible(rows, |row| {
            row.name == item.name
                && row.allowed_rotations == item.allowed_rotations
                && (row.width, row.height, row.depth) == (item.width, item.height, item.depth)
        });
        choices.extend(std::iter::repeat_n(mask, item.quantity));
    }

    // Hall's condition, independent of the solver's matching algorithm. For every subset
    // of rows, the copies restricted to those rows must fit their combined quantity.
    choices.len() == total
        && (0..1 << rows.len()).all(|subset: usize| {
            let capacity = rows
                .iter()
                .enumerate()
                .filter(|(i, _)| subset & (1 << i) != 0)
                .map(|(_, row)| row.quantity)
                .sum::<usize>();
            choices.iter().filter(|&&mask| mask & !subset == 0).count() <= capacity
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bin_packing::three_d::{Rotation3D, RotationMask3D};

    fn cube(allowed_rotations: RotationMask3D) -> BoxDemand3D {
        BoxDemand3D {
            name: "dup".into(),
            width: 72,
            height: 72,
            depth: 72,
            quantity: 1,
            allowed_rotations,
        }
    }

    fn placed(rotation: Rotation3D) -> Placement3D {
        Placement3D {
            name: "dup".into(),
            x: 0,
            y: 0,
            z: 0,
            width: 72,
            height: 72,
            depth: 72,
            rotation,
        }
    }

    #[test]
    fn flexible_copy_can_be_needed_by_a_later_placement() {
        let rows = [cube(RotationMask3D::ALL), cube(RotationMask3D::YZX)];
        let placements = [placed(Rotation3D::Yzx), placed(Rotation3D::Xyz)];
        assert!(demands_match(&rows, placements.iter(), &[]));
        assert!(demands_match(&rows, placements.iter().rev(), &[]));
        assert!(!demands_match(&rows, [&placements[1]; 2].into_iter(), &[]));
    }

    #[test]
    fn unplaced_copies_keep_their_original_rotation_constraints() {
        let rows = [cube(RotationMask3D::ALL), cube(RotationMask3D::YZX)];
        let one = [placed(Rotation3D::Yzx)];
        assert!(demands_match(&rows, one.iter(), &rows[..1]));
        assert!(!demands_match(&rows, one.iter(), &[cube(RotationMask3D::XYZ)]));
        assert!(!demands_match(&rows, one.iter(), &[]));
        assert!(!demands_match(&rows, one.iter(), &rows));
    }
}
