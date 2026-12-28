//! Exact loads for the ordered Cartesian product of the 2D conservative scales.

use super::{AxisScale, DemandOrientations};

type Axis<'a> = (u32, &'a [AxisScale]);

// Each fitting side scales to at most 6 times its padded capacity (the
// largest Fekete-Schepers multiplier). Validation bounds copies by u32::MAX.
// See Bounds.sheet_scale_bounds and ScaleLoad.{factors_fit,sum_fits}.
fn scale_load_limit(width: u32, height: u32, copies: u32) -> u128 {
    6 * width as u128 * (6 * height as u128) * copies as u128
}

// Explicit comparisons keep the products, minimum and running sum
// visible in both MIR profiles without trusting an opaque minimum intrinsic.
fn add_charge_u32(total: u32, x: u32, y: u32, u: u32, v: u32) -> u32 {
    let a = x * y;
    let b = u * v;
    if a <= b { total + a } else { total + b }
}

fn add_charge_u64(total: u64, x: u64, y: u64, u: u64, v: u64) -> u64 {
    let a = x * y;
    let b = u * v;
    if a <= b { total + a } else { total + b }
}

// Keep the original wide arithmetic for extreme orders. Unweighted u64
// sides fit even when a quantity times a side would need more than 64 bits.
fn wide_sum(vx: &[[u64; 2]], vy: &[[u64; 2]], chunk: &[DemandOrientations], single: bool) -> u128 {
    if single {
        return vx.iter().zip(vy).map(|(x, y)| u128::from(x[0]) * u128::from(y[0])).sum();
    }
    let mut total = 0;
    for ((x, y), d) in vx.iter().zip(vy).zip(chunk) {
        let first = u128::from(x[0]) * u128::from(y[0]);
        let weight =
            if d.count == 2 { first.min(u128::from(x[1]) * u128::from(y[1])) } else { first };
        total += weight * d.quantity as u128;
    }
    total
}

pub(super) fn table(demands: &[DemandOrientations], x: Axis<'_>, y: Axis<'_>) -> Vec<u128> {
    let copies =
        demands.iter().try_fold(0u32, |n, d| n.checked_add(u32::try_from(d.quantity).ok()?));
    let limit = copies.map_or(u128::MAX, |n| scale_load_limit(x.0, y.0, n));
    if limit <= u128::from(u32::MAX) {
        narrow(demands, x, y, |n, q| (n * q as u64) as u32, add_charge_u32)
    } else if limit <= u128::from(u64::MAX) {
        narrow(demands, x, y, |n, q| n * q as u64, add_charge_u64)
    } else {
        accumulate(demands, x, y, |n, _| n, wide_sum)
    }
}

fn narrow<T: Copy + Default + Into<u128>>(
    demands: &[DemandOrientations],
    x: Axis<'_>,
    y: Axis<'_>,
    store: impl Fn(u64, usize) -> T,
    add: impl Fn(T, T, T, T, T) -> T,
) -> Vec<u128> {
    accumulate(demands, x, y, store, |vx, vy, _, _| {
        vx.iter().zip(vy).fold(T::default(), |n, (x, y)| add(n, x[0], y[0], x[1], y[1])).into()
    })
}

fn accumulate<T: Copy>(
    demands: &[DemandOrientations],
    (width, xs): Axis<'_>,
    (height, ys): Axis<'_>,
    store: impl Fn(u64, usize) -> T,
    sum: impl Fn(&[[T; 2]], &[[T; 2]], &[DemandOrientations], bool) -> u128,
) -> Vec<u128> {
    // At most 4 KiB per scale. Small orders allocate only the rows they use.
    const CHUNK: usize = 256;
    let capacity = demands.len().min(CHUNK);
    let mut horizontal = Vec::with_capacity(xs.len() * capacity);
    let mut vertical = Vec::with_capacity(ys.len() * capacity);
    let mut loads = vec![0u128; xs.len() * ys.len()];
    for chunk in demands.chunks(CHUNK) {
        horizontal.clear();
        vertical.clear();
        // The narrow paths weight each horizontal side once. Repeating the only
        // fitting orientation makes its minimum identical to the original.
        for &scale in xs {
            horizontal.extend(chunk.iter().map(|d| {
                let weighted = |w| store(scale.apply(w, width), d.quantity);
                let first = weighted(d.dimensions[0].0);
                [first, if d.count == 2 { weighted(d.dimensions[1].0) } else { first }]
            }));
        }
        for &scale in ys {
            vertical.extend(chunk.iter().map(|d| {
                let scaled = |h| store(scale.apply(h, height), 1);
                let first = scaled(d.dimensions[0].1);
                [first, if d.count == 2 { scaled(d.dimensions[1].1) } else { first }]
            }));
        }
        let m = chunk.len();
        let single = chunk.iter().all(|d| d.count == 1 && d.quantity == 1);
        for (row, vx) in loads.chunks_exact_mut(ys.len()).zip(horizontal.chunks_exact(m)) {
            for (load, vy) in row.iter_mut().zip(vertical.chunks_exact(m)) {
                *load += sum(vx, vy, chunk, single);
            }
        }
    }
    loads
}

#[cfg(test)]
mod tests {
    use super::super::enhanced_axis_scales;
    use super::*;

    // Recompute every cell from the fitting dimensions, including losing
    // pairs and ties that would be invisible in a sheet-count comparison.
    fn check(rows: &[DemandOrientations], width: u32, height: u32) {
        let xs = enhanced_axis_scales(width, &[1, 3, 7, width - 1]);
        let ys = enhanced_axis_scales(height, &[1, 5, height - 1]);
        let loads = table(rows, (width, &xs), (height, &ys));
        assert_eq!(loads.len(), xs.len() * ys.len());
        for (i, x) in xs.iter().enumerate() {
            for (j, y) in ys.iter().enumerate() {
                let expected = rows
                    .iter()
                    .map(|d| {
                        d.dimensions[..d.count]
                            .iter()
                            .map(|&(w, h)| {
                                u128::from(x.apply(w, width)) * u128::from(y.apply(h, height))
                            })
                            .min()
                            .expect("one fitting orientation")
                            * d.quantity as u128
                    })
                    .sum::<u128>();
                assert_eq!(loads[i * ys.len() + j], expected, "{x:?}, {y:?}");
            }
        }
    }

    #[test]
    fn full_sheet_crosses_both_integer_width_boundaries() {
        let large = 1 << 30;
        let fixed =
            DemandOrientations { dimensions: [(large, large), (0, 0)], count: 1, quantity: 1 };
        check(&[fixed], large, large);
        for (side, max) in [(1, u128::from(u32::MAX)), (1 << 15, u128::from(u64::MAX))] {
            let last = max / (36 * u128::from(side) * u128::from(side));
            for quantity in [last, last + 1] {
                let row = DemandOrientations {
                    dimensions: [(side, side), (0, 0)],
                    count: 1,
                    quantity: quantity as usize,
                };
                check(&[row], side, side);
            }
        }
    }

    #[test]
    fn an_unvalidated_count_cannot_wrap_into_a_narrow_load() {
        let full =
            |quantity| DemandOrientations { dimensions: [(2, 2), (0, 0)], count: 1, quantity };
        check(&[full(u32::MAX as usize), full(1)], 2, 2);
    }

    #[test]
    fn mixed_rotations_match_direct_loads_across_chunk_boundaries() {
        for (width, height) in [(60, 43), (60_000, 43_000), (1 << 30, 1 << 29)] {
            let rows: Vec<_> = (0..257)
                .map(|i| {
                    let w = height / (2 + i % 8);
                    let h = height - i % 13;
                    DemandOrientations {
                        dimensions: [(w, h), (h, w)],
                        count: if i % 3 == 0 { 1 } else { 2 },
                        quantity: 1 + i as usize % 7,
                    }
                })
                .collect();
            check(&rows, width, height);
        }
    }
}
