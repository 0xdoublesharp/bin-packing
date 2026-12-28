//! Coordinate arithmetic and projection masks shared by the packing algorithms.

/// Common unit for reducing a discrete length search without rounding.
pub(crate) fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Visit the set bits in ascending order, preserving the search tie-breaks.
#[cfg(feature = "two-d")]
#[inline]
pub(crate) fn bits(mut mask: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

/// Distance to the preceding reachable length, modulo 128. The empty
/// subset sets bit zero, so this distance never exceeds the target.
#[cfg(feature = "two-d")]
#[inline]
pub(crate) fn deficit(mask: u128, target: u32) -> u32 {
    mask.rotate_left(127 - target % 128).leading_zeros()
}

/// Whether the trailing edge and its clearance end at or before the limit.
pub(crate) fn end_with_gap_at_most(start: u32, extent: u32, gap: u32, limit: u32) -> bool {
    start as u64 + extent as u64 + gap as u64 <= limit as u64
}

/// Applies trailing kerf relief up to the representable coordinate limit.
#[cfg(feature = "two-d")]
pub(crate) fn effective_axis_bound(extent: u32, kerf: u32, edge_kerf_relief: bool) -> u32 {
    if edge_kerf_relief { extent.saturating_add(kerf) } else { extent }
}

/// Whether the interval lies between the leading and trailing stock trims.
#[cfg(feature = "two-d")]
pub(crate) fn fits_trimmed_axis(
    start: u32,
    extent: u32,
    trim_low: u32,
    trim_high: u32,
    stock: u32,
) -> bool {
    trim_low <= start && start as u64 + extent as u64 + trim_high as u64 <= stock as u64
}

/// Computes a planar area after widening both dimensions.
#[cfg(feature = "two-d")]
pub(crate) fn area_u64(width: u32, height: u32) -> u64 {
    width as u64 * height as u64
}
