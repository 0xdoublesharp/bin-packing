//! Consistent price comparisons and material totals across solvers.

pub(crate) fn default_cost() -> f64 {
    1.0
}

/// A total ordering for cost tie-breaks. Bitwise equality agrees with
/// `total_cmp` even for signed zero and identical NaN payloads.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OrderedFloat(pub f64);

impl PartialEq for OrderedFloat {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for OrderedFloat {}

impl PartialOrd for OrderedFloat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrderedFloat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.total_cmp(&other.0)
    }
}

/// Sums non-negative prices, whatever order they arrive in.
///
/// Binary addition is not associative, so adding prices in layout order gives
/// one purchase several totals and hides ties. Sorting first fixes the order,
/// and compensation keeps the low bits lost to rounding. Free material totals
/// positive zero, and an overflow is infinite rather than NaN so that it always
/// ranks last.
pub(crate) fn total_price(mut prices: Vec<f64>) -> f64 {
    prices.sort_unstable_by(f64::total_cmp);
    let mut sum = 0.0;
    let mut error = 0.0;
    for price in prices {
        let adjusted = price - error;
        let next = sum + adjusted;
        if next == f64::INFINITY {
            return next;
        }
        error = (next - sum) - adjusted;
        sum = next;
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::{OrderedFloat, total_price};

    #[test]
    fn price_keys_agree_with_total_order() {
        let values = [-0.0, 0.0, 1.0, f64::MAX, f64::INFINITY, f64::NAN];
        for a in values {
            for b in values {
                let (x, y) = (OrderedFloat(a), OrderedFloat(b));
                assert_eq!(x.cmp(&y), a.total_cmp(&b));
                assert_eq!(x == y, x.cmp(&y).is_eq());
            }
        }
    }

    #[test]
    fn totals_ignore_order_and_keep_low_bits() {
        assert_ne!(0.1 + 0.1 + 1.0, 1.0 + 0.1 + 0.1);
        for prices in [[0.1, 0.1, 1.0], [0.1, 1.0, 0.1], [1.0, 0.1, 0.1]] {
            assert_eq!(total_price(prices.to_vec()), 1.2);
        }
        assert_ne!([0.1; 10].iter().sum::<f64>(), 1.0);
        assert_eq!(total_price(vec![0.1; 10]), 1.0);
    }

    #[test]
    fn free_material_is_positive_zero_and_overflow_is_infinite() {
        for prices in [vec![], vec![-0.0], vec![-0.0, 0.0]] {
            assert_eq!(total_price(prices).to_bits(), 0.0_f64.to_bits());
        }
        assert_eq!(total_price(vec![f64::MAX, 0.0]), f64::MAX);
        // Unchecked compensation would turn the third price into NaN.
        assert_eq!(total_price(vec![f64::MAX; 3]), f64::INFINITY);
    }
}
