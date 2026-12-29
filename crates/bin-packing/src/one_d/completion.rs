//! Bounded single-stock bin completion with exact dominance reduction,
//! stronger integer lower bounds (shortfall, Martello-Toth L2, and
//! Fekete-Schepers conservative scales), Minimum Bin Slack (MBS'), and
//! load-concentration bin elimination.
//!
//! Plans with indices into the original descending order, then materializes
//! only a strictly better complete plan.

mod pricing;
mod tail;

use std::collections::BTreeMap;

use super::model::{PackedBin, PieceInstance, Stock1D};
use crate::axis::gcd;

const MAX_CUTS: usize = 4096;
const PROBES: usize = 262_144;
const SUBSET_MAX_CUTS: usize = 24;

#[derive(Clone, Copy)]
struct Cut {
    id: usize,
    weight: u32,
}

/// For a breakpoint h, write C = kh + r. Ignore weights <= r. Each
/// additional cut beyond k in a bar needs at least h-r units of total
/// shortfall below h. Evaluate all observed breakpoints in O(n log n)
/// time using prefix sums. No assumptions on the number of cuts per bar.
fn shortfall_bound(cuts: &[Cut], cap: u32) -> usize {
    let mut prefix = Vec::with_capacity(cuts.len() + 1);
    let mut total = 0u64;
    let mut lower = 0u64;
    let mut last = 0;
    for (i, c) in cuts.iter().enumerate() {
        prefix.push(total);
        let h = c.weight;
        if h != last {
            let (k, r) = (cap / h, cap % h);
            let start = cuts[..i].partition_point(|c| c.weight <= r);
            let shortfall = (i - start) as u64 * u64::from(h) - (total - prefix[start]);
            let extra = shortfall / u64::from(h - r);
            let count = (cuts.len() - start) as u64;
            lower = lower.max(count.saturating_sub(extra).div_ceil(u64::from(k)));
            last = h;
        }
        total += u64::from(h);
    }
    lower as usize
}

/// Martello-Toth L2 lower bound over all distinct breakpoints alpha in [1, C/2].
/// Items > C - alpha each require a dedicated bar and cannot share it with any
/// item >= alpha. Remaining items in [alpha, C - alpha] need at least max(|N2|,
/// ceil(sum / C)) additional bars. O(n log n) time, exact u64 arithmetic.
fn l2_bound(cuts: &[Cut], cap: u32) -> usize {
    let n = cuts.len();
    let mut prefix = Vec::with_capacity(n + 1);
    let mut total = 0u64;
    prefix.push(0u64);
    for c in cuts {
        total += u64::from(c.weight);
        prefix.push(total);
    }
    let half = cap / 2;
    let mid = cuts.partition_point(|c| c.weight <= half);
    let mut lower = total.div_ceil(u64::from(cap)).max((n - mid) as u64);

    let eval = |alpha: u32, lower: &mut u64| {
        // Both a positive cut and cap - weight + 1 are at least one.
        if alpha > half {
            return;
        }
        let hi_lim = cap - alpha;
        let lo1 = cuts.partition_point(|c| c.weight <= hi_lim);
        let lo3 = cuts.partition_point(|c| c.weight < alpha);
        let n1 = (n - lo1) as u64;
        let n2 = lo1.saturating_sub(mid) as u64;
        let sum_m = prefix[lo1] - prefix[lo3];
        let rest = n2.max(sum_m.div_ceil(u64::from(cap)));
        *lower = (*lower).max(n1 + rest);
    };

    let mut prev = 0;
    for c in cuts {
        if c.weight == prev {
            continue;
        }
        prev = c.weight;
        if c.weight <= half {
            eval(c.weight, &mut lower);
        } else {
            let alpha = cap - c.weight + 1;
            eval(alpha, &mut lower);
        }
    }
    lower as usize
}

/// Fekete-Schepers 1D conservative scale lower bounds f_FS^(k) for k in 1..=8.
/// Every feasible bar has sum f_k(w) <= 1, verified in Bounds.lean.
/// O(n) time with exact u128 arithmetic.
fn fs_bound(cuts: &[Cut], cap: u32) -> usize {
    let c = u128::from(cap);
    let mut lower = 0u128;
    for k in 1..=8u128 {
        let mut sum = 0u128;
        for cut in cuts {
            let x = u128::from(cut.weight);
            let scaled = (k + 1) * x;
            if scaled.is_multiple_of(c) {
                sum += k * x;
            } else {
                sum += c * (scaled / c);
            }
        }
        lower = lower.max(sum.div_ceil(k * c));
    }
    lower as usize
}

/// Subtract a uniform price from every cut. If no fitting pair fills
/// more than C − d and no singleton more than C − 2d, every nonempty
/// bar has adjusted load at most C − 3d. Longer patterns pay at least
/// three discounts. Find the fullest pair by a linear two-pointer scan.
fn pair_gap_bound(cuts: &[Cut], cap: u32, total: u64) -> usize {
    let (mut i, mut j) = (0, cuts.len() - 1);
    let mut discount = ((cap - cuts[j].weight) / 2).min(cuts[i].weight).min((cap - 1) / 3);
    while i < j && discount > 0 {
        if let Some(gap) = (cap - cuts[j].weight).checked_sub(cuts[i].weight) {
            discount = discount.min(gap);
            i += 1;
        } else {
            j -= 1;
        }
    }
    let load = total - u64::from(discount) * cuts.len() as u64;
    load.div_ceil(u64::from(cap) - 3 * u64::from(discount)) as usize
}

/// Combined exact integer lower bound on a sorted multiset of cuts.
fn combined_bound(cuts: &[Cut], cap: u32) -> usize {
    if cuts.is_empty() {
        return 0;
    }
    let mut step = 0u32;
    for c in cuts {
        step = gcd(step, c.weight);
        if step == 1 {
            break;
        }
    }
    let eff_cap = if step > 1 { cap - cap % step } else { cap };
    let total: u64 = cuts.iter().map(|c| u64::from(c.weight)).sum();
    let vol = total.div_ceil(u64::from(eff_cap)) as usize;
    vol.max(pair_gap_bound(cuts, eff_cap, total))
        .max(shortfall_bound(cuts, eff_cap))
        .max(l2_bound(cuts, eff_cap))
        .max(fs_bound(cuts, eff_cap))
}

/// Exact optimality-preserving dominance reduction in O(n log D) time.
///
/// Repeatedly removes provably optimal bars:
/// 1. Full singletons (`w == cap`).
/// 2. Universal exact pairs (`a + b == cap`, valid for any pair in the multiset).
/// 3. Largest-cut single-partner dominance: when `w_max + w_min1 + w_min2 > cap`,
///    pairing `w_max` with the largest fitting cut (or leaving it alone) preserves
///    the global minimum bar count.
fn dominance_reduce(cuts: &[Cut], cap: u32) -> (Vec<Vec<Cut>>, Vec<Cut>) {
    let mut map: BTreeMap<u32, Vec<Cut>> = BTreeMap::new();
    for &c in cuts {
        map.entry(c.weight).or_default().push(c);
    }
    let mut fixed = Vec::new();

    // Rule 1: full singletons.
    if let Some(fulls) = map.remove(&cap) {
        for c in fulls {
            fixed.push(vec![c]);
        }
    }

    // Rule 2: universal exact pairs (a + b == cap).
    let keys: Vec<u32> = map.keys().copied().collect();
    for a in keys {
        let b = cap - a;
        if a > b {
            break;
        }
        // Earlier iterations can only have removed keys smaller than a or
        // larger than b. Drain tails in reverse to preserve copy order.
        if a == b {
            let list = map.entry(a).or_default();
            while let [.., y, x] = list.as_slice() {
                fixed.push(vec![*x, *y]);
                list.truncate(list.len() - 2);
            }
            if list.is_empty() {
                map.remove(&a);
            }
        } else if let Some(mut right) = map.remove(&b) {
            let left = map.entry(a).or_default();
            let pairs = left.len().min(right.len());
            let xs = left.drain(left.len() - pairs..).rev();
            let ys = right.drain(right.len() - pairs..).rev();
            fixed.extend(xs.zip(ys).map(|(x, y)| vec![x, y]));
            if left.is_empty() {
                map.remove(&a);
            }
            if !right.is_empty() {
                map.insert(b, right);
            }
        }
    }

    // Rule 3: iterative largest-cut single-partner dominance.
    while let Some(anchor) = take_largest(&mut map, cap) {
        let room = cap - anchor.weight;
        // Stop once even the two smallest remaining cuts can share this bar.
        let mut smallest = map.iter().flat_map(|(&w, list)| std::iter::repeat_n(w, list.len()));
        if let (Some(a), Some(b)) = (smallest.next(), smallest.next())
            && u64::from(a) + u64::from(b) <= u64::from(room)
        {
            map.entry(anchor.weight).or_default().push(anchor);
            break;
        }
        if let Some(partner) = take_largest(&mut map, room) {
            fixed.push(vec![anchor, partner]);
        } else {
            fixed.push(vec![anchor]);
        }
    }

    let mut remaining = Vec::with_capacity(cuts.len().saturating_sub(fixed.len()));
    for (_, list) in map {
        remaining.extend(list);
    }
    (fixed, remaining)
}

fn take_largest(map: &mut BTreeMap<u32, Vec<Cut>>, limit: u32) -> Option<Cut> {
    let (&weight, list) = map.range_mut(..=limit).next_back()?;
    let cut = list.pop();
    if list.is_empty() {
        map.remove(&weight);
    }
    cut
}

/// Best filling pair in a sorted interval. Each probe advances one end.
/// On ties the general completion prefers similar weights. The triple
/// pass takes the first exact pair to preserve medium cuts for later.
fn pair(cuts: &[Cut], room: u32, balanced: bool, budget: &mut usize) -> Option<[Cut; 2]> {
    let mut best = None;
    let mut sum = 0;
    let mut lo = 0;
    let mut hi = cuts.len().checked_sub(1)?;
    while lo < hi && *budget != 0 {
        *budget -= 1;
        let a = cuts[lo];
        let b = cuts[hi];
        if b.weight > room.saturating_sub(a.weight) {
            hi -= 1;
        } else {
            let load = a.weight + b.weight;
            if load > sum || (balanced && load == sum) {
                sum = load;
                best = Some([a, b]);
                if !balanced && sum == room {
                    break;
                }
            }
            lo += 1;
        }
    }
    best
}

/// Reserve the lightest 3t cuts for triples, where t is the largest
/// count whose prefix load fits t bars. Everything else pairs freely.
/// This is a construction heuristic, including at exactly one quarter.
fn triples(mut cuts: Vec<Cut>, cap: u32, budget: &mut usize) -> Vec<Vec<Cut>> {
    let mut load = 0u64;
    let mut keep = 0;
    for group in cuts.as_chunks::<3>().0 {
        load += group.iter().map(|c| u64::from(c.weight)).sum::<u64>();
        if load > u64::from(cap) * (keep / 3 + 1) as u64 {
            break;
        }
        keep += 3;
    }
    let mut deferred = cuts.split_off(keep);
    let mut bars = Vec::new();
    while cuts.len() >= 3 && *budget > 0 {
        let anchor = cuts.remove(cuts.len() - 1);
        let room = cap - anchor.weight;
        if cuts[0].weight > room.saturating_sub(cuts[1].weight) {
            deferred.push(anchor);
            continue;
        }
        let Some([a, b]) = pair(&cuts, room, false, budget) else {
            deferred.push(anchor);
            break;
        };
        cuts.retain(|c| c.id != a.id && c.id != b.id);
        bars.push(vec![anchor, a, b]);
    }
    deferred.extend(cuts);
    bars.extend(deferred.chunks(2).map(<[Cut]>::to_vec));
    bars
}

/// Start with the largest cut. Compare a single, a pair, and triples
/// seeded by a light cut. The probe budget covers all two-pointer walks.
/// Retaining the sorted remainder costs O(n²) across the entire plan.
fn complete(mut cuts: Vec<Cut>, cap: u32, budget: &mut usize) -> Vec<Vec<Cut>> {
    let mut bars = Vec::new();
    while let Some(anchor) = cuts.pop() {
        let mut room = cap - anchor.weight;
        let mut bar = vec![anchor];
        loop {
            let n = cuts.partition_point(|c| c.weight <= room);
            if n == 0 {
                break;
            }
            let single = cuts[n - 1];
            let mut best = single.weight;
            let mut group = [single; 3];
            let mut count = 1;
            if best < room
                && let Some([a, b]) = pair(&cuts[..n], room, true, budget)
            {
                let load = a.weight + b.weight;
                if load > best {
                    group = [a, b, b];
                    count = 2;
                    best = load;
                }
            }
            for (i, &c) in cuts[..n].iter().take(20).enumerate() {
                if best == room || c.weight > room / 3 || *budget == 0 {
                    break;
                }
                if i > 0 && cuts[i - 1].weight == c.weight {
                    continue;
                }
                if let Some([a, b]) = pair(&cuts[i + 1..n], room - c.weight, true, budget) {
                    let load = c.weight + a.weight + b.weight;
                    if load > best || (count > 1 && load == best) {
                        group = [c, a, b];
                        count = 3;
                        best = load;
                    }
                }
            }
            room -= best;
            bar.extend_from_slice(&group[..count]);
            cuts.retain(|c| group[..count].iter().all(|v| v.id != c.id));
        }
        bars.push(bar);
    }
    bars
}

/// Among exact pairs, minimize the number of equal-weight pairs left
/// over. Removing a copy at multiplicity q removes q-1 such pairs, so
/// maximize the sum of *successive* multiplicities. A third cut, when
/// requested, has already reserved one copy of the first (lightest) row.
/// Two pointers only need to visit distinct lengths.
fn complement(
    rows: &[&[Cut]],
    room: u32,
    first: Option<usize>,
    budget: &mut usize,
) -> Option<(usize, [usize; 2])> {
    let mut lo = first.unwrap_or(0);
    let mut end = rows.len();
    let mut best = None;
    let copies = |i: usize| rows[i].len() - usize::from(first == Some(i));
    while lo < end && *budget > 0 {
        *budget -= 1;
        let hi = end - 1;
        let sum = u64::from(rows[lo][0].weight) + u64::from(rows[hi][0].weight);
        if sum == u64::from(room) && copies(lo) > usize::from(lo == hi) {
            // hi can coincide with the reserved first row only if lo == hi.
            let score = copies(lo) + copies(hi) - usize::from(lo == hi);
            if best.is_none_or(|(prior, _)| score > prior) {
                best = Some((score, [lo, hi]));
            }
        }
        if sum <= u64::from(room) {
            lo += 1;
        }
        if sum >= u64::from(room) {
            end -= 1;
        }
    }
    best
}

/// Prefer exact complements with the fewest cuts. When there is no
/// match, use the largest fitting cut and try the smaller gap again.
fn fill(rows: &[&[Cut]], room: u32, budget: &mut usize) -> (usize, [usize; 3]) {
    let last = rows.len() - 1;
    let single = (1, [last; 3]);
    if rows[last][0].weight == room || rows[0][0].weight > room / 2 {
        return single;
    }
    if let Some((_, [a, b])) = complement(rows, room, None, budget) {
        return (2, [a, b, b]);
    }
    let mut best = single;
    let mut high = 0;
    for (i, row) in rows.iter().enumerate() {
        let w = row[0].weight;
        if *budget == 0 || w > room / 3 {
            break;
        }
        if let Some((score, [a, b])) = complement(rows, room - w, Some(i), budget)
            && row.len() + score > high
        {
            high = row.len() + score;
            best = (3, [i, a, b]);
        }
    }
    best
}

/// A compressed alternative for orders with repeated lengths. Each row
/// borrows the remaining copies to keep their identities. Scans and
/// compaction cost O(n * distinct), separately capped from pair probes.
fn diverse(cuts: &[Cut], cap: u32, limit: usize) -> Option<Vec<Vec<Cut>>> {
    let mut rows: Vec<_> = cuts.chunk_by(|a, b| a.weight == b.weight).collect();
    if rows.len() == cuts.len() || rows.len() * cuts.len() > PROBES {
        return None;
    }
    let mut budget = PROBES / 4;
    let mut plan = Vec::new();
    while let Some(row) = rows.last_mut() {
        if plan.len() >= limit {
            return None;
        }
        let (&anchor, rest) = row.split_last()?;
        *row = rest;
        if rest.is_empty() {
            rows.pop()?;
        }
        let mut room = cap.checked_sub(anchor.weight)?;
        let mut bar = vec![anchor];
        while room > 0 {
            let n = rows.partition_point(|row| row[0].weight <= room);
            if n == 0 {
                break;
            }
            let (take, ids) = fill(&rows[..n], room, &mut budget);
            let mut depleted = false;
            for &i in &ids[..take] {
                let (&c, rest) = rows[i].split_last()?;
                room = room.checked_sub(c.weight)?;
                bar.push(c);
                rows[i] = rest;
                depleted |= rest.is_empty();
            }
            if depleted {
                rows.retain(|row| !row.is_empty());
            }
        }
        plan.push(bar);
    }
    Some(plan)
}

/// Fleszar-Hindi MBS' (Minimum Bin Slack with largest remaining anchor).
/// Groups identical weights into rows; for each bar, runs a bounded DFS
/// (at most `per_bar` probes) to minimize residual slack, stopping immediately
/// on a zero-slack exact fill. O(n * per_bar) worst-case time.
fn mbs_prime(
    cuts: &[Cut],
    cap: u32,
    limit: usize,
    per_bar: usize,
    budget: &mut usize,
) -> Option<Vec<Vec<Cut>>> {
    struct Row {
        weight: u32,
        items: Vec<Cut>,
    }
    let mut rows: Vec<Row> = cuts
        .chunk_by(|a, b| a.weight == b.weight)
        .map(|slice| Row { weight: slice[0].weight, items: slice.to_vec() })
        .collect();
    let mut plan = Vec::new();
    let mut chosen: Vec<(usize, usize)> = Vec::new();
    let mut best_chosen: Vec<(usize, usize)> = Vec::new();

    struct Dfs<'a> {
        rows: &'a [Row],
        prefix_sum: &'a [u64],
        room: u32,
        best_load: u32,
        best_count: usize,
        best_chosen: &'a mut Vec<(usize, usize)>,
        chosen: &'a mut Vec<(usize, usize)>,
        probes: usize,
    }

    impl Dfs<'_> {
        fn visit(&mut self, idx: usize, load: u32, count: usize) {
            // The caller stops on an exact fill, but the descent itself
            // may have consumed the last probe.
            if self.probes == 0 {
                return;
            }
            if load > self.best_load || (load == self.best_load && count < self.best_count) {
                self.best_load = load;
                self.best_count = count;
                self.best_chosen.clear();
                self.best_chosen.extend_from_slice(self.chosen);
                if load == self.room {
                    return;
                }
            }
            if idx == 0 {
                return;
            }
            let rem = self.room - load;
            if u64::from(load) + self.prefix_sum[idx] < u64::from(self.best_load) {
                return;
            }
            // Jump directly to largest row with weight <= rem.
            let next = self.rows[..idx].partition_point(|r| r.weight <= rem);
            if next == 0 {
                return;
            }
            if u64::from(load) + self.prefix_sum[next] < u64::from(self.best_load) {
                return;
            }
            let i = next - 1;
            let w = self.rows[i].weight;
            let max_c = ((rem / w) as usize).min(self.rows[i].items.len());
            for c in (0..=max_c).rev() {
                if self.probes == 0 || self.best_load == self.room {
                    return;
                }
                self.probes -= 1;
                if c > 0 {
                    self.chosen.push((i, c));
                }
                let added = u64::from(w).saturating_mul(c as u64).min(u64::from(u32::MAX)) as u32;
                self.visit(i, load.saturating_add(added), count + c);
                if c > 0 {
                    self.chosen.pop();
                }
            }
        }
    }

    let mut prefix_sum = Vec::with_capacity(rows.len() + 1);
    while let Some(last) = rows.last_mut() {
        if plan.len() >= limit {
            return None;
        }
        let anchor = last.items.pop()?;
        if last.items.is_empty() {
            rows.pop();
        }
        let room = cap - anchor.weight;
        let mut bar = vec![anchor];
        let fit_len = rows.partition_point(|r| r.weight <= room);
        if fit_len > 0 && *budget > 0 {
            prefix_sum.clear();
            let mut acc = 0u64;
            prefix_sum.push(0);
            for r in &rows[..fit_len] {
                acc += u64::from(r.weight) * r.items.len() as u64;
                prefix_sum.push(acc);
            }
            chosen.clear();
            best_chosen.clear();
            let step_budget = per_bar.min(*budget);
            let mut dfs = Dfs {
                rows: &rows[..fit_len],
                prefix_sum: &prefix_sum,
                room,
                best_load: 0,
                best_count: usize::MAX,
                best_chosen: &mut best_chosen,
                chosen: &mut chosen,
                probes: step_budget,
            };
            dfs.visit(fit_len, 0, 0);
            let spent = step_budget - dfs.probes;
            *budget = budget.saturating_sub(spent);
            let mut depleted = false;
            for &(row_idx, take) in &best_chosen {
                let items = &mut rows[row_idx].items;
                bar.extend(items.drain(items.len() - take..).rev());
                depleted |= rows[row_idx].items.is_empty();
            }
            if depleted {
                rows.retain(|r| !r.items.is_empty());
            }
        }
        plan.push(bar);
    }
    Some(plan)
}

/// Fast BFD on an ascending cut slice (iterating largest first) using a BTreeSet
/// of `(free_space, bin_id)`. O(n log n).
fn fast_bfd(cuts: &[Cut], cap: u32) -> Vec<Vec<Cut>> {
    use std::collections::BTreeSet;
    let mut bins: Vec<Vec<Cut>> = Vec::new();
    let mut free: BTreeSet<(u32, usize)> = BTreeSet::new();
    for &c in cuts.iter().rev() {
        if let Some(&(room, idx)) = free.range((c.weight, 0)..).next() {
            let removed = free.remove(&(room, idx));
            debug_assert!(removed);
            bins[idx].push(c);
            let rem = room - c.weight;
            if rem > 0 {
                let inserted = free.insert((rem, idx));
                debug_assert!(inserted);
            }
        } else {
            let idx = bins.len();
            bins.push(vec![c]);
            let rem = cap - c.weight;
            if rem > 0 {
                let inserted = free.insert((rem, idx));
                debug_assert!(inserted);
            }
        }
    }
    bins
}

/// Find a subset of `weights` (sorted descending, len <= 24) with sum <= `hi`,
/// maximizing sum (stopping early at `hi`, or stopping early once sum >= `target`
/// when `stop_at_target` is true). Exact branch-and-bound with suffix sums and
/// duplicate-weight skipping.
fn subset_max(
    weights: &[u32],
    target: u32,
    hi: u32,
    stop_at_target: bool,
    budget: &mut usize,
) -> (u32, u32) {
    let n = weights.len();
    debug_assert!(n <= SUBSET_MAX_CUTS);
    let mut suffix = [0u64; SUBSET_MAX_CUTS + 1];
    for i in (0..n).rev() {
        suffix[i] = suffix[i + 1] + u64::from(weights[i]);
    }
    struct State<'a> {
        weights: &'a [u32],
        suffix: &'a [u64; SUBSET_MAX_CUTS + 1],
        target: u32,
        hi: u32,
        stop_at_target: bool,
        best_sum: u32,
        best_mask: u32,
        budget: &'a mut usize,
    }
    impl State<'_> {
        fn done(&self) -> bool {
            *self.budget == 0
                || self.best_sum == self.hi
                || (self.stop_at_target && self.best_sum >= self.target)
        }
        fn dfs(&mut self, i: usize, sum: u32, mask: u32) {
            if sum > self.best_sum {
                self.best_sum = sum;
                self.best_mask = mask;
            }
            if self.done() || i == self.weights.len() {
                return;
            }
            let min_needed = if self.stop_at_target {
                self.target.max(self.best_sum + 1)
            } else {
                self.best_sum + 1
            };
            if u64::from(sum) + self.suffix[i] < u64::from(min_needed) {
                return;
            }
            let mut prev_skipped = 0u32;
            for j in i..self.weights.len() {
                if self.done() {
                    return;
                }
                if u64::from(sum) + self.suffix[j] < u64::from(min_needed) {
                    break;
                }
                let w = self.weights[j];
                if w == prev_skipped || w > self.hi - sum {
                    continue;
                }
                *self.budget -= 1;
                self.dfs(j + 1, sum + w, mask | (1u32 << j));
                prev_skipped = w;
            }
        }
    }
    let mut st = State {
        weights,
        suffix: &suffix,
        target,
        hi,
        stop_at_target,
        best_sum: 0,
        best_mask: 0,
        budget,
    };
    st.dfs(0, 0, 0);
    (st.best_sum, st.best_mask)
}

#[derive(Clone)]
struct Bin {
    load: u32,
    cuts: Vec<Cut>,
}

impl Bin {
    fn from_cuts(cuts: Vec<Cut>) -> Self {
        let load = cuts.iter().map(|c| c.weight).sum();
        Self { load, cuts }
    }
}

/// Partition two bins (plus an optional extra cut) into two bins <= cap.
/// If `polarize_only` is true (extra is None), succeeds only if max load strictly increases.
fn repartition_pair(
    a: &Bin,
    b: &Bin,
    extra: Option<Cut>,
    cap: u32,
    budget: &mut usize,
) -> Option<(Bin, Bin)> {
    let extra_len = usize::from(extra.is_some());
    let total_len = a.cuts.len() + b.cuts.len() + extra_len;
    if total_len > SUBSET_MAX_CUTS {
        return None;
    }
    let total_w = u64::from(a.load) + u64::from(b.load) + extra.map_or(0, |c| u64::from(c.weight));
    if total_w > 2 * u64::from(cap) {
        return None;
    }
    let mut pool = Vec::with_capacity(total_len);
    pool.extend_from_slice(&a.cuts);
    pool.extend_from_slice(&b.cuts);
    if let Some(c) = extra {
        pool.push(c);
    }
    pool.sort_unstable_by_key(|c| std::cmp::Reverse(c.weight));
    let first = pool[0];
    let hi = cap - first.weight;
    let tail_len = total_len - 1;
    let mut weights = [0u32; SUBSET_MAX_CUTS];
    for (w, c) in weights[..tail_len].iter_mut().zip(&pool[1..]) {
        *w = c.weight;
    }
    let (lo, stop_early) = if extra.is_some() {
        let min_bin1 = total_w.saturating_sub(u64::from(cap)) as u32;
        (min_bin1.saturating_sub(first.weight), true)
    } else {
        // Polarize: seek a strictly fuller first bin than max(a.load, b.load).
        let cur_max = a.load.max(b.load);
        if cur_max >= cap {
            return None;
        }
        ((cur_max + 1).saturating_sub(first.weight), false)
    };
    // The total fits two bars and a polarization target is at most cap.
    debug_assert!(lo <= hi);
    let (sub_sum, mask) = subset_max(&weights[..tail_len], lo, hi, stop_early, budget);
    let bin1_load = first.weight + sub_sum;
    let bin2_load = (total_w - u64::from(bin1_load)) as u32;
    if bin2_load > cap {
        return None;
    }
    if extra.is_none() && bin1_load.max(bin2_load) <= a.load.max(b.load) {
        return None;
    }
    let mut left = Vec::with_capacity(total_len);
    let mut right = Vec::with_capacity(total_len);
    left.push(first);
    for (idx, &c) in pool[1..].iter().enumerate() {
        if mask & (1u32 << idx) != 0 {
            left.push(c);
        } else {
            right.push(c);
        }
    }
    Some((Bin { load: bin1_load, cuts: left }, Bin { load: bin2_load, cuts: right }))
}

/// Try a fast 1-for-1 polarizing swap between two non-full bins (a.load >= b.load)
/// that strictly increases a.load (up to cap) and decreases b.load. O(|a| * |b|).
fn polarize_1to1(a: &mut Bin, b: &mut Bin, cap: u32, budget: &mut usize) -> bool {
    let slack_a = cap - a.load;
    debug_assert!(slack_a > 0 && b.load > 0);
    let mut best: Option<(u32, usize, usize)> = None;
    for (ia, ca) in a.cuts.iter().enumerate() {
        for (ib, cb) in b.cuts.iter().enumerate() {
            if *budget == 0 {
                break;
            }
            *budget -= 1;
            if cb.weight > ca.weight {
                let gain = cb.weight - ca.weight;
                if gain <= slack_a && best.is_none_or(|(g, _, _)| gain > g) {
                    best = Some((gain, ia, ib));
                    if gain == slack_a {
                        break;
                    }
                }
            }
        }
        if best.is_some_and(|(g, _, _)| g == slack_a) || *budget == 0 {
            break;
        }
    }
    if let Some((gain, ia, ib)) = best {
        std::mem::swap(&mut a.cuts[ia], &mut b.cuts[ib]);
        a.load += gain;
        b.load -= gain;
        return true;
    }
    false
}

/// Pool two non-full bins plus an unplaced cut `u` whose combined weight exceeds
/// `2 * cap`, pack two tighter bins via exact subset-sum, and accept only if the
/// resulting leftover has strictly smaller total weight than `u`.
fn reduce_overflow_pair(
    a: &Bin,
    b: &Bin,
    u: Cut,
    cap: u32,
    budget: &mut usize,
) -> Option<(Bin, Bin, Vec<Cut>)> {
    let total_len = a.cuts.len() + b.cuts.len() + 1;
    if !(3..=SUBSET_MAX_CUTS).contains(&total_len) {
        return None;
    }
    let mut pool = Vec::with_capacity(total_len);
    pool.extend_from_slice(&a.cuts);
    pool.extend_from_slice(&b.cuts);
    pool.push(u);
    pool.sort_unstable_by_key(|c| std::cmp::Reverse(c.weight));
    let total_w: u64 = pool.iter().map(|c| u64::from(c.weight)).sum();
    // We need leftover sum < u.weight, so packed sum in 2 bins > total_w - u.weight.
    let min_packed = total_w - u64::from(u.weight) + 1;
    if min_packed > 2 * u64::from(cap) {
        return None;
    }
    // Pack bin 1 as full as possible anchored by the largest cut.
    let first = pool[0];
    let mut weights = [0u32; SUBSET_MAX_CUTS];
    for (w, c) in weights[..total_len - 1].iter_mut().zip(&pool[1..]) {
        *w = c.weight;
    }
    let hi1 = cap - first.weight;
    let lo1 =
        min_packed.saturating_sub(u64::from(cap)).saturating_sub(u64::from(first.weight)) as u32;
    debug_assert!(lo1 <= hi1);
    let (sub1, mask1) = subset_max(&weights[..total_len - 1], lo1, hi1, false, budget);
    let load1 = first.weight + sub1;
    let mut bin1 = Vec::with_capacity(total_len);
    let mut rest = Vec::with_capacity(total_len);
    bin1.push(first);
    for (idx, &c) in pool[1..].iter().enumerate() {
        if mask1 & (1u32 << idx) != 0 {
            bin1.push(c);
        } else {
            rest.push(c);
        }
    }
    // Pack bin 2 as full as possible from `rest`.
    let rlen = rest.len();
    for (w, c) in weights[..rlen].iter_mut().zip(&rest) {
        *w = c.weight;
    }
    let need2 = min_packed.saturating_sub(u64::from(load1)) as u32;
    if need2 > cap {
        return None;
    }
    let (load2, mask2) = subset_max(&weights[..rlen], need2, cap, false, budget);
    if u64::from(load1) + u64::from(load2) < min_packed {
        return None;
    }
    let mut bin2 = Vec::with_capacity(rlen);
    let mut leftover = Vec::new();
    for (idx, &c) in rest.iter().enumerate() {
        if mask2 & (1u32 << idx) != 0 {
            bin2.push(c);
        } else {
            leftover.push(c);
        }
    }
    Some((Bin { load: load1, cuts: bin1 }, Bin { load: load2, cuts: bin2 }, leftover))
}

/// Try to absorb `unplaced` into `others` via direct best-fit, strict weight-reducing
/// ejection swaps (1-for-1, 1-for-2, 2-for-1), 2-bin exact subset-sum absorption,
/// and min-leftover 2-bin overflow reduction.
fn absorb_unplaced(
    others: &mut [Bin],
    unplaced: &mut Vec<Cut>,
    cap: u32,
    budget: &mut usize,
) -> bool {
    let mut moves = 0usize;
    const MAX_MOVES: usize = 160;
    while !unplaced.is_empty() && moves < MAX_MOVES && *budget > 0 {
        moves += 1;
        unplaced.sort_unstable_by_key(|c| std::cmp::Reverse(c.weight));

        // 1. Direct best-fit placement for any unplaced item.
        let mut placed_any = false;
        let mut i = 0;
        while i < unplaced.len() {
            let w = unplaced[i].weight;
            let best_bin = others
                .iter()
                .enumerate()
                .filter(|(_, b)| cap - b.load >= w)
                .min_by_key(|(_, b)| cap - b.load - w)
                .map(|(idx, _)| idx);
            if let Some(idx) = best_bin {
                let c = unplaced.swap_remove(i);
                others[idx].load += c.weight;
                others[idx].cuts.push(c);
                placed_any = true;
            } else {
                i += 1;
            }
        }
        if unplaced.is_empty() {
            return true;
        }
        if placed_any {
            continue;
        }

        let u = unplaced[0];

        // 2. Strict weight-reducing 1-for-1 ejection swap (v < u, tightest new load).
        let mut best_11: Option<(u32, usize, usize)> = None;
        for (bi, bin) in others.iter().enumerate() {
            if *budget == 0 {
                break;
            }
            let free = cap - bin.load;
            let min_v = u.weight.saturating_sub(free);
            if min_v >= u.weight {
                continue;
            }
            for (ci, c) in bin.cuts.iter().enumerate() {
                if *budget == 0 {
                    break;
                }
                *budget -= 1;
                if c.weight >= min_v && c.weight < u.weight {
                    let residual = free + c.weight - u.weight;
                    if best_11.is_none_or(|(best_res, _, _)| residual < best_res) {
                        best_11 = Some((residual, bi, ci));
                        if residual == 0 {
                            break;
                        }
                    }
                }
            }
            if best_11.is_some_and(|(r, _, _)| r == 0) {
                break;
            }
        }
        if let Some((_, bi, ci)) = best_11 {
            let evicted = others[bi].cuts[ci];
            others[bi].cuts[ci] = u;
            others[bi].load = others[bi].load - evicted.weight + u.weight;
            unplaced[0] = evicted;
            continue;
        }

        // 3. Strict weight-reducing 1-for-2 ejection swap (v1 + v2 < u).
        let mut best_12: Option<(u32, usize, usize, usize)> = None;
        for (bi, bin) in others.iter().enumerate() {
            if *budget == 0 || bin.cuts.len() < 2 || bin.cuts.len() > 16 {
                continue;
            }
            let free = cap - bin.load;
            let min_pair = u.weight.saturating_sub(free);
            if min_pair >= u.weight {
                continue;
            }
            'pair_scan: for (x, first) in bin.cuts.iter().enumerate() {
                let wx = first.weight;
                if wx >= u.weight {
                    continue;
                }
                for (y, second) in bin.cuts.iter().enumerate().skip(x + 1) {
                    if *budget == 0 {
                        break 'pair_scan;
                    }
                    *budget -= 1;
                    let sum = wx + second.weight;
                    if sum >= min_pair && sum < u.weight {
                        let residual = free + sum - u.weight;
                        if best_12.is_none_or(|(best_res, _, _, _)| residual < best_res) {
                            best_12 = Some((residual, bi, x, y));
                            if residual == 0 {
                                break 'pair_scan;
                            }
                        }
                    }
                }
            }
            if best_12.is_some_and(|(r, _, _, _)| r == 0) {
                break;
            }
        }
        if let Some((_, bi, x, y)) = best_12 {
            let vy = others[bi].cuts.swap_remove(y);
            let vx = others[bi].cuts.swap_remove(x);
            others[bi].cuts.push(u);
            others[bi].load = others[bi].load - vx.weight - vy.weight + u.weight;
            unplaced[0] = vx;
            unplaced.push(vy);
            continue;
        }

        // 4. 2-bin exact subset-sum absorption for largest unplaced item u.
        let mut loose: Vec<usize> =
            others.iter().enumerate().filter(|(_, b)| b.load < cap).map(|(idx, _)| idx).collect();
        loose.sort_unstable_by_key(|&idx| others[idx].load);
        loose.truncate(28);
        let mut absorbed = false;
        'two_bin: for i in 0..loose.len() {
            let a = loose[i];
            let free_a = cap - others[a].load;
            for &b in &loose[(i + 1)..] {
                if *budget == 0 {
                    break 'two_bin;
                }
                let free_b = cap - others[b].load;
                if u64::from(free_a) + u64::from(free_b) < u64::from(u.weight) {
                    break;
                }
                if let Some((na, nb)) =
                    repartition_pair(&others[a], &others[b], Some(u), cap, budget)
                {
                    others[a] = na;
                    others[b] = nb;
                    unplaced.swap_remove(0);
                    absorbed = true;
                    break 'two_bin;
                }
            }
        }
        if absorbed {
            continue;
        }

        // 5. 2-for-1 swap when >= 2 unplaced items exist.
        if unplaced.len() >= 2 {
            let mut found_21 = None;
            let limit_u = unplaced.len().min(8);
            'swap21: for p in 0..limit_u {
                for q in (p + 1)..limit_u {
                    let pair_w = unplaced[p].weight.saturating_add(unplaced[q].weight);
                    if pair_w > cap {
                        continue;
                    }
                    for (bi, bin) in others.iter().enumerate() {
                        let free = cap - bin.load;
                        let min_v = pair_w.saturating_sub(free);
                        if min_v >= pair_w {
                            continue;
                        }
                        for (ci, c) in bin.cuts.iter().enumerate() {
                            if *budget == 0 {
                                break 'swap21;
                            }
                            *budget -= 1;
                            if c.weight >= min_v && c.weight < pair_w {
                                found_21 = Some((bi, ci, p, q));
                                break 'swap21;
                            }
                        }
                    }
                }
            }
            if let Some((bi, ci, p, q)) = found_21 {
                let uq = unplaced.swap_remove(q);
                let up = unplaced.swap_remove(p);
                let evicted = others[bi].cuts[ci];
                others[bi].cuts[ci] = up;
                others[bi].cuts.push(uq);
                others[bi].load = others[bi].load - evicted.weight + up.weight + uq.weight;
                unplaced.push(evicted);
                continue;
            }
        }

        // 6. Min-leftover 2-bin + overflow repack (strictly reduces total unplaced weight!).
        let mut reduced = false;
        let top_loose = loose.len().min(14);
        'overflow_pair: for i in 0..top_loose {
            let a = loose[i];
            for &b in &loose[(i + 1)..top_loose] {
                if *budget == 0 {
                    break 'overflow_pair;
                }
                if let Some((na, nb, leftover)) =
                    reduce_overflow_pair(&others[a], &others[b], u, cap, budget)
                {
                    others[a] = na;
                    others[b] = nb;
                    unplaced.swap_remove(0);
                    unplaced.extend(leftover);
                    reduced = true;
                    break 'overflow_pair;
                }
            }
        }
        if reduced {
            continue;
        }

        break;
    }
    unplaced.is_empty()
}

/// Cascade slack polarization across non-full bins (fast 1-for-1 swaps first,
/// then exact 2-bin subset-sum polarization). Strictly increases sum(load^2).
fn polarize_cascade(bins: &mut Vec<Bin>, cap: u32, budget: &mut usize) -> bool {
    let mut any = false;
    // Fast 1-for-1 polarization cascade: pair fuller non-full bins with lighter bins.
    for _ in 0..8 {
        if *budget == 0 {
            break;
        }
        bins.sort_unstable_by_key(|b| b.load);
        let non_full = bins.partition_point(|b| b.load < cap);
        if non_full < 2 {
            break;
        }
        let mut moved = false;
        let lo_limit = non_full.min(32);
        let hi_start = non_full.saturating_sub(32);
        for hi in (hi_start..non_full).rev() {
            // Earlier swaps can only have made this donor lighter.
            if *budget == 0 {
                break;
            }
            for lo in 0..lo_limit.min(hi) {
                if *budget == 0 || bins[hi].load == cap {
                    break;
                }
                let (left, right) = bins.split_at_mut(hi);
                if polarize_1to1(&mut right[0], &mut left[lo], cap, budget) {
                    moved = true;
                    any = true;
                }
            }
        }
        if !moved {
            break;
        }
    }

    // Exact 2-bin subset-sum polarization cascade on remaining non-full bins.
    let mut pair_moves = 0usize;
    for _ in 0..4 {
        if *budget == 0 || pair_moves >= 48 {
            break;
        }
        bins.sort_unstable_by_key(|b| b.load);
        let non_full = bins.partition_point(|b| b.load < cap);
        if non_full < 2 {
            break;
        }
        let scan = non_full.min(40);
        let mut moved = false;
        'pair_pol: for i in 0..scan {
            if bins[i].load == cap {
                continue;
            }
            for j in (i + 1)..scan {
                if *budget == 0 || pair_moves >= 48 {
                    break 'pair_pol;
                }
                // With no extra cut, repartition_pair already rejects either
                // full bin before spending probes, including a newly full i.
                if let Some((na, nb)) = repartition_pair(&bins[i], &bins[j], None, cap, budget) {
                    bins[i] = na;
                    bins[j] = nb;
                    moved = true;
                    any = true;
                    pair_moves += 1;
                    if bins[j].cuts.is_empty() {
                        break 'pair_pol;
                    }
                }
            }
        }
        bins.retain(|b| !b.cuts.is_empty());
        if !moved {
            break;
        }
    }
    any
}

/// 1D Squeaky Wheel Optimization (Joslin & Clements 1999) + fast absorption.
/// Repeatedly packs `cuts` into at most `target` bins via Best-Fit; on failure,
/// tries fast ejection/absorption, and otherwise promotes the stranded cuts
/// toward the front of the ordering. O(passes * n log B), deterministic.
fn swo_pack(cuts: &[Cut], cap: u32, target: usize, budget: &mut usize) -> Option<Vec<Vec<Cut>>> {
    use std::collections::BTreeSet;
    if target == 0 || cuts.is_empty() || *budget == 0 {
        return None;
    }
    let total: u64 = cuts.iter().map(|c| u64::from(c.weight)).sum();
    if total > u64::from(cap) * target as u64 {
        return None;
    }
    // Start descending by weight.
    let mut order: Vec<Cut> = cuts.iter().rev().copied().collect();
    let max_passes = if cuts.len() <= 300 {
        40
    } else if cuts.len() <= 1200 {
        16
    } else {
        8
    };
    let mut bins: Vec<Bin> = Vec::with_capacity(target);
    let mut free: BTreeSet<(u32, usize)> = BTreeSet::new();
    let mut unplaced: Vec<Cut> = Vec::new();
    let mut promoted: Vec<(usize, Cut)> = Vec::with_capacity(order.len());

    for pass in 0..max_passes {
        if *budget < order.len() {
            break;
        }
        *budget -= order.len();
        bins.clear();
        free.clear();
        unplaced.clear();
        promoted.clear();

        // Alternate Best-Fit and First-Fit-like tight/loose tie breaks across passes.
        let use_ff = pass % 4 == 3;
        for (pos, &c) in order.iter().enumerate() {
            let chosen = if use_ff {
                bins.iter().position(|b| cap - b.load >= c.weight)
            } else {
                free.range((c.weight, 0)..).next().copied().map(|(_, idx)| idx)
            };
            if let Some(idx) = chosen {
                if !use_ff {
                    let old_rem = cap - bins[idx].load;
                    let removed = free.remove(&(old_rem, idx));
                    debug_assert!(removed);
                }
                bins[idx].load += c.weight;
                bins[idx].cuts.push(c);
                let new_rem = cap - bins[idx].load;
                if !use_ff && new_rem > 0 {
                    let inserted = free.insert((new_rem, idx));
                    debug_assert!(inserted);
                }
                promoted.push((pos * 2 + 1, c));
            } else if bins.len() < target {
                let idx = bins.len();
                bins.push(Bin { load: c.weight, cuts: vec![c] });
                let new_rem = cap - c.weight;
                if !use_ff && new_rem > 0 {
                    let inserted = free.insert((new_rem, idx));
                    debug_assert!(inserted);
                }
                promoted.push((pos * 2 + 1, c));
            } else {
                unplaced.push(c);
                // Promote stranded items roughly halfway toward the front (or further on later passes).
                let rank = if pass % 2 == 0 { pos } else { pos / 2 };
                promoted.push((rank, c));
            }
        }
        if unplaced.is_empty() {
            return Some(bins.into_iter().map(|b| b.cuts).collect());
        }
        // Try fast absorption when the stranded weight is modest.
        if unplaced.len() <= 6 {
            let mut sub_budget = (*budget).min(4096);
            let before = sub_budget;
            let ok = absorb_unplaced(&mut bins, &mut unplaced, cap, &mut sub_budget);
            *budget = budget.saturating_sub(before - sub_budget);
            if ok {
                bins.retain(|b| !b.cuts.is_empty());
                return Some(bins.into_iter().map(|b| b.cuts).collect());
            }
        }
        promoted.sort_unstable_by_key(|&(rank, _)| rank);
        for (dst, (_, c)) in order.iter_mut().zip(&promoted) {
            *dst = *c;
        }
    }
    None
}

/// Tabu-guarded dual redistribution (inspired by Alvim et al. HI_BP): drop the
/// lightest bin into `unplaced`, then alternate fast absorption and deterministic
/// exploratory kicks against non-tabu bins (including full bins) to escape local minima.
fn tabu_eliminate_one(bins: &[Bin], cap: u32, budget: &mut usize) -> Option<Vec<Bin>> {
    if bins.len() < 2 || bins.len() > 260 || *budget == 0 {
        return None;
    }
    let mut sorted = bins.to_vec();
    sorted.sort_unstable_by_key(|b| (b.load, b.cuts.len()));
    let mut unplaced = sorted.remove(0).cuts;
    let mut others = sorted;
    if absorb_unplaced(&mut others, &mut unplaced, cap, budget) {
        others.retain(|b| !b.cuts.is_empty());
        return Some(others);
    }
    let mut tabu = vec![0usize; others.len()];
    let mut step_budget = (*budget).min(24_576);
    let before = step_budget;
    for step in 1..=24usize {
        if step_budget == 0 {
            break;
        }
        unplaced.sort_unstable_by_key(|c| std::cmp::Reverse(c.weight));
        // A failed absorption always leaves at least one cut.
        let u = unplaced[0];
        // Exploratory kick: swap `u` into a non-tabu bin (including full bins!),
        // choosing the move that leaves the tightest new bin.
        let mut kick: Option<(u32, usize, usize)> = None;
        for (bi, bin) in others.iter().enumerate() {
            if tabu[bi] >= step {
                continue;
            }
            let free = cap - bin.load;
            for (ci, c) in bin.cuts.iter().enumerate() {
                if step_budget == 0 {
                    break;
                }
                step_budget -= 1;
                if c.weight != u.weight && bin.load - c.weight + u.weight <= cap {
                    let residual = free + c.weight - u.weight;
                    if kick.is_none_or(|(best_r, _, _)| residual < best_r) {
                        kick = Some((residual, bi, ci));
                    }
                }
            }
        }
        let Some((_, bi, ci)) = kick else {
            break;
        };
        let evicted = others[bi].cuts[ci];
        others[bi].cuts[ci] = u;
        others[bi].load = others[bi].load - evicted.weight + u.weight;
        unplaced[0] = evicted;
        tabu[bi] = step + 5;
        if absorb_unplaced(&mut others, &mut unplaced, cap, &mut step_budget) {
            others.retain(|b| !b.cuts.is_empty());
            *budget = budget.saturating_sub(before - step_budget);
            return Some(others);
        }
    }
    *budget = budget.saturating_sub(before - step_budget);
    None
}

/// Alvim-style load polarization + target-bin elimination + mini-pool repack
/// + Squeaky Wheel + tabu-guarded dual redistribution.
fn improve_by_rebalancing(
    plan: Vec<Vec<Cut>>,
    rem_cuts: &[Cut],
    cap: u32,
    lower: usize,
    budget: &mut usize,
) -> Vec<Vec<Cut>> {
    debug_assert!(
        lower as u64 * u64::from(cap) >= rem_cuts.iter().map(|c| u64::from(c.weight)).sum::<u64>()
    );
    let mut bins: Vec<Bin> = plan.into_iter().map(Bin::from_cuts).collect();
    let mut rounds = 0usize;
    const MAX_ROUNDS: usize = 32;

    while bins.len() > lower && *budget > 0 && rounds < MAX_ROUNDS {
        rounds += 1;
        bins.sort_unstable_by_key(|b| (b.load, b.cuts.len()));

        // Phase A: Try directly eliminating one of the 3 least-loaded bins.
        let mut eliminated = false;
        let donors = bins.len().min(3);
        for donor in 0..donors {
            if *budget == 0 {
                break;
            }
            // lower covers the total load, so the other bins already
            // have enough aggregate room. Only fragmentation can prevent a fit.
            let mut others: Vec<Bin> = bins
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != donor)
                .map(|(_, b)| b.clone())
                .collect();
            let mut unplaced = bins[donor].cuts.clone();
            if absorb_unplaced(&mut others, &mut unplaced, cap, budget) {
                others.retain(|b| !b.cuts.is_empty());
                bins = others;
                eliminated = true;
                break;
            }
        }
        if eliminated {
            continue;
        }

        // Phase B: Fast Squeaky Wheel Optimization directly targeting bins.len() - 1.
        if rem_cuts.len() <= 1024
            && let Some(packed) = swo_pack(rem_cuts, cap, bins.len() - 1, budget)
        {
            bins = packed.into_iter().map(Bin::from_cuts).collect();
            continue;
        }

        // Phase C: Full slack-polarization cascade (1-for-1 + 2-bin exact subset-sum).
        let before = bins.len();
        if rem_cuts.len() <= 1024 && polarize_cascade(&mut bins, cap, budget) {
            if bins.len() < before {
                continue;
            }
            bins.sort_unstable_by_key(|b| (b.load, b.cuts.len()));
            let mut others: Vec<Bin> = bins[1..].to_vec();
            let mut unplaced = bins[0].cuts.clone();
            if absorb_unplaced(&mut others, &mut unplaced, cap, budget) {
                others.retain(|b| !b.cuts.is_empty());
                bins = others;
                continue;
            }
        }

        // Phase D: Mini-k pool repack on the k least-loaded bins.
        let mut pooled_win = false;
        for k in [3usize, 4, 6, 10, 16, 24] {
            if bins.len() < k || *budget == 0 {
                continue;
            }
            let sum_load: u64 = bins[..k].iter().map(|b| u64::from(b.load)).sum();
            if sum_load > u64::from(cap) * (k - 1) as u64 {
                continue;
            }
            let mut pool: Vec<Cut> =
                bins[..k].iter().flat_map(|b| b.cuts.iter().copied()).collect();
            pool.sort_unstable_by_key(|c| (c.weight, c.id));
            let (dom_fixed, dom_rem) = dominance_reduce(&pool, cap);
            let target_rem = (k - 1).saturating_sub(dom_fixed.len());
            let mut sub_plan = None;
            if dom_rem.is_empty() && dom_fixed.len() < k {
                sub_plan = Some(dom_fixed);
            } else if target_rem > 0 {
                let mut sub_budget = (*budget).min(16_384);
                let before_b = sub_budget;
                let replacement = mbs_prime(&dom_rem, cap, target_rem, 512, &mut sub_budget)
                    .or_else(|| swo_pack(&dom_rem, cap, target_rem, &mut sub_budget))
                    .or_else(|| {
                        let bars = complete(dom_rem, cap, &mut sub_budget);
                        (bars.len() <= target_rem).then_some(bars)
                    });
                if let Some(bars) = replacement {
                    let mut full = dom_fixed;
                    full.extend(bars);
                    sub_plan = Some(full);
                }
                *budget = budget.saturating_sub(before_b - sub_budget);
            }
            if let Some(new_bars) = sub_plan {
                let mut next: Vec<Bin> = new_bars.into_iter().map(Bin::from_cuts).collect();
                next.extend(bins.drain(k..));
                bins = next;
                pooled_win = true;
                break;
            }
        }
        if pooled_win {
            continue;
        }

        // Phase E: Tabu-guarded dual redistribution (Alvim HI_BP).
        if rem_cuts.len() <= 1024
            && let Some(reduced) = tabu_eliminate_one(&bins, cap, budget)
        {
            bins = reduced;
            continue;
        }

        break;
    }

    bins.into_iter().map(|b| b.cuts).collect()
}

fn load_sq_score(plan: &[Vec<Cut>]) -> u128 {
    plan.iter()
        .map(|bar| {
            let s: u128 = bar.iter().map(|c| u128::from(c.weight)).sum();
            s * s
        })
        .sum()
}

fn pick_better(a: Vec<Vec<Cut>>, b: Vec<Vec<Cut>>) -> Vec<Vec<Cut>> {
    if b.len() < a.len() || (b.len() == a.len() && load_sq_score(&b) > load_sq_score(&a)) {
        b
    } else {
        a
    }
}

pub(super) fn improve(
    pieces: &[PieceInstance],
    stock: &Stock1D,
    cap: u32,
    lower: &mut usize,
    limit: usize,
) -> Option<Vec<PackedBin>> {
    if !(32..=MAX_CUTS).contains(&pieces.len()) {
        return None;
    }
    let cuts: Vec<_> = pieces
        .iter()
        .enumerate()
        .rev()
        .map(|(id, p)| Cut { id, weight: p.length.saturating_add(stock.kerf) })
        .collect();

    // Compute exact dominance reduction and tightened lower bound on residual.
    let (fixed_bars, rem_cuts) = dominance_reduce(&cuts, cap);
    let orig_lb = combined_bound(&cuts, cap);
    let red_lb = fixed_bars.len() + combined_bound(&rem_cuts, cap);
    *lower = (*lower).max(orig_lb).max(red_lb);
    if *lower > limit {
        return None;
    }

    let fixed_len = fixed_bars.len();
    let mut lb_rem = (*lower).saturating_sub(fixed_len);
    let limit_rem = limit.saturating_sub(fixed_len);

    let best_rem = if rem_cuts.is_empty() {
        Vec::new()
    } else {
        let mut budget = PROBES;
        let min = rem_cuts.first()?.weight;
        let max_w = rem_cuts.last()?.weight;
        let reserve = min >= cap.div_ceil(4) && max_w <= cap / 2;

        // 1. Start with fast BFD on the reduced residual.
        let mut best = fast_bfd(&rem_cuts, cap);

        // A small set of repeated sizes is the best case for compressed
        // pricing. A partial improvement competes with the original plan
        // only after the other constructors, so their budgets stay intact.
        let early = cap <= 2048
            && rem_cuts.len() >= 64
            && rem_cuts.chunk_by(|a, b| a.weight == b.weight).take(37).count() <= 36;
        let mut priced = None;
        if early && best.len() > lb_rem {
            priced = pricing::improve(&rem_cuts, cap, &mut lb_rem, best.len().min(limit_rem + 1));
            if let Some(plan) = priced.take_if(|plan| plan.len() == lb_rem) {
                best = plan;
            }
        }

        // 2. Diverse exact-complement construction for repeated lengths.
        if best.len() > lb_rem
            && !(reserve && min > cap / 4)
            && let Some(plan) = diverse(&rem_cuts, cap, best.len().min(limit_rem + 1))
        {
            best = pick_better(best, plan);
        }

        // 3. Triple reservation or general completion.
        if best.len() > lb_rem {
            let plan = if reserve {
                triples(rem_cuts.clone(), cap, &mut budget)
            } else {
                complete(rem_cuts.clone(), cap, &mut budget)
            };
            best = pick_better(best, plan);
        }

        // 4. Fleszar-Hindi MBS' (handles 4+ cut exact/low-slack bars cleanly).
        if best.len() > lb_rem {
            let mut mbs_budget = (PROBES / 2).min(budget.max(PROBES / 4));
            let cap_bars = best.len().min(limit_rem + 1);
            if let Some(plan) = mbs_prime(&rem_cuts, cap, cap_bars, 256, &mut mbs_budget) {
                best = pick_better(best, plan);
            }
        }

        // 5. Alvim-style load-polarization + Squeaky Wheel + target-bin elimination.
        if best.len() > lb_rem {
            let mut rebal_budget = PROBES / 2;
            let improved = improve_by_rebalancing(best, &rem_cuts, cap, lb_rem, &mut rebal_budget);
            best = improved;
        }
        if !early && best.len() > lb_rem {
            priced = pricing::improve(&rem_cuts, cap, &mut lb_rem, best.len().min(limit_rem + 1));
        }
        if let Some(plan) = priced {
            best = pick_better(best, plan);
        }
        *lower = (*lower).max(fixed_len + lb_rem);
        best
    };

    let total_bars = fixed_len + best_rem.len();
    if total_bars > limit {
        return None;
    }

    replay(pieces, stock, fixed_bars, best_rem)
}

/// Validate the union of the two plans against the physical stock and each original copy.
fn replay(
    pieces: &[PieceInstance],
    stock: &Stock1D,
    fixed_bars: Vec<Vec<Cut>>,
    best_rem: Vec<Vec<Cut>>,
) -> Option<Vec<PackedBin>> {
    let mut bins = Vec::with_capacity(fixed_bars.len() + best_rem.len());
    let mut seen = vec![false; pieces.len()];
    for bar in fixed_bars.into_iter().chain(best_rem) {
        let mut bin = PackedBin::new(0);
        for c in bar {
            if std::mem::replace(&mut seen[c.id], true)
                || !bin.add_piece(pieces[c.id].clone(), stock)
            {
                return None;
            }
        }
        bins.push(bin);
    }
    seen.into_iter().all(|v| v).then_some(bins)
}

#[cfg(test)]
mod decisions;

#[cfg(test)]
mod tests {
    use super::*;

    // An independent oracle partitions sorted cuts into subsets without
    // any breakpoint tests. Compare every multiset of six small cuts.
    fn optimum(weights: &[u32], room: [u32; 6], used: usize) -> usize {
        let Some((&x, tail)) = weights.split_last() else { return used };
        let mut best = usize::MAX;
        for (i, &free) in room.iter().take(used + 1).enumerate() {
            if free >= x {
                let mut next = room;
                next[i] -= x;
                best = best.min(optimum(tail, next, used.max(i + 1)));
            }
        }
        best
    }

    #[test]
    fn every_small_shortfall_l2_fs_and_dominance_bound_is_safe() {
        fn visit(weights: &mut Vec<u32>, cap: u32) {
            if weights.len() < 6 {
                for w in weights.last().copied().unwrap_or(1)..=cap {
                    weights.push(w);
                    visit(weights, cap);
                    assert_eq!(weights.pop(), Some(w));
                }
                return;
            }
            let cuts: Vec<_> =
                weights.iter().enumerate().map(|(id, &weight)| Cut { id, weight }).collect();
            let opt = optimum(weights, [cap; 6], 0);
            let load = weights.iter().copied().map(u64::from).sum();
            assert!(pair_gap_bound(&cuts, cap, load) <= opt, "pair discount {weights:?}");
            assert!(shortfall_bound(&cuts, cap) <= opt, "shortfall {weights:?}");
            assert!(l2_bound(&cuts, cap) <= opt, "l2 {weights:?}");
            assert!(fs_bound(&cuts, cap) <= opt, "fs {weights:?}");

            // Dominance reduction must preserve exact optimum!
            let (fixed, rem) = dominance_reduce(&cuts, cap);
            let rem_weights: Vec<u32> = rem.iter().map(|c| c.weight).collect();
            let rem_opt = optimum(&rem_weights, [cap; 6], 0);
            assert_eq!(fixed.len() + rem_opt, opt, "dominance {weights:?} cap={cap}");
            assert!(fixed.len() + combined_bound(&rem, cap) <= opt, "red_lb {weights:?}");

            let check = |plan: Vec<Vec<Cut>>| {
                assert!(plan.len() >= opt);
                assert!(plan.iter().all(|bar| bar.iter().map(|c| c.weight).sum::<u32>() <= cap));
                let mut ids: Vec<_> = plan.iter().flatten().map(|c| c.id).collect();
                ids.sort_unstable();
                assert_eq!(ids, [0, 1, 2, 3, 4, 5]);
            };
            for mut budget in [0, 1, PROBES] {
                check(complete(cuts.clone(), cap, &mut budget));
            }
            let mut mbs_b = PROBES;
            check(mbs_prime(&cuts, cap, 6, 64, &mut mbs_b).expect("mbs"));
            let mut reb_b = PROBES;
            check(improve_by_rebalancing(fast_bfd(&cuts, cap), &cuts, cap, opt, &mut reb_b));
            if weights.windows(2).any(|pair| pair[0] == pair[1]) {
                check(diverse(&cuts, cap, 6).expect("one bar per cut suffices"));
            }
        }
        for cap in 1..=9 {
            visit(&mut Vec::new(), cap);
        }
    }

    #[test]
    fn exact_complements_preserve_scarce_lengths_and_replay_cut_ids() {
        // Padded lengths sum to 208. The heaviest fitting extra cut and
        // the balanced pair strategy both need 12 bars at capacity 19.
        let stock = Stock1D {
            name: "stock".into(),
            length: 20,
            kerf: 1,
            trim: 2,
            available: Some(11),
            cost: 1.0,
        };
        let weights = [(2, 3), (3, 9), (4, 4), (5, 4), (9, 2), (11, 4), (12, 2), (13, 3), (14, 1)];
        let cuts: Vec<_> = weights
            .into_iter()
            .flat_map(|(w, n)| std::iter::repeat_n(w, n))
            .enumerate()
            .map(|(id, weight)| Cut { id, weight })
            .collect();
        let mut budget = PROBES;
        assert_eq!(complete(cuts.clone(), 19, &mut budget).len(), 12);
        assert!(diverse(&cuts, 19, 10).is_none());
        let pieces: Vec<_> = cuts
            .iter()
            .rev()
            .map(|c| PieceInstance {
                demand_index: c.id,
                length: c.weight - 1,
                name: "part".into(),
            })
            .collect();
        let mut lower = 11;
        let bins = improve(&pieces, &stock, 19, &mut lower, 11).expect("material bound");
        assert_eq!(bins.len(), 11);
        let mut ids: Vec<_> =
            bins.iter().flat_map(|b| b.pieces.iter().map(|p| p.demand_index)).collect();
        ids.sort_unstable();
        assert_eq!(ids, (0..32).collect::<Vec<_>>());
    }

    #[test]
    fn quarter_lengths_can_fill_a_four_cut_bar() {
        let stock = Stock1D {
            name: "stock".into(),
            length: 20,
            kerf: 0,
            trim: 0,
            available: Some(10),
            cost: 1.0,
        };
        let pieces: Vec<_> = [(8, 8), (6, 16), (5, 8)]
            .into_iter()
            .flat_map(|(w, n)| std::iter::repeat_n(w, n))
            .enumerate()
            .map(|(demand_index, length)| PieceInstance {
                demand_index,
                length,
                name: demand_index.to_string(),
            })
            .collect();
        let bins = improve(&pieces, &stock, 20, &mut 10, 10).expect("exact cover");
        assert_eq!(bins.len(), 10);
        assert_eq!(bins.iter().filter(|b| b.pieces.len() == 4).count(), 2);
    }

    #[test]
    fn two_bar_repartition_matches_an_exhaustive_subset_oracle() {
        // Include equal weights, exact fills and impossible joins.
        for a in 1..=8 {
            for b in 1..=8 {
                let left = Bin::from_cuts(vec![Cut { id: 0, weight: a }, Cut { id: 1, weight: 2 }]);
                let right =
                    Bin::from_cuts(vec![Cut { id: 2, weight: b }, Cut { id: 3, weight: 2 }]);
                for w in 1..=10 {
                    let u = Cut { id: 4, weight: w };
                    let weights = [a, 2, b, 2, w];
                    let total = weights.iter().sum::<u32>();
                    let possible = (0..32).any(|mask| {
                        let sum = weights
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, w)| *w)
                            .sum::<u32>();
                        sum <= 10 && total - sum <= 10
                    });
                    let mut budget = 1024;
                    let result = repartition_pair(&left, &right, Some(u), 10, &mut budget);
                    assert_eq!(result.is_some(), possible, "{weights:?}");
                    let check = |x: Bin, y: Bin, extra: Vec<Cut>| {
                        for bar in [&x, &y] {
                            assert_eq!(bar.load, bar.cuts.iter().map(|c| c.weight).sum::<u32>());
                            assert!(bar.load <= 10);
                        }
                        let mut ids: Vec<_> =
                            x.cuts.iter().chain(&y.cuts).chain(&extra).map(|c| c.id).collect();
                        ids.sort_unstable();
                        assert_eq!(ids, [0, 1, 2, 3, 4]);
                        assert!(extra.iter().map(|c| c.weight).sum::<u32>() < w);
                    };
                    if let Some((x, y)) = result {
                        check(x, y, vec![]);
                    }
                    if let Some((x, y, extra)) =
                        reduce_overflow_pair(&left, &right, u, 10, &mut budget)
                    {
                        check(x, y, extra);
                    }
                }
            }
        }
    }

    #[test]
    fn rebalancing_never_loses_or_duplicates_cuts_at_a_budget_boundary() {
        use rand::{Rng, SeedableRng, rngs::SmallRng};
        let mut rng = SmallRng::seed_from_u64(0x4241_5253);
        for case in 0..48 {
            let mut cuts: Vec<_> = (0..32 + case)
                .map(|id| Cut {
                    id,
                    weight: match case % 3 {
                        0 => 1 + rng.next_u32() % 69,
                        1 => 24 + rng.next_u32() % 17,
                        _ => 5 + rng.next_u32() % 32,
                    },
                })
                .collect();
            cuts.sort_unstable_by_key(|c| c.weight);
            let original = fast_bfd(&cuts, 100);
            let lower = cuts.iter().map(|c| c.weight as usize).sum::<usize>().div_ceil(100);
            let check = |bars: &[Vec<Cut>]| {
                assert!((lower..=original.len()).contains(&bars.len()));
                let mut expected: Vec<_> = cuts.iter().map(|c| (c.id, c.weight)).collect();
                let mut actual = Vec::new();
                for bar in bars {
                    assert!(!bar.is_empty() && bar.iter().map(|c| c.weight).sum::<u32>() <= 100);
                    actual.extend(bar.iter().map(|c| (c.id, c.weight)));
                }
                expected.sort_unstable();
                actual.sort_unstable();
                assert_eq!(actual, expected);
            };
            for mut budget in [case, 512, 32_768] {
                let plan = improve_by_rebalancing(original.clone(), &cuts, 100, lower, &mut budget);
                check(&plan);
            }
            // Exercise the redistribution steps independently of early wins.
            let mut bins: Vec<_> = original.iter().cloned().map(Bin::from_cuts).collect();
            let before = load_sq_score(&original);
            let mut budget = 8192;
            polarize_cascade(&mut bins, 100, &mut budget);
            let polarized: Vec<_> = bins.iter().map(|b| b.cuts.clone()).collect();
            check(&polarized);
            assert!(load_sq_score(&polarized) >= before);
            if let Some(packed) = tabu_eliminate_one(&bins, 100, &mut budget) {
                check(&packed.into_iter().map(|b| b.cuts).collect::<Vec<_>>());
            }
            if let Some(plan) = swo_pack(&cuts, 100, lower, &mut budget) {
                check(&plan);
                assert_eq!(plan.len(), lower);
            }
        }
    }

    #[test]
    fn interrupted_constructors_conserve_even_duplicate_cut_identities() {
        // With 25..=50 every deferred pair fits a 100-unit bar, even
        // when reserving the lightest triples fails partway through.
        for weights in [
            [25, 25, 26, 26, 47, 50, 50, 50, 50],
            [25, 26, 27, 29, 40, 48, 49, 50, 50],
            [25, 26, 27, 28, 29, 30, 31, 32, 33],
            [25, 25, 25, 25, 30, 30, 30, 40, 40],
        ] {
            let cuts: Vec<_> =
                weights.into_iter().enumerate().map(|(id, weight)| Cut { id, weight }).collect();
            let replay = |bars: Vec<Vec<Cut>>| {
                let mut seen = [None; 9];
                for bar in bars {
                    assert!(!bar.is_empty() && bar.iter().map(|c| c.weight).sum::<u32>() <= 100);
                    for c in bar {
                        assert!(seen[c.id].replace(c.weight).is_none());
                    }
                }
                assert_eq!(seen, weights.map(Some));
            };
            if let Some(plan) = diverse(&cuts, 100, cuts.len()) {
                replay(plan);
            }
            for probes in [0, 1, 2, 5, 13, 128] {
                let mut budget = probes;
                replay(triples(cuts.clone(), 100, &mut budget));
                budget = probes;
                replay(complete(cuts.clone(), 100, &mut budget));
                budget = probes;
                let plan = mbs_prime(&cuts, 100, cuts.len(), 8, &mut budget)
                    .expect("singletons always fit");
                let limit = plan.len();
                replay(plan);
                budget = probes;
                assert!(mbs_prime(&cuts, 100, limit - 1, 8, &mut budget).is_none());
            }
        }
    }

    #[test]
    fn large_orders_charge_only_complete_reorder_passes() {
        for pairs in [150, 151, 600, 601] {
            let cuts: Vec<_> = (0..2 * pairs)
                .map(|id| Cut { id, weight: if id < pairs { 40 } else { 60 } })
                .collect();
            let mut budget = cuts.len() - 1;
            assert!(swo_pack(&cuts, 100, pairs, &mut budget).is_none());
            assert_eq!(budget, cuts.len() - 1);
            budget += 1;
            let packed =
                swo_pack(&cuts, 100, pairs, &mut budget).expect("all complements in one pass");
            assert_eq!(budget, 0);
            assert_eq!(packed.len(), pairs);
            assert!(
                packed.iter().all(|bar| bar.len() == 2 && bar[0].weight + bar[1].weight == 100)
            );
            let mut ids: Vec<_> = packed.iter().flatten().map(|cut| cut.id).collect();
            ids.sort_unstable();
            assert!(ids.into_iter().eq(0..cuts.len()));
        }
    }

    #[test]
    fn completion_bounds_respect_exact_bar_partitions_across_pricing_limits() {
        use rand::{Rng, SeedableRng, rngs::SmallRng};
        let mut rng = SmallRng::seed_from_u64(0x4c4f_4144);
        for (capacity, count, span) in [
            (64, 12, 9),
            (128, 28, 13),
            (256, 64, 43),
            (257, 32, 53),
            (2049, 40, 419),
            (100, 360, 10),
        ] {
            let mut cuts = Vec::new();
            for _ in 0..count {
                let a = capacity / 4 + rng.next_u32() % span;
                let b = capacity / 4 + rng.next_u32() % span;
                cuts.extend([a, b, capacity - a - b]);
            }
            cuts.sort_unstable();
            let cuts: Vec<_> =
                cuts.into_iter().enumerate().map(|(id, weight)| Cut { id, weight }).collect();
            let mut lower = 0;
            if let Some(plan) = pricing::improve(&cuts, capacity, &mut lower, count + 3) {
                let mut ids: Vec<_> = plan.iter().flatten().map(|c| c.id).collect();
                ids.sort_unstable();
                assert!(ids.into_iter().eq(0..cuts.len()));
                assert!(
                    plan.iter().all(|bar| bar.iter().map(|c| c.weight).sum::<u32>() <= capacity)
                );
            }
            assert!(lower <= count);
            let stock = Stock1D {
                name: "bar".into(),
                length: capacity,
                kerf: 0,
                trim: 0,
                cost: 1.,
                available: Some(count),
            };
            let pieces: Vec<_> = cuts
                .iter()
                .rev()
                .map(|c| PieceInstance {
                    demand_index: c.id,
                    name: "part".into(),
                    length: c.weight,
                })
                .collect();
            if let Some(bins) = improve(&pieces, &stock, capacity, &mut lower, count) {
                assert_eq!(bins.len(), count);
                assert!(
                    bins.iter()
                        .all(|bar| bar.pieces.iter().map(|c| c.length).sum::<u32>() == capacity)
                );
            }
            assert_eq!(lower, count);
        }
    }

    #[test]
    fn reservation_and_replay_at_the_stock_limit() {
        let stock = Stock1D {
            name: "stock".into(),
            length: 24,
            kerf: 1,
            trim: 2,
            available: Some(14),
            cost: 1.0,
        };
        let pieces: Vec<_> = [9, 6, 3, 6, 7, 5]
            .into_iter()
            .enumerate()
            .rev()
            .flat_map(|(i, n)| std::iter::repeat_n(5 + i as u32, n))
            .enumerate()
            .map(|(demand_index, length)| PieceInstance {
                demand_index,
                length,
                name: "part".into(),
            })
            .collect();
        let mut lower = 13;
        assert!(improve(&pieces, &stock, 23, &mut lower, 13).is_none());
        assert_eq!(lower, 14);
        let bins = improve(&pieces, &stock, 23, &mut lower, 14).expect("14 bars");
        assert_eq!(bins.len(), 14);
        let mut ids: Vec<_> =
            bins.iter().flat_map(|b| b.pieces.iter().map(|p| p.demand_index)).collect();
        ids.sort_unstable();
        assert_eq!(ids, (0..36).collect::<Vec<_>>());
    }
}
