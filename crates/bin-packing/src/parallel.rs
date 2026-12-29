//! Runtime parallelism helpers.
//!
//! When the `parallel` feature is enabled **and** the host has more than one
//! available core, iteration helpers in this module delegate to
//! [`rayon`]'s work-stealing thread pool. On single-core hosts (or when the
//! feature is disabled) the same helpers fall back to sequential iteration
//! so callers never need `#[cfg]` at the call site.

/// Returns `true` when parallel execution is both compiled-in and useful
/// on the current host (i.e. more than one hardware thread is available).
#[cfg(feature = "parallel")]
pub(crate) fn use_parallel() -> bool {
    core_count() > 1
}

/// A caller may install a one-worker Rayon pool even on a multicore host.
#[cfg(feature = "parallel")]
pub(crate) fn multiple_workers() -> bool {
    pool_can_split(use_parallel())
}

#[cfg(feature = "parallel")]
fn pool_can_split(multicore: bool) -> bool {
    // Do not initialize the global pool just to run on a single core.
    multicore && rayon::current_num_threads() > 1
}

/// Number of hardware threads available to the process (cached after first call).
#[cfg(feature = "parallel")]
fn core_count() -> usize {
    static CORES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *CORES.get_or_init(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
}

/// Derive a deterministic per-iteration seed from a base seed and index.
///
/// Used by multistart / GRASP loops so each parallel iteration gets its own
/// independent [`SmallRng`](rand::rngs::SmallRng) without sharing mutable
/// state across threads.
pub(crate) fn iteration_seed(base: u64, index: usize) -> u64 {
    base.wrapping_add(index as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// Map indices `0..count` through a closure, collecting results in parallel
/// when available. Each closure receives its index and must return `T`.
///
/// Use Rayon only when more than one worker can process the range.
pub(crate) fn par_map_indexed<T, F>(count: usize, f: F) -> Vec<T>
where
    T: Send,
    F: Fn(usize) -> T + Send + Sync,
{
    #[cfg(feature = "parallel")]
    if count > 1 && multiple_workers() {
        use rayon::prelude::*;
        return (0..count).into_par_iter().map(&f).collect();
    }

    (0..count).map(f).collect()
}

/// Yield runs in seed order while retaining at most one batch of layouts.
/// Keeps auxiliary storage independent of the user-supplied restart count.
pub(crate) fn ordered_runs<T, F>(count: usize, f: F) -> impl Iterator<Item = T>
where
    T: Send,
    F: Fn(usize) -> T + Send + Sync,
{
    const BATCH: usize = 32;
    (0..count).step_by(BATCH).flat_map(move |start| {
        par_map_indexed((count - start).min(BATCH), |offset| f(start + offset))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "parallel")]
    #[test]
    fn use_parallel_returns_consistent_value() {
        assert_eq!(use_parallel(), core_count() > 1);
    }

    #[cfg(feature = "parallel")]
    #[test]
    fn available_parallelism_respects_both_host_and_pool_limits() {
        for workers in [1, 2] {
            rayon::ThreadPoolBuilder::new().num_threads(workers).build().expect("pool").install(
                || {
                    assert!(!pool_can_split(false));
                    assert_eq!(pool_can_split(true), workers > 1);
                    assert_eq!(multiple_workers(), workers > 1 && use_parallel());
                    assert_eq!(par_map_indexed(3, |i| i + 1), [1, 2, 3]);
                },
            );
        }
    }

    #[test]
    fn ordered_runs_preserve_indices_across_batches_without_preallocating_all_runs() {
        assert_eq!(ordered_runs(67, |i| i).collect::<Vec<_>>(), (0..67).collect::<Vec<_>>());
        assert_eq!(ordered_runs(usize::MAX, |i| i).next(), Some(0));
    }

    #[test]
    fn par_map_indexed_empty_range_returns_empty() {
        let results: Vec<usize> = par_map_indexed(0, |i| i);
        assert!(results.is_empty());
    }

    #[test]
    fn single_run_stays_on_the_caller_thread() {
        let caller = std::thread::current().id();
        assert_eq!(par_map_indexed(1, |_| std::thread::current().id()), [caller]);
    }

    #[test]
    fn par_map_indexed_collects_in_order() {
        let results = par_map_indexed(10, |i| i * 2);
        assert_eq!(results, vec![0, 2, 4, 6, 8, 10, 12, 14, 16, 18]);
    }

    #[test]
    fn par_map_indexed_preserves_closured_state() {
        let offset = 100;
        let results = par_map_indexed(5, |i| i + offset);
        assert_eq!(results, vec![100, 101, 102, 103, 104]);
    }

    #[test]
    fn iteration_seed_produces_distinct_values_per_index() {
        let base = 42;
        let seeds: Vec<u64> = (0..10).map(|i| iteration_seed(base, i)).collect();
        // All seeds should be unique.
        let mut deduped = seeds.clone();
        deduped.sort();
        deduped.dedup();
        assert_eq!(seeds.len(), deduped.len());
    }

    #[test]
    fn iteration_seed_is_deterministic() {
        assert_eq!(iteration_seed(0, 0), iteration_seed(0, 0));
        assert_eq!(iteration_seed(99, 5), iteration_seed(99, 5));
    }
}
