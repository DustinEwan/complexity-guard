use std::sync::atomic::{AtomicUsize, Ordering};

/// Work-stealing parallel map preserving exact input slice ordering.
pub(crate) fn parallel_map_ordered<T: Sync, R: Send, F: Fn(&T) -> R + Sync>(
    items: &[T],
    f: F,
) -> Vec<R> {
    let workers = if items.len() < 8 {
        1
    } else {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(items.len())
    };
    if workers <= 1 {
        return items.iter().map(f).collect();
    }
    let cursor = AtomicUsize::new(0);
    let mut indexed: Vec<(usize, R)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(i) else {
                            break;
                        };
                        local.push((i, f(item)));
                    }
                    local
                })
            })
            .collect();
        let mut merged = Vec::with_capacity(items.len());
        for h in handles {
            merged.extend(h.join().expect("cohesion worker thread panicked"));
        }
        merged
    });
    indexed.sort_unstable_by_key(|(i, _)| *i);
    indexed.into_iter().map(|(_, r)| r).collect()
}
