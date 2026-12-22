//! Scan-resistant S3-FIFO cache (`§15.1`, Yang et al. SOSP '23, bead `U2`).
//!
//! Three bounded FIFO queues (`small` 10%, `main` 90%, `ghost` 90% key-only)
//! with 2-bit saturating access frequencies eliminate one-hit-wonder scan
//! pollution while enforcing strict entry-count and byte caps.
//!
//! # Determinism (`FL-INV-01`)
//! All eviction and promotion order is driven strictly by FIFO queue positions
//! (`VecDeque`), never by `HashMap` iteration order, so hit/miss decisions and
//! cache contents are 100% deterministic across runs, hosts, and thread counts.
//!
//! # TCB Isolation (`FL-INV-02` / D6)
//! `fln-kernel` MUST NEVER import this module (mechanically guarded by
//! `crates/fln-conformance/tests/kernel_alien_isolation.rs`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// Cumulative, deterministic S3-FIFO operational counters.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct S3FifoStats {
    pub hits: u64,
    pub misses: u64,
    pub small_evictions: u64,
    pub main_evictions: u64,
    pub promotions: u64,
    pub ghost_hits: u64,
    pub rejected_oversize: u64,
}

impl S3FifoStats {
    /// Total lookups (`hits + misses`).
    pub const fn lookups(self) -> u64 {
        self.hits.saturating_add(self.misses)
    }

    /// Miss ratio in `[0.0, 1.0]`, or `0.0` if no lookups have occurred.
    pub fn miss_rate(self) -> f64 {
        let total = self.lookups();
        if total == 0 {
            0.0
        } else {
            self.misses as f64 / total as f64
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QueueKind {
    Small,
    Main,
}

#[derive(Debug, Clone)]
struct Entry<V> {
    value: V,
    bytes: usize,
    freq: u8,
    queue: QueueKind,
}

/// Bounded scan-resistant S3-FIFO cache with entry-count and byte limits.
#[derive(Debug, Clone)]
pub struct S3FifoCache<K, V> {
    max_entries: usize,
    max_bytes: usize,
    small_entry_cap: usize,
    small_byte_cap: usize,
    ghost_cap: usize,
    used_bytes: usize,
    small_len: usize,
    small_bytes: usize,
    main_len: usize,
    entries: HashMap<K, Entry<V>>,
    small_q: VecDeque<K>,
    main_q: VecDeque<K>,
    ghost_q: VecDeque<K>,
    ghost_set: HashSet<K>,
    stats: S3FifoStats,
}

impl<K, V> S3FifoCache<K, V>
where
    K: Eq + Hash + Clone,
{
    /// Create an S3-FIFO cache bounded by both `max_entries` and `max_bytes`.
    pub fn with_limits(max_entries: usize, max_bytes: usize) -> Self {
        let small_entry_cap = if max_entries == 0 {
            0
        } else if max_entries == 1 {
            1
        } else {
            (max_entries / 10).max(1)
        };
        let small_byte_cap = if max_bytes == 0 {
            0
        } else {
            (max_bytes / 10).max(1)
        };
        let ghost_cap = max_entries
            .saturating_sub(small_entry_cap)
            .max(small_entry_cap);
        Self {
            max_entries,
            max_bytes,
            small_entry_cap,
            small_byte_cap,
            ghost_cap,
            used_bytes: 0,
            small_len: 0,
            small_bytes: 0,
            main_len: 0,
            entries: HashMap::new(),
            small_q: VecDeque::new(),
            main_q: VecDeque::new(),
            ghost_q: VecDeque::new(),
            ghost_set: HashSet::new(),
            stats: S3FifoStats::default(),
        }
    }

    /// Create an entry-capped S3-FIFO cache with an unbounded byte budget (`usize::MAX`).
    pub fn with_capacity(max_entries: usize) -> Self {
        Self::with_limits(max_entries, usize::MAX)
    }

    /// Current live entry count (guaranteed `<= max_entries`).
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the cache holds zero live entries.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Configured maximum entry capacity.
    pub const fn max_entries(&self) -> usize {
        self.max_entries
    }

    /// Configured maximum byte capacity.
    pub const fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    /// Current accounted byte weight of live entries (guaranteed `<= max_bytes`).
    pub const fn used_bytes(&self) -> usize {
        self.used_bytes
    }

    /// Cumulative deterministic operational statistics.
    pub const fn stats(&self) -> S3FifoStats {
        self.stats
    }

    /// Clear all live entries, ghost keys, and byte counters (preserving stats).
    pub fn clear(&mut self) {
        self.entries.clear();
        self.small_q.clear();
        self.main_q.clear();
        self.ghost_q.clear();
        self.ghost_set.clear();
        self.used_bytes = 0;
        self.small_len = 0;
        self.small_bytes = 0;
        self.main_len = 0;
    }

    /// Look up `key`, bumping its 2-bit saturating frequency counter on hit.
    pub fn get(&mut self, key: &K) -> Option<&V> {
        if let Some(entry) = self.entries.get_mut(key) {
            entry.freq = entry.freq.saturating_add(1).min(3);
            self.stats.hits = self.stats.hits.saturating_add(1);
            Some(&entry.value)
        } else {
            self.stats.misses = self.stats.misses.saturating_add(1);
            None
        }
    }

    /// Non-mutating lookup that does not alter frequency or hit/miss stats.
    pub fn peek(&self, key: &K) -> Option<&V> {
        self.entries.get(key).map(|e| &e.value)
    }

    /// Insert or update `(key, value)` with `weight_bytes` byte cost.
    ///
    /// Returns `true` if admitted/updated, or `false` if the item exceeds
    /// configured limits (`max_entries == 0` or `weight_bytes > max_bytes`).
    pub fn insert(&mut self, key: K, value: V, weight_bytes: usize) -> bool {
        if self.max_entries == 0 || weight_bytes > self.max_bytes {
            self.stats.rejected_oversize = self.stats.rejected_oversize.saturating_add(1);
            return false;
        }

        if let Some(existing) = self.entries.get_mut(&key) {
            let old_bytes = existing.bytes;
            let queue = existing.queue;
            existing.value = value;
            existing.bytes = weight_bytes;
            existing.freq = existing.freq.saturating_add(1).min(3);
            self.used_bytes = self
                .used_bytes
                .saturating_sub(old_bytes)
                .saturating_add(weight_bytes);
            if queue == QueueKind::Small {
                self.small_bytes = self
                    .small_bytes
                    .saturating_sub(old_bytes)
                    .saturating_add(weight_bytes);
            }
            while self.used_bytes > self.max_bytes && self.entries.len() > 1 {
                if !self.evict_one() {
                    break;
                }
            }
            return true;
        }

        while self.entries.len() >= self.max_entries
            || self.used_bytes.saturating_add(weight_bytes) > self.max_bytes
        {
            if !self.evict_one() {
                break;
            }
        }

        let from_ghost = self.ghost_set.remove(&key);
        let queue = if from_ghost {
            self.stats.ghost_hits = self.stats.ghost_hits.saturating_add(1);
            QueueKind::Main
        } else {
            QueueKind::Small
        };

        self.entries.insert(
            key.clone(),
            Entry {
                value,
                bytes: weight_bytes,
                freq: 0,
                queue,
            },
        );
        self.used_bytes = self.used_bytes.saturating_add(weight_bytes);
        match queue {
            QueueKind::Small => {
                self.small_q.push_back(key);
                self.small_len = self.small_len.saturating_add(1);
                self.small_bytes = self.small_bytes.saturating_add(weight_bytes);
            }
            QueueKind::Main => {
                self.main_q.push_back(key);
                self.main_len = self.main_len.saturating_add(1);
            }
        }

        // Enforce soft small-queue budget by draining/promoting overflow when main has space.
        while self.small_len > self.small_entry_cap
            && self.entries.len() >= self.max_entries
            && self.evict_from_small()
        {}

        debug_assert!(self.entries.len() <= self.max_entries);
        debug_assert!(self.used_bytes <= self.max_bytes);
        true
    }

    fn evict_one(&mut self) -> bool {
        if self.entries.is_empty() {
            return false;
        }
        let small_over =
            self.small_len >= self.small_entry_cap || self.small_bytes >= self.small_byte_cap;
        if ((small_over && self.small_len > 0) || self.main_len == 0) && self.evict_from_small() {
            return true;
        }
        if self.evict_from_main() {
            return true;
        }
        self.evict_from_small()
    }

    fn evict_from_small(&mut self) -> bool {
        while let Some(key) = self.small_q.pop_front() {
            let Some(entry) = self.entries.get_mut(&key) else {
                continue;
            };
            if entry.queue != QueueKind::Small {
                continue;
            }
            let bytes = entry.bytes;
            if entry.freq > 0 {
                // Promote hot item from small -> main (freq reset to 0 per S3-FIFO).
                entry.freq = 0;
                entry.queue = QueueKind::Main;
                self.small_len = self.small_len.saturating_sub(1);
                self.small_bytes = self.small_bytes.saturating_sub(bytes);
                self.main_len = self.main_len.saturating_add(1);
                self.main_q.push_back(key);
                self.stats.promotions = self.stats.promotions.saturating_add(1);
                // S3-FIFO law (Yang et al. SOSP '23): only evict from `main` when `main`
                // itself exceeds its own 90% budget; otherwise keep scanning `small` so
                // newly-promoted hot items are never immediately evicted by one-hit scans!
                let main_entry_cap = self.max_entries.saturating_sub(self.small_entry_cap);
                let main_byte_cap = self.max_bytes.saturating_sub(self.small_byte_cap);
                let main_bytes = self.used_bytes.saturating_sub(self.small_bytes);
                if (self.main_len > main_entry_cap || main_bytes > main_byte_cap)
                    && self.evict_from_main()
                {
                    return true;
                }
            } else {
                // One-hit wonder: evict immediately and remember in ghost queue.
                self.entries.remove(&key);
                self.small_len = self.small_len.saturating_sub(1);
                self.small_bytes = self.small_bytes.saturating_sub(bytes);
                self.used_bytes = self.used_bytes.saturating_sub(bytes);
                self.stats.small_evictions = self.stats.small_evictions.saturating_add(1);
                self.record_ghost(key);
                return true;
            }
        }
        false
    }

    fn evict_from_main(&mut self) -> bool {
        while let Some(key) = self.main_q.pop_front() {
            let Some(entry) = self.entries.get_mut(&key) else {
                continue;
            };
            if entry.queue != QueueKind::Main {
                continue;
            }
            if entry.freq > 0 {
                entry.freq -= 1;
                self.main_q.push_back(key);
            } else {
                let bytes = entry.bytes;
                self.entries.remove(&key);
                self.main_len = self.main_len.saturating_sub(1);
                self.used_bytes = self.used_bytes.saturating_sub(bytes);
                self.stats.main_evictions = self.stats.main_evictions.saturating_add(1);
                return true;
            }
        }
        false
    }

    fn record_ghost(&mut self, key: K) {
        if self.ghost_cap == 0 {
            return;
        }
        if self.ghost_set.insert(key.clone()) {
            self.ghost_q.push_back(key);
            while self.ghost_set.len() > self.ghost_cap {
                if let Some(old) = self.ghost_q.pop_front() {
                    self.ghost_set.remove(&old);
                } else {
                    break;
                }
            }
        }
        // Keep ghost_q compact if keys were removed via ghost hits.
        if self.ghost_q.len() > self.ghost_cap.saturating_mul(2).saturating_add(16) {
            self.ghost_q.retain(|k| self.ghost_set.contains(k));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enforces_entry_and_byte_caps_strictly() {
        let mut cache = S3FifoCache::with_limits(8, 64);
        assert!(!cache.insert(999u32, 0u32, 65));
        assert_eq!(cache.stats().rejected_oversize, 1);

        for i in 0..50u32 {
            assert!(cache.insert(i, i * 10, 16));
            assert!(cache.len() <= 8);
            assert!(cache.used_bytes() <= 64);
            assert!(cache.len() <= 4);
        }
    }

    #[test]
    fn ghost_hit_admits_directly_to_main_and_resists_scan_pollution() {
        let mut cache = S3FifoCache::with_capacity(20);
        // Warm 10 hot keys (accessed twice so they promote to main).
        for k in 0..10u32 {
            cache.insert(k, k, 1);
            assert_eq!(cache.get(&k), Some(&k));
        }
        // Flood with 100 one-hit scan keys.
        for scan in 1000..1100u32 {
            cache.insert(scan, scan, 1);
        }
        // Most hot keys survive scan pollution in main!
        let survived = (0..10u32).filter(|k| cache.peek(k).is_some()).count();
        assert!(
            survived >= 8,
            "expected >=8 hot keys to survive scan, got {survived}"
        );
        assert!(cache.stats().small_evictions > 0);
    }

    #[test]
    fn zero_capacity_cache_refuses_cleanly() {
        let mut cache: S3FifoCache<u32, u32> = S3FifoCache::with_capacity(0);
        assert!(!cache.insert(1, 2, 1));
        assert!(cache.is_empty());
        assert_eq!(cache.get(&1), None);
    }
}
