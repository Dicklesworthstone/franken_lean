//! Paired S3-FIFO vs LRU scan-pollution benchmark & cap-invariant suite (bead `U2-T`).
//!
//! Runs a deterministic Zipf-0.9 hot working set interleaved with 50% one-hit-wonder
//! WHNF/defeq scan bursts at identical entry & byte caps, asserting that
//! `S3FifoCache` cuts miss ratio by >= 15% vs classic LRU (`s3fifo_miss_rate <= 0.85 * lru_miss_rate`)
//! while strictly enforcing `len() <= cap` and `used_bytes() <= max_bytes` at every step.

#![forbid(unsafe_code)]

use fln_core::s3_fifo::S3FifoCache;
use std::collections::{HashMap, VecDeque};

/// Simple exact LRU baseline comparator (doubly-linked order emulated deterministically
/// via monotonic access-stamp promotion over `VecDeque` + generation counters).
struct ExactLru {
    cap: usize,
    tick: u64,
    map: HashMap<u64, (u64, u64)>, // key -> (val, last_tick)
    queue: VecDeque<(u64, u64)>,   // (key, tick)
    hits: u64,
    misses: u64,
}

impl ExactLru {
    fn new(cap: usize) -> Self {
        Self {
            cap,
            tick: 0,
            map: HashMap::new(),
            queue: VecDeque::new(),
            hits: 0,
            misses: 0,
        }
    }

    fn access(&mut self, key: u64) {
        self.tick += 1;
        let t = self.tick;
        if let Some(entry) = self.map.get_mut(&key) {
            entry.1 = t;
            self.queue.push_back((key, t));
            self.hits += 1;
            return;
        }
        self.misses += 1;
        while self.map.len() >= self.cap {
            let Some((old_k, old_t)) = self.queue.pop_front() else {
                break;
            };
            if self
                .map
                .get(&old_k)
                .is_some_and(|&(_, cur_t)| cur_t == old_t)
            {
                self.map.remove(&old_k);
                break;
            }
        }
        self.map.insert(key, (key, t));
        self.queue.push_back((key, t));
    }

    fn miss_rate(&self) -> f64 {
        let total = self.hits + self.misses;
        if total == 0 {
            0.0
        } else {
            self.misses as f64 / total as f64
        }
    }
}

/// Deterministic SplitMix64 PRNG (`FL-INV-01` — zero `RandomState` or wall-clock seed).
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }
}

fn build_zipf_cdf(n: usize, alpha: f64) -> Vec<f64> {
    let mut cdf = Vec::with_capacity(n);
    let mut total = 0.0;
    for rank in 1..=n {
        total += 1.0 / (rank as f64).powf(alpha);
        cdf.push(total);
    }
    for v in &mut cdf {
        *v /= total;
    }
    cdf
}

fn generate_zipf_plus_scan_trace(total_ops: usize, hot_universe: usize) -> Vec<u64> {
    let cdf = build_zipf_cdf(hot_universe, 0.9);
    let mut rng = SplitMix64(0xF1A4_2026_1218_0002);
    let mut trace = Vec::with_capacity(total_ops);
    let mut scan_key = 10_000_000u64;

    // 50% Zipf-0.9 hot lookups + 50% one-hit-wonder WHNF scan keys (in bursts).
    for i in 0..total_ops {
        if i % 2 == 1 {
            scan_key += 1;
            trace.push(scan_key);
        } else {
            let u = rng.next_f64();
            let idx = cdf.partition_point(|&p| p < u).min(hot_universe - 1);
            trace.push(idx as u64);
        }
    }
    trace
}

#[test]
fn s3_fifo_beats_lru_by_at_least_15_percent_under_zipf_scan_pollution() {
    let cap = 256usize;
    let max_bytes = cap * 64;
    let trace = generate_zipf_plus_scan_trace(40_000, 512);

    let mut s3 = S3FifoCache::with_limits(cap, max_bytes);
    let mut lru = ExactLru::new(cap);

    for &k in &trace {
        if s3.get(&k).is_none() {
            assert!(s3.insert(k, k, 64));
        }
        assert!(
            s3.len() <= cap,
            "S3-FIFO entry cap violated: {} > {cap}",
            s3.len()
        );
        assert!(
            s3.used_bytes() <= max_bytes,
            "S3-FIFO byte cap violated: {} > {max_bytes}",
            s3.used_bytes()
        );
        lru.access(k);
    }

    let s3_miss = s3.stats().miss_rate();
    let lru_miss = lru.miss_rate();

    // Repeat the identical workload on a fresh instance to assert FL-INV-01 determinism.
    let mut s3_repeat = S3FifoCache::with_limits(cap, max_bytes);
    for &k in &trace {
        if s3_repeat.get(&k).is_none() {
            assert!(s3_repeat.insert(k, k, 64));
        }
    }
    assert_eq!(
        s3.stats(),
        s3_repeat.stats(),
        "S3-FIFO stats must be deterministic (FL-INV-01)"
    );

    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"suite_case\":\"u2_s3fifo_vs_lru\",\"cap\":{cap},\"ops\":{},\"s3fifo_miss_rate\":{s3_miss:.6},\"lru_miss_rate\":{lru_miss:.6},\"ratio\":{:.6}}}",
        trace.len(),
        s3_miss / lru_miss
    );

    assert!(
        s3_miss <= 0.85 * lru_miss,
        "expected S3-FIFO miss rate ({s3_miss:.4}) <= 0.85 * LRU miss rate ({lru_miss:.4}, threshold {:.4})",
        0.85 * lru_miss
    );
}
