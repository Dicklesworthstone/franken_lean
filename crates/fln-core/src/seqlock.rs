//! Boehm-2012 UB-free `#![forbid(unsafe_code)]` atomic seqlock (`§14.9`, bead `U2`).
//!
//! Stores payload strictly as `[AtomicU64; N]` accessed with `Ordering::Relaxed`,
//! bracketed by an even/odd sequence counter `seq: AtomicU64` and `Acquire`/`Release`
//! memory fences (Hans Boehm, *"Can Seqlocks Get Along With Programming Language
//! Memory Models?"*, MSPC '12).
//!
//! Because every payload access is an atomic word operation, torn reads during a
//! concurrent write are **NOT** C++20/Rust data races — they are detected by the
//! closing sequence check and retried cleanly, staying 100% Miri (`-Zmiri-strict-provenance`)
//! and TSan clean under `#![forbid(unsafe_code)]` on both native and `wasm32`.
//!
//! # TCB Isolation (`FL-INV-02` / D6)
//! `fln-kernel` MUST NEVER import this module (mechanically guarded by
//! `crates/fln-conformance/tests/kernel_alien_isolation.rs`).

use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering, fence};

/// Lock-free-reader, UB-free seqlock protecting `N` `u64` words.
#[derive(Debug)]
pub struct SeqlockWords<const N: usize> {
    seq: AtomicU64,
    words: [AtomicU64; N],
    write_lock: Mutex<()>,
}

impl<const N: usize> SeqlockWords<N> {
    /// Construct a new seqlock initialized to `initial` at sequence `0`.
    pub fn new(initial: [u64; N]) -> Self {
        Self {
            seq: AtomicU64::new(0),
            words: initial.map(AtomicU64::new),
            write_lock: Mutex::new(()),
        }
    }

    /// Current sequence counter (even when quiescent, odd while a write is in progress).
    pub fn sequence(&self) -> u64 {
        self.seq.load(Ordering::Acquire)
    }

    /// Atomically publish a new `N`-word snapshot.
    ///
    /// Multiple writers are serialized via an internal mutex; readers never block
    /// the writer and never acquire a lock.
    pub fn write(&self, payload: [u64; N]) {
        let _guard = self
            .write_lock
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let s = self.seq.load(Ordering::Relaxed);
        // Mark writer active (odd sequence). Release fence orders the odd mark
        // before any payload word store.
        self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
        fence(Ordering::Release);
        for (dst, val) in self.words.iter().zip(payload) {
            dst.store(val, Ordering::Relaxed);
        }
        // Release store publishes all preceding word stores before the even mark.
        self.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    /// Attempt one lock-free consistent snapshot read without spinning.
    ///
    /// Returns `Some((seq, words))` if observed between quiescent even sequence
    /// boundaries, or `None` if a concurrent write overlapped the read.
    pub fn try_read_with_seq(&self) -> Option<(u64, [u64; N])> {
        let seq1 = self.seq.load(Ordering::Acquire);
        if seq1 & 1 != 0 {
            return None;
        }
        let mut out = [0u64; N];
        for (dst, src) in out.iter_mut().zip(self.words.iter()) {
            *dst = src.load(Ordering::Relaxed);
        }
        // Boehm-2012 Acquire fence orders all preceding relaxed payload loads
        // before the closing sequence check.
        fence(Ordering::Acquire);
        let seq2 = self.seq.load(Ordering::Relaxed);
        if seq1 == seq2 {
            Some((seq1, out))
        } else {
            None
        }
    }

    /// Attempt one lock-free consistent snapshot read without spinning.
    pub fn try_read(&self) -> Option<[u64; N]> {
        self.try_read_with_seq().map(|(_, words)| words)
    }

    /// Read a consistent `N`-word snapshot together with its even sequence version.
    pub fn read_with_seq(&self) -> (u64, [u64; N]) {
        loop {
            if let Some(snapshot) = self.try_read_with_seq() {
                return snapshot;
            }
            std::hint::spin_loop();
        }
    }

    /// Read a consistent `N`-word snapshot (retrying cleanly on concurrent write).
    pub fn read(&self) -> [u64; N] {
        self.read_with_seq().1
    }
}

impl<const N: usize> Default for SeqlockWords<N> {
    fn default() -> Self {
        Self::new([0u64; N])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sequential_write_and_read_roundtrip() {
        let sl = SeqlockWords::new([1, 2, 3, 4]);
        assert_eq!(sl.read_with_seq(), (0, [1, 2, 3, 4]));
        sl.write([10, 20, 30, 40]);
        assert_eq!(sl.read_with_seq(), (2, [10, 20, 30, 40]));
        sl.write([100, 200, 300, 400]);
        assert_eq!(sl.read(), [100, 200, 300, 400]);
        assert_eq!(sl.sequence(), 4);
    }

    #[test]
    fn concurrent_readers_observe_zero_torn_snapshots() {
        use std::sync::Arc;
        use std::thread;

        let sl = Arc::new(SeqlockWords::new([0u64, 1, 2, 0xA5A5_5A5A_1234_5678]));
        let done = Arc::new(std::sync::atomic::AtomicBool::new(false));

        let mut handles = Vec::new();
        for _ in 0..4 {
            let sl = Arc::clone(&sl);
            let done = Arc::clone(&done);
            handles.push(thread::spawn(move || {
                let mut prev_seq = 0u64;
                while !done.load(Ordering::Acquire) {
                    let (seq, w) = sl.read_with_seq();
                    assert_eq!(seq & 1, 0, "observed odd sequence");
                    assert!(seq >= prev_seq, "sequence went backwards");
                    prev_seq = seq;
                    assert_eq!(w[1], w[0].wrapping_mul(3).wrapping_add(1));
                    assert_eq!(w[2], w[0].wrapping_mul(7).wrapping_add(2));
                    assert_eq!(w[3], w[0] ^ 0xA5A5_5A5A_1234_5678);
                }
            }));
        }

        for v in 1..=200u64 {
            sl.write([
                v,
                v.wrapping_mul(3).wrapping_add(1),
                v.wrapping_mul(7).wrapping_add(2),
                v ^ 0xA5A5_5A5A_1234_5678,
            ]);
        }
        done.store(true, Ordering::Release);
        for h in handles {
            h.join().expect("reader thread panicked");
        }
        assert_eq!(sl.read()[0], 200);
    }
}
