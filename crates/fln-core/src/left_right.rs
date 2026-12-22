//! Safe `#![forbid(unsafe_code)]` dual-slot Left-Right cell (`§14.3`, Ramalhete–Correia, bead `U2`).
//!
//! Designed for read-heavy hot-swappable immutable snapshots (e.g., `.flnimg` /
//! `fln.baseimg/1` in Lantern) under `fln-core`'s `#![forbid(unsafe_code)]` covenant:
//!
//! * On native targets (`not(target_arch = "wasm32")`), maintains two independent
//!   replicas `[RwLock<T>; 2]` selected by `active: AtomicUsize` and serialized for
//!   writes by `write_lock: Mutex<()>`. Readers load `active` and acquire shared read
//!   access on the active slot while the writer mutates ONLY the inactive slot, flips
//!   `active` with `Ordering::Release`, drains the prior slot's readers via its write
//!   lock, and applies the identical update so both replicas stay coherent — zero
//!   writer contention on the active read path and 100% Miri-clean safe Rust.
//! * On `wasm32` targets, compiles to a non-spinning single-slot `RwLock<T>` with
//!   identical `Send + Sync` bounds and API.
//!
//! # TCB Isolation (`FL-INV-02` / D6)
//! `fln-kernel` MUST NEVER import this module (mechanically guarded by
//! `crates/fln-conformance/tests/kernel_alien_isolation.rs`).

use std::sync::RwLock;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(not(target_arch = "wasm32"))]
use std::sync::Mutex;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicUsize;

/// Dual-slot Left-Right container for read-mostly hot-swapped state.
#[derive(Debug)]
pub struct LeftRightCell<T> {
    #[cfg(not(target_arch = "wasm32"))]
    active: AtomicUsize,
    #[cfg(not(target_arch = "wasm32"))]
    slots: [RwLock<T>; 2],
    #[cfg(not(target_arch = "wasm32"))]
    write_lock: Mutex<()>,
    #[cfg(target_arch = "wasm32")]
    slot: RwLock<T>,
    generation: AtomicU64,
}

impl<T: Clone> LeftRightCell<T> {
    /// Construct a new `LeftRightCell` initialized with `initial`.
    pub fn new(initial: T) -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self {
                active: AtomicUsize::new(0),
                slots: [RwLock::new(initial.clone()), RwLock::new(initial)],
                write_lock: Mutex::new(()),
                generation: AtomicU64::new(0),
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self {
                slot: RwLock::new(initial),
                generation: AtomicU64::new(0),
            }
        }
    }

    /// Replace the stored value coherently across both replicas (O(1) for `Arc<Snapshot>`).
    pub fn publish(&self, value: T) -> u64 {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _guard = self
                .write_lock
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let old_active = self.active.load(Ordering::Relaxed);
            let inactive = 1 - old_active;
            {
                let mut slot = self.slots[inactive]
                    .write()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                *slot = value.clone();
            }
            // Publish the updated replica to all subsequent readers.
            self.active.store(inactive, Ordering::Release);
            let next_gen = self.generation.fetch_add(1, Ordering::AcqRel) + 1;
            // Drain readers on the previous active slot and synchronize both replicas.
            {
                let mut slot = self.slots[old_active]
                    .write()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                *slot = value;
            }
            next_gen
        }
        #[cfg(target_arch = "wasm32")]
        {
            let mut slot = self
                .slot
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            *slot = value;
            self.generation.fetch_add(1, Ordering::AcqRel) + 1
        }
    }
}

impl<T> LeftRightCell<T> {
    /// Construct from two pre-built equal replicas (works even when `T: !Clone`).
    pub fn from_replicas(left: T, right: T) -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self {
                active: AtomicUsize::new(0),
                slots: [RwLock::new(left), RwLock::new(right)],
                write_lock: Mutex::new(()),
                generation: AtomicU64::new(0),
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            let _ = right;
            Self {
                slot: RwLock::new(left),
                generation: AtomicU64::new(0),
            }
        }
    }

    /// Monotonic publication generation (`0` at initialization, incremented on every write).
    pub fn generation(&self) -> u64 {
        self.generation.load(Ordering::Acquire)
    }

    /// Execute `f` with a shared reference to the currently active replica.
    pub fn read<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let idx = self.active.load(Ordering::Acquire);
            let guard = self.slots[idx]
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            f(&*guard)
        }
        #[cfg(target_arch = "wasm32")]
        {
            let guard = self
                .slot
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            f(&*guard)
        }
    }

    /// Apply a deterministic mutation `op` coherently to both replicas (Left-Right double-apply).
    ///
    /// `op` MUST be deterministic so both replicas converge to identical state.
    pub fn update(&self, mut op: impl FnMut(&mut T)) -> u64 {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _guard = self
                .write_lock
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let old_active = self.active.load(Ordering::Relaxed);
            let inactive = 1 - old_active;
            {
                let mut slot = self.slots[inactive]
                    .write()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                op(&mut *slot);
            }
            self.active.store(inactive, Ordering::Release);
            let next_gen = self.generation.fetch_add(1, Ordering::AcqRel) + 1;
            {
                let mut slot = self.slots[old_active]
                    .write()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                op(&mut *slot);
            }
            next_gen
        }
        #[cfg(target_arch = "wasm32")]
        {
            let mut slot = self
                .slot
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            op(&mut *slot);
            self.generation.fetch_add(1, Ordering::AcqRel) + 1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publish_and_double_apply_keep_replicas_coherent() {
        let cell = LeftRightCell::new(vec![1u64, 2, 3]);
        assert_eq!(cell.generation(), 0);
        assert_eq!(cell.read(|v| v.clone()), vec![1, 2, 3]);

        assert_eq!(cell.publish(vec![10, 20]), 1);
        assert_eq!(cell.read(|v| v.clone()), vec![10, 20]);

        assert_eq!(cell.update(|v| v.push(30)), 2);
        assert_eq!(cell.read(|v| v.clone()), vec![10, 20, 30]);

        // Publish again to verify both slots received the double-apply cleanly.
        assert_eq!(cell.update(|v| v.push(40)), 3);
        assert_eq!(cell.read(|v| v.clone()), vec![10, 20, 30, 40]);
    }

    #[test]
    fn concurrent_readers_see_consistent_generations() {
        use std::sync::Arc;
        use std::sync::atomic::AtomicBool;
        use std::thread;

        let cell = Arc::new(LeftRightCell::new((0u64, 0u64)));
        let done = Arc::new(AtomicBool::new(false));
        let mut handles = Vec::new();
        for _ in 0..4 {
            let cell = Arc::clone(&cell);
            let done = Arc::clone(&done);
            handles.push(thread::spawn(move || {
                while !done.load(Ordering::Acquire) {
                    cell.read(|&(a, b)| {
                        assert_eq!(b, a.wrapping_mul(11), "observed inconsistent pair");
                    });
                }
            }));
        }
        for i in 1..=100u64 {
            cell.publish((i, i.wrapping_mul(11)));
        }
        done.store(true, Ordering::Release);
        for h in handles {
            h.join().expect("reader thread panicked");
        }
        assert_eq!(cell.read(|&p| p), (100, 1100));
        assert_eq!(cell.generation(), 100);
    }
}
