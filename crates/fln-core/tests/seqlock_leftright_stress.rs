//! 16-thread stress & Miri strict-provenance verification for `SeqlockWords`
//! and safe dual-slot `LeftRightCell` (bead `U2-T`).

#![forbid(unsafe_code)]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;

use fln_core::left_right::LeftRightCell;
use fln_core::seqlock::SeqlockWords;

#[test]
fn seqlock_16_thread_stress_zero_torn_reads() {
    #[cfg(miri)]
    let (readers, ops_per_reader, writes) = (2usize, 64u64, 32u64);
    #[cfg(not(miri))]
    let (readers, ops_per_reader, writes) = (15usize, 67_000u64, 50_000u64);

    let seqlock = Arc::new(SeqlockWords::new([0u64, 1, 2, 0xA5A5_5A5A_1234_5678]));
    let torn_reads = Arc::new(AtomicU64::new(0));
    let total_reads = Arc::new(AtomicU64::new(0));
    let writer_done = Arc::new(AtomicBool::new(false));

    let writer_sl = Arc::clone(&seqlock);
    let writer_flag = Arc::clone(&writer_done);
    let writer = thread::spawn(move || {
        for v in 1..=writes {
            writer_sl.write([
                v,
                v.wrapping_mul(3).wrapping_add(1),
                v.wrapping_mul(7).wrapping_add(2),
                v ^ 0xA5A5_5A5A_1234_5678,
            ]);
        }
        writer_flag.store(true, Ordering::Release);
    });

    let mut handles = Vec::with_capacity(readers);
    for _ in 0..readers {
        let sl = Arc::clone(&seqlock);
        let torn = Arc::clone(&torn_reads);
        let reads = Arc::clone(&total_reads);
        handles.push(thread::spawn(move || {
            let mut prev_seq = 0u64;
            for _ in 0..ops_per_reader {
                let (seq, w) = sl.read_with_seq();
                if (seq & 1) != 0
                    || seq < prev_seq
                    || w[1] != w[0].wrapping_mul(3).wrapping_add(1)
                    || w[2] != w[0].wrapping_mul(7).wrapping_add(2)
                    || w[3] != (w[0] ^ 0xA5A5_5A5A_1234_5678)
                {
                    torn.fetch_add(1, Ordering::Relaxed);
                }
                prev_seq = seq;
                reads.fetch_add(1, Ordering::Relaxed);
            }
        }));
    }

    writer.join().expect("writer panicked");
    for h in handles {
        h.join().expect("reader panicked");
    }
    assert!(writer_done.load(Ordering::Acquire));
    let observed_reads = total_reads.load(Ordering::Acquire);
    let observed_torn = torn_reads.load(Ordering::Acquire);
    assert_eq!(observed_torn, 0, "seqlock must observe 0 torn reads");
    assert!(observed_reads > 0, "readers must execute snapshots");
    #[cfg(not(miri))]
    assert!(
        observed_reads >= 1_000_000,
        "native 16-thread stress must exceed 1,000,000 ops, got {observed_reads}"
    );
    assert_eq!(seqlock.read()[0], writes);
}

#[test]
fn left_right_16_thread_stress_coherent_hot_swaps() {
    #[cfg(miri)]
    let (readers, ops_per_reader, swaps) = (2usize, 64u64, 24u64);
    #[cfg(not(miri))]
    let (readers, ops_per_reader, swaps) = (15usize, 67_000u64, 5_000u64);

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Snapshot {
        epoch: u64,
        checksum: u64,
        entries: [u64; 4],
    }

    let make_snap = |e: u64| Snapshot {
        epoch: e,
        checksum: e.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xDEAD_BEEF_CAFE_BABE,
        entries: [e, e + 1, e + 2, e + 3],
    };

    let cell = Arc::new(LeftRightCell::new(make_snap(0)));
    let inconsistent = Arc::new(AtomicU64::new(0));
    let total_reads = Arc::new(AtomicU64::new(0));

    let writer_cell = Arc::clone(&cell);
    let writer = thread::spawn(move || {
        for e in 1..=swaps {
            if e % 2 == 0 {
                writer_cell.publish(make_snap(e));
            } else {
                writer_cell.update(|s| *s = make_snap(e));
            }
        }
    });

    let mut handles = Vec::with_capacity(readers);
    for _ in 0..readers {
        let c = Arc::clone(&cell);
        let bad = Arc::clone(&inconsistent);
        let reads = Arc::clone(&total_reads);
        handles.push(thread::spawn(move || {
            for _ in 0..ops_per_reader {
                c.read(|snap| {
                    let expected = make_snap(snap.epoch);
                    if *snap != expected {
                        bad.fetch_add(1, Ordering::Relaxed);
                    }
                });
                reads.fetch_add(1, Ordering::Relaxed);
            }
        }));
    }

    writer.join().expect("writer panicked");
    for h in handles {
        h.join().expect("reader panicked");
    }
    assert_eq!(inconsistent.load(Ordering::Acquire), 0);
    #[cfg(not(miri))]
    assert!(total_reads.load(Ordering::Acquire) >= 1_000_000);
    assert_eq!(cell.generation(), swaps);
    assert_eq!(cell.read(|s| s.epoch), swaps);
}
