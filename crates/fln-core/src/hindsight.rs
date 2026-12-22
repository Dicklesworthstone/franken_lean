//! Zero-alloc per-core Hindsight Ring nondeterminism-coordinate recorder (U3, Alien §3.10).
//!
//! Strictly distinct from `fln-trace::TraceRingBuffer` (which records rich `JournalEvent` causal
//! spans): [`HindsightRing`] logs ONLY minimal 16-byte nondeterminism coordinates (OCC
//! conflict/retry indices, logical cancellation ticks, packet-loss seeds, fault injections) into
//! a fixed-capacity ring with zero heap allocation on [`HindsightRing::record`] and zero
//! normal-path disk I/O.
//!
//! # Constitutional Invariants
//! - `#![forbid(unsafe_code)]`, zero external crate dependencies.
//! - **Zero `std::time::Instant::now()` calls:** timestamps are strictly monotonic logical `u64`
//!   ticks so `fln-core` stays 100% `wasm32`-clean and `FL-INV-01` deterministic.
//! - **Never imported by `fln-kernel`** (`FL-INV-02` / D6, guarded by `kernel_alien_isolation`).
//! - **Instant rollback:** `enabled = false` (`--no-hindsight`) turns `record()` into an O(1)
//!   no-op with zero overhead.

use crate::lean_hash::mix_hash;

/// Default ring capacity (4,096 × 16 bytes = 64 KiB per worker ring).
pub const DEFAULT_HINDSIGHT_CAPACITY: usize = 4096;

/// Minimal nondeterminism-coordinate event kind (packed as `u16`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum HindsightEventKind {
    Empty = 0,
    OccConflict = 1,
    OccRetry = 2,
    CancelTick = 3,
    PacketDropSeed = 4,
    FaultInject = 5,
    WorkerSchedule = 6,
    CacheFallback = 7,
    Custom = 255,
}

impl HindsightEventKind {
    pub const fn from_u16(raw: u16) -> Option<Self> {
        match raw {
            0 => Some(Self::Empty),
            1 => Some(Self::OccConflict),
            2 => Some(Self::OccRetry),
            3 => Some(Self::CancelTick),
            4 => Some(Self::PacketDropSeed),
            5 => Some(Self::FaultInject),
            6 => Some(Self::WorkerSchedule),
            7 => Some(Self::CacheFallback),
            255 => Some(Self::Custom),
            _ => None,
        }
    }
}

/// 16-byte fixed-size nondeterminism coordinate (zero heap pointers, zero wall-clock fields).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct HindsightEvent {
    /// Strictly monotonic logical tick ID (zero `Instant::now()`).
    pub tick: u64,
    /// `HindsightEventKind` discriminant.
    pub kind: u16,
    /// Logical core / worker slot.
    pub core_id: u16,
    /// Compact coordinate payload (retry index, drop seed, fault code, etc.).
    pub payload: u32,
}

const _: () = assert!(core::mem::size_of::<HindsightEvent>() == 16);

impl HindsightEvent {
    pub const EMPTY: Self = Self {
        tick: 0,
        kind: 0,
        core_id: 0,
        payload: 0,
    };

    #[inline]
    pub const fn new(tick: u64, kind: HindsightEventKind, core_id: u16, payload: u32) -> Self {
        Self {
            tick,
            kind: kind as u16,
            core_id,
            payload,
        }
    }

    /// Encode this 16-byte event into canonical little-endian wire bytes.
    #[inline]
    pub fn to_le_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&self.tick.to_le_bytes());
        out[8..10].copy_from_slice(&self.kind.to_le_bytes());
        out[10..12].copy_from_slice(&self.core_id.to_le_bytes());
        out[12..16].copy_from_slice(&self.payload.to_le_bytes());
        out
    }

    /// Decode a canonical 16-byte event, rejecting unknown `HindsightEventKind` tags.
    #[inline]
    pub fn from_le_bytes(bytes: [u8; 16]) -> Option<Self> {
        let tick = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let kind = u16::from_le_bytes([bytes[8], bytes[9]]);
        let _ = HindsightEventKind::from_u16(kind)?;
        let core_id = u16::from_le_bytes([bytes[10], bytes[11]]);
        let payload = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
        Some(Self {
            tick,
            kind,
            core_id,
            payload,
        })
    }
}

/// Per-core bounded circular nondeterminism ring.
///
/// Allocates its fixed backing buffer once in [`HindsightRing::with_capacity`]; subsequent calls
/// to [`HindsightRing::record`] perform zero heap allocations and zero disk I/O. Only an explicit
/// fault trigger snapshots the ring for durable `FLNHIND1` capture.
#[derive(Debug, Clone)]
pub struct HindsightRing {
    slots: Box<[HindsightEvent]>,
    head: usize,
    len: usize,
    next_tick: u64,
    total_recorded: u64,
    flushed_bytes: usize,
    enabled: bool,
}

impl Default for HindsightRing {
    fn default() -> Self {
        Self::new()
    }
}

impl HindsightRing {
    /// Create a ring with [`DEFAULT_HINDSIGHT_CAPACITY`] (`4,096` events = 64 KiB).
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_HINDSIGHT_CAPACITY)
    }

    /// Create a ring with an explicit fixed capacity (`>= 1`).
    pub fn with_capacity(capacity: usize) -> Self {
        let cap = capacity.max(1);
        Self {
            slots: vec![HindsightEvent::EMPTY; cap].into_boxed_slice(),
            head: 0,
            len: 0,
            next_tick: 1,
            total_recorded: 0,
            flushed_bytes: 0,
            enabled: true,
        }
    }

    /// Create a disabled ring (`--no-hindsight` instant rollback).
    pub fn disabled() -> Self {
        Self {
            slots: vec![HindsightEvent::EMPTY; 1].into_boxed_slice(),
            head: 0,
            len: 0,
            next_tick: 1,
            total_recorded: 0,
            flushed_bytes: 0,
            enabled: false,
        }
    }

    #[inline]
    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[inline]
    pub fn set_enabled(&mut self, enabled: bool) {
        self.enabled = enabled;
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub const fn total_recorded(&self) -> u64 {
        self.total_recorded
    }

    /// Total bytes flushed to durable storage so far (`0` on every clean run!).
    #[inline]
    pub const fn flushed_bytes(&self) -> usize {
        self.flushed_bytes
    }

    /// Record one 16-byte nondeterminism coordinate in O(1) with zero heap allocation and zero I/O.
    ///
    /// Returns the assigned monotonic logical tick (or `0` if disabled).
    #[inline]
    pub fn record(&mut self, kind: HindsightEventKind, core_id: u16, payload: u32) -> u64 {
        if !self.enabled {
            return 0;
        }
        let tick = self.next_tick;
        self.next_tick = self.next_tick.wrapping_add(1).max(1);
        let ev = HindsightEvent::new(tick, kind, core_id, payload);
        self.slots[self.head] = ev;
        self.head += 1;
        if self.head == self.slots.len() {
            self.head = 0;
        }
        if self.len < self.slots.len() {
            self.len += 1;
        }
        self.total_recorded = self.total_recorded.saturating_add(1);
        tick
    }

    /// Clear ring contents while preserving monotonic tick counter and enabled state.
    pub fn clear(&mut self) {
        self.head = 0;
        self.len = 0;
    }

    /// Fault-path snapshot: materialize buffered events in exact oldest-to-newest chronological order.
    /// Never called on the clean normal path.
    pub fn snapshot_chronological(&self) -> Vec<HindsightEvent> {
        let mut out = Vec::with_capacity(self.len);
        if self.len == 0 {
            return out;
        }
        let cap = self.slots.len();
        let start = if self.len == cap { self.head } else { 0 };
        for offset in 0..self.len {
            let idx = (start + offset) % cap;
            out.push(self.slots[idx]);
        }
        out
    }

    /// Trigger a fault capture, recording the serialized byte volume and returning the exact
    /// chronological coordinate slice for `FLNHIND1` sealing in `fln-trace`.
    pub fn capture_on_fault(&mut self) -> Vec<HindsightEvent> {
        let events = self.snapshot_chronological();
        self.flushed_bytes = self
            .flushed_bytes
            .saturating_add(events.len().saturating_mul(16));
        events
    }

    /// Deterministic 64-bit digest over the current chronological coordinate sequence.
    pub fn coordinate_digest(&self) -> u64 {
        let mut h = 0x4849_4E44_5349_4748_u64;
        let cap = self.slots.len();
        let start = if self.len == cap { self.head } else { 0 };
        for offset in 0..self.len {
            let ev = self.slots[(start + offset) % cap];
            h = mix_hash(h, ev.tick);
            let packed =
                ((ev.kind as u64) << 48) | ((ev.core_id as u64) << 32) | (ev.payload as u64);
            h = mix_hash(h, packed);
        }
        h
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_wrap_preserves_exact_chronological_order_and_zero_clean_flush() {
        let mut ring = HindsightRing::with_capacity(4);
        for i in 0..10u32 {
            ring.record(HindsightEventKind::OccRetry, 2, i);
        }
        assert_eq!(ring.flushed_bytes(), 0);
        assert_eq!(ring.len(), 4);
        assert_eq!(ring.total_recorded(), 10);

        let snap = ring.snapshot_chronological();
        let payloads: Vec<u32> = snap.iter().map(|e| e.payload).collect();
        let ticks: Vec<u64> = snap.iter().map(|e| e.tick).collect();
        assert_eq!(payloads, vec![6, 7, 8, 9]);
        assert_eq!(ticks, vec![7, 8, 9, 10]);

        for ev in snap {
            assert_eq!(HindsightEvent::from_le_bytes(ev.to_le_bytes()), Some(ev));
        }
    }

    #[test]
    fn disabled_ring_is_zero_overhead_noop() {
        let mut ring = HindsightRing::disabled();
        assert!(!ring.is_enabled());
        assert_eq!(ring.record(HindsightEventKind::FaultInject, 0, 42), 0);
        assert_eq!(ring.len(), 0);
        assert_eq!(ring.flushed_bytes(), 0);
    }
}
