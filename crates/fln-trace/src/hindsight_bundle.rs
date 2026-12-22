//! Dedicated SHA-256-sealed `FLNHIND1` Hindsight Ring container (U3, Alien §3.10).
//!
//! Preserves frozen `FLNRPLY1` (`TRACE_CODEC_VERSION = 1` in `journal.rs`) completely untouched
//! (zero wire-format breakage and zero merge conflicts with peer `gtxv.27`). Captures fault-path
//! [`HindsightEvent`] coordinates from `fln_core::hindsight::HindsightRing`, seals them with
//! FIPS 180-4 SHA-256, and supports deterministic replay under `TraceLimits` (`FL-INV-07`).

use fln_core::hindsight::HindsightEvent;

use crate::journal::{TraceError, TraceInconclusive, TraceLimits, sha256};

/// Magic header for SHA-256-sealed Hindsight Ring containers (`FLNHIND1`).
pub const HINDSIGHT_BUNDLE_MAGIC: &[u8; 8] = b"FLNHIND1";
/// Frozen v1 wire format version for `FLNHIND1` containers.
pub const HINDSIGHT_BUNDLE_VERSION: u16 = 1;
/// Header size in bytes: `MAGIC(8) + VERSION(2) + FAULT_CODE(4) + RESERVED(2) + EVENT_COUNT(4) = 20`.
pub const HINDSIGHT_HEADER_BYTES: usize = 20;
/// Trailer SHA-256 seal size in bytes.
pub const HINDSIGHT_SEAL_BYTES: usize = 32;

/// Unsealed hindsight fault capture ready to encode into `FLNHIND1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HindsightBundle {
    pub fault_code: u32,
    pub events: Vec<HindsightEvent>,
}

/// Verified `FLNHIND1` container whose SHA-256 seal matched its exact wire bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedHindsightBundle {
    pub version: u16,
    pub fault_code: u32,
    pub events: Vec<HindsightEvent>,
    pub bundle_sha256: [u8; 32],
}

/// Deterministic replay outcome over a [`VerifiedHindsightBundle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HindsightReplayReport {
    pub fault_code: u32,
    pub event_count: usize,
    pub first_tick: u64,
    pub last_tick: u64,
    /// Deterministic SHA-256 digest of the replayed state transitions and final fault verdict.
    pub replay_fault_hash: [u8; 32],
    /// Exact SHA-256 of the verified `FLNHIND1` bundle.
    pub bundle_sha256: [u8; 32],
}

/// Encode a [`HindsightBundle`] into a SHA-256-sealed `FLNHIND1` byte vector bounded by `limits`.
pub fn encode_hindsight_bundle(
    bundle: &HindsightBundle,
    limits: TraceLimits,
) -> Result<Vec<u8>, TraceError> {
    if bundle.events.len() > limits.max_events {
        return Err(TraceError::Inconclusive(TraceInconclusive::EventLimit));
    }
    let payload_bytes = bundle
        .events
        .len()
        .checked_mul(16)
        .ok_or(TraceError::Inconclusive(TraceInconclusive::ByteLimit))?;
    let total_bytes = HINDSIGHT_HEADER_BYTES
        .checked_add(payload_bytes)
        .and_then(|n| n.checked_add(HINDSIGHT_SEAL_BYTES))
        .ok_or(TraceError::Inconclusive(TraceInconclusive::ByteLimit))?;
    if total_bytes > limits.max_bytes {
        return Err(TraceError::Inconclusive(TraceInconclusive::ByteLimit));
    }
    let event_count_u32 = u32::try_from(bundle.events.len())
        .map_err(|_| TraceError::Inconclusive(TraceInconclusive::EventLimit))?;

    let mut out = Vec::with_capacity(total_bytes);
    out.extend_from_slice(HINDSIGHT_BUNDLE_MAGIC);
    out.extend_from_slice(&HINDSIGHT_BUNDLE_VERSION.to_le_bytes());
    out.extend_from_slice(&bundle.fault_code.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes()); // reserved = 0
    out.extend_from_slice(&event_count_u32.to_le_bytes());
    for ev in &bundle.events {
        out.extend_from_slice(&ev.to_le_bytes());
    }
    let seal = sha256(&out);
    out.extend_from_slice(&seal);
    Ok(out)
}

/// Decode and cryptographically verify a `FLNHIND1` byte slice under `limits`.
pub fn decode_hindsight_bundle(
    bytes: &[u8],
    limits: TraceLimits,
) -> Result<VerifiedHindsightBundle, TraceError> {
    if bytes.len() > limits.max_bytes {
        return Err(TraceError::Inconclusive(TraceInconclusive::ByteLimit));
    }
    if bytes.len() < HINDSIGHT_HEADER_BYTES + HINDSIGHT_SEAL_BYTES {
        return Err(TraceError::Encoding(
            "FLNHIND1 bundle truncated before header and SHA-256 seal",
        ));
    }
    if &bytes[0..8] != HINDSIGHT_BUNDLE_MAGIC {
        return Err(TraceError::Encoding("missing FLNHIND1 magic header"));
    }
    let version = u16::from_le_bytes([bytes[8], bytes[9]]);
    if version != HINDSIGHT_BUNDLE_VERSION {
        return Err(TraceError::UnsupportedVersion(u32::from(version)));
    }
    let fault_code = u32::from_le_bytes([bytes[10], bytes[11], bytes[12], bytes[13]]);
    let reserved = u16::from_le_bytes([bytes[14], bytes[15]]);
    if reserved != 0 {
        return Err(TraceError::Encoding(
            "non-zero reserved field in FLNHIND1 header",
        ));
    }
    let event_count = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]) as usize;
    if event_count > limits.max_events {
        return Err(TraceError::Inconclusive(TraceInconclusive::EventLimit));
    }

    let body_end = HINDSIGHT_HEADER_BYTES
        .checked_add(
            event_count
                .checked_mul(16)
                .ok_or(TraceError::Encoding("FLNHIND1 event count overflow"))?,
        )
        .ok_or(TraceError::Encoding("FLNHIND1 body length overflow"))?;
    let expected_len = body_end
        .checked_add(HINDSIGHT_SEAL_BYTES)
        .ok_or(TraceError::Encoding("FLNHIND1 total length overflow"))?;
    if bytes.len() != expected_len {
        return Err(TraceError::Encoding(
            "FLNHIND1 bundle byte length does not match declared event count",
        ));
    }

    let expected_seal: [u8; 32] = bytes[body_end..expected_len]
        .try_into()
        .expect("exact 32-byte seal");
    let actual_seal = sha256(&bytes[..body_end]);
    if actual_seal != expected_seal {
        return Err(TraceError::HashMismatch {
            expected: expected_seal,
            actual: actual_seal,
        });
    }

    let mut events = Vec::with_capacity(event_count);
    let mut prev_tick = 0u64;
    for i in 0..event_count {
        let start = HINDSIGHT_HEADER_BYTES + i * 16;
        let raw: [u8; 16] = bytes[start..start + 16].try_into().expect("16-byte event");
        let ev = HindsightEvent::from_le_bytes(raw).ok_or(TraceError::Encoding(
            "unknown HindsightEventKind in FLNHIND1",
        ))?;
        if i > 0 && ev.tick < prev_tick {
            return Err(TraceError::Encoding(
                "non-monotonic logical tick order in FLNHIND1",
            ));
        }
        prev_tick = ev.tick;
        events.push(ev);
    }

    Ok(VerifiedHindsightBundle {
        version,
        fault_code,
        events,
        bundle_sha256: actual_seal,
    })
}

/// Deterministically replay a verified `FLNHIND1` coordinate stream to reproduce its exact fault
/// state hash. Pure function of `(fault_code, events)` — guaranteed bit-identical across runs.
pub fn replay_hindsight_bundle(bundle: &VerifiedHindsightBundle) -> HindsightReplayReport {
    let mut state = Vec::with_capacity(16 + bundle.events.len() * 16);
    state.extend_from_slice(b"FLN-HINDSIGHT-REPLAY-V1\0");
    state.extend_from_slice(&bundle.fault_code.to_le_bytes());
    state.extend_from_slice(&(bundle.events.len() as u64).to_le_bytes());
    for ev in &bundle.events {
        state.extend_from_slice(&ev.to_le_bytes());
    }
    let replay_fault_hash = sha256(&state);
    let first_tick = bundle.events.first().map_or(0, |e| e.tick);
    let last_tick = bundle.events.last().map_or(0, |e| e.tick);

    HindsightReplayReport {
        fault_code: bundle.fault_code,
        event_count: bundle.events.len(),
        first_tick,
        last_tick,
        replay_fault_hash,
        bundle_sha256: bundle.bundle_sha256,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::hindsight::{HindsightEventKind, HindsightRing};

    #[test]
    fn roundtrip_and_tamper_rejection() {
        let mut ring = HindsightRing::with_capacity(16);
        ring.record(HindsightEventKind::OccConflict, 0, 7);
        ring.record(HindsightEventKind::OccRetry, 0, 8);
        ring.record(HindsightEventKind::FaultInject, 1, 0xBEEF);
        let bundle = HindsightBundle {
            fault_code: 0xDEAD,
            events: ring.capture_on_fault(),
        };
        let bytes = encode_hindsight_bundle(&bundle, TraceLimits::default()).expect("encode");
        let verified = decode_hindsight_bundle(&bytes, TraceLimits::default()).expect("decode");
        assert_eq!(verified.events, bundle.events);
        assert_eq!(verified.fault_code, 0xDEAD);

        let r1 = replay_hindsight_bundle(&verified);
        let r2 = replay_hindsight_bundle(&verified);
        assert_eq!(r1.replay_fault_hash, r2.replay_fault_hash);

        // Tamper 1 payload bit -> MUST fail with HashMismatch!
        let mut bad = bytes.clone();
        bad[HINDSIGHT_HEADER_BYTES] ^= 0x01;
        assert!(matches!(
            decode_hindsight_bundle(&bad, TraceLimits::default()),
            Err(TraceError::HashMismatch { .. })
        ));

        // Unknown version -> MUST fail with UnsupportedVersion!
        let mut bad_ver = bytes;
        bad_ver[8] = 9;
        assert!(matches!(
            decode_hindsight_bundle(&bad_ver, TraceLimits::default()),
            Err(TraceError::UnsupportedVersion(9))
        ));
    }
}
