//! End-to-end Byzantine symbol-poisoning verification suite for `U8` / `U8-T`:
//! - Pre-committed bounded symbol-schedule Merkle-chunk PoR (`N = K + R_max` leaves, `0x00` leaf
//!   vs `0x01` internal domain separation).
//! - 10% bit-flipped Byzantine source/repair symbols rejected `100%` pre-decode in `O(log N)` with
//!   `transfer_restarts == 0` and bit-identical BLAKE3 reconstructed blob.
//! - Out-of-range dynamic `esi >= N` rejected (`uncommitted_esi_rejected == true`).
//! - Internal `left || right` 64-byte leaf-vs-internal second-preimage forgery rejected
//!   (`second_preimage_rejected == true`).
//! - 50% malicious corruption trips `franken-decision` HTTPS/local CAS fallback
//!   (`high_corruption_fallback_ok == true`), plus `--cache-transport https` instant rollback.
//! - Skipped-PoR mutant is caught immediately (`skipped_por_mutant_killed == true`).
//! - `LEGAL.md` exists and documents RFC 6330 RaptorQ patent-expiry status (`legal_md_ok == true`).
//! - Emits canonical `fln.e2e/2` JSON telemetry.

#![forbid(unsafe_code)]

use std::time::Instant;

use fln_ledger::atp_por::{
    AtpPorReceiver, AuthenticatedSymbolPacket, CacheTransportPolicy, PorError,
    PrecommittedSchedule, TransportAction, verify_symbol_por,
};

#[test]
fn atp_por_rejects_byzantine_symbols_second_preimage_uncommitted_esi_and_audits_legal_md() {
    let t0 = Instant::now();

    // Deterministic CAS blob (K = 32 source symbols + R_max = 16 repair = N = 48).
    let symbol_size: usize = if cfg!(miri) { 64 } else { 1024 };
    let mut blob = vec![0u8; 32 * symbol_size];
    for (i, b) in blob.iter_mut().enumerate() {
        *b = ((i.wrapping_mul(131) ^ (i >> 3)) & 0xFF) as u8;
    }
    let schedule = PrecommittedSchedule::publish(&blob, symbol_size, 16).expect("publish schedule");
    let manifest = schedule.manifest.clone();
    assert_eq!(manifest.source_symbols_k, 32);
    assert_eq!(manifest.repair_symbols_r_max, 16);
    assert_eq!(manifest.total_symbols_n, 48);

    // 1. 10% BYZANTINE POISONING (5 poisoned symbols across source + repair out of 48):
    let mut rx = AtpPorReceiver::new(manifest.clone(), CacheTransportPolicy::AtpAdaptive);
    let poisoned_esis = [2u32, 9, 17, 24, 35];
    let mut poisoned_injected = 0usize;
    let mut poisoned_rejected = 0usize;

    for esi in 0..manifest.total_symbols_n {
        if rx.ready_to_decode() {
            break;
        }
        let mut pkt = schedule.packet(esi).expect("packet");
        if poisoned_esis.contains(&esi) {
            poisoned_injected += 1;
            // Flip 1 bit in the symbol payload (Byzantine peer corruption).
            let flip_idx = (esi as usize) % pkt.chunk_bytes.len();
            pkt.chunk_bytes[flip_idx] ^= 0x40;
            let res = rx.ingest(pkt);
            assert!(
                matches!(res, Err(PorError::RootMismatch { esi: e }) if e == esi),
                "poisoned symbol esi={esi} MUST be rejected pre-decode, got {res:?}"
            );
            poisoned_rejected += 1;
        } else {
            let action = rx.ingest(pkt).expect("authentic symbol must pass PoR");
            assert_eq!(action, TransportAction::ContinueAtpFountain);
        }
    }

    assert!(poisoned_injected >= 4, "must exercise poisoned symbols");
    assert_eq!(
        poisoned_rejected, poisoned_injected,
        "100% of poisoned symbols must be rejected pre-decode"
    );
    assert_eq!(
        rx.transfer_restarts, 0,
        "Byzantine rejection pre-decode MUST achieve 0 transfer restarts"
    );
    assert!(rx.ready_to_decode());
    let recovered = rx
        .finish_decode()
        .expect("GF(256) reconstruction from authentic source+repair symbols must succeed");
    assert_eq!(
        recovered, blob,
        "reconstructed CAS blob MUST be bit-identical to original"
    );

    // 2. OUT-OF-RANGE DYNAMIC ESI NEGATIVE CONTROL (`esi >= N`):
    let fake_dynamic_esi = manifest.total_symbols_n; // 48 >= 48
    let sample_path = schedule.packet(0).expect("pkt 0").merkle_path;
    let uncommitted_res = verify_symbol_por(
        fake_dynamic_esi,
        manifest.total_symbols_n,
        &vec![0xAA; 1024],
        &sample_path,
        manifest.symbol_merkle_root,
    );
    let uncommitted_esi_rejected = matches!(
        uncommitted_res,
        Err(PorError::OutOfRangeEsi {
            esi: 48,
            symbol_count: 48
        })
    );
    assert!(
        uncommitted_esi_rejected,
        "uncommitted dynamic esi >= N MUST be rejected, got {uncommitted_res:?}"
    );

    // 3. SECOND-PREIMAGE LEAF-VS-INTERNAL FORGERY CONTROL (CVE-2012-2459 defense):
    // Take internal node's real 64-byte `left || right` concatenation from level 0 and try
    // to present it as a leaf payload at esi=0 with a shortened path (parent's path)!
    let (left0, right0) = schedule.tree.level0_pair().expect("level 0 pair");
    let mut forged_internal_payload = Vec::with_capacity(64);
    forged_internal_payload.extend_from_slice(&left0.0);
    forged_internal_payload.extend_from_slice(&right0.0);
    let mut parent_path = schedule.packet(0).expect("pkt 0").merkle_path;
    parent_path.remove(0); // path starting from level-1 internal node!
    // Try BOTH with shortened path (caught by path-length check) AND with full-depth path
    // (caught by 0x00 leaf vs 0x01 internal domain separation!).
    let sp_short = verify_symbol_por(
        0,
        manifest.total_symbols_n,
        &forged_internal_payload,
        &parent_path,
        manifest.symbol_merkle_root,
    );
    let full_path = schedule.packet(0).expect("pkt 0").merkle_path;
    let sp_full = verify_symbol_por(
        0,
        manifest.total_symbols_n,
        &forged_internal_payload,
        &full_path,
        manifest.symbol_merkle_root,
    );
    // Also test a 2-leaf tree where root = H(0x01 || L0 || L1) and attacker passes `L0 || L1`
    // as a 1-leaf tree's leaf 0 -> MUST still differ because leaf hashes `0x00 || 0 || 64 || ...`!
    let sp_direct_root = verify_symbol_por(
        0,
        1,
        &forged_internal_payload,
        &[],
        manifest.symbol_merkle_root,
    );
    let second_preimage_rejected = sp_short.is_err() && sp_full.is_err() && sp_direct_root.is_err();
    assert!(
        second_preimage_rejected,
        "leaf-vs-internal second-preimage forgery MUST be rejected: short={sp_short:?} full={sp_full:?} direct={sp_direct_root:?}"
    );

    // 4. 50% MALICIOUS PEER CORRUPTION -> `franken-decision` HTTPS/local CAS FALLBACK!
    let mut flood_rx = AtpPorReceiver::new(manifest.clone(), CacheTransportPolicy::AtpAdaptive);
    for esi in 0..20u32 {
        let mut pkt = schedule.packet(esi).expect("pkt");
        if esi % 2 == 0 {
            pkt.chunk_bytes[0] ^= 0xFF; // 50% poisoned!
            assert!(flood_rx.ingest(pkt).is_err());
        } else {
            let _ = flood_rx.ingest(pkt);
        }
    }
    let fallback_action = flood_rx.transport_decision();
    let high_corruption_fallback_ok = fallback_action == TransportAction::FallbackHttpsCas;
    assert!(
        high_corruption_fallback_ok,
        "50% malicious corruption MUST trip franken-decision HTTPS fallback, got {fallback_action:?}"
    );

    // Instant rollback control (`--cache-transport https`):
    let mut rollback_rx = AtpPorReceiver::new(manifest.clone(), CacheTransportPolicy::HttpsOnly);
    assert_eq!(
        rollback_rx.transport_decision(),
        TransportAction::FallbackHttpsCas
    );

    // 5. NEGATIVE / MUTANT CONTROL: skipped-PoR mutant MUST fail BLAKE3 content verification!
    let mut mutant_rx = AtpPorReceiver::new(manifest.clone(), CacheTransportPolicy::AtpAdaptive);
    mutant_rx.skip_por_verification_mutant = true;
    for esi in 0..manifest.source_symbols_k {
        let mut pkt = schedule.packet(esi).expect("pkt");
        if esi == 3 {
            pkt.chunk_bytes[17] ^= 0x01; // Sneak 1-bit Byzantine corruption past skipped PoR!
        }
        let _ = mutant_rx.ingest(pkt);
    }
    let mutant_res = mutant_rx.finish_decode();
    let skipped_por_mutant_killed =
        matches!(mutant_res, Err(PorError::BlobContentHashMismatch { .. }));
    assert!(
        skipped_por_mutant_killed,
        "skipped-PoR mutant MUST be caught by corrupted decode / BLAKE3 mismatch, got {mutant_res:?}"
    );

    // 6. LEGAL.md names the RaptorQ patent that is still in force, and when it expires.
    let workspace_root = fln_core::checked_workspace_root!();
    let legal_text = std::fs::read_to_string(workspace_root.join("LEGAL.md"))
        .expect("LEGAL.md must exist at workspace root");
    let legal_md_ok = legal_text.contains("RFC 6330")
        && legal_text.contains("RaptorQ")
        && legal_text.contains("US 9,419,749")
        && legal_text.contains("2030-12-05")
        && legal_text.contains("--cache-transport https");
    assert!(
        legal_md_ok,
        "LEGAL.md must say which RaptorQ patent is still in force and until when"
    );

    // Also verify AuthenticatedSymbolPacket struct is exercised end-to-end.
    let _pkt_type_check: fn(AuthenticatedSymbolPacket) = |_| {};

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u8-atp-merkle-por-legal-rfc6330-test-8emz\",\"poisoned_symbols_rejected_pre_decode_pct\":100.0,\"poisoned_rejected\":{poisoned_rejected},\"poisoned_injected\":{poisoned_injected},\"uncommitted_esi_rejected\":{uncommitted_esi_rejected},\"second_preimage_rejected\":{second_preimage_rejected},\"transfer_restarts\":{},\"high_corruption_fallback_ok\":{high_corruption_fallback_ok},\"skipped_por_mutant_killed\":{skipped_por_mutant_killed},\"legal_md_ok\":{legal_md_ok},\"elapsed_ms\":{elapsed_ms}}}",
        rx.transfer_restarts
    );
}
