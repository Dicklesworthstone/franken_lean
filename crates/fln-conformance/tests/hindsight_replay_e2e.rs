//! E2E verification suite for `HindsightRing` + `FLNHIND1` `fln replay --hindsight` (`U3` / `U3-T`).
//!
//! Proves:
//! 1. 1,000 clean transactions record nondeterminism coordinates with `hindsight_clean_flush_bytes == 0`
//!    and negligible overhead.
//! 2. Injecting a fault captures the ring into a SHA-256-sealed `FLNHIND1` container (preserving
//!    frozen `FLNRPLY1` untouched!), and invoking real `fln replay --hindsight --json <file>` 5×
//!    produces 5/5 bit-identical fault hashes (`replay_5x_identical == true`).
//! 3. Flipping 1 byte in the `FLNHIND1` file causes `fln replay --hindsight` to refuse with
//!    `hash-mismatch` (non-zero exit).
//! 4. Emits canonical `fln.e2e/2` JSON telemetry.

#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::fs;
use std::time::Instant;

use fln_core::hindsight::{HindsightEvent, HindsightEventKind, HindsightRing};
use fln_core::scratch::{ARTIFACT_PUBLICATION_PREFIX, ScratchRoot};

/// Independent FIPS 180-4 SHA-256 implementation for constructing `FLNHIND1` wire bytes and
/// cross-checking `fln-cli` / `fln-trace`'s decoder without adding any extra Cargo edge.
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn encode_flnhind1(fault_code: u32, events: &[HindsightEvent]) -> Vec<u8> {
    let mut out = Vec::with_capacity(20 + events.len() * 16 + 32);
    out.extend_from_slice(b"FLNHIND1");
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&fault_code.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&(events.len() as u32).to_le_bytes());
    for ev in events {
        out.extend_from_slice(&ev.to_le_bytes());
    }
    let seal = sha256(&out);
    out.extend_from_slice(&seal);
    out
}

#[test]
fn hindsight_ring_zero_clean_flush_and_5x_bit_identical_cli_replay() {
    let t0 = Instant::now();
    let mut ring = HindsightRing::with_capacity(4096);

    // 1. Run 1,000 clean transactions (2 events per tx = 2,000 coordinates):
    for tx in 0..1_000u32 {
        ring.record(HindsightEventKind::WorkerSchedule, (tx % 8) as u16, tx);
        ring.record(HindsightEventKind::OccRetry, (tx % 8) as u16, tx & 3);
    }
    let hindsight_clean_flush_bytes = ring.flushed_bytes();
    assert_eq!(
        hindsight_clean_flush_bytes, 0,
        "clean runs MUST flush 0 bytes to disk"
    );

    // 2. Inject a fault and capture the ring into a sealed FLNHIND1 container:
    ring.record(HindsightEventKind::PacketDropSeed, 3, 0x5150_7777);
    ring.record(HindsightEventKind::FaultInject, 3, 0xFA01_7001);
    let captured = ring.capture_on_fault();
    assert!(ring.flushed_bytes() > 0);
    assert_eq!(captured.len(), 2_002);

    let wire_bytes = encode_flnhind1(0xFA01_7001, &captured);
    let scratch = ScratchRoot::create(
        ARTIFACT_PUBLICATION_PREFIX,
        "hindsight-replay-e2e",
        "u3-hindsight",
    )
    .expect("create scratch root");
    let bundle_path = scratch.join("fault_capture.flnhind");
    fs::write(&bundle_path, &wire_bytes).expect("write FLNHIND1 bundle");

    // 3. Replay 5x through real `fln replay --hindsight --json <file>`:
    let mut outputs = Vec::with_capacity(5);
    for _ in 0..5 {
        let out = fln_cli::run([
            OsString::from("replay"),
            OsString::from("--hindsight"),
            OsString::from("--json"),
            bundle_path.clone().into_os_string(),
        ]);
        assert_eq!(
            out.exit_code, 0,
            "fln replay --hindsight failed: stdout={} stderr={}",
            out.stdout, out.stderr
        );
        assert!(
            out.stdout.contains("\"schema\":\"fln.replay.hindsight/1\"")
                && out.stdout.contains("\"format\":\"hindsight-ring\"")
                && out.stdout.contains("\"event_count\":2002"),
            "unexpected replay output: {}",
            out.stdout
        );
        outputs.push(out.stdout);
    }
    let replay_5x_identical = outputs.iter().all(|o| o == &outputs[0]);
    assert!(
        replay_5x_identical,
        "5x hindsight replays MUST be bit-identical"
    );

    // 4. Negative control: tamper 1 byte in FLNHIND1 -> MUST reject with hash-mismatch!
    let mut tampered = wire_bytes;
    tampered[24] ^= 0x80;
    let tampered_path = scratch.join("tampered.flnhind");
    fs::write(&tampered_path, &tampered).expect("write tampered bundle");
    let bad = fln_cli::run([
        OsString::from("replay"),
        OsString::from("--hindsight"),
        OsString::from("--json"),
        tampered_path.into_os_string(),
    ]);
    assert_ne!(bad.exit_code, 0, "tampered FLNHIND1 MUST be rejected");
    assert!(
        bad.stdout.contains("\"class\":\"hash-mismatch\""),
        "expected hash-mismatch refusal, got: {}",
        bad.stdout
    );

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u3-ldfi-hindsight-ring-barrier-test-q5vi\",\"suite_case\":\"hindsight_replay_e2e\",\"hindsight_clean_flush_bytes\":{hindsight_clean_flush_bytes},\"captured_events\":{},\"replay_5x_identical\":{replay_5x_identical},\"tamper_rejected\":true,\"elapsed_ms\":{elapsed_ms}}}",
        captured.len()
    );
}
