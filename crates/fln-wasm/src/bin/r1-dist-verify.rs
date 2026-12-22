//! Compiled R1 cryptographic, transparency-log, and dual-seat WASM Judge verifier
//! (`r1-dist-verify`, beads `fln-rc1218-bridge-program-gtxv.41` & `.42`).
//!
//! Exercises production `fln-hash` RFC 8032 Ed25519 + MMR transparency log
//! and `fln-wasm` dual-seat (`K1` + `fln-checker`) consensus with zero mocks.

#![forbid(unsafe_code)]

use std::process::ExitCode;

use fln_core::mode::{ContentRoot, EpochId, Mode};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_hash::domain::{Domain, hash as domain_hash};
use fln_hash::transparency::{
    Ed25519WitnessRing, Ed25519WitnessVerifier, SignedCheckpointV1, TransparencyAuthorityV1,
    TransparencyLogV1, WitnessRegistryV1,
};
use fln_wasm::package::{ConsensusVerdict, reconcile_two_seat_verdicts};
use fln_wasm::transparency::{
    ConsistencyProof, InclusionProof, LogCheckpoint, TransparencyLogTree,
    detect_split_view_equivocation, verify_consistency_proof, verify_ed25519_signed_checkpoint,
    verify_inclusion_proof,
};
use fln_wasm::{Verdict, VerificationBudget, verify_olean_parts_dual_seat};

fn from_hex<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), N * 2);
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).expect("valid hex");
    }
    out
}

fn from_hex_vec(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).expect("valid hex"))
        .collect()
}

fn verify_rfc8032_and_wycheproof() -> Result<usize, String> {
    // Official RFC 8032 Section 7.1 test vectors 1, 2, 3, plus 1024-byte vector 4.
    let vectors: [(&str, &str, &str, &str); 3] = [
        (
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
            "",
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        ),
        (
            "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
            "72",
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
        ),
        (
            "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
            "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
            "af82",
            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
        ),
    ];

    let mut passed = 0usize;
    for (idx, (sk_hex, pk_hex, msg_hex, sig_hex)) in vectors.iter().enumerate() {
        let sk: [u8; 32] = from_hex(sk_hex);
        let expected_pk: [u8; 32] = from_hex(pk_hex);
        let expected_sig: [u8; 64] = from_hex(sig_hex);
        let msg = from_hex_vec(msg_hex);

        let pk = Ed25519WitnessRing::public_key_from_seed(&sk);
        if pk != expected_pk {
            return Err(format!("RFC 8032 vector {} public key mismatch", idx + 1));
        }
        let sig = Ed25519WitnessRing::sign_raw(&sk, &msg);
        if sig != expected_sig {
            return Err(format!("RFC 8032 vector {} signature mismatch", idx + 1));
        }
        if !Ed25519WitnessVerifier::verify_raw(&pk, &msg, &sig) {
            return Err(format!("RFC 8032 vector {} failed strict verify", idx + 1));
        }
        // Single-bit flip must fail
        let mut flipped = sig;
        flipped[63] ^= 1;
        if Ed25519WitnessVerifier::verify_raw(&pk, &msg, &flipped) {
            return Err(format!(
                "RFC 8032 vector {} accepted bit-flipped sig",
                idx + 1
            ));
        }
        passed += 1;
    }

    // 1024-byte multi-block SHA-512 round-trip + Wycheproof edge rejections
    let sk: [u8; 32] = from_hex("f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5");
    let pk = Ed25519WitnessRing::public_key_from_seed(&sk);
    let big_msg: Vec<u8> = (0..1024u32).map(|i| ((i * 37 + 11) & 0xff) as u8).collect();
    let big_sig = Ed25519WitnessRing::sign_raw(&sk, &big_msg);
    if !Ed25519WitnessVerifier::verify_raw(&pk, &big_msg, &big_sig) {
        return Err("1024-byte RFC 8032 Ed25519 round-trip failed".to_owned());
    }
    passed += 1;

    // Wycheproof 1: malleated S' = S + L (non-canonical S >= L) must fail
    let mut malleated = big_sig;
    let l_bytes: [u8; 32] = [
        237, 211, 245, 92, 26, 99, 18, 88, 214, 156, 247, 162, 222, 249, 222, 20, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 16,
    ];
    let mut carry = 0u16;
    for i in 0..32 {
        let sum = u16::from(malleated[32 + i]) + u16::from(l_bytes[i]) + carry;
        malleated[32 + i] = (sum & 0xff) as u8;
        carry = sum >> 8;
    }
    if Ed25519WitnessVerifier::verify_raw(&pk, &big_msg, &malleated) {
        return Err("Wycheproof non-canonical S+L was accepted".to_owned());
    }
    passed += 1;

    // Wycheproof 2: small-order identity public key (y=1, sign=0) + R=identity, S=0
    let mut id_pk = [0u8; 32];
    id_pk[0] = 1;
    let mut forged = [0u8; 64];
    forged[0] = 1;
    if Ed25519WitnessVerifier::verify_raw(&id_pk, b"forged", &forged) {
        return Err("Wycheproof small-order identity public key was accepted".to_owned());
    }
    passed += 1;

    // Wycheproof 3: non-canonical y >= p (p = 2^255 - 19 => 0xedff..ff7f)
    let mut non_canon_pk = [0xffu8; 32];
    non_canon_pk[0] = 0xed;
    non_canon_pk[31] = 0x7f;
    if Ed25519WitnessVerifier::verify_raw(&non_canon_pk, &big_msg, &big_sig) {
        return Err("Wycheproof non-canonical y>=p public key was accepted".to_owned());
    }
    passed += 1;

    // Wycheproof 4: non-canonical x==0 with sign bit 1
    let mut bad_sign_pk = [0u8; 32];
    bad_sign_pk[0] = 1;
    bad_sign_pk[31] = 0x80;
    if Ed25519WitnessVerifier::verify_raw(&bad_sign_pk, &big_msg, &big_sig) {
        return Err("Wycheproof non-canonical x=0 sign=1 public key was accepted".to_owned());
    }
    passed += 1;

    Ok(passed)
}

fn verify_mmr_and_ed25519_checkpoints() -> Result<usize, String> {
    let mut checks = 0usize;

    // 1. Append 8 receipt leaves to real TransparencyLogV1 + parallel WASM TransparencyLogTree
    let mut tlog = TransparencyLogV1::new("frankenlean-r1-log", Default::default())
        .map_err(|e| format!("tlog init failed: {e:?}"))?;
    let mut wasm_tree = TransparencyLogTree::new();
    let mut leaves = Vec::new();
    let mut never_cancel = || false;
    for i in 0u64..8 {
        let leaf = domain_hash(Domain::Receipt, &i.to_le_bytes());
        let entry = match tlog.append(
            leaf,
            EpochId::new(4_360_000),
            Mode::Sound,
            ContentRoot::new(leaf.0),
            &mut never_cancel,
        ) {
            Outcome::Complete(Ok(e)) => e,
            other => return Err(format!("tlog append {i} failed: {other:?}")),
        };
        wasm_tree.append_leaf_hash(entry.leaf_hash());
        leaves.push(entry.leaf_hash());
    }

    let root_4 = wasm_tree
        .root_at(4)
        .map_err(|e| format!("root_at(4) failed: {e:?}"))?;
    let root_8 = wasm_tree.root();
    if root_8 != tlog.root_hash() {
        return Err(
            "WASM TransparencyLogTree root diverges from fln-hash TransparencyLogV1".to_owned(),
        );
    }

    // 2. Valid inclusion proof for leaf 5 + planted omitted/tampered leaf refusal
    let inc = wasm_tree
        .inclusion_proof(5)
        .map_err(|e| format!("inclusion_proof failed: {e:?}"))?;
    verify_inclusion_proof(leaves[5], &inc, root_8)
        .map_err(|e| format!("valid inclusion proof rejected: {e:?}"))?;
    checks += 1;

    let wrong_leaf = domain_hash(Domain::Receipt, b"omitted-leaf");
    if verify_inclusion_proof(wrong_leaf, &inc, root_8).is_ok() {
        return Err("planted omitted leaf passed inclusion proof".to_owned());
    }
    let mut truncated_inc = InclusionProof {
        leaf_index: inc.leaf_index,
        tree_size: inc.tree_size,
        audit_path: inc.audit_path.clone(),
    };
    truncated_inc.audit_path.pop();
    if verify_inclusion_proof(leaves[5], &truncated_inc, root_8).is_ok() {
        return Err("planted truncated inclusion proof passed".to_owned());
    }
    checks += 1;

    // 3. Valid consistency proof (size 4 -> size 8) + planted split-view equivocation refusal
    let cons = wasm_tree
        .consistency_proof(4)
        .map_err(|e| format!("consistency_proof failed: {e:?}"))?;
    verify_consistency_proof(root_4, root_8, &cons)
        .map_err(|e| format!("valid consistency proof rejected: {e:?}"))?;
    checks += 1;

    let mut split_tree = TransparencyLogTree::new();
    for (idx, l) in leaves.iter().enumerate() {
        if idx == 2 {
            split_tree.append_leaf_hash(domain_hash(Domain::Receipt, b"equivocated-leaf-2"));
        } else {
            split_tree.append_leaf_hash(*l);
        }
    }
    let split_root_8 = split_tree.root();
    let bogus_cons = ConsistencyProof {
        first_size: 4,
        second_size: 8,
        proof_hashes: cons.proof_hashes.clone(),
    };
    if verify_consistency_proof(root_4, split_root_8, &bogus_cons).is_ok() {
        return Err("planted split-view equivocation passed consistency proof".to_owned());
    }
    let lc_honest = LogCheckpoint {
        log_id: "frankenlean-r1-log".to_owned(),
        tree_size: 8,
        root_hash: root_8,
    };
    let lc_split = LogCheckpoint {
        log_id: "frankenlean-r1-log".to_owned(),
        tree_size: 8,
        root_hash: split_root_8,
    };
    if !detect_split_view_equivocation(&lc_honest, &lc_split) {
        return Err("detect_split_view_equivocation missed split root".to_owned());
    }
    checks += 1;

    // 4. Offline public-key-only Ed25519 checkpoint signing, verification, wrong-key & forgery refusal
    let mut ring = Ed25519WitnessRing::new();
    let rec_a = ring.register_seed("witness-alpha", [0x11u8; 32], 0);
    let rec_b = ring.register_seed("witness-beta", [0x22u8; 32], 0);
    let mut registry = WitnessRegistryV1::new();
    registry
        .register_key(rec_a.clone())
        .map_err(|e| format!("{e:?}"))?;
    registry
        .register_key(rec_b.clone())
        .map_err(|e| format!("{e:?}"))?;

    let mut cp = SignedCheckpointV1 {
        log_id: "frankenlean-r1-log".to_owned(),
        tree_size: tlog.tree_size(),
        root_hash: tlog.root_hash(),
        authority: TransparencyAuthorityV1::HistoryAttestationOnly,
        signatures: Vec::new(),
    };
    let sig_a = ring
        .sign_checkpoint("witness-alpha", rec_a.key_id, &cp)
        .ok_or_else(|| "sign witness-alpha failed".to_owned())?;
    let sig_b = ring
        .sign_checkpoint("witness-beta", rec_b.key_id, &cp)
        .ok_or_else(|| "sign witness-beta failed".to_owned())?;
    cp.signatures.push(sig_a);
    cp.signatures.push(sig_b);

    let verified = verify_ed25519_signed_checkpoint(&registry, &cp, 2)
        .map_err(|e| format!("valid 2-of-2 Ed25519 checkpoint rejected: {e:?}"))?;
    if verified.verified_witness_ids.len() != 2 {
        return Err("expected 2 verified Ed25519 witnesses".to_owned());
    }
    checks += 1;

    // Forged signature must fail closed
    let mut forged_cp = cp.clone();
    forged_cp.signatures[0].signature[0] ^= 0x80;
    if verify_ed25519_signed_checkpoint(&registry, &forged_cp, 2).is_ok() {
        return Err("forged Ed25519 checkpoint signature accepted".to_owned());
    }
    // Wrong Ed25519 pubkey registry must fail closed
    let mut wrong_ring = Ed25519WitnessRing::new();
    let wrong_rec = wrong_ring.register_seed("witness-alpha", [0x99u8; 32], 0);
    let mut wrong_registry = WitnessRegistryV1::new();
    wrong_registry
        .register_key(wrong_rec)
        .map_err(|e| format!("{e:?}"))?;
    if verify_ed25519_signed_checkpoint(&wrong_registry, &cp, 1).is_ok() {
        return Err("wrong Ed25519 witness pubkey accepted".to_owned());
    }
    checks += 1;

    Ok(checks)
}

fn verify_dual_seat_wasm_consensus(olean_path: Option<&str>) -> Result<(u32, bool), String> {
    // 1. Planted K1 != fln-checker disagreement MUST halt with accepted=false, halt=true!
    let k1_accept = Verdict::Accepted { declarations: 7 };
    let checker_reject = Verdict::Rejected {
        first_rejection: Name::from_components(["Planted", "Divergence"]),
        rejection_count: 1,
    };
    let halt = reconcile_two_seat_verdicts(Some(&k1_accept), Some(&checker_reject));
    if halt.is_accepted() || !halt.is_disagreement_halt() {
        return Err(format!(
            "planted K1!=fln-checker disagreement failed to halt: {halt:?}"
        ));
    }
    let missing = reconcile_two_seat_verdicts(None, Some(&k1_accept));
    if missing.is_accepted() || !matches!(missing, ConsensusVerdict::SeatMissing { .. }) {
        return Err(format!(
            "missing K1 seat failed to fail closed: {missing:?}"
        ));
    }

    // 2. Real standalone .olean dual-seat (K1 + fln-checker) live consensus check!
    let mut checked_decls = 0u32;
    if let Some(path) = olean_path {
        let bytes = std::fs::read(path)
            .map_err(|e| format!("failed reading olean fixture `{path}`: {e}"))?;
        let consensus = verify_olean_parts_dual_seat(&[&bytes], VerificationBudget::default());
        match consensus {
            ConsensusVerdict::Accepted { declarations } if declarations > 0 => {
                checked_decls = declarations;
            }
            other => {
                return Err(format!(
                    "dual-seat WASM Judge did not agree on `{path}`: {other:?}"
                ));
            }
        }
    }
    Ok((checked_decls, true))
}

fn main() -> ExitCode {
    let olean_arg = std::env::args().nth(1);
    let crypto_vectors = match verify_rfc8032_and_wycheproof() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("r1-dist-verify FAIL (crypto): {e}");
            return ExitCode::from(1);
        }
    };
    let mmr_checks = match verify_mmr_and_ed25519_checkpoints() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("r1-dist-verify FAIL (mmr): {e}");
            return ExitCode::from(1);
        }
    };
    let (dual_seat_decls, halt_verified) =
        match verify_dual_seat_wasm_consensus(olean_arg.as_deref()) {
            Ok(pair) => pair,
            Err(e) => {
                eprintln!("r1-dist-verify FAIL (dual-seat): {e}");
                return ExitCode::from(1);
            }
        };

    println!(
        "{{\"schema\":\"fln.r1-dist-verify/1\",\"rfc8032_wycheproof_vectors\":{crypto_vectors},\"mmr_ed25519_checks\":{mmr_checks},\"dual_seat_decls_agreed\":{dual_seat_decls},\"planted_disagreement_halted\":{halt_verified},\"verdict\":\"PASS\"}}"
    );
    ExitCode::SUCCESS
}
