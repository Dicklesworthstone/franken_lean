//! Named acceptance suite `checkpoint_consistency_property` (bead `franken_lean-nix9`).
//!
//! Exhaustively tests RFC 6962 / RFC 9162 inclusion and consistency proofs
//! across all tree sizes 0..=33 and all pairs (old_size, new_size), tamper
//! resistance, leaf/node domain separation, and {1, 8, 32}-thread determinism.

#![forbid(unsafe_code)]

use std::thread;

use fln_hash::domain::Digest;
use fln_hash::transparency::{
    ConsistencyProofV1, InclusionProofV1, MerkleProofError, compute_merkle_root, empty_tree_root,
    generate_consistency_proof, generate_inclusion_proof, tlog_leaf_hash, tlog_node_hash,
    verify_consistency_proof, verify_inclusion_proof,
};

fn make_leaves(count: usize) -> Vec<Digest> {
    (0..count)
        .map(|i| tlog_leaf_hash(format!("receipt-root-entry-{i:04}").as_bytes()))
        .collect()
}

#[test]
fn domain_separation_prevents_leaf_node_and_empty_collisions() {
    let empty = empty_tree_root();
    let empty_leaf = tlog_leaf_hash(&[]);
    assert_ne!(empty, empty_leaf);

    let a = tlog_leaf_hash(b"left");
    let b = tlog_leaf_hash(b"right");
    let node = tlog_node_hash(a, b);
    let mut concat = Vec::with_capacity(64);
    concat.extend_from_slice(&a.0);
    concat.extend_from_slice(&b.0);
    // Second-preimage resistance: hashing raw 64-byte concatenation as a leaf
    // MUST differ from hashing the two children as an interior node!
    assert_ne!(tlog_leaf_hash(&concat), node);
}

#[test]
fn exhaustive_inclusion_proofs_succeed_and_catch_every_tamper_across_sizes_1_to_33() {
    let all_leaves = make_leaves(33);
    for size in 1u64..=33 {
        let prefix = &all_leaves[..size as usize];
        let root = compute_merkle_root(prefix);
        for idx in 0..size {
            let proof =
                generate_inclusion_proof(prefix, idx, size).expect("generate inclusion proof");
            assert_eq!(
                verify_inclusion_proof(prefix[idx as usize], &proof, root),
                Ok(())
            );

            // Tampering leaf hash fails cleanly.
            let mut bad_leaf = prefix[idx as usize];
            bad_leaf.0[0] ^= 0x01;
            assert_eq!(
                verify_inclusion_proof(bad_leaf, &proof, root),
                Err(MerkleProofError::RootMismatch)
            );

            // Tampering expected root fails cleanly.
            let mut bad_root = root;
            bad_root.0[31] ^= 0x80;
            assert_eq!(
                verify_inclusion_proof(prefix[idx as usize], &proof, bad_root),
                Err(MerkleProofError::RootMismatch)
            );

            // Tampering any sibling hash fails cleanly.
            for step in 0..proof.audit_path.len() {
                let mut tampered = proof.clone();
                tampered.audit_path[step].0[step % 32] ^= 0x40;
                assert_eq!(
                    verify_inclusion_proof(prefix[idx as usize], &tampered, root),
                    Err(MerkleProofError::RootMismatch)
                );
            }

            // Truncating or extending proof fails cleanly.
            if !proof.audit_path.is_empty() {
                let mut shorter = proof.clone();
                shorter.audit_path.pop();
                assert_eq!(
                    verify_inclusion_proof(prefix[idx as usize], &shorter, root),
                    Err(MerkleProofError::ProofTooShort)
                );
            }
            let mut longer = proof.clone();
            longer.audit_path.push(Digest([0x11; 32]));
            assert!(matches!(
                verify_inclusion_proof(prefix[idx as usize], &longer, root),
                Err(MerkleProofError::ProofTooLong { .. })
            ));
        }
    }

    // Boundary refusals.
    let bad_zero = InclusionProofV1 {
        leaf_index: 0,
        tree_size: 0,
        audit_path: Vec::new(),
    };
    assert_eq!(
        verify_inclusion_proof(all_leaves[0], &bad_zero, empty_tree_root()),
        Err(MerkleProofError::InvalidTreeSize)
    );
    let oob = InclusionProofV1 {
        leaf_index: 5,
        tree_size: 5,
        audit_path: Vec::new(),
    };
    assert_eq!(
        verify_inclusion_proof(all_leaves[0], &oob, empty_tree_root()),
        Err(MerkleProofError::LeafIndexOutOfRange {
            leaf_index: 5,
            tree_size: 5,
        })
    );
}

#[test]
fn exhaustive_consistency_proofs_succeed_and_catch_every_tamper_across_all_pairs_0_to_33() {
    let all_leaves = make_leaves(33);
    let roots: Vec<Digest> = (0..=33)
        .map(|n| compute_merkle_root(&all_leaves[..n]))
        .collect();

    for old_size in 0u64..=33 {
        for new_size in old_size..=33 {
            let proof = generate_consistency_proof(&all_leaves, old_size, new_size)
                .expect("generate consistency proof");
            assert_eq!(
                verify_consistency_proof(
                    roots[old_size as usize],
                    roots[new_size as usize],
                    &proof
                ),
                Ok(()),
                "consistency proof failed for ({old_size}, {new_size})"
            );

            // Mutating old_root or new_root MUST fail (except old_size==0 where new_root is unconstrained for new_size>0).
            if old_size > 0 {
                let mut bad_old = roots[old_size as usize];
                bad_old.0[0] ^= 0x01;
                assert_eq!(
                    verify_consistency_proof(bad_old, roots[new_size as usize], &proof),
                    Err(MerkleProofError::RootMismatch),
                    "tampered old_root escaped for ({old_size}, {new_size})"
                );
            }
            if old_size > 0 || new_size == 0 {
                let mut bad_new = roots[new_size as usize];
                bad_new.0[15] ^= 0x01;
                assert_eq!(
                    verify_consistency_proof(roots[old_size as usize], bad_new, &proof),
                    Err(MerkleProofError::RootMismatch),
                    "tampered new_root escaped for ({old_size}, {new_size})"
                );
            }

            // Flipping any proof hash MUST fail.
            for step in 0..proof.proof_hashes.len() {
                let mut tampered = proof.clone();
                tampered.proof_hashes[step].0[step % 32] ^= 0x20;
                assert_eq!(
                    verify_consistency_proof(
                        roots[old_size as usize],
                        roots[new_size as usize],
                        &tampered
                    ),
                    Err(MerkleProofError::RootMismatch),
                    "tampered proof hash {step} escaped for ({old_size}, {new_size})"
                );
            }
        }
    }

    // Reversed size order fails cleanly.
    let reversed = ConsistencyProofV1 {
        old_size: 5,
        new_size: 3,
        proof_hashes: Vec::new(),
    };
    assert_eq!(
        verify_consistency_proof(roots[5], roots[3], &reversed),
        Err(MerkleProofError::InvalidTreeSize)
    );
}

#[test]
fn parallel_inclusion_and_consistency_verification_across_1_8_32_threads_is_identical() {
    let leaves = make_leaves(29);
    let root_13 = compute_merkle_root(&leaves[..13]);
    let root_29 = compute_merkle_root(&leaves);
    let inc = generate_inclusion_proof(&leaves, 11, 29).unwrap();
    let cons = generate_consistency_proof(&leaves, 13, 29).unwrap();

    for threads in [1usize, 8, 32] {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let l11 = leaves[11];
            let inc_c = inc.clone();
            let cons_c = cons.clone();
            handles.push(thread::spawn(move || {
                verify_inclusion_proof(l11, &inc_c, root_29)?;
                verify_consistency_proof(root_13, root_29, &cons_c)
            }));
        }
        for h in handles {
            assert_eq!(h.join().unwrap(), Ok(()));
        }
    }
}
