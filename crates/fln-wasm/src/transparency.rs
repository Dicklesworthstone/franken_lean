//! Offline RFC 6962 / RFC 9162 transparency-log Merkle inclusion, consistency,
//! and receipt-attestation verification for the WASM Judge (plan §16.4b, OQ-12).
//!
//! Every digest uses `fln-hash`'s registered domain-separation tags
//! ([`Domain::TransparencyLeaf`], [`Domain::TransparencyNode`], and
//! [`Domain::Receipt`]) and constant-time 32-byte digest comparison.
//!
//! Transparency verification is deliberately independent from local kernel
//! checking: a valid transparency inclusion proof never replaces local
//! verification, and a locally accepted capsule with a forged or mismatched
//! receipt attestation fails transparency verification cleanly.

use std::fmt;

use fln_core::mode::EpochId;
use fln_hash::domain::{Digest, Domain, DomainHasher, hash as hash_domain};

use crate::{PIN_COMMIT, PIN_TAG, PINNED_EPOCH, ct_eq_32, hex_bytes, push_json_str};

/// Canonical schema of the machine-readable transparency verification report.
pub const SCHEMA_WASM_JUDGE_TRANSPARENCY: &str = "fln.wasm-judge-transparency/1";

/// Canonical receipt domain framing tag folded into [`ReceiptClaim::digest`].
pub const SCHEMA_TRANSPARENCY_RECEIPT: &str = "fln.transparency-receipt/1";

/// Maximum Merkle proof depth for a 64-bit tree size.
pub const MAX_MERKLE_PROOF_DEPTH: usize = 64;

/// Domain-separated digest of an empty transparency log (size 0).
///
/// Uses `Domain::TransparencyNode` over 0 bytes, which is domain-separated from
/// all leaves (`Domain::TransparencyLeaf`) and length-separated from all
/// internal nodes (which always hash exactly 64 bytes: `left || right`).
pub fn empty_tree_root() -> Digest {
    hash_domain(Domain::TransparencyNode, &[])
}

/// Hash a raw transparency-log leaf entry under [`Domain::TransparencyLeaf`].
pub fn tlog_leaf_hash(entry_bytes: &[u8]) -> Digest {
    hash_domain(Domain::TransparencyLeaf, entry_bytes)
}

/// Hash two Merkle children under [`Domain::TransparencyNode`].
pub fn tlog_node_hash(left: Digest, right: Digest) -> Digest {
    let mut hasher = DomainHasher::new(Domain::TransparencyNode);
    hasher.update(&left.0);
    hasher.update(&right.0);
    hasher.finalize()
}

/// Capsule-to-receipt binding hashed under [`Domain::Receipt`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptClaim {
    /// Epoch bound into the sealed capsule.
    pub epoch: EpochId,
    /// Reference pin tag (e.g. `v4.32.0`).
    pub pin_tag: String,
    /// Reference pin commit hash.
    pub pin_commit: String,
    /// Digest of the capsule's semantic receipt object (`CartridgeObjectIdV1`).
    pub capsule_receipt_id: Digest,
    /// Capsule base logical root.
    pub base_root: Digest,
    /// Capsule result logical root.
    pub result_root: Digest,
    /// Total verified declaration count claimed by the receipt.
    pub declaration_count: u32,
}

impl ReceiptClaim {
    /// Construct a pinned-epoch receipt claim bound to [`PINNED_EPOCH`],
    /// [`PIN_TAG`], and [`PIN_COMMIT`].
    pub fn pinned(
        capsule_receipt_id: Digest,
        base_root: Digest,
        result_root: Digest,
        declaration_count: u32,
    ) -> Self {
        Self {
            epoch: PINNED_EPOCH,
            pin_tag: PIN_TAG.to_owned(),
            pin_commit: PIN_COMMIT.to_owned(),
            capsule_receipt_id,
            base_root,
            result_root,
            declaration_count,
        }
    }

    /// Compute the canonical domain-separated receipt digest (`Domain::Receipt`).
    ///
    /// Every variable-length string is prefixed by its 64-bit little-endian
    /// byte length so distinct claims cannot collide by concatenation across
    /// 32-bit (`wasm32`) and 64-bit hosts.
    pub fn digest(&self) -> Digest {
        let mut hasher = DomainHasher::new(Domain::Receipt);
        update_len_prefixed(&mut hasher, SCHEMA_TRANSPARENCY_RECEIPT.as_bytes());
        hasher.update(&self.epoch.get().to_le_bytes());
        update_len_prefixed(&mut hasher, self.pin_tag.as_bytes());
        update_len_prefixed(&mut hasher, self.pin_commit.as_bytes());
        hasher.update(&self.capsule_receipt_id.0);
        hasher.update(&self.base_root.0);
        hasher.update(&self.result_root.0);
        hasher.update(&self.declaration_count.to_le_bytes());
        hasher.finalize()
    }

    /// Compute the transparency-log leaf hash committing to this receipt claim.
    pub fn leaf_hash(&self) -> Digest {
        tlog_leaf_hash(&self.digest().0)
    }
}

fn update_len_prefixed(hasher: &mut DomainHasher, bytes: &[u8]) {
    let len = bytes.len() as u64;
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

/// Signed/pinned checkpoint root of an append-only transparency log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogCheckpoint {
    /// Human/machine identifier of the transparency log origin.
    pub log_id: String,
    /// Number of entries committed in this checkpoint.
    pub tree_size: u64,
    /// Merkle tree head (`MTH`) over the first `tree_size` leaves.
    pub root_hash: Digest,
}

/// RFC 6962 / RFC 9162 Merkle inclusion proof for a single leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InclusionProof {
    /// Zero-based leaf index in the log (`0 <= leaf_index < tree_size`).
    pub leaf_index: u64,
    /// Tree size at the checkpoint against which this proof was generated.
    pub tree_size: u64,
    /// Audit path sibling hashes from leaf toward root.
    pub audit_path: Vec<Digest>,
}

/// RFC 6962 / RFC 9162 Merkle consistency proof proving that `second_size` is
/// an append-only extension of `first_size`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsistencyProof {
    /// Older checkpoint tree size (`0 < first_size <= second_size`).
    pub first_size: u64,
    /// Newer checkpoint tree size.
    pub second_size: u64,
    /// Consistency proof node hashes.
    pub proof_hashes: Vec<Digest>,
}

/// Complete offline receipt attestation bundle verified independently of
/// local kernel checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptAttestation {
    /// Claimed capsule-to-receipt binding.
    pub claim: ReceiptClaim,
    /// Current transparency-log checkpoint committing to `claim`.
    pub checkpoint: LogCheckpoint,
    /// Inclusion proof tying `claim.leaf_hash()` to `checkpoint.root_hash`.
    pub inclusion: InclusionProof,
    /// Optional previous checkpoint + append-only consistency proof proving the
    /// log did not rewrite history since the verifier's last pinned checkpoint.
    pub prior_consistency: Option<(LogCheckpoint, ConsistencyProof)>,
}

/// Errors produced by offline transparency-log verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransparencyError {
    /// Tree size was zero or invalid for the requested proof.
    EmptyTree,
    /// Leaf index was out of bounds for `tree_size`.
    LeafIndexOutOfRange { leaf_index: u64, tree_size: u64 },
    /// Consistency sizes violated `0 < first_size <= second_size`.
    InvalidConsistencySizes { first_size: u64, second_size: u64 },
    /// Proof exceeded [`MAX_MERKLE_PROOF_DEPTH`].
    ProofDepthExceeded { len: usize, max: usize },
    /// Proof ended before reaching the root.
    ProofTooShort,
    /// Proof carried extra unused hashes after reaching the root.
    ProofTooLong,
    /// Computed Merkle root did not match the expected checkpoint root.
    RootMismatch { expected: Digest, observed: Digest },
    /// Consistency proof failed to reproduce the prior checkpoint root.
    PriorRootMismatch { expected: Digest, observed: Digest },
    /// Consistency proof failed to reproduce the newer checkpoint root.
    NewerRootMismatch { expected: Digest, observed: Digest },
    /// Inclusion proof tree size did not match checkpoint tree size.
    CheckpointSizeMismatch {
        checkpoint_size: u64,
        proof_size: u64,
    },
    /// Prior and current checkpoints came from different log origins.
    LogOriginMismatch { prior: String, current: String },
    /// Checkpoint carried an empty or whitespace-only log origin identifier.
    EmptyLogOrigin,
    /// Receipt claim did not match the locally verified capsule binding.
    CapsuleBindingMismatch { field: &'static str },
    /// Receipt claim pin/epoch did not match the Judge's pinned toolchain.
    PinMismatch,
}

impl fmt::Display for TransparencyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyTree => write!(f, "transparency log tree size must be non-zero"),
            Self::LeafIndexOutOfRange {
                leaf_index,
                tree_size,
            } => write!(
                f,
                "leaf index {leaf_index} out of range for tree size {tree_size}"
            ),
            Self::InvalidConsistencySizes {
                first_size,
                second_size,
            } => write!(
                f,
                "invalid consistency sizes: first={first_size}, second={second_size}"
            ),
            Self::ProofDepthExceeded { len, max } => {
                write!(f, "merkle proof length {len} exceeds maximum {max}")
            }
            Self::ProofTooShort => write!(f, "merkle proof is too short to reach root"),
            Self::ProofTooLong => write!(f, "merkle proof contains trailing unconsumed hashes"),
            Self::RootMismatch { .. } => write!(f, "merkle inclusion root mismatch"),
            Self::PriorRootMismatch { .. } => write!(f, "consistency prior root mismatch"),
            Self::NewerRootMismatch { .. } => write!(f, "consistency newer root mismatch"),
            Self::CheckpointSizeMismatch {
                checkpoint_size,
                proof_size,
            } => write!(
                f,
                "checkpoint size {checkpoint_size} does not match proof size {proof_size}"
            ),
            Self::LogOriginMismatch { prior, current } => {
                write!(f, "log origin mismatch: prior={prior}, current={current}")
            }
            Self::EmptyLogOrigin => write!(f, "checkpoint log_id must not be empty"),
            Self::CapsuleBindingMismatch { field } => {
                write!(f, "receipt claim does not match capsule {field}")
            }
            Self::PinMismatch => write!(f, "receipt claim epoch/pin does not match pinned judge"),
        }
    }
}

/// Verified transparency attestation summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedTransparencyReport {
    pub log_id: String,
    pub tree_size: u64,
    pub leaf_index: u64,
    pub receipt_digest: Digest,
    pub leaf_hash: Digest,
    pub root_hash: Digest,
    pub consistency_verified_from: Option<u64>,
}

impl VerifiedTransparencyReport {
    /// Deterministic JSON rendering under [`SCHEMA_WASM_JUDGE_TRANSPARENCY`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(320);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_TRANSPARENCY);
        out.push_str(",\"verified\":true,\"log_id\":");
        push_json_str(&mut out, &self.log_id);
        let _ = write!(
            out,
            ",\"tree_size\":{},\"leaf_index\":{},\"receipt_digest\":",
            self.tree_size, self.leaf_index
        );
        push_json_str(&mut out, &hex_bytes(&self.receipt_digest.0));
        out.push_str(",\"leaf_hash\":");
        push_json_str(&mut out, &hex_bytes(&self.leaf_hash.0));
        out.push_str(",\"root_hash\":");
        push_json_str(&mut out, &hex_bytes(&self.root_hash.0));
        match self.consistency_verified_from {
            Some(prior) => {
                let _ = write!(out, ",\"consistency_verified_from\":{prior}");
            }
            None => out.push_str(",\"consistency_verified_from\":null"),
        }
        out.push('}');
        out
    }
}

/// Largest power of two strictly less than `n` (requires `n > 1`).
#[inline]
const fn largest_power_of_two_less_than(n: u64) -> u64 {
    debug_assert!(n > 1);
    1u64 << (63 - (n - 1).leading_zeros())
}

/// In-memory append-only RFC 6962 Merkle transparency log for deterministic
/// proof generation, local testing, and checkpoint auditing.
#[derive(Debug, Clone, Default)]
pub struct TransparencyLogTree {
    leaves: Vec<Digest>,
}

impl TransparencyLogTree {
    /// Create an empty transparency log.
    pub fn new() -> Self {
        Self { leaves: Vec::new() }
    }

    /// Append raw entry bytes, hashing them under [`Domain::TransparencyLeaf`],
    /// and return the zero-based leaf index.
    pub fn append_entry(&mut self, entry_bytes: &[u8]) -> u64 {
        self.append_leaf_hash(tlog_leaf_hash(entry_bytes))
    }

    /// Append a [`ReceiptClaim`] and return its zero-based leaf index.
    pub fn append_receipt(&mut self, claim: &ReceiptClaim) -> u64 {
        self.append_leaf_hash(claim.leaf_hash())
    }

    /// Append a precomputed leaf hash (`Domain::TransparencyLeaf`) and return
    /// its zero-based leaf index.
    pub fn append_leaf_hash(&mut self, leaf_hash: Digest) -> u64 {
        let index = self.leaves.len() as u64;
        self.leaves.push(leaf_hash);
        index
    }

    /// Current number of leaves in the log.
    pub fn len(&self) -> u64 {
        self.leaves.len() as u64
    }

    /// Whether the log has no entries.
    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    /// Current Merkle tree head (`MTH`).
    pub fn root(&self) -> Digest {
        mth(&self.leaves)
    }

    /// Current checkpoint for `log_id`.
    pub fn checkpoint(&self, log_id: impl Into<String>) -> LogCheckpoint {
        LogCheckpoint {
            log_id: log_id.into(),
            tree_size: self.len(),
            root_hash: self.root(),
        }
    }

    /// Generate an RFC 6962 / RFC 9162 inclusion proof for `leaf_index` against
    /// the current tree head.
    pub fn inclusion_proof(&self, leaf_index: u64) -> Result<InclusionProof, TransparencyError> {
        let tree_size = self.len();
        if tree_size == 0 {
            return Err(TransparencyError::EmptyTree);
        }
        if leaf_index >= tree_size {
            return Err(TransparencyError::LeafIndexOutOfRange {
                leaf_index,
                tree_size,
            });
        }
        let mut audit_path = Vec::new();
        build_audit_path(leaf_index as usize, &self.leaves, &mut audit_path);
        Ok(InclusionProof {
            leaf_index,
            tree_size,
            audit_path,
        })
    }

    /// Generate an RFC 6962 / RFC 9162 consistency proof proving the current tree
    /// is an append-only extension of `first_size`.
    pub fn consistency_proof(
        &self,
        first_size: u64,
    ) -> Result<ConsistencyProof, TransparencyError> {
        let second_size = self.len();
        if first_size == 0 || second_size == 0 || first_size > second_size {
            return Err(TransparencyError::InvalidConsistencySizes {
                first_size,
                second_size,
            });
        }
        let mut proof_hashes = Vec::new();
        if first_size < second_size {
            build_consistency_subproof(first_size as usize, &self.leaves, true, &mut proof_hashes);
        }
        Ok(ConsistencyProof {
            first_size,
            second_size,
            proof_hashes,
        })
    }

    /// Compute the historical root at `prefix_size` (`prefix_size <= self.len()`).
    pub fn root_at(&self, prefix_size: u64) -> Result<Digest, TransparencyError> {
        let len = self.len();
        if prefix_size > len {
            return Err(TransparencyError::InvalidConsistencySizes {
                first_size: prefix_size,
                second_size: len,
            });
        }
        Ok(mth(&self.leaves[..prefix_size as usize]))
    }
}

fn mth(leaves: &[Digest]) -> Digest {
    match leaves.len() {
        0 => empty_tree_root(),
        1 => leaves[0],
        n => {
            let k = largest_power_of_two_less_than(n as u64) as usize;
            let left = mth(&leaves[..k]);
            let right = mth(&leaves[k..]);
            tlog_node_hash(left, right)
        }
    }
}

fn build_audit_path(leaf_index: usize, leaves: &[Digest], out: &mut Vec<Digest>) {
    let n = leaves.len();
    if n <= 1 {
        return;
    }
    let k = largest_power_of_two_less_than(n as u64) as usize;
    if leaf_index < k {
        build_audit_path(leaf_index, &leaves[..k], out);
        out.push(mth(&leaves[k..]));
    } else {
        build_audit_path(leaf_index - k, &leaves[k..], out);
        out.push(mth(&leaves[..k]));
    }
}

fn build_consistency_subproof(
    m: usize,
    leaves: &[Digest],
    complete_subtree: bool,
    out: &mut Vec<Digest>,
) {
    let n = leaves.len();
    if m == n {
        if !complete_subtree {
            out.push(mth(leaves));
        }
        return;
    }
    let k = largest_power_of_two_less_than(n as u64) as usize;
    if m <= k {
        build_consistency_subproof(m, &leaves[..k], complete_subtree, out);
        out.push(mth(&leaves[k..]));
    } else {
        build_consistency_subproof(m - k, &leaves[k..], false, out);
        out.push(mth(&leaves[..k]));
    }
}

/// Verify an RFC 6962 / RFC 9162 Merkle inclusion proof offline.
///
/// Rejects out-of-range indices, empty trees, proofs exceeding
/// [`MAX_MERKLE_PROOF_DEPTH`], truncated proofs, trailing unconsumed hashes,
/// and any root mismatch (compared in constant time).
pub fn verify_inclusion_proof(
    leaf_hash: Digest,
    proof: &InclusionProof,
    expected_root: Digest,
) -> Result<(), TransparencyError> {
    if proof.tree_size == 0 {
        return Err(TransparencyError::EmptyTree);
    }
    if proof.leaf_index >= proof.tree_size {
        return Err(TransparencyError::LeafIndexOutOfRange {
            leaf_index: proof.leaf_index,
            tree_size: proof.tree_size,
        });
    }
    if proof.audit_path.len() > MAX_MERKLE_PROOF_DEPTH {
        return Err(TransparencyError::ProofDepthExceeded {
            len: proof.audit_path.len(),
            max: MAX_MERKLE_PROOF_DEPTH,
        });
    }

    let mut fn_ = proof.leaf_index;
    let mut sn = proof.tree_size - 1;
    let mut r = leaf_hash;

    for &sibling in &proof.audit_path {
        if sn == 0 {
            return Err(TransparencyError::ProofTooLong);
        }
        if (fn_ & 1) == 1 || fn_ == sn {
            r = tlog_node_hash(sibling, r);
            while fn_ != 0 && (fn_ & 1) == 0 {
                fn_ >>= 1;
                sn >>= 1;
            }
        } else {
            r = tlog_node_hash(r, sibling);
        }
        fn_ >>= 1;
        sn >>= 1;
    }

    if sn != 0 {
        return Err(TransparencyError::ProofTooShort);
    }
    if !ct_eq_32(&r.0, &expected_root.0) {
        return Err(TransparencyError::RootMismatch {
            expected: expected_root,
            observed: r,
        });
    }
    Ok(())
}

/// Verify an RFC 6962 / RFC 9162 Merkle consistency proof offline, proving that
/// `second_root` (at `proof.second_size`) is an append-only extension of
/// `first_root` (at `proof.first_size`).
pub fn verify_consistency_proof(
    first_root: Digest,
    second_root: Digest,
    proof: &ConsistencyProof,
) -> Result<(), TransparencyError> {
    if proof.first_size == 0 || proof.second_size == 0 || proof.first_size > proof.second_size {
        return Err(TransparencyError::InvalidConsistencySizes {
            first_size: proof.first_size,
            second_size: proof.second_size,
        });
    }
    if proof.proof_hashes.len() > MAX_MERKLE_PROOF_DEPTH {
        return Err(TransparencyError::ProofDepthExceeded {
            len: proof.proof_hashes.len(),
            max: MAX_MERKLE_PROOF_DEPTH,
        });
    }

    if proof.first_size == proof.second_size {
        if !proof.proof_hashes.is_empty() {
            return Err(TransparencyError::ProofTooLong);
        }
        if !ct_eq_32(&first_root.0, &second_root.0) {
            return Err(TransparencyError::NewerRootMismatch {
                expected: second_root,
                observed: first_root,
            });
        }
        return Ok(());
    }

    if proof.proof_hashes.is_empty() {
        return Err(TransparencyError::ProofTooShort);
    }

    let mut node = proof.first_size - 1;
    let mut last_node = proof.second_size - 1;
    while (node & 1) == 1 {
        node >>= 1;
        last_node >>= 1;
    }

    let (mut fn_hash, mut sn_hash, start_idx) = if node != 0 {
        (proof.proof_hashes[0], proof.proof_hashes[0], 1usize)
    } else {
        (first_root, first_root, 0usize)
    };

    for &sibling in &proof.proof_hashes[start_idx..] {
        if last_node == 0 {
            return Err(TransparencyError::ProofTooLong);
        }
        if (node & 1) == 1 || node == last_node {
            fn_hash = tlog_node_hash(sibling, fn_hash);
            sn_hash = tlog_node_hash(sibling, sn_hash);
            while node != 0 && (node & 1) == 0 {
                node >>= 1;
                last_node >>= 1;
            }
        } else {
            sn_hash = tlog_node_hash(sn_hash, sibling);
        }
        node >>= 1;
        last_node >>= 1;
    }

    if last_node != 0 || node != 0 {
        return Err(TransparencyError::ProofTooShort);
    }
    if !ct_eq_32(&fn_hash.0, &first_root.0) {
        return Err(TransparencyError::PriorRootMismatch {
            expected: first_root,
            observed: fn_hash,
        });
    }
    if !ct_eq_32(&sn_hash.0, &second_root.0) {
        return Err(TransparencyError::NewerRootMismatch {
            expected: second_root,
            observed: sn_hash,
        });
    }
    Ok(())
}

/// Verify a complete [`ReceiptAttestation`] against an expected locally decoded
/// capsule binding (`expected_claim`).
///
/// Checks pin/epoch binding, constant-time equality against every expected
/// capsule root/receipt field, RFC 6962 inclusion into `attestation.checkpoint`,
/// and (when present) RFC 6962 append-only consistency from the prior pinned
/// checkpoint.
pub fn verify_receipt_attestation(
    attestation: &ReceiptAttestation,
    expected_claim: &ReceiptClaim,
) -> Result<VerifiedTransparencyReport, TransparencyError> {
    let claim = &attestation.claim;
    if claim.epoch != PINNED_EPOCH || claim.pin_tag != PIN_TAG || claim.pin_commit != PIN_COMMIT {
        return Err(TransparencyError::PinMismatch);
    }
    if claim.epoch != expected_claim.epoch
        || claim.pin_tag != expected_claim.pin_tag
        || claim.pin_commit != expected_claim.pin_commit
    {
        return Err(TransparencyError::PinMismatch);
    }
    if !ct_eq_32(
        &claim.capsule_receipt_id.0,
        &expected_claim.capsule_receipt_id.0,
    ) {
        return Err(TransparencyError::CapsuleBindingMismatch {
            field: "capsule_receipt_id",
        });
    }
    if !ct_eq_32(&claim.base_root.0, &expected_claim.base_root.0) {
        return Err(TransparencyError::CapsuleBindingMismatch { field: "base_root" });
    }
    if !ct_eq_32(&claim.result_root.0, &expected_claim.result_root.0) {
        return Err(TransparencyError::CapsuleBindingMismatch {
            field: "result_root",
        });
    }
    if claim.declaration_count != expected_claim.declaration_count {
        return Err(TransparencyError::CapsuleBindingMismatch {
            field: "declaration_count",
        });
    }

    if attestation.checkpoint.log_id.trim().is_empty() {
        return Err(TransparencyError::EmptyLogOrigin);
    }
    if attestation.checkpoint.tree_size != attestation.inclusion.tree_size {
        return Err(TransparencyError::CheckpointSizeMismatch {
            checkpoint_size: attestation.checkpoint.tree_size,
            proof_size: attestation.inclusion.tree_size,
        });
    }

    let digest = claim.digest();
    let leaf = tlog_leaf_hash(&digest.0);
    verify_inclusion_proof(
        leaf,
        &attestation.inclusion,
        attestation.checkpoint.root_hash,
    )?;

    let consistency_verified_from = match &attestation.prior_consistency {
        Some((prior, consistency)) => {
            if prior.log_id != attestation.checkpoint.log_id {
                return Err(TransparencyError::LogOriginMismatch {
                    prior: prior.log_id.clone(),
                    current: attestation.checkpoint.log_id.clone(),
                });
            }
            if prior.tree_size != consistency.first_size {
                return Err(TransparencyError::CheckpointSizeMismatch {
                    checkpoint_size: prior.tree_size,
                    proof_size: consistency.first_size,
                });
            }
            if attestation.checkpoint.tree_size != consistency.second_size {
                return Err(TransparencyError::CheckpointSizeMismatch {
                    checkpoint_size: attestation.checkpoint.tree_size,
                    proof_size: consistency.second_size,
                });
            }
            verify_consistency_proof(
                prior.root_hash,
                attestation.checkpoint.root_hash,
                consistency,
            )?;
            Some(prior.tree_size)
        }
        None => None,
    };

    Ok(VerifiedTransparencyReport {
        log_id: attestation.checkpoint.log_id.clone(),
        tree_size: attestation.checkpoint.tree_size,
        leaf_index: attestation.inclusion.leaf_index,
        receipt_digest: digest,
        leaf_hash: leaf,
        root_hash: attestation.checkpoint.root_hash,
        consistency_verified_from,
    })
}

/// Offline public-key-only RFC 8032 Ed25519 verification of a
/// [`fln_hash::transparency::SignedCheckpointV1`] inside the browser WASM Judge
/// (zero WASI filesystem syscalls, zero secret keys).
pub fn verify_ed25519_signed_checkpoint(
    registry: &fln_hash::transparency::WitnessRegistryV1,
    checkpoint: &fln_hash::transparency::SignedCheckpointV1,
    min_distinct_witnesses: usize,
) -> Result<
    fln_hash::transparency::CheckpointVerificationV1,
    fln_hash::transparency::CheckpointVerifyError,
> {
    registry.verify_checkpoint(
        checkpoint,
        &fln_hash::transparency::Ed25519WitnessVerifier::new(),
        min_distinct_witnesses,
    )
}

/// Detect a split-view equivocation between two signed checkpoints of the same
/// transparency log: returns `true` iff both checkpoints claim the same
/// `log_id` and `tree_size` with strictly different `root_hash`es (constant-time
/// digest comparison).
pub fn detect_split_view_equivocation(first: &LogCheckpoint, second: &LogCheckpoint) -> bool {
    first.log_id == second.log_id
        && first.tree_size == second.tree_size
        && !ct_eq_32(&first.root_hash.0, &second.root_hash.0)
}

#[cfg(test)]
mod ed25519_wasm_tests {
    use super::*;
    use fln_hash::transparency::{
        Ed25519WitnessRing, SignedCheckpointV1, TransparencyAuthorityV1, WitnessRegistryV1,
    };

    #[test]
    fn offline_wasm_ed25519_checkpoint_and_equivocation_detection() {
        let mut ring = Ed25519WitnessRing::new();
        let rec = ring.register_seed("browser-auditor", [0x42u8; 32], 1);
        let mut registry = WitnessRegistryV1::new();
        registry.register_key(rec.clone()).unwrap();

        let mut cp = SignedCheckpointV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            log_id: "fln.tlog.release".to_owned(),
            tree_size: 7,
            root_hash: hash_domain(Domain::TransparencyNode, b"tree-7"),
            signatures: Vec::new(),
        };
        let sig = ring
            .sign_checkpoint("browser-auditor", rec.key_id, &cp)
            .expect("sign checkpoint");
        cp.signatures.push(sig);

        let verified = verify_ed25519_signed_checkpoint(&registry, &cp, 1)
            .expect("valid Ed25519 checkpoint passes offline");
        assert_eq!(verified.verified_witness_ids, vec!["browser-auditor"]);

        let mut forged = cp.clone();
        forged.signatures[0].signature[0] ^= 0x01;
        assert!(verify_ed25519_signed_checkpoint(&registry, &forged, 1).is_err());

        let lc_a = LogCheckpoint {
            log_id: "fln.tlog.release".to_owned(),
            tree_size: 7,
            root_hash: cp.root_hash,
        };
        let lc_b = LogCheckpoint {
            log_id: "fln.tlog.release".to_owned(),
            tree_size: 7,
            root_hash: hash_domain(Domain::TransparencyNode, b"evil-fork-7"),
        };
        assert!(!detect_split_view_equivocation(&lc_a, &lc_a));
        assert!(detect_split_view_equivocation(&lc_a, &lc_b));
    }
}
