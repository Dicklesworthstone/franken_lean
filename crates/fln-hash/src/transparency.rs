//! Append-only transparency log, signed checkpoints, external witness
//! verification, split-view detection, crash recovery, and offline audit
//! export (plan §8.6; bead `franken_lean-nix9`).
//!
//! # Constitutional invariants
//!
//! 1. **History attestation only — never declaration authority.** A checkpoint
//!    or audit bundle attests that a receipt root was committed to an
//!    append-only log at a specific index and tree size. Even with arbitrarily
//!    many valid witness signatures, [`TransparencyAuthorityV1::HistoryAttestationOnly`]
//!    never grants declaration admission authority.
//! 2. **Domain-separated RFC 6962 / RFC 9162 Merkle tree.** Every digest uses
//!    `fln-hash`'s registered domains ([`Domain::TransparencyLeaf`] for leaves,
//!    [`Domain::TransparencyNode`] for interior nodes and empty root), making
//!    inclusion and consistency proofs bit-for-bit interoperable with
//!    `fln-wasm::transparency`.
//! 3. **Bounded storage & compaction.** [`CompactFrontierV1`] keeps at most 64
//!    perfect-subtree peaks (O(log N) state), enabling compaction of old
//!    entries while preserving exact root continuity for future appends.
//! 4. **Equivocation / split-view detection.** [`SplitViewDetectorV1`] catches
//!    same-size root forks and inconsistent tree extensions across checkpoints.
//! 5. **Witness rotation & revocation.** [`WitnessRegistryV1`] binds keys to
//!    tree-size validity windows so rotated keys continue verifying historical
//!    checkpoints while revoked or pre-activation keys are refused.
//! 6. **Crash-safe durable storage.** [`TransparencyLogStoreV1`] frames each
//!    entry with a domain-separated integrity digest and atomic checkpoint
//!    commits; torn tails at EOF are recovered cleanly, while mid-log
//!    corruption or checkpoint root mismatches fail closed.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::diag::ResourceReason;
use fln_core::mode::{ContentRoot, EpochId, Mode};
use fln_core::outcome::{Inconclusive, Outcome, ResourceUsage};

use crate::canon::{
    CanonError, CanonReader, CanonWriter, DecodeBudget, SCHEMA_TRANSPARENCY_AUDIT_BUNDLE,
    SCHEMA_TRANSPARENCY_CHECKPOINT,
};
use crate::domain::{Digest, Domain, DomainHasher, hash};

/// Maximum Merkle proof depth for a 64-bit tree size.
pub const MAX_MERKLE_PROOF_DEPTH: usize = 64;
/// Maximum byte length of a log origin or witness identifier.
pub const MAX_TLOG_IDENTIFIER_BYTES: usize = 128;
/// Maximum byte length of an external witness signature or public-key blob.
pub const MAX_WITNESS_BLOB_BYTES: usize = 256;
/// Maximum number of witness signatures permitted on one checkpoint.
pub const MAX_CHECKPOINT_WITNESSES: usize = 64;

const WAL_FRAME_MAGIC: [u8; 4] = *b"FLNT";
/// Exact canonical byte length of one `TransparencyEntryV1` payload in a WAL frame:
/// `log_index (8) + receipt_root (8+32) + epoch (16) + mode (1) + declaration_root (8+32) = 105`.
const WAL_ENTRY_PAYLOAD_LEN: usize = 8 + (8 + 32) + 16 + 1 + (8 + 32);
static CHECKPOINT_STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

/// Explicit non-authority marker carried by checkpoints and audit verdicts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TransparencyAuthorityV1 {
    HistoryAttestationOnly,
}

impl TransparencyAuthorityV1 {
    /// Always `false`: checkpoints attest log history, never declaration admission.
    pub const fn grants_declaration_authority(self) -> bool {
        let TransparencyAuthorityV1::HistoryAttestationOnly = self;
        false
    }
}

/// Constant-time 32-byte digest comparison.
#[inline]
pub fn ct_eq_digest(a: Digest, b: Digest) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a.0[i] ^ b.0[i];
    }
    diff == 0
}

/// Domain-separated root of an empty transparency log (tree size 0).
///
/// Matches `fln-wasm::transparency::empty_tree_root` bit-for-bit.
pub fn empty_tree_root() -> Digest {
    hash(Domain::TransparencyNode, &[])
}

/// Domain-separated leaf hash under [`Domain::TransparencyLeaf`].
///
/// Matches `fln-wasm::transparency::tlog_leaf_hash` bit-for-bit.
pub fn tlog_leaf_hash(entry_bytes: &[u8]) -> Digest {
    hash(Domain::TransparencyLeaf, entry_bytes)
}

/// Domain-separated interior Merkle node hash under [`Domain::TransparencyNode`].
///
/// Matches `fln-wasm::transparency::tlog_node_hash` bit-for-bit.
pub fn tlog_node_hash(left: Digest, right: Digest) -> Digest {
    let mut hasher = DomainHasher::new(Domain::TransparencyNode);
    hasher.update(&left.0);
    hasher.update(&right.0);
    hasher.finalize()
}

/// Largest power of two strictly smaller than `n` (requires `n >= 2`).
#[inline]
fn largest_power_of_two_less_than(n: u64) -> u64 {
    debug_assert!(n >= 2);
    1u64 << (63 - (n - 1).leading_zeros())
}

/// Compute the exact RFC 6962 Merkle Tree Head (`MTH`) over `leaves`.
pub fn compute_merkle_root(leaves: &[Digest]) -> Digest {
    if leaves.is_empty() {
        return empty_tree_root();
    }
    let mut frontier = CompactFrontierV1::empty();
    for &leaf in leaves {
        frontier.push_leaf_hash(leaf);
    }
    frontier.root_hash()
}

/// O(log N) compact frontier (at most 64 right-most perfect-subtree peaks).
///
/// Preserves exact RFC 6962 `MTH` continuity across compaction without keeping
/// historical leaves or interior nodes in memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompactFrontierV1 {
    tree_size: u64,
    /// `(height, root)` pairs strictly descending in `height`.
    peaks: Vec<(u8, Digest)>,
}

impl CompactFrontierV1 {
    pub fn empty() -> Self {
        Self {
            tree_size: 0,
            peaks: Vec::new(),
        }
    }

    pub const fn tree_size(&self) -> u64 {
        self.tree_size
    }

    pub fn peaks(&self) -> &[(u8, Digest)] {
        &self.peaks
    }

    /// Push one leaf hash, merging equal-height adjacent peaks in O(1) amortized.
    pub fn push_leaf_hash(&mut self, leaf_hash: Digest) {
        let mut height = 0u8;
        let mut cur = leaf_hash;
        while let Some(&(top_height, left)) = self.peaks.last() {
            if top_height != height {
                break;
            }
            self.peaks.pop();
            cur = tlog_node_hash(left, cur);
            height = height.saturating_add(1);
        }
        self.peaks.push((height, cur));
        self.tree_size = self.tree_size.saturating_add(1);
    }

    /// Bag peaks right-to-left to produce the exact RFC 6962 `MTH`.
    pub fn root_hash(&self) -> Digest {
        let Some(&(_, last)) = self.peaks.last() else {
            return empty_tree_root();
        };
        let mut acc = last;
        for &(_, peak) in self.peaks[..self.peaks.len() - 1].iter().rev() {
            acc = tlog_node_hash(peak, acc);
        }
        acc
    }
}

/// RFC 6962 Merkle inclusion proof for one entry at `leaf_index` in `tree_size`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InclusionProofV1 {
    pub leaf_index: u64,
    pub tree_size: u64,
    pub audit_path: Vec<Digest>,
}

/// RFC 6962 Merkle consistency proof linking `old_size` to `new_size`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsistencyProofV1 {
    pub old_size: u64,
    pub new_size: u64,
    pub proof_hashes: Vec<Digest>,
}

/// Typed Merkle inclusion/consistency proof verification failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MerkleProofError {
    InvalidTreeSize,
    LeafIndexOutOfRange { leaf_index: u64, tree_size: u64 },
    ProofTooLong { len: usize },
    ProofTooShort,
    RootMismatch,
}

/// Generate an exact RFC 6962 inclusion proof for `leaf_index` in `leaves[0..tree_size]`.
pub fn generate_inclusion_proof(
    leaves: &[Digest],
    leaf_index: u64,
    tree_size: u64,
) -> Result<InclusionProofV1, MerkleProofError> {
    if tree_size == 0 || tree_size as usize > leaves.len() {
        return Err(MerkleProofError::InvalidTreeSize);
    }
    if leaf_index >= tree_size {
        return Err(MerkleProofError::LeafIndexOutOfRange {
            leaf_index,
            tree_size,
        });
    }
    // Iterative top-down decomposition, then reversed to bottom-up audit path.
    let mut start = 0usize;
    let mut len = tree_size as usize;
    let mut idx = leaf_index as usize;
    let mut siblings_top_down = Vec::with_capacity(MAX_MERKLE_PROOF_DEPTH);
    while len > 1 {
        let k = largest_power_of_two_less_than(len as u64) as usize;
        if idx < k {
            siblings_top_down.push(compute_merkle_root(&leaves[start + k..start + len]));
            len = k;
        } else {
            siblings_top_down.push(compute_merkle_root(&leaves[start..start + k]));
            start += k;
            len -= k;
            idx -= k;
        }
    }
    siblings_top_down.reverse();
    Ok(InclusionProofV1 {
        leaf_index,
        tree_size,
        audit_path: siblings_top_down,
    })
}

/// Independently verify an RFC 6962 inclusion proof offline.
pub fn verify_inclusion_proof(
    leaf_hash: Digest,
    proof: &InclusionProofV1,
    expected_root: Digest,
) -> Result<(), MerkleProofError> {
    if proof.tree_size == 0 {
        return Err(MerkleProofError::InvalidTreeSize);
    }
    if proof.leaf_index >= proof.tree_size {
        return Err(MerkleProofError::LeafIndexOutOfRange {
            leaf_index: proof.leaf_index,
            tree_size: proof.tree_size,
        });
    }
    if proof.audit_path.len() > MAX_MERKLE_PROOF_DEPTH {
        return Err(MerkleProofError::ProofTooLong {
            len: proof.audit_path.len(),
        });
    }

    let mut fn_idx = proof.leaf_index;
    let mut sn = proof.tree_size - 1;
    let mut r = leaf_hash;

    for &sibling in &proof.audit_path {
        if sn == 0 {
            return Err(MerkleProofError::ProofTooLong {
                len: proof.audit_path.len(),
            });
        }
        if (fn_idx & 1) == 1 || fn_idx == sn {
            r = tlog_node_hash(sibling, r);
            while fn_idx != 0 && (fn_idx & 1) == 0 {
                fn_idx >>= 1;
                sn >>= 1;
            }
        } else {
            r = tlog_node_hash(r, sibling);
        }
        fn_idx >>= 1;
        sn >>= 1;
    }

    if sn != 0 {
        return Err(MerkleProofError::ProofTooShort);
    }
    if !ct_eq_digest(r, expected_root) {
        return Err(MerkleProofError::RootMismatch);
    }
    Ok(())
}

/// Generate an exact RFC 6962 consistency proof between `old_size` and `new_size`.
pub fn generate_consistency_proof(
    leaves: &[Digest],
    old_size: u64,
    new_size: u64,
) -> Result<ConsistencyProofV1, MerkleProofError> {
    if old_size > new_size || new_size as usize > leaves.len() {
        return Err(MerkleProofError::InvalidTreeSize);
    }
    if old_size == 0 || old_size == new_size {
        return Ok(ConsistencyProofV1 {
            old_size,
            new_size,
            proof_hashes: Vec::new(),
        });
    }

    // Iterative SUBPROOF(m, D[start..start+n], b), collecting hashes top-down
    // and reversing into RFC 6962 bottom-up order.
    let mut start = 0usize;
    let mut m = old_size as usize;
    let mut n = new_size as usize;
    let mut b = true;
    let mut top_down = Vec::with_capacity(MAX_MERKLE_PROOF_DEPTH);

    while m != n {
        let k = largest_power_of_two_less_than(n as u64) as usize;
        if m <= k {
            top_down.push(compute_merkle_root(&leaves[start + k..start + n]));
            n = k;
        } else {
            top_down.push(compute_merkle_root(&leaves[start..start + k]));
            start += k;
            m -= k;
            n -= k;
            b = false;
        }
    }
    if !b {
        top_down.push(compute_merkle_root(&leaves[start..start + n]));
    }
    top_down.reverse();

    Ok(ConsistencyProofV1 {
        old_size,
        new_size,
        proof_hashes: top_down,
    })
}

/// Independently verify an RFC 6962 consistency proof offline.
pub fn verify_consistency_proof(
    old_root: Digest,
    new_root: Digest,
    proof: &ConsistencyProofV1,
) -> Result<(), MerkleProofError> {
    if proof.old_size > proof.new_size {
        return Err(MerkleProofError::InvalidTreeSize);
    }
    if proof.proof_hashes.len() > MAX_MERKLE_PROOF_DEPTH {
        return Err(MerkleProofError::ProofTooLong {
            len: proof.proof_hashes.len(),
        });
    }
    if proof.old_size == 0 {
        if !proof.proof_hashes.is_empty() {
            return Err(MerkleProofError::ProofTooLong {
                len: proof.proof_hashes.len(),
            });
        }
        if !ct_eq_digest(old_root, empty_tree_root()) {
            return Err(MerkleProofError::RootMismatch);
        }
        if proof.new_size == 0 && !ct_eq_digest(new_root, empty_tree_root()) {
            return Err(MerkleProofError::RootMismatch);
        }
        return Ok(());
    }
    if proof.old_size == proof.new_size {
        if !proof.proof_hashes.is_empty() {
            return Err(MerkleProofError::ProofTooLong {
                len: proof.proof_hashes.len(),
            });
        }
        if !ct_eq_digest(old_root, new_root) {
            return Err(MerkleProofError::RootMismatch);
        }
        return Ok(());
    }

    if proof.proof_hashes.is_empty() {
        return Err(MerkleProofError::ProofTooShort);
    }

    let mut node = proof.old_size - 1;
    let mut last_node = proof.new_size - 1;
    while (node & 1) == 1 {
        node >>= 1;
        last_node >>= 1;
    }

    let (mut fn_hash, mut sn_hash, start) = if proof.old_size.is_power_of_two() {
        (old_root, old_root, 0usize)
    } else {
        (proof.proof_hashes[0], proof.proof_hashes[0], 1usize)
    };

    for &c in &proof.proof_hashes[start..] {
        if last_node == 0 {
            return Err(MerkleProofError::ProofTooLong {
                len: proof.proof_hashes.len(),
            });
        }
        if (node & 1) == 1 || node == last_node {
            fn_hash = tlog_node_hash(c, fn_hash);
            sn_hash = tlog_node_hash(c, sn_hash);
            while node != 0 && (node & 1) == 0 {
                node >>= 1;
                last_node >>= 1;
            }
        } else {
            sn_hash = tlog_node_hash(sn_hash, c);
        }
        node >>= 1;
        last_node >>= 1;
    }

    if last_node != 0 {
        return Err(MerkleProofError::ProofTooShort);
    }
    if !ct_eq_digest(fn_hash, old_root) || !ct_eq_digest(sn_hash, new_root) {
        return Err(MerkleProofError::RootMismatch);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Transparency entries, checkpoints, and witness verification
// ---------------------------------------------------------------------------

/// One append-only transparency-log entry committing to a receipt root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransparencyEntryV1 {
    pub log_index: u64,
    pub receipt_root: Digest,
    pub epoch: EpochId,
    pub mode: Mode,
    pub declaration_root: ContentRoot,
}

impl TransparencyEntryV1 {
    /// Canonical payload bytes hashed under [`Domain::TransparencyLeaf`].
    pub fn canonical_payload_bytes(&self) -> Vec<u8> {
        let mut writer = CanonWriter::new();
        writer.str("fln.tlog.entry/1");
        write_entry(&mut writer, self);
        writer.into_bytes()
    }

    /// Domain-separated Merkle leaf hash for this entry.
    pub fn leaf_hash(&self) -> Digest {
        tlog_leaf_hash(&self.canonical_payload_bytes())
    }
}

/// Witness authentication algorithm tag.
///
/// `KeyedBlake3MacV1` is verified natively inside `fln-hash` with zero
/// external crates. `ExternalEd25519V1` delegates strictly to a caller-supplied
/// [`WitnessVerifier`] and fails closed when no external verifier accepts it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WitnessAlgorithmV1 {
    KeyedBlake3MacV1,
    ExternalEd25519V1,
}

impl WitnessAlgorithmV1 {
    const fn wire_tag(self) -> u8 {
        match self {
            WitnessAlgorithmV1::KeyedBlake3MacV1 => 0,
            WitnessAlgorithmV1::ExternalEd25519V1 => 1,
        }
    }

    const fn from_wire_tag(tag: u8) -> Option<WitnessAlgorithmV1> {
        match tag {
            0 => Some(WitnessAlgorithmV1::KeyedBlake3MacV1),
            1 => Some(WitnessAlgorithmV1::ExternalEd25519V1),
            _ => None,
        }
    }
}

/// One external witness attestation over a checkpoint body digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessSignatureV1 {
    pub witness_id: String,
    pub key_id: Digest,
    pub algorithm: WitnessAlgorithmV1,
    pub signature: Vec<u8>,
}

/// Signed append-only transparency checkpoint (`SCHEMA_TRANSPARENCY_CHECKPOINT` v1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedCheckpointV1 {
    pub authority: TransparencyAuthorityV1,
    pub log_id: String,
    pub tree_size: u64,
    pub root_hash: Digest,
    pub signatures: Vec<WitnessSignatureV1>,
}

/// Structural invariant violated by a checkpoint or audit bundle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransparencyRuleV1 {
    EmptyLogId,
    InvalidLogId,
    EmptyTreeNonCanonicalRoot,
    TooManyWitnessSignatures,
    WitnessSignaturesNotStrictlySorted,
    EmptyWitnessId,
    InvalidWitnessId,
    EmptySignatureBytes,
    SignatureTooLarge,
    ProofTooDeep,
    EntryIndexOutOfBounds,
    ConsistencySizeOrderInvalid,
}

/// Typed refusal when constructing or decoding transparency artifacts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransparencyRefusalV1 {
    SchemaNameMismatch,
    UnsupportedVersion {
        seen: u16,
    },
    Malformed(CanonError),
    InvalidStructure {
        rule: TransparencyRuleV1,
        index: u64,
    },
}

/// Outcome of budgeted checkpoint decode (`FL-INV-07`).
pub type CheckpointDecodeOutcomeV1 = Outcome<Result<SignedCheckpointV1, TransparencyRefusalV1>>;

/// Outcome of budgeted audit-bundle decode (`FL-INV-07`).
pub type AuditBundleDecodeOutcomeV1 =
    Outcome<Result<TransparencyAuditBundleV1, TransparencyRefusalV1>>;

impl SignedCheckpointV1 {
    /// Construct a checkpoint (sorting witness signatures canonically).
    pub fn build(
        log_id: impl Into<String>,
        tree_size: u64,
        root_hash: Digest,
        mut signatures: Vec<WitnessSignatureV1>,
    ) -> Result<SignedCheckpointV1, TransparencyRefusalV1> {
        signatures.sort_by(|a, b| {
            (a.witness_id.as_str(), a.key_id).cmp(&(b.witness_id.as_str(), b.key_id))
        });
        let cp = SignedCheckpointV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            log_id: log_id.into(),
            tree_size,
            root_hash,
            signatures,
        };
        cp.validate()?;
        Ok(cp)
    }

    /// Canonical digest of the unsigned checkpoint body (`log_id`, `tree_size`,
    /// `root_hash`) that witnesses sign.
    pub fn body_digest(&self) -> Result<Digest, TransparencyRefusalV1> {
        self.validate()?;
        Ok(checkpoint_body_digest(
            &self.log_id,
            self.tree_size,
            self.root_hash,
        ))
    }

    /// Validate all structural laws of this checkpoint.
    pub fn validate(&self) -> Result<(), TransparencyRefusalV1> {
        if self.log_id.is_empty() {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::EmptyLogId,
                index: 0,
            });
        }
        if !is_valid_tlog_id(&self.log_id) {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::InvalidLogId,
                index: 0,
            });
        }
        if self.tree_size == 0 && !ct_eq_digest(self.root_hash, empty_tree_root()) {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::EmptyTreeNonCanonicalRoot,
                index: 0,
            });
        }
        if self.signatures.len() > MAX_CHECKPOINT_WITNESSES {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::TooManyWitnessSignatures,
                index: self.signatures.len() as u64,
            });
        }
        for (i, sig) in self.signatures.iter().enumerate() {
            if sig.witness_id.is_empty() {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::EmptyWitnessId,
                    index: i as u64,
                });
            }
            if !is_valid_tlog_id(&sig.witness_id) {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::InvalidWitnessId,
                    index: i as u64,
                });
            }
            if sig.signature.is_empty() {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::EmptySignatureBytes,
                    index: i as u64,
                });
            }
            if sig.signature.len() > MAX_WITNESS_BLOB_BYTES {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::SignatureTooLarge,
                    index: i as u64,
                });
            }
            if i > 0 {
                let prev = &self.signatures[i - 1];
                if (prev.witness_id.as_str(), prev.key_id) >= (sig.witness_id.as_str(), sig.key_id)
                {
                    return Err(TransparencyRefusalV1::InvalidStructure {
                        rule: TransparencyRuleV1::WitnessSignaturesNotStrictlySorted,
                        index: i as u64,
                    });
                }
            }
        }
        Ok(())
    }

    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, TransparencyRefusalV1> {
        self.validate()?;
        let mut writer = CanonWriter::new();
        writer.schema(SCHEMA_TRANSPARENCY_CHECKPOINT);
        write_checkpoint_body(&mut writer, self);
        Ok(writer.into_bytes())
    }

    pub fn from_canonical_bytes(bytes: &[u8]) -> CheckpointDecodeOutcomeV1 {
        Self::from_canonical_bytes_budgeted(bytes, DecodeBudget::unlimited())
    }

    pub fn from_canonical_bytes_budgeted(
        bytes: &[u8],
        budget: DecodeBudget,
    ) -> CheckpointDecodeOutcomeV1 {
        let mut reader = CanonReader::with_budget(bytes, budget);
        macro_rules! read {
            ($expr:expr) => {
                match $expr {
                    Ok(value) => value,
                    Err(error) => {
                        return match reader.exhausted() {
                            Some(exhausted) => Outcome::Inconclusive(exhausted.into_inconclusive()),
                            None => Outcome::Complete(Err(TransparencyRefusalV1::Malformed(error))),
                        };
                    }
                }
            };
        }

        let schema_name = read!(reader.str());
        if schema_name != SCHEMA_TRANSPARENCY_CHECKPOINT.name {
            return Outcome::Complete(Err(TransparencyRefusalV1::SchemaNameMismatch));
        }
        let version = read!(reader.u16());
        if version != SCHEMA_TRANSPARENCY_CHECKPOINT.version {
            return Outcome::Complete(Err(TransparencyRefusalV1::UnsupportedVersion {
                seen: version,
            }));
        }
        let cp = read!(read_checkpoint_body(&mut reader));
        if let Err(error) = reader.finish() {
            return Outcome::Complete(Err(TransparencyRefusalV1::Malformed(error)));
        }
        match cp.validate() {
            Ok(()) => Outcome::Complete(Ok(cp)),
            Err(refusal) => Outcome::Complete(Err(refusal)),
        }
    }
}

/// Canonical digest signed by external witnesses for `(log_id, tree_size, root_hash)`.
pub fn checkpoint_body_digest(log_id: &str, tree_size: u64, root_hash: Digest) -> Digest {
    let mut writer = CanonWriter::new();
    writer.str("fln.tlog.checkpoint-body/1");
    writer.str(log_id);
    writer.u64(tree_size);
    write_digest(&mut writer, root_hash);
    hash(Domain::TransparencyNode, &writer.into_bytes())
}

// ---------------------------------------------------------------------------
// Witness key registry (rotation & revocation) and cryptographic verification
// ---------------------------------------------------------------------------

/// Registered key record for an external transparency witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessKeyRecordV1 {
    pub witness_id: String,
    pub key_id: Digest,
    pub algorithm: WitnessAlgorithmV1,
    pub public_material: Vec<u8>,
    pub valid_from_tree_size: u64,
    pub revoked_at_tree_size: Option<u64>,
    pub superseded_by: Option<Digest>,
}

/// Verification failure for a single witness signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitnessVerifyError {
    AlgorithmMismatch,
    UnsupportedAlgorithm(WitnessAlgorithmV1),
    InvalidSignature,
}

/// Pluggable cryptographic verifier for external witness signatures.
pub trait WitnessVerifier {
    fn verify(
        &self,
        record: &WitnessKeyRecordV1,
        checkpoint_body_digest: Digest,
        signature: &[u8],
    ) -> Result<(), WitnessVerifyError>;
}

/// Built-in domain-separated BLAKE3 MAC signer & verifier for `KeyedBlake3MacV1`.
///
/// Uses only `fln-hash`'s registered domain registry (zero external crates).
/// Refuses `ExternalEd25519V1` cleanly unless a dedicated verifier handles it.
#[derive(Debug, Clone, Default)]
pub struct KeyedBlake3WitnessRing {
    secrets: BTreeMap<Digest, [u8; 32]>,
}

impl KeyedBlake3WitnessRing {
    pub fn new() -> Self {
        Self::default()
    }

    /// Derive the deterministic key id and public commitment for a witness secret.
    pub fn key_id_and_commitment(witness_id: &str, secret: &[u8; 32]) -> (Digest, Vec<u8>) {
        let mut h_id = DomainHasher::new(Domain::TransparencyNode);
        h_id.update(b"fln.tlog.witness-key-id/1\0");
        h_id.update(&(witness_id.len() as u64).to_le_bytes());
        h_id.update(witness_id.as_bytes());
        h_id.update(secret);
        let key_id = h_id.finalize();

        let mut h_pub = DomainHasher::new(Domain::TransparencyNode);
        h_pub.update(b"fln.tlog.witness-key-commit/1\0");
        h_pub.update(&key_id.0);
        h_pub.update(secret);
        let commitment = h_pub.finalize().0.to_vec();
        (key_id, commitment)
    }

    /// Register a witness secret and return its [`WitnessKeyRecordV1`].
    pub fn register_secret(
        &mut self,
        witness_id: impl Into<String>,
        secret: [u8; 32],
        valid_from_tree_size: u64,
    ) -> WitnessKeyRecordV1 {
        let witness_id = witness_id.into();
        let (key_id, public_material) = Self::key_id_and_commitment(&witness_id, &secret);
        self.secrets.insert(key_id, secret);
        WitnessKeyRecordV1 {
            witness_id,
            key_id,
            algorithm: WitnessAlgorithmV1::KeyedBlake3MacV1,
            public_material,
            valid_from_tree_size,
            revoked_at_tree_size: None,
            superseded_by: None,
        }
    }

    /// Sign a checkpoint body digest with a registered witness key.
    pub fn sign_checkpoint(
        &self,
        witness_id: &str,
        key_id: Digest,
        checkpoint: &SignedCheckpointV1,
    ) -> Option<WitnessSignatureV1> {
        let secret = self.secrets.get(&key_id)?;
        let body_digest = checkpoint.body_digest().ok()?;
        let mac = compute_witness_mac(witness_id, key_id, secret, body_digest);
        Some(WitnessSignatureV1 {
            witness_id: witness_id.to_owned(),
            key_id,
            algorithm: WitnessAlgorithmV1::KeyedBlake3MacV1,
            signature: mac.0.to_vec(),
        })
    }
}

fn compute_witness_mac(
    witness_id: &str,
    key_id: Digest,
    secret: &[u8; 32],
    body_digest: Digest,
) -> Digest {
    let mut hasher = DomainHasher::new(Domain::TransparencyNode);
    hasher.update(b"fln.tlog.witness-mac/1\0");
    hasher.update(&(witness_id.len() as u64).to_le_bytes());
    hasher.update(witness_id.as_bytes());
    hasher.update(&key_id.0);
    hasher.update(secret);
    hasher.update(&body_digest.0);
    hasher.finalize()
}

impl WitnessVerifier for KeyedBlake3WitnessRing {
    fn verify(
        &self,
        record: &WitnessKeyRecordV1,
        checkpoint_body_digest: Digest,
        signature: &[u8],
    ) -> Result<(), WitnessVerifyError> {
        if record.algorithm != WitnessAlgorithmV1::KeyedBlake3MacV1 {
            return Err(WitnessVerifyError::UnsupportedAlgorithm(record.algorithm));
        }
        let Some(secret) = self.secrets.get(&record.key_id) else {
            return Err(WitnessVerifyError::InvalidSignature);
        };
        let (derived_id, derived_commit) = Self::key_id_and_commitment(&record.witness_id, secret);
        if !ct_eq_digest(derived_id, record.key_id) || derived_commit != record.public_material {
            return Err(WitnessVerifyError::InvalidSignature);
        }
        let Ok(sig_arr): Result<[u8; 32], _> = signature.try_into() else {
            return Err(WitnessVerifyError::InvalidSignature);
        };
        let expected = compute_witness_mac(
            &record.witness_id,
            record.key_id,
            secret,
            checkpoint_body_digest,
        );
        if ct_eq_digest(Digest(sig_arr), expected) {
            Ok(())
        } else {
            Err(WitnessVerifyError::InvalidSignature)
        }
    }
}

/// Domain-separated canonical RFC 8032 Ed25519 signing message for a
/// transparency checkpoint body digest.
fn ed25519_checkpoint_signing_message(
    witness_id: &str,
    key_id: Digest,
    checkpoint_body_digest: Digest,
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(64 + witness_id.len() + 64);
    msg.extend_from_slice(b"fln.tlog.ed25519-checkpoint/1\0");
    msg.extend_from_slice(&(witness_id.len() as u64).to_le_bytes());
    msg.extend_from_slice(witness_id.as_bytes());
    msg.extend_from_slice(&key_id.0);
    msg.extend_from_slice(&checkpoint_body_digest.0);
    msg
}

/// Public-key-only RFC 8032 Ed25519 verifier for `WitnessAlgorithmV1::ExternalEd25519V1`.
///
/// Requires ZERO secret keys — safe for third-party auditors and offline browser
/// WASM verifiers (`fln-wasm`). Enforces strict canonical RFC 8032 / Wycheproof
/// checks (canonical `S < L`, canonical `y < p`, zero small-order keys).
#[derive(Debug, Clone, Copy, Default)]
pub struct Ed25519WitnessVerifier;

impl Ed25519WitnessVerifier {
    pub const fn new() -> Self {
        Self
    }

    /// Derive the deterministic key id for an Ed25519 witness public key.
    pub fn key_id_for_public_key(witness_id: &str, public_key: &[u8; 32]) -> Digest {
        let mut h = DomainHasher::new(Domain::TransparencyNode);
        h.update(b"fln.tlog.ed25519-key-id/1\0");
        h.update(&(witness_id.len() as u64).to_le_bytes());
        h.update(witness_id.as_bytes());
        h.update(public_key);
        h.finalize()
    }

    /// Verify a raw RFC 8032 pure Ed25519 signature over arbitrary bytes.
    pub fn verify_raw(public_key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> bool {
        crate::ed25519::verify_strict(public_key, message, signature)
    }
}

impl WitnessVerifier for Ed25519WitnessVerifier {
    fn verify(
        &self,
        record: &WitnessKeyRecordV1,
        checkpoint_body_digest: Digest,
        signature: &[u8],
    ) -> Result<(), WitnessVerifyError> {
        if record.algorithm != WitnessAlgorithmV1::ExternalEd25519V1 {
            return Err(WitnessVerifyError::UnsupportedAlgorithm(record.algorithm));
        }
        let Ok(pk): Result<[u8; 32], _> = record.public_material.as_slice().try_into() else {
            return Err(WitnessVerifyError::InvalidSignature);
        };
        let derived_id = Self::key_id_for_public_key(&record.witness_id, &pk);
        if !ct_eq_digest(derived_id, record.key_id) {
            return Err(WitnessVerifyError::InvalidSignature);
        }
        let Ok(sig): Result<[u8; 64], _> = signature.try_into() else {
            return Err(WitnessVerifyError::InvalidSignature);
        };
        let msg = ed25519_checkpoint_signing_message(
            &record.witness_id,
            record.key_id,
            checkpoint_body_digest,
        );
        if crate::ed25519::verify_strict(&pk, &msg, &sig) {
            Ok(())
        } else {
            Err(WitnessVerifyError::InvalidSignature)
        }
    }
}

/// Built-in RFC 8032 Ed25519 witness signing ring (bead `fln-rc1218-bridge-program-gtxv.41`).
///
/// Signs transparency checkpoints with deterministic RFC 8032 pure Ed25519;
/// third-party verifiers verify checkpoints using only [`Ed25519WitnessVerifier`]
/// and the public [`WitnessKeyRecordV1`].
#[derive(Debug, Clone, Default)]
pub struct Ed25519WitnessRing {
    seeds: BTreeMap<Digest, [u8; 32]>,
}

impl Ed25519WitnessRing {
    pub fn new() -> Self {
        Self::default()
    }

    /// Derive the 32-byte RFC 8032 Ed25519 public key from a 32-byte seed.
    pub fn public_key_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        crate::ed25519::public_key_from_seed(seed)
    }

    /// Sign arbitrary raw bytes with RFC 8032 pure Ed25519 (e.g. release manifests).
    pub fn sign_raw(seed: &[u8; 32], message: &[u8]) -> [u8; 64] {
        crate::ed25519::sign(seed, message)
    }

    /// Register a 32-byte Ed25519 seed and return its public [`WitnessKeyRecordV1`].
    pub fn register_seed(
        &mut self,
        witness_id: impl Into<String>,
        seed: [u8; 32],
        valid_from_tree_size: u64,
    ) -> WitnessKeyRecordV1 {
        let witness_id = witness_id.into();
        let pk = crate::ed25519::public_key_from_seed(&seed);
        let key_id = Ed25519WitnessVerifier::key_id_for_public_key(&witness_id, &pk);
        self.seeds.insert(key_id, seed);
        WitnessKeyRecordV1 {
            witness_id,
            key_id,
            algorithm: WitnessAlgorithmV1::ExternalEd25519V1,
            public_material: pk.to_vec(),
            valid_from_tree_size,
            revoked_at_tree_size: None,
            superseded_by: None,
        }
    }

    /// Sign a checkpoint body digest with a registered Ed25519 witness key.
    pub fn sign_checkpoint(
        &self,
        witness_id: &str,
        key_id: Digest,
        checkpoint: &SignedCheckpointV1,
    ) -> Option<WitnessSignatureV1> {
        let seed = self.seeds.get(&key_id)?;
        let body_digest = checkpoint.body_digest().ok()?;
        let msg = ed25519_checkpoint_signing_message(witness_id, key_id, body_digest);
        let sig = crate::ed25519::sign(seed, &msg);
        Some(WitnessSignatureV1 {
            witness_id: witness_id.to_owned(),
            key_id,
            algorithm: WitnessAlgorithmV1::ExternalEd25519V1,
            signature: sig.to_vec(),
        })
    }
}

impl WitnessVerifier for Ed25519WitnessRing {
    fn verify(
        &self,
        record: &WitnessKeyRecordV1,
        checkpoint_body_digest: Digest,
        signature: &[u8],
    ) -> Result<(), WitnessVerifyError> {
        Ed25519WitnessVerifier.verify(record, checkpoint_body_digest, signature)
    }
}

/// Registry tracking active, rotated, and revoked witness keys.
#[derive(Debug, Clone, Default)]
pub struct WitnessRegistryV1 {
    keys: BTreeMap<(String, Digest), WitnessKeyRecordV1>,
}

/// Error mutating the witness key registry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitnessRegistryError {
    InvalidWitnessId,
    InvalidPublicMaterial,
    DuplicateKey,
    KeyNotFound,
    InvalidRotationWindow,
    KeyAlreadyRevoked,
}

/// Error verifying checkpoint signatures against [`WitnessRegistryV1`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckpointVerifyError {
    InvalidCheckpoint(TransparencyRefusalV1),
    UnknownWitnessKey {
        witness_id: String,
        key_id: Digest,
    },
    KeyNotYetActive {
        witness_id: String,
        key_id: Digest,
        valid_from_tree_size: u64,
        checkpoint_tree_size: u64,
    },
    KeyRevoked {
        witness_id: String,
        key_id: Digest,
        revoked_at_tree_size: u64,
        checkpoint_tree_size: u64,
    },
    SignatureVerificationFailed {
        witness_id: String,
        key_id: Digest,
        error: WitnessVerifyError,
    },
    InsufficientDistinctWitnesses {
        required: usize,
        verified: usize,
    },
}

/// Result of verifying a checkpoint's witness signatures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointVerificationV1 {
    pub authority: TransparencyAuthorityV1,
    pub body_digest: Digest,
    pub verified_witness_ids: Vec<String>,
}

impl WitnessRegistryV1 {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_key(&mut self, record: WitnessKeyRecordV1) -> Result<(), WitnessRegistryError> {
        if !is_valid_tlog_id(&record.witness_id) {
            return Err(WitnessRegistryError::InvalidWitnessId);
        }
        if record.public_material.is_empty()
            || record.public_material.len() > MAX_WITNESS_BLOB_BYTES
        {
            return Err(WitnessRegistryError::InvalidPublicMaterial);
        }
        let key = (record.witness_id.clone(), record.key_id);
        if self.keys.contains_key(&key) {
            return Err(WitnessRegistryError::DuplicateKey);
        }
        self.keys.insert(key, record);
        Ok(())
    }

    /// Rotate witness `witness_id` from `old_key_id` to `new_record` at
    /// `effective_tree_size`. Checkpoints with `tree_size < effective_tree_size`
    /// still verify under `old_key_id`; checkpoints at or after
    /// `effective_tree_size` require `new_record`.
    pub fn rotate_key(
        &mut self,
        witness_id: &str,
        old_key_id: Digest,
        mut new_record: WitnessKeyRecordV1,
        effective_tree_size: u64,
    ) -> Result<(), WitnessRegistryError> {
        if new_record.witness_id != witness_id {
            return Err(WitnessRegistryError::InvalidWitnessId);
        }
        if new_record.public_material.is_empty()
            || new_record.public_material.len() > MAX_WITNESS_BLOB_BYTES
        {
            return Err(WitnessRegistryError::InvalidPublicMaterial);
        }
        if new_record
            .revoked_at_tree_size
            .is_some_and(|r| r <= effective_tree_size)
        {
            return Err(WitnessRegistryError::KeyAlreadyRevoked);
        }
        let old_key = (witness_id.to_owned(), old_key_id);
        let new_key = (new_record.witness_id.clone(), new_record.key_id);
        if self.keys.contains_key(&new_key) {
            return Err(WitnessRegistryError::DuplicateKey);
        }
        let old = self
            .keys
            .get_mut(&old_key)
            .ok_or(WitnessRegistryError::KeyNotFound)?;
        if effective_tree_size < old.valid_from_tree_size {
            return Err(WitnessRegistryError::InvalidRotationWindow);
        }
        if let Some(prev_revoked) = old.revoked_at_tree_size
            && prev_revoked <= effective_tree_size
        {
            return Err(WitnessRegistryError::KeyAlreadyRevoked);
        }
        old.revoked_at_tree_size = Some(effective_tree_size);
        old.superseded_by = Some(new_record.key_id);
        new_record.valid_from_tree_size = effective_tree_size;
        self.keys.insert(new_key, new_record);
        Ok(())
    }

    /// Revoke a witness key starting at `revoked_at_tree_size` (use `0` to
    /// invalidate the key retroactively for all tree sizes).
    pub fn revoke_key(
        &mut self,
        witness_id: &str,
        key_id: Digest,
        revoked_at_tree_size: u64,
    ) -> Result<(), WitnessRegistryError> {
        let key = (witness_id.to_owned(), key_id);
        let record = self
            .keys
            .get_mut(&key)
            .ok_or(WitnessRegistryError::KeyNotFound)?;
        match record.revoked_at_tree_size {
            Some(existing) if existing <= revoked_at_tree_size => {
                return Err(WitnessRegistryError::KeyAlreadyRevoked);
            }
            _ => {
                record.revoked_at_tree_size = Some(revoked_at_tree_size);
            }
        }
        Ok(())
    }

    /// Verify every signature attached to `checkpoint`, enforcing activation
    /// windows, revocation boundaries, cryptographic signature validity, and a
    /// minimum distinct witness count.
    pub fn verify_checkpoint(
        &self,
        checkpoint: &SignedCheckpointV1,
        verifier: &dyn WitnessVerifier,
        min_distinct_witnesses: usize,
    ) -> Result<CheckpointVerificationV1, CheckpointVerifyError> {
        let body_digest = checkpoint
            .body_digest()
            .map_err(CheckpointVerifyError::InvalidCheckpoint)?;

        let mut verified_witness_ids: Vec<String> = Vec::new();
        for attestation in &checkpoint.signatures {
            let key = (attestation.witness_id.clone(), attestation.key_id);
            let record =
                self.keys
                    .get(&key)
                    .ok_or_else(|| CheckpointVerifyError::UnknownWitnessKey {
                        witness_id: attestation.witness_id.clone(),
                        key_id: attestation.key_id,
                    })?;

            if record.algorithm.wire_tag() != attestation.algorithm.wire_tag() {
                return Err(CheckpointVerifyError::SignatureVerificationFailed {
                    witness_id: attestation.witness_id.clone(),
                    key_id: attestation.key_id,
                    error: WitnessVerifyError::AlgorithmMismatch,
                });
            }
            if checkpoint.tree_size < record.valid_from_tree_size {
                return Err(CheckpointVerifyError::KeyNotYetActive {
                    witness_id: attestation.witness_id.clone(),
                    key_id: attestation.key_id,
                    valid_from_tree_size: record.valid_from_tree_size,
                    checkpoint_tree_size: checkpoint.tree_size,
                });
            }
            if let Some(revoked_at) = record.revoked_at_tree_size
                && checkpoint.tree_size >= revoked_at
            {
                return Err(CheckpointVerifyError::KeyRevoked {
                    witness_id: attestation.witness_id.clone(),
                    key_id: attestation.key_id,
                    revoked_at_tree_size: revoked_at,
                    checkpoint_tree_size: checkpoint.tree_size,
                });
            }

            verifier
                .verify(record, body_digest, &attestation.signature)
                .map_err(|error| CheckpointVerifyError::SignatureVerificationFailed {
                    witness_id: attestation.witness_id.clone(),
                    key_id: attestation.key_id,
                    error,
                })?;

            if !verified_witness_ids.contains(&attestation.witness_id) {
                verified_witness_ids.push(attestation.witness_id.clone());
            }
        }

        if verified_witness_ids.len() < min_distinct_witnesses {
            return Err(CheckpointVerifyError::InsufficientDistinctWitnesses {
                required: min_distinct_witnesses,
                verified: verified_witness_ids.len(),
            });
        }

        Ok(CheckpointVerificationV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            body_digest,
            verified_witness_ids,
        })
    }
}

// ---------------------------------------------------------------------------
// Split-view / equivocation detection
// ---------------------------------------------------------------------------

/// Cryptographic evidence of a transparency-log split view / equivocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SplitViewEvidenceV1 {
    LogIdMismatch {
        expected_log_id: String,
        found_log_id: String,
    },
    SameSizeFork {
        log_id: String,
        tree_size: u64,
        root_a: Digest,
        root_b: Digest,
    },
    MissingConsistencyProof {
        log_id: String,
        old_size: u64,
        new_size: u64,
    },
    InconsistentExtension {
        log_id: String,
        old_size: u64,
        new_size: u64,
        old_root: Digest,
        new_root: Digest,
        error: MerkleProofError,
    },
}

/// Non-forking outcome of comparing or observing checkpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointConsistencyVerdictV1 {
    FirstObserved,
    Identical,
    ConsistentExtension,
    ConsistentHistoricalPrefix,
}

/// Stateless check between two checkpoints for the same log origin.
pub fn check_checkpoint_pair(
    first: &SignedCheckpointV1,
    second: &SignedCheckpointV1,
    consistency_proof: Option<&ConsistencyProofV1>,
) -> Result<CheckpointConsistencyVerdictV1, Box<SplitViewEvidenceV1>> {
    if first.log_id != second.log_id {
        return Err(Box::new(SplitViewEvidenceV1::LogIdMismatch {
            expected_log_id: first.log_id.clone(),
            found_log_id: second.log_id.clone(),
        }));
    }
    if first.tree_size == second.tree_size {
        if ct_eq_digest(first.root_hash, second.root_hash) {
            return Ok(CheckpointConsistencyVerdictV1::Identical);
        }
        return Err(Box::new(SplitViewEvidenceV1::SameSizeFork {
            log_id: first.log_id.clone(),
            tree_size: first.tree_size,
            root_a: first.root_hash,
            root_b: second.root_hash,
        }));
    }

    let (older, newer, verdict) = if first.tree_size < second.tree_size {
        (
            first,
            second,
            CheckpointConsistencyVerdictV1::ConsistentExtension,
        )
    } else {
        (
            second,
            first,
            CheckpointConsistencyVerdictV1::ConsistentHistoricalPrefix,
        )
    };

    let Some(proof) = consistency_proof else {
        return Err(Box::new(SplitViewEvidenceV1::MissingConsistencyProof {
            log_id: older.log_id.clone(),
            old_size: older.tree_size,
            new_size: newer.tree_size,
        }));
    };
    if proof.old_size != older.tree_size || proof.new_size != newer.tree_size {
        return Err(Box::new(SplitViewEvidenceV1::InconsistentExtension {
            log_id: older.log_id.clone(),
            old_size: older.tree_size,
            new_size: newer.tree_size,
            old_root: older.root_hash,
            new_root: newer.root_hash,
            error: MerkleProofError::InvalidTreeSize,
        }));
    }
    verify_consistency_proof(older.root_hash, newer.root_hash, proof).map_err(|error| {
        Box::new(SplitViewEvidenceV1::InconsistentExtension {
            log_id: older.log_id.clone(),
            old_size: older.tree_size,
            new_size: newer.tree_size,
            old_root: older.root_hash,
            new_root: newer.root_hash,
            error,
        })
    })?;
    Ok(verdict)
}

/// Stateful witness-side split-view detector tracking observed checkpoints per log.
#[derive(Debug, Clone, Default)]
pub struct SplitViewDetectorV1 {
    /// Per `log_id`, map from `tree_size -> root_hash`.
    observed: BTreeMap<String, BTreeMap<u64, Digest>>,
}

impl SplitViewDetectorV1 {
    pub fn new() -> Self {
        Self::default()
    }

    /// Observe `checkpoint`, checking for same-size forks against every
    /// previously observed checkpoint and verifying `consistency_proof` against
    /// the latest previously observed anchor when sizes differ.
    pub fn observe(
        &mut self,
        checkpoint: &SignedCheckpointV1,
        consistency_proof: Option<&ConsistencyProofV1>,
    ) -> Result<CheckpointConsistencyVerdictV1, Box<SplitViewEvidenceV1>> {
        let log_map = self.observed.entry(checkpoint.log_id.clone()).or_default();

        if let Some(&existing_root) = log_map.get(&checkpoint.tree_size) {
            if ct_eq_digest(existing_root, checkpoint.root_hash) {
                return Ok(CheckpointConsistencyVerdictV1::Identical);
            }
            return Err(Box::new(SplitViewEvidenceV1::SameSizeFork {
                log_id: checkpoint.log_id.clone(),
                tree_size: checkpoint.tree_size,
                root_a: existing_root,
                root_b: checkpoint.root_hash,
            }));
        }

        let Some((&anchor_size, &anchor_root)) = log_map.iter().next_back() else {
            log_map.insert(checkpoint.tree_size, checkpoint.root_hash);
            return Ok(CheckpointConsistencyVerdictV1::FirstObserved);
        };

        let anchor = SignedCheckpointV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            log_id: checkpoint.log_id.clone(),
            tree_size: anchor_size,
            root_hash: anchor_root,
            signatures: Vec::new(),
        };
        let verdict = check_checkpoint_pair(&anchor, checkpoint, consistency_proof)?;
        log_map.insert(checkpoint.tree_size, checkpoint.root_hash);
        Ok(verdict)
    }

    pub fn observed_sizes(&self, log_id: &str) -> Vec<u64> {
        self.observed
            .get(log_id)
            .map(|m| m.keys().copied().collect())
            .unwrap_or_default()
    }
}

// ---------------------------------------------------------------------------
// Bounded append-only log with compaction
// ---------------------------------------------------------------------------

/// Bounded storage limits for an in-memory or disk-backed transparency log.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TransparencyStorageLimits {
    pub max_total_entries: u64,
    pub max_retained_entries: usize,
    pub max_checkpoints: usize,
}

impl Default for TransparencyStorageLimits {
    fn default() -> Self {
        Self {
            max_total_entries: 1_000_000,
            max_retained_entries: 65_536,
            max_checkpoints: 1024,
        }
    }
}

/// Typed error from transparency log operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransparencyLogError {
    InvalidLogId,
    EntryCompacted { index: u64, retained_from: u64 },
    EntryOutOfRange { index: u64, tree_size: u64 },
    CompactionRequiredForFullHistory { retained_from: u64 },
    InvalidCompactionBound { retain_from: u64, tree_size: u64 },
    Merkle(MerkleProofError),
    InvalidCheckpoint(TransparencyRefusalV1),
}

/// Summary of one log compaction operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactionReportV1 {
    pub evicted_entries: u64,
    pub retained_from: u64,
    pub tree_size: u64,
    pub root_hash: Digest,
}

/// Bounded append-only transparency log over receipt roots.
#[derive(Debug, Clone)]
pub struct TransparencyLogV1 {
    log_id: String,
    limits: TransparencyStorageLimits,
    frontier: CompactFrontierV1,
    retained_from: u64,
    retained_entries: Vec<TransparencyEntryV1>,
    retained_leaf_hashes: Vec<Digest>,
    checkpoints: Vec<SignedCheckpointV1>,
}

impl TransparencyLogV1 {
    pub fn new(
        log_id: impl Into<String>,
        limits: TransparencyStorageLimits,
    ) -> Result<Self, TransparencyLogError> {
        let log_id = log_id.into();
        if !is_valid_tlog_id(&log_id) {
            return Err(TransparencyLogError::InvalidLogId);
        }
        Ok(Self {
            log_id,
            limits,
            frontier: CompactFrontierV1::empty(),
            retained_from: 0,
            retained_entries: Vec::new(),
            retained_leaf_hashes: Vec::new(),
            checkpoints: Vec::new(),
        })
    }

    pub fn log_id(&self) -> &str {
        &self.log_id
    }

    pub const fn tree_size(&self) -> u64 {
        self.frontier.tree_size()
    }

    pub fn root_hash(&self) -> Digest {
        self.frontier.root_hash()
    }

    pub const fn retained_from(&self) -> u64 {
        self.retained_from
    }

    pub fn retained_len(&self) -> usize {
        self.retained_entries.len()
    }

    pub fn frontier(&self) -> &CompactFrontierV1 {
        &self.frontier
    }

    pub fn checkpoints(&self) -> &[SignedCheckpointV1] {
        &self.checkpoints
    }

    pub const fn limits(&self) -> TransparencyStorageLimits {
        self.limits
    }

    /// Append one receipt root to the transparency log under storage limits
    /// and cooperative cancellation (`FL-INV-07`).
    pub fn append(
        &mut self,
        receipt_root: Digest,
        epoch: EpochId,
        mode: Mode,
        declaration_root: ContentRoot,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<TransparencyEntryV1, TransparencyLogError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("transparency log append"));
        }
        let next_index = self.frontier.tree_size();
        if next_index >= self.limits.max_total_entries {
            return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::StructuralBudget {
                    unit: fln_core::diag::StructuralUnit::ProducedNodes,
                },
                allowed: self.limits.max_total_entries,
                observed: next_index.saturating_add(1),
            }));
        }

        let entry = TransparencyEntryV1 {
            log_index: next_index,
            receipt_root,
            epoch,
            mode,
            declaration_root,
        };
        let leaf = entry.leaf_hash();
        self.frontier.push_leaf_hash(leaf);
        self.retained_entries.push(entry.clone());
        self.retained_leaf_hashes.push(leaf);

        // Enforce bounded retention window via automatic head compaction.
        if self.limits.max_retained_entries > 0
            && self.retained_entries.len() > self.limits.max_retained_entries
        {
            let overflow = self.retained_entries.len() - self.limits.max_retained_entries;
            self.retained_entries.drain(0..overflow);
            self.retained_leaf_hashes.drain(0..overflow);
            self.retained_from = self.retained_from.saturating_add(overflow as u64);
        }

        Outcome::Complete(Ok(entry))
    }

    /// Explicitly compact entries strictly before `retain_from`, preserving
    /// exact [`CompactFrontierV1`] root continuity for all future appends.
    pub fn compact_before(
        &mut self,
        retain_from: u64,
    ) -> Result<CompactionReportV1, TransparencyLogError> {
        let tree_size = self.frontier.tree_size();
        if retain_from > tree_size || retain_from < self.retained_from {
            return Err(TransparencyLogError::InvalidCompactionBound {
                retain_from,
                tree_size,
            });
        }
        let drop_count = (retain_from - self.retained_from) as usize;
        if drop_count > 0 {
            self.retained_entries.drain(0..drop_count);
            self.retained_leaf_hashes.drain(0..drop_count);
            self.retained_from = retain_from;
        }
        Ok(CompactionReportV1 {
            evicted_entries: drop_count as u64,
            retained_from: self.retained_from,
            tree_size,
            root_hash: self.root_hash(),
        })
    }

    /// Retrieve a retained entry by `log_index`.
    pub fn entry(&self, index: u64) -> Result<&TransparencyEntryV1, TransparencyLogError> {
        let tree_size = self.tree_size();
        if index >= tree_size {
            return Err(TransparencyLogError::EntryOutOfRange { index, tree_size });
        }
        if index < self.retained_from {
            return Err(TransparencyLogError::EntryCompacted {
                index,
                retained_from: self.retained_from,
            });
        }
        Ok(&self.retained_entries[(index - self.retained_from) as usize])
    }

    /// Build an unsigned checkpoint for the current tree head (ready for
    /// witness signatures).
    pub fn unsigned_checkpoint(&self) -> Result<SignedCheckpointV1, TransparencyLogError> {
        SignedCheckpointV1::build(
            self.log_id.clone(),
            self.tree_size(),
            self.root_hash(),
            Vec::new(),
        )
        .map_err(TransparencyLogError::InvalidCheckpoint)
    }

    /// Record a signed checkpoint in the bounded checkpoint history.
    pub fn record_checkpoint(
        &mut self,
        checkpoint: SignedCheckpointV1,
    ) -> Result<(), TransparencyLogError> {
        checkpoint
            .validate()
            .map_err(TransparencyLogError::InvalidCheckpoint)?;
        if checkpoint.log_id != self.log_id {
            return Err(TransparencyLogError::InvalidLogId);
        }
        self.checkpoints.push(checkpoint);
        if self.limits.max_checkpoints > 0 && self.checkpoints.len() > self.limits.max_checkpoints {
            let overflow = self.checkpoints.len() - self.limits.max_checkpoints;
            self.checkpoints.drain(0..overflow);
        }
        Ok(())
    }

    /// Generate an inclusion proof when full leaf history is retained.
    pub fn inclusion_proof(
        &self,
        leaf_index: u64,
        tree_size: u64,
    ) -> Result<InclusionProofV1, TransparencyLogError> {
        if self.retained_from > 0 {
            return Err(TransparencyLogError::CompactionRequiredForFullHistory {
                retained_from: self.retained_from,
            });
        }
        generate_inclusion_proof(&self.retained_leaf_hashes, leaf_index, tree_size)
            .map_err(TransparencyLogError::Merkle)
    }

    /// Generate a consistency proof between `old_size` and `new_size` when full
    /// leaf history is retained.
    pub fn consistency_proof(
        &self,
        old_size: u64,
        new_size: u64,
    ) -> Result<ConsistencyProofV1, TransparencyLogError> {
        if self.retained_from > 0 {
            return Err(TransparencyLogError::CompactionRequiredForFullHistory {
                retained_from: self.retained_from,
            });
        }
        generate_consistency_proof(&self.retained_leaf_hashes, old_size, new_size)
            .map_err(TransparencyLogError::Merkle)
    }

    /// Export a self-contained offline audit bundle for `leaf_index` against
    /// `checkpoint`, optionally including consistency proof from
    /// `previous_checkpoint`.
    pub fn export_audit_bundle(
        &self,
        leaf_index: u64,
        checkpoint: SignedCheckpointV1,
        previous_checkpoint: Option<SignedCheckpointV1>,
    ) -> Result<TransparencyAuditBundleV1, TransparencyLogError> {
        let entry = self.entry(leaf_index)?.clone();
        let inclusion_proof = self.inclusion_proof(leaf_index, checkpoint.tree_size)?;
        let consistency = match previous_checkpoint {
            Some(prev) => {
                let proof = self.consistency_proof(prev.tree_size, checkpoint.tree_size)?;
                Some((prev, proof))
            }
            None => None,
        };
        TransparencyAuditBundleV1::new(entry, checkpoint, inclusion_proof, consistency)
            .map_err(TransparencyLogError::InvalidCheckpoint)
    }
}

// ---------------------------------------------------------------------------
// Offline audit export bundle
// ---------------------------------------------------------------------------

/// Self-contained offline audit bundle (`SCHEMA_TRANSPARENCY_AUDIT_BUNDLE` v1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransparencyAuditBundleV1 {
    pub entry: TransparencyEntryV1,
    pub checkpoint: SignedCheckpointV1,
    pub inclusion_proof: InclusionProofV1,
    pub consistency: Option<(SignedCheckpointV1, ConsistencyProofV1)>,
}

/// Verified offline audit verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfflineAuditVerdictV1 {
    pub authority: TransparencyAuthorityV1,
    pub receipt_root: Digest,
    pub leaf_index: u64,
    pub tree_size: u64,
    pub verified_witness_ids: Vec<String>,
    pub consistency_verdict: Option<CheckpointConsistencyVerdictV1>,
}

/// Typed failure during offline audit bundle verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OfflineAuditError {
    InvalidBundle(TransparencyRefusalV1),
    InclusionFailed(MerkleProofError),
    CheckpointFailed(CheckpointVerifyError),
    PreviousCheckpointFailed(CheckpointVerifyError),
    SplitView(Box<SplitViewEvidenceV1>),
}

impl TransparencyAuditBundleV1 {
    pub fn new(
        entry: TransparencyEntryV1,
        checkpoint: SignedCheckpointV1,
        inclusion_proof: InclusionProofV1,
        consistency: Option<(SignedCheckpointV1, ConsistencyProofV1)>,
    ) -> Result<Self, TransparencyRefusalV1> {
        let bundle = Self {
            entry,
            checkpoint,
            inclusion_proof,
            consistency,
        };
        bundle.validate()?;
        Ok(bundle)
    }

    pub fn validate(&self) -> Result<(), TransparencyRefusalV1> {
        self.checkpoint.validate()?;
        if self.inclusion_proof.leaf_index != self.entry.log_index
            || self.inclusion_proof.tree_size != self.checkpoint.tree_size
            || self.entry.log_index >= self.checkpoint.tree_size
        {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::EntryIndexOutOfBounds,
                index: self.entry.log_index,
            });
        }
        if self.inclusion_proof.audit_path.len() > MAX_MERKLE_PROOF_DEPTH {
            return Err(TransparencyRefusalV1::InvalidStructure {
                rule: TransparencyRuleV1::ProofTooDeep,
                index: self.inclusion_proof.audit_path.len() as u64,
            });
        }
        if let Some((prev, cproof)) = &self.consistency {
            prev.validate()?;
            if prev.log_id != self.checkpoint.log_id
                || cproof.old_size != prev.tree_size
                || cproof.new_size != self.checkpoint.tree_size
                || prev.tree_size > self.checkpoint.tree_size
            {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::ConsistencySizeOrderInvalid,
                    index: prev.tree_size,
                });
            }
            if cproof.proof_hashes.len() > MAX_MERKLE_PROOF_DEPTH {
                return Err(TransparencyRefusalV1::InvalidStructure {
                    rule: TransparencyRuleV1::ProofTooDeep,
                    index: cproof.proof_hashes.len() as u64,
                });
            }
        }
        Ok(())
    }

    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, TransparencyRefusalV1> {
        self.validate()?;
        let mut writer = CanonWriter::new();
        writer.schema(SCHEMA_TRANSPARENCY_AUDIT_BUNDLE);
        write_entry(&mut writer, &self.entry);
        write_checkpoint_body(&mut writer, &self.checkpoint);
        write_inclusion_proof(&mut writer, &self.inclusion_proof);
        writer.bool(self.consistency.is_some());
        if let Some((prev, cproof)) = &self.consistency {
            write_checkpoint_body(&mut writer, prev);
            write_consistency_proof(&mut writer, cproof);
        }
        Ok(writer.into_bytes())
    }

    pub fn from_canonical_bytes(bytes: &[u8]) -> AuditBundleDecodeOutcomeV1 {
        Self::from_canonical_bytes_budgeted(bytes, DecodeBudget::unlimited())
    }

    pub fn from_canonical_bytes_budgeted(
        bytes: &[u8],
        budget: DecodeBudget,
    ) -> AuditBundleDecodeOutcomeV1 {
        let mut reader = CanonReader::with_budget(bytes, budget);
        macro_rules! read {
            ($expr:expr) => {
                match $expr {
                    Ok(value) => value,
                    Err(error) => {
                        return match reader.exhausted() {
                            Some(exhausted) => Outcome::Inconclusive(exhausted.into_inconclusive()),
                            None => Outcome::Complete(Err(TransparencyRefusalV1::Malformed(error))),
                        };
                    }
                }
            };
        }

        let schema_name = read!(reader.str());
        if schema_name != SCHEMA_TRANSPARENCY_AUDIT_BUNDLE.name {
            return Outcome::Complete(Err(TransparencyRefusalV1::SchemaNameMismatch));
        }
        let version = read!(reader.u16());
        if version != SCHEMA_TRANSPARENCY_AUDIT_BUNDLE.version {
            return Outcome::Complete(Err(TransparencyRefusalV1::UnsupportedVersion {
                seen: version,
            }));
        }

        let entry = read!(read_entry(&mut reader));
        let checkpoint = read!(read_checkpoint_body(&mut reader));
        let inclusion_proof = read!(read_inclusion_proof(&mut reader));
        let has_consistency = read!(reader.bool());
        let consistency = if has_consistency {
            let prev = read!(read_checkpoint_body(&mut reader));
            let cproof = read!(read_consistency_proof(&mut reader));
            Some((prev, cproof))
        } else {
            None
        };
        if let Err(error) = reader.finish() {
            return Outcome::Complete(Err(TransparencyRefusalV1::Malformed(error)));
        }

        let bundle = Self {
            entry,
            checkpoint,
            inclusion_proof,
            consistency,
        };
        match bundle.validate() {
            Ok(()) => Outcome::Complete(Ok(bundle)),
            Err(refusal) => Outcome::Complete(Err(refusal)),
        }
    }

    /// Perform complete offline verification without trusting the log operator:
    /// checks structure, inclusion proof, witness signatures + rotation/revocation,
    /// optional consistency proof, and optional stateful split-view detector.
    pub fn verify_offline(
        &self,
        registry: &WitnessRegistryV1,
        verifier: &dyn WitnessVerifier,
        min_distinct_witnesses: usize,
        detector: Option<&mut SplitViewDetectorV1>,
    ) -> Result<OfflineAuditVerdictV1, OfflineAuditError> {
        self.validate().map_err(OfflineAuditError::InvalidBundle)?;

        verify_inclusion_proof(
            self.entry.leaf_hash(),
            &self.inclusion_proof,
            self.checkpoint.root_hash,
        )
        .map_err(OfflineAuditError::InclusionFailed)?;

        let cp_report = registry
            .verify_checkpoint(&self.checkpoint, verifier, min_distinct_witnesses)
            .map_err(OfflineAuditError::CheckpointFailed)?;

        let consistency_verdict = match &self.consistency {
            Some((prev, cproof)) => {
                registry
                    .verify_checkpoint(prev, verifier, min_distinct_witnesses)
                    .map_err(OfflineAuditError::PreviousCheckpointFailed)?;
                let v = check_checkpoint_pair(prev, &self.checkpoint, Some(cproof))
                    .map_err(OfflineAuditError::SplitView)?;
                Some(v)
            }
            None => None,
        };

        if let Some(det) = detector {
            // Stage detector updates on a clone so any split-view failure leaves
            // the caller's detector completely unchanged (failure-atomic).
            let mut staged = det.clone();
            if let Some((prev, cproof)) = &self.consistency {
                let known = staged.observed_sizes(&self.checkpoint.log_id);
                if known.is_empty() || known.contains(&prev.tree_size) {
                    staged
                        .observe(prev, None)
                        .map_err(OfflineAuditError::SplitView)?;
                }
                staged
                    .observe(&self.checkpoint, Some(cproof))
                    .map_err(OfflineAuditError::SplitView)?;
            } else {
                staged
                    .observe(&self.checkpoint, None)
                    .map_err(OfflineAuditError::SplitView)?;
            }
            *det = staged;
        }

        Ok(OfflineAuditVerdictV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            receipt_root: self.entry.receipt_root,
            leaf_index: self.entry.log_index,
            tree_size: self.checkpoint.tree_size,
            verified_witness_ids: cp_report.verified_witness_ids,
            consistency_verdict,
        })
    }
}

// ---------------------------------------------------------------------------
// Crash-safe persistent transparency log store & recovery
// ---------------------------------------------------------------------------

/// Report produced when opening and recovering a durable transparency log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogRecoveryReportV1 {
    pub recovered_entries: u64,
    pub truncated_tail_bytes: u64,
    pub root_hash: Digest,
    pub checkpoint_verified: bool,
}

/// Typed failure from durable transparency-log storage or recovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogStoreError {
    Log(TransparencyLogError),
    CorruptFrame { offset: u64, reason: &'static str },
    IndexContinuityViolation { expected: u64, found: u64 },
    CorruptCheckpoint(TransparencyRefusalV1),
    CheckpointLogIdMismatch,
    CheckpointAheadOfLog { checkpoint_size: u64, log_size: u64 },
    CheckpointRootMismatch,
    Io(String),
}

/// Read-only inspection summary returned by
/// [`TransparencyLogStoreV1::inspect_read_only`].
///
/// Unlike [`TransparencyLogStoreV1::open_and_recover`], inspection never
/// creates directories, never opens files for writing, and never truncates
/// torn tails on disk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransparencyLogInspectionV1 {
    pub tree_size: u64,
    pub root_hash: Digest,
    pub torn_tail_bytes: u64,
    pub wal_present: bool,
    pub checkpoint_present: bool,
    pub checkpoint_log_id: Option<String>,
    pub checkpoint_tree_size: Option<u64>,
    pub checkpoint_signatures: usize,
    pub checkpoint_verified: bool,
}

/// Crash-safe framed WAL + atomic checkpoint store for [`TransparencyLogV1`].
#[derive(Debug)]
pub struct TransparencyLogStoreV1 {
    dir: PathBuf,
    wal_path: PathBuf,
    checkpoint_path: PathBuf,
    log: TransparencyLogV1,
}

impl TransparencyLogStoreV1 {
    /// Open (or create) a durable transparency log directory, replay all valid
    /// frames, cleanly truncate any torn tail frame at EOF, fail closed on any
    /// mid-log corruption, and verify any persisted checkpoint against the
    /// recovered tree.
    pub fn open_and_recover(
        dir: &Path,
        log_id: impl Into<String>,
        limits: TransparencyStorageLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<(Self, LogRecoveryReportV1), LogStoreError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("transparency log recovery"));
        }
        let log_id = log_id.into();
        let mut log = match TransparencyLogV1::new(log_id.clone(), limits) {
            Ok(l) => l,
            Err(err) => return Outcome::Complete(Err(LogStoreError::Log(err))),
        };
        if let Err(err) = fs::create_dir_all(dir) {
            return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
        }

        let wal_path = dir.join("entries.tlog");
        let checkpoint_path = dir.join("checkpoint.bin");

        let mut truncated_tail_bytes = 0u64;
        let mut wal_valid_len = 0u64;
        let mut prefix_roots: Vec<Digest> = Vec::new();
        prefix_roots.push(empty_tree_root());

        if wal_path.exists() {
            let bytes = match fs::read(&wal_path) {
                Ok(b) => b,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            let mut offset = 0usize;
            while offset < bytes.len() {
                if cancel() {
                    return Outcome::Inconclusive(Inconclusive::cancelled(
                        "transparency log recovery frame loop",
                    ));
                }
                let remaining = bytes.len() - offset;
                // Header is 4-byte magic + 4-byte payload length = 8 bytes.
                if remaining < 8 {
                    let prefix_len = remaining.min(WAL_FRAME_MAGIC.len());
                    if bytes[offset..offset + prefix_len] != WAL_FRAME_MAGIC[..prefix_len] {
                        return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                            offset: offset as u64,
                            reason: "corrupt trailing bytes do not match WAL magic prefix",
                        }));
                    }
                    // Genuine torn tail header at EOF.
                    truncated_tail_bytes = remaining as u64;
                    break;
                }
                let magic = &bytes[offset..offset + 4];
                if magic != WAL_FRAME_MAGIC {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "bad WAL frame magic",
                    }));
                }
                let payload_len = u32::from_le_bytes(
                    bytes[offset + 4..offset + 8]
                        .try_into()
                        .expect("4-byte len"),
                ) as usize;
                // Every canonical TransparencyEntryV1 payload has fixed length
                // `WAL_ENTRY_PAYLOAD_LEN`. Rejecting any other length prevents a
                // 1-bit header flip from masquerading as a torn tail and truncating
                // valid subsequent frames!
                if payload_len != WAL_ENTRY_PAYLOAD_LEN {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "invalid WAL entry payload length",
                    }));
                }
                let frame_len = 8 + WAL_ENTRY_PAYLOAD_LEN + 32;
                if offset + frame_len > bytes.len() {
                    // Genuine torn tail frame at EOF (strictly < 1 full frame).
                    truncated_tail_bytes = (bytes.len() - offset) as u64;
                    break;
                }
                let frame_body = &bytes[offset..offset + 8 + payload_len];
                let expected_mac = wal_frame_digest(frame_body);
                let stored_mac: [u8; 32] = bytes[offset + 8 + payload_len..offset + frame_len]
                    .try_into()
                    .expect("32-byte mac");
                if !ct_eq_digest(expected_mac, Digest(stored_mac)) {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "WAL frame integrity digest mismatch",
                    }));
                }
                let payload = &bytes[offset + 8..offset + 8 + payload_len];
                let mut reader = CanonReader::new(payload);
                let entry = match read_entry(&mut reader).and_then(|e| reader.finish().map(|()| e))
                {
                    Ok(e) => e,
                    Err(_) => {
                        return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                            offset: offset as u64,
                            reason: "malformed canonical entry payload",
                        }));
                    }
                };
                let expected_index = log.tree_size();
                if entry.log_index != expected_index {
                    return Outcome::Complete(Err(LogStoreError::IndexContinuityViolation {
                        expected: expected_index,
                        found: entry.log_index,
                    }));
                }
                match log.append(
                    entry.receipt_root,
                    entry.epoch,
                    entry.mode,
                    entry.declaration_root,
                    cancel,
                ) {
                    Outcome::Complete(Ok(_)) => {
                        prefix_roots.push(log.root_hash());
                    }
                    Outcome::Complete(Err(err)) => {
                        return Outcome::Complete(Err(LogStoreError::Log(err)));
                    }
                    Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                }
                offset += frame_len;
            }
            wal_valid_len = (bytes.len() as u64) - truncated_tail_bytes;
        }

        let mut checkpoint_verified = false;
        if checkpoint_path.exists() {
            let cp_bytes = match fs::read(&checkpoint_path) {
                Ok(b) => b,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            let cp = match SignedCheckpointV1::from_canonical_bytes(&cp_bytes) {
                Outcome::Complete(Ok(cp)) => cp,
                Outcome::Complete(Err(refusal)) => {
                    return Outcome::Complete(Err(LogStoreError::CorruptCheckpoint(refusal)));
                }
                Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            };
            if cp.log_id != log_id {
                return Outcome::Complete(Err(LogStoreError::CheckpointLogIdMismatch));
            }
            if cp.tree_size > log.tree_size() {
                return Outcome::Complete(Err(LogStoreError::CheckpointAheadOfLog {
                    checkpoint_size: cp.tree_size,
                    log_size: log.tree_size(),
                }));
            }
            let expected_root = prefix_roots[cp.tree_size as usize];
            if !ct_eq_digest(cp.root_hash, expected_root) {
                return Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch));
            }
            if let Err(err) = log.record_checkpoint(cp) {
                return Outcome::Complete(Err(LogStoreError::Log(err)));
            }
            checkpoint_verified = true;
        }

        // Only truncate a torn WAL tail AFTER checkpoint verification and final
        // cancellation check succeed, keeping failed recoveries non-destructive.
        if truncated_tail_bytes > 0 {
            if cancel() {
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "transparency log recovery before WAL tail truncation",
                ));
            }
            let file = match OpenOptions::new().write(true).open(&wal_path) {
                Ok(f) => f,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            if let Err(err) = file.set_len(wal_valid_len).and_then(|()| file.sync_all()) {
                return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
            }
        }

        let report = LogRecoveryReportV1 {
            recovered_entries: log.tree_size(),
            truncated_tail_bytes,
            root_hash: log.root_hash(),
            checkpoint_verified,
        };
        let store = Self {
            dir: dir.to_path_buf(),
            wal_path,
            checkpoint_path,
            log,
        };
        Outcome::Complete(Ok((store, report)))
    }

    /// Strictly read-only verification of an existing transparency log
    /// directory. Never creates files or directories, never opens any file for
    /// writing, and never truncates torn tails on disk.
    pub fn inspect_read_only(
        dir: &Path,
        limits: TransparencyStorageLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<TransparencyLogInspectionV1, LogStoreError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("transparency log inspect"));
        }
        match fs::metadata(dir) {
            Ok(m) if m.is_dir() => {}
            Ok(_) => {
                return Outcome::Complete(Err(LogStoreError::Io(format!(
                    "transparency log path is not a directory: {}",
                    dir.display()
                ))));
            }
            Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
        }

        let wal_path = dir.join("entries.tlog");
        let checkpoint_path = dir.join("checkpoint.bin");

        let wal_present = match fs::symlink_metadata(&wal_path) {
            Ok(m) if m.file_type().is_symlink() || !m.is_file() => {
                return Outcome::Complete(Err(LogStoreError::Io(
                    "entries.tlog is not a regular non-symlink file".to_owned(),
                )));
            }
            Ok(_) => true,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => false,
            Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
        };
        let checkpoint_present = match fs::symlink_metadata(&checkpoint_path) {
            Ok(m) if m.file_type().is_symlink() || !m.is_file() => {
                return Outcome::Complete(Err(LogStoreError::Io(
                    "checkpoint.bin is not a regular non-symlink file".to_owned(),
                )));
            }
            Ok(_) => true,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => false,
            Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
        };
        if !wal_present && !checkpoint_present {
            return Outcome::Complete(Err(LogStoreError::Io(format!(
                "no transparency log artifacts (entries.tlog or checkpoint.bin) found in {}",
                dir.display()
            ))));
        }

        let mut log = match TransparencyLogV1::new("fln.inspect.readonly", limits) {
            Ok(l) => l,
            Err(err) => return Outcome::Complete(Err(LogStoreError::Log(err))),
        };
        let mut torn_tail_bytes = 0u64;

        let parsed_cp = if checkpoint_present {
            const MAX_CHECKPOINT_BYTES: u64 = 1024 * 1024;
            let cp_file = match std::fs::File::open(&checkpoint_path) {
                Ok(f) => f,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            let cp_meta = match cp_file.metadata() {
                Ok(m) => m,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            if cp_meta.len() > MAX_CHECKPOINT_BYTES {
                return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                    reason: ResourceReason::StructuralBudget {
                        unit: fln_core::diag::StructuralUnit::ProducedNodes,
                    },
                    allowed: MAX_CHECKPOINT_BYTES,
                    observed: cp_meta.len(),
                }));
            }
            let mut cp_bytes = Vec::new();
            if let Err(err) = std::io::Read::read_to_end(
                &mut std::io::Read::take(cp_file, MAX_CHECKPOINT_BYTES + 1),
                &mut cp_bytes,
            ) {
                return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
            }
            if cp_bytes.len() as u64 > MAX_CHECKPOINT_BYTES {
                return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                    reason: ResourceReason::StructuralBudget {
                        unit: fln_core::diag::StructuralUnit::ProducedNodes,
                    },
                    allowed: MAX_CHECKPOINT_BYTES,
                    observed: cp_bytes.len() as u64,
                }));
            }
            match SignedCheckpointV1::from_canonical_bytes_budgeted(
                &cp_bytes,
                DecodeBudget::new(MAX_CHECKPOINT_BYTES, 100_000),
            ) {
                Outcome::Complete(Ok(cp)) => Some(cp),
                Outcome::Complete(Err(refusal)) => {
                    return Outcome::Complete(Err(LogStoreError::CorruptCheckpoint(refusal)));
                }
                Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            }
        } else {
            None
        };
        let checkpoint_target_size = parsed_cp.as_ref().map(|cp| cp.tree_size);
        let mut checkpoint_expected_root = if checkpoint_target_size == Some(0) {
            Some(empty_tree_root())
        } else {
            None
        };

        if wal_present {
            let frame_len_u64 = (8 + WAL_ENTRY_PAYLOAD_LEN + 32) as u64;
            let max_wal_bytes = limits
                .max_total_entries
                .saturating_mul(frame_len_u64)
                .saturating_add(frame_len_u64);
            let file = match std::fs::File::open(&wal_path) {
                Ok(f) => f,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            let meta = match file.metadata() {
                Ok(m) => m,
                Err(err) => return Outcome::Complete(Err(LogStoreError::Io(err.to_string()))),
            };
            if meta.len() > max_wal_bytes {
                return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                    reason: ResourceReason::StructuralBudget {
                        unit: fln_core::diag::StructuralUnit::ProducedNodes,
                    },
                    allowed: max_wal_bytes,
                    observed: meta.len(),
                }));
            }
            let mut bytes = Vec::new();
            if let Err(err) = std::io::Read::read_to_end(
                &mut std::io::Read::take(file, max_wal_bytes + 1),
                &mut bytes,
            ) {
                return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
            }
            if bytes.len() as u64 > max_wal_bytes {
                return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                    reason: ResourceReason::StructuralBudget {
                        unit: fln_core::diag::StructuralUnit::ProducedNodes,
                    },
                    allowed: max_wal_bytes,
                    observed: bytes.len() as u64,
                }));
            }

            let mut offset = 0usize;
            while offset < bytes.len() {
                if cancel() {
                    return Outcome::Inconclusive(Inconclusive::cancelled(
                        "transparency log inspect frame loop",
                    ));
                }
                let remaining = bytes.len() - offset;
                if remaining < 8 {
                    let prefix_len = remaining.min(WAL_FRAME_MAGIC.len());
                    if bytes[offset..offset + prefix_len] != WAL_FRAME_MAGIC[..prefix_len] {
                        return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                            offset: offset as u64,
                            reason: "corrupt trailing bytes do not match WAL magic prefix",
                        }));
                    }
                    torn_tail_bytes = remaining as u64;
                    break;
                }
                if bytes[offset..offset + 4] != WAL_FRAME_MAGIC {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "bad WAL frame magic",
                    }));
                }
                let payload_len = u32::from_le_bytes(
                    bytes[offset + 4..offset + 8]
                        .try_into()
                        .expect("4-byte len"),
                ) as usize;
                if payload_len != WAL_ENTRY_PAYLOAD_LEN {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "invalid WAL entry payload length",
                    }));
                }
                let frame_len = 8 + WAL_ENTRY_PAYLOAD_LEN + 32;
                if offset + frame_len > bytes.len() {
                    torn_tail_bytes = (bytes.len() - offset) as u64;
                    break;
                }
                let frame_body = &bytes[offset..offset + 8 + payload_len];
                let expected_mac = wal_frame_digest(frame_body);
                let stored_mac: [u8; 32] = bytes[offset + 8 + payload_len..offset + frame_len]
                    .try_into()
                    .expect("32-byte mac");
                if !ct_eq_digest(expected_mac, Digest(stored_mac)) {
                    return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                        offset: offset as u64,
                        reason: "WAL frame integrity digest mismatch",
                    }));
                }
                let payload = &bytes[offset + 8..offset + 8 + payload_len];
                let mut reader = CanonReader::new(payload);
                let entry = match read_entry(&mut reader).and_then(|e| reader.finish().map(|()| e))
                {
                    Ok(e) => e,
                    Err(_) => {
                        return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                            offset: offset as u64,
                            reason: "malformed canonical entry payload",
                        }));
                    }
                };
                let expected_index = log.tree_size();
                if entry.log_index != expected_index {
                    return Outcome::Complete(Err(LogStoreError::IndexContinuityViolation {
                        expected: expected_index,
                        found: entry.log_index,
                    }));
                }
                match log.append(
                    entry.receipt_root,
                    entry.epoch,
                    entry.mode,
                    entry.declaration_root,
                    cancel,
                ) {
                    Outcome::Complete(Ok(_)) => {
                        if checkpoint_target_size == Some(log.tree_size()) {
                            checkpoint_expected_root = Some(log.root_hash());
                        }
                    }
                    Outcome::Complete(Err(err)) => {
                        return Outcome::Complete(Err(LogStoreError::Log(err)));
                    }
                    Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                }
                offset += frame_len;
            }
        }

        let mut checkpoint_log_id = None;
        let mut checkpoint_tree_size = None;
        let mut checkpoint_signatures = 0usize;
        let mut checkpoint_verified = false;
        if let Some(cp) = parsed_cp {
            if cp.tree_size > log.tree_size() {
                return Outcome::Complete(Err(LogStoreError::CheckpointAheadOfLog {
                    checkpoint_size: cp.tree_size,
                    log_size: log.tree_size(),
                }));
            }
            match checkpoint_expected_root {
                Some(expected_root) if ct_eq_digest(cp.root_hash, expected_root) => {}
                _ => return Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch)),
            }
            checkpoint_log_id = Some(cp.log_id);
            checkpoint_tree_size = Some(cp.tree_size);
            checkpoint_signatures = cp.signatures.len();
            checkpoint_verified = true;
        }

        Outcome::Complete(Ok(TransparencyLogInspectionV1 {
            tree_size: log.tree_size(),
            root_hash: log.root_hash(),
            torn_tail_bytes,
            wal_present,
            checkpoint_present,
            checkpoint_log_id,
            checkpoint_tree_size,
            checkpoint_signatures,
            checkpoint_verified,
        }))
    }

    pub fn log(&self) -> &TransparencyLogV1 {
        &self.log
    }

    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    pub fn checkpoint_path(&self) -> &Path {
        &self.checkpoint_path
    }

    /// Durably append one receipt root to the WAL and update in-memory state.
    pub fn append_durable(
        &mut self,
        receipt_root: Digest,
        epoch: EpochId,
        mode: Mode,
        declaration_root: ContentRoot,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<TransparencyEntryV1, LogStoreError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("durable log append"));
        }
        let next_index = self.log.tree_size();
        if next_index >= self.log.limits.max_total_entries {
            return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::StructuralBudget {
                    unit: fln_core::diag::StructuralUnit::ProducedNodes,
                },
                allowed: self.log.limits.max_total_entries,
                observed: next_index.saturating_add(1),
            }));
        }

        let candidate = TransparencyEntryV1 {
            log_index: next_index,
            receipt_root,
            epoch,
            mode,
            declaration_root,
        };
        let mut payload_writer = CanonWriter::new();
        write_entry(&mut payload_writer, &candidate);
        let payload = payload_writer.into_bytes();
        let Ok(payload_len) = u32::try_from(payload.len()) else {
            return Outcome::Complete(Err(LogStoreError::CorruptFrame {
                offset: 0,
                reason: "entry payload exceeds u32 frame limit",
            }));
        };

        let mut frame = Vec::with_capacity(8 + payload.len() + 32);
        frame.extend_from_slice(&WAL_FRAME_MAGIC);
        frame.extend_from_slice(&payload_len.to_le_bytes());
        frame.extend_from_slice(&payload);
        let mac = wal_frame_digest(&frame);
        frame.extend_from_slice(&mac.0);

        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "durable log append before WAL write",
            ));
        }

        let write_res = (|| -> std::io::Result<()> {
            let mut file = OpenOptions::new()
                .create(true)
                .append(true)
                .open(&self.wal_path)?;
            file.write_all(&frame)?;
            file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
        }

        // Once the frame is durably synced to the WAL on disk, commit it to
        // in-memory state unconditionally so disk and memory cannot desync.
        match self
            .log
            .append(receipt_root, epoch, mode, declaration_root, &mut || false)
        {
            Outcome::Complete(Ok(entry)) => Outcome::Complete(Ok(entry)),
            Outcome::Complete(Err(err)) => Outcome::Complete(Err(LogStoreError::Log(err))),
            Outcome::Inconclusive(inc) => Outcome::Inconclusive(inc),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        }
    }

    /// Atomically persist a signed checkpoint to `checkpoint.bin`.
    pub fn persist_checkpoint(
        &mut self,
        checkpoint: SignedCheckpointV1,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<(), LogStoreError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("checkpoint persist"));
        }
        if checkpoint.log_id != self.log.log_id {
            return Outcome::Complete(Err(LogStoreError::CheckpointLogIdMismatch));
        }
        if checkpoint.tree_size > self.log.tree_size() {
            return Outcome::Complete(Err(LogStoreError::CheckpointAheadOfLog {
                checkpoint_size: checkpoint.tree_size,
                log_size: self.log.tree_size(),
            }));
        }
        if checkpoint.tree_size == self.log.tree_size() {
            if !ct_eq_digest(checkpoint.root_hash, self.log.root_hash()) {
                return Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch));
            }
        } else if self.log.retained_from == 0 {
            let historical_root = compute_merkle_root(
                &self.log.retained_leaf_hashes[..checkpoint.tree_size as usize],
            );
            if !ct_eq_digest(checkpoint.root_hash, historical_root) {
                return Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch));
            }
        } else {
            // Historical root cannot be verified after compaction; fail closed.
            return Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch));
        }
        let bytes = match checkpoint.to_canonical_bytes() {
            Ok(b) => b,
            Err(err) => return Outcome::Complete(Err(LogStoreError::CorruptCheckpoint(err))),
        };

        let seq = CHECKPOINT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging_path = self.dir.join(format!(
            ".checkpoint.staging.{}.{seq}.tmp",
            std::process::id()
        ));
        let write_res = (|| -> std::io::Result<()> {
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&staging_path)?;
            file.write_all(&bytes)?;
            file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
        }
        if cancel() {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "checkpoint persist before atomic commit",
            ));
        }
        if let Err(err) = fs::rename(&staging_path, &self.checkpoint_path) {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Complete(Err(LogStoreError::Io(err.to_string())));
        }
        if let Err(err) = self.log.record_checkpoint(checkpoint) {
            return Outcome::Complete(Err(LogStoreError::Log(err)));
        }
        Outcome::Complete(Ok(()))
    }
}

fn wal_frame_digest(frame_without_mac: &[u8]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::TransparencyLeaf);
    hasher.update(b"fln.tlog.wal-frame/1\0");
    hasher.update(frame_without_mac);
    hasher.finalize()
}

// ---------------------------------------------------------------------------
// Internal validation & canonical serialization helpers
// ---------------------------------------------------------------------------

fn is_valid_tlog_id(s: &str) -> bool {
    !s.is_empty() && s.len() <= MAX_TLOG_IDENTIFIER_BYTES && s.bytes().all(|b| b.is_ascii_graphic())
}

fn write_digest(writer: &mut CanonWriter, digest: Digest) {
    writer.bytes(&digest.0);
}

fn read_digest(reader: &mut CanonReader<'_>) -> Result<Digest, CanonError> {
    let raw = reader.bytes()?;
    let arr: [u8; 32] = raw
        .try_into()
        .map_err(|_| reader.reject("digest must be 32 bytes"))?;
    reader.charge_node()?;
    Ok(Digest(arr))
}

fn write_mode(writer: &mut CanonWriter, mode: Mode) {
    let tag = match mode {
        Mode::Faithful => 0,
        Mode::Sound => 1,
        Mode::Frontier => 2,
    };
    writer.u8(tag);
}

fn read_mode(reader: &mut CanonReader<'_>) -> Result<Mode, CanonError> {
    match reader.u8()? {
        0 => Ok(Mode::Faithful),
        1 => Ok(Mode::Sound),
        2 => Ok(Mode::Frontier),
        _ => Err(reader.reject("unknown mode tag")),
    }
}

fn write_u128(writer: &mut CanonWriter, val: u128) {
    writer.u64(val as u64);
    writer.u64((val >> 64) as u64);
}

fn read_u128(reader: &mut CanonReader<'_>) -> Result<u128, CanonError> {
    let lo = u128::from(reader.u64()?);
    let hi = u128::from(reader.u64()?);
    Ok(lo | (hi << 64))
}

fn write_entry(writer: &mut CanonWriter, entry: &TransparencyEntryV1) {
    writer.u64(entry.log_index);
    write_digest(writer, entry.receipt_root);
    write_u128(writer, entry.epoch.get());
    write_mode(writer, entry.mode);
    writer.bytes(&entry.declaration_root.bytes());
}

fn read_entry(reader: &mut CanonReader<'_>) -> Result<TransparencyEntryV1, CanonError> {
    let log_index = reader.u64()?;
    let receipt_root = read_digest(reader)?;
    let epoch = EpochId::new(read_u128(reader)?);
    let mode = read_mode(reader)?;
    let declaration_root = ContentRoot::new(read_digest(reader)?.0);
    reader.charge_node()?;
    Ok(TransparencyEntryV1 {
        log_index,
        receipt_root,
        epoch,
        mode,
        declaration_root,
    })
}

fn write_checkpoint_body(writer: &mut CanonWriter, cp: &SignedCheckpointV1) {
    writer.str(&cp.log_id);
    writer.u64(cp.tree_size);
    write_digest(writer, cp.root_hash);
    writer.u64(cp.signatures.len() as u64);
    for sig in &cp.signatures {
        writer.str(&sig.witness_id);
        write_digest(writer, sig.key_id);
        writer.u8(sig.algorithm.wire_tag());
        writer.bytes(&sig.signature);
    }
}

fn read_bounded_tlog_str(reader: &mut CanonReader<'_>) -> Result<String, CanonError> {
    let s = reader.str()?;
    if s.len() > MAX_TLOG_IDENTIFIER_BYTES {
        return Err(reader.reject("transparency identifier exceeds maximum byte length"));
    }
    Ok(s.to_owned())
}

fn read_checkpoint_body(reader: &mut CanonReader<'_>) -> Result<SignedCheckpointV1, CanonError> {
    let log_id = read_bounded_tlog_str(reader)?;
    let tree_size = reader.u64()?;
    let root_hash = read_digest(reader)?;
    let sig_count = reader.u64()?;
    if sig_count > MAX_CHECKPOINT_WITNESSES as u64 {
        return Err(reader.reject("too many checkpoint witness signatures"));
    }
    let mut signatures = Vec::with_capacity((sig_count as usize).min(16));
    for _ in 0..sig_count {
        let witness_id = read_bounded_tlog_str(reader)?;
        let key_id = read_digest(reader)?;
        let algorithm = WitnessAlgorithmV1::from_wire_tag(reader.u8()?)
            .ok_or_else(|| reader.reject("unknown witness algorithm tag"))?;
        let raw_sig = reader.bytes()?;
        if raw_sig.len() > MAX_WITNESS_BLOB_BYTES {
            return Err(reader.reject("witness signature exceeds maximum byte length"));
        }
        let signature = raw_sig.to_vec();
        reader.charge_node()?;
        signatures.push(WitnessSignatureV1 {
            witness_id,
            key_id,
            algorithm,
            signature,
        });
    }
    reader.charge_node()?;
    Ok(SignedCheckpointV1 {
        authority: TransparencyAuthorityV1::HistoryAttestationOnly,
        log_id,
        tree_size,
        root_hash,
        signatures,
    })
}

fn write_inclusion_proof(writer: &mut CanonWriter, proof: &InclusionProofV1) {
    writer.u64(proof.leaf_index);
    writer.u64(proof.tree_size);
    writer.u64(proof.audit_path.len() as u64);
    for &h in &proof.audit_path {
        write_digest(writer, h);
    }
}

fn read_inclusion_proof(reader: &mut CanonReader<'_>) -> Result<InclusionProofV1, CanonError> {
    let leaf_index = reader.u64()?;
    let tree_size = reader.u64()?;
    let len = reader.u64()?;
    if len > MAX_MERKLE_PROOF_DEPTH as u64 {
        return Err(reader.reject("inclusion proof exceeds max depth"));
    }
    let mut audit_path = Vec::with_capacity(len as usize);
    for _ in 0..len {
        audit_path.push(read_digest(reader)?);
    }
    reader.charge_node()?;
    Ok(InclusionProofV1 {
        leaf_index,
        tree_size,
        audit_path,
    })
}

fn write_consistency_proof(writer: &mut CanonWriter, proof: &ConsistencyProofV1) {
    writer.u64(proof.old_size);
    writer.u64(proof.new_size);
    writer.u64(proof.proof_hashes.len() as u64);
    for &h in &proof.proof_hashes {
        write_digest(writer, h);
    }
}

fn read_consistency_proof(reader: &mut CanonReader<'_>) -> Result<ConsistencyProofV1, CanonError> {
    let old_size = reader.u64()?;
    let new_size = reader.u64()?;
    let len = reader.u64()?;
    if len > MAX_MERKLE_PROOF_DEPTH as u64 {
        return Err(reader.reject("consistency proof exceeds max depth"));
    }
    let mut proof_hashes = Vec::with_capacity(len as usize);
    for _ in 0..len {
        proof_hashes.push(read_digest(reader)?);
    }
    reader.charge_node()?;
    Ok(ConsistencyProofV1 {
        old_size,
        new_size,
        proof_hashes,
    })
}

#[cfg(test)]
mod ed25519_witness_tests {
    use super::*;

    #[test]
    fn ed25519_checkpoint_sign_and_public_key_only_verify_roundtrip() {
        let mut ring = Ed25519WitnessRing::new();
        let seed_a = [0x11u8; 32];
        let seed_b = [0x22u8; 32];
        let rec_a = ring.register_seed("witness-alpha", seed_a, 1);
        let rec_b = ring.register_seed("witness-beta", seed_b, 1);

        let mut registry = WitnessRegistryV1::default();
        registry.register_key(rec_a.clone()).unwrap();
        registry.register_key(rec_b.clone()).unwrap();

        let mut cp = SignedCheckpointV1 {
            authority: TransparencyAuthorityV1::HistoryAttestationOnly,
            log_id: "fln.tlog.main".to_owned(),
            tree_size: 4,
            root_hash: hash(Domain::TransparencyNode, b"root-4"),
            signatures: Vec::new(),
        };
        let sig_a = ring
            .sign_checkpoint("witness-alpha", rec_a.key_id, &cp)
            .expect("sign alpha");
        let sig_b = ring
            .sign_checkpoint("witness-beta", rec_b.key_id, &cp)
            .expect("sign beta");
        cp.signatures.push(sig_a);
        cp.signatures.push(sig_b);

        // Public-key-only verification with ZERO private seed material!
        let verified = registry
            .verify_checkpoint(&cp, &Ed25519WitnessVerifier::new(), 2)
            .expect("2 distinct Ed25519 witnesses verify cleanly");
        assert_eq!(verified.verified_witness_ids.len(), 2);

        // Flip 1 bit in signature -> MUST fail!
        let mut forged = cp.clone();
        forged.signatures[0].signature[10] ^= 0x80;
        assert!(
            registry
                .verify_checkpoint(&forged, &Ed25519WitnessVerifier::new(), 2)
                .is_err()
        );

        // Tamper root_hash -> MUST fail!
        let mut tampered_root = cp;
        tampered_root.root_hash = hash(Domain::TransparencyNode, b"split-view-root");
        assert!(
            registry
                .verify_checkpoint(&tampered_root, &Ed25519WitnessVerifier::new(), 1)
                .is_err()
        );
    }
}
