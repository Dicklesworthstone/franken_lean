//! Pre-Committed Bounded Symbol-Schedule Merkle-Chunk Proofs of Retrievability (`PoR`) for
//! `atp` RaptorQ WAN CAS federation (`U8`, Alien `AG-06`, §1.1 + §11.10 + §11.13).
//!
//! # Cryptographic Soundness & Second-Preimage Defense
//! Because CAS blobs in `fln-ledger` are immutable at publish time, the publisher generates a
//! deterministic bounded symbol manifest of $N = K + R_{\max}$ symbols ($K$ source symbols
//! $\text{ESI} \in [0, K)$ plus $R_{\max}$ precomputed canonical repair symbols
//! $\text{ESI} \in [K, K + R_{\max})$) and commits one BLAKE3 Merkle tree over all $N$ leaves
//! (`symbol_merkle_root`).
//!
//! Leaf digests (`0x00 || esi || len || chunk`) and internal node digests (`0x01 || left || right`)
//! use strictly disjoint domain-keyed BLAKE3 contexts so no Byzantine peer can ever confuse an
//! internal node concatenation with a leaf payload (CVE-2012-2459 defense).
//!
//! # Zero-Block Decoupling from `gtxv.35`
//! Operates over a clean slice/trait seam (`verify_symbol_por`, [`FountainSymbolAuth`]) with zero
//! dependency on the external `atp` crate, while plugging directly into `gtxv.35`'s receiver.
//! Tracks peer corruption via `franken-decision` (`crate::decision_contracts`) and trips
//! deterministic HTTPS/local CAS fallback whenever corruption exceeds `40%` (or when
//! `--cache-transport https` instant rollback is set).

use std::collections::BTreeMap;

use fln_hash::domain::{Digest, Domain, DomainHasher};
use franken_decision::{DecisionOutcome, FallbackPolicy, Posterior};
use franken_evidence::EvidenceLedger;

use crate::decision_contracts::{
    PolicyMode, TwoStateLossContract, deterministic_eval_context, evaluate_with_evidence,
};

const POR_SUBDOMAIN_TAG: &[u8] = b"fln-atp-por/1\0";
const LEAF_DOMAIN_TAG: u8 = 0x00;
const INTERNAL_DOMAIN_TAG: u8 = 0x01;

/// Maximum symbols supported by the built-in GF(256) Cauchy systematic encoder (`K + R_max <= 255`).
pub const MAX_BOUNDED_SYMBOLS: usize = 255;

/// Corruption fraction threshold above which `franken-decision` engages HTTPS/local CAS fallback.
pub const BYZANTINE_FALLBACK_THRESHOLD: f64 = 0.40;

/// Typed transport override supporting `--cache-transport https` instant rollback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheTransportPolicy {
    /// Adaptive `atp` fountain transport guarded by Merkle PoR + `franken-decision`.
    AtpAdaptive,
    /// Instant rollback (`--cache-transport https`): bypass `atp` and fetch via deterministic HTTPS/CAS.
    HttpsOnly,
}

/// Transport decision emitted by [`AtpRepairGuard`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransportAction {
    ContinueAtpFountain,
    FallbackHttpsCas,
}

/// Typed PoR verification refusal (pre-decode rejection).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PorError {
    EmptySchedule,
    OutOfRangeEsi {
        esi: u32,
        symbol_count: u32,
    },
    MalformedProofPath {
        expected_len: usize,
        actual_len: usize,
    },
    RootMismatch {
        esi: u32,
    },
    DuplicateSymbol {
        esi: u32,
    },
    InsufficientAuthenticSymbols {
        have: usize,
        need: usize,
    },
    BlobContentHashMismatch {
        expected: Digest,
        actual: Digest,
    },
    ScheduleTooLarge {
        requested: usize,
        max: usize,
    },
}

/// One step in an $O(\log_2 N)$ Merkle inclusion proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MerkleProofStep {
    pub sibling: Digest,
    /// `true` iff `sibling` is the RIGHT child (`H(0x01 || cur || sibling)`),
    /// `false` iff `sibling` is the LEFT child (`H(0x01 || sibling || cur)`).
    pub sibling_is_right: bool,
}

/// Trait seam allowing any `atp` fountain receiver (`gtxv.35`) to authenticate symbols pre-decode.
pub trait FountainSymbolAuth {
    fn verify_symbol(
        &self,
        esi: u32,
        chunk_bytes: &[u8],
        merkle_path: &[MerkleProofStep],
    ) -> Result<(), PorError>;
}

/// Immutable CAS symbol-schedule manifest committed at publish time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundedSymbolManifest {
    pub blob_len: usize,
    pub symbol_size: usize,
    pub source_symbols_k: u32,
    pub repair_symbols_r_max: u32,
    pub total_symbols_n: u32,
    pub symbol_merkle_root: Digest,
    pub blob_blake3: Digest,
}

impl BoundedSymbolManifest {
    pub const fn expected_proof_depth(&self, esi: u32) -> usize {
        expected_merkle_path_len(esi, self.total_symbols_n)
    }
}

impl FountainSymbolAuth for BoundedSymbolManifest {
    fn verify_symbol(
        &self,
        esi: u32,
        chunk_bytes: &[u8],
        merkle_path: &[MerkleProofStep],
    ) -> Result<(), PorError> {
        verify_symbol_por(
            esi,
            self.total_symbols_n,
            chunk_bytes,
            merkle_path,
            self.symbol_merkle_root,
        )
    }
}

/// One transmitted source or repair symbol packet with its $O(\log_2 N)$ Merkle PoR path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedSymbolPacket {
    pub esi: u32,
    pub chunk_bytes: Vec<u8>,
    pub merkle_path: Vec<MerkleProofStep>,
}

/// Domain-separated leaf hash (`0x00 || esi.to_le_bytes() || len.to_le_bytes() || chunk`)
/// keyed under `Domain::TransparencyLeaf`.
pub fn merkle_leaf_digest(esi: u32, chunk_bytes: &[u8]) -> Digest {
    let mut h = DomainHasher::new(Domain::TransparencyLeaf);
    h.update(POR_SUBDOMAIN_TAG);
    h.update(&[LEAF_DOMAIN_TAG]);
    h.update(&esi.to_le_bytes());
    h.update(&(chunk_bytes.len() as u64).to_le_bytes());
    h.update(chunk_bytes);
    h.finalize()
}

/// Domain-separated internal node hash (`0x01 || left || right`)
/// keyed under `Domain::TransparencyNode`.
pub fn merkle_internal_digest(left: Digest, right: Digest) -> Digest {
    let mut h = DomainHasher::new(Domain::TransparencyNode);
    h.update(POR_SUBDOMAIN_TAG);
    h.update(&[INTERNAL_DOMAIN_TAG]);
    h.update(&left.0);
    h.update(&right.0);
    h.finalize()
}

/// Full CAS blob content hash (independent post-reconstruction integrity check).
pub fn cas_blob_digest(blob: &[u8]) -> Digest {
    let mut h = DomainHasher::new(Domain::ArtifactProduct);
    h.update(POR_SUBDOMAIN_TAG);
    h.update(&(blob.len() as u64).to_le_bytes());
    h.update(blob);
    h.finalize()
}

/// Compute exact expected Merkle proof step count for leaf `esi` in an `N`-leaf tree
/// (where odd trailing nodes at any level are promoted without duplicating siblings).
pub const fn expected_merkle_path_len(esi: u32, total_symbols: u32) -> usize {
    if total_symbols <= 1 || esi >= total_symbols {
        return 0;
    }
    let mut idx = esi as usize;
    let mut level_len = total_symbols as usize;
    let mut steps = 0usize;
    while level_len > 1 {
        let pair_start = idx & !1usize;
        if pair_start + 1 < level_len {
            steps += 1;
        }
        idx >>= 1;
        level_len = level_len.div_ceil(2);
    }
    steps
}

/// Pre-committed Merkle tree over `N = K + R_max` symbol payloads.
#[derive(Debug, Clone)]
pub struct PrecommittedMerkleTree {
    levels: Vec<Vec<Digest>>,
    total_symbols: u32,
}

impl PrecommittedMerkleTree {
    pub fn build(symbols: &[Vec<u8>]) -> Result<Self, PorError> {
        if symbols.is_empty() {
            return Err(PorError::EmptySchedule);
        }
        let mut leaves = Vec::with_capacity(symbols.len());
        for (esi, chunk) in symbols.iter().enumerate() {
            leaves.push(merkle_leaf_digest(esi as u32, chunk));
        }
        let mut levels = vec![leaves];
        while levels.last().expect("non-empty").len() > 1 {
            let prev = levels.last().expect("non-empty");
            let mut next = Vec::with_capacity(prev.len().div_ceil(2));
            let mut i = 0;
            while i < prev.len() {
                if i + 1 < prev.len() {
                    next.push(merkle_internal_digest(prev[i], prev[i + 1]));
                } else {
                    // Promote odd trailing node without duplicating it (prevents CVE-2012-2459).
                    next.push(prev[i]);
                }
                i += 2;
            }
            levels.push(next);
        }
        Ok(Self {
            levels,
            total_symbols: symbols.len() as u32,
        })
    }

    pub fn root(&self) -> Digest {
        self.levels
            .last()
            .and_then(|l| l.first())
            .copied()
            .expect("non-empty tree")
    }

    /// Expose a pair of sibling child digests at level 0 (for second-preimage negative tests!).
    pub fn level0_pair(&self) -> Option<(Digest, Digest)> {
        let leaves = self.levels.first()?;
        if leaves.len() >= 2 {
            Some((leaves[0], leaves[1]))
        } else {
            None
        }
    }

    /// Generate the $O(\log_2 N)$ Merkle inclusion proof for symbol `esi`.
    pub fn proof_for(&self, esi: u32) -> Result<Vec<MerkleProofStep>, PorError> {
        if esi >= self.total_symbols {
            return Err(PorError::OutOfRangeEsi {
                esi,
                symbol_count: self.total_symbols,
            });
        }
        let mut path = Vec::new();
        let mut idx = esi as usize;
        for level in &self.levels {
            if level.len() <= 1 {
                break;
            }
            if idx % 2 == 0 {
                if idx + 1 < level.len() {
                    path.push(MerkleProofStep {
                        sibling: level[idx + 1],
                        sibling_is_right: true,
                    });
                }
            } else {
                path.push(MerkleProofStep {
                    sibling: level[idx - 1],
                    sibling_is_right: false,
                });
            }
            idx >>= 1;
        }
        Ok(path)
    }
}

/// Core stateless $O(\log_2 N)$ pre-decode PoR verifier over raw slice inputs.
///
/// Rejects:
/// - Any out-of-range dynamic symbol (`esi >= symbol_count`),
/// - Any truncated/padded Merkle path length mismatch,
/// - Any internal-node-as-leaf second-preimage forgery (`0x00` vs `0x01` domain separation),
/// - Any bit-flipped chunk, wrong ESI, or tampered sibling hash.
pub fn verify_symbol_por(
    esi: u32,
    symbol_count: u32,
    chunk_bytes: &[u8],
    merkle_path: &[MerkleProofStep],
    expected_root: Digest,
) -> Result<(), PorError> {
    if symbol_count == 0 {
        return Err(PorError::EmptySchedule);
    }
    if esi >= symbol_count {
        return Err(PorError::OutOfRangeEsi { esi, symbol_count });
    }
    let expected_len = expected_merkle_path_len(esi, symbol_count);
    if merkle_path.len() != expected_len {
        return Err(PorError::MalformedProofPath {
            expected_len,
            actual_len: merkle_path.len(),
        });
    }

    let mut cur = merkle_leaf_digest(esi, chunk_bytes);
    let mut idx = esi as usize;
    let mut level_len = symbol_count as usize;
    let mut step_iter = merkle_path.iter();

    while level_len > 1 {
        let pair_start = idx & !1usize;
        if pair_start + 1 < level_len {
            let step = step_iter.next().ok_or(PorError::MalformedProofPath {
                expected_len,
                actual_len: merkle_path.len(),
            })?;
            let expected_sibling_right = (idx & 1) == 0;
            if step.sibling_is_right != expected_sibling_right {
                return Err(PorError::RootMismatch { esi });
            }
            cur = if expected_sibling_right {
                merkle_internal_digest(cur, step.sibling)
            } else {
                merkle_internal_digest(step.sibling, cur)
            };
        }
        idx >>= 1;
        level_len = level_len.div_ceil(2);
    }

    if cur == expected_root {
        Ok(())
    } else {
        Err(PorError::RootMismatch { esi })
    }
}

// ---------------------------------------------------------------------------
// Minimal pure-Rust GF(256) systematic + Cauchy erasure encoder/decoder
// (poly x^8 + x^4 + x^3 + x^2 + 1 = 0x11D; ANY K of N = K + R_max symbols recover!)
// ---------------------------------------------------------------------------

const GF256_POLY: u16 = 0x11D;

#[inline]
fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= (GF256_POLY & 0xFF) as u8;
        }
        b >>= 1;
    }
    p
}

fn gf_pow(mut base: u8, mut exp: u8) -> u8 {
    let mut acc = 1u8;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = gf_mul(acc, base);
        }
        base = gf_mul(base, base);
        exp >>= 1;
    }
    acc
}

#[inline]
fn gf_inv(a: u8) -> u8 {
    debug_assert_ne!(a, 0);
    // In GF(2^8)*, a^(254) = a^(-1).
    gf_pow(a, 254)
}

/// Cauchy encoding row for `esi` over `K` source symbols (`esi < K` is systematic unit vector;
/// `esi >= K` has `row[j] = inv(esi ^ j)` in `GF(256)` — every `K×K` submatrix is invertible!).
fn cauchy_row(esi: usize, k: usize) -> Vec<u8> {
    let mut row = vec![0u8; k];
    if esi < k {
        row[esi] = 1;
    } else {
        for (j, cell) in row.iter_mut().enumerate() {
            let x = (esi as u8) ^ (j as u8);
            *cell = gf_inv(x);
        }
    }
    row
}

/// Publisher-side pre-committed schedule containing all `N = K + R_max` symbols + Merkle tree.
#[derive(Debug, Clone)]
pub struct PrecommittedSchedule {
    pub manifest: BoundedSymbolManifest,
    pub tree: PrecommittedMerkleTree,
    pub symbols: Vec<Vec<u8>>,
}

impl PrecommittedSchedule {
    /// Publish an immutable CAS blob into a pre-committed `N = K + R_max` symbol schedule.
    pub fn publish(blob: &[u8], symbol_size: usize, r_max: usize) -> Result<Self, PorError> {
        let sym_sz = symbol_size.max(1);
        let k = blob.len().div_ceil(sym_sz).max(1);
        let n = k + r_max;
        if n > MAX_BOUNDED_SYMBOLS {
            return Err(PorError::ScheduleTooLarge {
                requested: n,
                max: MAX_BOUNDED_SYMBOLS,
            });
        }

        // Source symbols 0..K
        let mut symbols = Vec::with_capacity(n);
        for i in 0..k {
            let mut buf = vec![0u8; sym_sz];
            let start = i * sym_sz;
            if start < blob.len() {
                let end = (start + sym_sz).min(blob.len());
                buf[..end - start].copy_from_slice(&blob[start..end]);
            }
            symbols.push(buf);
        }

        // Precomputed deterministic Cauchy repair symbols K..K+R_max
        for r in 0..r_max {
            let esi = k + r;
            let row = cauchy_row(esi, k);
            let mut repair = vec![0u8; sym_sz];
            for (j, &coeff) in row.iter().enumerate() {
                let src = &symbols[j];
                for (dst_b, &src_b) in repair.iter_mut().zip(src.iter()) {
                    *dst_b ^= gf_mul(coeff, src_b);
                }
            }
            symbols.push(repair);
        }

        let tree = PrecommittedMerkleTree::build(&symbols)?;
        let manifest = BoundedSymbolManifest {
            blob_len: blob.len(),
            symbol_size: sym_sz,
            source_symbols_k: k as u32,
            repair_symbols_r_max: r_max as u32,
            total_symbols_n: n as u32,
            symbol_merkle_root: tree.root(),
            blob_blake3: cas_blob_digest(blob),
        };
        Ok(Self {
            manifest,
            tree,
            symbols,
        })
    }

    pub fn packet(&self, esi: u32) -> Result<AuthenticatedSymbolPacket, PorError> {
        let path = self.tree.proof_for(esi)?;
        Ok(AuthenticatedSymbolPacket {
            esi,
            chunk_bytes: self.symbols[esi as usize].clone(),
            merkle_path: path,
        })
    }
}

/// Reconstruct the original CAS blob from any `K` verified symbols via GF(256) Gaussian elimination.
pub fn reconstruct_blob_from_verified(
    manifest: &BoundedSymbolManifest,
    verified: &BTreeMap<u32, Vec<u8>>,
) -> Result<Vec<u8>, PorError> {
    let k = manifest.source_symbols_k as usize;
    let sym_sz = manifest.symbol_size;
    if verified.len() < k {
        return Err(PorError::InsufficientAuthenticSymbols {
            have: verified.len(),
            need: k,
        });
    }

    let chosen: Vec<(usize, &[u8])> = verified
        .iter()
        .take(k)
        .map(|(&esi, data)| (esi as usize, data.as_slice()))
        .collect();

    // Build augmented matrix [M (K×K) | Y (K×sym_sz)] over GF(256).
    let mut mat: Vec<Vec<u8>> = chosen.iter().map(|&(esi, _)| cauchy_row(esi, k)).collect();
    let mut rhs: Vec<Vec<u8>> = chosen.iter().map(|&(_, d)| d.to_vec()).collect();

    for col in 0..k {
        let pivot = (col..k)
            .find(|&r| mat[r][col] != 0)
            .ok_or(PorError::InsufficientAuthenticSymbols { have: col, need: k })?;
        if pivot != col {
            mat.swap(col, pivot);
            rhs.swap(col, pivot);
        }
        let inv_p = gf_inv(mat[col][col]);
        for cell in &mut mat[col][col..k] {
            *cell = gf_mul(*cell, inv_p);
        }
        for b in &mut rhs[col] {
            *b = gf_mul(*b, inv_p);
        }
        for row in 0..k {
            if row == col {
                continue;
            }
            let factor = mat[row][col];
            if factor == 0 {
                continue;
            }
            for c in col..k {
                let sub = gf_mul(factor, mat[col][c]);
                mat[row][c] ^= sub;
            }
            let (pivot_rhs, target_rhs) = if row < col {
                let (top, bot) = rhs.split_at_mut(col);
                (&bot[0], &mut top[row])
            } else {
                let (top, bot) = rhs.split_at_mut(row);
                (&top[col], &mut bot[0])
            };
            for (dst, &src) in target_rhs.iter_mut().zip(pivot_rhs.iter()) {
                *dst ^= gf_mul(factor, src);
            }
        }
    }

    let mut out = Vec::with_capacity(manifest.blob_len);
    for chunk in rhs {
        let take = (manifest.blob_len - out.len()).min(sym_sz);
        out.extend_from_slice(&chunk[..take]);
    }
    let actual = cas_blob_digest(&out);
    if actual != manifest.blob_blake3 {
        return Err(PorError::BlobContentHashMismatch {
            expected: manifest.blob_blake3,
            actual,
        });
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// franken-decision repair-confidence guard (>40% Byzantine corruption -> HTTPS fallback)
// ---------------------------------------------------------------------------

/// Bayesian repair-confidence guard backed by `franken-decision` + `franken-evidence`.
pub struct AtpRepairGuard {
    contract: TwoStateLossContract,
    policy: CacheTransportPolicy,
    received_total: u64,
    rejected_corrupt: u64,
    decision_seq: u64,
    pub last_evidence: Option<EvidenceLedger>,
}

impl AtpRepairGuard {
    pub fn new(policy: CacheTransportPolicy) -> Self {
        // State 0 = benign peer channel, State 1 = Byzantine/high-corruption channel.
        // Action 0 = ContinueAtpFountain, Action 1 = FallbackHttpsCas.
        // Row-major loss matrix `L[state][action]`:
        //   E[loss(continue)] = 0*(1-p) + 15*p = 15p
        //   E[loss(fallback)] = 10*(1-p) + 0*p = 10 - 10p
        //   Fallback wins iff 15p > 10 - 10p  <=>  25p > 10  <=>  p > 0.40!
        let contract = TwoStateLossContract::new(
            "fln.atp_por_repair_confidence/1",
            ["benign_channel", "byzantine_channel"],
            ["continue_atp_fountain", "fallback_https_cas"],
            [
                0.0, 10.0, // state 0 (benign): continue=0, fallback=10
                15.0, 0.0, // state 1 (byzantine): continue=15, fallback=0
            ],
            1, // conservative fallback = FallbackHttpsCas
            FallbackPolicy::default(),
        )
        .expect("static atp repair confidence contract must be valid");
        Self {
            contract,
            policy,
            received_total: 0,
            rejected_corrupt: 0,
            decision_seq: 1,
            last_evidence: None,
        }
    }

    pub fn observe_symbol(&mut self, authentic: bool) {
        self.received_total = self.received_total.saturating_add(1);
        if !authentic {
            self.rejected_corrupt = self.rejected_corrupt.saturating_add(1);
        }
    }

    pub fn observed_corruption_rate(&self) -> f64 {
        if self.received_total == 0 {
            0.0
        } else {
            (self.rejected_corrupt as f64) / (self.received_total as f64)
        }
    }

    /// Evaluate the `franken-decision` contract and return the transport decision + evidence ledger.
    pub fn decide(&mut self) -> (TransportAction, DecisionOutcome) {
        let seq = self.decision_seq;
        self.decision_seq = self.decision_seq.saturating_add(1);
        let ts_ms = 1_700_000_000_000_u64.saturating_add(seq);

        if self.policy == CacheTransportPolicy::HttpsOnly {
            let posterior = Posterior::new(vec![0.0, 1.0]).expect("valid posterior");
            let ctx = deterministic_eval_context(u128::from(seq), 1, ts_ms, 0.95, 1.0, 0.05);
            let (outcome, ledger) =
                evaluate_with_evidence(&self.contract, &posterior, &ctx, PolicyMode::Conservative)
                    .expect("evaluate conservative rollback");
            self.last_evidence = Some(ledger);
            return (TransportAction::FallbackHttpsCas, outcome);
        }

        let p_byzantine = self.observed_corruption_rate().clamp(0.0, 1.0);
        let posterior = Posterior::new(vec![1.0 - p_byzantine, p_byzantine])
            .expect("valid normalized posterior");
        let ctx = deterministic_eval_context(u128::from(seq), 1, ts_ms, 0.95, 1.0, 0.05);
        let (outcome, ledger) =
            evaluate_with_evidence(&self.contract, &posterior, &ctx, PolicyMode::Adaptive)
                .expect("evaluate adaptive repair guard");
        self.last_evidence = Some(ledger);
        let action = if outcome.action_index == 1 || p_byzantine > BYZANTINE_FALLBACK_THRESHOLD {
            TransportAction::FallbackHttpsCas
        } else {
            TransportAction::ContinueAtpFountain
        };
        (action, outcome)
    }
}

/// Complete receiver state authenticating incoming fountain packets pre-decode.
pub struct AtpPorReceiver {
    manifest: BoundedSymbolManifest,
    verified: BTreeMap<u32, Vec<u8>>,
    guard: AtpRepairGuard,
    pub rejected_pre_decode: usize,
    pub transfer_restarts: usize,
    pub skip_por_verification_mutant: bool,
}

impl AtpPorReceiver {
    pub fn new(manifest: BoundedSymbolManifest, policy: CacheTransportPolicy) -> Self {
        Self {
            manifest,
            verified: BTreeMap::new(),
            guard: AtpRepairGuard::new(policy),
            rejected_pre_decode: 0,
            transfer_restarts: 0,
            skip_por_verification_mutant: false,
        }
    }

    /// Ingest one incoming fountain packet, authenticating it pre-decode in $O(\log_2 N)$.
    pub fn ingest(&mut self, pkt: AuthenticatedSymbolPacket) -> Result<TransportAction, PorError> {
        if !self.skip_por_verification_mutant
            && let Err(err) =
                self.manifest
                    .verify_symbol(pkt.esi, &pkt.chunk_bytes, &pkt.merkle_path)
        {
            self.rejected_pre_decode += 1;
            self.guard.observe_symbol(false);
            let _ = self.guard.decide();
            return Err(err);
        }
        self.guard.observe_symbol(true);
        if self.verified.contains_key(&pkt.esi) {
            return Err(PorError::DuplicateSymbol { esi: pkt.esi });
        }
        self.verified.insert(pkt.esi, pkt.chunk_bytes);
        let (action, _) = self.guard.decide();
        Ok(action)
    }

    pub fn transport_decision(&mut self) -> TransportAction {
        self.guard.decide().0
    }

    pub fn authentic_count(&self) -> usize {
        self.verified.len()
    }

    pub fn ready_to_decode(&self) -> bool {
        self.verified.len() >= self.manifest.source_symbols_k as usize
    }

    pub fn finish_decode(&self) -> Result<Vec<u8>, PorError> {
        reconstruct_blob_from_verified(&self.manifest, &self.verified)
    }
}
