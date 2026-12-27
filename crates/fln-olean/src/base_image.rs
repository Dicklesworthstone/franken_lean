//! Sealed `mmap`'d base-environment image (`fln.baseimg/1`) — BBHash MPHF,
//! front-coded FST `Name` index, and van Emde Boas DFS-clustered `u32` `ExprId`
//! DAG slab (plan §7.1–§7.4, PG-4, PG-6; bead `fln-rc1218-bridge-program-gtxv.13`).
//!
//! # Architecture & Constitutional Guarantees
//! - `#![forbid(unsafe_code)]`: rides exclusively on the ledgered, sealed
//!   `fln_unsafe_region::mapping::RegionMapping` boundary (zero new `unsafe`!).
//! - **Cryptographic admission seal:** Every `fln.baseimg/1` header binds
//!   `authority_digest` (exact kernel/checker/decoder build identity),
//!   `inputs_digest` (sorted input `.olean` closure bytes + epoch tag),
//!   `logical_root` (admitted `LogicalRoot`), and a full-payload
//!   `fln_hash::domain::Domain::CacheKey` digest. Any mismatch, truncation,
//!   bit-flip, or out-of-bounds offset fails closed with a typed
//!   [`BaseImageError`] (FL-INV-05, FL-INV-07) so callers fall back cleanly
//!   to full dual-kernel admission.
//! - **O(1) constant lookup (~1–2 cache misses):** BBHash Minimal Perfect Hash
//!   Function (`gamma = 2.0`, 64-bit cumulative rank superblocks + deterministic
//!   fallback table) maps canonical `Name` digests directly to `ConstantRecord`
//!   slots, verified against exact stored `NameId` so non-member keys are always
//!   rejected in O(1).
//! - **Front-coded FST `Name` table:** Lexicographically sorted dotted names
//!   with 16-entry restart blocks enable O(log(N/16)) lookup and `< 100 us`
//!   namespace prefix completion (`prefix_search`).
//! - **Cache-oblivious van Emde Boas DFS-clustered `ExprId` slab:** Interned
//!   DAG nodes from `fln_core::arena::ExprArena` are permuted via recursive
//!   height-bisected van Emde Boas / DFS clustering so parent and child nodes
//!   co-locate within 64-byte cache lines and 4 KiB OS pages while remaining
//!   100% bit-identical to flat ordering.
//! - **Zero-copy single-constant decode:** `get_constant(&Name)` materializes
//!   ONLY the requested `ConstantInfo` directly from the sealed `mmap` slice;
//!   all other constants remain untouched in shared clean OS pages.

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{PoisonError, RwLock};

use fln_core::arena::{
    ArenaBudget, ArenaExprNode, ArenaLevelNode, ArenaNameNode, ExprArena, ExprId, LevelId, NameId,
};
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::fast_map::FastMap;
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap, SyntaxHandle};
use fln_core::outcome::Outcome;
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
use fln_hash::domain::{Digest, Domain, DomainHasher, hash as domain_hash};
use fln_unsafe_region::mapping::{MapError, RegionMapping};

/// Wire magic for `fln.baseimg/1`.
pub const BASE_IMAGE_MAGIC: [u8; 8] = *b"FLNBASE1";
/// Current wire format version.
pub const BASE_IMAGE_VERSION: u32 = 1;
/// Header flag: `ExprId` slab is packed in van Emde Boas / DFS-clustered order.
pub const FLAG_VEB_DFS_CLUSTERED: u32 = 1 << 0;

const HEADER_BYTES: usize = 160;
const SECTION_COUNT: usize = 9;
const SECTION_ENTRY_BYTES: usize = 24;
const SECTION_DIR_OFFSET: usize = HEADER_BYTES;
const PAYLOAD_START_OFFSET: usize = HEADER_BYTES + SECTION_COUNT * SECTION_ENTRY_BYTES;

const TAG_BBHASH: u32 = 1;
const TAG_FST_NAMES: u32 = 2;
const TAG_STRING_POOL: u32 = 3;
const TAG_NAME_NODES: u32 = 4;
const TAG_LEVEL_NODES: u32 = 5;
const TAG_EXPR_SLAB: u32 = 6;
const TAG_CONSTANTS: u32 = 7;
const TAG_GRAMMAR_BLOB: u32 = 8;
const TAG_DISCR_TREE_BLOB: u32 = 9;

const BBHASH_MAX_LEVELS: usize = 16;
const FST_BLOCK_SIZE: usize = 16;
const MAX_DECODE_DEPTH: usize = 1_000_000;

static ATOMIC_PUBLISH_SEQ: AtomicU64 = AtomicU64::new(1);

/// Cryptographic admission seal binding a `fln.baseimg/1` file to its exact
/// admission authority, sorted input `.olean` closure, and logical root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseImageSeal {
    pub authority_digest: [u8; 32],
    pub inputs_digest: [u8; 32],
    pub logical_root: [u8; 32],
}

/// Optional auxiliary pre-compiled sections embedded inside `fln.baseimg/1`.
#[derive(Clone, Debug, Default)]
pub struct BaseImageAuxBlobs<'a> {
    pub grammar_bytes: &'a [u8],
    pub discr_tree_bytes: &'a [u8],
}

/// Build options controlling budget and van Emde Boas DFS-clustered layout.
#[derive(Clone, Copy, Debug)]
pub struct BaseImageBuildOptions {
    pub arena_budget: ArenaBudget,
    pub veb_dfs_clustering: bool,
}

impl Default for BaseImageBuildOptions {
    fn default() -> Self {
        Self {
            // The arena takes about 90 bytes for each node of what is in memory already. A shared
            // term is written and read once, so it does not matter how large one is unfolded: in
            // `import Lean` there are some of more than 2^30 nodes.
            arena_budget: ArenaBudget {
                max_nodes: 1 << 26,
                max_expanded_weight: u64::MAX,
            },
            veb_dfs_clustering: true,
        }
    }
}

/// Build-time structural and cache-locality telemetry for a `fln.baseimg/1` image.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BaseImageBuildStats {
    pub constant_count: usize,
    pub name_node_count: usize,
    pub level_node_count: usize,
    pub expr_node_count: usize,
    pub total_bytes: usize,
    pub bbhash_bits_per_key: f64,
    pub bbhash_levels: usize,
    pub bbhash_fallback_keys: usize,
    pub flat_mean_edge_span: f64,
    pub packed_mean_edge_span: f64,
}

/// Typed fail-closed error returned on any malformed, truncated, mismatched, or
/// exhausted `fln.baseimg/1` build or read operation (FL-INV-05 / FL-INV-07).
#[derive(Debug)]
pub enum BaseImageError {
    Map(MapError),
    Io(std::io::Error),
    Truncated { expected: usize, observed: usize },
    BadMagic([u8; 8]),
    UnsupportedVersion(u32),
    TotalLengthMismatch { header: u64, mapped: usize },
    SealDigestMismatch,
    AuthorityMismatch,
    InputsDigestMismatch,
    LogicalRootMismatch,
    BadSectionTable(&'static str),
    CorruptPayload(&'static str),
    DuplicateConstant(String),
    BudgetExhausted(String),
}

impl fmt::Display for BaseImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Map(e) => write!(f, "base image mmap failed: {e}"),
            Self::Io(e) => write!(f, "base image I/O failed: {e}"),
            Self::Truncated { expected, observed } => {
                write!(
                    f,
                    "base image truncated: expected >= {expected} bytes, got {observed}"
                )
            }
            Self::BadMagic(m) => write!(f, "base image bad magic: {m:?}"),
            Self::UnsupportedVersion(v) => write!(f, "base image unsupported version {v}"),
            Self::TotalLengthMismatch { header, mapped } => {
                write!(
                    f,
                    "base image length mismatch: header={header}, mapped={mapped}"
                )
            }
            Self::SealDigestMismatch => write!(f, "base image cryptographic payload seal mismatch"),
            Self::AuthorityMismatch => write!(f, "base image admission authority digest mismatch"),
            Self::InputsDigestMismatch => write!(f, "base image input closure digest mismatch"),
            Self::LogicalRootMismatch => write!(f, "base image logical root mismatch"),
            Self::BadSectionTable(msg) => write!(f, "base image invalid section table: {msg}"),
            Self::CorruptPayload(msg) => write!(f, "base image corrupt payload: {msg}"),
            Self::DuplicateConstant(name) => write!(f, "duplicate constant in base image: {name}"),
            Self::BudgetExhausted(msg) => write!(f, "base image budget exhausted: {msg}"),
        }
    }
}

impl std::error::Error for BaseImageError {}

impl From<MapError> for BaseImageError {
    fn from(e: MapError) -> Self {
        Self::Map(e)
    }
}

impl From<std::io::Error> for BaseImageError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

/// Read-only bottom-layer view trait implemented by [`MappedBaseImage`] so
/// layered environments can overlay small mutable HAMT deltas over an immutable
/// `mmap`'d base closure without re-materializing 65,000+ `Init` constants.
pub trait BaseImageView {
    fn seal(&self) -> BaseImageSeal;
    fn constant_count(&self) -> usize;
    fn contains_constant(&self, name: &Name) -> Result<bool, BaseImageError>;
    fn get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>, BaseImageError>;
    fn prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, BaseImageError>;
}

/// Layered read view combining an immutable `BaseImageView` bottom layer with
/// an in-memory per-file mutable delta map (`delta` shadows `base`).
pub struct LayeredBaseOverlay<'a, B: BaseImageView> {
    base: &'a B,
    delta: BTreeMap<String, ConstantInfo>,
}

impl<'a, B: BaseImageView> LayeredBaseOverlay<'a, B> {
    pub fn new(base: &'a B) -> Self {
        Self {
            base,
            delta: BTreeMap::new(),
        }
    }

    pub fn insert_delta(&mut self, info: ConstantInfo) {
        self.delta.insert(info.name().to_display_string(), info);
    }

    pub fn get(&self, name: &Name) -> Result<Option<ConstantInfo>, BaseImageError> {
        let key = name.to_display_string();
        if let Some(info) = self.delta.get(&key) {
            return Ok(Some(info.clone()));
        }
        self.base.get_constant(name)
    }

    pub fn delta_len(&self) -> usize {
        self.delta.len()
    }
}

// ---------------------------------------------------------------------------
// Section 1: Pure-Rust BBHash Minimal Perfect Hash Function (§7.15)
// ---------------------------------------------------------------------------

#[inline]
fn canonical_name_digest(name: &Name) -> u64 {
    // Stack fast-path for typical Lean names (depth <= 16 and <= 256 encoded bytes):
    // zero heap allocations and a single one-shot BLAKE3 hash instead of 10-15 update calls.
    let mut stack: [Option<&Name>; 16] = [None; 16];
    let mut depth = 0usize;
    let mut cur = name;
    while !cur.is_anonymous() && depth < stack.len() {
        stack[depth] = Some(cur);
        depth += 1;
        cur = match cur.parent_ref() {
            Some(p) => p,
            None => break,
        };
    }
    if cur.is_anonymous() {
        let mut buf = [0u8; 256];
        buf[0..8].copy_from_slice(&(depth as u64).to_le_bytes());
        let mut pos = 8usize;
        let mut fit = true;
        for piece in stack[..depth].iter().rev().flatten() {
            match piece.leaf_view() {
                fln_core::name::LeafView::Anonymous => {
                    if pos + 1 > buf.len() {
                        fit = false;
                        break;
                    }
                    buf[pos] = 0u8;
                    pos += 1;
                }
                fln_core::name::LeafView::Str(s) => {
                    let bytes = s.as_bytes();
                    let need = 1 + 8 + bytes.len();
                    if pos + need > buf.len() {
                        fit = false;
                        break;
                    }
                    buf[pos] = 1u8;
                    buf[pos + 1..pos + 9].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
                    buf[pos + 9..pos + 9 + bytes.len()].copy_from_slice(bytes);
                    pos += need;
                }
                fln_core::name::LeafView::Num(n) => {
                    if pos + 10 > buf.len() {
                        fit = false;
                        break;
                    }
                    buf[pos] = 2u8;
                    buf[pos + 1..pos + 9].copy_from_slice(&n.to_le_bytes());
                    buf[pos + 9] = u8::from(piece.component_overflowed());
                    pos += 10;
                }
            }
        }
        if fit {
            let digest = domain_hash(Domain::CacheKey, &buf[..pos]);
            return u64::from_le_bytes(digest.0[..8].try_into().expect("8 digest bytes"));
        }
        let mut h = DomainHasher::new(Domain::CacheKey);
        h.update(&(depth as u64).to_le_bytes());
        for piece in stack[..depth].iter().rev().flatten() {
            match piece.leaf_view() {
                fln_core::name::LeafView::Anonymous => {
                    h.update(&[0u8]);
                }
                fln_core::name::LeafView::Str(s) => {
                    h.update(&[1u8]);
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                }
                fln_core::name::LeafView::Num(n) => {
                    h.update(&[2u8]);
                    h.update(&n.to_le_bytes());
                    h.update(&[u8::from(piece.component_overflowed())]);
                }
            }
        }
        let digest = h.finalize();
        return u64::from_le_bytes(digest.0[..8].try_into().expect("8 digest bytes"));
    }
    let mut h = DomainHasher::new(Domain::CacheKey);
    let mut chain: Vec<&Name> = Vec::with_capacity(depth + 8);
    for piece in stack[..depth].iter().flatten() {
        chain.push(*piece);
    }
    while !cur.is_anonymous() {
        chain.push(cur);
        cur = match cur.parent_ref() {
            Some(p) => p,
            None => break,
        };
    }
    h.update(&(chain.len() as u64).to_le_bytes());
    for piece in chain.into_iter().rev() {
        match piece.leaf_view() {
            fln_core::name::LeafView::Anonymous => {
                h.update(&[0u8]);
            }
            fln_core::name::LeafView::Str(s) => {
                h.update(&[1u8]);
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            fln_core::name::LeafView::Num(n) => {
                h.update(&[2u8]);
                h.update(&n.to_le_bytes());
                h.update(&[u8::from(piece.component_overflowed())]);
            }
        }
    }
    let digest = h.finalize();
    u64::from_le_bytes(digest.0[..8].try_into().expect("8 digest bytes"))
}

#[inline]
fn bbhash_mix(key: u64, level: u32) -> u64 {
    let mut z =
        key.wrapping_add((u64::from(level).wrapping_add(1)).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[derive(Clone, Debug)]
struct BbHashLevel {
    bit_len: u32,
    words: Vec<u64>,
    ranks: Vec<u32>,
}

/// Built BBHash MPHF assigning every unique 64-bit key a dense slot `0..N`.
#[derive(Clone, Debug)]
pub struct BbHashMphf {
    key_count: u32,
    levels: Vec<BbHashLevel>,
    /// Sorted `(key, slot)` residual fallback for keys still colliding after
    /// `BBHASH_MAX_LEVELS` (normally empty; guarantees 100% deterministic build).
    fallback: Vec<(u64, u32)>,
}

impl BbHashMphf {
    /// Build a deterministic BBHash MPHF over `unique_keys` (`gamma = 2.0`).
    pub fn build(unique_keys: &[u64]) -> Self {
        let n = unique_keys.len();
        if n == 0 {
            return Self {
                key_count: 0,
                levels: Vec::new(),
                fallback: Vec::new(),
            };
        }
        let mut remaining: Vec<u64> = unique_keys.to_vec();
        let mut levels: Vec<BbHashLevel> = Vec::new();
        let mut cumulative_rank: u32 = 0;

        for level_idx in 0..BBHASH_MAX_LEVELS {
            if remaining.is_empty() {
                break;
            }
            // gamma = 2.0 rounded up to a 64-bit word boundary (min 64 bits).
            let raw_bits = remaining.len().saturating_mul(2).max(64);
            let word_count = raw_bits.div_ceil(64);
            let bit_len = word_count * 64;
            let mut seen = vec![0u64; word_count];
            let mut collided = vec![0u64; word_count];

            for &k in &remaining {
                let bit = (bbhash_mix(k, level_idx as u32) as usize) % bit_len;
                let w = bit >> 6;
                let mask = 1u64 << (bit & 63);
                if (seen[w] & mask) != 0 {
                    collided[w] |= mask;
                } else {
                    seen[w] |= mask;
                }
            }

            let mut words = vec![0u64; word_count];
            let mut ranks = Vec::with_capacity(word_count);
            for w in 0..word_count {
                let unique_bits = seen[w] & !collided[w];
                words[w] = unique_bits;
                ranks.push(cumulative_rank);
                cumulative_rank = cumulative_rank.saturating_add(unique_bits.count_ones());
            }

            let mut next_remaining = Vec::new();
            for &k in &remaining {
                let bit = (bbhash_mix(k, level_idx as u32) as usize) % bit_len;
                let w = bit >> 6;
                let mask = 1u64 << (bit & 63);
                if (words[w] & mask) == 0 {
                    next_remaining.push(k);
                }
            }
            levels.push(BbHashLevel {
                bit_len: bit_len as u32,
                words,
                ranks,
            });
            remaining = next_remaining;
        }

        remaining.sort_unstable();
        let mut fallback = Vec::with_capacity(remaining.len());
        for k in remaining {
            fallback.push((k, cumulative_rank));
            cumulative_rank = cumulative_rank.saturating_add(1);
        }

        Self {
            key_count: n as u32,
            levels,
            fallback,
        }
    }

    pub fn key_count(&self) -> usize {
        self.key_count as usize
    }

    pub fn level_count(&self) -> usize {
        self.levels.len()
    }

    pub fn fallback_count(&self) -> usize {
        self.fallback.len()
    }

    /// Total bitvector bits per key (excluding rank metadata).
    pub fn bits_per_key(&self) -> f64 {
        if self.key_count == 0 {
            return 0.0;
        }
        let total_bits: usize = self.levels.iter().map(|l| l.bit_len as usize).sum();
        (total_bits as f64) / (self.key_count as f64)
    }

    /// Look up `key` in O(1), returning its dense slot `0..key_count`.
    pub fn lookup(&self, key: u64) -> Option<u32> {
        for (level_idx, level) in self.levels.iter().enumerate() {
            let bit = (bbhash_mix(key, level_idx as u32) as usize) % (level.bit_len as usize);
            let w = bit >> 6;
            let b = bit & 63;
            let word = level.words[w];
            if ((word >> b) & 1) != 0 {
                let below_mask = (1u64 << b) - 1;
                let slot = level.ranks[w] + (word & below_mask).count_ones();
                return Some(slot);
            }
        }
        self.fallback
            .binary_search_by_key(&key, |&(k, _)| k)
            .ok()
            .map(|idx| self.fallback[idx].1)
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.key_count.to_le_bytes());
        out.extend_from_slice(&(self.levels.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.fallback.len() as u32).to_le_bytes());
        for level in &self.levels {
            out.extend_from_slice(&level.bit_len.to_le_bytes());
            out.extend_from_slice(&(level.words.len() as u32).to_le_bytes());
            for &word in &level.words {
                out.extend_from_slice(&word.to_le_bytes());
            }
            for &rank in &level.ranks {
                out.extend_from_slice(&rank.to_le_bytes());
            }
        }
        for &(k, slot) in &self.fallback {
            out.extend_from_slice(&k.to_le_bytes());
            out.extend_from_slice(&slot.to_le_bytes());
        }
    }

    fn decode(bytes: &[u8]) -> Result<Self, BaseImageError> {
        let mut r = SliceReader::new(bytes);
        let key_count = r.read_u32()?;
        let level_count = r.read_u32()? as usize;
        let fallback_count = r.read_u32()? as usize;
        if level_count > BBHASH_MAX_LEVELS {
            return Err(BaseImageError::CorruptPayload(
                "bbhash level count exceeds max",
            ));
        }
        let mut levels = Vec::with_capacity(level_count);
        for _ in 0..level_count {
            let bit_len = r.read_u32()?;
            let word_count = r.read_u32()? as usize;
            if word_count == 0 || (bit_len as usize) != word_count.saturating_mul(64) {
                return Err(BaseImageError::CorruptPayload(
                    "bbhash bit_len/word_count mismatch",
                ));
            }
            let mut words = Vec::with_capacity(word_count);
            for _ in 0..word_count {
                words.push(r.read_u64()?);
            }
            let mut ranks = Vec::with_capacity(word_count);
            for _ in 0..word_count {
                ranks.push(r.read_u32()?);
            }
            levels.push(BbHashLevel {
                bit_len,
                words,
                ranks,
            });
        }
        let mut fallback = Vec::with_capacity(fallback_count);
        for _ in 0..fallback_count {
            let k = r.read_u64()?;
            let slot = r.read_u32()?;
            if slot >= key_count {
                return Err(BaseImageError::CorruptPayload(
                    "bbhash fallback slot out of range",
                ));
            }
            fallback.push((k, slot));
        }
        Ok(Self {
            key_count,
            levels,
            fallback,
        })
    }
}

// ---------------------------------------------------------------------------
// Section 2: Front-Coded Compressed FST Name Index (§7.17)
// ---------------------------------------------------------------------------

struct NameFstEncoded {
    bytes: Vec<u8>,
}

fn encode_name_fst(sorted_names: &[(String, u32)]) -> NameFstEncoded {
    let total = sorted_names.len() as u32;
    let block_count = sorted_names.len().div_ceil(FST_BLOCK_SIZE);
    let mut block_offsets: Vec<u32> = Vec::with_capacity(block_count);
    let mut payload: Vec<u8> = Vec::new();

    for chunk in sorted_names.chunks(FST_BLOCK_SIZE) {
        block_offsets.push(payload.len() as u32);
        let mut prev: &[u8] = &[];
        for (i, (name, slot)) in chunk.iter().enumerate() {
            let bytes = name.as_bytes();
            let shared = if i == 0 {
                0usize
            } else {
                prev.iter()
                    .zip(bytes.iter())
                    .take_while(|(a, b)| a == b)
                    .count()
            };
            let suffix = &bytes[shared..];
            write_varint_u32(&mut payload, shared as u32);
            write_varint_u32(&mut payload, suffix.len() as u32);
            payload.extend_from_slice(suffix);
            payload.extend_from_slice(&slot.to_le_bytes());
            prev = bytes;
        }
    }

    let mut out = Vec::with_capacity(12 + block_offsets.len() * 4 + payload.len());
    out.extend_from_slice(&total.to_le_bytes());
    out.extend_from_slice(&(FST_BLOCK_SIZE as u32).to_le_bytes());
    out.extend_from_slice(&(block_offsets.len() as u32).to_le_bytes());
    for off in &block_offsets {
        out.extend_from_slice(&off.to_le_bytes());
    }
    out.extend_from_slice(&payload);
    NameFstEncoded { bytes: out }
}

fn fst_prefix_search(
    section: &[u8],
    prefix: &str,
    limit: usize,
) -> Result<Vec<String>, BaseImageError> {
    if limit == 0 {
        return Ok(Vec::new());
    }
    let mut r = SliceReader::new(section);
    let total = r.read_u32()? as usize;
    let block_size = r.read_u32()? as usize;
    let block_count = r.read_u32()? as usize;
    if total == 0 || block_count == 0 {
        return Ok(Vec::new());
    }
    if block_size == 0 {
        return Err(BaseImageError::CorruptPayload("fst block_size is zero"));
    }
    let offsets_start = r.pos;
    let offsets_bytes = block_count
        .checked_mul(4)
        .ok_or(BaseImageError::CorruptPayload("fst offset table overflow"))?;
    let payload_start =
        offsets_start
            .checked_add(offsets_bytes)
            .ok_or(BaseImageError::CorruptPayload(
                "fst payload offset overflow",
            ))?;
    if payload_start > section.len() {
        return Err(BaseImageError::CorruptPayload("fst offsets truncated"));
    }
    let payload = &section[payload_start..];
    let read_block_offset = |bi: usize| -> Result<usize, BaseImageError> {
        let p = offsets_start + bi * 4;
        let off = u32::from_le_bytes(section[p..p + 4].try_into().expect("4 bytes")) as usize;
        if off > payload.len() {
            return Err(BaseImageError::CorruptPayload(
                "fst block offset out of bounds",
            ));
        }
        Ok(off)
    };
    let read_block_head = |bi: usize| -> Result<&str, BaseImageError> {
        let off = read_block_offset(bi)?;
        let mut br = SliceReader::new(&payload[off..]);
        let shared = br.read_varint_u32()? as usize;
        if shared != 0 {
            return Err(BaseImageError::CorruptPayload(
                "fst block head has nonzero shared prefix",
            ));
        }
        let slen = br.read_varint_u32()? as usize;
        let bytes = br.read_bytes(slen)?;
        std::str::from_utf8(bytes)
            .map_err(|_| BaseImageError::CorruptPayload("fst entry invalid utf-8"))
    };

    // Binary search for the first block whose head >= prefix; step back 1 block
    // because entries matching `prefix` may start inside the preceding block.
    let mut lo = 0usize;
    let mut hi = block_count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if read_block_head(mid)? < prefix {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let start_block = lo.saturating_sub(1);

    let mut results = Vec::new();
    let mut current_buf: Vec<u8> = Vec::new();

    for bi in start_block..block_count {
        let off = read_block_offset(bi)?;
        let end_off = if bi + 1 < block_count {
            read_block_offset(bi + 1)?
        } else {
            payload.len()
        };
        if end_off < off {
            return Err(BaseImageError::CorruptPayload(
                "fst block offsets not monotonic",
            ));
        }
        let mut br = SliceReader::new(&payload[off..end_off]);
        current_buf.clear();
        while br.remaining() > 0 {
            let shared = br.read_varint_u32()? as usize;
            let slen = br.read_varint_u32()? as usize;
            if shared > current_buf.len() {
                return Err(BaseImageError::CorruptPayload(
                    "fst shared prefix exceeds previous",
                ));
            }
            current_buf.truncate(shared);
            let suffix = br.read_bytes(slen)?;
            current_buf.extend_from_slice(suffix);
            let _slot = br.read_u32()?;
            let s = std::str::from_utf8(&current_buf)
                .map_err(|_| BaseImageError::CorruptPayload("fst decoded entry invalid utf-8"))?;
            if s.starts_with(prefix) {
                results.push(s.to_owned());
                if results.len() >= limit {
                    return Ok(results);
                }
            } else if s > prefix {
                return Ok(results);
            }
        }
    }
    Ok(results)
}

// ---------------------------------------------------------------------------
// Section 3: Cache-Oblivious van Emde Boas / DFS-Clustered ExprId Packing (§7.2)
// ---------------------------------------------------------------------------

fn expr_children(node: &ArenaExprNode) -> Vec<u32> {
    match node {
        ArenaExprNode::BVar { .. }
        | ArenaExprNode::FVar { .. }
        | ArenaExprNode::MVar { .. }
        | ArenaExprNode::Sort { .. }
        | ArenaExprNode::Const { .. }
        | ArenaExprNode::Lit { .. } => Vec::new(),
        ArenaExprNode::App { f, a } => vec![f.0, a.0],
        ArenaExprNode::Lam {
            binder_type, body, ..
        }
        | ArenaExprNode::ForallE {
            binder_type, body, ..
        } => vec![binder_type.0, body.0],
        ArenaExprNode::LetE {
            type_, value, body, ..
        } => vec![type_.0, value.0, body.0],
        ArenaExprNode::MData { expr, .. } | ArenaExprNode::Proj { expr, .. } => vec![expr.0],
    }
}

fn mean_edge_span(arena: &ExprArena, perm: &[u32]) -> f64 {
    let mut sum: u128 = 0;
    let mut edges: u128 = 0;
    for old_id in 0..arena.expr_count() {
        let p = perm[old_id];
        for c in expr_children(&arena.slot(ExprId(old_id as u32)).node) {
            let cp = perm[c as usize];
            sum += u128::from(p.abs_diff(cp));
            edges += 1;
        }
    }
    if edges == 0 {
        0.0
    } else {
        (sum as f64) / (edges as f64)
    }
}

/// Compute a cache-oblivious van Emde Boas / height-bisected DFS-clustered
/// permutation `old_to_new: Vec<u32>` over `0..arena.expr_count()`.
///
/// Children are recursively clustered with their parents by bisecting subtree
/// height `h` into top half `ceil(h/2)` and bottom subtrees of height `floor(h/2)`
/// (van Emde Boas recursion on the spanning DFS tree of the expression DAG),
/// minimizing L3 cache-line and 4 KiB OS page spans without hardware tuning.
fn compute_veb_dfs_permutation(arena: &ExprArena, roots: &[ExprId]) -> (Vec<u32>, Vec<u32>) {
    let n = arena.expr_count();
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    // 1. Build an iterative DFS spanning forest from constant roots (then any
    //    unvisited nodes in index order) to break DAG sharing cleanly.
    let mut visited = vec![false; n];
    let mut tree_children: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut forest_roots: Vec<u32> = Vec::new();
    let mut postorder: Vec<u32> = Vec::with_capacity(n);

    let mut seed_list: Vec<u32> = roots.iter().map(|r| r.0).collect();
    for i in 0..n {
        seed_list.push(i as u32);
    }

    for seed in seed_list {
        if visited[seed as usize] {
            continue;
        }
        visited[seed as usize] = true;
        forest_roots.push(seed);
        let mut stack: Vec<(u32, bool)> = vec![(seed, false)];
        while let Some((u, exiting)) = stack.pop() {
            if exiting {
                postorder.push(u);
                continue;
            }
            stack.push((u, true));
            let kids = expr_children(&arena.slot(ExprId(u)).node);
            for &v in kids.iter().rev() {
                if !visited[v as usize] {
                    visited[v as usize] = true;
                    tree_children[u as usize].push(v);
                    stack.push((v, false));
                }
            }
        }
    }

    // 2. Compute spanning-tree height bottom-up via postorder.
    let mut height = vec![1u32; n];
    for &u in &postorder {
        let mut h = 1u32;
        for &c in &tree_children[u as usize] {
            h = h.max(height[c as usize].saturating_add(1));
        }
        height[u as usize] = h;
    }

    // 3. Iterative van Emde Boas recursive height-bisection layout over the
    //    spanning forest: place top half [0..mid_depth) contiguously, then
    //    recurse on each detached bottom-half root!
    let mut new_to_old: Vec<u32> = Vec::with_capacity(n);
    let mut work: Vec<(u32, u32)> = Vec::new();
    for &r in forest_roots.iter().rev() {
        work.push((r, height[r as usize]));
    }
    while let Some((root, h)) = work.pop() {
        if h <= 2 {
            // Base case: emit tiny subtree (<= 2 levels) contiguously in DFS order.
            let mut dfs = vec![root];
            while let Some(u) = dfs.pop() {
                new_to_old.push(u);
                for &c in tree_children[u as usize].iter().rev() {
                    dfs.push(c);
                }
            }
            continue;
        }
        let top_h = h / 2;
        let bottom_h = h - top_h;
        // Collect top-half nodes (depth < top_h) in DFS order, and detach
        // bottom-half subtree roots (at depth == top_h) to recurse on after.
        let mut bottom_roots: Vec<(u32, u32)> = Vec::new();
        let mut dfs: Vec<(u32, u32)> = vec![(root, 0)];
        while let Some((u, depth)) = dfs.pop() {
            if depth == top_h {
                bottom_roots.push((u, height[u as usize].min(bottom_h)));
                continue;
            }
            new_to_old.push(u);
            for &c in tree_children[u as usize].iter().rev() {
                dfs.push((c, depth + 1));
            }
        }
        // Push bottom roots in reverse so left-to-right order is preserved.
        for pair in bottom_roots.into_iter().rev() {
            work.push(pair);
        }
    }

    let mut old_to_new = vec![0u32; n];
    for (new_idx, &old_idx) in new_to_old.iter().enumerate() {
        old_to_new[old_idx as usize] = new_idx as u32;
    }
    (old_to_new, new_to_old)
}

// ---------------------------------------------------------------------------
// Wire Serialization & Deserialization Helpers
// ---------------------------------------------------------------------------

fn write_varint_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

struct SliceReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> SliceReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], BaseImageError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(BaseImageError::CorruptPayload("reader offset overflow"))?;
        if end > self.data.len() {
            return Err(BaseImageError::CorruptPayload("unexpected EOF in section"));
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u8(&mut self) -> Result<u8, BaseImageError> {
        Ok(self.read_bytes(1)?[0])
    }

    fn read_u32(&mut self) -> Result<u32, BaseImageError> {
        let b = self.read_bytes(4)?;
        Ok(u32::from_le_bytes(b.try_into().expect("4 bytes")))
    }

    fn read_u64(&mut self) -> Result<u64, BaseImageError> {
        let b = self.read_bytes(8)?;
        Ok(u64::from_le_bytes(b.try_into().expect("8 bytes")))
    }

    fn read_i64(&mut self) -> Result<i64, BaseImageError> {
        let b = self.read_bytes(8)?;
        Ok(i64::from_le_bytes(b.try_into().expect("8 bytes")))
    }

    fn read_varint_u32(&mut self) -> Result<u32, BaseImageError> {
        let mut shift = 0u32;
        let mut val = 0u32;
        loop {
            let b = self.read_u8()?;
            val |= u32::from(b & 0x7F) << shift;
            if (b & 0x80) == 0 {
                return Ok(val);
            }
            shift += 7;
            if shift >= 35 {
                return Err(BaseImageError::CorruptPayload("varint u32 overflow"));
            }
        }
    }
}

struct StringPoolBuilder {
    bytes: Vec<u8>,
    index: HashMap<String, (u32, u32)>,
}

impl StringPoolBuilder {
    fn new() -> Self {
        Self {
            bytes: Vec::new(),
            index: HashMap::new(),
        }
    }

    fn intern(&mut self, s: &str) -> (u32, u32) {
        if let Some(&loc) = self.index.get(s) {
            return loc;
        }
        let off = self.bytes.len() as u32;
        let len = s.len() as u32;
        self.bytes.extend_from_slice(s.as_bytes());
        self.index.insert(s.to_owned(), (off, len));
        (off, len)
    }
}

fn align8(buf: &mut Vec<u8>) {
    while !buf.len().is_multiple_of(8) {
        buf.push(0);
    }
}

fn intern_expr_checked(arena: &mut ExprArena, e: &Expr) -> Result<ExprId, BaseImageError> {
    match arena.intern_expr(e) {
        Outcome::Complete(id) => Ok(id),
        Outcome::Inconclusive(inc) => Err(BaseImageError::BudgetExhausted(format!("{inc:?}"))),
        Outcome::InternalFault(f) => Err(BaseImageError::BudgetExhausted(format!("{f:?}"))),
    }
}

struct InternedConstant {
    name_digest: u64,
    name_str: String,
    name_id: NameId,
    level_params: Vec<NameId>,
    type_id: ExprId,
    kind: InternedConstantKind,
}

enum InternedConstantKind {
    Axiom {
        is_unsafe: bool,
    },
    Defn {
        value: ExprId,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
        all: Vec<NameId>,
    },
    Thm {
        value: ExprId,
        all: Vec<NameId>,
    },
    Opaque {
        value: ExprId,
        is_unsafe: bool,
        all: Vec<NameId>,
    },
    Quot {
        kind: QuotKind,
    },
    Induct {
        num_params: u32,
        num_indices: u32,
        all: Vec<NameId>,
        ctors: Vec<NameId>,
        num_nested: u32,
        is_rec: bool,
        is_unsafe: bool,
        is_reflexive: bool,
    },
    Ctor {
        induct: NameId,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
        is_unsafe: bool,
    },
    Rec {
        all: Vec<NameId>,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: Vec<(NameId, u32, ExprId)>,
        k: bool,
        is_unsafe: bool,
    },
}

/// Where [`build_base_image_bytes`] puts constants of these names, if it is given them in this
/// order. What goes into the image beside them can then say which of them it means.
pub fn constant_slots<'a>(
    names: impl IntoIterator<Item = &'a Name>,
) -> Result<Vec<u32>, BaseImageError> {
    let digests: Vec<u64> = names.into_iter().map(canonical_name_digest).collect();
    let mphf = BbHashMphf::build(&digests);
    digests
        .iter()
        .map(|digest| {
            mphf.lookup(*digest).ok_or(BaseImageError::CorruptPayload(
                "bbhash failed to map inserted key",
            ))
        })
        .collect()
}

/// Build a sealed `fln.baseimg/1` byte image in memory from an admitted slice
/// of [`ConstantInfo`] declarations, a cryptographic [`BaseImageSeal`], and
/// optional pre-compiled grammar / discrimination-tree sections.
pub fn build_base_image_bytes(
    constants: &[ConstantInfo],
    seal: BaseImageSeal,
    aux: BaseImageAuxBlobs<'_>,
    options: BaseImageBuildOptions,
) -> Result<(Vec<u8>, BaseImageBuildStats), BaseImageError> {
    let mut arena = ExprArena::new(options.arena_budget);
    let mut interned: Vec<InternedConstant> = Vec::with_capacity(constants.len());
    let mut expr_roots: Vec<ExprId> = Vec::with_capacity(constants.len() * 2);
    let mut seen_digests: HashMap<u64, String> = HashMap::with_capacity(constants.len());

    for info in constants {
        let base = info.constant_val();
        let name_str = base.name.to_display_string();
        let name_digest = canonical_name_digest(&base.name);
        if let Some(prev) = seen_digests.insert(name_digest, name_str.clone()) {
            return Err(BaseImageError::DuplicateConstant(format!(
                "{name_str} collides with {prev}"
            )));
        }
        let name_id = arena.intern_name(&base.name);
        let level_params: Vec<NameId> = base
            .level_params
            .iter()
            .map(|p| arena.intern_name(p))
            .collect();
        let type_id = intern_expr_checked(&mut arena, &base.type_)?;
        expr_roots.push(type_id);

        let kind = match info {
            ConstantInfo::Axiom(v) => InternedConstantKind::Axiom {
                is_unsafe: v.is_unsafe,
            },
            ConstantInfo::Defn(v) => {
                let value = intern_expr_checked(&mut arena, &v.value)?;
                expr_roots.push(value);
                let all = v.all.iter().map(|n| arena.intern_name(n)).collect();
                InternedConstantKind::Defn {
                    value,
                    hints: v.hints,
                    safety: v.safety,
                    all,
                }
            }
            ConstantInfo::Thm(v) => {
                let value = intern_expr_checked(&mut arena, &v.value)?;
                expr_roots.push(value);
                let all = v.all.iter().map(|n| arena.intern_name(n)).collect();
                InternedConstantKind::Thm { value, all }
            }
            ConstantInfo::Opaque(v) => {
                let value = intern_expr_checked(&mut arena, &v.value)?;
                expr_roots.push(value);
                let all = v.all.iter().map(|n| arena.intern_name(n)).collect();
                InternedConstantKind::Opaque {
                    value,
                    is_unsafe: v.is_unsafe,
                    all,
                }
            }
            ConstantInfo::Quot(v) => InternedConstantKind::Quot { kind: v.kind },
            ConstantInfo::Induct(v) => InternedConstantKind::Induct {
                num_params: v.num_params,
                num_indices: v.num_indices,
                all: v.all.iter().map(|n| arena.intern_name(n)).collect(),
                ctors: v.ctors.iter().map(|n| arena.intern_name(n)).collect(),
                num_nested: v.num_nested,
                is_rec: v.is_rec,
                is_unsafe: v.is_unsafe,
                is_reflexive: v.is_reflexive,
            },
            ConstantInfo::Ctor(v) => InternedConstantKind::Ctor {
                induct: arena.intern_name(&v.induct),
                cidx: v.cidx,
                num_params: v.num_params,
                num_fields: v.num_fields,
                is_unsafe: v.is_unsafe,
            },
            ConstantInfo::Rec(v) => {
                let mut rules = Vec::with_capacity(v.rules.len());
                for rule in &v.rules {
                    let ctor = arena.intern_name(&rule.ctor);
                    let rhs = intern_expr_checked(&mut arena, &rule.rhs)?;
                    expr_roots.push(rhs);
                    rules.push((ctor, rule.nfields, rhs));
                }
                InternedConstantKind::Rec {
                    all: v.all.iter().map(|n| arena.intern_name(n)).collect(),
                    num_params: v.num_params,
                    num_indices: v.num_indices,
                    num_motives: v.num_motives,
                    num_minors: v.num_minors,
                    rules,
                    k: v.k,
                    is_unsafe: v.is_unsafe,
                }
            }
        };

        interned.push(InternedConstant {
            name_digest,
            name_str,
            name_id,
            level_params,
            type_id,
            kind,
        });
    }

    // Pre-intern any Names referenced inside MData KVMap entries so name_nodes
    // is closed before serialization.
    let mut kv_extra_names: Vec<Name> = Vec::new();
    for idx in 0..arena.expr_count() {
        if let ArenaExprNode::MData { data, .. } = &arena.slot(ExprId(idx as u32)).node {
            for (k, v) in data.entries() {
                kv_extra_names.push(k.clone());
                if let DataValue::OfName(n) = v {
                    kv_extra_names.push(n.clone());
                }
            }
        }
    }
    // Assign IDs in encounter order. Once the name section is written,
    // metadata must only refer to IDs in that section.
    let mut kv_name_ids = HashMap::new();
    for extra in kv_extra_names {
        kv_name_ids
            .entry(extra)
            .or_insert_with_key(|name| arena.intern_name(name));
    }
    let kv_name_id = |name: &Name| {
        kv_name_ids
            .get(name)
            .copied()
            .ok_or(BaseImageError::CorruptPayload("unrecorded metadata name"))
    };

    // Build deterministic BBHash MPHF over canonical Name digests.
    let digests: Vec<u64> = interned.iter().map(|c| c.name_digest).collect();
    let mphf = BbHashMphf::build(&digests);
    let mut slot_to_const: Vec<Option<usize>> = vec![None; interned.len()];
    let mut sorted_fst_entries: Vec<(String, u32)> = Vec::with_capacity(interned.len());
    for (ci, ic) in interned.iter().enumerate() {
        let slot = mphf
            .lookup(ic.name_digest)
            .ok_or(BaseImageError::CorruptPayload(
                "bbhash failed to map inserted key",
            ))?;
        let slot_usize = slot as usize;
        if slot_usize >= interned.len() || slot_to_const[slot_usize].is_some() {
            return Err(BaseImageError::CorruptPayload("bbhash slot collision"));
        }
        slot_to_const[slot_usize] = Some(ci);
        sorted_fst_entries.push((ic.name_str.clone(), slot));
    }
    sorted_fst_entries.sort_by(|a, b| a.0.cmp(&b.0));

    // Compute van Emde Boas / DFS-clustered ExprId permutation.
    let identity_perm: Vec<u32> = (0..arena.expr_count() as u32).collect();
    let flat_span = mean_edge_span(&arena, &identity_perm);
    let (old_to_new, new_to_old) = if options.veb_dfs_clustering {
        compute_veb_dfs_permutation(&arena, &expr_roots)
    } else {
        (identity_perm.clone(), identity_perm)
    };
    let packed_span = mean_edge_span(&arena, &old_to_new);

    // Encode Section 1: BBHash MPHF.
    let mut sec_bbhash = Vec::new();
    mphf.encode(&mut sec_bbhash);

    // Encode Section 2: Front-coded FST Name table.
    let sec_fst = encode_name_fst(&sorted_fst_entries).bytes;

    // Encode Section 3 (String Pool) + Section 4 (Name Nodes).
    let mut str_pool = StringPoolBuilder::new();
    let mut sec_names = Vec::new();
    sec_names.extend_from_slice(&(arena.name_count() as u32).to_le_bytes());
    // Fixed 16-byte records: [kind: u8, overflowed: u8, pad: u16, parent: u32, payload: u64]
    for i in 0..arena.name_count() {
        match arena.name_node(NameId(i as u32)) {
            ArenaNameNode::Anonymous => {
                sec_names.extend_from_slice(&[0u8, 0u8, 0u8, 0u8]);
                sec_names.extend_from_slice(&0u32.to_le_bytes());
                sec_names.extend_from_slice(&0u64.to_le_bytes());
            }
            ArenaNameNode::Str { parent, component } => {
                let (off, len) = str_pool.intern(component);
                sec_names.extend_from_slice(&[1u8, 0u8, 0u8, 0u8]);
                sec_names.extend_from_slice(&parent.0.to_le_bytes());
                sec_names.extend_from_slice(&off.to_le_bytes());
                sec_names.extend_from_slice(&len.to_le_bytes());
            }
            ArenaNameNode::Num {
                parent,
                component,
                overflowed,
            } => {
                sec_names.extend_from_slice(&[2u8, u8::from(*overflowed), 0u8, 0u8]);
                sec_names.extend_from_slice(&parent.0.to_le_bytes());
                sec_names.extend_from_slice(&component.to_le_bytes());
            }
        }
    }

    // Encode Section 5: Level Nodes.
    // Fixed 12-byte records: [kind: u8, pad: [u8; 3], a: u32, b: u32]
    let mut sec_levels = Vec::new();
    sec_levels.extend_from_slice(&(arena.level_count() as u32).to_le_bytes());
    for i in 0..arena.level_count() {
        let (tag, a, b) = match arena.level_node(LevelId(i as u32)) {
            ArenaLevelNode::Zero => (0u8, 0u32, 0u32),
            ArenaLevelNode::Succ(u) => (1u8, u.0, 0u32),
            ArenaLevelNode::Max(u, v) => (2u8, u.0, v.0),
            ArenaLevelNode::IMax(u, v) => (3u8, u.0, v.0),
            ArenaLevelNode::Param(n) => (4u8, n.0, 0u32),
            ArenaLevelNode::MVar(n) => (5u8, n.0, 0u32),
        };
        sec_levels.extend_from_slice(&[tag, 0, 0, 0]);
        sec_levels.extend_from_slice(&a.to_le_bytes());
        sec_levels.extend_from_slice(&b.to_le_bytes());
    }

    // Encode Section 6: van Emde Boas / DFS-clustered Expr Slab.
    // Layout: [expr_count: u32] + [offsets: u32 * expr_count] + variable records.
    let mut expr_offsets: Vec<u32> = Vec::with_capacity(arena.expr_count());
    let mut expr_records: Vec<u8> = Vec::new();
    let map_e = |id: ExprId| -> u32 { old_to_new[id.0 as usize] };

    for &old_idx in &new_to_old {
        expr_offsets.push(expr_records.len() as u32);
        match &arena.slot(ExprId(old_idx)).node {
            ArenaExprNode::BVar { idx } => {
                expr_records.push(0);
                expr_records.extend_from_slice(&idx.to_le_bytes());
            }
            ArenaExprNode::FVar { name } => {
                expr_records.push(1);
                expr_records.extend_from_slice(&name.0.to_le_bytes());
            }
            ArenaExprNode::MVar { name } => {
                expr_records.push(2);
                expr_records.extend_from_slice(&name.0.to_le_bytes());
            }
            ArenaExprNode::Sort { level } => {
                expr_records.push(3);
                expr_records.extend_from_slice(&level.0.to_le_bytes());
            }
            ArenaExprNode::Const { name, levels } => {
                expr_records.push(4);
                expr_records.extend_from_slice(&name.0.to_le_bytes());
                expr_records.extend_from_slice(&(levels.len() as u32).to_le_bytes());
                for l in levels {
                    expr_records.extend_from_slice(&l.0.to_le_bytes());
                }
            }
            ArenaExprNode::App { f, a } => {
                expr_records.push(5);
                expr_records.extend_from_slice(&map_e(*f).to_le_bytes());
                expr_records.extend_from_slice(&map_e(*a).to_le_bytes());
            }
            ArenaExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                expr_records.push(6);
                expr_records.push(binder_info.to_u64() as u8);
                expr_records.extend_from_slice(&binder_name.0.to_le_bytes());
                expr_records.extend_from_slice(&map_e(*binder_type).to_le_bytes());
                expr_records.extend_from_slice(&map_e(*body).to_le_bytes());
            }
            ArenaExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                expr_records.push(7);
                expr_records.push(binder_info.to_u64() as u8);
                expr_records.extend_from_slice(&binder_name.0.to_le_bytes());
                expr_records.extend_from_slice(&map_e(*binder_type).to_le_bytes());
                expr_records.extend_from_slice(&map_e(*body).to_le_bytes());
            }
            ArenaExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                expr_records.push(8);
                expr_records.push(u8::from(*non_dep));
                expr_records.extend_from_slice(&decl_name.0.to_le_bytes());
                expr_records.extend_from_slice(&map_e(*type_).to_le_bytes());
                expr_records.extend_from_slice(&map_e(*value).to_le_bytes());
                expr_records.extend_from_slice(&map_e(*body).to_le_bytes());
            }
            ArenaExprNode::Lit { literal } => {
                expr_records.push(9);
                match literal {
                    Literal::Nat(nat) => {
                        expr_records.push(0);
                        let limbs = nat.limbs_le();
                        expr_records.extend_from_slice(&(limbs.len() as u32).to_le_bytes());
                        for &limb in limbs {
                            expr_records.extend_from_slice(&limb.to_le_bytes());
                        }
                    }
                    Literal::Str(s) => {
                        expr_records.push(1);
                        let (off, len) = str_pool.intern(s);
                        expr_records.extend_from_slice(&off.to_le_bytes());
                        expr_records.extend_from_slice(&len.to_le_bytes());
                    }
                }
            }
            ArenaExprNode::MData { data, expr } => {
                expr_records.push(10);
                expr_records.extend_from_slice(&map_e(*expr).to_le_bytes());
                expr_records.extend_from_slice(&(data.entries().len() as u32).to_le_bytes());
                for (k, v) in data.entries() {
                    let kid = kv_name_id(k)?;
                    expr_records.extend_from_slice(&kid.0.to_le_bytes());
                    match v {
                        DataValue::OfString(s) => {
                            expr_records.push(0);
                            let (off, len) = str_pool.intern(s);
                            expr_records.extend_from_slice(&off.to_le_bytes());
                            expr_records.extend_from_slice(&len.to_le_bytes());
                        }
                        DataValue::OfBool(b) => {
                            expr_records.push(1);
                            expr_records.push(u8::from(*b));
                        }
                        DataValue::OfName(n) => {
                            expr_records.push(2);
                            let nid = kv_name_id(n)?;
                            expr_records.extend_from_slice(&nid.0.to_le_bytes());
                        }
                        DataValue::OfNat(n) => {
                            expr_records.push(3);
                            expr_records.extend_from_slice(&n.to_le_bytes());
                        }
                        DataValue::OfInt(i) => {
                            expr_records.push(4);
                            expr_records.extend_from_slice(&i.to_le_bytes());
                        }
                        DataValue::OfSyntax(s) => {
                            expr_records.push(5);
                            expr_records.extend_from_slice(&s.0.to_le_bytes());
                        }
                    }
                }
            }
            ArenaExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                expr_records.push(11);
                expr_records.extend_from_slice(&struct_name.0.to_le_bytes());
                expr_records.extend_from_slice(&idx.to_le_bytes());
                expr_records.extend_from_slice(&map_e(*expr).to_le_bytes());
            }
        }
    }
    let mut sec_exprs = Vec::with_capacity(4 + expr_offsets.len() * 4 + expr_records.len());
    sec_exprs.extend_from_slice(&(expr_offsets.len() as u32).to_le_bytes());
    for off in &expr_offsets {
        sec_exprs.extend_from_slice(&off.to_le_bytes());
    }
    sec_exprs.extend_from_slice(&expr_records);

    // Encode Section 7: Constants indexed directly by BBHash MPHF slot!
    let mut const_offsets: Vec<u32> = Vec::with_capacity(interned.len());
    let mut const_records: Vec<u8> = Vec::new();
    for slot_entry in &slot_to_const {
        let ci = slot_entry.expect("every mphf slot is populated");
        let ic = &interned[ci];
        const_offsets.push(const_records.len() as u32);
        const_records.extend_from_slice(&ic.name_digest.to_le_bytes());
        const_records.extend_from_slice(&ic.name_id.0.to_le_bytes());
        const_records.extend_from_slice(&(ic.level_params.len() as u32).to_le_bytes());
        for p in &ic.level_params {
            const_records.extend_from_slice(&p.0.to_le_bytes());
        }
        const_records.extend_from_slice(&map_e(ic.type_id).to_le_bytes());

        let write_name_vec = |buf: &mut Vec<u8>, names: &[NameId]| {
            buf.extend_from_slice(&(names.len() as u32).to_le_bytes());
            for n in names {
                buf.extend_from_slice(&n.0.to_le_bytes());
            }
        };

        match &ic.kind {
            InternedConstantKind::Axiom { is_unsafe } => {
                const_records.push(0);
                const_records.push(u8::from(*is_unsafe));
            }
            InternedConstantKind::Defn {
                value,
                hints,
                safety,
                all,
            } => {
                const_records.push(1);
                const_records.extend_from_slice(&map_e(*value).to_le_bytes());
                match *hints {
                    ReducibilityHints::Opaque => {
                        const_records.push(0);
                        const_records.extend_from_slice(&0u32.to_le_bytes());
                    }
                    ReducibilityHints::Abbrev => {
                        const_records.push(1);
                        const_records.extend_from_slice(&0u32.to_le_bytes());
                    }
                    ReducibilityHints::Regular(h) => {
                        const_records.push(2);
                        const_records.extend_from_slice(&h.to_le_bytes());
                    }
                }
                const_records.push(match *safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                });
                write_name_vec(&mut const_records, all);
            }
            InternedConstantKind::Thm { value, all } => {
                const_records.push(2);
                const_records.extend_from_slice(&map_e(*value).to_le_bytes());
                write_name_vec(&mut const_records, all);
            }
            InternedConstantKind::Opaque {
                value,
                is_unsafe,
                all,
            } => {
                const_records.push(3);
                const_records.extend_from_slice(&map_e(*value).to_le_bytes());
                const_records.push(u8::from(*is_unsafe));
                write_name_vec(&mut const_records, all);
            }
            InternedConstantKind::Quot { kind } => {
                const_records.push(4);
                const_records.push(match *kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                });
            }
            InternedConstantKind::Induct {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
            } => {
                const_records.push(5);
                const_records.extend_from_slice(&num_params.to_le_bytes());
                const_records.extend_from_slice(&num_indices.to_le_bytes());
                write_name_vec(&mut const_records, all);
                write_name_vec(&mut const_records, ctors);
                const_records.extend_from_slice(&num_nested.to_le_bytes());
                const_records.push(u8::from(*is_rec));
                const_records.push(u8::from(*is_unsafe));
                const_records.push(u8::from(*is_reflexive));
            }
            InternedConstantKind::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            } => {
                const_records.push(6);
                const_records.extend_from_slice(&induct.0.to_le_bytes());
                const_records.extend_from_slice(&cidx.to_le_bytes());
                const_records.extend_from_slice(&num_params.to_le_bytes());
                const_records.extend_from_slice(&num_fields.to_le_bytes());
                const_records.push(u8::from(*is_unsafe));
            }
            InternedConstantKind::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            } => {
                const_records.push(7);
                write_name_vec(&mut const_records, all);
                const_records.extend_from_slice(&num_params.to_le_bytes());
                const_records.extend_from_slice(&num_indices.to_le_bytes());
                const_records.extend_from_slice(&num_motives.to_le_bytes());
                const_records.extend_from_slice(&num_minors.to_le_bytes());
                const_records.extend_from_slice(&(rules.len() as u32).to_le_bytes());
                for &(ctor, nfields, rhs) in rules {
                    const_records.extend_from_slice(&ctor.0.to_le_bytes());
                    const_records.extend_from_slice(&nfields.to_le_bytes());
                    const_records.extend_from_slice(&map_e(rhs).to_le_bytes());
                }
                const_records.push(u8::from(*k));
                const_records.push(u8::from(*is_unsafe));
            }
        }
    }
    let mut sec_constants = Vec::with_capacity(4 + const_offsets.len() * 4 + const_records.len());
    sec_constants.extend_from_slice(&(const_offsets.len() as u32).to_le_bytes());
    for off in &const_offsets {
        sec_constants.extend_from_slice(&off.to_le_bytes());
    }
    sec_constants.extend_from_slice(&const_records);

    // Assemble aligned payload sections after header + section directory.
    let section_payloads: [(u32, &[u8]); SECTION_COUNT] = [
        (TAG_BBHASH, &sec_bbhash),
        (TAG_FST_NAMES, &sec_fst),
        (TAG_STRING_POOL, &str_pool.bytes),
        (TAG_NAME_NODES, &sec_names),
        (TAG_LEVEL_NODES, &sec_levels),
        (TAG_EXPR_SLAB, &sec_exprs),
        (TAG_CONSTANTS, &sec_constants),
        (TAG_GRAMMAR_BLOB, aux.grammar_bytes),
        (TAG_DISCR_TREE_BLOB, aux.discr_tree_bytes),
    ];

    // Places within a section are written as `u32`.
    let own = section_payloads.iter().take(SECTION_COUNT - 2);
    if own
        .clone()
        .any(|(_, data)| u32::try_from(data.len()).is_err())
    {
        return Err(BaseImageError::BudgetExhausted(
            "a section of more than 4 GiB".to_owned(),
        ));
    }

    let mut image = vec![0u8; PAYLOAD_START_OFFSET];
    let mut section_entries: [(u32, u64, u64); SECTION_COUNT] = [(0, 0, 0); SECTION_COUNT];
    for (idx, &(tag, data)) in section_payloads.iter().enumerate() {
        align8(&mut image);
        let off = image.len() as u64;
        image.extend_from_slice(data);
        section_entries[idx] = (tag, off, data.len() as u64);
    }
    align8(&mut image);

    // Write section directory into bytes [SECTION_DIR_OFFSET..PAYLOAD_START_OFFSET].
    for (idx, &(tag, off, len)) in section_entries.iter().enumerate() {
        let base = SECTION_DIR_OFFSET + idx * SECTION_ENTRY_BYTES;
        image[base..base + 4].copy_from_slice(&tag.to_le_bytes());
        image[base + 4..base + 8].copy_from_slice(&0u32.to_le_bytes());
        image[base + 8..base + 16].copy_from_slice(&off.to_le_bytes());
        image[base + 16..base + 24].copy_from_slice(&len.to_le_bytes());
    }

    // Compute cryptographic payload seal over everything after the 160-byte header
    // (including section directory + all section payloads) bound with seal digests.
    let payload_digest = compute_payload_seal(&seal, &image[SECTION_DIR_OFFSET..]);

    let flags = if options.veb_dfs_clustering {
        FLAG_VEB_DFS_CLUSTERED
    } else {
        0
    };
    let total_bytes = image.len() as u64;
    image[0..8].copy_from_slice(&BASE_IMAGE_MAGIC);
    image[8..12].copy_from_slice(&BASE_IMAGE_VERSION.to_le_bytes());
    image[12..16].copy_from_slice(&flags.to_le_bytes());
    image[16..24].copy_from_slice(&total_bytes.to_le_bytes());
    image[24..32].copy_from_slice(&(interned.len() as u64).to_le_bytes());
    image[32..64].copy_from_slice(&seal.authority_digest);
    image[64..96].copy_from_slice(&seal.inputs_digest);
    image[96..128].copy_from_slice(&seal.logical_root);
    image[128..160].copy_from_slice(&payload_digest.0);

    let stats = BaseImageBuildStats {
        constant_count: interned.len(),
        name_node_count: arena.name_count(),
        level_node_count: arena.level_count(),
        expr_node_count: arena.expr_count(),
        total_bytes: image.len(),
        bbhash_bits_per_key: mphf.bits_per_key(),
        bbhash_levels: mphf.level_count(),
        bbhash_fallback_keys: mphf.fallback_count(),
        flat_mean_edge_span: flat_span,
        packed_mean_edge_span: packed_span,
    };
    Ok((image, stats))
}

fn compute_payload_seal(seal: &BaseImageSeal, body: &[u8]) -> Digest {
    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(&BASE_IMAGE_MAGIC);
    h.update(&BASE_IMAGE_VERSION.to_le_bytes());
    h.update(&seal.authority_digest);
    h.update(&seal.inputs_digest);
    h.update(&seal.logical_root);
    h.update_parallel(body);
    h.finalize()
}

/// Crash-atomic FL-INV-05 publication of a sealed `fln.baseimg/1` file:
/// writes to a sibling `.candidate.<pid>.<seq>` file, calls `sync_all()`, and
/// atomically renames into `dest`.
pub fn write_base_image_atomic(dest: &Path, bytes: &[u8]) -> Result<(), BaseImageError> {
    if let Some(parent) = dest.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)?;
    }
    let pid = std::process::id();
    let seq = ATOMIC_PUBLISH_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = dest
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("base.baseimg");
    let candidate = dest.with_file_name(format!(".{file_name}.candidate.{pid}.{seq}"));
    {
        let mut f: File = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)?;
        f.write_all(bytes)?;
        f.sync_all()?;
    }
    std::fs::rename(&candidate, dest)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Sealed Mmap Reader (`MappedBaseImage`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct SectionSpan {
    offset: usize,
    len: usize,
}

impl SectionSpan {
    fn slice(self, backing: &[u8]) -> &[u8] {
        &backing[self.offset..self.offset + self.len]
    }
}

/// Sealed, kernel-enforced read-only `mmap`'d `fln.baseimg/1` image backed by
/// `fln_unsafe_region::mapping::RegionMapping`.
///
/// Multiple concurrent `lean`, `lake`, and `Lantern` processes mapping the same
/// file share clean read-only OS pages (`Shared_Clean` / `Pss`), with O(1)
/// constant lookup via BBHash MPHF and zero heap deserialization of untouched
/// declarations.
pub struct MappedBaseImage {
    mapping: RegionMapping,
    seal: BaseImageSeal,
    flags: u32,
    constant_count: usize,
    mphf: BbHashMphf,
    sec_fst: SectionSpan,
    sec_strings: SectionSpan,
    sec_names: SectionSpan,
    sec_levels: SectionSpan,
    sec_exprs: SectionSpan,
    sec_constants: SectionSpan,
    sec_grammar: SectionSpan,
    sec_discr_tree: SectionSpan,
    slots: SlotMemo,
}

/// The answers of [`MappedBaseImage::lookup_slot`]. The mapping never changes, so neither do
/// they; finding one anew hashes the whole name cryptographically and compares it with the image.
///
/// All threads ask for the same few names most of the time, so they would wait for each other at
/// the lock of a table that is chosen by name. Each asks a table of its own first. Threads whose
/// numbers are far apart can have the same one; it holds the same answers for both.
struct SlotMemo {
    by_thread: [SlotShard; Self::SHARDS],
    by_name: [SlotShard; Self::SHARDS],
}

/// With a cache line of its own, since taking the lock writes to it.
#[derive(Default)]
#[repr(align(64))]
struct SlotShard(RwLock<FastMap<Name, Option<u32>>>);

impl SlotShard {
    /// Entries kept per shard. Later names are looked up elsewhere each time.
    const ENTRIES: usize = 4_096;

    fn get(&self, name: &Name) -> Option<Option<u32>> {
        let shard = self.0.read().unwrap_or_else(PoisonError::into_inner);
        shard.get(name).copied()
    }

    fn insert(&self, name: &Name, slot: Option<u32>) {
        let mut shard = self.0.write().unwrap_or_else(PoisonError::into_inner);
        if shard.len() < Self::ENTRIES {
            shard.insert(name.clone(), slot);
        }
    }
}

impl SlotMemo {
    const SHARDS: usize = 64;

    fn new() -> Self {
        Self {
            by_thread: std::array::from_fn(|_| SlotShard::default()),
            by_name: std::array::from_fn(|_| SlotShard::default()),
        }
    }

    fn of_this_thread(&self) -> &SlotShard {
        static THREADS: AtomicUsize = AtomicUsize::new(0);
        thread_local! {
            static NUMBER: usize = THREADS.fetch_add(1, Ordering::Relaxed);
        }
        &self.by_thread[NUMBER.with(|number| *number) % Self::SHARDS]
    }

    fn of_name(&self, name: &Name) -> &SlotShard {
        &self.by_name[usize::from(name.hash().to_le_bytes()[0]) % Self::SHARDS]
    }

    fn get(&self, name: &Name) -> Option<Option<u32>> {
        let own = self.of_this_thread();
        own.get(name).or_else(|| {
            let slot = self.of_name(name).get(name)?;
            own.insert(name, slot);
            Some(slot)
        })
    }

    fn insert(&self, name: &Name, slot: Option<u32>) {
        self.of_this_thread().insert(name, slot);
        self.of_name(name).insert(name, slot);
    }
}

// RegionMapping owns a sealed read-only mapping (`PROT_READ` enforced by the
// kernel); all methods on MappedBaseImage are purely read-only over `&self`.
// `RegionMapping` itself stores `addr: usize`, `len: usize`, `sealed: bool` so
// Rust already auto-derives `Send + Sync` with zero `unsafe impl`!

impl fmt::Debug for MappedBaseImage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MappedBaseImage")
            .field("mapped_len", &self.mapping.len())
            .field("sealed", &self.mapping.is_sealed())
            .field("constant_count", &self.constant_count)
            .field("seal", &self.seal)
            .finish()
    }
}

impl fln_env::base_layer::EnvBaseLayer for MappedBaseImage {
    fn base_seal(&self) -> fln_env::base_layer::BaseLayerSeal {
        fln_env::base_layer::BaseLayerSeal {
            authority_digest: self.seal.authority_digest,
            inputs_digest: self.seal.inputs_digest,
            logical_root: fln_hash::root::LogicalRoot(Digest(self.seal.logical_root)),
        }
    }

    fn base_constant_count(&self) -> usize {
        self.constant_count
    }

    fn base_contains_constant(&self, name: &Name) -> Result<bool, String> {
        self.contains_constant(name).map_err(|e| e.to_string())
    }

    fn base_get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>, String> {
        self.get_constant(name).map_err(|e| e.to_string())
    }

    fn base_prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, String> {
        self.prefix_search(prefix, limit).map_err(|e| e.to_string())
    }

    fn base_lookup_slot(&self, name: &Name) -> Result<Option<u32>, String> {
        self.lookup_slot(name).map_err(|e| e.to_string())
    }

    fn base_decode_slot(&self, slot: u32) -> Result<ConstantInfo, String> {
        self.decode_constant_at_slot(slot)
            .map_err(|e| e.to_string())
    }

    fn base_decode_statement(&self, slot: u32) -> Option<Result<ConstantVal, String>> {
        Some(
            self.decode_statement_at_slot(slot)
                .map_err(|e| e.to_string()),
        )
    }

    fn base_slot_name(&self, slot: u32) -> Result<Name, String> {
        self.slot_name(slot).map_err(|e| e.to_string())
    }

    fn base_slot_has_name(&self, slot: u32, name: &Name) -> Option<bool> {
        let mut r = self.constant_reader_at_slot(slot).ok()?;
        let _digest = r.read_u64().ok()?;
        self.name_equals_node(r.read_u32().ok()?, name).ok()
    }

    fn base_slot_kind_tag(&self, slot: u32) -> Result<u8, String> {
        self.slot_kind_tag(slot).map_err(|e| e.to_string())
    }

    fn base_slot_leaf_str(&self, slot: u32) -> Option<Option<&str>> {
        self.slot_leaf_str(slot)
    }

    fn base_slot_numeric_suffix(&self, slot: u32) -> Option<(usize, bool)> {
        self.slot_numeric_suffix(slot)
    }

    fn base_aux_blobs(&self) -> (&[u8], &[u8]) {
        (self.grammar_blob(), self.discr_tree_blob())
    }

    fn base_slot_is_valid_class(&self, slot: u32) -> Option<bool> {
        self.slot_is_valid_class(slot).ok()
    }

    fn base_slot_is_safe_abbrev_defn(&self, slot: u32) -> Option<bool> {
        self.slot_is_safe_abbrev_defn(slot).ok()
    }

    fn base_slot_is_non_mutual_defn(&self, slot: u32) -> Option<bool> {
        self.slot_is_non_mutual_defn(slot).ok()
    }

    fn base_slot_instance_type_head(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<fln_env::base_layer::BaseInstanceTypeHead> {
        self.slot_instance_type_head(slot, remaining)
    }

    fn base_slot_class_forall_sort_arity(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<Result<Option<u32>, ()>> {
        self.slot_class_forall_sort_arity(slot, remaining)
    }

    fn base_scan_hygienic_names(
        &self,
        max_work: usize,
        max_components: usize,
    ) -> Option<
        Result<fln_env::base_layer::BaseHygienicScan, fln_env::base_layer::BaseHygienicScanError>,
    > {
        self.scan_hygienic_names(max_work, max_components)
    }
}

impl MappedBaseImage {
    /// Open, `mmap`, kernel-seal (`PROT_READ`), and cryptographically verify a
    /// `fln.baseimg/1` file against `expected_seal`.
    ///
    /// If `expected_seal` is `Some(seal)`, `authority_digest`, `inputs_digest`,
    /// and `logical_root` MUST all match bit-for-bit or opening fails closed.
    pub fn open(path: &Path, expected_seal: Option<BaseImageSeal>) -> Result<Self, BaseImageError> {
        let mut mapping = RegionMapping::map_file_private(path)?;
        mapping.seal()?;
        Self::from_sealed_mapping(mapping, expected_seal)
    }

    fn from_sealed_mapping(
        mapping: RegionMapping,
        expected_seal: Option<BaseImageSeal>,
    ) -> Result<Self, BaseImageError> {
        let bytes = mapping.as_slice();
        if bytes.len() < PAYLOAD_START_OFFSET {
            return Err(BaseImageError::Truncated {
                expected: PAYLOAD_START_OFFSET,
                observed: bytes.len(),
            });
        }
        let magic: [u8; 8] = bytes[0..8].try_into().expect("8 magic bytes");
        if magic != BASE_IMAGE_MAGIC {
            return Err(BaseImageError::BadMagic(magic));
        }
        let version = u32::from_le_bytes(bytes[8..12].try_into().expect("4 bytes"));
        if version != BASE_IMAGE_VERSION {
            return Err(BaseImageError::UnsupportedVersion(version));
        }
        let flags = u32::from_le_bytes(bytes[12..16].try_into().expect("4 bytes"));
        let total_bytes = u64::from_le_bytes(bytes[16..24].try_into().expect("8 bytes"));
        if total_bytes != bytes.len() as u64 {
            return Err(BaseImageError::TotalLengthMismatch {
                header: total_bytes,
                mapped: bytes.len(),
            });
        }
        let constant_count =
            u64::from_le_bytes(bytes[24..32].try_into().expect("8 bytes")) as usize;
        let seal = BaseImageSeal {
            authority_digest: bytes[32..64].try_into().expect("32 bytes"),
            inputs_digest: bytes[64..96].try_into().expect("32 bytes"),
            logical_root: bytes[96..128].try_into().expect("32 bytes"),
        };
        let stored_payload_digest: [u8; 32] = bytes[128..160].try_into().expect("32 bytes");

        if let Some(exp) = expected_seal {
            if seal.authority_digest != exp.authority_digest {
                return Err(BaseImageError::AuthorityMismatch);
            }
            if seal.inputs_digest != exp.inputs_digest {
                return Err(BaseImageError::InputsDigestMismatch);
            }
            if seal.logical_root != exp.logical_root {
                return Err(BaseImageError::LogicalRootMismatch);
            }
        }

        // Verify cryptographic payload seal BEFORE trusting any section offset!
        let actual_digest = compute_payload_seal(&seal, &bytes[SECTION_DIR_OFFSET..]);
        if actual_digest.0 != stored_payload_digest {
            return Err(BaseImageError::SealDigestMismatch);
        }

        let mut spans: [Option<SectionSpan>; SECTION_COUNT] = [None; SECTION_COUNT];
        let expected_tags = [
            TAG_BBHASH,
            TAG_FST_NAMES,
            TAG_STRING_POOL,
            TAG_NAME_NODES,
            TAG_LEVEL_NODES,
            TAG_EXPR_SLAB,
            TAG_CONSTANTS,
            TAG_GRAMMAR_BLOB,
            TAG_DISCR_TREE_BLOB,
        ];
        for (idx, &expected_tag) in expected_tags.iter().enumerate() {
            let base = SECTION_DIR_OFFSET + idx * SECTION_ENTRY_BYTES;
            let tag = u32::from_le_bytes(bytes[base..base + 4].try_into().expect("4 bytes"));
            let off_u64 =
                u64::from_le_bytes(bytes[base + 8..base + 16].try_into().expect("8 bytes"));
            let len_u64 =
                u64::from_le_bytes(bytes[base + 16..base + 24].try_into().expect("8 bytes"));
            if tag != expected_tag {
                return Err(BaseImageError::BadSectionTable("section tag mismatch"));
            }
            let offset = usize::try_from(off_u64)
                .map_err(|_| BaseImageError::BadSectionTable("section offset overflow"))?;
            let len = usize::try_from(len_u64)
                .map_err(|_| BaseImageError::BadSectionTable("section length overflow"))?;
            if offset < PAYLOAD_START_OFFSET || !offset.is_multiple_of(8) {
                return Err(BaseImageError::BadSectionTable(
                    "section misaligned or overlaps header",
                ));
            }
            let end = offset
                .checked_add(len)
                .ok_or(BaseImageError::BadSectionTable("section end overflow"))?;
            if end > bytes.len() {
                return Err(BaseImageError::BadSectionTable("section extends past EOF"));
            }
            spans[idx] = Some(SectionSpan { offset, len });
        }

        let sec_bbhash = spans[0].expect("bbhash section");
        let sec_fst = spans[1].expect("fst section");
        let sec_strings = spans[2].expect("strings section");
        let sec_names = spans[3].expect("names section");
        let sec_levels = spans[4].expect("levels section");
        let sec_exprs = spans[5].expect("exprs section");
        let sec_constants = spans[6].expect("constants section");
        let sec_grammar = spans[7].expect("grammar section");
        let sec_discr_tree = spans[8].expect("discr_tree section");

        let mphf = BbHashMphf::decode(sec_bbhash.slice(bytes))?;
        if mphf.key_count() != constant_count {
            return Err(BaseImageError::CorruptPayload(
                "bbhash key count disagrees with header constant count",
            ));
        }

        Ok(Self {
            mapping,
            seal,
            flags,
            constant_count,
            mphf,
            slots: SlotMemo::new(),
            sec_fst,
            sec_strings,
            sec_names,
            sec_levels,
            sec_exprs,
            sec_constants,
            sec_grammar,
            sec_discr_tree,
        })
    }

    pub fn is_sealed(&self) -> bool {
        self.mapping.is_sealed()
    }

    pub fn mapped_len(&self) -> usize {
        self.mapping.len()
    }

    pub fn flags(&self) -> u32 {
        self.flags
    }

    pub fn grammar_blob(&self) -> &[u8] {
        self.sec_grammar.slice(self.mapping.as_slice())
    }

    pub fn discr_tree_blob(&self) -> &[u8] {
        self.sec_discr_tree.slice(self.mapping.as_slice())
    }

    /// Borrow a string slice from the mapped string pool with strict bounds & UTF-8 checks.
    fn decode_str(&self, off: u32, len: u32) -> Result<&str, BaseImageError> {
        let pool = self.sec_strings.slice(self.mapping.as_slice());
        let start = off as usize;
        let end = start
            .checked_add(len as usize)
            .ok_or(BaseImageError::CorruptPayload("string offset overflow"))?;
        if end > pool.len() {
            return Err(BaseImageError::CorruptPayload("string slice out of bounds"));
        }
        std::str::from_utf8(&pool[start..end])
            .map_err(|_| BaseImageError::CorruptPayload("string pool invalid utf-8"))
    }

    fn decode_name(&self, name_id: u32) -> Result<Name, BaseImageError> {
        let sec = self.sec_names.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return Err(BaseImageError::CorruptPayload("name section truncated"));
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().expect("4 bytes"));
        let mut chain: Vec<(u8, u8, u64)> = Vec::new();
        let mut cur = name_id;
        for _ in 0..MAX_DECODE_DEPTH {
            if cur >= count {
                return Err(BaseImageError::CorruptPayload("name_id out of bounds"));
            }
            let pos = 4 + (cur as usize) * 16;
            if pos + 16 > sec.len() {
                return Err(BaseImageError::CorruptPayload("name record truncated"));
            }
            let kind = sec[pos];
            let overflowed = sec[pos + 1];
            let parent = u32::from_le_bytes(sec[pos + 4..pos + 8].try_into().expect("4 bytes"));
            let payload = u64::from_le_bytes(sec[pos + 8..pos + 16].try_into().expect("8 bytes"));
            if kind == 0 {
                let mut acc = Name::anonymous();
                for (ckind, covf, cpay) in chain.into_iter().rev() {
                    match ckind {
                        1 => {
                            let off = cpay as u32;
                            let len = (cpay >> 32) as u32;
                            let s = self.decode_str(off, len)?;
                            acc = Name::str(acc, s);
                        }
                        2 => {
                            acc = if covf != 0 {
                                Name::num_overflowing(acc, cpay)
                            } else {
                                Name::num(acc, cpay)
                            };
                        }
                        _ => return Err(BaseImageError::CorruptPayload("unknown name node kind")),
                    }
                }
                return Ok(acc);
            }
            if parent == cur {
                return Err(BaseImageError::CorruptPayload("cyclic name parent"));
            }
            chain.push((kind, overflowed, payload));
            cur = parent;
        }
        Err(BaseImageError::CorruptPayload("name depth exceeded limit"))
    }

    fn decode_level(&self, level_id: u32) -> Result<Level, BaseImageError> {
        let sec = self.sec_levels.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return Err(BaseImageError::CorruptPayload("level section truncated"));
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().expect("4 bytes"));
        let read_rec = |id: u32| -> Result<(u8, u32, u32), BaseImageError> {
            if id >= count {
                return Err(BaseImageError::CorruptPayload("level_id out of bounds"));
            }
            let pos = 4 + (id as usize) * 12;
            if pos + 12 > sec.len() {
                return Err(BaseImageError::CorruptPayload("level record truncated"));
            }
            let kind = sec[pos];
            let a = u32::from_le_bytes(sec[pos + 4..pos + 8].try_into().expect("4 bytes"));
            let b = u32::from_le_bytes(sec[pos + 8..pos + 12].try_into().expect("4 bytes"));
            Ok((kind, a, b))
        };

        let mut built: FastMap<u32, Level> = FastMap::default();
        let mut stack: Vec<(u32, bool)> = vec![(level_id, false)];
        let mut steps = 0usize;
        while let Some((cur, exiting)) = stack.pop() {
            steps += 1;
            if steps > MAX_DECODE_DEPTH {
                return Err(BaseImageError::CorruptPayload(
                    "level decode cycle/depth limit",
                ));
            }
            if built.contains_key(&cur) {
                continue;
            }
            let (kind, a, b) = read_rec(cur)?;
            if !exiting {
                stack.push((cur, true));
                match kind {
                    1 => stack.push((a, false)),
                    2 | 3 => {
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                    _ => {}
                }
            } else {
                let lvl = match kind {
                    0 => Level::zero(),
                    1 => Level::succ(built[&a].clone())
                        .map_err(|_| BaseImageError::CorruptPayload("level succ too deep"))?,
                    2 => Level::max(built[&a].clone(), built[&b].clone())
                        .map_err(|_| BaseImageError::CorruptPayload("level max too deep"))?,
                    3 => Level::imax(built[&a].clone(), built[&b].clone())
                        .map_err(|_| BaseImageError::CorruptPayload("level imax too deep"))?,
                    4 => Level::param(self.decode_name(a)?),
                    5 => Level::mvar(fln_core::level::LMVarId(self.decode_name(a)?)),
                    _ => return Err(BaseImageError::CorruptPayload("unknown level kind")),
                };
                built.insert(cur, lvl);
            }
        }
        built
            .remove(&level_id)
            .ok_or(BaseImageError::CorruptPayload("level root missing"))
    }

    fn decode_expr(&self, root_id: u32) -> Result<Expr, BaseImageError> {
        let sec = self.sec_exprs.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return Err(BaseImageError::CorruptPayload("expr section truncated"));
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().expect("4 bytes"));
        let records_start = 4usize
            .checked_add((count as usize).saturating_mul(4))
            .ok_or(BaseImageError::CorruptPayload("expr offset table overflow"))?;
        if records_start > sec.len() {
            return Err(BaseImageError::CorruptPayload("expr offsets truncated"));
        }
        let records = &sec[records_start..];
        let reader_for = |id: u32| -> Result<SliceReader<'_>, BaseImageError> {
            if id >= count {
                return Err(BaseImageError::CorruptPayload("expr_id out of bounds"));
            }
            let p = 4 + (id as usize) * 4;
            let off = u32::from_le_bytes(sec[p..p + 4].try_into().expect("4 bytes")) as usize;
            if off >= records.len() {
                return Err(BaseImageError::CorruptPayload(
                    "expr record offset out of bounds",
                ));
            }
            Ok(SliceReader::new(&records[off..]))
        };

        let mut built: FastMap<u32, Expr> = FastMap::default();
        let mut stack: Vec<(u32, bool)> = vec![(root_id, false)];
        // A node is entered once unless it is in itself, and puts at most four entries here.
        let most = (count as usize).saturating_mul(4).saturating_add(1);
        let mut steps = 0usize;
        while let Some((cur, exiting)) = stack.pop() {
            steps += 1;
            if steps > most {
                return Err(BaseImageError::CorruptPayload(
                    "expr decode cycle/depth limit",
                ));
            }
            if built.contains_key(&cur) {
                continue;
            }
            let mut r = reader_for(cur)?;
            let tag = r.read_u8()?;
            if !exiting {
                stack.push((cur, true));
                match tag {
                    0 | 1 | 2 | 3 | 4 | 9 => {}
                    5 => {
                        let f = r.read_u32()?;
                        let a = r.read_u32()?;
                        stack.push((a, false));
                        stack.push((f, false));
                    }
                    6 | 7 => {
                        let _bi = r.read_u8()?;
                        let _bn = r.read_u32()?;
                        let bt = r.read_u32()?;
                        let bd = r.read_u32()?;
                        stack.push((bd, false));
                        stack.push((bt, false));
                    }
                    8 => {
                        let _nd = r.read_u8()?;
                        let _dn = r.read_u32()?;
                        let ty = r.read_u32()?;
                        let val = r.read_u32()?;
                        let bd = r.read_u32()?;
                        stack.push((bd, false));
                        stack.push((val, false));
                        stack.push((ty, false));
                    }
                    10 => {
                        let inner = r.read_u32()?;
                        stack.push((inner, false));
                    }
                    11 => {
                        let _sn = r.read_u32()?;
                        let _idx = r.read_u64()?;
                        let inner = r.read_u32()?;
                        stack.push((inner, false));
                    }
                    _ => return Err(BaseImageError::CorruptPayload("unknown expr tag")),
                }
            } else {
                let expr = match tag {
                    0 => {
                        let idx = r.read_u32()?;
                        Expr::bvar(idx)
                            .map_err(|_| BaseImageError::CorruptPayload("bvar out of range"))?
                    }
                    1 => Expr::fvar(FVarId(self.decode_name(r.read_u32()?)?)),
                    2 => Expr::mvar(MVarId(self.decode_name(r.read_u32()?)?)),
                    3 => Expr::sort(self.decode_level(r.read_u32()?)?),
                    4 => {
                        let name = self.decode_name(r.read_u32()?)?;
                        let lcount = r.read_u32()? as usize;
                        let mut levels = Vec::with_capacity(lcount);
                        for _ in 0..lcount {
                            levels.push(self.decode_level(r.read_u32()?)?);
                        }
                        Expr::const_(name, levels)
                    }
                    5 => {
                        let f = r.read_u32()?;
                        let a = r.read_u32()?;
                        Expr::app(built[&f].clone(), built[&a].clone())
                    }
                    6 | 7 => {
                        let bi = decode_binder_info(r.read_u8()?)?;
                        let bn = self.decode_name(r.read_u32()?)?;
                        let bt = r.read_u32()?;
                        let bd = r.read_u32()?;
                        if tag == 6 {
                            Expr::lam(bn, built[&bt].clone(), built[&bd].clone(), bi)
                        } else {
                            Expr::forall_e(bn, built[&bt].clone(), built[&bd].clone(), bi)
                        }
                    }
                    8 => {
                        let non_dep = r.read_u8()? != 0;
                        let dn = self.decode_name(r.read_u32()?)?;
                        let ty = r.read_u32()?;
                        let val = r.read_u32()?;
                        let bd = r.read_u32()?;
                        Expr::let_e(
                            dn,
                            built[&ty].clone(),
                            built[&val].clone(),
                            built[&bd].clone(),
                            non_dep,
                        )
                    }
                    9 => {
                        let lkind = r.read_u8()?;
                        let lit = match lkind {
                            0 => {
                                let nlimbs = r.read_u32()? as usize;
                                let mut limbs = Vec::with_capacity(nlimbs);
                                for _ in 0..nlimbs {
                                    limbs.push(r.read_u64()?);
                                }
                                Literal::Nat(NatLit::from_limbs_le(limbs))
                            }
                            1 => {
                                let off = r.read_u32()?;
                                let len = r.read_u32()?;
                                Literal::Str(self.decode_str(off, len)?.to_owned())
                            }
                            _ => return Err(BaseImageError::CorruptPayload("unknown lit tag")),
                        };
                        Expr::lit(lit)
                    }
                    10 => {
                        let inner = r.read_u32()?;
                        let ecount = r.read_u32()? as usize;
                        let mut entries = Vec::with_capacity(ecount);
                        for _ in 0..ecount {
                            let k = self.decode_name(r.read_u32()?)?;
                            let vtag = r.read_u8()?;
                            let val = match vtag {
                                0 => {
                                    let off = r.read_u32()?;
                                    let len = r.read_u32()?;
                                    DataValue::OfString(self.decode_str(off, len)?.to_owned())
                                }
                                1 => DataValue::OfBool(r.read_u8()? != 0),
                                2 => DataValue::OfName(self.decode_name(r.read_u32()?)?),
                                3 => DataValue::OfNat(r.read_u64()?),
                                4 => DataValue::OfInt(r.read_i64()?),
                                5 => DataValue::OfSyntax(SyntaxHandle(r.read_u64()?)),
                                _ => {
                                    return Err(BaseImageError::CorruptPayload(
                                        "unknown DataValue tag",
                                    ));
                                }
                            };
                            entries.push((k, val));
                        }
                        Expr::mdata(KVMap::from_entries(entries), built[&inner].clone())
                    }
                    11 => {
                        let sn = self.decode_name(r.read_u32()?)?;
                        let idx = r.read_u64()?;
                        let inner = r.read_u32()?;
                        Expr::proj(sn, idx, built[&inner].clone())
                    }
                    _ => return Err(BaseImageError::CorruptPayload("unknown expr tag")),
                };
                built.insert(cur, expr);
            }
        }
        built
            .remove(&root_id)
            .ok_or(BaseImageError::CorruptPayload("expr root missing"))
    }

    fn constant_reader_at_slot(&self, slot: u32) -> Result<SliceReader<'_>, BaseImageError> {
        let sec = self.sec_constants.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return Err(BaseImageError::CorruptPayload(
                "constants section truncated",
            ));
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().expect("4 bytes"));
        if slot >= count {
            return Err(BaseImageError::CorruptPayload(
                "constant slot out of bounds",
            ));
        }
        let records_start = 4usize
            .checked_add((count as usize).saturating_mul(4))
            .ok_or(BaseImageError::CorruptPayload("constant offsets overflow"))?;
        if records_start > sec.len() {
            return Err(BaseImageError::CorruptPayload("constant offsets truncated"));
        }
        let p = 4 + (slot as usize) * 4;
        let off = u32::from_le_bytes(sec[p..p + 4].try_into().expect("4 bytes")) as usize;
        let records = &sec[records_start..];
        if off >= records.len() {
            return Err(BaseImageError::CorruptPayload(
                "constant record offset out of bounds",
            ));
        }
        Ok(SliceReader::new(&records[off..]))
    }

    fn decode_name_vec(&self, r: &mut SliceReader<'_>) -> Result<Vec<Name>, BaseImageError> {
        let len = r.read_u32()? as usize;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.decode_name(r.read_u32()?)?);
        }
        Ok(out)
    }
    /// Zero-allocation exact equality check between a mapped name node `name_id`
    /// and a live `&Name`, walking leaf-to-root in lockstep with strict bounds
    /// and cycle checks.
    fn name_equals_node(&self, name_id: u32, name: &Name) -> Result<bool, BaseImageError> {
        let sec = self.sec_names.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return Err(BaseImageError::CorruptPayload("name section truncated"));
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().expect("4 bytes"));
        let mut cur_id = name_id;
        let mut cur_name = name;
        for _ in 0..MAX_DECODE_DEPTH {
            if cur_id >= count {
                return Err(BaseImageError::CorruptPayload("name_id out of bounds"));
            }
            let pos = 4 + (cur_id as usize) * 16;
            if pos + 16 > sec.len() {
                return Err(BaseImageError::CorruptPayload("name record truncated"));
            }
            let kind = sec[pos];
            let overflowed = sec[pos + 1];
            let parent = u32::from_le_bytes(sec[pos + 4..pos + 8].try_into().expect("4 bytes"));
            let payload = u64::from_le_bytes(sec[pos + 8..pos + 16].try_into().expect("8 bytes"));
            match (kind, cur_name.leaf_view()) {
                (0, fln_core::name::LeafView::Anonymous) => return Ok(true),
                (1, fln_core::name::LeafView::Str(s)) => {
                    let off = payload as u32;
                    let len = (payload >> 32) as u32;
                    if len as usize != s.len() || self.decode_str(off, len)? != s {
                        return Ok(false);
                    }
                }
                (2, fln_core::name::LeafView::Num(n)) => {
                    if payload != n || (overflowed != 0) != cur_name.component_overflowed() {
                        return Ok(false);
                    }
                }
                (0..=2, _) => return Ok(false),
                _ => return Err(BaseImageError::CorruptPayload("unknown name node kind")),
            }
            if parent == cur_id {
                return Err(BaseImageError::CorruptPayload("cyclic name parent"));
            }
            cur_id = parent;
            cur_name = match cur_name.parent_ref() {
                Some(p) => p,
                None => return Ok(false),
            };
        }
        Err(BaseImageError::CorruptPayload("name depth exceeded limit"))
    }

    /// How many numbers end the name at `slot`, and whether `_hyg` stands before them.
    fn slot_numeric_suffix(&self, slot: u32) -> Option<(usize, bool)> {
        let mut r = self.constant_reader_at_slot(slot).ok()?;
        let _digest = r.read_u64().ok()?;
        let mut node = r.read_u32().ok()?;
        let names = self.sec_names.slice(self.mapping.as_slice());
        for depth in 0..MAX_DECODE_DEPTH {
            let at = usize::try_from(node)
                .ok()?
                .checked_mul(16)?
                .checked_add(4)?;
            let record = names.get(at..at.checked_add(16)?)?;
            let word =
                |at: usize| Some(u32::from_le_bytes(record.get(at..at + 4)?.try_into().ok()?));
            match record[0] {
                2 => node = word(4)?,
                1 => return Some((depth, self.decode_str(word(8)?, word(12)?).ok()? == "_hyg")),
                _ => return Some((depth, false)),
            }
        }
        None
    }

    /// O(1) BBHash MPHF slot lookup with exact name-digest and zero-allocation
    /// canonical-name verification.
    pub fn lookup_slot(&self, name: &Name) -> Result<Option<u32>, BaseImageError> {
        if let Some(slot) = self.slots.get(name) {
            return Ok(slot);
        }
        let slot = self.find_slot(name)?;
        self.slots.insert(name, slot);
        Ok(slot)
    }

    fn find_slot(&self, name: &Name) -> Result<Option<u32>, BaseImageError> {
        let digest = canonical_name_digest(name);
        let Some(slot) = self.mphf.lookup(digest) else {
            return Ok(None);
        };
        let mut r = self.constant_reader_at_slot(slot)?;
        let stored_digest = r.read_u64()?;
        if stored_digest != digest {
            return Ok(None);
        }
        if !self.name_equals_node(r.read_u32()?, name)? {
            return Ok(None);
        }
        Ok(Some(slot))
    }

    /// Decode only the canonical `Name` of constant `slot` without decoding `Expr` payloads.
    pub fn slot_name(&self, slot: u32) -> Result<Name, BaseImageError> {
        let mut r = self.constant_reader_at_slot(slot)?;
        let _stored_digest = r.read_u64()?;
        self.decode_name(r.read_u32()?)
    }

    /// Zero-allocation scan over all constant slots in `sec_constants` and
    /// 16-byte `sec_names` records to collect only `._hyg.<num>*` macro-hygiene
    /// names while accounting exact suffix work (`1 + suffix_depth` per slot).
    /// Returns `None` on any section corruption so callers fall back fail-closed.
    pub fn scan_hygienic_names(
        &self,
        max_work: usize,
        max_components: usize,
    ) -> Option<
        Result<fln_env::base_layer::BaseHygienicScan, fln_env::base_layer::BaseHygienicScanError>,
    > {
        use fln_env::base_layer::{BaseHygienicScan, BaseHygienicScanError};

        let bytes = self.mapping.as_slice();
        let const_sec = self.sec_constants.slice(bytes);
        let name_sec = self.sec_names.slice(bytes);
        let str_pool = self.sec_strings.slice(bytes);
        if const_sec.len() < 4 || name_sec.len() < 4 {
            return None;
        }
        let const_count = u32::from_le_bytes(const_sec[0..4].try_into().ok()?) as usize;
        if const_count != self.constant_count {
            return None;
        }
        let records_start = 4usize.checked_add(const_count.checked_mul(4)?)?;
        if records_start > const_sec.len() {
            return None;
        }
        let records = &const_sec[records_start..];
        let name_count = u32::from_le_bytes(name_sec[0..4].try_into().ok()?);
        let name_bytes_need = 4usize.checked_add((name_count as usize).checked_mul(16)?)?;
        if name_bytes_need > name_sec.len() {
            return None;
        }

        let mut work = 0usize;
        let mut hygienic_names = Vec::new();
        for slot in 0..const_count {
            work = match work.checked_add(1).filter(|used| *used <= max_work) {
                Some(w) => w,
                None => return Some(Err(BaseHygienicScanError::WorkLimit)),
            };
            let off_pos = 4 + slot * 4;
            let rec_off =
                u32::from_le_bytes(const_sec[off_pos..off_pos + 4].try_into().ok()?) as usize;
            let name_id_end = rec_off.checked_add(12)?;
            if name_id_end > records.len() {
                return None;
            }
            let name_id = u32::from_le_bytes(records[rec_off + 8..name_id_end].try_into().ok()?);
            let mut cur = name_id;
            let mut suffix_depth = 0usize;
            loop {
                if cur >= name_count {
                    return None;
                }
                let pos = 4 + (cur as usize) * 16;
                let kind = name_sec[pos];
                if kind == 2 {
                    suffix_depth += 1;
                    if suffix_depth > max_components {
                        return Some(Err(BaseHygienicScanError::DepthLimit));
                    }
                    work = match work.checked_add(1).filter(|used| *used <= max_work) {
                        Some(w) => w,
                        None => return Some(Err(BaseHygienicScanError::WorkLimit)),
                    };
                    let parent = u32::from_le_bytes(name_sec[pos + 4..pos + 8].try_into().ok()?);
                    if parent == cur {
                        return None;
                    }
                    cur = parent;
                    continue;
                }
                if kind == 1 {
                    let payload = u64::from_le_bytes(name_sec[pos + 8..pos + 16].try_into().ok()?);
                    let off = payload as u32 as usize;
                    let len = (payload >> 32) as u32 as usize;
                    if len == 4
                        && let Some(slice) = off.checked_add(4).and_then(|e| str_pool.get(off..e))
                        && slice == b"_hyg"
                    {
                        hygienic_names.push(self.decode_name(name_id).ok()?);
                    }
                } else if kind != 0 {
                    return None;
                }
                break;
            }
        }
        Some(Ok(BaseHygienicScan {
            suffix_work: work,
            hygienic_names,
        }))
    }

    /// Borrow the leaf string component of `slot`'s canonical `Name` directly
    /// from the sealed `mmap` (`Some(Some(s))` for `Str`, `Some(None)` for
    /// `Num`/`Anonymous`, `None` on corruption) with zero heap allocation.
    pub fn slot_leaf_str(&self, slot: u32) -> Option<Option<&str>> {
        let bytes = self.mapping.as_slice();
        let const_sec = self.sec_constants.slice(bytes);
        let name_sec = self.sec_names.slice(bytes);
        let str_pool = self.sec_strings.slice(bytes);
        let slot_idx = usize::try_from(slot).ok()?;
        if slot_idx >= self.constant_count || const_sec.len() < 4 || name_sec.len() < 4 {
            return None;
        }
        let records_start = 4usize.checked_add(self.constant_count.checked_mul(4)?)?;
        if records_start > const_sec.len() {
            return None;
        }
        let off_pos = 4 + slot_idx * 4;
        let rec_off = u32::from_le_bytes(const_sec[off_pos..off_pos + 4].try_into().ok()?) as usize;
        let records = &const_sec[records_start..];
        let name_id_end = rec_off.checked_add(12)?;
        if name_id_end > records.len() {
            return None;
        }
        let name_id = u32::from_le_bytes(records[rec_off + 8..name_id_end].try_into().ok()?);
        let name_count = u32::from_le_bytes(name_sec[0..4].try_into().ok()?);
        if name_id >= name_count {
            return None;
        }
        let pos = 4usize.checked_add((name_id as usize).checked_mul(16)?)?;
        if pos + 16 > name_sec.len() {
            return None;
        }
        match name_sec[pos] {
            1 => {
                let payload = u64::from_le_bytes(name_sec[pos + 8..pos + 16].try_into().ok()?);
                let off = payload as u32 as usize;
                let len = (payload >> 32) as u32 as usize;
                let end = off.checked_add(len)?;
                let slice = str_pool.get(off..end)?;
                let text = std::str::from_utf8(slice).ok()?;
                Some(Some(text))
            }
            0 | 2 => Some(None),
            _ => None,
        }
    }

    /// Read the 1-byte constant kind tag of `slot` (`5=Induct`, `6=Ctor`, ...) without
    /// decoding any `Name` or `Expr` payload.
    pub fn slot_kind_tag(&self, slot: u32) -> Result<u8, BaseImageError> {
        let mut r = self.constant_reader_at_slot(slot)?;
        let _stored_digest = r.read_u64()?;
        let _name_id = r.read_u32()?;
        let lp_len = r.read_u32()? as usize;
        let skip_bytes = lp_len
            .checked_mul(4)
            .and_then(|n| n.checked_add(4))
            .ok_or(BaseImageError::CorruptPayload("level_params skip overflow"))?;
        let _ = r.read_bytes(skip_bytes)?;
        r.read_u8()
    }

    fn slot_type_and_kind_reader(
        &self,
        slot: u32,
    ) -> Result<(u32, u8, SliceReader<'_>), BaseImageError> {
        let mut r = self.constant_reader_at_slot(slot)?;
        let _stored_digest = r.read_u64()?;
        let _name_id = r.read_u32()?;
        let lp_len = r.read_u32()? as usize;
        let lp_bytes = lp_len
            .checked_mul(4)
            .ok_or(BaseImageError::CorruptPayload("level_params skip overflow"))?;
        let _ = r.read_bytes(lp_bytes)?;
        let type_expr_id = r.read_u32()?;
        let kind_tag = r.read_u8()?;
        Ok((type_expr_id, kind_tag, r))
    }

    fn expr_section_parts(&self) -> Option<(u32, &[u8], &[u8])> {
        let sec = self.sec_exprs.slice(self.mapping.as_slice());
        if sec.len() < 4 {
            return None;
        }
        let count = u32::from_le_bytes(sec[0..4].try_into().ok()?);
        let records_start = 4usize.checked_add((count as usize).checked_mul(4)?)?;
        if records_start > sec.len() {
            return None;
        }
        Some((count, sec, &sec[records_start..]))
    }

    /// Zero-decode check for whether `slot` is a non-unsafe `Induct` or `Axiom`.
    pub fn slot_is_valid_class(&self, slot: u32) -> Result<bool, BaseImageError> {
        let (_, kind_tag, mut r) = self.slot_type_and_kind_reader(slot)?;
        match kind_tag {
            0 => Ok(r.read_u8()? == 0),
            5 => {
                // num_params (4) + num_indices (4)
                let _ = r.read_bytes(8)?;
                // all: Vec<NameId>
                let all_len = r.read_u32()? as usize;
                let _ = r.read_bytes(
                    all_len
                        .checked_mul(4)
                        .ok_or(BaseImageError::CorruptPayload("induct all skip overflow"))?,
                )?;
                // ctors: Vec<NameId>
                let ctors_len = r.read_u32()? as usize;
                let _ = r.read_bytes(
                    ctors_len
                        .checked_mul(4)
                        .ok_or(BaseImageError::CorruptPayload("induct ctors skip overflow"))?,
                )?;
                // num_nested (4) + is_rec (1)
                let _ = r.read_bytes(5)?;
                Ok(r.read_u8()? == 0)
            }
            _ => Ok(false),
        }
    }

    /// Zero-decode check for whether `slot` is a `Safe` `Abbrev` `Defn`.
    pub fn slot_is_safe_abbrev_defn(&self, slot: u32) -> Result<bool, BaseImageError> {
        let (_, kind_tag, mut r) = self.slot_type_and_kind_reader(slot)?;
        if kind_tag != 1 {
            return Ok(false);
        }
        let _value_expr_id = r.read_u32()?;
        let htag = r.read_u8()?;
        let _hval = r.read_u32()?;
        let safety = r.read_u8()?;
        Ok(htag == 1 && safety == 1)
    }

    /// Zero-decode check for whether `slot` is a non-mutual `Defn` (`all.len() == 1`).
    pub fn slot_is_non_mutual_defn(&self, slot: u32) -> Result<bool, BaseImageError> {
        let (_, kind_tag, mut r) = self.slot_type_and_kind_reader(slot)?;
        if kind_tag != 1 {
            return Ok(false);
        }
        // value (4) + htag (1) + hval (4) + safety (1) = 10 bytes, then `all.len()` (4).
        let _ = r.read_bytes(10)?;
        Ok(r.read_u32()? == 1)
    }

    /// Zero-decode syntactic return-head walk for instance validation directly
    /// over the `u32` `ExprId` slab (zero `ConstantInfo` / `value` hydration).
    pub fn slot_instance_type_head(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<fln_env::base_layer::BaseInstanceTypeHead> {
        use fln_env::base_layer::BaseInstanceTypeHead;
        let (type_expr_id, kind_tag, mut r) = self.slot_type_and_kind_reader(slot).ok()?;
        let supported = match kind_tag {
            0 => r.read_u8().ok()? == 0,
            1 => {
                // value (4) + htag (1) + hval (4), then safety (1): 0=Unsafe, 1=Safe, 2=Partial
                let _ = r.read_bytes(9).ok()?;
                matches!(r.read_u8().ok()?, 0 | 1)
            }
            2 => true,
            3 => {
                let _ = r.read_u32().ok()?;
                r.read_u8().ok()? == 0
            }
            6 => {
                // induct (4) + cidx (4) + num_params (4) + num_fields (4), then is_unsafe (1)
                let _ = r.read_bytes(16).ok()?;
                r.read_u8().ok()? == 0
            }
            _ => false,
        };
        if !supported {
            return Some(BaseInstanceTypeHead::UnsupportedDecl);
        }
        let (count, sec, records) = self.expr_section_parts()?;
        let mut cur = type_expr_id;
        let mut has_args = false;
        let mut binders = Vec::new();
        loop {
            let Some(next) = remaining.checked_sub(1) else {
                return Some(BaseInstanceTypeHead::BudgetExhausted);
            };
            *remaining = next;
            if cur >= count {
                return None;
            }
            let p = 4 + (cur as usize) * 4;
            let off = u32::from_le_bytes(sec[p..p + 4].try_into().ok()?) as usize;
            if off >= records.len() {
                return None;
            }
            let mut er = SliceReader::new(&records[off..]);
            match er.read_u8().ok()? {
                5 => {
                    // App { f, a }
                    cur = er.read_u32().ok()?;
                    has_args = true;
                }
                10 => {
                    // MData { inner, .. }
                    cur = er.read_u32().ok()?;
                }
                7 if !has_args => {
                    // ForallE { bi (1), bn (4), bt (4), bd (4) }
                    let bi = decode_binder_info(er.read_u8().ok()?).ok()?;
                    binders.push(bi);
                    let _ = er.read_bytes(8).ok()?;
                    cur = er.read_u32().ok()?;
                }
                4 => {
                    // Const { name_id (4), .. }
                    let name_id = er.read_u32().ok()?;
                    let name = self.decode_name(name_id).ok()?;
                    return Some(BaseInstanceTypeHead::HeadConst(binders, name));
                }
                _ => return None,
            }
        }
    }

    /// Zero-decode `ForallE*`/`MData*` -> `Sort` arity walk directly over the
    /// `u32` `ExprId` slab.
    pub fn slot_class_forall_sort_arity(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<Result<Option<u32>, ()>> {
        let (type_expr_id, _, _) = self.slot_type_and_kind_reader(slot).ok()?;
        let (count, sec, records) = self.expr_section_parts()?;
        let mut cur = type_expr_id;
        let mut arity = 0u32;
        loop {
            let Some(next) = remaining.checked_sub(1) else {
                return Some(Err(()));
            };
            *remaining = next;
            if cur >= count {
                return None;
            }
            let p = 4 + (cur as usize) * 4;
            let off = u32::from_le_bytes(sec[p..p + 4].try_into().ok()?) as usize;
            if off >= records.len() {
                return None;
            }
            let mut er = SliceReader::new(&records[off..]);
            match er.read_u8().ok()? {
                7 => {
                    let Some(next_arity) = arity.checked_add(1) else {
                        return Some(Err(()));
                    };
                    arity = next_arity;
                    let _ = er.read_bytes(9).ok()?;
                    cur = er.read_u32().ok()?;
                }
                10 => {
                    cur = er.read_u32().ok()?;
                }
                3 => return Some(Ok(Some(arity))),
                _ => return Some(Ok(None)),
            }
        }
    }

    /// The fields every constant record starts with.
    fn read_statement(&self, r: &mut SliceReader<'_>) -> Result<ConstantVal, BaseImageError> {
        let _stored_digest = r.read_u64()?;
        Ok(ConstantVal {
            name: self.decode_name(r.read_u32()?)?,
            level_params: self.decode_name_vec(r)?,
            type_: self.decode_expr(r.read_u32()?)?,
        })
    }

    /// Decode the statement at `slot`, leaving its value or proof in the image.
    pub fn decode_statement_at_slot(&self, slot: u32) -> Result<ConstantVal, BaseImageError> {
        self.read_statement(&mut self.constant_reader_at_slot(slot)?)
    }

    /// Zero-copy single-slot constant decode directly from the sealed `mmap`.
    pub fn decode_constant_at_slot(&self, slot: u32) -> Result<ConstantInfo, BaseImageError> {
        let mut r = self.constant_reader_at_slot(slot)?;
        let base = self.read_statement(&mut r)?;
        let kind_tag = r.read_u8()?;
        let info = match kind_tag {
            0 => ConstantInfo::Axiom(AxiomVal {
                base,
                is_unsafe: r.read_u8()? != 0,
            }),
            1 => {
                let value = self.decode_expr(r.read_u32()?)?;
                let htag = r.read_u8()?;
                let hval = r.read_u32()?;
                let hints = match htag {
                    0 => ReducibilityHints::Opaque,
                    1 => ReducibilityHints::Abbrev,
                    2 => ReducibilityHints::Regular(hval),
                    _ => return Err(BaseImageError::CorruptPayload("invalid ReducibilityHints")),
                };
                let safety = match r.read_u8()? {
                    0 => DefinitionSafety::Unsafe,
                    1 => DefinitionSafety::Safe,
                    2 => DefinitionSafety::Partial,
                    _ => return Err(BaseImageError::CorruptPayload("invalid DefinitionSafety")),
                };
                let all = self.decode_name_vec(&mut r)?;
                ConstantInfo::Defn(DefinitionVal {
                    base,
                    value,
                    hints,
                    safety,
                    all,
                })
            }
            2 => {
                let value = self.decode_expr(r.read_u32()?)?;
                let all = self.decode_name_vec(&mut r)?;
                ConstantInfo::Thm(TheoremVal { base, value, all })
            }
            3 => {
                let value = self.decode_expr(r.read_u32()?)?;
                let is_unsafe = r.read_u8()? != 0;
                let all = self.decode_name_vec(&mut r)?;
                ConstantInfo::Opaque(OpaqueVal {
                    base,
                    value,
                    is_unsafe,
                    all,
                })
            }
            4 => {
                let kind = match r.read_u8()? {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    _ => return Err(BaseImageError::CorruptPayload("invalid QuotKind")),
                };
                ConstantInfo::Quot(QuotVal { base, kind })
            }
            5 => {
                let num_params = r.read_u32()?;
                let num_indices = r.read_u32()?;
                let all = self.decode_name_vec(&mut r)?;
                let ctors = self.decode_name_vec(&mut r)?;
                let num_nested = r.read_u32()?;
                let is_rec = r.read_u8()? != 0;
                let is_unsafe = r.read_u8()? != 0;
                let is_reflexive = r.read_u8()? != 0;
                ConstantInfo::Induct(InductiveVal {
                    base,
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    num_nested,
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                })
            }
            6 => ConstantInfo::Ctor(ConstructorVal {
                base,
                induct: self.decode_name(r.read_u32()?)?,
                cidx: r.read_u32()?,
                num_params: r.read_u32()?,
                num_fields: r.read_u32()?,
                is_unsafe: r.read_u8()? != 0,
            }),
            7 => {
                let all = self.decode_name_vec(&mut r)?;
                let num_params = r.read_u32()?;
                let num_indices = r.read_u32()?;
                let num_motives = r.read_u32()?;
                let num_minors = r.read_u32()?;
                let rcount = r.read_u32()? as usize;
                let mut rules = Vec::with_capacity(rcount);
                for _ in 0..rcount {
                    let ctor = self.decode_name(r.read_u32()?)?;
                    let nfields = r.read_u32()?;
                    let rhs = self.decode_expr(r.read_u32()?)?;
                    rules.push(RecursorRule { ctor, nfields, rhs });
                }
                let k = r.read_u8()? != 0;
                let is_unsafe = r.read_u8()? != 0;
                ConstantInfo::Rec(RecursorVal {
                    base,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                    is_unsafe,
                })
            }
            _ => return Err(BaseImageError::CorruptPayload("unknown ConstantInfo kind")),
        };
        Ok(info)
    }
}

fn decode_binder_info(b: u8) -> Result<BinderInfo, BaseImageError> {
    match b {
        0 => Ok(BinderInfo::Default),
        1 => Ok(BinderInfo::Implicit),
        2 => Ok(BinderInfo::StrictImplicit),
        3 => Ok(BinderInfo::InstImplicit),
        _ => Err(BaseImageError::CorruptPayload("invalid BinderInfo tag")),
    }
}

impl BaseImageView for MappedBaseImage {
    fn seal(&self) -> BaseImageSeal {
        self.seal
    }

    fn constant_count(&self) -> usize {
        self.constant_count
    }

    fn contains_constant(&self, name: &Name) -> Result<bool, BaseImageError> {
        Ok(self.lookup_slot(name)?.is_some())
    }

    fn get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>, BaseImageError> {
        let Some(slot) = self.lookup_slot(name)? else {
            return Ok(None);
        };
        self.decode_constant_at_slot(slot).map(Some)
    }

    fn prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, BaseImageError> {
        fst_prefix_search(self.sec_fst.slice(self.mapping.as_slice()), prefix, limit)
    }
}

/// Helper to compute a deterministic seal digest from raw byte inputs.
pub fn digest_bytes(bytes: &[u8]) -> [u8; 32] {
    domain_hash(Domain::CacheKey, bytes).0
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::scratch::ScratchRoot;
    use fln_env::base_layer::EnvBaseLayer as _;
    use std::sync::Arc;

    fn mk_name(parts: &[&str]) -> Name {
        Name::from_components(parts.iter().copied())
    }

    fn sample_eight_kind_constants() -> Vec<ConstantInfo> {
        let u = mk_name(&["u"]);
        let nat = Expr::const_(mk_name(&["Init", "Data", "Nat"]), vec![]);
        let sort_u = Expr::sort(Level::param(u.clone()));
        let deep_app = (0..16).fold(Expr::bvar(0).unwrap(), |acc, i| {
            Expr::app(
                Expr::lam(
                    mk_name(&["x", &format!("v{i}")]),
                    nat.clone(),
                    acc,
                    BinderInfo::Default,
                ),
                Expr::lit(Literal::Nat(NatLit::from_u64(i as u64))),
            )
        });
        let mdata_expr = Expr::mdata(
            KVMap::from_entries(vec![
                (mk_name(&["doc"]), DataValue::OfString("sealed".to_owned())),
                (mk_name(&["flag"]), DataValue::OfBool(true)),
                (
                    mk_name(&["sym"]),
                    DataValue::OfName(mk_name(&["Init", "Core"])),
                ),
                (mk_name(&["n"]), DataValue::OfNat(42)),
                (mk_name(&["i"]), DataValue::OfInt(-7)),
                (mk_name(&["syn"]), DataValue::OfSyntax(SyntaxHandle(99))),
            ]),
            Expr::proj(mk_name(&["Prod"]), 1, deep_app.clone()),
        );
        let let_expr = Expr::let_e(
            mk_name(&["tmp"]),
            nat.clone(),
            Expr::lit(Literal::Str("hello".to_owned())),
            mdata_expr,
            true,
        );
        let base = |parts: &[&str]| ConstantVal {
            name: mk_name(parts),
            level_params: vec![u.clone()],
            type_: Expr::forall_e(
                mk_name(&["a"]),
                sort_u.clone(),
                Expr::bvar(0).unwrap(),
                BinderInfo::Implicit,
            ),
        };
        vec![
            ConstantInfo::Axiom(AxiomVal {
                base: base(&["Init", "Prelude", "propext"]),
                is_unsafe: false,
            }),
            ConstantInfo::Defn(DefinitionVal {
                base: base(&["Init", "Data", "Nat", "add"]),
                value: let_expr,
                hints: ReducibilityHints::Regular(4),
                safety: DefinitionSafety::Safe,
                all: vec![mk_name(&["Init", "Data", "Nat", "add"])],
            }),
            ConstantInfo::Thm(TheoremVal {
                base: base(&["Init", "Data", "Nat", "add_comm"]),
                value: deep_app.clone(),
                all: vec![mk_name(&["Init", "Data", "Nat", "add_comm"])],
            }),
            ConstantInfo::Opaque(OpaqueVal {
                base: base(&["Init", "Data", "Nat", "opaque_helper"]),
                value: Expr::fvar(FVarId(mk_name(&["fv"]))),
                is_unsafe: true,
                all: vec![mk_name(&["Init", "Data", "Nat", "opaque_helper"])],
            }),
            ConstantInfo::Quot(QuotVal {
                base: base(&["Init", "Core", "Quot", "lift"]),
                kind: QuotKind::Lift,
            }),
            ConstantInfo::Induct(InductiveVal {
                base: base(&["Init", "Data", "List"]),
                num_params: 1,
                num_indices: 0,
                all: vec![mk_name(&["Init", "Data", "List"])],
                ctors: vec![
                    mk_name(&["Init", "Data", "List", "nil"]),
                    mk_name(&["Init", "Data", "List", "cons"]),
                ],
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                base: base(&["Init", "Data", "List", "cons"]),
                induct: mk_name(&["Init", "Data", "List"]),
                cidx: 1,
                num_params: 1,
                num_fields: 2,
                is_unsafe: false,
            }),
            ConstantInfo::Rec(RecursorVal {
                base: base(&["Init", "Data", "List", "rec"]),
                all: vec![mk_name(&["Init", "Data", "List"])],
                num_params: 1,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: vec![RecursorRule {
                    ctor: mk_name(&["Init", "Data", "List", "cons"]),
                    nfields: 2,
                    rhs: Expr::mvar(MVarId(mk_name(&["mv"]))),
                }],
                k: false,
                is_unsafe: false,
            }),
        ]
    }

    #[test]
    fn bbhash_mphf_10k_keys_is_bijective_and_compact() {
        let keys: Vec<u64> = (0u64..10_000)
            .map(|i| bbhash_mix(i ^ 0x1234_5678_9abc_def0, 0))
            .collect();
        let mphf = BbHashMphf::build(&keys);
        assert_eq!(mphf.key_count(), 10_000);
        assert!(
            mphf.bits_per_key() < 5.0,
            "BBHash bits/key unexpectedly large: {}",
            mphf.bits_per_key()
        );
        let mut seen = vec![false; 10_000];
        for &k in &keys {
            let slot = mphf.lookup(k).expect("every inserted key must resolve") as usize;
            assert!(!seen[slot], "duplicate slot {slot} in MPHF");
            seen[slot] = true;
        }
        assert!(seen.into_iter().all(|b| b));

        // Round-trip encode/decode preserves exact slot mapping.
        let mut buf = Vec::new();
        mphf.encode(&mut buf);
        let decoded = BbHashMphf::decode(&buf).expect("decode bbhash");
        for &k in &keys {
            assert_eq!(decoded.lookup(k), mphf.lookup(k));
        }
    }

    #[test]
    fn sealed_mmap_round_trip_all_8_kinds_fst_prefix_veb_and_multithread() {
        let consts = sample_eight_kind_constants();
        let seal = BaseImageSeal {
            authority_digest: digest_bytes(b"authority-v4.36.0"),
            inputs_digest: digest_bytes(b"inputs-init-closure"),
            logical_root: digest_bytes(b"logical-root-01"),
        };
        let aux = BaseImageAuxBlobs {
            grammar_bytes: b"GRAMMAR_SECTION_V1",
            discr_tree_bytes: b"DISCR_TREE_SECTION_V1",
        };

        let (bytes_veb, stats_veb) = build_base_image_bytes(
            &consts,
            seal,
            aux.clone(),
            BaseImageBuildOptions {
                veb_dfs_clustering: true,
                ..BaseImageBuildOptions::default()
            },
        )
        .expect("build veb base image");
        let (bytes_flat, _) = build_base_image_bytes(
            &consts,
            seal,
            aux,
            BaseImageBuildOptions {
                veb_dfs_clustering: false,
                ..BaseImageBuildOptions::default()
            },
        )
        .expect("build flat base image");

        assert_eq!(stats_veb.constant_count, 8);
        assert!(stats_veb.packed_mean_edge_span <= stats_veb.flat_mean_edge_span + 1.0);

        // The writer creates the missing `images` directory.
        let scratch = ScratchRoot::suite("baseimg-layouts").unwrap();
        let dir = scratch.join("images");
        let path_veb = dir.join("init_veb.baseimg");
        let path_flat = dir.join("init_flat.baseimg");
        write_base_image_atomic(&path_veb, &bytes_veb).expect("atomic write veb");
        write_base_image_atomic(&path_flat, &bytes_flat).expect("atomic write flat");

        let img_veb = Arc::new(
            MappedBaseImage::open(&path_veb, Some(seal)).expect("open & seal veb baseimg"),
        );
        let img_flat =
            MappedBaseImage::open(&path_flat, Some(seal)).expect("open & seal flat baseimg");
        assert!(img_veb.is_sealed());
        assert_eq!(
            img_veb.flags() & FLAG_VEB_DFS_CLUSTERED,
            FLAG_VEB_DFS_CLUSTERED
        );
        assert_eq!(img_veb.grammar_blob(), b"GRAMMAR_SECTION_V1");
        assert_eq!(img_veb.discr_tree_blob(), b"DISCR_TREE_SECTION_V1");

        // Bit-identical materialization between original, van Emde Boas, and flat layouts.
        for c in &consts {
            assert!(img_veb.contains_constant(c.name()).unwrap());
            let got_veb = img_veb
                .get_constant(c.name())
                .unwrap()
                .expect("present veb");
            let got_flat = img_flat
                .get_constant(c.name())
                .unwrap()
                .expect("present flat");
            assert_eq!(
                &got_veb,
                c,
                "veb constant mismatch for {}",
                c.name().to_display_string()
            );
            assert_eq!(
                &got_flat,
                c,
                "flat constant mismatch for {}",
                c.name().to_display_string()
            );
        }
        // Where each of them lies is known before the image is built.
        let slots = constant_slots(consts.iter().map(ConstantInfo::name)).unwrap();
        assert_eq!(slots.len(), consts.len());
        for (constant, slot) in consts.iter().zip(&slots) {
            let name = constant.name();
            assert_eq!(img_veb.lookup_slot(name).unwrap(), Some(*slot));
            for other in &slots {
                let has_name = img_veb.base_slot_has_name(*other, name);
                assert_eq!(has_name, Some(other == slot));
            }
        }
        let beyond = u32::try_from(consts.len()).unwrap();
        assert_eq!(img_veb.base_slot_has_name(beyond, consts[0].name()), None);

        // Non-member lookup rejects cleanly in O(1).
        let absent = mk_name(&["Init", "DoesNotExist", "foo"]);
        assert!(!img_veb.contains_constant(&absent).unwrap());
        assert_eq!(img_veb.get_constant(&absent).unwrap(), None);

        // FST prefix completion returns exact sorted matches.
        let nat_hits = img_veb.prefix_search("Init.Data.Nat.", 100).unwrap();
        assert_eq!(
            nat_hits,
            vec![
                "Init.Data.Nat.add".to_owned(),
                "Init.Data.Nat.add_comm".to_owned(),
                "Init.Data.Nat.opaque_helper".to_owned(),
            ]
        );

        // Layered overlay shadows base cleanly without mutating sealed image.
        let mut overlay = LayeredBaseOverlay::new(img_veb.as_ref());
        let local_ax = ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: mk_name(&["Local", "myAxiom"]),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        });
        overlay.insert_delta(local_ax.clone());
        assert_eq!(overlay.get(local_ax.name()).unwrap(), Some(local_ax));
        assert_eq!(
            overlay.get(consts[0].name()).unwrap(),
            Some(consts[0].clone())
        );

        // FL-INV-01 multi-thread determinism across 8 concurrent threads sharing one Arc.
        let mut handles = Vec::new();
        for _ in 0..8 {
            let shared = Arc::clone(&img_veb);
            let expected = consts.clone();
            handles.push(std::thread::spawn(move || {
                for c in &expected {
                    assert_eq!(shared.get_constant(c.name()).unwrap(), Some(c.clone()));
                }
            }));
        }
        for h in handles {
            h.join().expect("reader thread clean");
        }
    }

    fn axiom_of(name: &Name, type_: Expr) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: vec![],
                type_,
            },
            is_unsafe: false,
        })
    }

    const SEAL: BaseImageSeal = BaseImageSeal {
        authority_digest: [1; 32],
        inputs_digest: [2; 32],
        logical_root: [3; 32],
    };

    fn image_of(constants: &[ConstantInfo]) -> (Vec<u8>, BaseImageBuildStats) {
        let options = BaseImageBuildOptions::default();
        build_base_image_bytes(constants, SEAL, BaseImageAuxBlobs::default(), options).unwrap()
    }

    /// A constant that the writer takes has to be readable, however large it is, and one that is
    /// small only because its parts are shared is small.
    #[test]
    fn large_constants_read_back() {
        let scratch = ScratchRoot::suite("baseimg-large").unwrap();
        let name = mk_name(&["Large"]);
        let doubled = (0..70).fold(Expr::const_(name.clone(), vec![]), |term, _| {
            Expr::app(term.clone(), term)
        });
        let mut row: Vec<Expr> = (0..1 << 18)
            .map(|n| Expr::lit(Literal::Nat(NatLit::from_u64(n))))
            .collect();
        while row.len() > 1 {
            row = row
                .chunks(2)
                .map(|pair| Expr::app(pair[0].clone(), pair[1].clone()))
                .collect();
        }
        for (label, term, nodes) in [
            ("doubled", doubled, 71),
            ("distinct", row.remove(0), (1 << 19) - 1),
        ] {
            let (bytes, stats) = image_of(&[axiom_of(&name, term)]);
            assert_eq!(stats.expr_node_count, nodes, "{label}");
            let path = scratch.join(label);
            write_base_image_atomic(&path, &bytes).unwrap();
            let image = MappedBaseImage::open(&path, Some(SEAL)).unwrap();
            let read = image.get_constant(&name).unwrap().unwrap();
            // Terms are compared node by node, so compare what is written of them.
            assert!(image_of(&[read]).0 == bytes, "{label}");
        }
    }

    #[test]
    fn a_term_within_itself_is_refused() {
        let scratch = ScratchRoot::suite("baseimg-cycle").unwrap();
        let name = mk_name(&["f"]);
        let constant = Expr::const_(name.clone(), vec![]);
        let (mut bytes, _) = image_of(&[axiom_of(&name, Expr::app(constant.clone(), constant))]);
        let number = |bytes: &[u8], at: usize| {
            u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
        };
        let entry = SECTION_DIR_OFFSET + 5 * SECTION_ENTRY_BYTES;
        assert_eq!(number(&bytes, entry), TAG_EXPR_SLAB as usize);
        let section = number(&bytes, entry + 8);
        let count = number(&bytes, section);
        let record =
            |bytes: &[u8], id: usize| section + 4 + 4 * count + number(bytes, section + 4 + 4 * id);
        let application = (0..count)
            .find(|id| bytes[record(&bytes, *id)] == 5)
            .unwrap();
        let function = record(&bytes, application) + 1;
        bytes[function..function + 4].copy_from_slice(&(application as u32).to_le_bytes());
        let digest = compute_payload_seal(&SEAL, &bytes[SECTION_DIR_OFFSET..]);
        bytes[128..160].copy_from_slice(&digest.0);
        let path = scratch.join("cycle");
        write_base_image_atomic(&path, &bytes).unwrap();
        let image = MappedBaseImage::open(&path, Some(SEAL)).unwrap();
        assert!(matches!(
            image.get_constant(&name),
            Err(BaseImageError::CorruptPayload(_))
        ));
    }

    #[test]
    fn adversarial_corruption_and_seal_mismatch_fail_closed() {
        let consts = sample_eight_kind_constants();
        let seal = BaseImageSeal {
            authority_digest: digest_bytes(b"auth-a"),
            inputs_digest: digest_bytes(b"inputs-a"),
            logical_root: digest_bytes(b"root-a"),
        };
        let (good_bytes, _) = build_base_image_bytes(
            &consts,
            seal,
            BaseImageAuxBlobs::default(),
            BaseImageBuildOptions::default(),
        )
        .expect("build good image");

        let scratch = ScratchRoot::suite("baseimg-corrupt").unwrap();
        let dir = scratch.join("images");

        let open_mutated = |label: &str, data: &[u8], exp: Option<BaseImageSeal>| {
            let p = dir.join(format!("{label}.baseimg"));
            write_base_image_atomic(&p, data).expect("write test file");
            MappedBaseImage::open(&p, exp)
        };

        // 1. Truncated file fails closed.
        assert!(matches!(
            open_mutated("trunc", &good_bytes[..64], Some(seal)),
            Err(BaseImageError::Truncated { .. })
        ));

        // 2. Single-bit flip in payload is caught by cryptographic seal.
        let mut flipped = good_bytes.clone();
        let mid = flipped.len() - 16;
        flipped[mid] ^= 0x01;
        assert!(matches!(
            open_mutated("bitflip", &flipped, Some(seal)),
            Err(BaseImageError::SealDigestMismatch)
        ));

        // 3. Bad magic fails closed.
        let mut bad_magic = good_bytes.clone();
        bad_magic[0] = b'X';
        assert!(matches!(
            open_mutated("badmagic", &bad_magic, Some(seal)),
            Err(BaseImageError::BadMagic(_))
        ));

        // 4. Unsupported future version fails closed.
        let mut bad_ver = good_bytes.clone();
        bad_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
        assert!(matches!(
            open_mutated("badver", &bad_ver, Some(seal)),
            Err(BaseImageError::UnsupportedVersion(99))
        ));

        // 5. Wrong admission authority digest fails closed.
        let wrong_auth = BaseImageSeal {
            authority_digest: digest_bytes(b"auth-different"),
            ..seal
        };
        assert!(matches!(
            open_mutated("wrongauth", &good_bytes, Some(wrong_auth)),
            Err(BaseImageError::AuthorityMismatch)
        ));

        // 6. Wrong inputs digest (e.g., epoch bump / edited .olean) fails closed.
        let wrong_inputs = BaseImageSeal {
            inputs_digest: digest_bytes(b"inputs-v4.37.0"),
            ..seal
        };
        assert!(matches!(
            open_mutated("wronginputs", &good_bytes, Some(wrong_inputs)),
            Err(BaseImageError::InputsDigestMismatch)
        ));
    }

    #[test]
    fn stack_canonical_name_digest_matches_streaming_and_hygienic_scan_matches_full() {
        let streaming_digest = |name: &Name| -> u64 {
            let mut h = DomainHasher::new(Domain::CacheKey);
            let mut chain = Vec::new();
            let mut cur = name;
            while !cur.is_anonymous() {
                chain.push(cur);
                cur = match cur.parent_ref() {
                    Some(p) => p,
                    None => break,
                };
            }
            h.update(&(chain.len() as u64).to_le_bytes());
            for piece in chain.into_iter().rev() {
                match piece.leaf_view() {
                    fln_core::name::LeafView::Anonymous => {
                        h.update(&[0u8]);
                    }
                    fln_core::name::LeafView::Str(s) => {
                        h.update(&[1u8]);
                        h.update(&(s.len() as u64).to_le_bytes());
                        h.update(s.as_bytes());
                    }
                    fln_core::name::LeafView::Num(n) => {
                        h.update(&[2u8]);
                        h.update(&n.to_le_bytes());
                        h.update(&[u8::from(piece.component_overflowed())]);
                    }
                }
            }
            let d = h.finalize();
            u64::from_le_bytes(d.0[..8].try_into().unwrap())
        };

        let mut long_str = String::new();
        for _ in 0..300 {
            long_str.push('x');
        }
        let mut deep_name = Name::anonymous();
        for i in 0..22u64 {
            deep_name = if i % 2 == 0 {
                Name::str(deep_name, format!("lvl{i}"))
            } else {
                Name::num(deep_name, i)
            };
        }
        let hyg_name = Name::num(
            Name::num(Name::str(mk_name(&["Foo", "bar"]), "_hyg"), 12),
            4,
        );
        let cases = vec![
            Name::anonymous(),
            mk_name(&["Init", "Data", "Nat", "add"]),
            Name::num(mk_name(&["Init", "Core"]), 42),
            Name::num_overflowing(mk_name(&["Overflow"]), 7),
            Name::str(mk_name(&["Long"]), long_str),
            deep_name,
            hyg_name.clone(),
        ];
        for name in &cases {
            assert_eq!(canonical_name_digest(name), streaming_digest(name));
        }

        // Verify zero-alloc scan_hygienic_names finds exact _hyg names and work count.
        let mut consts = sample_eight_kind_constants();
        consts.push(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: hyg_name.clone(),
                level_params: vec![],
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        }));
        let seal = BaseImageSeal {
            authority_digest: digest_bytes(b"auth-hyg"),
            inputs_digest: digest_bytes(b"inputs-hyg"),
            logical_root: digest_bytes(b"root-hyg"),
        };
        let (bytes, _) = build_base_image_bytes(
            &consts,
            seal,
            BaseImageAuxBlobs::default(),
            BaseImageBuildOptions::default(),
        )
        .expect("build hyg baseimg");
        let scratch = ScratchRoot::suite("baseimg-hygienic").unwrap();
        let dir = scratch.join("images");
        let path = dir.join("hyg.baseimg");
        write_base_image_atomic(&path, &bytes).expect("write hyg baseimg");
        let mapped = MappedBaseImage::open(&path, Some(seal)).expect("open hyg baseimg");
        let scan = mapped
            .scan_hygienic_names(1024, 64)
            .expect("scan supported")
            .expect("scan ok");
        assert_eq!(scan.hygienic_names, [hyg_name]);
        // 8 ordinary constants (1 work each) + 1 hyg constant with 2 numeric suffixes (3 work).
        assert_eq!(scan.suffix_work, consts.len() + 2);
        // Tight depth limit triggers DepthLimit.
        assert_eq!(
            mapped.scan_hygienic_names(1024, 1),
            Some(Err(fln_env::base_layer::BaseHygienicScanError::DepthLimit))
        );
        // Tight work limit triggers WorkLimit.
        assert_eq!(
            mapped.scan_hygienic_names(2, 64),
            Some(Err(fln_env::base_layer::BaseHygienicScanError::WorkLimit))
        );
        // Zero-alloc `slot_leaf_str` matches `Name::leaf_view()` on every slot,
        // including numeric leaves (`_hyg.12.4` -> `Some(None)`).
        for slot in 0..(mapped.constant_count() as u32) {
            let name = mapped.slot_name(slot).expect("slot name");
            let expected = match name.leaf_view() {
                fln_core::name::LeafView::Str(s) => Some(s),
                _ => None,
            };
            assert_eq!(mapped.slot_leaf_str(slot), Some(expected));
            // What the scan asks of all of them, one at a time.
            let is_hygienic = scan.hygienic_names.contains(&name);
            let numbers = if is_hygienic { 2 } else { 0 };
            assert_eq!(
                mapped.base_slot_numeric_suffix(slot),
                Some((numbers, is_hygienic))
            );
        }
    }
}
