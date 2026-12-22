//! Contractual hash-consed DAG term arena, pure-safe SWAR Swiss-Table index,
//! and lightweight Hindsight conversion-witness records (plan §7.1b, §8.6,
//! FL-INV-06, FL-INV-07; bead `fln-rc1218-bridge-program-gtxv.7`).
//!
//! Design invariants:
//! - `#![forbid(unsafe_code)]`, 100% pure `std`, zero external dependencies
//!   (rank-0 `fln-core` TCB covenant).
//! - Contiguous slab allocation (`Vec` tables) gives O(1) bulk teardown with
//!   zero recursive `Arc` drops.
//! - **Exact structural interning** ([`ExprId`]) preserves binder names,
//!   [`BinderInfo`], `non_dep`, and [`KVMap`] metadata losslessly per Plan §7.1b
//!   while precomputing [`ExprData`] and saturating `expanded_weight` once at
//!   intern time.
//! - **Alpha-canonical interning** ([`AlphaExprId`]) erases binder names,
//!   [`BinderInfo`], and `MData` wrappers so alpha-equivalent expressions share
//!   one canonical ID for cross-declaration WHNF/defeq memoization.
//! - **FL-INV-07 DAG-bomb defense:** [`ExprArena::intern_expr`] checks both
//!   `max_nodes` and `max_expanded_weight` (saturating tree size of the denoted
//!   unshared term) using pointer-memoized iterative traversal so a `2^40`
//!   DAG bomb terminates in microseconds with typed [`Outcome::Inconclusive`]
//!   carrying [`StructuralUnit::ExpandedWeight`] — never OOM, never panic.
//! - **Hindsight conversion-witness choice records** ([`ConversionWitnessLog`])
//!   carry only minimal nondeterministic reduction choices (`Delta`, `Beta`,
//!   `Zeta`, `Iota`, `Quot`, `NatLit`, `StringLit`, `ProofIrrel`, `StructEta`,
//!   `FunEta`) under explicit step and byte budgets. Witnesses NEVER widen the
//!   TCB: any independent checker verifies every step and falls back to full
//!   recomputation on any mismatch or unknown schema version.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use crate::diag::{ResourceReason, StructuralUnit};
use crate::expr::{
    BinderInfo, Expr, ExprData, ExprNode, FVarId, Literal, MVarId, NatLit, TooManyBoundVars,
};
use crate::lean_hash::{mix_hash, string_hash};
use crate::level::{LMVarId, Level, LevelView};
use crate::name::{LeafView, Name};
use crate::options::{DataValue, KVMap};
use crate::outcome::{Inconclusive, Outcome, ResourceUsage};

// ---------------------------------------------------------------------------
// Pure-Safe SWAR Swiss-Table (`#![forbid(unsafe_code)]`, 8-byte u64 groups)
// ---------------------------------------------------------------------------

const SWAR_GROUP_WIDTH: usize = 8;
const CTRL_EMPTY: u8 = 0x80;
const CTRL_DELETED: u8 = 0xFE;
const SWAR_LO_BITS: u64 = 0x0101_0101_0101_0101;
const SWAR_HI_BITS: u64 = 0x8080_8080_8080_8080;

#[inline]
fn swar_h2(hash: u64) -> u8 {
    // Top 7 bits in 0x00..=0x7F (MSB always 0, disjoint from EMPTY/DELETED).
    ((hash >> 57) as u8) & 0x7F
}

#[inline]
fn swar_match_byte(group: u64, byte: u8) -> u64 {
    let x = group ^ (SWAR_LO_BITS.wrapping_mul(u64::from(byte)));
    x.wrapping_sub(SWAR_LO_BITS) & !x & SWAR_HI_BITS
}

#[inline]
fn swar_match_empty(group: u64) -> u64 {
    swar_match_byte(group, CTRL_EMPTY)
}

#[inline]
fn swar_match_empty_or_deleted(group: u64) -> u64 {
    // Both CTRL_EMPTY (0x80) and CTRL_DELETED (0xFE) have MSB == 1; full tags have MSB == 0.
    group & SWAR_HI_BITS
}

/// Pure-safe (`#![forbid(unsafe_code)]`) open-addressed SWAR Swiss-Table mapping
/// 64-bit hashes + caller-supplied equality predicates to compact `u32` indices.
///
/// Control bytes are probed 8-at-a-time via `u64::from_le_bytes` SWAR bitmasks,
/// with automatic rehash at 7/8 load factor and tombstone-aware deletion.
#[derive(Debug, Clone)]
pub struct SwarIndexTable {
    ctrl: Vec<u8>,
    slots: Vec<(u64, u32)>,
    bucket_mask: usize,
    len: usize,
    growth_left: usize,
}

impl Default for SwarIndexTable {
    fn default() -> Self {
        Self::with_capacity(16)
    }
}

impl SwarIndexTable {
    /// Allocate a table able to hold at least `min_entries` without rehashing.
    pub fn with_capacity(min_entries: usize) -> Self {
        let needed = min_entries.saturating_mul(8) / 7 + 1;
        let buckets = needed.max(16).next_power_of_two();
        Self::with_buckets(buckets)
    }

    fn with_buckets(buckets: usize) -> Self {
        debug_assert!(buckets.is_power_of_two() && buckets >= SWAR_GROUP_WIDTH);
        // Append SWAR_GROUP_WIDTH mirror control bytes so any unaligned 8-byte
        // load starting at `pos < buckets` stays strictly in-bounds with zero unsafe.
        let ctrl = vec![CTRL_EMPTY; buckets + SWAR_GROUP_WIDTH];
        let slots = vec![(0u64, 0u32); buckets];
        let growth_left = (buckets * 7) / 8;
        Self {
            ctrl,
            slots,
            bucket_mask: buckets - 1,
            len: 0,
            growth_left,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Current live load factor (`len / capacity`), always `<= 0.875`.
    pub fn load_factor(&self) -> f64 {
        if self.slots.is_empty() {
            0.0
        } else {
            (self.len as f64) / (self.slots.len() as f64)
        }
    }

    #[inline]
    fn load_group(&self, pos: usize) -> u64 {
        let bytes: [u8; 8] = self.ctrl[pos..pos + SWAR_GROUP_WIDTH]
            .try_into()
            .expect("control slice always carries SWAR_GROUP_WIDTH mirror bytes");
        u64::from_le_bytes(bytes)
    }

    #[inline]
    fn set_ctrl(&mut self, index: usize, value: u8) {
        self.ctrl[index] = value;
        if index < SWAR_GROUP_WIDTH {
            self.ctrl[self.slots.len() + index] = value;
        }
    }

    /// Look up the `u32` index matching `hash` and `eq(candidate_index)`.
    pub fn get<F>(&self, hash: u64, mut eq: F) -> Option<u32>
    where
        F: FnMut(u32) -> bool,
    {
        let tag = swar_h2(hash);
        let mut pos = (hash as usize) & self.bucket_mask;
        let mut stride = 0usize;
        loop {
            let group = self.load_group(pos);
            let mut matches = swar_match_byte(group, tag);
            while matches != 0 {
                let bit = matches.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.bucket_mask;
                let (slot_hash, val) = self.slots[idx];
                if slot_hash == hash && eq(val) {
                    return Some(val);
                }
                matches &= matches - 1;
            }
            if swar_match_empty(group) != 0 {
                return None;
            }
            stride += SWAR_GROUP_WIDTH;
            pos = (pos + stride) & self.bucket_mask;
        }
    }

    /// Insert `(hash, value)` if no existing entry matches `eq`. Returns
    /// `(existing_or_inserted, was_inserted)`.
    pub fn get_or_insert<F>(&mut self, hash: u64, value: u32, mut eq: F) -> (u32, bool)
    where
        F: FnMut(u32) -> bool,
    {
        if self.growth_left == 0 {
            self.rehash_if_needed();
        }
        let tag = swar_h2(hash);
        let mut pos = (hash as usize) & self.bucket_mask;
        let mut stride = 0usize;
        let mut first_avail: Option<usize> = None;
        loop {
            let group = self.load_group(pos);
            let mut matches = swar_match_byte(group, tag);
            while matches != 0 {
                let bit = matches.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.bucket_mask;
                let (slot_hash, existing) = self.slots[idx];
                if slot_hash == hash && eq(existing) {
                    return (existing, false);
                }
                matches &= matches - 1;
            }
            if first_avail.is_none() {
                let avail = swar_match_empty_or_deleted(group);
                if avail != 0 {
                    let bit = avail.trailing_zeros() as usize;
                    first_avail = Some((pos + (bit >> 3)) & self.bucket_mask);
                }
            }
            if swar_match_empty(group) != 0 {
                let insert_idx = first_avail.expect("empty slot guarantees available position");
                if self.ctrl[insert_idx] == CTRL_EMPTY {
                    self.growth_left = self.growth_left.saturating_sub(1);
                }
                self.set_ctrl(insert_idx, tag);
                self.slots[insert_idx] = (hash, value);
                self.len += 1;
                return (value, true);
            }
            stride += SWAR_GROUP_WIDTH;
            pos = (pos + stride) & self.bucket_mask;
        }
    }

    /// Remove an entry matching `hash` and `eq`, leaving a tombstone when
    /// required to preserve probe chains.
    pub fn remove<F>(&mut self, hash: u64, mut eq: F) -> Option<u32>
    where
        F: FnMut(u32) -> bool,
    {
        let tag = swar_h2(hash);
        let mut pos = (hash as usize) & self.bucket_mask;
        let mut stride = 0usize;
        loop {
            let group = self.load_group(pos);
            let mut matches = swar_match_byte(group, tag);
            while matches != 0 {
                let bit = matches.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.bucket_mask;
                let (slot_hash, val) = self.slots[idx];
                if slot_hash == hash && eq(val) {
                    self.set_ctrl(idx, CTRL_DELETED);
                    self.len -= 1;
                    return Some(val);
                }
                matches &= matches - 1;
            }
            if swar_match_empty(group) != 0 {
                return None;
            }
            stride += SWAR_GROUP_WIDTH;
            pos = (pos + stride) & self.bucket_mask;
        }
    }

    fn rehash_if_needed(&mut self) {
        let old_buckets = self.slots.len();
        // If tombstones consumed growth_left without exceeding half live load,
        // rehash in-place at the same size; otherwise double.
        let new_buckets = if self.len * 2 < old_buckets {
            old_buckets
        } else {
            old_buckets
                .checked_mul(2)
                .expect("SWAR table capacity overflow")
        };
        let mut next = Self::with_buckets(new_buckets);
        for idx in 0..old_buckets {
            if self.ctrl[idx] & 0x80 == 0 {
                let (h, v) = self.slots[idx];
                next.insert_unique_no_grow(h, v);
            }
        }
        *self = next;
    }

    fn insert_unique_no_grow(&mut self, hash: u64, value: u32) {
        let tag = swar_h2(hash);
        let mut pos = (hash as usize) & self.bucket_mask;
        let mut stride = 0usize;
        loop {
            let group = self.load_group(pos);
            let empty = swar_match_empty(group);
            if empty != 0 {
                let bit = empty.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.bucket_mask;
                self.set_ctrl(idx, tag);
                self.slots[idx] = (hash, value);
                self.len += 1;
                self.growth_left = self.growth_left.saturating_sub(1);
                return;
            }
            stride += SWAR_GROUP_WIDTH;
            pos = (pos + stride) & self.bucket_mask;
        }
    }
}

// ---------------------------------------------------------------------------
// Contractual Hash-Consed DAG Term Arena (`ExprArena`)
// ---------------------------------------------------------------------------

/// Compact interned hierarchical name identifier inside an [`ExprArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NameId(pub u32);

/// Compact interned universe level identifier inside an [`ExprArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelId(pub u32);

/// Compact exact-structural expression identifier inside an [`ExprArena`].
/// Preserves binder names, [`BinderInfo`], `non_dep`, and [`KVMap`] metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

/// Compact alpha-canonical expression identifier inside an [`ExprArena`].
/// Erases binder names, [`BinderInfo`], and `MData` wrappers so alpha-equivalent
/// terms share one memo key across declarations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AlphaExprId(pub u32);

/// FL-INV-07 structural budget for [`ExprArena`] interning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArenaBudget {
    /// Maximum distinct expression nodes retained in the arena.
    pub max_nodes: u64,
    /// Maximum denoted (unshared) tree weight allowed for any interned node.
    pub max_expanded_weight: u64,
}

impl Default for ArenaBudget {
    fn default() -> Self {
        Self {
            max_nodes: 16_777_216,
            max_expanded_weight: 1u64 << 30,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArenaNameNode {
    Anonymous,
    Str {
        parent: NameId,
        component: String,
    },
    Num {
        parent: NameId,
        component: u64,
        overflowed: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArenaLevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
    MVar(NameId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArenaExprNode {
    BVar {
        idx: u32,
    },
    FVar {
        name: NameId,
    },
    MVar {
        name: NameId,
    },
    Sort {
        level: LevelId,
    },
    Const {
        name: NameId,
        levels: Vec<LevelId>,
    },
    App {
        f: ExprId,
        a: ExprId,
    },
    Lam {
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    ForallE {
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    LetE {
        decl_name: NameId,
        type_: ExprId,
        value: ExprId,
        body: ExprId,
        non_dep: bool,
    },
    Lit {
        literal: Literal,
    },
    MData {
        data: KVMap,
        expr: ExprId,
    },
    Proj {
        struct_name: NameId,
        idx: u64,
        expr: ExprId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AlphaNode {
    BVar(u32),
    FVar(NameId),
    MVar(NameId),
    Sort(LevelId),
    Const(NameId, Vec<LevelId>),
    App(AlphaExprId, AlphaExprId),
    Lam(AlphaExprId, AlphaExprId),
    ForallE(AlphaExprId, AlphaExprId),
    LetE(AlphaExprId, AlphaExprId, AlphaExprId, bool),
    Lit(Literal),
    Proj(NameId, u64, AlphaExprId),
}

/// Metadata stored per interned exact expression slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprSlot {
    pub node: ArenaExprNode,
    pub data: ExprData,
    pub alpha_id: AlphaExprId,
    pub expanded_weight: u64,
}

#[derive(Default)]
struct ArenaHasher(u64);

impl ArenaHasher {
    #[inline]
    fn mix(&mut self, w: u64) {
        self.0 = (self.0.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for ArenaHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for c in chunks {
            self.mix(u64::from_le_bytes(*c));
        }
        if !rest.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rest.len()].copy_from_slice(rest);
            self.mix(u64::from_le_bytes(tail));
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.mix(u64::from(i));
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.mix(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.mix(i);
    }
}

fn hash_name_node(node: &ArenaNameNode) -> u64 {
    let mut h = ArenaHasher(0x9e37_79b9_7f4a_7c15);
    match node {
        ArenaNameNode::Anonymous => h.write_u8(0),
        ArenaNameNode::Str { parent, component } => {
            h.write_u8(1);
            h.write_u32(parent.0);
            h.write(component.as_bytes());
        }
        ArenaNameNode::Num {
            parent,
            component,
            overflowed,
        } => {
            h.write_u8(2);
            h.write_u32(parent.0);
            h.write_u64(*component);
            h.write_u8(u8::from(*overflowed));
        }
    }
    h.finish()
}

fn hash_level_node(node: &ArenaLevelNode) -> u64 {
    let mut h = ArenaHasher(0xbf58_476d_1ce4_e5b9);
    match node {
        ArenaLevelNode::Zero => h.write_u8(0),
        ArenaLevelNode::Succ(u) => {
            h.write_u8(1);
            h.write_u32(u.0);
        }
        ArenaLevelNode::Max(u, v) => {
            h.write_u8(2);
            h.write_u32(u.0);
            h.write_u32(v.0);
        }
        ArenaLevelNode::IMax(u, v) => {
            h.write_u8(3);
            h.write_u32(u.0);
            h.write_u32(v.0);
        }
        ArenaLevelNode::Param(n) => {
            h.write_u8(4);
            h.write_u32(n.0);
        }
        ArenaLevelNode::MVar(n) => {
            h.write_u8(5);
            h.write_u32(n.0);
        }
    }
    h.finish()
}

fn hash_kv_map(h: &mut ArenaHasher, map: &KVMap) {
    h.write_u64(map.len() as u64);
    for (k, v) in map.entries() {
        h.write_u64(k.hash());
        match v {
            DataValue::OfString(s) => {
                h.write_u8(0);
                h.write(s.as_bytes());
            }
            DataValue::OfBool(b) => {
                h.write_u8(1);
                h.write_u8(u8::from(*b));
            }
            DataValue::OfName(n) => {
                h.write_u8(2);
                h.write_u64(n.hash());
            }
            DataValue::OfNat(n) => {
                h.write_u8(3);
                h.write_u64(*n);
            }
            DataValue::OfInt(i) => {
                h.write_u8(4);
                h.write_u64(*i as u64);
            }
            DataValue::OfSyntax(s) => {
                h.write_u8(5);
                h.write_u64(s.0);
            }
        }
    }
}

fn hash_expr_node(node: &ArenaExprNode) -> u64 {
    let mut h = ArenaHasher(0x94d0_49bb_1331_11eb);
    match node {
        ArenaExprNode::BVar { idx } => {
            h.write_u8(0);
            h.write_u32(*idx);
        }
        ArenaExprNode::FVar { name } => {
            h.write_u8(1);
            h.write_u32(name.0);
        }
        ArenaExprNode::MVar { name } => {
            h.write_u8(2);
            h.write_u32(name.0);
        }
        ArenaExprNode::Sort { level } => {
            h.write_u8(3);
            h.write_u32(level.0);
        }
        ArenaExprNode::Const { name, levels } => {
            h.write_u8(4);
            h.write_u32(name.0);
            h.write_u64(levels.len() as u64);
            for l in levels {
                h.write_u32(l.0);
            }
        }
        ArenaExprNode::App { f, a } => {
            h.write_u8(5);
            h.write_u32(f.0);
            h.write_u32(a.0);
        }
        ArenaExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            h.write_u8(6);
            h.write_u32(binder_name.0);
            h.write_u32(binder_type.0);
            h.write_u32(body.0);
            h.write_u64(binder_info.to_u64());
        }
        ArenaExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            h.write_u8(7);
            h.write_u32(binder_name.0);
            h.write_u32(binder_type.0);
            h.write_u32(body.0);
            h.write_u64(binder_info.to_u64());
        }
        ArenaExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            h.write_u8(8);
            h.write_u32(decl_name.0);
            h.write_u32(type_.0);
            h.write_u32(value.0);
            h.write_u32(body.0);
            h.write_u8(u8::from(*non_dep));
        }
        ArenaExprNode::Lit { literal } => {
            h.write_u8(9);
            Hash::hash(literal, &mut h);
        }
        ArenaExprNode::MData { data, expr } => {
            h.write_u8(10);
            h.write_u32(expr.0);
            hash_kv_map(&mut h, data);
        }
        ArenaExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => {
            h.write_u8(11);
            h.write_u32(struct_name.0);
            h.write_u64(*idx);
            h.write_u32(expr.0);
        }
    }
    h.finish()
}

fn hash_alpha_node(node: &AlphaNode) -> u64 {
    let mut h = ArenaHasher(0xd6e8_feb8_6659_fd93);
    match node {
        AlphaNode::BVar(idx) => {
            h.write_u8(0);
            h.write_u32(*idx);
        }
        AlphaNode::FVar(n) => {
            h.write_u8(1);
            h.write_u32(n.0);
        }
        AlphaNode::MVar(n) => {
            h.write_u8(2);
            h.write_u32(n.0);
        }
        AlphaNode::Sort(l) => {
            h.write_u8(3);
            h.write_u32(l.0);
        }
        AlphaNode::Const(n, ls) => {
            h.write_u8(4);
            h.write_u32(n.0);
            h.write_u64(ls.len() as u64);
            for l in ls {
                h.write_u32(l.0);
            }
        }
        AlphaNode::App(f, a) => {
            h.write_u8(5);
            h.write_u32(f.0);
            h.write_u32(a.0);
        }
        AlphaNode::Lam(d, b) => {
            h.write_u8(6);
            h.write_u32(d.0);
            h.write_u32(b.0);
        }
        AlphaNode::ForallE(d, b) => {
            h.write_u8(7);
            h.write_u32(d.0);
            h.write_u32(b.0);
        }
        AlphaNode::LetE(t, v, b, nd) => {
            h.write_u8(8);
            h.write_u32(t.0);
            h.write_u32(v.0);
            h.write_u32(b.0);
            h.write_u8(u8::from(*nd));
        }
        AlphaNode::Lit(lit) => {
            h.write_u8(9);
            Hash::hash(lit, &mut h);
        }
        AlphaNode::Proj(n, idx, e) => {
            h.write_u8(10);
            h.write_u32(n.0);
            h.write_u64(*idx);
            h.write_u32(e.0);
        }
    }
    h.finish()
}

/// Slab-allocated hash-consed DAG store for Lean names, levels, and expressions.
#[derive(Debug, Clone)]
pub struct ExprArena {
    budget: ArenaBudget,
    names: Vec<ArenaNameNode>,
    name_values: Vec<Name>,
    name_index: SwarIndexTable,
    levels: Vec<ArenaLevelNode>,
    level_values: Vec<Level>,
    level_index: SwarIndexTable,
    exprs: Vec<ExprSlot>,
    expr_index: SwarIndexTable,
    alpha_nodes: Vec<AlphaNode>,
    alpha_index: SwarIndexTable,
    hits: u64,
    misses: u64,
}

impl Default for ExprArena {
    fn default() -> Self {
        Self::new(ArenaBudget::default())
    }
}

impl ExprArena {
    pub fn new(budget: ArenaBudget) -> Self {
        let mut arena = Self {
            budget,
            names: Vec::new(),
            name_values: Vec::new(),
            name_index: SwarIndexTable::with_capacity(64),
            levels: Vec::new(),
            level_values: Vec::new(),
            level_index: SwarIndexTable::with_capacity(64),
            exprs: Vec::new(),
            expr_index: SwarIndexTable::with_capacity(256),
            alpha_nodes: Vec::new(),
            alpha_index: SwarIndexTable::with_capacity(256),
            hits: 0,
            misses: 0,
        };
        // Pre-seed Name::anonymous() at NameId(0) and Level::zero() at LevelId(0).
        let _ = arena.intern_name(&Name::anonymous());
        let _ = arena.intern_level(&Level::zero());
        arena
    }

    pub fn budget(&self) -> ArenaBudget {
        self.budget
    }

    pub fn expr_count(&self) -> usize {
        self.exprs.len()
    }

    pub fn name_count(&self) -> usize {
        self.names.len()
    }

    pub fn name_node(&self, id: NameId) -> &ArenaNameNode {
        &self.names[id.0 as usize]
    }

    pub fn level_count(&self) -> usize {
        self.levels.len()
    }

    pub fn level_node(&self, id: LevelId) -> &ArenaLevelNode {
        &self.levels[id.0 as usize]
    }

    pub fn alpha_count(&self) -> usize {
        self.alpha_nodes.len()
    }

    pub fn stats(&self) -> (u64, u64) {
        (self.hits, self.misses)
    }

    pub fn slot(&self, id: ExprId) -> &ExprSlot {
        &self.exprs[id.0 as usize]
    }

    pub fn alpha_id(&self, id: ExprId) -> AlphaExprId {
        self.exprs[id.0 as usize].alpha_id
    }

    pub fn expanded_weight(&self, id: ExprId) -> u64 {
        self.exprs[id.0 as usize].expanded_weight
    }

    pub fn data(&self, id: ExprId) -> ExprData {
        self.exprs[id.0 as usize].data
    }

    pub fn name_value(&self, id: NameId) -> &Name {
        &self.name_values[id.0 as usize]
    }

    pub fn level_value(&self, id: LevelId) -> &Level {
        &self.level_values[id.0 as usize]
    }

    /// Iteratively intern a hierarchical [`Name`] from root to leaf.
    pub fn intern_name(&mut self, name: &Name) -> NameId {
        let mut chain: Vec<Name> = Vec::new();
        let mut cur = name.clone();
        while !cur.is_anonymous() {
            let parent = cur.parent();
            chain.push(cur);
            cur = parent;
        }
        let mut id = self.intern_name_node(ArenaNameNode::Anonymous, Name::anonymous());
        for piece in chain.into_iter().rev() {
            let node = match piece.leaf_view() {
                LeafView::Anonymous => ArenaNameNode::Anonymous,
                LeafView::Str(s) => ArenaNameNode::Str {
                    parent: id,
                    component: s.to_owned(),
                },
                LeafView::Num(n) => ArenaNameNode::Num {
                    parent: id,
                    component: n,
                    overflowed: piece.component_overflowed(),
                },
            };
            id = self.intern_name_node(node, piece);
        }
        id
    }

    fn intern_name_node(&mut self, node: ArenaNameNode, value: Name) -> NameId {
        let h = hash_name_node(&node);
        let candidate_id = self.names.len() as u32;
        let names_ref = &self.names;
        let (idx, inserted) = self
            .name_index
            .get_or_insert(h, candidate_id, |i| names_ref[i as usize] == node);
        if inserted {
            self.names.push(node);
            self.name_values.push(value);
        }
        NameId(idx)
    }

    /// Iteratively intern a [`Level`] DAG.
    pub fn intern_level(&mut self, level: &Level) -> LevelId {
        enum Frame<'a> {
            Enter(&'a Level),
            Exit(&'a Level),
        }
        let mut memo: HashMap<usize, LevelId> = HashMap::new();
        let mut stack = vec![Frame::Enter(level)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(cur) => {
                    let key = cur.allocation_identity();
                    if memo.contains_key(&key) {
                        continue;
                    }
                    stack.push(Frame::Exit(cur));
                    match cur.view() {
                        LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => {}
                        LevelView::Succ(u) => stack.push(Frame::Enter(u)),
                        LevelView::Max(u, v) | LevelView::IMax(u, v) => {
                            stack.push(Frame::Enter(v));
                            stack.push(Frame::Enter(u));
                        }
                    }
                }
                Frame::Exit(cur) => {
                    let key = cur.allocation_identity();
                    if memo.contains_key(&key) {
                        continue;
                    }
                    let node = match cur.view() {
                        LevelView::Zero => ArenaLevelNode::Zero,
                        LevelView::Succ(u) => ArenaLevelNode::Succ(memo[&u.allocation_identity()]),
                        LevelView::Max(u, v) => ArenaLevelNode::Max(
                            memo[&u.allocation_identity()],
                            memo[&v.allocation_identity()],
                        ),
                        LevelView::IMax(u, v) => ArenaLevelNode::IMax(
                            memo[&u.allocation_identity()],
                            memo[&v.allocation_identity()],
                        ),
                        LevelView::Param(n) => ArenaLevelNode::Param(self.intern_name(n)),
                        LevelView::MVar(m) => ArenaLevelNode::MVar(self.intern_name(&m.0)),
                    };
                    let id = self.intern_level_node(node, cur.clone());
                    memo.insert(key, id);
                }
            }
        }
        memo[&level.allocation_identity()]
    }

    fn intern_level_node(&mut self, node: ArenaLevelNode, value: Level) -> LevelId {
        let h = hash_level_node(&node);
        let candidate_id = self.levels.len() as u32;
        let levels_ref = &self.levels;
        let (idx, inserted) = self
            .level_index
            .get_or_insert(h, candidate_id, |i| levels_ref[i as usize] == node);
        if inserted {
            self.levels.push(node);
            self.level_values.push(value);
        }
        LevelId(idx)
    }

    fn intern_alpha(&mut self, node: AlphaNode) -> AlphaExprId {
        let h = hash_alpha_node(&node);
        let candidate_id = self.alpha_nodes.len() as u32;
        let nodes_ref = &self.alpha_nodes;
        let (idx, inserted) = self
            .alpha_index
            .get_or_insert(h, candidate_id, |i| nodes_ref[i as usize] == node);
        if inserted {
            self.alpha_nodes.push(node);
        }
        AlphaExprId(idx)
    }

    fn intern_expr_slot(
        &mut self,
        node: ArenaExprNode,
        data: ExprData,
        alpha_id: AlphaExprId,
        expanded_weight: u64,
    ) -> Outcome<ExprId> {
        if expanded_weight > self.budget.max_expanded_weight {
            return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::StructuralBudget {
                    unit: StructuralUnit::ExpandedWeight,
                },
                allowed: self.budget.max_expanded_weight,
                observed: expanded_weight,
            }));
        }
        let h = hash_expr_node(&node);
        if let Some(existing) = self
            .expr_index
            .get(h, |i| self.exprs[i as usize].node == node)
        {
            self.hits += 1;
            return Outcome::Complete(ExprId(existing));
        }
        let observed_nodes = (self.exprs.len() as u64).saturating_add(1);
        if observed_nodes > self.budget.max_nodes {
            return Outcome::Inconclusive(Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::StructuralBudget {
                    unit: StructuralUnit::ProducedNodes,
                },
                allowed: self.budget.max_nodes,
                observed: observed_nodes,
            }));
        }
        let candidate_id = self.exprs.len() as u32;
        self.exprs.push(ExprSlot {
            node,
            data,
            alpha_id,
            expanded_weight,
        });
        let exprs_ref = &self.exprs;
        let (idx, _inserted) = self.expr_index.get_or_insert(h, candidate_id, |i| {
            exprs_ref[i as usize].node == exprs_ref[candidate_id as usize].node
        });
        self.misses += 1;
        Outcome::Complete(ExprId(idx))
    }

    /// Iteratively intern a kernel [`Expr`] DAG with pointer memoization and
    /// FL-INV-07 `max_nodes` + `max_expanded_weight` enforcement.
    pub fn intern_expr(&mut self, expr: &Expr) -> Outcome<ExprId> {
        enum Frame<'a> {
            Enter(&'a Expr),
            Exit(&'a Expr),
        }
        let mut memo: HashMap<usize, ExprId> = HashMap::new();
        let mut stack = vec![Frame::Enter(expr)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(cur) => {
                    let key = cur.allocation_identity();
                    if memo.contains_key(&key) {
                        continue;
                    }
                    stack.push(Frame::Exit(cur));
                    match cur.node() {
                        ExprNode::BVar { .. }
                        | ExprNode::FVar { .. }
                        | ExprNode::MVar { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Const { .. }
                        | ExprNode::Lit { .. } => {}
                        ExprNode::App { f, a } => {
                            stack.push(Frame::Enter(a));
                            stack.push(Frame::Enter(f));
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(Frame::Enter(body));
                            stack.push(Frame::Enter(binder_type));
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(Frame::Enter(body));
                            stack.push(Frame::Enter(value));
                            stack.push(Frame::Enter(type_));
                        }
                        ExprNode::MData { expr: inner, .. }
                        | ExprNode::Proj { expr: inner, .. } => {
                            stack.push(Frame::Enter(inner));
                        }
                    }
                }
                Frame::Exit(cur) => {
                    let key = cur.allocation_identity();
                    if memo.contains_key(&key) {
                        continue;
                    }
                    let data = cur.data();
                    let (node, alpha_id, weight) = match cur.node() {
                        ExprNode::BVar { idx } => (
                            ArenaExprNode::BVar { idx: *idx },
                            self.intern_alpha(AlphaNode::BVar(*idx)),
                            1u64,
                        ),
                        ExprNode::FVar { id } => {
                            let n = self.intern_name(&id.0);
                            (
                                ArenaExprNode::FVar { name: n },
                                self.intern_alpha(AlphaNode::FVar(n)),
                                1u64,
                            )
                        }
                        ExprNode::MVar { id } => {
                            let n = self.intern_name(&id.0);
                            (
                                ArenaExprNode::MVar { name: n },
                                self.intern_alpha(AlphaNode::MVar(n)),
                                1u64,
                            )
                        }
                        ExprNode::Sort { level } => {
                            let l = self.intern_level(level);
                            (
                                ArenaExprNode::Sort { level: l },
                                self.intern_alpha(AlphaNode::Sort(l)),
                                1u64,
                            )
                        }
                        ExprNode::Const { name, levels } => {
                            let n = self.intern_name(name);
                            let ls: Vec<LevelId> =
                                levels.iter().map(|l| self.intern_level(l)).collect();
                            let alpha = self.intern_alpha(AlphaNode::Const(n, ls.clone()));
                            (
                                ArenaExprNode::Const {
                                    name: n,
                                    levels: ls,
                                },
                                alpha,
                                1u64,
                            )
                        }
                        ExprNode::App { f, a } => {
                            let fid = memo[&f.allocation_identity()];
                            let aid = memo[&a.allocation_identity()];
                            let alpha = self.intern_alpha(AlphaNode::App(
                                self.alpha_id(fid),
                                self.alpha_id(aid),
                            ));
                            let w = 1u64
                                .saturating_add(self.expanded_weight(fid))
                                .saturating_add(self.expanded_weight(aid));
                            (ArenaExprNode::App { f: fid, a: aid }, alpha, w)
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let bn = self.intern_name(binder_name);
                            let dt = memo[&binder_type.allocation_identity()];
                            let bd = memo[&body.allocation_identity()];
                            let alpha = self
                                .intern_alpha(AlphaNode::Lam(self.alpha_id(dt), self.alpha_id(bd)));
                            let w = 1u64
                                .saturating_add(self.expanded_weight(dt))
                                .saturating_add(self.expanded_weight(bd));
                            (
                                ArenaExprNode::Lam {
                                    binder_name: bn,
                                    binder_type: dt,
                                    body: bd,
                                    binder_info: *binder_info,
                                },
                                alpha,
                                w,
                            )
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let bn = self.intern_name(binder_name);
                            let dt = memo[&binder_type.allocation_identity()];
                            let bd = memo[&body.allocation_identity()];
                            let alpha = self.intern_alpha(AlphaNode::ForallE(
                                self.alpha_id(dt),
                                self.alpha_id(bd),
                            ));
                            let w = 1u64
                                .saturating_add(self.expanded_weight(dt))
                                .saturating_add(self.expanded_weight(bd));
                            (
                                ArenaExprNode::ForallE {
                                    binder_name: bn,
                                    binder_type: dt,
                                    body: bd,
                                    binder_info: *binder_info,
                                },
                                alpha,
                                w,
                            )
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            let dn = self.intern_name(decl_name);
                            let tid = memo[&type_.allocation_identity()];
                            let vid = memo[&value.allocation_identity()];
                            let bid = memo[&body.allocation_identity()];
                            let alpha = self.intern_alpha(AlphaNode::LetE(
                                self.alpha_id(tid),
                                self.alpha_id(vid),
                                self.alpha_id(bid),
                                *non_dep,
                            ));
                            let w = 1u64
                                .saturating_add(self.expanded_weight(tid))
                                .saturating_add(self.expanded_weight(vid))
                                .saturating_add(self.expanded_weight(bid));
                            (
                                ArenaExprNode::LetE {
                                    decl_name: dn,
                                    type_: tid,
                                    value: vid,
                                    body: bid,
                                    non_dep: *non_dep,
                                },
                                alpha,
                                w,
                            )
                        }
                        ExprNode::Lit { literal } => {
                            let alpha = self.intern_alpha(AlphaNode::Lit(literal.clone()));
                            (
                                ArenaExprNode::Lit {
                                    literal: literal.clone(),
                                },
                                alpha,
                                1u64,
                            )
                        }
                        ExprNode::MData {
                            data: kv,
                            expr: inner,
                        } => {
                            let iid = memo[&inner.allocation_identity()];
                            // MData is transparent for alpha-equivalence.
                            let alpha = self.alpha_id(iid);
                            let w = 1u64.saturating_add(self.expanded_weight(iid));
                            (
                                ArenaExprNode::MData {
                                    data: kv.clone(),
                                    expr: iid,
                                },
                                alpha,
                                w,
                            )
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr: inner,
                        } => {
                            let sn = self.intern_name(struct_name);
                            let iid = memo[&inner.allocation_identity()];
                            let alpha =
                                self.intern_alpha(AlphaNode::Proj(sn, *idx, self.alpha_id(iid)));
                            let w = 1u64.saturating_add(self.expanded_weight(iid));
                            (
                                ArenaExprNode::Proj {
                                    struct_name: sn,
                                    idx: *idx,
                                    expr: iid,
                                },
                                alpha,
                                w,
                            )
                        }
                    };
                    match self.intern_expr_slot(node, data, alpha_id, weight) {
                        Outcome::Complete(id) => {
                            memo.insert(key, id);
                        }
                        other => return other,
                    }
                }
            }
        }
        Outcome::Complete(memo[&expr.allocation_identity()])
    }

    /// Construct an `App(f, a)` directly inside the arena with exact `ExprData`
    /// parity (`ExprData::pack_app`) and DAG-bomb budget checking.
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> Outcome<ExprId> {
        let data = ExprData::pack_app(self.data(f), self.data(a));
        let alpha = self.intern_alpha(AlphaNode::App(self.alpha_id(f), self.alpha_id(a)));
        let weight = 1u64
            .saturating_add(self.expanded_weight(f))
            .saturating_add(self.expanded_weight(a));
        self.intern_expr_slot(ArenaExprNode::App { f, a }, data, alpha, weight)
    }

    /// Construct a `BVar(idx)` directly inside the arena.
    pub fn mk_bvar(&mut self, idx: u32) -> Outcome<Result<ExprId, TooManyBoundVars>> {
        let Ok(e) = Expr::bvar(idx) else {
            return Outcome::Complete(Err(TooManyBoundVars {
                range: idx.saturating_add(1),
            }));
        };
        let data = e.data();
        let alpha = self.intern_alpha(AlphaNode::BVar(idx));
        match self.intern_expr_slot(ArenaExprNode::BVar { idx }, data, alpha, 1) {
            Outcome::Complete(id) => Outcome::Complete(Ok(id)),
            Outcome::Inconclusive(inc) => Outcome::Inconclusive(inc),
            Outcome::InternalFault(f) => Outcome::InternalFault(f),
        }
    }

    /// Iteratively materialize an exact [`Expr`] from `id`, preserving all
    /// binder names, [`BinderInfo`], `non_dep`, and [`KVMap`] metadata losslessly.
    pub fn materialize_expr(&self, id: ExprId) -> Expr {
        enum Frame {
            Enter(ExprId),
            Exit(ExprId),
        }
        let mut built: HashMap<ExprId, Expr> = HashMap::new();
        let mut stack = vec![Frame::Enter(id)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(cur) => {
                    if built.contains_key(&cur) {
                        continue;
                    }
                    stack.push(Frame::Exit(cur));
                    match &self.slot(cur).node {
                        ArenaExprNode::BVar { .. }
                        | ArenaExprNode::FVar { .. }
                        | ArenaExprNode::MVar { .. }
                        | ArenaExprNode::Sort { .. }
                        | ArenaExprNode::Const { .. }
                        | ArenaExprNode::Lit { .. } => {}
                        ArenaExprNode::App { f, a } => {
                            stack.push(Frame::Enter(*a));
                            stack.push(Frame::Enter(*f));
                        }
                        ArenaExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ArenaExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(Frame::Enter(*body));
                            stack.push(Frame::Enter(*binder_type));
                        }
                        ArenaExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(Frame::Enter(*body));
                            stack.push(Frame::Enter(*value));
                            stack.push(Frame::Enter(*type_));
                        }
                        ArenaExprNode::MData { expr, .. } | ArenaExprNode::Proj { expr, .. } => {
                            stack.push(Frame::Enter(*expr));
                        }
                    }
                }
                Frame::Exit(cur) => {
                    if built.contains_key(&cur) {
                        continue;
                    }
                    let expr = match &self.slot(cur).node {
                        ArenaExprNode::BVar { idx } => {
                            Expr::bvar(*idx).expect("interned bvar already validated")
                        }
                        ArenaExprNode::FVar { name } => {
                            Expr::fvar(FVarId(self.name_value(*name).clone()))
                        }
                        ArenaExprNode::MVar { name } => {
                            Expr::mvar(MVarId(self.name_value(*name).clone()))
                        }
                        ArenaExprNode::Sort { level } => {
                            Expr::sort(self.level_value(*level).clone())
                        }
                        ArenaExprNode::Const { name, levels } => Expr::const_(
                            self.name_value(*name).clone(),
                            levels
                                .iter()
                                .map(|l| self.level_value(*l).clone())
                                .collect(),
                        ),
                        ArenaExprNode::App { f, a } => {
                            Expr::app(built[f].clone(), built[a].clone())
                        }
                        ArenaExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::lam(
                            self.name_value(*binder_name).clone(),
                            built[binder_type].clone(),
                            built[body].clone(),
                            *binder_info,
                        ),
                        ArenaExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::forall_e(
                            self.name_value(*binder_name).clone(),
                            built[binder_type].clone(),
                            built[body].clone(),
                            *binder_info,
                        ),
                        ArenaExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => Expr::let_e(
                            self.name_value(*decl_name).clone(),
                            built[type_].clone(),
                            built[value].clone(),
                            built[body].clone(),
                            *non_dep,
                        ),
                        ArenaExprNode::Lit { literal } => Expr::lit(literal.clone()),
                        ArenaExprNode::MData { data, expr } => {
                            Expr::mdata(data.clone(), built[expr].clone())
                        }
                        ArenaExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => Expr::proj(
                            self.name_value(*struct_name).clone(),
                            *idx,
                            built[expr].clone(),
                        ),
                    };
                    built.insert(cur, expr);
                }
            }
        }
        built.remove(&id).expect("root id materialized")
    }
}

// ---------------------------------------------------------------------------
// Hindsight Conversion-Witness Choice Log (FL-INV-06 Advisory Artifact)
// ---------------------------------------------------------------------------

/// Wire magic + version for conversion-witness choice streams.
pub const CONVERSION_WITNESS_MAGIC: [u8; 8] = *b"FLNWIT01";
pub const CONVERSION_WITNESS_VERSION: u16 = 1;

/// Which side of a definitional-equality goal an atomic reduction step applies to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WitnessSide {
    Left = 0,
    Right = 1,
    Both = 2,
}

impl WitnessSide {
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Left),
            1 => Some(Self::Right),
            2 => Some(Self::Both),
            _ => None,
        }
    }
}

/// Minimal nondeterministic reduction choices recorded by K1 in Hindsight mode.
/// Every step is advisory and independently re-verified by `fln-checker` (FL-INV-06).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConversionStep {
    Delta {
        side: WitnessSide,
        constant: String,
    },
    Beta {
        side: WitnessSide,
    },
    Zeta {
        side: WitnessSide,
    },
    Iota {
        side: WitnessSide,
        recursor: String,
    },
    Quot {
        side: WitnessSide,
    },
    NatLit {
        side: WitnessSide,
        result_dec: String,
    },
    StringLit {
        side: WitnessSide,
    },
    ProofIrrel {
        proof_side: WitnessSide,
    },
    StructEta {
        side: WitnessSide,
        struct_name: String,
        field_count: u32,
    },
    FunEta {
        side: WitnessSide,
    },
}

/// FL-INV-07 bounds on witness recording so pathological proofs never OOM.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessBudget {
    pub max_steps: usize,
    /// Limit on the complete encoded witness, including its checksum.
    pub max_bytes: usize,
}

impl Default for WitnessBudget {
    fn default() -> Self {
        Self {
            max_steps: 65_536,
            max_bytes: 2 * 1024 * 1024,
        }
    }
}

/// Bounded, deterministic conversion-witness trace emitted out-of-band by K1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConversionWitnessLog {
    pub version: u16,
    pub declaration: String,
    pub steps: Vec<ConversionStep>,
    pub truncated: bool,
    budget: WitnessBudget,
    wire_bytes: usize,
}

impl ConversionWitnessLog {
    pub fn new(declaration: impl Into<String>, budget: WitnessBudget) -> Self {
        let declaration = declaration.into();
        // Include the version, truncation flag, name length, step count and
        // trailing checksum even when no conversion step has been recorded.
        let wire_bytes = CONVERSION_WITNESS_MAGIC.len()
            + size_of::<u16>()
            + size_of::<u8>()
            + 2 * size_of::<u32>()
            + declaration.len()
            + size_of::<u64>();
        Self {
            version: CONVERSION_WITNESS_VERSION,
            declaration,
            steps: Vec::new(),
            truncated: wire_bytes > budget.max_bytes,
            budget,
            wire_bytes,
        }
    }

    /// Record one choice step if within budget; marks `truncated = true` otherwise.
    pub fn push(&mut self, step: ConversionStep) -> bool {
        if self.truncated || self.steps.len() >= self.budget.max_steps {
            self.truncated = true;
            return false;
        }
        let step_bytes = encoded_step_bytes(&step);
        if step_bytes > self.budget.max_bytes.saturating_sub(self.wire_bytes) {
            self.truncated = true;
            return false;
        }
        self.wire_bytes += step_bytes;
        self.steps.push(step);
        true
    }

    /// Canonical binary encoding with explicit schema magic, version, and integrity checksum.
    /// If even the empty frame exceeds the budget, omit the witness. An empty
    /// slice cannot validate and forces the consumer to recompute.
    pub fn encode_bytes(&self) -> Vec<u8> {
        if self.wire_bytes > self.budget.max_bytes {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(self.wire_bytes);
        out.extend_from_slice(&CONVERSION_WITNESS_MAGIC);
        out.extend_from_slice(&self.version.to_le_bytes());
        out.push(u8::from(self.truncated));
        write_str(&mut out, &self.declaration);
        out.extend_from_slice(&(self.steps.len() as u32).to_le_bytes());
        for step in &self.steps {
            match step {
                ConversionStep::Delta { side, constant } => {
                    out.push(0);
                    out.push(*side as u8);
                    write_str(&mut out, constant);
                }
                ConversionStep::Beta { side } => {
                    out.push(1);
                    out.push(*side as u8);
                }
                ConversionStep::Zeta { side } => {
                    out.push(2);
                    out.push(*side as u8);
                }
                ConversionStep::Iota { side, recursor } => {
                    out.push(3);
                    out.push(*side as u8);
                    write_str(&mut out, recursor);
                }
                ConversionStep::Quot { side } => {
                    out.push(4);
                    out.push(*side as u8);
                }
                ConversionStep::NatLit { side, result_dec } => {
                    out.push(5);
                    out.push(*side as u8);
                    write_str(&mut out, result_dec);
                }
                ConversionStep::StringLit { side } => {
                    out.push(6);
                    out.push(*side as u8);
                }
                ConversionStep::ProofIrrel { proof_side } => {
                    out.push(7);
                    out.push(*proof_side as u8);
                }
                ConversionStep::StructEta {
                    side,
                    struct_name,
                    field_count,
                } => {
                    out.push(8);
                    out.push(*side as u8);
                    write_str(&mut out, struct_name);
                    out.extend_from_slice(&field_count.to_le_bytes());
                }
                ConversionStep::FunEta { side } => {
                    out.push(9);
                    out.push(*side as u8);
                }
            }
        }
        // Append deterministic 64-bit FNV-1a integrity digest over the payload.
        let checksum = fnv1a_64(&out);
        out.extend_from_slice(&checksum.to_le_bytes());
        // Callers can edit the public declaration and steps after recording.
        if out.len() > self.budget.max_bytes {
            return Vec::new();
        }
        out
    }

    /// Deterministic hash of the canonical wire encoding (for witness dedup/telemetry).
    pub fn wire_fingerprint(&self) -> u64 {
        let bytes = self.encode_bytes();
        mix_hash(string_hash(&self.declaration), fnv1a_64(&bytes))
    }
}

fn encoded_step_bytes(step: &ConversionStep) -> usize {
    match step {
        ConversionStep::Delta { constant, .. } => 6 + constant.len(),
        ConversionStep::Iota { recursor, .. } => 6 + recursor.len(),
        ConversionStep::NatLit { result_dec, .. } => 6 + result_dec.len(),
        ConversionStep::StructEta { struct_name, .. } => 10 + struct_name.len(),
        ConversionStep::Beta { .. }
        | ConversionStep::Zeta { .. }
        | ConversionStep::Quot { .. }
        | ConversionStep::StringLit { .. }
        | ConversionStep::ProofIrrel { .. }
        | ConversionStep::FunEta { .. } => 2,
    }
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Ensure helper types remain wired for callers importing `arena` directly.
#[allow(dead_code)]
fn _arena_type_check(_: &NatLit, _: &LMVarId) {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::InconclusiveCause;

    #[test]
    fn swar_swiss_table_100k_insert_lookup_delete_stress() {
        let mut table = SwarIndexTable::with_capacity(16);
        let mut model: HashMap<u32, u64> = HashMap::new();
        let mut keys: Vec<u64> = Vec::new();

        // 100,000 mixed insert / lookup / tombstone delete cycles.
        for step in 0u32..100_000 {
            let k = (u64::from(step).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ 0xa5a5_5a5a_f0f0_0f0f;
            let val_idx = keys.len() as u32;
            keys.push(k);
            let (got, inserted) = table.get_or_insert(k, val_idx, |idx| keys[idx as usize] == k);
            assert!(inserted);
            assert_eq!(got, val_idx);
            model.insert(val_idx, k);
            assert!(
                table.load_factor() <= 0.875 + f64::EPSILON,
                "load factor exceeded 7/8 ceiling: {}",
                table.load_factor()
            );

            // Periodically delete an earlier live key to stress tombstones + in-place rehash.
            if step % 3 == 2 {
                let victim = step - 2;
                let vk = keys[victim as usize];
                let removed = table.remove(vk, |idx| idx == victim);
                assert_eq!(removed, Some(victim));
                model.remove(&victim);
                assert_eq!(table.get(vk, |idx| idx == victim), None);
            }
        }

        assert_eq!(table.len(), model.len());
        for (&idx, &k) in &model {
            assert_eq!(
                table.get(k, |cand| cand == idx),
                Some(idx),
                "missed live key after 100k stress cycles"
            );
        }
    }

    #[test]
    fn structural_vs_alpha_canonical_interning_preserves_binders_and_mdata() {
        let mut arena = ExprArena::default();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let b0 = Expr::bvar(0).unwrap();

        let lam_x = Expr::lam(
            Name::from_components(["x"]),
            nat.clone(),
            b0.clone(),
            BinderInfo::Default,
        );
        let lam_y_imp = Expr::lam(
            Name::from_components(["y"]),
            nat.clone(),
            b0.clone(),
            BinderInfo::Implicit,
        );
        let kv_entries = vec![(Name::from_components(["tag"]), DataValue::OfBool(true))];
        let mdata_lam = Expr::mdata(KVMap::from_entries(kv_entries), lam_x.clone());

        let Outcome::Complete(id_x) = arena.intern_expr(&lam_x) else {
            panic!("expected complete intern");
        };
        let Outcome::Complete(id_x_dup) = arena.intern_expr(&lam_x) else {
            panic!("expected complete duplicate intern");
        };
        let Outcome::Complete(id_y) = arena.intern_expr(&lam_y_imp) else {
            panic!("expected complete intern for lam_y_imp");
        };
        let Outcome::Complete(id_md) = arena.intern_expr(&mdata_lam) else {
            panic!("expected complete intern for mdata_lam");
        };

        // Identical structure deduplicates to identical ExprId.
        assert_eq!(id_x, id_x_dup);
        // Distinct binder name/BinderInfo and MData retain distinct exact ExprIds...
        assert_ne!(id_x, id_y);
        assert_ne!(id_x, id_md);
        // ...while sharing the EXACT same AlphaExprId for cross-declaration memoization!
        assert_eq!(arena.alpha_id(id_x), arena.alpha_id(id_y));
        assert_eq!(arena.alpha_id(id_x), arena.alpha_id(id_md));

        // Exact materialization preserves binder names, BinderInfo, MData, and ExprData bit-for-bit.
        let mat_x = arena.materialize_expr(id_x);
        let mat_y = arena.materialize_expr(id_y);
        let mat_md = arena.materialize_expr(id_md);
        assert_eq!(mat_x, lam_x);
        assert_eq!(mat_y, lam_y_imp);
        assert_eq!(mat_md, mdata_lam);
        assert_eq!(arena.data(id_x), lam_x.data());
        assert_eq!(arena.data(id_y), lam_y_imp.data());
        assert_eq!(arena.data(id_md), mdata_lam.data());
    }

    #[test]
    fn dag_bomb_2_pow_40_triggers_typed_inconclusive_expanded_weight() {
        // Construct a 41-node shared DAG denoting 2^41 - 1 > 2^40 unshared tree nodes.
        let mut bomb = Expr::bvar(0).unwrap();
        for _ in 0..41 {
            bomb = Expr::app(bomb.clone(), bomb);
        }
        let mut arena = ExprArena::new(ArenaBudget {
            max_nodes: 1_000_000,
            max_expanded_weight: 1u64 << 30,
        });
        match arena.intern_expr(&bomb) {
            Outcome::Inconclusive(inc) => match inc.cause {
                InconclusiveCause::ResourceExhausted { usage } => {
                    assert_eq!(
                        usage.reason,
                        ResourceReason::StructuralBudget {
                            unit: StructuralUnit::ExpandedWeight
                        }
                    );
                    assert!(usage.is_genuine_exhaustion());
                    assert_eq!(usage.allowed, 1u64 << 30);
                    assert!(usage.observed > usage.allowed);
                }
                other => panic!("expected ExpandedWeight exhaustion, got {other:?}"),
            },
            other => panic!("DAG bomb must yield Outcome::Inconclusive, got {other:?}"),
        }
    }

    #[test]
    fn deep_chain_20k_interns_and_materializes_iteratively_without_stack_overflow() {
        let mut e = Expr::bvar(0).unwrap();
        let leaf = Expr::const_(Name::from_components(["f"]), vec![]);
        for _ in 0..20_000 {
            e = Expr::app(leaf.clone(), e);
        }
        let mut arena = ExprArena::default();
        let Outcome::Complete(id) = arena.intern_expr(&e) else {
            panic!("20k linear chain should intern cleanly");
        };
        assert_eq!(arena.expanded_weight(id), 40_001);
        let round = arena.materialize_expr(id);
        assert_eq!(round.data(), e.data());
    }

    #[test]
    fn witness_budget_counts_the_entire_wire_frame() {
        let make_log = |max_bytes| {
            ConversionWitnessLog::new(
                "Demo.α",
                WitnessBudget {
                    max_bytes,
                    ..WitnessBudget::default()
                },
            )
        };
        let step = ConversionStep::Delta {
            side: WitnessSide::Left,
            constant: "Demo.β".to_owned(),
        };
        let mut full = make_log(1024);
        let empty_len = full.encode_bytes().len();
        assert!(full.push(step.clone()));
        let wire = full.encode_bytes();
        let mut exact = make_log(wire.len());
        assert!(exact.push(step.clone()));
        assert_eq!(exact.encode_bytes(), wire);

        let mut short = make_log(wire.len() - 1);
        assert!(!short.push(step.clone()));
        assert!(short.truncated && short.steps.is_empty());
        assert_eq!(short.encode_bytes().len(), empty_len);

        for cap in [0, empty_len - 1] {
            let mut absent = make_log(cap);
            assert!(absent.truncated);
            assert!(!absent.push(step.clone()));
            assert!(absent.encode_bytes().is_empty());
        }
    }

    #[test]
    fn conversion_witness_log_bounds_and_encodes_deterministically() {
        let mut log = ConversionWitnessLog::new(
            "Nat.add_comm",
            WitnessBudget {
                max_steps: 3,
                max_bytes: 1024,
            },
        );
        assert!(log.push(ConversionStep::Delta {
            side: WitnessSide::Left,
            constant: "Nat.add".to_owned(),
        }));
        assert!(log.push(ConversionStep::Beta {
            side: WitnessSide::Left,
        }));
        assert!(log.push(ConversionStep::NatLit {
            side: WitnessSide::Both,
            result_dec: "42".to_owned(),
        }));
        assert!(!log.truncated);
        // Fourth step exceeds max_steps = 3 and sets FL-INV-07 truncation flag.
        assert!(!log.push(ConversionStep::FunEta {
            side: WitnessSide::Right,
        }));
        assert!(log.truncated);
        let bytes = log.encode_bytes();
        assert_eq!(&bytes[..8], &CONVERSION_WITNESS_MAGIC);
        assert_eq!(
            u16::from_le_bytes([bytes[8], bytes[9]]),
            CONVERSION_WITNESS_VERSION
        );
        assert_eq!(bytes[10], 1); // truncated == true
    }
}
