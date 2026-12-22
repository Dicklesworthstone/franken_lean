//! Independent checker-owned SWAR Swiss-Table, `WireExprArena`, Hindsight
//! conversion-witness linear verifier with unconditional recomputation fallback,
//! and AMAC K-way interleaved batch scheduler (plan §8.3b, §8.6, FL-INV-06,
//! FL-INV-07; bead `fln-rc1218-bridge-program-gtxv.7`).
//!
//! # Independence Covenant (`FLN-STRUCT-037`)
//! This module is 100% checker-owned: it depends on neither `fln-core` nor
//! `fln-kernel`, never calls any shared canonical parser, and never trusts any
//! untrusted witness claim without checking every atomic step against
//! checker-owned `WireExpr` terms and `WhnfContext`. On ANY malformed wire
//! envelope, unknown schema version, corrupted integrity digest, step mismatch,
//! cycle, or budget stop, it records a typed [`WitnessFallbackReason`] and
//! unconditionally falls back to full independent [`crate::defeq::def_eq_with`].

use std::collections::HashSet;

use crate::defeq::{DefEqBudget, DefEqOutcome, QuickDefEqOutcome, def_eq_with, quick_def_eq_with};
use crate::nat_reduce::{NatReductionOutcome, reduce_nat_with};
use crate::reading::expr_digest;
use crate::string_reduce::{StringExpansionOutcome, expand_string_literal_with};
use crate::whnf::{
    WhnfContext, WhnfCoreOutcome, WhnfInput, WhnfOutcome, whnf_core_step_of_with,
    whnf_delta_step_of_with,
};
use crate::wire::{ExprNode, NamePart, WireExpr, WireName};

/// Canonical wire magic and supported schema version for conversion witnesses.
pub const WITNESS_MAGIC: [u8; 8] = *b"FLNWIT01";
pub const WITNESS_VERSION: u16 = 1;

/// Maximum witness wire payload decoded in one pass before forcing fallback.
pub const MAX_WITNESS_BYTES: usize = 4 * 1024 * 1024;
/// Maximum witness steps replayed before forcing fallback (FL-INV-07).
pub const MAX_WITNESS_STEPS: usize = 65_536;

// ---------------------------------------------------------------------------
// Independent Checker-Owned SWAR Swiss-Table (`#![forbid(unsafe_code)]`)
// ---------------------------------------------------------------------------

const GROUP_WIDTH: usize = 8;
const CTRL_EMPTY: u8 = 0x80;
const CTRL_TOMBSTONE: u8 = 0xFE;
const LO_MASK: u64 = 0x0101_0101_0101_0101;
const HI_MASK: u64 = 0x8080_8080_8080_8080;

#[inline]
fn tag_h2(hash: u64) -> u8 {
    ((hash >> 57) as u8) & 0x7F
}

#[inline]
fn match_tag(group: u64, byte: u8) -> u64 {
    let x = group ^ LO_MASK.wrapping_mul(u64::from(byte));
    x.wrapping_sub(LO_MASK) & !x & HI_MASK
}

#[inline]
fn match_empty(group: u64) -> u64 {
    match_tag(group, CTRL_EMPTY)
}

#[inline]
fn match_available(group: u64) -> u64 {
    group & HI_MASK
}

/// Pure-safe (`#![forbid(unsafe_code)]`) checker-owned SWAR Swiss-Table probing
/// 8 control bytes per word with 7/8 load-factor bound and tombstone recycling.
#[derive(Debug, Clone)]
pub struct CheckerSwarTable {
    ctrl: Vec<u8>,
    slots: Vec<(u64, u32)>,
    mask: usize,
    len: usize,
    growth_left: usize,
}

impl Default for CheckerSwarTable {
    fn default() -> Self {
        Self::with_capacity(16)
    }
}

impl CheckerSwarTable {
    pub fn with_capacity(min_entries: usize) -> Self {
        let buckets = (min_entries.saturating_mul(8) / 7 + 1)
            .max(16)
            .next_power_of_two();
        Self::with_buckets(buckets)
    }

    fn with_buckets(buckets: usize) -> Self {
        let ctrl = vec![CTRL_EMPTY; buckets + GROUP_WIDTH];
        let slots = vec![(0u64, 0u32); buckets];
        Self {
            ctrl,
            slots,
            mask: buckets - 1,
            len: 0,
            growth_left: (buckets * 7) / 8,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn load_factor(&self) -> f64 {
        (self.len as f64) / (self.slots.len() as f64)
    }

    #[inline]
    fn group(&self, pos: usize) -> u64 {
        let arr: [u8; 8] = self.ctrl[pos..pos + GROUP_WIDTH]
            .try_into()
            .expect("mirror bytes keep group load in bounds");
        u64::from_le_bytes(arr)
    }

    #[inline]
    fn set_ctrl(&mut self, index: usize, value: u8) {
        self.ctrl[index] = value;
        if index < GROUP_WIDTH {
            self.ctrl[self.slots.len() + index] = value;
        }
    }

    pub fn get<F>(&self, hash: u64, mut eq: F) -> Option<u32>
    where
        F: FnMut(u32) -> bool,
    {
        let h2 = tag_h2(hash);
        let mut pos = (hash as usize) & self.mask;
        let mut stride = 0usize;
        loop {
            let g = self.group(pos);
            let mut m = match_tag(g, h2);
            while m != 0 {
                let bit = m.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.mask;
                let (sh, val) = self.slots[idx];
                if sh == hash && eq(val) {
                    return Some(val);
                }
                m &= m - 1;
            }
            if match_empty(g) != 0 {
                return None;
            }
            stride += GROUP_WIDTH;
            pos = (pos + stride) & self.mask;
        }
    }

    pub fn get_or_insert<F>(&mut self, hash: u64, value: u32, mut eq: F) -> (u32, bool)
    where
        F: FnMut(u32) -> bool,
    {
        if self.growth_left == 0 {
            self.rehash();
        }
        let h2 = tag_h2(hash);
        let mut pos = (hash as usize) & self.mask;
        let mut stride = 0usize;
        let mut first_free: Option<usize> = None;
        loop {
            let g = self.group(pos);
            let mut m = match_tag(g, h2);
            while m != 0 {
                let bit = m.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.mask;
                let (sh, existing) = self.slots[idx];
                if sh == hash && eq(existing) {
                    return (existing, false);
                }
                m &= m - 1;
            }
            if first_free.is_none() {
                let avail = match_available(g);
                if avail != 0 {
                    let bit = avail.trailing_zeros() as usize;
                    first_free = Some((pos + (bit >> 3)) & self.mask);
                }
            }
            if match_empty(g) != 0 {
                let dst = first_free.expect("empty slot present");
                if self.ctrl[dst] == CTRL_EMPTY {
                    self.growth_left = self.growth_left.saturating_sub(1);
                }
                self.set_ctrl(dst, h2);
                self.slots[dst] = (hash, value);
                self.len += 1;
                return (value, true);
            }
            stride += GROUP_WIDTH;
            pos = (pos + stride) & self.mask;
        }
    }

    pub fn remove<F>(&mut self, hash: u64, mut eq: F) -> Option<u32>
    where
        F: FnMut(u32) -> bool,
    {
        let h2 = tag_h2(hash);
        let mut pos = (hash as usize) & self.mask;
        let mut stride = 0usize;
        loop {
            let g = self.group(pos);
            let mut m = match_tag(g, h2);
            while m != 0 {
                let bit = m.trailing_zeros() as usize;
                let idx = (pos + (bit >> 3)) & self.mask;
                let (sh, val) = self.slots[idx];
                if sh == hash && eq(val) {
                    self.set_ctrl(idx, CTRL_TOMBSTONE);
                    self.len -= 1;
                    return Some(val);
                }
                m &= m - 1;
            }
            if match_empty(g) != 0 {
                return None;
            }
            stride += GROUP_WIDTH;
            pos = (pos + stride) & self.mask;
        }
    }

    fn rehash(&mut self) {
        let old = self.slots.len();
        let next_cap = if self.len * 2 < old { old } else { old * 2 };
        let mut next = Self::with_buckets(next_cap);
        for i in 0..old {
            if self.ctrl[i] & 0x80 == 0 {
                let (h, v) = self.slots[i];
                let h2 = tag_h2(h);
                let mut pos = (h as usize) & next.mask;
                let mut stride = 0usize;
                loop {
                    let g = next.group(pos);
                    let empty = match_empty(g);
                    if empty != 0 {
                        let bit = empty.trailing_zeros() as usize;
                        let dst = (pos + (bit >> 3)) & next.mask;
                        next.set_ctrl(dst, h2);
                        next.slots[dst] = (h, v);
                        next.len += 1;
                        next.growth_left = next.growth_left.saturating_sub(1);
                        break;
                    }
                    stride += GROUP_WIDTH;
                    pos = (pos + stride) & next.mask;
                }
            }
        }
        *self = next;
    }
}

/// Independent checker-side slab arena indexing [`WireExpr`] values by their
/// canonical reading digest (`crate::reading::expr_digest`) for O(1) dedup
/// and flat-slab teardown.
#[derive(Debug, Default)]
pub struct WireExprArena {
    entries: Vec<([u8; 32], WireExpr)>,
    index: CheckerSwarTable,
    hits: u64,
    misses: u64,
}

impl WireExprArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern(&mut self, expr: WireExpr) -> u32 {
        let digest = expr_digest(&expr).0;
        let hash = u64::from_le_bytes(digest[..8].try_into().expect("32-byte digest"));
        let candidate = self.entries.len() as u32;
        let entries_ref = &self.entries;
        let (idx, inserted) = self
            .index
            .get_or_insert(hash, candidate, |i| entries_ref[i as usize].0 == digest);
        if inserted {
            self.entries.push((digest, expr));
            self.misses += 1;
        } else {
            self.hits += 1;
        }
        idx
    }

    pub fn get(&self, id: u32) -> &WireExpr {
        &self.entries[id as usize].1
    }

    pub fn stats(&self) -> (u64, u64) {
        (self.hits, self.misses)
    }
}

// ---------------------------------------------------------------------------
// Checker-Owned Conversion Witness Decoder & Linear Verifier (FL-INV-06)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WitnessSide {
    Left,
    Right,
    Both,
}

impl WitnessSide {
    fn decode(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Left),
            1 => Some(Self::Right),
            2 => Some(Self::Both),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecodedWitnessStep {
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWitness {
    pub version: u16,
    pub truncated: bool,
    pub declaration: String,
    pub steps: Vec<DecodedWitnessStep>,
}

/// Typed reason explaining why a conversion witness was rejected and full
/// independent `fln-checker` recomputation was invoked instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitnessFallbackReason {
    Disabled,
    OversizedPayload {
        observed: usize,
        limit: usize,
    },
    BadMagic,
    UnsupportedVersion {
        seen: u16,
    },
    CorruptedDigest,
    MalformedWire(&'static str),
    WitnessTruncatedByProducer,
    StepBudgetExceeded {
        observed: usize,
        limit: usize,
    },
    WitnessCycleDetected {
        step_index: usize,
    },
    StepVerificationFailed {
        step_index: usize,
        detail: &'static str,
    },
    TerminalEqualityNotEstablished,
}

/// Complete verification result + honest telemetry counters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessReplayReport {
    pub outcome: DefEqOutcome,
    pub verified_by_witness: bool,
    pub steps_replayed: usize,
    pub fallback_count: u64,
    pub fallback_reason: Option<WitnessFallbackReason>,
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

struct SliceCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> SliceCursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_u8(&mut self) -> Result<u8, WitnessFallbackReason> {
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(WitnessFallbackReason::MalformedWire(
                "unexpected eof reading u8",
            ));
        };
        self.pos += 1;
        Ok(b)
    }

    fn read_u16(&mut self) -> Result<u16, WitnessFallbackReason> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 2) else {
            return Err(WitnessFallbackReason::MalformedWire(
                "unexpected eof reading u16",
            ));
        };
        self.pos += 2;
        Ok(u16::from_le_bytes([slice[0], slice[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, WitnessFallbackReason> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err(WitnessFallbackReason::MalformedWire(
                "unexpected eof reading u32",
            ));
        };
        self.pos += 4;
        Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    fn read_string(&mut self) -> Result<String, WitnessFallbackReason> {
        let len = self.read_u32()? as usize;
        let Some(slice) = self.bytes.get(self.pos..self.pos + len) else {
            return Err(WitnessFallbackReason::MalformedWire(
                "unexpected eof reading string payload",
            ));
        };
        self.pos += len;
        let text = std::str::from_utf8(slice)
            .map_err(|_| WitnessFallbackReason::MalformedWire("invalid utf-8 in witness string"))?;
        Ok(text.to_owned())
    }
}

/// Checker-owned independent wire decoder for conversion-witness streams.
/// Refuses unknown versions, bad digests, trailing bytes, and oversized payloads.
pub fn decode_witness_bytes(bytes: &[u8]) -> Result<DecodedWitness, WitnessFallbackReason> {
    if bytes.len() > MAX_WITNESS_BYTES {
        return Err(WitnessFallbackReason::OversizedPayload {
            observed: bytes.len(),
            limit: MAX_WITNESS_BYTES,
        });
    }
    if bytes.len() < 8 + 2 + 1 + 4 + 4 + 8 {
        return Err(WitnessFallbackReason::MalformedWire(
            "witness payload truncated",
        ));
    }
    if bytes[..8] != WITNESS_MAGIC {
        return Err(WitnessFallbackReason::BadMagic);
    }
    let payload_end = bytes.len() - 8;
    let claimed_digest =
        u64::from_le_bytes(bytes[payload_end..].try_into().expect("8-byte digest tail"));
    let actual_digest = fnv1a_64(&bytes[..payload_end]);
    if claimed_digest != actual_digest {
        return Err(WitnessFallbackReason::CorruptedDigest);
    }

    let mut cur = SliceCursor::new(&bytes[8..payload_end]);
    let version = cur.read_u16()?;
    if version != WITNESS_VERSION {
        return Err(WitnessFallbackReason::UnsupportedVersion { seen: version });
    }
    let truncated_byte = cur.read_u8()?;
    let truncated = match truncated_byte {
        0 => false,
        1 => true,
        _ => {
            return Err(WitnessFallbackReason::MalformedWire(
                "invalid truncated flag",
            ));
        }
    };
    let declaration = cur.read_string()?;
    let step_count = cur.read_u32()? as usize;
    if step_count > MAX_WITNESS_STEPS {
        return Err(WitnessFallbackReason::StepBudgetExceeded {
            observed: step_count,
            limit: MAX_WITNESS_STEPS,
        });
    }
    let mut steps = Vec::with_capacity(step_count.min(1024));
    for _ in 0..step_count {
        let tag = cur.read_u8()?;
        let side_byte = cur.read_u8()?;
        let side = WitnessSide::decode(side_byte)
            .ok_or(WitnessFallbackReason::MalformedWire("invalid witness side"))?;
        let step = match tag {
            0 => DecodedWitnessStep::Delta {
                side,
                constant: cur.read_string()?,
            },
            1 => DecodedWitnessStep::Beta { side },
            2 => DecodedWitnessStep::Zeta { side },
            3 => DecodedWitnessStep::Iota {
                side,
                recursor: cur.read_string()?,
            },
            4 => DecodedWitnessStep::Quot { side },
            5 => DecodedWitnessStep::NatLit {
                side,
                result_dec: cur.read_string()?,
            },
            6 => DecodedWitnessStep::StringLit { side },
            7 => DecodedWitnessStep::ProofIrrel { proof_side: side },
            8 => {
                let struct_name = cur.read_string()?;
                let field_count = cur.read_u32()?;
                DecodedWitnessStep::StructEta {
                    side,
                    struct_name,
                    field_count,
                }
            }
            9 => DecodedWitnessStep::FunEta { side },
            _ => {
                return Err(WitnessFallbackReason::MalformedWire(
                    "unknown conversion step opcode",
                ));
            }
        };
        steps.push(step);
    }
    if cur.pos != cur.bytes.len() {
        return Err(WitnessFallbackReason::MalformedWire(
            "trailing unparsed bytes before digest",
        ));
    }
    Ok(DecodedWitness {
        version,
        truncated,
        declaration,
        steps,
    })
}

fn wire_name_matches_dotted(name: &WireName, dotted: &str) -> bool {
    if dotted.is_empty() {
        return name.is_anonymous();
    }
    let mut rendered = String::new();
    for (idx, part) in name.parts().iter().enumerate() {
        if idx > 0 {
            rendered.push('.');
        }
        match part {
            NamePart::Text(t) => rendered.push_str(t),
            NamePart::Numeric { value, .. } => rendered.push_str(&value.to_string()),
        }
    }
    rendered == dotted
}

fn head_constant_name(expr: &WireExpr) -> Option<&WireName> {
    let mut cur = expr.root();
    for _ in 0..expr.nodes().len() {
        match &expr.nodes()[cur.index()] {
            ExprNode::Apply { function, .. } => cur = *function,
            ExprNode::Metadata { expression, .. } => cur = *expression,
            ExprNode::Constant { name, .. } => return Some(name),
            _ => return None,
        }
    }
    None
}

fn nat_limbs_to_decimal(limbs: &[u64]) -> String {
    if limbs.is_empty() {
        return "0".to_owned();
    }
    if limbs.len() == 1 {
        return limbs[0].to_string();
    }
    // Simple base-10 conversion over checker-owned limbs (base 10^9 chunking).
    let mut work = limbs.to_vec();
    let mut chunks: Vec<u32> = Vec::new();
    while !work.is_empty() {
        let mut rem: u128 = 0;
        for limb in work.iter_mut().rev() {
            let cur = (rem << 64) | u128::from(*limb);
            *limb = (cur / 1_000_000_000u128) as u64;
            rem = cur % 1_000_000_000u128;
        }
        while work.last() == Some(&0) {
            work.pop();
        }
        chunks.push(rem as u32);
    }
    let mut out = String::new();
    if let Some(&top) = chunks.last() {
        out.push_str(&top.to_string());
        for &c in chunks[..chunks.len() - 1].iter().rev() {
            out.push_str(&format!("{c:09}"));
        }
    }
    out
}

fn nat_literal_decimal(expr: &WireExpr) -> Option<String> {
    match &expr.nodes()[expr.root().index()] {
        ExprNode::NatLiteral { limbs_le } => Some(nat_limbs_to_decimal(limbs_le)),
        _ => None,
    }
}

fn apply_verified_delta(
    term: &WireExpr,
    expected_const: &str,
    context: &WhnfContext,
    budget: &DefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, &'static str> {
    let Some(head) = head_constant_name(term) else {
        return Err("delta witness names constant but head is not a constant");
    };
    if !wire_name_matches_dotted(head, expected_const) {
        return Err("delta witness constant does not match actual head constant");
    }
    let (outcome, unfolded) = whnf_delta_step_of_with(
        WhnfInput::from_term(term),
        term.root(),
        context,
        budget.whnf,
        cancelled,
    );
    if !unfolded {
        return Err("delta witness claimed unfold that checker refused or could not perform");
    }
    match outcome {
        WhnfOutcome::Complete(res) => Ok(res.term),
        _ => Err("delta witness unfold did not complete cleanly"),
    }
}

fn apply_verified_core_step(
    term: &WireExpr,
    context: &WhnfContext,
    budget: &DefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, &'static str> {
    match whnf_core_step_of_with(
        WhnfInput::from_term(term),
        term.root(),
        context,
        budget.whnf,
        cancelled,
    ) {
        WhnfCoreOutcome::Complete { result, .. } => Ok(result.term),
        WhnfCoreOutcome::Unchanged { .. } => {
            Err("core reduction witness step produced no reduction")
        }
        _ => Err("core reduction witness step did not complete cleanly"),
    }
}

fn apply_verified_nat_step(
    term: &WireExpr,
    companion: &WireExpr,
    expected_dec: &str,
    context: &WhnfContext,
    budget: &DefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, &'static str> {
    match reduce_nat_with(term, companion, context, budget.nat, cancelled) {
        NatReductionOutcome::Reduced(result) => {
            let actual = nat_literal_decimal(&result.term)
                .ok_or("nat reduction witness did not produce a nat literal")?;
            if actual != expected_dec {
                return Err("nat reduction witness claimed wrong arithmetic result");
            }
            Ok(result.term)
        }
        _ => Err("nat reduction witness failed independent arithmetic check"),
    }
}

fn apply_verified_string_step(
    term: &WireExpr,
    budget: &DefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, &'static str> {
    let Some(ExprNode::StringLiteral(value)) = term.node(term.root()) else {
        return Err("string literal witness requires a string literal");
    };
    match expand_string_literal_with(value, budget.string, cancelled) {
        StringExpansionOutcome::Expanded(result) => Ok(result.term),
        _ => Err("string literal witness step did not expand a string literal"),
    }
}

fn try_replay_witness(
    left: &WireExpr,
    right: &WireExpr,
    witness_bytes: &[u8],
    context: &WhnfContext,
    budget: &DefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(DefEqOutcome, usize), WitnessFallbackReason> {
    let decoded = decode_witness_bytes(witness_bytes)?;
    if decoded.truncated {
        return Err(WitnessFallbackReason::WitnessTruncatedByProducer);
    }

    let mut cur_left = left.clone();
    let mut cur_right = right.clone();
    let mut seen_states: HashSet<([u8; 32], [u8; 32])> = HashSet::new();
    seen_states.insert((expr_digest(&cur_left).0, expr_digest(&cur_right).0));

    let mut replayed = 0usize;
    for (step_index, step) in decoded.steps.iter().enumerate() {
        match step {
            DecodedWitnessStep::Delta { side, constant } => {
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    cur_left =
                        apply_verified_delta(&cur_left, constant, context, budget, cancelled)
                            .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                                step_index,
                                detail,
                            })?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    cur_right =
                        apply_verified_delta(&cur_right, constant, context, budget, cancelled)
                            .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                                step_index,
                                detail,
                            })?;
                }
            }
            DecodedWitnessStep::Beta { side } | DecodedWitnessStep::Zeta { side } => {
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    cur_left = apply_verified_core_step(&cur_left, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    cur_right = apply_verified_core_step(&cur_right, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
            }
            DecodedWitnessStep::Iota { side, recursor } => {
                let check_head = |t: &WireExpr| -> Result<(), &'static str> {
                    let h = head_constant_name(t)
                        .ok_or("iota witness head is not a recursor constant")?;
                    if !wire_name_matches_dotted(h, recursor) {
                        return Err("iota witness recursor name does not match head");
                    }
                    Ok(())
                };
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    check_head(&cur_left).map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                    cur_left = apply_verified_core_step(&cur_left, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    check_head(&cur_right).map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                    cur_right = apply_verified_core_step(&cur_right, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
            }
            DecodedWitnessStep::Quot { side } => {
                let check_quot = |t: &WireExpr| -> Result<(), &'static str> {
                    let h = head_constant_name(t).ok_or("quot witness head is not Quot.lift")?;
                    if !wire_name_matches_dotted(h, "Quot.lift") {
                        return Err("forged Quot.lift witness on non-Quot.lift head");
                    }
                    Ok(())
                };
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    check_quot(&cur_left).map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                    cur_left = apply_verified_core_step(&cur_left, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    check_quot(&cur_right).map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                    cur_right = apply_verified_core_step(&cur_right, context, budget, cancelled)
                        .map_err(|detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        })?;
                }
            }
            DecodedWitnessStep::NatLit { side, result_dec } => {
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    cur_left = apply_verified_nat_step(
                        &cur_left, &cur_right, result_dec, context, budget, cancelled,
                    )
                    .map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    cur_right = apply_verified_nat_step(
                        &cur_right, &cur_left, result_dec, context, budget, cancelled,
                    )
                    .map_err(|detail| {
                        WitnessFallbackReason::StepVerificationFailed { step_index, detail }
                    })?;
                }
            }
            DecodedWitnessStep::StringLit { side } => {
                if matches!(side, WitnessSide::Left | WitnessSide::Both) {
                    cur_left = apply_verified_string_step(&cur_left, budget, cancelled).map_err(
                        |detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        },
                    )?;
                }
                if matches!(side, WitnessSide::Right | WitnessSide::Both) {
                    cur_right = apply_verified_string_step(&cur_right, budget, cancelled).map_err(
                        |detail| WitnessFallbackReason::StepVerificationFailed {
                            step_index,
                            detail,
                        },
                    )?;
                }
            }
            // ProofIrrel, StructEta, and FunEta require type-driven verification;
            // an untrusted hint NEVER bypasses type checking and unconditionally
            // triggers fallback to full independent checker verification!
            DecodedWitnessStep::ProofIrrel { .. } => {
                return Err(WitnessFallbackReason::StepVerificationFailed {
                    step_index,
                    detail: "proof-irrelevance hint requires independent type-checked fallback",
                });
            }
            DecodedWitnessStep::StructEta { .. } => {
                return Err(WitnessFallbackReason::StepVerificationFailed {
                    step_index,
                    detail: "struct-eta hint requires independent structure-field verification",
                });
            }
            DecodedWitnessStep::FunEta { .. } => {
                return Err(WitnessFallbackReason::StepVerificationFailed {
                    step_index,
                    detail: "fun-eta hint requires independent lambda-eta verification",
                });
            }
        }

        replayed += 1;
        let state = (expr_digest(&cur_left).0, expr_digest(&cur_right).0);
        if !seen_states.insert(state) {
            return Err(WitnessFallbackReason::WitnessCycleDetected { step_index });
        }
    }

    // Terminal independent structural/universe check after linear witness replay.
    match quick_def_eq_with(&cur_left, &cur_right, budget.quick, cancelled) {
        QuickDefEqOutcome::Equal(res) => Ok((
            DefEqOutcome::Equal(crate::defeq::DefEqProgress {
                quick_comparisons: res.comparisons,
                ..Default::default()
            }),
            replayed,
        )),
        _ => Err(WitnessFallbackReason::TerminalEqualityNotEstablished),
    }
}

/// Verify definitional equality with optional Hindsight conversion-witness
/// acceleration and **unconditional fallback** to full independent
/// [`def_eq_with`] on any invalid, incomplete, version-mismatched, or
/// disabled witness (FL-INV-06).
pub fn verify_conversion_witness_with_fallback(
    left: &WireExpr,
    right: &WireExpr,
    witness_bytes: Option<&[u8]>,
    context: &WhnfContext,
    budget: DefEqBudget,
    mut cancelled: impl FnMut() -> bool,
) -> WitnessReplayReport {
    let Some(bytes) = witness_bytes else {
        let outcome = def_eq_with(left, right, context, budget, cancelled);
        return WitnessReplayReport {
            outcome,
            verified_by_witness: false,
            steps_replayed: 0,
            fallback_count: 0,
            fallback_reason: Some(WitnessFallbackReason::Disabled),
        };
    };

    match try_replay_witness(left, right, bytes, context, &budget, &mut cancelled) {
        Ok((outcome, steps_replayed)) => WitnessReplayReport {
            outcome,
            verified_by_witness: true,
            steps_replayed,
            fallback_count: 0,
            fallback_reason: None,
        },
        Err(reason) => {
            let outcome = def_eq_with(left, right, context, budget, cancelled);
            WitnessReplayReport {
                outcome,
                verified_by_witness: false,
                steps_replayed: 0,
                fallback_count: 1,
                fallback_reason: Some(reason),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// AMAC K-Way Interleaved Batch Scheduler (Deterministic across K = 1, 8, 16)
// ---------------------------------------------------------------------------

/// One conversion job in an AMAC batch.
pub struct AmacDefEqJob<'a> {
    pub left: &'a WireExpr,
    pub right: &'a WireExpr,
    pub witness_bytes: Option<&'a [u8]>,
}

/// Execute a batch of conversion checks with `k`-way Asynchronous Memory Access
/// Chaining (AMAC) stage interleaving (`Decode -> Replay -> Fallback`),
/// guaranteeing **100% deterministic, bit-identical outcomes** across any `k >= 1`
/// (e.g., `K = 1, 8, 16`).
pub fn check_defeq_batch_amac(
    jobs: &[AmacDefEqJob<'_>],
    context: &WhnfContext,
    budget: DefEqBudget,
    k_way: usize,
) -> Vec<WitnessReplayReport> {
    enum Stage<'a> {
        Pending(usize),
        Decoded {
            job_idx: usize,
            bytes: Option<&'a [u8]>,
            pre_reason: Option<WitnessFallbackReason>,
        },
        NeedsFallback {
            job_idx: usize,
            reason: WitnessFallbackReason,
            counted_fallback: bool,
        },
    }

    let k = k_way.max(1);
    let mut results: Vec<Option<WitnessReplayReport>> = vec![None; jobs.len()];
    let mut next_job = 0usize;
    let mut active: Vec<Stage<'_>> = Vec::with_capacity(k);

    while next_job < jobs.len() || !active.is_empty() {
        while active.len() < k && next_job < jobs.len() {
            active.push(Stage::Pending(next_job));
            next_job += 1;
        }
        let mut next_active = Vec::with_capacity(active.len());
        for stage in active.drain(..) {
            match stage {
                Stage::Pending(job_idx) => {
                    let job = &jobs[job_idx];
                    match job.witness_bytes {
                        None => next_active.push(Stage::NeedsFallback {
                            job_idx,
                            reason: WitnessFallbackReason::Disabled,
                            counted_fallback: false,
                        }),
                        Some(bytes) => {
                            let pre_reason = decode_witness_bytes(bytes).err();
                            next_active.push(Stage::Decoded {
                                job_idx,
                                bytes: Some(bytes),
                                pre_reason,
                            });
                        }
                    }
                }
                Stage::Decoded {
                    job_idx,
                    bytes,
                    pre_reason,
                } => {
                    if let Some(reason) = pre_reason {
                        next_active.push(Stage::NeedsFallback {
                            job_idx,
                            reason,
                            counted_fallback: true,
                        });
                    } else {
                        let job = &jobs[job_idx];
                        let mut never_cancel = || false;
                        match try_replay_witness(
                            job.left,
                            job.right,
                            bytes.expect("bytes present"),
                            context,
                            &budget,
                            &mut never_cancel,
                        ) {
                            Ok((outcome, steps_replayed)) => {
                                results[job_idx] = Some(WitnessReplayReport {
                                    outcome,
                                    verified_by_witness: true,
                                    steps_replayed,
                                    fallback_count: 0,
                                    fallback_reason: None,
                                });
                            }
                            Err(reason) => {
                                next_active.push(Stage::NeedsFallback {
                                    job_idx,
                                    reason,
                                    counted_fallback: true,
                                });
                            }
                        }
                    }
                }
                Stage::NeedsFallback {
                    job_idx,
                    reason,
                    counted_fallback,
                } => {
                    let job = &jobs[job_idx];
                    let outcome = def_eq_with(job.left, job.right, context, budget, || false);
                    results[job_idx] = Some(WitnessReplayReport {
                        outcome,
                        verified_by_witness: false,
                        steps_replayed: 0,
                        fallback_count: u64::from(counted_fallback),
                        fallback_reason: Some(reason),
                    });
                }
            }
        }
        active = next_active;
    }

    results
        .into_iter()
        .map(|slot| slot.expect("every AMAC slot produced a report"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::environment::{
        ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantSafety, DefinitionBody,
        DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
    };
    use crate::wire::{ExprId, LevelId, LevelNode, SmallLimbs};

    fn wname(dotted: &str) -> WireName {
        if dotted.is_empty() {
            return WireName::default();
        }
        WireName::from_parts(
            dotted
                .split('.')
                .map(|p| NamePart::Text(p.to_owned()))
                .collect(),
        )
    }

    fn const_expr(name: &str) -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: wname(name),
                levels: Default::default(),
            }],
            vec![],
            ExprId::ZERO,
        )
    }

    fn nat_expr(v: u64) -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: SmallLimbs::from_u64(v),
            }],
            vec![],
            ExprId::ZERO,
        )
    }

    fn nat_add_expr(a: u64, b: u64) -> WireExpr {
        // Nat.add a b = App(App(Const(Nat.add), a), b)
        let nodes = vec![
            ExprNode::Constant {
                name: wname("Nat.add"),
                levels: Default::default(),
            },
            ExprNode::NatLiteral {
                limbs_le: SmallLimbs::from_u64(a),
            },
            ExprNode::Apply {
                function: ExprId::ZERO,
                argument: ExprId::from_index(1).unwrap(),
            },
            ExprNode::NatLiteral {
                limbs_le: SmallLimbs::from_u64(b),
            },
            ExprNode::Apply {
                function: ExprId::from_index(2).unwrap(),
                argument: ExprId::from_index(3).unwrap(),
            },
        ];
        WireExpr::from_parts(nodes, vec![], ExprId::from_index(4).unwrap())
    }

    fn sort0_expr() -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        )
    }

    fn encode_test_witness(
        version: u16,
        truncated: bool,
        decl: &str,
        steps: &[(u8, u8, &[u8])],
    ) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&WITNESS_MAGIC);
        out.extend_from_slice(&version.to_le_bytes());
        out.push(u8::from(truncated));
        out.extend_from_slice(&(decl.len() as u32).to_le_bytes());
        out.extend_from_slice(decl.as_bytes());
        out.extend_from_slice(&(steps.len() as u32).to_le_bytes());
        for (tag, side, extra) in steps {
            out.push(*tag);
            out.push(*side);
            out.extend_from_slice(extra);
        }
        let d = fnv1a_64(&out);
        out.extend_from_slice(&d.to_le_bytes());
        out
    }

    fn enc_str(s: &str) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&(s.len() as u32).to_le_bytes());
        v.extend_from_slice(s.as_bytes());
        v
    }

    fn sample_context() -> WhnfContext {
        let def_c = ConstantEntry::new(
            wname("Foo.c"),
            ConstantDeclaration::definition(
                vec![],
                sort0_expr(),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    nat_expr(42),
                    ReducibilityHint::Regular(1),
                    DefinitionSafety::Safe,
                    vec![wname("Foo.c")],
                ),
            ),
        );
        let def_d = ConstantEntry::new(
            wname("Foo.d"),
            ConstantDeclaration::definition(
                vec![],
                sort0_expr(),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    const_expr("Foo.c"),
                    ReducibilityHint::Regular(2),
                    DefinitionSafety::Safe,
                    vec![wname("Foo.d")],
                ),
            ),
        );
        let EnvironmentOutcome::Complete {
            environment: env, ..
        } = ConstantEnvironment::build(vec![def_c, def_d], EnvironmentBudget::unlimited())
        else {
            panic!("expected valid checker ConstantEnvironment");
        };
        WhnfContext::new(vec![], vec![], env)
    }

    #[test]
    fn valid_delta_and_natlit_witnesses_verify_linearly_with_zero_fallbacks() {
        let ctx = sample_context();
        let left = const_expr("Foo.d");
        let right = nat_expr(42);
        let steps = [(0u8, 0u8, enc_str("Foo.d")), (0u8, 0u8, enc_str("Foo.c"))];
        let step_refs: Vec<(u8, u8, &[u8])> = steps
            .iter()
            .map(|(t, s, e)| (*t, *s, e.as_slice()))
            .collect();
        let bytes = encode_test_witness(1, false, "Foo.eq_42", &step_refs);

        let report = verify_conversion_witness_with_fallback(
            &left,
            &right,
            Some(&bytes),
            &ctx,
            DefEqBudget::unlimited(),
            || false,
        );
        assert!(report.verified_by_witness);
        assert_eq!(report.steps_replayed, 2);
        assert_eq!(report.fallback_count, 0);
        assert!(matches!(report.outcome, DefEqOutcome::Equal(_)));

        // NatLit witness: Nat.add 19 23 == 42
        let add_expr = nat_add_expr(19, 23);
        let nat_extra = enc_str("42");
        let nat_bytes = encode_test_witness(1, false, "Nat.add_19_23", &[(5, 0, &nat_extra)]);
        let nat_report = verify_conversion_witness_with_fallback(
            &add_expr,
            &right,
            Some(&nat_bytes),
            &ctx,
            DefEqBudget::unlimited(),
            || false,
        );
        assert!(nat_report.verified_by_witness);
        assert_eq!(nat_report.steps_replayed, 1);
        assert_eq!(nat_report.fallback_count, 0);
        assert!(matches!(nat_report.outcome, DefEqOutcome::Equal(_)));
    }

    #[test]
    fn literal_witnesses_check_the_selected_side_and_fallback_on_a_non_string() {
        let context = sample_context();
        let budget = DefEqBudget::unlimited();
        let check = |left: &WireExpr, right: &WireExpr, tag, side, payload: &[u8]| {
            let bytes = encode_test_witness(1, false, "literal", &[(tag, side, payload)]);
            verify_conversion_witness_with_fallback(
                left,
                right,
                Some(&bytes),
                &context,
                budget,
                || false,
            )
        };
        let sum = nat_add_expr(19, 23);
        let number = nat_expr(42);
        let right = check(&number, &sum, 5, 1, &enc_str("42"));
        assert!(right.verified_by_witness);
        assert!(matches!(right.outcome, DefEqOutcome::Equal(_)));

        let value = "λ🌍";
        let literal = WireExpr::from_parts(
            vec![ExprNode::StringLiteral(value.into())],
            vec![],
            ExprId::ZERO,
        );
        let StringExpansionOutcome::Expanded(expanded) =
            crate::string_reduce::expand_string_literal(value, budget.string)
        else {
            panic!("expected an expanded Unicode literal");
        };
        for (left, right, side) in [(&literal, &expanded.term, 0), (&expanded.term, &literal, 1)] {
            let report = check(left, right, 6, side, &[]);
            assert!(report.verified_by_witness);
            assert_eq!(report.steps_replayed, 1);
            assert!(matches!(report.outcome, DefEqOutcome::Equal(_)));
        }
        let wrong = check(&number, &sum, 6, 0, &[]);
        assert!(!wrong.verified_by_witness);
        assert_eq!(wrong.fallback_count, 1);
        assert!(matches!(
            wrong.fallback_reason,
            Some(WitnessFallbackReason::StepVerificationFailed { step_index: 0, .. })
        ));
        assert_eq!(
            wrong.outcome,
            def_eq_with(&number, &sum, &context, budget, || false)
        );
    }

    #[test]
    fn adversarial_witness_mutation_suite_all_8_attacks_preserve_soundness() {
        let ctx = sample_context();
        let eq_left = const_expr("Foo.d");
        let eq_right = nat_expr(42);
        let bad_right = nat_expr(99);

        // 1. Truncated witness bytes
        let valid_extra = enc_str("Foo.d");
        let mut attack_1 = encode_test_witness(1, false, "t1", &[(0, 0, &valid_extra)]);
        attack_1.truncate(12);

        // 2. Unknown schema version (v99)
        let attack_2 = encode_test_witness(99, false, "t2", &[(0, 0, &valid_extra)]);

        // 3. Skipped delta step (only unfolds Foo.d -> Foo.c, omits Foo.c -> 42)
        let attack_3 = encode_test_witness(1, false, "t3", &[(0, 0, &valid_extra)]);

        // 4. Swapped proof-irrelevance side claim
        let attack_4 = encode_test_witness(1, false, "t4", &[(7, 1, &[])]);

        // 5. Bogus NatLit reduction claim (claims Nat.add 19 23 == 99!)
        let bogus_99 = enc_str("99");
        let attack_5 = encode_test_witness(1, false, "t5", &[(5, 0, &bogus_99)]);

        // 6. Forged Quot.lift step on a non-Quot.lift head
        let attack_6 = encode_test_witness(1, false, "t6", &[(4, 0, &[])]);

        // 7. Wrong StructEta field count claim
        let mut struct_extra = enc_str("Prod");
        struct_extra.extend_from_slice(&7u32.to_le_bytes());
        let attack_7 = encode_test_witness(1, false, "t7", &[(8, 0, &struct_extra)]);

        // 8. Cycle in witness steps (producer-marked cycle via duplicate delta / repeated state)
        let attack_8 = encode_test_witness(
            1,
            false,
            "t8",
            &[(0, 0, &valid_extra), (0, 0, &valid_extra)],
        );

        let attacks: [(&str, Vec<u8>); 8] = [
            ("truncated_witness", attack_1),
            ("unknown_schema_version", attack_2),
            ("skipped_delta_step", attack_3),
            ("swapped_proof_irrelevance", attack_4),
            ("bogus_nat_lit", attack_5),
            ("forged_quot_lift", attack_6),
            ("wrong_struct_eta_field", attack_7),
            ("cycle_in_witness", attack_8),
        ];

        for (label, bytes) in &attacks {
            // Valid pair: witness MUST fail cleanly, increment fallback_count == 1,
            // and full independent recomputation MUST still yield Equal!
            let ok_rep = verify_conversion_witness_with_fallback(
                &eq_left,
                &eq_right,
                Some(bytes),
                &ctx,
                DefEqBudget::unlimited(),
                || false,
            );
            assert!(
                !ok_rep.verified_by_witness && ok_rep.fallback_count == 1,
                "attack `{label}` must trigger fallback on valid pair"
            );
            assert!(
                matches!(ok_rep.outcome, DefEqOutcome::Equal(_)),
                "attack `{label}` must recover Equal via independent fallback"
            );

            // Invalid pair (42 vs 99): witness MUST NEVER manufacture Equal!
            let bad_rep = verify_conversion_witness_with_fallback(
                &eq_left,
                &bad_right,
                Some(bytes),
                &ctx,
                DefEqBudget::unlimited(),
                || false,
            );
            assert!(
                !bad_rep.verified_by_witness && bad_rep.fallback_count == 1,
                "attack `{label}` must trigger fallback on unsound pair"
            );
            assert!(
                matches!(bad_rep.outcome, DefEqOutcome::NotEqual { .. }),
                "FL-INV-06 VIOLATION: attack `{label}` failed to reject unequal pair!"
            );
        }

        // Also test bogus NatLit directly on Nat.add 19 23 vs 99!
        let add_19_23 = nat_add_expr(19, 23);
        let bogus_nat_rep = verify_conversion_witness_with_fallback(
            &add_19_23,
            &bad_right,
            Some(&attacks[4].1),
            &ctx,
            DefEqBudget::unlimited(),
            || false,
        );
        assert_eq!(bogus_nat_rep.fallback_count, 1);
        assert!(matches!(
            bogus_nat_rep.outcome,
            DefEqOutcome::NotEqual { .. }
        ));
    }

    #[test]
    fn amac_batch_k1_k8_k16_is_100_percent_deterministic() {
        let ctx = sample_context();
        let d = const_expr("Foo.d");
        let n42 = nat_expr(42);
        let n99 = nat_expr(99);
        let add = nat_add_expr(19, 23);

        let e_d = enc_str("Foo.d");
        let e_c = enc_str("Foo.c");
        let w_valid_delta = encode_test_witness(1, false, "d", &[(0, 0, &e_d), (0, 0, &e_c)]);
        let e_42 = enc_str("42");
        let w_valid_nat = encode_test_witness(1, false, "n", &[(5, 0, &e_42)]);
        let w_bad_ver = encode_test_witness(7, false, "bad", &[(0, 0, &e_d)]);

        let mut jobs = Vec::new();
        for idx in 0..48 {
            match idx % 4 {
                0 => jobs.push(AmacDefEqJob {
                    left: &d,
                    right: &n42,
                    witness_bytes: Some(&w_valid_delta),
                }),
                1 => jobs.push(AmacDefEqJob {
                    left: &add,
                    right: &n42,
                    witness_bytes: Some(&w_valid_nat),
                }),
                2 => jobs.push(AmacDefEqJob {
                    left: &d,
                    right: &n99,
                    witness_bytes: Some(&w_bad_ver),
                }),
                _ => jobs.push(AmacDefEqJob {
                    left: &d,
                    right: &n42,
                    witness_bytes: None,
                }),
            }
        }

        let r1 = check_defeq_batch_amac(&jobs, &ctx, DefEqBudget::unlimited(), 1);
        let r8 = check_defeq_batch_amac(&jobs, &ctx, DefEqBudget::unlimited(), 8);
        let r16 = check_defeq_batch_amac(&jobs, &ctx, DefEqBudget::unlimited(), 16);
        assert_eq!(r1, r8, "AMAC K=8 diverged from K=1");
        assert_eq!(r1, r16, "AMAC K=16 diverged from K=1");
        assert_eq!(r1.len(), 48);
    }

    #[test]
    fn checker_swar_table_100k_stress_and_wire_arena_dedup() {
        let mut table = CheckerSwarTable::with_capacity(16);
        let mut live = std::collections::HashMap::new();
        let mut keys = Vec::new();
        for i in 0u32..100_000 {
            let h = (u64::from(i).wrapping_mul(0xbf58_476d_1ce4_e5b9)) ^ 0x94d0_49bb_1331_11eb;
            keys.push(h);
            let (got, ins) = table.get_or_insert(h, i, |idx| keys[idx as usize] == h);
            assert!(ins);
            assert_eq!(got, i);
            live.insert(i, h);
            assert!(table.load_factor() <= 0.875 + f64::EPSILON);
            if i % 4 == 3 {
                let v = i - 3;
                assert_eq!(table.remove(keys[v as usize], |idx| idx == v), Some(v));
                live.remove(&v);
            }
        }
        for (&idx, &h) in &live {
            assert_eq!(table.get(h, |c| c == idx), Some(idx));
        }

        let mut arena = WireExprArena::new();
        let id1 = arena.intern(nat_add_expr(19, 23));
        let id2 = arena.intern(nat_add_expr(19, 23));
        let id3 = arena.intern(nat_expr(42));
        assert_eq!(id1, id2);
        assert_ne!(id1, id3);
        assert_eq!(arena.stats(), (1, 2));
    }
}
