//! Independent checker-owned TSLP wire decoder and direct grammar-space
//! memoized verifier (Breakthrough T1; beads `gtxv.53` & `gtxv.54`).
//!
//! # Independence Boundary (`FLN-STRUCT-037` & `FLN-STRUCT-042`)
//!
//! - Zero imports from `fln-core` or `fln-olean`.
//! - Zero calls to any shared `fln-hash::canon` semantic deserializer.
//! - Decodes raw `FLNTSLP1` bytes directly into checker-owned structures,
//!   refuses cyclic production grammars and exponential `2^60` expansion bombs
//!   in `O(|G|)` time without allocating the expanded tree, verifies optional
//!   production type-memo tables (rejecting forged entries), and computes
//!   canonical reading-path digests modulo sharing.

#![forbid(unsafe_code)]

use crate::wire::{BinderStyle, NamePart, WireName};
use fln_hash::domain::{Digest, Domain, DomainHasher};

/// Canonical v1 TSLP wire header (`FLNTSLP1`).
pub const WIRE_TSLP_MAGIC_V1: &[u8; 8] = b"FLNTSLP1";

/// Explicit FL-INV-07 bounds enforced by the independent checker on TSLP inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireTslpBudget {
    pub max_names: usize,
    pub max_leaves: usize,
    pub max_rules: usize,
    pub max_roots: usize,
    pub max_expanded_nodes: usize,
    pub max_grammar_depth: usize,
}

impl Default for WireTslpBudget {
    fn default() -> Self {
        Self {
            max_names: 65_536,
            max_leaves: 131_072,
            max_rules: 65_536,
            max_roots: 65_536,
            max_expanded_nodes: 2_000_000,
            max_grammar_depth: 4_096,
        }
    }
}

/// Typed checker-owned TSLP rejection / FL-INV-07 inconclusive errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireTslpError {
    BadMagic,
    Truncated,
    TrailingBytes(usize),
    InvalidTag(u8),
    InvalidUtf8,
    InvalidSymbol(u32),
    BudgetExceeded {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
    CyclicProduction(u32),
    ExpansionBombRefused {
        limit: usize,
        observed: usize,
    },
    DepthExceeded {
        limit: usize,
        observed: usize,
    },
    ForgedTypeMemo {
        rule_id: u32,
        claimed: Digest,
        derived: Digest,
    },
}

/// Checker-owned grammar symbol referencing a leaf or non-terminal production.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WireTslpSym {
    Leaf(u32),
    Rule(u32),
}

/// Checker-owned universe level inside a TSLP leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireTslpLevel {
    Zero,
    Succ(Box<WireTslpLevel>),
    Max(Box<WireTslpLevel>, Box<WireTslpLevel>),
    IMax(Box<WireTslpLevel>, Box<WireTslpLevel>),
    Param(WireName),
    MVar(WireName),
}

/// Checker-owned TSLP binary constructor op.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireTslpOp {
    App,
    Lam(BinderStyle),
    ForallE(BinderStyle),
}

/// Checker-owned TSLP binary production rule `P_i -> op(lhs, rhs)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireTslpRule {
    pub op: WireTslpOp,
    pub binder_name: u32,
    pub lhs: WireTslpSym,
    pub rhs: WireTslpSym,
}

/// Checker-owned TSLP leaf expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireTslpLeaf {
    BVar(u32),
    Sort(WireTslpLevel),
    Const(WireName, Vec<WireTslpLevel>),
    LitNat(String),
    LitStr(String),
    Proj(WireName, u64, WireTslpSym),
    LetE {
        decl_name: WireName,
        non_dep: bool,
        type_: WireTslpSym,
        value: WireTslpSym,
        body: WireTslpSym,
    },
    OpaqueFVar(WireName),
    OpaqueMVar(WireName),
    OpaqueRaw(String),
}

/// Independent checker-owned TSLP grammar table decoded directly from bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireTslpTable {
    pub names: Vec<WireName>,
    pub leaves: Vec<WireTslpLeaf>,
    pub rules: Vec<WireTslpRule>,
    pub roots: Vec<WireTslpSym>,
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take_u8(&mut self) -> Result<u8, WireTslpError> {
        let &b = self.bytes.get(self.pos).ok_or(WireTslpError::Truncated)?;
        self.pos += 1;
        Ok(b)
    }

    fn take_slice(&mut self, len: usize) -> Result<&'a [u8], WireTslpError> {
        let end = self.pos.checked_add(len).ok_or(WireTslpError::Truncated)?;
        let s = self
            .bytes
            .get(self.pos..end)
            .ok_or(WireTslpError::Truncated)?;
        self.pos = end;
        Ok(s)
    }

    fn take_varu64(&mut self) -> Result<u64, WireTslpError> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            if shift >= 64 {
                return Err(WireTslpError::InvalidTag(0xff));
            }
            let b = self.take_u8()?;
            out |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }

    fn take_usize_bounded(
        &mut self,
        resource: &'static str,
        limit: usize,
    ) -> Result<usize, WireTslpError> {
        let v = self.take_varu64()?;
        let n = usize::try_from(v).map_err(|_| WireTslpError::BudgetExceeded {
            resource,
            limit,
            observed: usize::MAX,
        })?;
        if n > limit {
            return Err(WireTslpError::BudgetExceeded {
                resource,
                limit,
                observed: n,
            });
        }
        Ok(n)
    }

    fn take_sym(&mut self) -> Result<WireTslpSym, WireTslpError> {
        let enc = self.take_varu64()?;
        let id = u32::try_from(enc >> 1).map_err(|_| WireTslpError::InvalidSymbol(u32::MAX))?;
        if (enc & 1) == 0 {
            Ok(WireTslpSym::Leaf(id))
        } else {
            Ok(WireTslpSym::Rule(id))
        }
    }

    fn take_string(&mut self, max_len: usize) -> Result<String, WireTslpError> {
        let len = self.take_usize_bounded("string_len", max_len)?;
        let raw = self.take_slice(len)?;
        std::str::from_utf8(raw)
            .map(str::to_owned)
            .map_err(|_| WireTslpError::InvalidUtf8)
    }

    fn take_name(&mut self) -> Result<WireName, WireTslpError> {
        let count = self.take_usize_bounded("name_parts", 256)?;
        let mut parts = Vec::with_capacity(count);
        for _ in 0..count {
            let tag = self.take_u8()?;
            match tag {
                0 => {
                    let s = self.take_string(4096)?;
                    parts.push(NamePart::Text(s));
                }
                1 => {
                    let value = self.take_varu64()?;
                    parts.push(NamePart::Numeric {
                        value,
                        overflowed: false,
                    });
                }
                2 => {
                    let value = self.take_varu64()?;
                    parts.push(NamePart::Numeric {
                        value,
                        overflowed: true,
                    });
                }
                other => return Err(WireTslpError::InvalidTag(other)),
            }
        }
        Ok(WireName::from_parts(parts))
    }

    fn take_level(
        &mut self,
        depth: usize,
        max_depth: usize,
    ) -> Result<WireTslpLevel, WireTslpError> {
        if depth > max_depth {
            return Err(WireTslpError::DepthExceeded {
                limit: max_depth,
                observed: depth,
            });
        }
        let tag = self.take_u8()?;
        match tag {
            0 => Ok(WireTslpLevel::Zero),
            1 => Ok(WireTslpLevel::Succ(Box::new(
                self.take_level(depth + 1, max_depth)?,
            ))),
            2 => {
                let a = self.take_level(depth + 1, max_depth)?;
                let b = self.take_level(depth + 1, max_depth)?;
                Ok(WireTslpLevel::Max(Box::new(a), Box::new(b)))
            }
            3 => {
                let a = self.take_level(depth + 1, max_depth)?;
                let b = self.take_level(depth + 1, max_depth)?;
                Ok(WireTslpLevel::IMax(Box::new(a), Box::new(b)))
            }
            4 => Ok(WireTslpLevel::Param(self.take_name()?)),
            5 => Ok(WireTslpLevel::MVar(self.take_name()?)),
            other => Err(WireTslpError::InvalidTag(other)),
        }
    }
}

fn decode_binder_style(code: u8) -> Result<BinderStyle, WireTslpError> {
    match code {
        0 => Ok(BinderStyle::Default),
        1 => Ok(BinderStyle::Implicit),
        2 => Ok(BinderStyle::StrictImplicit),
        3 => Ok(BinderStyle::InstanceImplicit),
        other => Err(WireTslpError::InvalidTag(other)),
    }
}

fn hash_wire_name(h: &mut DomainHasher, name: &WireName) {
    crate::reading::name(h, name);
}

fn hash_wire_level(level: &WireTslpLevel) -> Digest {
    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(b"fln.checker-tslp-level/1\0");
    match level {
        WireTslpLevel::Zero => {
            h.update(&[0]);
        }
        WireTslpLevel::Succ(inner) => {
            h.update(&[1]);
            h.update(&hash_wire_level(inner).0);
        }
        WireTslpLevel::Max(a, b) => {
            h.update(&[2]);
            h.update(&hash_wire_level(a).0);
            h.update(&hash_wire_level(b).0);
        }
        WireTslpLevel::IMax(a, b) => {
            h.update(&[3]);
            h.update(&hash_wire_level(a).0);
            h.update(&hash_wire_level(b).0);
        }
        WireTslpLevel::Param(n) => {
            h.update(&[4]);
            hash_wire_name(&mut h, n);
        }
        WireTslpLevel::MVar(n) => {
            h.update(&[5]);
            hash_wire_name(&mut h, n);
        }
    }
    h.finalize()
}

impl WireTslpTable {
    /// Independently decode a raw `FLNTSLP1` byte stream under explicit FL-INV-07
    /// resource limits. Never constructs any `fln-core` type.
    pub fn decode(bytes: &[u8], budget: WireTslpBudget) -> Result<Self, WireTslpError> {
        let mut cur = Cursor::new(bytes);
        let magic = cur.take_slice(8)?;
        if magic != WIRE_TSLP_MAGIC_V1 {
            return Err(WireTslpError::BadMagic);
        }

        let name_count = cur.take_usize_bounded("max_names", budget.max_names)?;
        let mut names = Vec::with_capacity(name_count);
        for _ in 0..name_count {
            names.push(cur.take_name()?);
        }

        let leaf_count = cur.take_usize_bounded("max_leaves", budget.max_leaves)?;
        let mut leaves = Vec::with_capacity(leaf_count);
        for _ in 0..leaf_count {
            let tag = cur.take_u8()?;
            let leaf = match tag {
                0 => {
                    let idx = u32::try_from(cur.take_varu64()?)
                        .map_err(|_| WireTslpError::InvalidSymbol(u32::MAX))?;
                    WireTslpLeaf::BVar(idx)
                }
                1 => WireTslpLeaf::Sort(cur.take_level(0, budget.max_grammar_depth)?),
                2 => {
                    let n = cur.take_name()?;
                    let lc = cur.take_usize_bounded("const_levels", 256)?;
                    let mut lvls = Vec::with_capacity(lc);
                    for _ in 0..lc {
                        lvls.push(cur.take_level(0, budget.max_grammar_depth)?);
                    }
                    WireTslpLeaf::Const(n, lvls)
                }
                3 => WireTslpLeaf::LitNat(cur.take_string(4096)?),
                4 => WireTslpLeaf::LitStr(cur.take_string(65_536)?),
                5 => {
                    let sn = cur.take_name()?;
                    let fi = cur.take_varu64()?;
                    let inner = cur.take_sym()?;
                    WireTslpLeaf::Proj(sn, fi, inner)
                }
                6 => {
                    let decl_name = cur.take_name()?;
                    let non_dep = cur.take_u8()? != 0;
                    let type_ = cur.take_sym()?;
                    let value = cur.take_sym()?;
                    let body = cur.take_sym()?;
                    WireTslpLeaf::LetE {
                        decl_name,
                        non_dep,
                        type_,
                        value,
                        body,
                    }
                }
                7 => {
                    let sub = cur.take_u8()?;
                    match sub {
                        0 => WireTslpLeaf::OpaqueFVar(cur.take_name()?),
                        1 => WireTslpLeaf::OpaqueMVar(cur.take_name()?),
                        2 => WireTslpLeaf::OpaqueRaw(cur.take_string(4096)?),
                        other => return Err(WireTslpError::InvalidTag(other)),
                    }
                }
                other => return Err(WireTslpError::InvalidTag(other)),
            };
            leaves.push(leaf);
        }

        let rule_count = cur.take_usize_bounded("max_rules", budget.max_rules)?;
        let mut rules = Vec::with_capacity(rule_count);
        for _ in 0..rule_count {
            let op_tag = cur.take_u8()?;
            let (op, binder_name) = if op_tag == 0 {
                (WireTslpOp::App, 0u32)
            } else if (1..=4).contains(&op_tag) {
                let bi = decode_binder_style(op_tag - 1)?;
                let bn = u32::try_from(cur.take_varu64()?)
                    .map_err(|_| WireTslpError::InvalidSymbol(u32::MAX))?;
                (WireTslpOp::Lam(bi), bn)
            } else if (5..=8).contains(&op_tag) {
                let bi = decode_binder_style(op_tag - 5)?;
                let bn = u32::try_from(cur.take_varu64()?)
                    .map_err(|_| WireTslpError::InvalidSymbol(u32::MAX))?;
                (WireTslpOp::ForallE(bi), bn)
            } else {
                return Err(WireTslpError::InvalidTag(op_tag));
            };
            let lhs = cur.take_sym()?;
            let rhs = cur.take_sym()?;
            rules.push(WireTslpRule {
                op,
                binder_name,
                lhs,
                rhs,
            });
        }

        let root_count = cur.take_usize_bounded("max_roots", budget.max_roots)?;
        let mut roots = Vec::with_capacity(root_count);
        for _ in 0..root_count {
            roots.push(cur.take_sym()?);
        }

        if cur.pos != bytes.len() {
            return Err(WireTslpError::TrailingBytes(bytes.len() - cur.pos));
        }

        Ok(Self {
            names,
            leaves,
            rules,
            roots,
        })
    }

    /// Direct grammar-space O(|G|) verification of a root's expanded node count,
    /// acyclicity, and structural reading digest (modulo sharing, `FLN-STRUCT-042`).
    ///
    /// Never expands the grammar into a tree! Catches cyclic grammars and `2^60`
    /// Fibonacci bombs in microseconds with bounded memory.
    pub fn check_root_grammar_space(
        &self,
        root_index: usize,
        budget: WireTslpBudget,
    ) -> Result<(usize, Digest, Vec<Option<Digest>>), WireTslpError> {
        let &sym = self
            .roots
            .get(root_index)
            .ok_or(WireTslpError::InvalidSymbol(root_index as u32))?;
        let mut leaf_memo: Vec<Option<(usize, Digest)>> = vec![None; self.leaves.len()];
        let mut rule_memo: Vec<Option<(usize, Digest)>> = vec![None; self.rules.len()];
        let mut leaf_visiting = vec![false; self.leaves.len()];
        let mut rule_visiting = vec![false; self.rules.len()];

        let (sz, digest) = self.eval_grammar_rec(
            sym,
            0,
            budget,
            &mut leaf_memo,
            &mut rule_memo,
            &mut leaf_visiting,
            &mut rule_visiting,
        )?;
        let rule_digests = rule_memo
            .into_iter()
            .map(|opt| opt.map(|(_, d)| d))
            .collect();
        Ok((sz, digest, rule_digests))
    }

    /// Verify an untrusted production type/judgment memo table against the
    /// checker's independently derived grammar-space digests, rejecting ANY
    /// forged production memo entry (`WireTslpError::ForgedTypeMemo`)!
    pub fn verify_production_memo_table(
        &self,
        root_index: usize,
        claimed_rule_digests: &[Option<Digest>],
        budget: WireTslpBudget,
    ) -> Result<(usize, Digest), WireTslpError> {
        let (sz, root_digest, derived) = self.check_root_grammar_space(root_index, budget)?;
        for (rid, derived_opt) in derived.iter().enumerate() {
            if let Some(&derived_d) = derived_opt.as_ref()
                && let Some(Some(claimed_d)) = claimed_rule_digests.get(rid)
                && *claimed_d != derived_d
            {
                return Err(WireTslpError::ForgedTypeMemo {
                    rule_id: rid as u32,
                    claimed: *claimed_d,
                    derived: derived_d,
                });
            }
        }
        Ok((sz, root_digest))
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_grammar_rec(
        &self,
        sym: WireTslpSym,
        depth: usize,
        budget: WireTslpBudget,
        leaf_memo: &mut [Option<(usize, Digest)>],
        rule_memo: &mut [Option<(usize, Digest)>],
        leaf_visiting: &mut [bool],
        rule_visiting: &mut [bool],
    ) -> Result<(usize, Digest), WireTslpError> {
        if depth > budget.max_grammar_depth {
            return Err(WireTslpError::DepthExceeded {
                limit: budget.max_grammar_depth,
                observed: depth,
            });
        }
        match sym {
            WireTslpSym::Leaf(id) => {
                let idx = id as usize;
                let leaf = self
                    .leaves
                    .get(idx)
                    .ok_or(WireTslpError::InvalidSymbol(id))?;
                if let Some(cached) = leaf_memo[idx] {
                    return Ok(cached);
                }
                if leaf_visiting[idx] {
                    return Err(WireTslpError::CyclicProduction(id));
                }
                leaf_visiting[idx] = true;
                let mut h = DomainHasher::new(Domain::CacheKey);
                h.update(b"fln.checker-tslp-node/1\0");
                let sz = match leaf {
                    WireTslpLeaf::BVar(b) => {
                        h.update(&[0]);
                        h.update(&b.to_le_bytes());
                        1usize
                    }
                    WireTslpLeaf::Sort(l) => {
                        h.update(&[1]);
                        h.update(&hash_wire_level(l).0);
                        1usize
                    }
                    WireTslpLeaf::Const(n, lvls) => {
                        h.update(&[2]);
                        hash_wire_name(&mut h, n);
                        h.update(&(lvls.len() as u64).to_le_bytes());
                        for l in lvls {
                            h.update(&hash_wire_level(l).0);
                        }
                        1usize
                    }
                    WireTslpLeaf::LitNat(s) => {
                        h.update(&[3]);
                        h.update(s.as_bytes());
                        1usize
                    }
                    WireTslpLeaf::LitStr(s) => {
                        h.update(&[4]);
                        h.update(s.as_bytes());
                        1usize
                    }
                    WireTslpLeaf::Proj(sn, fi, inner) => {
                        let (is, idig) = self.eval_grammar_rec(
                            *inner,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            leaf_visiting,
                            rule_visiting,
                        )?;
                        h.update(&[5]);
                        hash_wire_name(&mut h, sn);
                        h.update(&fi.to_le_bytes());
                        h.update(&idig.0);
                        1usize.saturating_add(is)
                    }
                    WireTslpLeaf::LetE {
                        decl_name,
                        non_dep,
                        type_,
                        value,
                        body,
                    } => {
                        let (ts, td) = self.eval_grammar_rec(
                            *type_,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            leaf_visiting,
                            rule_visiting,
                        )?;
                        let (vs, vd) = self.eval_grammar_rec(
                            *value,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            leaf_visiting,
                            rule_visiting,
                        )?;
                        let (bs, bd) = self.eval_grammar_rec(
                            *body,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            leaf_visiting,
                            rule_visiting,
                        )?;
                        h.update(&[6, u8::from(*non_dep)]);
                        hash_wire_name(&mut h, decl_name);
                        h.update(&td.0);
                        h.update(&vd.0);
                        h.update(&bd.0);
                        1usize
                            .saturating_add(ts)
                            .saturating_add(vs)
                            .saturating_add(bs)
                    }
                    WireTslpLeaf::OpaqueFVar(n) => {
                        h.update(&[7]);
                        hash_wire_name(&mut h, n);
                        1usize
                    }
                    WireTslpLeaf::OpaqueMVar(n) => {
                        h.update(&[8]);
                        hash_wire_name(&mut h, n);
                        1usize
                    }
                    WireTslpLeaf::OpaqueRaw(s) => {
                        h.update(&[9]);
                        h.update(s.as_bytes());
                        1usize
                    }
                };
                leaf_visiting[idx] = false;
                if sz > budget.max_expanded_nodes {
                    return Err(WireTslpError::ExpansionBombRefused {
                        limit: budget.max_expanded_nodes,
                        observed: sz,
                    });
                }
                let digest = h.finalize();
                leaf_memo[idx] = Some((sz, digest));
                Ok((sz, digest))
            }
            WireTslpSym::Rule(id) => {
                let idx = id as usize;
                let rule = self
                    .rules
                    .get(idx)
                    .ok_or(WireTslpError::InvalidSymbol(id))?;
                if let Some(cached) = rule_memo[idx] {
                    return Ok(cached);
                }
                if rule_visiting[idx] {
                    return Err(WireTslpError::CyclicProduction(id));
                }
                rule_visiting[idx] = true;
                let (ls, ld) = self.eval_grammar_rec(
                    rule.lhs,
                    depth + 1,
                    budget,
                    leaf_memo,
                    rule_memo,
                    leaf_visiting,
                    rule_visiting,
                )?;
                let (rs, rd) = self.eval_grammar_rec(
                    rule.rhs,
                    depth + 1,
                    budget,
                    leaf_memo,
                    rule_memo,
                    leaf_visiting,
                    rule_visiting,
                )?;
                rule_visiting[idx] = false;
                let sz = 1usize.saturating_add(ls).saturating_add(rs);
                if sz > budget.max_expanded_nodes {
                    return Err(WireTslpError::ExpansionBombRefused {
                        limit: budget.max_expanded_nodes,
                        observed: sz,
                    });
                }
                let mut h = DomainHasher::new(Domain::CacheKey);
                h.update(b"fln.checker-tslp-node/1\0");
                match rule.op {
                    WireTslpOp::App => h.update(&[10]),
                    WireTslpOp::Lam(bi) => {
                        h.update(&[11, bi as u8]);
                        if let Some(bn) = self.names.get(rule.binder_name as usize) {
                            hash_wire_name(&mut h, bn);
                        }
                        &mut h
                    }
                    WireTslpOp::ForallE(bi) => {
                        h.update(&[12, bi as u8]);
                        if let Some(bn) = self.names.get(rule.binder_name as usize) {
                            hash_wire_name(&mut h, bn);
                        }
                        &mut h
                    }
                };
                h.update(&ld.0);
                h.update(&rd.0);
                let digest = h.finalize();
                rule_memo[idx] = Some((sz, digest));
                Ok((sz, digest))
            }
        }
    }
}
