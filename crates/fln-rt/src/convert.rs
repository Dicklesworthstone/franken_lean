//! The lazy converter membrane (plan §6.1b, R10; bead fln-lld).
//!
//! # What this is
//!
//! The ONLY membrane between the CompatHeap and the NativeHeap. A Compat
//! object graph encoding a term crosses into the NativeHeap by projection
//! (`Conversion::project_expr`); a native term crosses back by injection
//! (`inject_expr`) through the membrane's own constructors. Nothing else may
//! move a value between the two heaps — that is the acceptance's "generated
//! lazy converters are the only membrane", and the suite's tripwire cell
//! holds it at the source level.
//!
//! # The five declarations the acceptance names
//!
//! Made as data ([`PROJECT_DECL`], [`INJECT_DECL`]) so a review can diff them
//! and the suite can assert their shape:
//!
//! * **ownership** — projection takes no ownership of the Compat graph (no
//!   RC change anywhere; the graph's owners are untouched), and the native
//!   handle it returns owns nothing outside the NativeHeap. Injection
//!   allocates fresh Compat objects that own their own references.
//! * **allocation** — projection allocates native terms in the destination
//!   NativeHeap, deduplicated structurally by the terms' own computed hashes
//!   (upstream's hash-consing discipline, not pointer identity). Injection
//!   allocates through the CompatHeap membrane.
//! * **failure** — every failure is a typed [`ConvertError`], never a panic
//!   and never a fabricated term.
//! * **capability** — none. Read-only on the Compat side, allocation-only on
//!   both heaps.
//! * **no-claim** — the converter asserts STRUCTURAL FIDELITY ONLY: the
//!   projected term mirrors the Compat structure exactly (round-trip is the
//!   law). It does not assert the term is well-typed (the kernel's
//!   judgment), Reference-evaluable, or RC-preserving; those claims belong
//!   to their owners.
//!
//! # Laziness and the R10 law
//!
//! Conversion happens only on inspection: creating a [`Conversion`] and
//! dropping it without projecting allocates nothing (asserted by the
//! suite). The dual-heap memory law (R10) is served structurally: a shared
//! subgraph projects once and every later reference resolves to the same
//! handle by hash-interning, so two structurally equal inputs share one
//! native allocation rather than doubling.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap, SyntaxHandle};
use fln_unsafe_abi::handle::Obj;

use crate::abi;
use crate::native_heap::{HeapError, NativeHandle, NativeHeap};

/// The converter's declaration, as data (see the module docs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConverterDecl {
    pub ownership: &'static str,
    pub allocation: &'static str,
    pub failure: &'static str,
    pub capability: &'static str,
    pub no_claim: &'static str,
}

/// The projection declaration (Compat -> Native).
pub const PROJECT_DECL: ConverterDecl = ConverterDecl {
    ownership: "no NET RC change: borrowed children are inc'd and released within \
                the conversion (the membrane's borrow discipline), so the graph's \
                owners observe no change; the returned native handle owns nothing \
                outside the NativeHeap",
    allocation: "allocates native terms in the destination NativeHeap, \
                 deduplicated structurally by the terms' own computed hashes",
    failure: "typed ConvertError per family, never a panic, never a fabricated term",
    capability: "none required: read-only on the Compat side, alloc-only on the Native side",
    no_claim: "structural fidelity only — not well-typedness, not \
               Reference-evaluability, not RC preservation of the source",
};

/// The injection declaration (Native -> Compat).
pub const INJECT_DECL: ConverterDecl = ConverterDecl {
    ownership: "the returned Obj owns its own references (fresh Compat objects; \
                the NativeHeap is untouched)",
    allocation: "allocates through the CompatHeap membrane constructors",
    failure: "typed ConvertError per family, never a panic, never a fabricated object",
    capability: "none required: allocation through the membrane only",
    no_claim: "structural fidelity only — the injected object mirrors the native \
               term's structure, nothing more",
};

/// Every way a conversion can fail, each typed and naming its family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConvertError {
    /// The Compat structure is not the shape its family requires (a tag's
    /// field count, a string's validity, a list that ends mid-way).
    MalformedCompat {
        family: &'static str,
        reason: String,
    },
    /// A constructor outside the converted subset. The refusal names the
    /// family and the tag, so extending the subset is mechanical, and the
    /// boundary of what converts is exact rather than implicit.
    UnsupportedConstructor { family: &'static str, tag: u8 },
    /// A level or expression depth overflowed the native bound.
    NativeOverflow { family: &'static str },
    /// A native heap operation failed; the original cause is preserved.
    NativeHeap(HeapError),
    /// Conversion work was exhausted, not a malformed input verdict.
    NodeBudgetExhausted {
        family: &'static str,
        visited: usize,
        budget: usize,
    },
    /// The aggregate variable-sized payload would exceed the copy allowance.
    ByteBudgetExhausted {
        family: &'static str,
        visited: usize,
        budget: usize,
    },
}

/// Recursion ceiling kept by `enter` if a walk family grows a frame again.
/// Name, Level, and Expr projection and injection are iterative (a
/// 400-component Name and a 400-deep app nest are legal; Level.depth is
/// 24-bit). The kernel walk is 2048; 256 stayed typed (FL-INV-07) when
/// those families still recursed under a 2 MiB debug stack.
const MAX_WALK_DEPTH: u32 = 256;
/// Node visits in one conversion scope, covering iterative lists as well
/// as the recursive families.
pub const MAX_WALK_NODES: usize = 1_000_000;
/// Aggregate string and numeral payload copied by one conversion scope.
pub const MAX_WALK_BYTES: usize = 16 * 1024 * 1024;

impl std::fmt::Display for ConvertError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedCompat { family, reason } => {
                write!(f, "malformed {family}: {reason}")
            }
            Self::UnsupportedConstructor { family, tag } => {
                write!(f, "unsupported {family} constructor tag {tag}")
            }
            Self::NativeOverflow { family } => {
                write!(f, "{family} overflowed the native bound")
            }
            Self::NativeHeap(error) => write!(f, "native conversion heap: {error}"),
            Self::NodeBudgetExhausted {
                family,
                visited,
                budget,
            } => write!(
                f,
                "{family} conversion exhausted {budget} nodes after {visited} visits"
            ),
            Self::ByteBudgetExhausted {
                family,
                visited,
                budget,
            } => write!(
                f,
                "{family} conversion exhausted {budget} bytes after {visited} payload bytes"
            ),
        }
    }
}

impl std::error::Error for ConvertError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::NativeHeap(error) => Some(error),
            _ => None,
        }
    }
}

// Compat tags, upstream's own assignments (lean.h: the object constructors
// for Name / LeanLevel / LeanLiteral / LeanExpr / List).
const TAG_NAME_ANONYMOUS: u8 = 0;
const TAG_NAME_STR: u8 = 1;
const TAG_NAME_NUM: u8 = 2;

const TAG_LEVEL_ZERO: u8 = 0;
const TAG_LEVEL_SUCC: u8 = 1;
const TAG_LEVEL_MAX: u8 = 2;
const TAG_LEVEL_IMAX: u8 = 3;
const TAG_LEVEL_PARAM: u8 = 4;
const TAG_LEVEL_MVAR: u8 = 5;

const TAG_EXPR_BVAR: u8 = 0;
const TAG_EXPR_FVAR: u8 = 1;
const TAG_EXPR_MVAR: u8 = 2;
const TAG_EXPR_SORT: u8 = 3;
const TAG_EXPR_CONST: u8 = 4;
const TAG_EXPR_APP: u8 = 5;
const TAG_EXPR_LAM: u8 = 6;
const TAG_EXPR_FORALL: u8 = 7;
const TAG_EXPR_LET: u8 = 8;
const TAG_EXPR_LIT: u8 = 9;
const TAG_EXPR_MDATA: u8 = 10;
const TAG_EXPR_PROJ: u8 = 11;

const TAG_LIT_NAT: u8 = 0;
const TAG_LIT_STR: u8 = 1;

const TAG_LIST_NIL: u8 = 0;
const TAG_LIST_CONS: u8 = 1;

const TAG_DV_STRING: u8 = 0;
const TAG_DV_BOOL: u8 = 1;
const TAG_DV_NAME: u8 = 2;
const TAG_DV_NAT: u8 = 3;
const TAG_DV_INT: u8 = 4;
const TAG_DV_SYNTAX: u8 = 5;

fn malformed(family: &'static str, reason: impl Into<String>) -> ConvertError {
    ConvertError::MalformedCompat {
        family,
        reason: reason.into(),
    }
}

/// Lean boxes a nullary constructor as `lean_box(ctorIdx)`. `Name.anonymous`,
/// `Level.zero`, and `List.nil` are all ctor 0, so they share the small-Nat
/// 0 bit pattern. Convert's own inject still uses a 0-field heap ctor;
/// projection must accept both, or a Lean-true graph is refused as malformed.
fn lean_box0(obj: &Obj) -> bool {
    obj.is_scalar() && obj.unbox() == 0
}

/// A projection must account for every object field, including fields that
/// would otherwise be discarded or hide an inconsistent cached data word.
fn ctor_fields(obj: &Obj, expected: u8, family: &'static str) -> Result<(), ConvertError> {
    if obj.is_scalar() {
        return Err(malformed(
            family,
            "a tagged scalar has no constructor fields",
        ));
    }
    let header = obj.header();
    if header.tag > abi::TAG_MAX_CTOR_TAG {
        return Err(malformed(family, "not a constructor object"));
    }
    if header.other != expected {
        return Err(malformed(
            family,
            format!(
                "constructor has {} fields, expected {expected}",
                header.other
            ),
        ));
    }
    Ok(())
}

/// `ctor_child` asserts arity. Convert's public project path promised a
/// typed `ConvertError` and never a panic, so a short constructor is a
/// malformed graph, not an invariant failure.
fn ctor_field(obj: &Obj, i: usize, family: &'static str) -> Result<Obj, ConvertError> {
    if obj.is_scalar() {
        return Err(malformed(
            family,
            "a tagged scalar has no constructor fields",
        ));
    }
    let header = obj.header();
    if header.tag > abi::TAG_MAX_CTOR_TAG {
        return Err(malformed(family, "not a constructor object"));
    }
    if i >= usize::from(header.other) {
        return Err(malformed(
            family,
            format!("constructor has {} fields, needed field {i}", header.other),
        ));
    }
    obj.try_ctor_child(i)
        .ok_or_else(|| malformed(family, "constructor slot is past the allocated object"))
}

/// `ctor_scalar_u64` asserts the offset is inside the scalar area. A missing
/// bvar index or Name.num component is a malformed graph, not an abort.
fn ctor_u64(obj: &Obj, byte_off: usize, family: &'static str) -> Result<u64, ConvertError> {
    if obj.is_scalar() {
        return Err(malformed(family, "a tagged scalar has no scalar area"));
    }
    let header = obj.header();
    if header.tag > abi::TAG_MAX_CTOR_TAG {
        return Err(malformed(family, "not a constructor object"));
    }
    let floor = usize::from(header.other) * 8;
    let extent = usize::from(header.cs_sz).saturating_sub(8);
    if byte_off < floor || byte_off + 8 > extent {
        return Err(malformed(family, "constructor scalar is missing"));
    }
    Ok(obj.ctor_scalar_u64(byte_off))
}

/// A Lean `Nat` object: tagged scalar or nonnegative mpz. Wider than `u64`
/// cannot enter `Name::num` or a `u32` bvar index.
fn nat_u64(obj: &Obj, family: &'static str) -> Result<u64, ConvertError> {
    if obj.is_scalar() {
        return Ok(obj.unbox() as u64);
    }
    if obj.obj_tag() != usize::from(abi::TAG_MPZ) {
        return Err(malformed(family, "expected a Nat (scalar or mpz)"));
    }
    let Some((_, size, limbs)) = obj.try_mpz_view() else {
        return Err(malformed(family, "mpz header is inconsistent"));
    };
    if size < 0 {
        return Err(malformed(family, "a natural number is negative"));
    }
    match limbs {
        [] => Ok(0),
        [limb] => Ok(*limb),
        _ => Err(malformed(family, "Nat exceeds u64")),
    }
}

/// Lean `Int`: a tagged scalar whose payload is a sign-extended `i32`
/// (olean `decode_int` on 64-bit: `(ptr >> 1) as u32 as i32`), or a
/// nonnegative/negative mpz whose live magnitude fits `i64`.
fn int_i64(obj: &Obj, family: &'static str) -> Result<i64, ConvertError> {
    if obj.is_scalar() {
        return Ok(i64::from(obj.unbox() as u32 as i32));
    }
    if obj.obj_tag() != usize::from(abi::TAG_MPZ) {
        return Err(malformed(family, "expected an Int (scalar or mpz)"));
    }
    let Some((_, size, limbs)) = obj.try_mpz_view() else {
        return Err(malformed(family, "mpz header is inconsistent"));
    };
    let negative = size < 0;
    match limbs {
        [] => Ok(0),
        [limb] if negative && *limb == 1u64 << 63 => Ok(i64::MIN),
        [limb] if negative => {
            let magnitude =
                i64::try_from(*limb).map_err(|_| malformed(family, "Int exceeds i64"))?;
            Ok(-magnitude)
        }
        [limb] => i64::try_from(*limb).map_err(|_| malformed(family, "Int exceeds i64")),
        _ => Err(malformed(family, "Int exceeds i64")),
    }
}

/// First scalar `u8` after the leading Data word. Lean packs `BinderInfo`
/// and `letE.nonDep` there; small-object alignment zero-pads the rest of
/// the word, so a `u64` read is the safe API and the low byte is the value.
fn ctor_u8_after_data(obj: &Obj, family: &'static str) -> Result<u8, ConvertError> {
    let byte_off = usize::from(obj.header().other) * 8 + 8;
    Ok(ctor_u64(obj, byte_off, family)? as u8)
}

fn binder_info_of(obj: &Obj) -> Result<BinderInfo, ConvertError> {
    match ctor_u8_after_data(obj, "expr")? {
        0 => Ok(BinderInfo::Default),
        1 => Ok(BinderInfo::Implicit),
        2 => Ok(BinderInfo::StrictImplicit),
        3 => Ok(BinderInfo::InstImplicit),
        _ => Err(malformed("expr", "BinderInfo byte is not 0..=3")),
    }
}

fn bool_after_data(obj: &Obj, family: &'static str) -> Result<bool, ConvertError> {
    match ctor_u8_after_data(obj, family)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(malformed(family, "noncanonical Bool")),
    }
}

fn data_and_u8(data: u64, extra: u8) -> Vec<u8> {
    let mut bytes = data.to_le_bytes().to_vec();
    bytes.push(extra);
    bytes
}

/// Lean-true object-slot count for an Expr constructor. `None` is an
/// unknown tag. The supported older inline bvar packing has zero object
/// slots and no Data word; other arity differences are malformed.
fn expr_lean_slots(tag: u8) -> Option<u8> {
    Some(match tag {
        TAG_EXPR_BVAR | TAG_EXPR_FVAR | TAG_EXPR_MVAR | TAG_EXPR_SORT | TAG_EXPR_LIT => 1,
        TAG_EXPR_CONST | TAG_EXPR_APP | TAG_EXPR_MDATA => 2,
        TAG_EXPR_LAM | TAG_EXPR_FORALL | TAG_EXPR_PROJ => 3,
        TAG_EXPR_LET => 4,
        _ => return None,
    })
}

fn level_lean_slots(tag: u8) -> Option<u8> {
    Some(match tag {
        TAG_LEVEL_ZERO => 0,
        TAG_LEVEL_SUCC | TAG_LEVEL_PARAM | TAG_LEVEL_MVAR => 1,
        TAG_LEVEL_MAX | TAG_LEVEL_IMAX => 2,
        _ => return None,
    })
}

/// First scalar u64 after the Lean-true children, when that word is present.
/// Missing bytes stay `None` so children-only objects still project.
fn stored_data_word(obj: &Obj, slots: Option<u8>, family: &'static str) -> Option<u64> {
    let slots = slots?;
    if obj.is_scalar() || obj.header().other != slots {
        return None;
    }
    ctor_u64(obj, usize::from(slots) * 8, family).ok()
}

fn expr_from_done(done: &HashMap<usize, Expr>, obj: &Obj, i: usize) -> Result<Expr, ConvertError> {
    let child = ctor_field(obj, i, "expr")?;
    done.get(&child.identity_token())
        .cloned()
        .ok_or_else(|| malformed("expr", "child was not projected before its parent"))
}

fn check_expr_data(obj: &Obj, expr: &Expr) -> Result<(), ConvertError> {
    let Some(stored) = stored_data_word(obj, expr_lean_slots(obj.obj_tag() as u8), "expr") else {
        return Ok(());
    };
    if stored != expr.data().0 {
        return Err(malformed(
            "expr",
            "stored Expr.Data does not match the children",
        ));
    }
    Ok(())
}

fn check_name_hash(obj: &Obj, name: &Name) -> Result<(), ConvertError> {
    // Lean Name.str / Name.num are two object children plus the cached hash.
    // The older one-child Name.num packing stores the component at offset 8,
    // not a hash; children-only Name.str objects have no hash word.
    if obj.is_scalar() || obj.header().other != 2 {
        return Ok(());
    }
    let Ok(stored) = ctor_u64(obj, 16, "name") else {
        return Ok(());
    };
    if stored != name.hash() {
        return Err(malformed(
            "name",
            "stored Name.hash does not match the children",
        ));
    }
    Ok(())
}

fn check_level_data(obj: &Obj, level: &Level) -> Result<(), ConvertError> {
    let Some(stored) = stored_data_word(obj, level_lean_slots(obj.obj_tag() as u8), "level") else {
        return Ok(());
    };
    if stored != level.data().0 {
        return Err(malformed(
            "level",
            "stored Level.Data does not match the children",
        ));
    }
    Ok(())
}

/// A structurally checked expression together with its original Compat
/// object. The fields are private: only bounded projection or checked
/// reconstruction can establish this relationship. Unlike a full injection,
/// child views and unchanged reconstruction preserve observable object sharing.
pub struct CheckedExpr {
    object: Obj,
    expression: Expr,
}

impl std::fmt::Debug for CheckedExpr {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CheckedExpr")
            .field("expression", &self.expression)
            .finish_non_exhaustive()
    }
}

/// The expression constructors and their typed scalar annotations. This closed
/// set cannot manufacture an unchecked tag, invalid flag, or caller-supplied
/// cached data word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExprConstructor {
    BVar,
    FVar,
    MVar,
    Sort,
    Const,
    App,
    Lam(BinderInfo),
    Forall(BinderInfo),
    Let(bool),
    Lit,
    MData,
    Proj,
}

impl ExprConstructor {
    fn tag(self) -> u8 {
        match self {
            Self::BVar => TAG_EXPR_BVAR,
            Self::FVar => TAG_EXPR_FVAR,
            Self::MVar => TAG_EXPR_MVAR,
            Self::Sort => TAG_EXPR_SORT,
            Self::Const => TAG_EXPR_CONST,
            Self::App => TAG_EXPR_APP,
            Self::Lam(_) => TAG_EXPR_LAM,
            Self::Forall(_) => TAG_EXPR_FORALL,
            Self::Let(_) => TAG_EXPR_LET,
            Self::Lit => TAG_EXPR_LIT,
            Self::MData => TAG_EXPR_MDATA,
            Self::Proj => TAG_EXPR_PROJ,
        }
    }

    fn scalar_bytes(self, data: u64) -> Vec<u8> {
        match self {
            Self::Lam(info) | Self::Forall(info) => data_and_u8(data, info.to_u64() as u8),
            Self::Let(non_dep) => data_and_u8(data, u8::from(non_dep)),
            _ => data.to_le_bytes().to_vec(),
        }
    }
}

impl Clone for CheckedExpr {
    fn clone(&self) -> Self {
        Self {
            object: self.object.clone_ref(),
            expression: self.expression.clone(),
        }
    }
}

impl CheckedExpr {
    /// Borrow the checked original carrier, without allocating a replacement.
    pub fn object(&self) -> &Obj {
        &self.object
    }

    /// The native structural view validated against this exact carrier.
    pub fn expression(&self) -> &Expr {
        &self.expression
    }

    fn child_slots(&self) -> &'static [usize] {
        match self.expression.node() {
            ExprNode::App { .. } => &[0, 1],
            ExprNode::Lam { .. } | ExprNode::ForallE { .. } => &[1, 2],
            ExprNode::LetE { .. } => &[1, 2, 3],
            ExprNode::MData { .. } => &[1],
            ExprNode::Proj { .. } => &[2],
            _ => &[],
        }
    }

    /// Expression children in function/argument, domain/body, or
    /// type/value/body order. Names, universes, literals and metadata are not
    /// expression children. The at-most-three returned views retain their
    /// original objects and need no repeated graph projection.
    pub fn children(&self) -> Result<Vec<Self>, ConvertError> {
        let expressions: Vec<&Expr> = match self.expression.node() {
            ExprNode::App { f, a } => vec![f, a],
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => vec![binder_type, body],
            ExprNode::LetE {
                type_, value, body, ..
            } => vec![type_, value, body],
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => vec![expr],
            _ => vec![],
        };
        self.child_slots()
            .iter()
            .zip(expressions)
            .map(|(&slot, expression)| {
                Ok(Self {
                    object: ctor_field(&self.object, slot, "expr")?,
                    expression: expression.clone(),
                })
            })
            .collect()
    }
}

/// A conversion scope: the accounting for one lazy boundary crossing.
/// Creating one is free; dropping it without projecting allocates nothing.
/// The dedup itself lives in the destination heap's interning, so the
/// accounting is the whole region state — R10's short-lived conversion
/// region, with nothing left behind when it ends.
#[derive(Debug)]
pub struct Conversion {
    projected: usize,
    dedup_hits: usize,
    depth: u32,
    nodes: usize,
    node_budget: usize,
    bytes: usize,
    byte_budget: usize,
}

impl Default for Conversion {
    fn default() -> Self {
        Self::with_node_budget(MAX_WALK_NODES)
    }
}

impl Conversion {
    pub fn new() -> Self {
        Self::default()
    }

    /// Restrict the aggregate node visits across all projections in this
    /// scope. A caller may lower, but cannot raise, the membrane's ceiling.
    pub fn with_node_budget(node_budget: usize) -> Self {
        Self::with_budgets(node_budget, MAX_WALK_BYTES)
    }

    /// Restrict aggregate node visits and copied payload bytes across all
    /// projections. Neither allowance can exceed the membrane's ceiling.
    pub fn with_budgets(node_budget: usize, byte_budget: usize) -> Self {
        Self {
            projected: 0,
            dedup_hits: 0,
            depth: 0,
            nodes: 0,
            node_budget: node_budget.min(MAX_WALK_NODES),
            bytes: 0,
            byte_budget: byte_budget.min(MAX_WALK_BYTES),
        }
    }

    /// Node visits charged to this scope so far.
    pub fn nodes(&self) -> usize {
        self.nodes
    }

    /// String and numeral payload bytes charged to this scope so far.
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Terms projected in this scope (before interning dedup).
    pub fn projected(&self) -> usize {
        self.projected
    }

    /// Projections that resolved to an already-interned handle (the R10
    /// count: this many native allocations did NOT happen).
    pub fn dedup_hits(&self) -> usize {
        self.dedup_hits
    }

    /// End the scope, returning the accounting. Nothing survives it: the
    /// dedup state is the destination heap's intern index, which is the
    /// heap's own property, not the conversion's.
    pub fn finish(self) -> (usize, usize) {
        (self.projected, self.dedup_hits)
    }

    fn enter(&mut self, family: &'static str) -> Result<(), ConvertError> {
        self.nodes = self.nodes.saturating_add(1);
        if self.nodes > self.node_budget {
            return Err(ConvertError::NodeBudgetExhausted {
                family,
                visited: self.nodes,
                budget: self.node_budget,
            });
        }
        if self.depth >= MAX_WALK_DEPTH {
            return Err(ConvertError::NativeOverflow { family });
        }
        Ok(())
    }

    fn copy_bytes(&mut self, family: &'static str, bytes: usize) -> Result<(), ConvertError> {
        self.bytes = self.bytes.saturating_add(bytes);
        if self.bytes > self.byte_budget {
            return Err(ConvertError::ByteBudgetExhausted {
                family,
                visited: self.bytes,
                budget: self.byte_budget,
            });
        }
        Ok(())
    }

    fn expr(&mut self, obj: &Obj) -> Result<Expr, ConvertError> {
        self.project_expr_graph(obj, true)
    }

    fn name(&mut self, obj: &Obj) -> Result<Name, ConvertError> {
        self.project_name(obj)
    }

    fn level(&mut self, obj: &Obj) -> Result<Level, ConvertError> {
        self.project_level_graph(obj)
    }

    /// Project a Compat Expr graph into the NativeHeap, deduplicated by full
    /// structural identity. Cached hashes select buckets, never equality:
    /// binder annotations, metadata, and all numeral limbs remain observable.
    pub fn project_expr(
        &mut self,
        heap: &mut NativeHeap,
        root: &Obj,
    ) -> Result<NativeHandle<Expr>, ConvertError> {
        self.projected += 1;
        let before = heap.live();
        let handle = heap
            .intern(self.expr(root)?, Expr::hash)
            .map_err(ConvertError::NativeHeap)?;
        if heap.live() == before {
            self.dedup_hits += 1;
        }
        Ok(handle)
    }

    /// Check an expression without replacing its Compat carrier or interning
    /// it against another input. Native callback traversals use this view so
    /// pointer identity and the original graph's sharing remain observable.
    /// Projection and later reconstruction share this scope's allowances.
    pub fn check_expr(&mut self, object: &Obj) -> Result<CheckedExpr, ConvertError> {
        self.projected += 1;
        Ok(CheckedExpr {
            expression: self.expr(object)?,
            object: object.clone_ref(),
        })
    }

    /// Construct a fresh Expr through bounded validation of all its fields.
    /// The original field carriers are retained, and the Data word is derived
    /// from their checked native structure. Caller-supplied hashes never cross
    /// this boundary. The temporary checked shape has at most four fields.
    pub fn construct_expr(
        &mut self,
        constructor: ExprConstructor,
        fields: Vec<Obj>,
    ) -> Result<CheckedExpr, ConvertError> {
        let tag = constructor.tag();
        let count = expr_lean_slots(tag).ok_or(ConvertError::UnsupportedConstructor {
            family: "expr",
            tag,
        })?;
        if fields.len() != usize::from(count) {
            return Err(malformed("expr", "constructor field count does not match"));
        }
        // Only this newly allocated private root has no authoritative Data
        // yet. Its tag, field count, and annotations come from the closed
        // constructor enum. Every caller-supplied descendant is fully checked,
        // including its cached Data, before the root's Data is computed.
        let shape = Obj::mk_ctor(tag, fields, &constructor.scalar_bytes(0));
        self.projected += 1;
        let expression = self.project_expr_graph(&shape, false)?;
        self.enter("expr constructor")?;
        let fields = (0..usize::from(count))
            .map(|slot| ctor_field(&shape, slot, "expr"))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(CheckedExpr {
            object: Obj::mk_ctor(tag, fields, &constructor.scalar_bytes(expression.data().0)),
            expression,
        })
    }

    /// Rebuild one checked expression from checked expression children.
    /// Unchanged child identities retain the original parent; a changed
    /// parent retains every non-expression field and computes fresh Data.
    /// Allocation, including copied metadata, is charged before construction.
    pub fn rebuild_expr(
        &mut self,
        original: &CheckedExpr,
        children: &[CheckedExpr],
    ) -> Result<CheckedExpr, ConvertError> {
        let slots = original.child_slots();
        if slots.len() != children.len() {
            return Err(malformed("expr", "replacement child count does not match"));
        }
        let mut changed = false;
        for (&slot, child) in slots.iter().zip(children) {
            changed |= ctor_field(&original.object, slot, "expr")?.identity_token()
                != child.object.identity_token();
        }
        if !changed {
            return Ok(original.clone());
        }
        self.enter("expr rebuild")?;
        // Metadata owns its entry vector and String values in the native
        // representation. Charge those repeated copies before cloning; its
        // Compat list itself is retained, including duplicate keys and order.
        if let ExprNode::MData { data, .. } = original.expression.node() {
            for (_, value) in data.entries() {
                self.enter("expr metadata rebuild")?;
                if let DataValue::OfString(text) = value {
                    self.copy_bytes("expr metadata rebuild", text.len())?;
                }
            }
        }
        let expression = match original.expression.node() {
            ExprNode::App { .. } => Expr::app(
                children[0].expression.clone(),
                children[1].expression.clone(),
            ),
            ExprNode::Lam {
                binder_name,
                binder_info,
                ..
            } => Expr::lam(
                binder_name.clone(),
                children[0].expression.clone(),
                children[1].expression.clone(),
                *binder_info,
            ),
            ExprNode::ForallE {
                binder_name,
                binder_info,
                ..
            } => Expr::forall_e(
                binder_name.clone(),
                children[0].expression.clone(),
                children[1].expression.clone(),
                *binder_info,
            ),
            ExprNode::LetE {
                decl_name, non_dep, ..
            } => Expr::let_e(
                decl_name.clone(),
                children[0].expression.clone(),
                children[1].expression.clone(),
                children[2].expression.clone(),
                *non_dep,
            ),
            ExprNode::MData { data, .. } => {
                Expr::mdata(data.clone(), children[0].expression.clone())
            }
            ExprNode::Proj {
                struct_name, idx, ..
            } => Expr::proj(struct_name.clone(), *idx, children[0].expression.clone()),
            _ => return Err(malformed("expr", "a leaf has no replaceable children")),
        };
        let tag = original.object.obj_tag() as u8;
        let count = expr_lean_slots(tag).ok_or(ConvertError::UnsupportedConstructor {
            family: "expr",
            tag,
        })?;
        let mut fields = (0..usize::from(count))
            .map(|slot| ctor_field(&original.object, slot, "expr"))
            .collect::<Result<Vec<_>, _>>()?;
        for (&slot, child) in slots.iter().zip(children) {
            fields[slot] = child.object.clone_ref();
        }
        let scalar_bytes = match expression.node() {
            ExprNode::Lam { binder_info, .. } | ExprNode::ForallE { binder_info, .. } => {
                data_and_u8(expression.data().0, binder_info.to_u64() as u8)
            }
            ExprNode::LetE { non_dep, .. } => data_and_u8(expression.data().0, u8::from(*non_dep)),
            _ => expression.data().0.to_le_bytes().to_vec(),
        };
        Ok(CheckedExpr {
            object: Obj::mk_ctor(tag, fields, &scalar_bytes),
            expression,
        })
    }

    /// Project a Compat universe level with the same bounded, cached-data
    /// validation as levels inside an Expr. Interning preserves structural
    /// identity; it does not normalize levels or assert kernel equivalence.
    pub fn project_level(
        &mut self,
        heap: &mut NativeHeap,
        root: &Obj,
    ) -> Result<NativeHandle<Level>, ConvertError> {
        self.projected += 1;
        let before = heap.live();
        let handle = heap
            .intern(self.level(root)?, Level::hash)
            .map_err(ConvertError::NativeHeap)?;
        if heap.live() == before {
            self.dedup_hits += 1;
        }
        Ok(handle)
    }

    fn project_expr_graph(
        &mut self,
        root: &Obj,
        check_root_data: bool,
    ) -> Result<Expr, ConvertError> {
        // Iterative post-order: a 400-deep app nest is a legal native
        // value, and the recursive form overflowed at the host-stack
        // ceiling that still bounds inject (FL-INV-07).
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut active = HashSet::new();
        let mut stack = vec![root.clone_ref()];
        while let Some(current) = stack.last().map(Obj::clone_ref) {
            let key = current.identity_token();
            if done.contains_key(&key) {
                stack.pop();
                continue;
            }
            // Charge discovery, before inspecting descendants or allocating
            // an unbounded pending path. Resuming a parent is not a new node.
            if active.insert(key) {
                self.enter("expr")?;
            }
            if current.is_scalar() {
                return Err(malformed(
                    "expr",
                    "a bare tagged scalar is not an expression object",
                ));
            }
            let tag = current.obj_tag() as u8;
            let child_slots: &[usize] = match tag {
                TAG_EXPR_APP => &[0, 1],
                TAG_EXPR_LAM | TAG_EXPR_FORALL => &[1, 2],
                TAG_EXPR_LET => &[1, 2, 3],
                TAG_EXPR_MDATA => &[1],
                TAG_EXPR_PROJ => &[2],
                TAG_EXPR_BVAR | TAG_EXPR_FVAR | TAG_EXPR_MVAR | TAG_EXPR_SORT | TAG_EXPR_CONST
                | TAG_EXPR_LIT => &[],
                other => {
                    return Err(ConvertError::UnsupportedConstructor {
                        family: "expr",
                        tag: other,
                    });
                }
            };
            let slots = expr_lean_slots(tag).ok_or(ConvertError::UnsupportedConstructor {
                family: "expr",
                tag,
            })?;
            if tag != TAG_EXPR_BVAR || current.header().other != 0 {
                ctor_fields(&current, slots, "expr")?;
            }
            // Keep only the active ancestor path on the stack. Queued
            // siblings can legally be reached through another child.
            let mut pending = None;
            for &i in child_slots {
                let child = ctor_field(&current, i, "expr")?;
                if child.is_scalar() {
                    return Err(malformed(
                        "expr",
                        "a bare tagged scalar is not an expression object",
                    ));
                }
                let child_key = child.identity_token();
                if done.contains_key(&child_key) {
                    continue;
                }
                if active.contains(&child_key) {
                    return Err(malformed("expr", "expr graph is cyclic"));
                }
                pending = Some(child);
            }
            // Validate every immediate child before descending, retaining
            // the original last-child-first traversal order.
            if let Some(child) = pending {
                stack.push(child);
                continue;
            }
            let current = stack.pop().expect("the parent is still on the stack");
            let projected = self.project_expr_node(&current, &done)?;
            if check_root_data || key != root.identity_token() {
                check_expr_data(&current, &projected)?;
            }
            active.remove(&key);
            done.insert(key, projected);
        }
        done.get(&root.identity_token())
            .cloned()
            .ok_or_else(|| malformed("expr", "expr was not projected"))
    }

    fn project_expr_node(
        &mut self,
        obj: &Obj,
        done: &HashMap<usize, Expr>,
    ) -> Result<Expr, ConvertError> {
        let tag = obj.obj_tag() as u8;
        match tag {
            TAG_EXPR_BVAR => {
                // Lean `bvar` is one Nat child. Convert's own inject stores
                // an inline u64 with `other == 0`. Both packings are live.
                // Truncating with `as u32` turns `2^32 + 5` into `bvar(5)` —
                // a fabricated term. `NativeOverflow` is the family the
                // range covenant already uses when the index is merely too
                // wide for `Expr::bvar`.
                let index = if obj.header().other >= 1 {
                    nat_u64(&ctor_field(obj, 0, "expr")?, "expr")?
                } else {
                    ctor_u64(obj, 0, "expr")?
                };
                let index = u32::try_from(index)
                    .map_err(|_| ConvertError::NativeOverflow { family: "expr" })?;
                Expr::bvar(index).map_err(|_| ConvertError::NativeOverflow { family: "expr" })
            }
            TAG_EXPR_FVAR => {
                let name = self.name(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::fvar(fln_core::expr::FVarId(name)))
            }
            TAG_EXPR_MVAR => {
                let name = self.name(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::mvar(MVarId(name)))
            }
            TAG_EXPR_SORT => {
                let level = self.level(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::sort(level))
            }
            TAG_EXPR_CONST => {
                let name = self.name(&ctor_field(obj, 0, "expr")?)?;
                let levels = self.level_list(&ctor_field(obj, 1, "expr")?)?;
                Ok(Expr::const_(name, levels))
            }
            TAG_EXPR_APP => Ok(Expr::app(
                expr_from_done(done, obj, 0)?,
                expr_from_done(done, obj, 1)?,
            )),
            TAG_EXPR_LAM => {
                let binder_name = self.name(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::lam(
                    binder_name,
                    expr_from_done(done, obj, 1)?,
                    expr_from_done(done, obj, 2)?,
                    binder_info_of(obj)?,
                ))
            }
            TAG_EXPR_FORALL => {
                let binder_name = self.name(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::forall_e(
                    binder_name,
                    expr_from_done(done, obj, 1)?,
                    expr_from_done(done, obj, 2)?,
                    binder_info_of(obj)?,
                ))
            }
            TAG_EXPR_LET => {
                let decl_name = self.name(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::let_e(
                    decl_name,
                    expr_from_done(done, obj, 1)?,
                    expr_from_done(done, obj, 2)?,
                    expr_from_done(done, obj, 3)?,
                    bool_after_data(obj, "expr")?,
                ))
            }
            TAG_EXPR_LIT => {
                let literal = self.literal(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::lit(literal))
            }
            TAG_EXPR_MDATA => {
                let data = self.kvmap(&ctor_field(obj, 0, "expr")?)?;
                Ok(Expr::mdata(data, expr_from_done(done, obj, 1)?))
            }
            TAG_EXPR_PROJ => {
                let struct_name = self.name(&ctor_field(obj, 0, "expr")?)?;
                let idx = nat_u64(&ctor_field(obj, 1, "expr")?, "expr")?;
                Ok(Expr::proj(struct_name, idx, expr_from_done(done, obj, 2)?))
            }
            other => Err(ConvertError::UnsupportedConstructor {
                family: "expr",
                tag: other,
            }),
        }
    }

    /// Project a borrowed Compat Name, retaining structural string/numeric
    /// components and checking stored hashes. This is data conversion only;
    /// an imported attribute entry does not authorize declaration admission.
    pub fn project_name(&mut self, root: &Obj) -> Result<Name, ConvertError> {
        // Iterative on the parent chain: a 400-component Name is a legal
        // native value, and the recursive form overflowed at the host-stack
        // ceiling that still bounds inject (FL-INV-07).
        let mut chain = Vec::new();
        let mut cursor = root.clone_ref();
        let mut seen = HashSet::new();
        loop {
            self.enter("name")?;
            if lean_box0(&cursor) {
                break;
            }
            if cursor.is_scalar() {
                return Err(malformed("name", "a tagged scalar is not a name object"));
            }
            if !seen.insert(cursor.identity_token()) {
                return Err(malformed("name", "name graph is cyclic"));
            }
            match cursor.obj_tag() as u8 {
                TAG_NAME_ANONYMOUS => {
                    ctor_fields(&cursor, 0, "name")?;
                    break;
                }
                TAG_NAME_STR | TAG_NAME_NUM => {
                    // Name.num also supports its existing inline-component
                    // encoding, with one parent pointer instead of two fields.
                    if cursor.obj_tag() as u8 != TAG_NAME_NUM || cursor.header().other != 1 {
                        ctor_fields(&cursor, 2, "name")?;
                    }
                    chain.push(cursor.clone_ref());
                    cursor = ctor_field(&cursor, 0, "name")?;
                }
                other => {
                    return Err(ConvertError::UnsupportedConstructor {
                        family: "name",
                        tag: other,
                    });
                }
            }
        }
        let mut name = Name::anonymous();
        for obj in chain.into_iter().rev() {
            name = match obj.obj_tag() as u8 {
                TAG_NAME_STR => {
                    let text = self.string(&ctor_field(&obj, 1, "name")?)?;
                    Name::str(name, text)
                }
                TAG_NAME_NUM => {
                    let header = obj.header();
                    let component = if header.other >= 2 {
                        // Lean: (pre : Name) (i : Nat) plus a cached hash scalar.
                        nat_u64(&ctor_field(&obj, 1, "name")?, "name")?
                    } else {
                        // Convert subset: one child plus an inline u64. Offset 0
                        // is the parent pointer; `ctor_scalar_u64` measures from
                        // obj_cptr and requires `offset >= other * 8`.
                        ctor_u64(&obj, 8, "name")?
                    };
                    Name::num(name, component)
                }
                _ => unreachable!("only str/num were chained"),
            };
            check_name_hash(&obj, &name)?;
        }
        Ok(name)
    }

    fn project_level_graph(&mut self, root: &Obj) -> Result<Level, ConvertError> {
        // Iterative post-order, keyed by identity_token: Level.depth is
        // 24-bit, so a succ tower can legally exceed the 256-frame host
        // stack that still bounds the recursive expr/name projectors.
        // A child already on the stack is a cycle in the Compat graph.
        let mut done: HashMap<usize, Level> = HashMap::new();
        let mut active = HashSet::new();
        let mut stack = vec![root.clone_ref()];
        while let Some(current) = stack.last().map(Obj::clone_ref) {
            let key = current.identity_token();
            if done.contains_key(&key) {
                stack.pop();
                continue;
            }
            if active.insert(key) {
                self.enter("level")?;
            }
            if lean_box0(&current) {
                done.insert(key, Level::zero());
                active.remove(&key);
                stack.pop();
                continue;
            }
            if current.is_scalar() {
                return Err(malformed("level", "a tagged scalar is not a level object"));
            }
            let tag = current.obj_tag() as u8;
            let child_slots: &[usize] = match tag {
                TAG_LEVEL_ZERO => &[],
                TAG_LEVEL_SUCC => &[0],
                TAG_LEVEL_MAX | TAG_LEVEL_IMAX => &[0, 1],
                TAG_LEVEL_PARAM | TAG_LEVEL_MVAR => &[],
                other => {
                    return Err(ConvertError::UnsupportedConstructor {
                        family: "level",
                        tag: other,
                    });
                }
            };
            let slots = level_lean_slots(tag).ok_or(ConvertError::UnsupportedConstructor {
                family: "level",
                tag,
            })?;
            ctor_fields(&current, slots, "level")?;
            // Pending siblings are not ancestors: max u (succ u) is a DAG.
            let mut pending = None;
            for &i in child_slots {
                let child = ctor_field(&current, i, "level")?;
                let child_key = child.identity_token();
                if lean_box0(&child) {
                    if let std::collections::hash_map::Entry::Vacant(slot) = done.entry(child_key) {
                        self.enter("level")?;
                        slot.insert(Level::zero());
                    }
                    continue;
                }
                if done.contains_key(&child_key) {
                    continue;
                }
                if active.contains(&child_key) {
                    return Err(malformed("level", "level graph is cyclic"));
                }
                pending = Some(child);
            }
            if let Some(child) = pending {
                stack.push(child);
                continue;
            }
            let current = stack.pop().expect("the parent is still on the stack");
            let projected = match tag {
                TAG_LEVEL_ZERO => Level::zero(),
                TAG_LEVEL_SUCC => {
                    let child = ctor_field(&current, 0, "level")?;
                    let inner = done.get(&child.identity_token()).ok_or_else(|| {
                        malformed("level", "succ child was not projected before its parent")
                    })?;
                    inner
                        .clone()
                        .succ()
                        .map_err(|_| ConvertError::NativeOverflow { family: "level" })?
                }
                TAG_LEVEL_MAX => {
                    let a = ctor_field(&current, 0, "level")?;
                    let b = ctor_field(&current, 1, "level")?;
                    let left = done.get(&a.identity_token()).ok_or_else(|| {
                        malformed("level", "max left was not projected before its parent")
                    })?;
                    let right = done.get(&b.identity_token()).ok_or_else(|| {
                        malformed("level", "max right was not projected before its parent")
                    })?;
                    Level::max(left.clone(), right.clone())
                        .map_err(|_| ConvertError::NativeOverflow { family: "level" })?
                }
                TAG_LEVEL_IMAX => {
                    let a = ctor_field(&current, 0, "level")?;
                    let b = ctor_field(&current, 1, "level")?;
                    let left = done.get(&a.identity_token()).ok_or_else(|| {
                        malformed("level", "imax left was not projected before its parent")
                    })?;
                    let right = done.get(&b.identity_token()).ok_or_else(|| {
                        malformed("level", "imax right was not projected before its parent")
                    })?;
                    Level::imax(left.clone(), right.clone())
                        .map_err(|_| ConvertError::NativeOverflow { family: "level" })?
                }
                TAG_LEVEL_PARAM => {
                    let name = self.name(&ctor_field(&current, 0, "level")?)?;
                    Level::param(name)
                }
                TAG_LEVEL_MVAR => {
                    let name = self.name(&ctor_field(&current, 0, "level")?)?;
                    Level::mvar(LMVarId(name))
                }
                _ => unreachable!("tag classified above"),
            };
            check_level_data(&current, &projected)?;
            active.remove(&key);
            done.insert(key, projected);
        }
        done.get(&root.identity_token())
            .cloned()
            .ok_or_else(|| malformed("level", "level was not projected"))
    }

    /// Project a borrowed Compat `Literal` (a natural or a string), counted
    /// against the same node budget as every other projection. Data only, as
    /// [`Self::project_name`].
    pub fn project_literal(&mut self, obj: &Obj) -> Result<Literal, ConvertError> {
        self.enter("literal")?;
        self.literal(obj)
    }

    fn literal(&mut self, obj: &Obj) -> Result<Literal, ConvertError> {
        if obj.is_scalar() {
            return Err(malformed(
                "literal",
                "a tagged scalar is not a literal object",
            ));
        }
        if matches!(obj.obj_tag() as u8, TAG_LIT_NAT | TAG_LIT_STR) {
            ctor_fields(obj, 1, "literal")?;
        }
        match obj.obj_tag() as u8 {
            TAG_LIT_NAT => {
                let payload = ctor_field(obj, 0, "literal")?;
                if payload.is_scalar() {
                    Ok(Literal::Nat(NatLit::from_u64(payload.unbox() as u64)))
                } else if payload.obj_tag() != usize::from(abi::TAG_MPZ) {
                    // `mpz_view` asserts the mpz tag. A string or ctor
                    // payload is a malformed Nat, not an invariant failure.
                    Err(malformed(
                        "literal",
                        "a non-scalar Nat payload must be an mpz object",
                    ))
                } else {
                    let Some((_alloc, size, limbs)) = payload.try_mpz_view() else {
                        return Err(malformed("literal", "mpz header is inconsistent"));
                    };
                    // `try_mpz_view` is `(alloc, size, limbs)`. `alloc` is
                    // always non-negative; the sign lives in `size`.
                    if size < 0 {
                        return Err(malformed("literal", "a natural literal is negative"));
                    }
                    let live = usize::try_from(size).map_err(|_| {
                        malformed("literal", "mpz size field exceeds the limb span")
                    })?;
                    if live > limbs.len() {
                        return Err(malformed("literal", "mpz size field exceeds the limb span"));
                    }
                    self.copy_bytes("literal", live.saturating_mul(std::mem::size_of::<u64>()))?;
                    Ok(Literal::Nat(NatLit::from_limbs_le(limbs[..live].to_vec())))
                }
            }
            TAG_LIT_STR => {
                let text = self.string(&ctor_field(obj, 0, "literal")?)?;
                Ok(Literal::Str(text))
            }
            other => Err(ConvertError::UnsupportedConstructor {
                family: "literal",
                tag: other,
            }),
        }
    }

    fn level_list(&mut self, obj: &Obj) -> Result<Vec<Level>, ConvertError> {
        let mut out = Vec::new();
        let mut cursor = obj.clone_ref();
        loop {
            self.enter("level-list")?;
            if lean_box0(&cursor) {
                return Ok(out);
            }
            if cursor.is_scalar() {
                return Err(malformed("level-list", "the list ends in a scalar"));
            }
            match cursor.obj_tag() as u8 {
                TAG_LIST_NIL => {
                    ctor_fields(&cursor, 0, "level-list")?;
                    return Ok(out);
                }
                TAG_LIST_CONS => {
                    ctor_fields(&cursor, 2, "level-list")?;
                    out.push(self.level(&ctor_field(&cursor, 0, "level-list")?)?);
                    cursor = ctor_field(&cursor, 1, "level-list")?;
                }
                other => {
                    return Err(ConvertError::UnsupportedConstructor {
                        family: "level-list",
                        tag: other,
                    });
                }
            }
        }
    }

    fn kvmap(&mut self, obj: &Obj) -> Result<KVMap, ConvertError> {
        // KVMap is a structure erased to its entry list. Duplicate keys are
        // legal and preserved (the pin's `from_entries` / `KVMap.mk`).
        let mut entries = Vec::new();
        let mut cursor = obj.clone_ref();
        loop {
            self.enter("kvmap")?;
            if lean_box0(&cursor) {
                return Ok(KVMap::from_entries(entries));
            }
            if cursor.is_scalar() {
                return Err(malformed("kvmap", "the list ends in a scalar"));
            }
            match cursor.obj_tag() as u8 {
                TAG_LIST_NIL => {
                    ctor_fields(&cursor, 0, "kvmap")?;
                    return Ok(KVMap::from_entries(entries));
                }
                TAG_LIST_CONS => {
                    ctor_fields(&cursor, 2, "kvmap")?;
                    let pair = ctor_field(&cursor, 0, "kvmap")?;
                    if pair.is_scalar() || pair.obj_tag() as u8 != 0 || pair.header().other != 2 {
                        return Err(malformed("kvmap", "expected a Name × DataValue pair"));
                    }
                    let key = self.name(&ctor_field(&pair, 0, "kvmap")?)?;
                    let value = self.data_value(&ctor_field(&pair, 1, "kvmap")?)?;
                    entries.push((key, value));
                    cursor = ctor_field(&cursor, 1, "kvmap")?;
                }
                other => {
                    return Err(ConvertError::UnsupportedConstructor {
                        family: "kvmap",
                        tag: other,
                    });
                }
            }
        }
    }

    fn data_value(&mut self, obj: &Obj) -> Result<DataValue, ConvertError> {
        if obj.is_scalar() {
            return Err(malformed(
                "data-value",
                "a tagged scalar is not a DataValue object",
            ));
        }
        if matches!(
            obj.obj_tag() as u8,
            TAG_DV_STRING | TAG_DV_NAME | TAG_DV_NAT | TAG_DV_INT | TAG_DV_SYNTAX
        ) {
            ctor_fields(obj, 1, "data-value")?;
        }
        match obj.obj_tag() as u8 {
            TAG_DV_STRING => {
                let text = self.string(&ctor_field(obj, 0, "data-value")?)?;
                Ok(DataValue::OfString(text))
            }
            TAG_DV_BOOL => {
                if obj.header().other != 0 {
                    return Err(malformed("data-value", "ofBool has no object fields"));
                }
                match ctor_u64(obj, 0, "data-value")? as u8 {
                    0 => Ok(DataValue::OfBool(false)),
                    1 => Ok(DataValue::OfBool(true)),
                    _ => Err(malformed("data-value", "noncanonical Bool")),
                }
            }
            TAG_DV_NAME => {
                let name = self.name(&ctor_field(obj, 0, "data-value")?)?;
                Ok(DataValue::OfName(name))
            }
            TAG_DV_NAT => {
                let n = nat_u64(&ctor_field(obj, 0, "data-value")?, "data-value")?;
                Ok(DataValue::OfNat(n))
            }
            TAG_DV_INT => {
                let value = int_i64(&ctor_field(obj, 0, "data-value")?, "data-value")?;
                Ok(DataValue::OfInt(value))
            }
            TAG_DV_SYNTAX => {
                // Olean stores a scalar-or-offset handle when the payload is
                // not a live Syntax tree. A constructor child is a real
                // Syntax object; this membrane has no arena, so that stays
                // a typed subset refusal rather than a fabricated handle.
                let payload = ctor_field(obj, 0, "data-value")?;
                if payload.is_scalar()
                    || (!payload.is_scalar() && payload.obj_tag() == usize::from(abi::TAG_MPZ))
                {
                    Ok(DataValue::OfSyntax(SyntaxHandle(nat_u64(
                        &payload,
                        "data-value",
                    )?)))
                } else {
                    Err(ConvertError::UnsupportedConstructor {
                        family: "data-value",
                        tag: TAG_DV_SYNTAX,
                    })
                }
            }
            other => Err(ConvertError::UnsupportedConstructor {
                family: "data-value",
                tag: other,
            }),
        }
    }

    fn string(&mut self, obj: &Obj) -> Result<String, ConvertError> {
        if obj.is_scalar() {
            return Err(malformed(
                "string",
                "a tagged scalar is not a string object",
            ));
        }
        if obj.obj_tag() != usize::from(abi::TAG_STRING) {
            // The borrowed string view refuses a non-string. Name.str's second
            // child being a ctor is a malformed name, not a panic.
            return Err(malformed("string", "expected a string object"));
        }
        // The view is `(m_size, m_capacity, m_length, bytes-with-NUL)`.
        // `m_length` is the UTF-8 scalar count, the same field
        // `lean_string_length` boxes. Slicing the buffer with it treats
        // "héllo" (5 scalars, 6 payload bytes) as a 5-byte string and
        // silently drops the last character — or splits a multi-byte
        // scalar and fails UTF-8. The payload is `m_size - 1` bytes.
        // Borrow first, then charge before copying or walking the UTF-8.
        // A Name component and a literal share this aggregate allowance.
        let Some((size, _, length, bytes)) = obj.try_borrow_string_view() else {
            return Err(malformed("string", "hostile or inconsistent string header"));
        };
        self.copy_bytes("string", size - 1)?;
        let content = std::str::from_utf8(&bytes[..size - 1])
            .map_err(|_| malformed("string", "invalid UTF-8"))?;
        if content.chars().count() != length {
            return Err(malformed(
                "string",
                "m_length is not the UTF-8 scalar count",
            ));
        }
        Ok(content.to_owned())
    }
}

/// Inject a native Expr back into fresh Compat objects (the injection
/// declaration: the result owns its own references; the heap is untouched).
pub fn inject_expr(heap: &NativeHeap, handle: NativeHandle<Expr>) -> Result<Obj, ConvertError> {
    let expr = heap.get(handle).map_err(ConvertError::NativeHeap)?;
    inject_expr_value(expr)
}

/// Inject a native universe level into owned Compat objects, retaining its
/// constructor structure and the pin's computed data words.
pub fn inject_level(heap: &NativeHeap, handle: NativeHandle<Level>) -> Result<Obj, ConvertError> {
    let level = heap.get(handle).map_err(ConvertError::NativeHeap)?;
    inject_level_value(level)
}

fn inject_expr_value(expr: &Expr) -> Result<Obj, ConvertError> {
    // Iterative post-order: a 400-deep app nest is a legal native value,
    // and the recursive form overflowed at the host-stack ceiling that
    // used to bound every convert walk (FL-INV-07). Native Exprs are
    // acyclic, so the memo is sharing, not cycle detection.
    let mut done: HashMap<Expr, Obj> = HashMap::new();
    let mut stack = vec![(expr.clone(), false)];
    while let Some((current, exit)) = stack.pop() {
        if done.contains_key(&current) {
            continue;
        }
        if !exit {
            stack.push((current.clone(), true));
            match current.node() {
                ExprNode::App { f, a } => {
                    stack.push((a.clone(), false));
                    stack.push((f.clone(), false));
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push((body.clone(), false));
                    stack.push((binder_type.clone(), false));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    stack.push((body.clone(), false));
                    stack.push((value.clone(), false));
                    stack.push((type_.clone(), false));
                }
                ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                    stack.push((inner.clone(), false));
                }
                ExprNode::BVar { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Const { .. }
                | ExprNode::Lit { .. } => {}
            }
            continue;
        }
        let data_bytes = current.data().0.to_le_bytes();
        let object = match current.node() {
            ExprNode::BVar { idx } => Obj::mk_ctor(
                TAG_EXPR_BVAR,
                vec![inject_nat(u64::from(*idx))],
                &data_bytes,
            ),
            ExprNode::FVar { id } => {
                Obj::mk_ctor(TAG_EXPR_FVAR, vec![inject_name(&id.0)], &data_bytes)
            }
            ExprNode::Sort { level } => {
                Obj::mk_ctor(TAG_EXPR_SORT, vec![inject_level_value(level)?], &data_bytes)
            }
            ExprNode::Const { name, levels } => Obj::mk_ctor(
                TAG_EXPR_CONST,
                vec![inject_name(name), inject_level_list(levels)?],
                &data_bytes,
            ),
            ExprNode::App { f, a } => {
                let left = done
                    .get(f)
                    .ok_or_else(|| malformed("expr", "app function was not encoded"))?;
                let right = done
                    .get(a)
                    .ok_or_else(|| malformed("expr", "app argument was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_APP,
                    vec![left.clone_ref(), right.clone_ref()],
                    &data_bytes,
                )
            }
            ExprNode::Lit { literal } => {
                Obj::mk_ctor(TAG_EXPR_LIT, vec![inject_literal(literal)], &data_bytes)
            }
            ExprNode::MVar { id } => {
                Obj::mk_ctor(TAG_EXPR_MVAR, vec![inject_name(&id.0)], &data_bytes)
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = done
                    .get(binder_type)
                    .ok_or_else(|| malformed("expr", "lam binder type was not encoded"))?;
                let inner = done
                    .get(body)
                    .ok_or_else(|| malformed("expr", "lam body was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_LAM,
                    vec![inject_name(binder_name), ty.clone_ref(), inner.clone_ref()],
                    &data_and_u8(current.data().0, binder_info.to_u64() as u8),
                )
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = done
                    .get(binder_type)
                    .ok_or_else(|| malformed("expr", "forall binder type was not encoded"))?;
                let inner = done
                    .get(body)
                    .ok_or_else(|| malformed("expr", "forall body was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_FORALL,
                    vec![inject_name(binder_name), ty.clone_ref(), inner.clone_ref()],
                    &data_and_u8(current.data().0, binder_info.to_u64() as u8),
                )
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let ty = done
                    .get(type_)
                    .ok_or_else(|| malformed("expr", "let type was not encoded"))?;
                let val = done
                    .get(value)
                    .ok_or_else(|| malformed("expr", "let value was not encoded"))?;
                let inner = done
                    .get(body)
                    .ok_or_else(|| malformed("expr", "let body was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_LET,
                    vec![
                        inject_name(decl_name),
                        ty.clone_ref(),
                        val.clone_ref(),
                        inner.clone_ref(),
                    ],
                    &data_and_u8(current.data().0, u8::from(*non_dep)),
                )
            }
            ExprNode::MData { data, expr: inner } => {
                let child = done
                    .get(inner)
                    .ok_or_else(|| malformed("expr", "mdata child was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_MDATA,
                    vec![inject_kvmap(data)?, child.clone_ref()],
                    &data_bytes,
                )
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let child = done
                    .get(inner)
                    .ok_or_else(|| malformed("expr", "proj child was not encoded"))?;
                Obj::mk_ctor(
                    TAG_EXPR_PROJ,
                    vec![
                        inject_name(struct_name),
                        inject_nat(*idx),
                        child.clone_ref(),
                    ],
                    &data_bytes,
                )
            }
        };
        done.insert(current, object);
    }
    done.get(expr)
        .map(Obj::clone_ref)
        .ok_or_else(|| malformed("expr", "expr was not encoded"))
}

/// Build a fresh Compat Name through the converter membrane. The caller owns
/// the returned graph; no declaration authority is created by this encoding.
pub fn inject_name(name: &Name) -> Obj {
    // Iterative on the parent chain: a 400-component Name is a legal
    // native value, and the recursive form blew the host stack the same
    // way the pre-bound projector did (FL-INV-07).
    if name.is_anonymous() {
        // Lean boxes a 0-field ctor as `lean_box(0)`. Olean write uses
        // the same encoding; a heap ctor tag 0 is convert-private and
        // would not survive a Lean-true Name walk.
        return Obj::mk_nat(0);
    }
    let mut chain = Vec::new();
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        chain.push(cursor.clone());
        cursor = cursor.parent();
    }
    let mut current = Obj::mk_nat(0);
    for component in chain.into_iter().rev() {
        current = match component.leaf_view() {
            fln_core::name::LeafView::Str(text) => Obj::mk_ctor(
                TAG_NAME_STR,
                vec![current, Obj::mk_string(text)],
                &component.hash().to_le_bytes(),
            ),
            fln_core::name::LeafView::Num(component_num) => Obj::mk_ctor(
                TAG_NAME_NUM,
                vec![current, inject_nat(component_num)],
                &component.hash().to_le_bytes(),
            ),
            fln_core::name::LeafView::Anonymous => {
                unreachable!("parent is anonymous but leaf is not")
            }
        };
    }
    current
}

fn inject_level_value(level: &Level) -> Result<Obj, ConvertError> {
    // Iterative post-order: Level.depth is 24-bit, so a succ tower can
    // legally exceed the 256-frame host-stack ceiling that used to bound
    // every convert walk.
    let mut done: HashMap<Level, Obj> = HashMap::new();
    let mut stack = vec![(level.clone(), false)];
    while let Some((current, exit)) = stack.pop() {
        if done.contains_key(&current) {
            continue;
        }
        if !exit {
            stack.push((current.clone(), true));
            match current.view() {
                fln_core::level::LevelView::Zero
                | fln_core::level::LevelView::Param(_)
                | fln_core::level::LevelView::MVar(_) => {}
                fln_core::level::LevelView::Succ(child) => stack.push((child.clone(), false)),
                fln_core::level::LevelView::Max(a, b) | fln_core::level::LevelView::IMax(a, b) => {
                    stack.push((b.clone(), false));
                    stack.push((a.clone(), false));
                }
            }
            continue;
        }
        let data = current.data().0.to_le_bytes();
        let object = match current.view() {
            fln_core::level::LevelView::Zero => Obj::mk_nat(0),
            fln_core::level::LevelView::Succ(child) => {
                let inner = done.get(child).ok_or_else(|| {
                    malformed("level", "succ child was not encoded before its parent")
                })?;
                Obj::mk_ctor(TAG_LEVEL_SUCC, vec![inner.clone_ref()], &data)
            }
            fln_core::level::LevelView::Max(a, b) => {
                let left = done
                    .get(a)
                    .ok_or_else(|| malformed("level", "max left was not encoded"))?;
                let right = done
                    .get(b)
                    .ok_or_else(|| malformed("level", "max right was not encoded"))?;
                Obj::mk_ctor(
                    TAG_LEVEL_MAX,
                    vec![left.clone_ref(), right.clone_ref()],
                    &data,
                )
            }
            fln_core::level::LevelView::IMax(a, b) => {
                let left = done
                    .get(a)
                    .ok_or_else(|| malformed("level", "imax left was not encoded"))?;
                let right = done
                    .get(b)
                    .ok_or_else(|| malformed("level", "imax right was not encoded"))?;
                Obj::mk_ctor(
                    TAG_LEVEL_IMAX,
                    vec![left.clone_ref(), right.clone_ref()],
                    &data,
                )
            }
            fln_core::level::LevelView::Param(name) => {
                Obj::mk_ctor(TAG_LEVEL_PARAM, vec![inject_name(name)], &data)
            }
            fln_core::level::LevelView::MVar(id) => {
                Obj::mk_ctor(TAG_LEVEL_MVAR, vec![inject_name(&id.0)], &data)
            }
        };
        done.insert(current, object);
    }
    done.get(level)
        .map(Obj::clone_ref)
        .ok_or_else(|| malformed("level", "level was not encoded"))
}

fn inject_nat(value: u64) -> Obj {
    let maximum = (usize::MAX >> 1) as u64;
    if value <= maximum {
        Obj::mk_nat(value as usize)
    } else {
        Obj::mk_mpz(&[value], false)
    }
}

fn inject_literal(literal: &Literal) -> Obj {
    match literal {
        Literal::Nat(nat) => {
            // Tagged small Nats are `n << 1 | 1`, so the ceiling is
            // `usize::MAX >> 1`, not `usize::MAX`. A single limb of 2^63
            // is a well-formed NatLit; `mk_nat` asserts below that
            // ceiling and would panic — which this membrane forbids.
            // Zero is the empty limb vector and must stay a scalar, not
            // an mpz object.
            let payload = match nat.to_u64() {
                Some(scalar) => inject_nat(scalar),
                None => Obj::mk_mpz(nat.limbs_le(), false),
            };
            Obj::mk_ctor(TAG_LIT_NAT, vec![payload], &[])
        }
        Literal::Str(text) => Obj::mk_ctor(TAG_LIT_STR, vec![Obj::mk_string(text)], &[]),
    }
}

fn inject_level_list(levels: &[Level]) -> Result<Obj, ConvertError> {
    let mut out = Obj::mk_nat(0);
    for level in levels.iter().rev() {
        out = Obj::mk_ctor(TAG_LIST_CONS, vec![inject_level_value(level)?, out], &[]);
    }
    Ok(out)
}

fn inject_kvmap(map: &KVMap) -> Result<Obj, ConvertError> {
    let mut out = Obj::mk_nat(0);
    for (key, value) in map.entries().iter().rev() {
        let pair = Obj::mk_ctor(0, vec![inject_name(key), inject_data_value(value)?], &[]);
        out = Obj::mk_ctor(TAG_LIST_CONS, vec![pair, out], &[]);
    }
    Ok(out)
}

fn inject_data_value(value: &DataValue) -> Result<Obj, ConvertError> {
    match value {
        DataValue::OfString(text) => {
            Ok(Obj::mk_ctor(TAG_DV_STRING, vec![Obj::mk_string(text)], &[]))
        }
        DataValue::OfBool(flag) => Ok(Obj::mk_ctor(TAG_DV_BOOL, Vec::new(), &[u8::from(*flag)])),
        DataValue::OfName(name) => Ok(Obj::mk_ctor(TAG_DV_NAME, vec![inject_name(name)], &[])),
        DataValue::OfNat(n) => Ok(Obj::mk_ctor(TAG_DV_NAT, vec![inject_nat(*n)], &[])),
        DataValue::OfInt(value) => Ok(Obj::mk_ctor(TAG_DV_INT, vec![Obj::mk_int(*value)], &[])),
        DataValue::OfSyntax(SyntaxHandle(handle)) => {
            Ok(Obj::mk_ctor(TAG_DV_SYNTAX, vec![inject_nat(*handle)], &[]))
        }
    }
}
