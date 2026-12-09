//! Immutable constant environment for the independent checker.
//!
//! This is intentionally not an adapter over `fln-env`. It preserves the
//! common declaration header needed by checker-owned typing and the optional
//! theorem, opaque, or definition body needed by admission while using a
//! separate immutable map, separate validation, and separate resource
//! taxonomy. Construction is failure-atomic: only a completely validated
//! environment is published.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use crate::wire::{
    ExprId, ExprNode, LevelId, LevelNode, NamePart, WireExpr, WireName, expression_owned_units,
    level_owned_units,
};

/// The three reducibility-hint shapes carried by a Lean definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl ReducibilityHint {
    /// Height used by KR-309. Abbreviations are selected eagerly; opaque hints
    /// remain ordinary safe definitions with the minimum height.
    pub const fn delta_height(self) -> u32 {
        match self {
            ReducibilityHint::Opaque => 0,
            ReducibilityHint::Abbrev => u32::MAX,
            ReducibilityHint::Regular(height) => height,
        }
    }

    /// Pin-aligned reducibility priority (`declaration.cpp:compare`):
    /// `Opaque < Regular(0) < Regular(1) < ... < Abbrev`.
    pub const fn delta_priority(self) -> (u8, u32) {
        match self {
            ReducibilityHint::Opaque => (0, 0),
            ReducibilityHint::Regular(height) => (1, height),
            ReducibilityHint::Abbrev => (2, 0),
        }
    }
}

/// The declaration family carried by one constant header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantKind {
    Axiom,
    Theorem,
    Opaque,
    Definition,
    Inductive,
    Constructor,
    Recursor,
    Quotient,
}

/// Unsafe quarantine is common declaration metadata, independent of whether a
/// constant has a definition body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantSafety {
    Safe,
    Unsafe,
}

/// Definition safety is schema, not an admission decision. Delta reduction
/// unfolds a body only where the declaration being checked may reference it
/// (see [`ConstantDeclaration::delta_body_in`]); retaining all three forms
/// prevents the environment boundary from erasing that distinction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum DefinitionSafety {
    Unsafe,
    #[default]
    Safe,
    Partial,
}

/// Checker-owned metadata for an inductive type row.
///
/// These are schema facts decoded independently from the canonical wire object;
/// retaining them is what lets block admission check more than the common
/// constant header without importing `fln-env` or `fln-kernel`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveDeclaration {
    num_parameters: u32,
    num_indices: u32,
    mutual: Vec<WireName>,
    constructors: Vec<WireName>,
    num_nested: u32,
    recursive: bool,
    reflexive: bool,
}

impl InductiveDeclaration {
    pub fn new(
        num_parameters: u32,
        num_indices: u32,
        mutual: Vec<WireName>,
        constructors: Vec<WireName>,
        num_nested: u32,
        recursive: bool,
        reflexive: bool,
    ) -> Self {
        Self {
            num_parameters,
            num_indices,
            mutual,
            constructors,
            num_nested,
            recursive,
            reflexive,
        }
    }

    pub const fn num_parameters(&self) -> u32 {
        self.num_parameters
    }

    pub const fn num_indices(&self) -> u32 {
        self.num_indices
    }

    pub fn mutual(&self) -> &[WireName] {
        &self.mutual
    }

    pub fn constructors(&self) -> &[WireName] {
        &self.constructors
    }

    pub const fn num_nested(&self) -> u32 {
        self.num_nested
    }

    pub const fn is_recursive(&self) -> bool {
        self.recursive
    }

    pub const fn is_reflexive(&self) -> bool {
        self.reflexive
    }
}

/// Checker-owned metadata for one constructor row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstructorDeclaration {
    inductive: WireName,
    index: u32,
    num_parameters: u32,
    num_fields: u32,
}

impl ConstructorDeclaration {
    pub fn new(inductive: WireName, index: u32, num_parameters: u32, num_fields: u32) -> Self {
        Self {
            inductive,
            index,
            num_parameters,
            num_fields,
        }
    }

    pub fn inductive(&self) -> &WireName {
        &self.inductive
    }

    pub const fn index(&self) -> u32 {
        self.index
    }

    pub const fn num_parameters(&self) -> u32 {
        self.num_parameters
    }

    pub const fn num_fields(&self) -> u32 {
        self.num_fields
    }
}

/// One checker-owned recursor reduction rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecursorRule {
    constructor: WireName,
    num_fields: u32,
    rhs: WireExpr,
}

impl RecursorRule {
    pub fn new(constructor: WireName, num_fields: u32, rhs: WireExpr) -> Self {
        Self {
            constructor,
            num_fields,
            rhs,
        }
    }

    pub fn constructor(&self) -> &WireName {
        &self.constructor
    }

    pub const fn num_fields(&self) -> u32 {
        self.num_fields
    }

    pub fn rhs(&self) -> &WireExpr {
        &self.rhs
    }
}

/// Checker-owned metadata for one recursor row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecursorDeclaration {
    mutual: Vec<WireName>,
    num_parameters: u32,
    num_indices: u32,
    num_motives: u32,
    num_minors: u32,
    rules: Vec<RecursorRule>,
    k: bool,
}

impl RecursorDeclaration {
    pub fn new(
        mutual: Vec<WireName>,
        num_parameters: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: Vec<RecursorRule>,
        k: bool,
    ) -> Self {
        Self {
            mutual,
            num_parameters,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        }
    }

    pub fn mutual(&self) -> &[WireName] {
        &self.mutual
    }

    pub const fn num_parameters(&self) -> u32 {
        self.num_parameters
    }

    pub const fn num_indices(&self) -> u32 {
        self.num_indices
    }

    pub const fn num_motives(&self) -> u32 {
        self.num_motives
    }

    pub const fn num_minors(&self) -> u32 {
        self.num_minors
    }

    pub fn rules(&self) -> &[RecursorRule] {
        &self.rules
    }

    pub const fn k(&self) -> bool {
        self.k
    }
}

/// The four fixed quotient declarations from the pinned primitive initializer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuotientKind {
    Type,
    Constructor,
    Lift,
    Induction,
}

/// Optional definition-specific payload stored behind the common header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinitionBody {
    value: WireExpr,
    hint: ReducibilityHint,
    safety: DefinitionSafety,
    mutual: Vec<WireName>,
}

impl DefinitionBody {
    pub fn new(
        value: WireExpr,
        hint: ReducibilityHint,
        safety: DefinitionSafety,
        mutual: Vec<WireName>,
    ) -> DefinitionBody {
        DefinitionBody {
            value,
            hint,
            safety,
            mutual,
        }
    }

    pub fn value(&self) -> &WireExpr {
        &self.value
    }

    pub const fn hint(&self) -> ReducibilityHint {
        self.hint
    }

    pub const fn safety(&self) -> DefinitionSafety {
        self.safety
    }

    pub fn mutual(&self) -> &[WireName] {
        &self.mutual
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstantBody {
    Definition(DefinitionBody),
    Theorem {
        value: WireExpr,
        mutual: Vec<WireName>,
    },
    /// Theorem whose proof body was intentionally elided by header-only base
    /// projection; WHNF delta raises `MissingTheoremBody` for on-demand hydration,
    /// whereas `ConstantDeclaration::header(..., ConstantKind::Theorem, ...)`
    /// (`body: None`) remains an ordinary stuck header.
    ElidedTheorem,
    Opaque {
        value: WireExpr,
        mutual: Vec<WireName>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstantMetadata {
    None,
    Inductive(InductiveDeclaration),
    Constructor(ConstructorDeclaration),
    Recursor(RecursorDeclaration),
    Quotient(QuotientKind),
}

impl ConstantBody {
    fn value(&self) -> Option<&WireExpr> {
        match self {
            Self::Definition(body) => Some(body.value()),
            Self::Theorem { value, .. } | Self::Opaque { value, .. } => Some(value),
            Self::ElidedTheorem => None,
        }
    }

    fn mutual(&self) -> Option<&[WireName]> {
        match self {
            Self::Definition(body) => Some(body.mutual()),
            Self::Theorem { mutual, .. } | Self::Opaque { mutual, .. } => Some(mutual),
            Self::ElidedTheorem => None,
        }
    }
}

/// One constant declaration. Typing and admission share this header;
/// definitions, theorems, and opaques have distinct body shapes; inductive,
/// constructor, recursor, and quotient rows retain their block metadata; and
/// deliberately header-only declarations never receive a fabricated value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantDeclaration {
    level_parameters: Vec<WireName>,
    type_: WireExpr,
    kind: ConstantKind,
    safety: ConstantSafety,
    body: Option<ConstantBody>,
    metadata: ConstantMetadata,
}

impl ConstantDeclaration {
    pub fn header(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        kind: ConstantKind,
        safety: ConstantSafety,
    ) -> ConstantDeclaration {
        ConstantDeclaration {
            level_parameters,
            type_,
            kind,
            safety,
            body: None,
            metadata: ConstantMetadata::None,
        }
    }

    pub fn definition(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        safety: ConstantSafety,
        definition: DefinitionBody,
    ) -> ConstantDeclaration {
        ConstantDeclaration {
            level_parameters,
            type_,
            kind: ConstantKind::Definition,
            safety,
            body: Some(ConstantBody::Definition(definition)),
            metadata: ConstantMetadata::None,
        }
    }

    pub fn theorem(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        value: WireExpr,
        mutual: Vec<WireName>,
    ) -> ConstantDeclaration {
        ConstantDeclaration {
            level_parameters,
            type_,
            kind: ConstantKind::Theorem,
            safety: ConstantSafety::Safe,
            body: Some(ConstantBody::Theorem { value, mutual }),
            metadata: ConstantMetadata::None,
        }
    }

    pub fn opaque(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        safety: ConstantSafety,
        value: WireExpr,
        mutual: Vec<WireName>,
    ) -> ConstantDeclaration {
        ConstantDeclaration {
            level_parameters,
            type_,
            kind: ConstantKind::Opaque,
            safety,
            body: Some(ConstantBody::Opaque { value, mutual }),
            metadata: ConstantMetadata::None,
        }
    }

    pub fn inductive(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        safety: ConstantSafety,
        metadata: InductiveDeclaration,
    ) -> Self {
        Self {
            level_parameters,
            type_,
            kind: ConstantKind::Inductive,
            safety,
            body: None,
            metadata: ConstantMetadata::Inductive(metadata),
        }
    }

    pub fn constructor(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        safety: ConstantSafety,
        metadata: ConstructorDeclaration,
    ) -> Self {
        Self {
            level_parameters,
            type_,
            kind: ConstantKind::Constructor,
            safety,
            body: None,
            metadata: ConstantMetadata::Constructor(metadata),
        }
    }

    pub fn recursor(
        level_parameters: Vec<WireName>,
        type_: WireExpr,
        safety: ConstantSafety,
        metadata: RecursorDeclaration,
    ) -> Self {
        Self {
            level_parameters,
            type_,
            kind: ConstantKind::Recursor,
            safety,
            body: None,
            metadata: ConstantMetadata::Recursor(metadata),
        }
    }

    pub fn quotient(level_parameters: Vec<WireName>, type_: WireExpr, kind: QuotientKind) -> Self {
        Self {
            level_parameters,
            type_,
            kind: ConstantKind::Quotient,
            safety: ConstantSafety::Safe,
            body: None,
            metadata: ConstantMetadata::Quotient(kind),
        }
    }

    pub fn level_parameters(&self) -> &[WireName] {
        &self.level_parameters
    }

    pub fn type_(&self) -> &WireExpr {
        &self.type_
    }

    pub const fn kind(&self) -> ConstantKind {
        self.kind
    }

    pub const fn safety(&self) -> ConstantSafety {
        self.safety
    }

    pub fn definition_body(&self) -> Option<&DefinitionBody> {
        match self.body.as_ref() {
            Some(ConstantBody::Definition(body)) => Some(body),
            Some(
                ConstantBody::Theorem { .. }
                | ConstantBody::ElidedTheorem
                | ConstantBody::Opaque { .. },
            )
            | None => None,
        }
    }

    /// Return the value carried by any body-bearing declaration kind.
    pub fn body_value(&self) -> Option<&WireExpr> {
        self.body.as_ref().and_then(ConstantBody::value)
    }

    /// Whether this declaration is a theorem whose proof body was elided by
    /// header-only projection and can be hydrated on demand.
    pub fn has_elided_theorem_body(&self) -> bool {
        matches!(self.body, Some(ConstantBody::ElidedTheorem))
    }

    /// The original mutual-name metadata of a body-bearing declaration.
    /// Import-time theorem repeats preserve this list while checking their
    /// proof under a fresh scratch identity.
    pub fn body_mutual(&self) -> Option<&[WireName]> {
        self.body.as_ref().and_then(ConstantBody::mutual)
    }

    /// Return the body only when every schema dimension permits delta
    /// reduction in a safe declaration. This keeps callers from forgetting the
    /// common unsafe flag.
    pub fn delta_body(&self) -> Option<&DefinitionBody> {
        self.delta_body_in(DefinitionSafety::Safe)
    }

    /// The body lazy delta may unfold while checking a declaration of
    /// safety `scope`: exactly the definitions such a declaration may reference
    /// (KR-973). WHNF also unfolds theorems ([`Self::unfold_value_in`]). A safe declaration unfolds safe definitions, a partial one
    /// partial definitions as well, and an unsafe one any definition. The pin's
    /// `is_delta` has no safety gate at all; its reference rule is what keeps a
    /// non-safe body out of a safe declaration. Refusing delta everywhere only
    /// deferred unsafe declarations whose types need an unsafe definition
    /// unfolded, such as `Lean.mkPtrMap : PtrMap α β`.
    pub fn delta_body_in(&self, scope: DefinitionSafety) -> Option<&DefinitionBody> {
        if self.kind != ConstantKind::Definition {
            return None;
        }
        let body = self.definition_body()?;
        let referable = match (self.safety, body.safety()) {
            (ConstantSafety::Safe, DefinitionSafety::Safe) => true,
            (ConstantSafety::Safe, DefinitionSafety::Partial) => scope != DefinitionSafety::Safe,
            _ => scope == DefinitionSafety::Unsafe,
        };
        referable.then_some(body)
    }

    /// The value WHNF's delta step substitutes for this constant in a
    /// declaration of safety `scope`: a [`Self::delta_body_in`] definition's,
    /// or a theorem's. Authority, the vendored pin: `is_delta` admits what
    /// `constant_info::has_value()` admits, `is_theorem() || is_definition()`
    /// (`src/kernel/declaration.h:466`), and `inductive_reduce_rec` takes a
    /// major's full `whnf` (`src/kernel/type_checker.cpp:359`), so a recursor
    /// over a theorem application iota-reduces once the theorem unfolds:
    /// `And.rec` into `Rat` over `Rat.instEncodable._proof_1` stayed stuck here
    /// and its declaration deferred (bead fln-4o0g). Every theorem is safe, as
    /// at the pin ([`Self::theorem`]), so any scope may unfold one. Opaques stay
    /// folded: `is_delta` leaves `allow_opaque` false.
    ///
    /// Lazy delta still selects only definitions: the pin decides a pair of
    /// proofs by `is_def_eq_proof_irrel` before `lazy_delta_reduction`
    /// (`type_checker.cpp:1117`), so a theorem head never reaches its height
    /// comparison, and this checker's untyped lane defers a proof pair to the
    /// typed lane instead. (Consistent with K1, franken_lean-d17i.)
    pub fn unfold_value_in(&self, scope: DefinitionSafety) -> Option<&WireExpr> {
        match self.body.as_ref()? {
            ConstantBody::Theorem { value, .. } => Some(value),
            ConstantBody::ElidedTheorem => None,
            ConstantBody::Definition(_) | ConstantBody::Opaque { .. } => {
                self.delta_body_in(scope).map(DefinitionBody::value)
            }
        }
    }

    pub fn is_delta_unfoldable(&self) -> bool {
        self.delta_body().is_some()
    }

    pub fn inductive_metadata(&self) -> Option<&InductiveDeclaration> {
        match &self.metadata {
            ConstantMetadata::Inductive(metadata) => Some(metadata),
            _ => None,
        }
    }

    pub fn constructor_metadata(&self) -> Option<&ConstructorDeclaration> {
        match &self.metadata {
            ConstantMetadata::Constructor(metadata) => Some(metadata),
            _ => None,
        }
    }

    pub fn recursor_metadata(&self) -> Option<&RecursorDeclaration> {
        match &self.metadata {
            ConstantMetadata::Recursor(metadata) => Some(metadata),
            _ => None,
        }
    }

    pub const fn quotient_kind(&self) -> Option<QuotientKind> {
        match &self.metadata {
            ConstantMetadata::Quotient(kind) => Some(*kind),
            _ => None,
        }
    }

    /// Whether an inductive declaration's telescope terminates in a statically
    /// nonzero `Sort`, guaranteeing no term of that inductive (or partial
    /// application of its constructors) can ever inhabit `Prop`.
    pub(crate) fn inductive_result_sort_is_nonzero(&self) -> bool {
        let ty = self.type_();
        let mut id = ty.root();
        let mut budget = ty.nodes().len().saturating_add(1);
        while budget > 0 {
            budget -= 1;
            match ty.node(id) {
                Some(crate::wire::ExprNode::Forall { body, .. }) => id = *body,
                Some(crate::wire::ExprNode::Metadata { expression, .. }) => id = *expression,
                Some(crate::wire::ExprNode::Sort { level }) => {
                    return crate::universe::level_is_always_nonzero(ty.levels(), *level);
                }
                _ => return false,
            }
        }
        false
    }
}

/// One input row. The name becomes the immutable map key on successful build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantEntry {
    name: WireName,
    declaration: ConstantDeclaration,
}

impl ConstantEntry {
    pub fn new(name: WireName, declaration: ConstantDeclaration) -> ConstantEntry {
        ConstantEntry { name, declaration }
    }

    /// Construct a theorem entry whose proof body was intentionally elided by
    /// header-only base projection (`ConstantBody::ElidedTheorem`). Eager WHNF
    /// raises `WhnfStop::MissingTheoremBody` if unfolding is ever demanded.
    pub fn elided_theorem(
        name: WireName,
        level_parameters: Vec<WireName>,
        type_: WireExpr,
    ) -> ConstantEntry {
        ConstantEntry {
            name,
            declaration: ConstantDeclaration {
                level_parameters,
                type_,
                kind: ConstantKind::Theorem,
                safety: ConstantSafety::Safe,
                body: Some(ConstantBody::ElidedTheorem),
                metadata: ConstantMetadata::None,
            },
        }
    }

    pub fn name(&self) -> &WireName {
        &self.name
    }

    pub fn declaration(&self) -> &ConstantDeclaration {
        &self.declaration
    }

    fn into_parts(self) -> (WireName, ConstantDeclaration) {
        (self.name, self.declaration)
    }

    /// Retain only the header of a `Theorem` or `Opaque` entry (dropping its
    /// proof/opaque body while preserving its exact kind, safety, universe
    /// parameters, and type). Definitions, axioms, inductives, constructors,
    /// recursors, and quotients are returned unchanged.
    ///
    /// A retained header-only theorem triggers [`crate::whnf::WhnfStop::MissingTheoremBody`]
    /// if eager WHNF ever demands unfolding it, letting callers hydrate that
    /// specific theorem on demand without keeping every base proof body resident.
    pub fn into_header_if_non_definition_body(mut self) -> ConstantEntry {
        if self.declaration.body.is_some() {
            match self.declaration.kind {
                ConstantKind::Theorem => {
                    self.declaration.body = Some(ConstantBody::ElidedTheorem);
                }
                ConstantKind::Opaque => {
                    self.declaration.body = None;
                }
                _ => {}
            }
        }
        self
    }

    /// The identity of this reading of a declaration, modulo term sharing (bead
    /// `franken_lean-z8j.1.14`). Two readings of one `.olean` declaration, the one
    /// K1 judges and the checker's own, agree exactly when their digests do: every
    /// field a declaration carries is covered.
    pub fn reading_digest(&self) -> fln_hash::domain::Digest {
        use crate::reading::{BodyDigest, ConstantDigest, RecursorDigest, expr_digest};
        let declaration = &self.declaration;
        let body = match &declaration.body {
            None => BodyDigest::None,
            Some(ConstantBody::Definition(body)) => BodyDigest::Definition(
                expr_digest(&body.value),
                body.hint,
                body.safety,
                &body.mutual,
            ),
            Some(ConstantBody::Theorem { value, mutual }) => {
                BodyDigest::Theorem(expr_digest(value), mutual)
            }
            Some(ConstantBody::ElidedTheorem) => BodyDigest::None,
            Some(ConstantBody::Opaque { value, mutual }) => {
                BodyDigest::Opaque(expr_digest(value), mutual)
            }
        };
        let digest = ConstantDigest::new(
            &self.name,
            &declaration.level_parameters,
            expr_digest(&declaration.type_),
            declaration.kind,
            declaration.safety,
            body,
        );
        match &declaration.metadata {
            ConstantMetadata::None => digest.plain(),
            ConstantMetadata::Inductive(fields) => digest.inductive(fields),
            ConstantMetadata::Constructor(fields) => digest.constructor(fields),
            ConstantMetadata::Recursor(fields) => digest.recursor(
                RecursorDigest {
                    parameters: fields.num_parameters,
                    indices: fields.num_indices,
                    motives: fields.num_motives,
                    minors: fields.num_minors,
                    k: fields.k,
                    mutual: &fields.mutual,
                },
                fields
                    .rules
                    .iter()
                    .map(|rule| (&rule.constructor, rule.num_fields, expr_digest(&rule.rhs))),
            ),
            ConstantMetadata::Quotient(kind) => digest.quotient(*kind),
        }
    }
}

#[derive(Clone)]
enum ConstantNode {
    Leaf {
        hash: u64,
        name: WireName,
        declaration: Arc<ConstantDeclaration>,
    },
    Collision {
        hash: u64,
        entries: Vec<(WireName, Arc<ConstantDeclaration>)>,
    },
    Branch {
        bitmap: u64,
        children: Box<[Arc<ConstantNode>]>,
    },
}

#[inline]
fn hamt_bit(hash: u64, shift: u32) -> u64 {
    1u64 << ((hash >> shift) & 0x3F)
}

#[inline]
fn hamt_index(bitmap: u64, bit: u64) -> usize {
    (bitmap & (bit - 1)).count_ones() as usize
}

enum HamtParent<'a> {
    Replace {
        bitmap: u64,
        children: &'a [Arc<ConstantNode>],
        idx: usize,
    },
    Single {
        bit: u64,
    },
}

fn unwind_hamt(mut rebuilt: Arc<ConstantNode>, path: Vec<HamtParent<'_>>) -> Arc<ConstantNode> {
    for parent in path.into_iter().rev() {
        rebuilt = match parent {
            HamtParent::Replace {
                bitmap,
                children,
                idx,
            } => {
                let mut next = children.to_vec();
                next[idx] = rebuilt;
                Arc::new(ConstantNode::Branch {
                    bitmap,
                    children: next.into_boxed_slice(),
                })
            }
            HamtParent::Single { bit } => Arc::new(ConstantNode::Branch {
                bitmap: bit,
                children: vec![rebuilt].into_boxed_slice(),
            }),
        };
    }
    rebuilt
}

fn insert_hamt(
    node: &Option<Arc<ConstantNode>>,
    hash: u64,
    name: WireName,
    declaration: Arc<ConstantDeclaration>,
) -> Result<Option<Arc<ConstantNode>>, WireName> {
    let Some(mut current) = node.as_ref() else {
        return Ok(Some(Arc::new(ConstantNode::Leaf {
            hash,
            name,
            declaration,
        })));
    };
    let mut path: Vec<HamtParent<'_>> = Vec::new();
    let mut shift = 0u32;
    let rebuilt = loop {
        match current.as_ref() {
            ConstantNode::Branch { bitmap, children } => {
                let bit = hamt_bit(hash, shift);
                let idx = hamt_index(*bitmap, bit);
                if (*bitmap & bit) != 0 {
                    path.push(HamtParent::Replace {
                        bitmap: *bitmap,
                        children,
                        idx,
                    });
                    current = &children[idx];
                    shift += 6;
                } else {
                    let new_leaf = Arc::new(ConstantNode::Leaf {
                        hash,
                        name,
                        declaration,
                    });
                    let mut next = Vec::with_capacity(children.len() + 1);
                    next.extend_from_slice(&children[..idx]);
                    next.push(new_leaf);
                    next.extend_from_slice(&children[idx..]);
                    break Arc::new(ConstantNode::Branch {
                        bitmap: *bitmap | bit,
                        children: next.into_boxed_slice(),
                    });
                }
            }
            ConstantNode::Leaf {
                hash: existing_hash,
                name: existing_name,
                declaration: existing_decl,
            } => {
                if *existing_hash == hash && existing_name == &name {
                    return Err(name);
                }
                if *existing_hash == hash {
                    break Arc::new(ConstantNode::Collision {
                        hash: *existing_hash,
                        entries: vec![
                            (existing_name.clone(), Arc::clone(existing_decl)),
                            (name, declaration),
                        ],
                    });
                }
                while shift < 64 {
                    let existing_bit = hamt_bit(*existing_hash, shift);
                    let new_bit = hamt_bit(hash, shift);
                    if existing_bit != new_bit {
                        let new_leaf = Arc::new(ConstantNode::Leaf {
                            hash,
                            name,
                            declaration,
                        });
                        let children = if existing_bit < new_bit {
                            vec![Arc::clone(current), new_leaf]
                        } else {
                            vec![new_leaf, Arc::clone(current)]
                        };
                        return Ok(Some(unwind_hamt(
                            Arc::new(ConstantNode::Branch {
                                bitmap: existing_bit | new_bit,
                                children: children.into_boxed_slice(),
                            }),
                            path,
                        )));
                    }
                    path.push(HamtParent::Single { bit: existing_bit });
                    shift += 6;
                }
                break Arc::new(ConstantNode::Collision {
                    hash: *existing_hash,
                    entries: vec![
                        (existing_name.clone(), Arc::clone(existing_decl)),
                        (name, declaration),
                    ],
                });
            }
            ConstantNode::Collision {
                hash: existing_hash,
                entries,
            } => {
                if *existing_hash == hash {
                    if entries.iter().any(|(n, _)| n == &name) {
                        return Err(name);
                    }
                    let mut next = entries.clone();
                    next.push((name, declaration));
                    break Arc::new(ConstantNode::Collision {
                        hash,
                        entries: next,
                    });
                }
                while shift < 64 {
                    let existing_bit = hamt_bit(*existing_hash, shift);
                    let new_bit = hamt_bit(hash, shift);
                    if existing_bit != new_bit {
                        let new_leaf = Arc::new(ConstantNode::Leaf {
                            hash,
                            name,
                            declaration,
                        });
                        let children = if existing_bit < new_bit {
                            vec![Arc::clone(current), new_leaf]
                        } else {
                            vec![new_leaf, Arc::clone(current)]
                        };
                        return Ok(Some(unwind_hamt(
                            Arc::new(ConstantNode::Branch {
                                bitmap: existing_bit | new_bit,
                                children: children.into_boxed_slice(),
                            }),
                            path,
                        )));
                    }
                    path.push(HamtParent::Single { bit: existing_bit });
                    shift += 6;
                }
                if entries.iter().any(|(n, _)| n == &name) {
                    return Err(name);
                }
                let mut next = entries.clone();
                next.push((name, declaration));
                break Arc::new(ConstantNode::Collision {
                    hash: *existing_hash,
                    entries: next,
                });
            }
        }
    };
    Ok(Some(unwind_hamt(rebuilt, path)))
}

fn insert_constant(
    root: &Option<Arc<ConstantNode>>,
    name: WireName,
    declaration: Arc<ConstantDeclaration>,
) -> Result<Option<Arc<ConstantNode>>, WireName> {
    let hash = name.cached_hash();
    insert_hamt(root, hash, name, declaration)
}

fn replace_hamt(
    node: &Option<Arc<ConstantNode>>,
    hash: u64,
    name: WireName,
    declaration: Arc<ConstantDeclaration>,
) -> Result<Option<Arc<ConstantNode>>, WireName> {
    let Some(mut current) = node.as_ref() else {
        return Err(name);
    };
    let mut path: Vec<HamtParent<'_>> = Vec::new();
    let mut shift = 0u32;
    let rebuilt = loop {
        match current.as_ref() {
            ConstantNode::Leaf {
                hash: existing_hash,
                name: existing_name,
                ..
            } => {
                if *existing_hash == hash && existing_name == &name {
                    break Arc::new(ConstantNode::Leaf {
                        hash,
                        name,
                        declaration,
                    });
                }
                return Err(name);
            }
            ConstantNode::Collision {
                hash: existing_hash,
                entries,
            } => {
                if *existing_hash != hash && shift < 64 {
                    return Err(name);
                }
                let Some(pos) = entries.iter().position(|(n, _)| n == &name) else {
                    return Err(name);
                };
                let mut next = entries.clone();
                next[pos] = (name, declaration);
                break Arc::new(ConstantNode::Collision {
                    hash: *existing_hash,
                    entries: next,
                });
            }
            ConstantNode::Branch { bitmap, children } => {
                let bit = hamt_bit(hash, shift);
                if (*bitmap & bit) == 0 {
                    return Err(name);
                }
                let idx = hamt_index(*bitmap, bit);
                path.push(HamtParent::Replace {
                    bitmap: *bitmap,
                    children,
                    idx,
                });
                current = &children[idx];
                shift += 6;
            }
        }
    };
    Ok(Some(unwind_hamt(rebuilt, path)))
}

fn replace_constant(
    root: &Option<Arc<ConstantNode>>,
    name: WireName,
    declaration: Arc<ConstantDeclaration>,
) -> Result<Option<Arc<ConstantNode>>, WireName> {
    let hash = name.cached_hash();
    replace_hamt(root, hash, name, declaration)
}

fn collect_hamt<'a>(
    root: &'a ConstantNode,
    out: &mut Vec<(&'a WireName, &'a ConstantDeclaration)>,
) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            ConstantNode::Leaf {
                name, declaration, ..
            } => out.push((name, declaration.as_ref())),
            ConstantNode::Collision { entries, .. } => {
                for (name, declaration) in entries {
                    out.push((name, declaration.as_ref()));
                }
            }
            ConstantNode::Branch { children, .. } => {
                for child in children.iter() {
                    stack.push(child.as_ref());
                }
            }
        }
    }
}

/// Canonically ordered traversal over an immutable checker environment.
pub struct ConstantIter<'a> {
    inner: std::vec::IntoIter<(&'a WireName, &'a ConstantDeclaration)>,
}

impl<'a> ConstantIter<'a> {
    fn new(root: &'a Option<Arc<ConstantNode>>, len: usize) -> ConstantIter<'a> {
        let mut items = Vec::with_capacity(len);
        if let Some(node) = root.as_deref() {
            collect_hamt(node, &mut items);
        }
        items.sort_unstable_by_key(|(a, _)| *a);
        ConstantIter {
            inner: items.into_iter(),
        }
    }
}

impl<'a> Iterator for ConstantIter<'a> {
    type Item = (&'a WireName, &'a ConstantDeclaration);

    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl DoubleEndedIterator for ConstantIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.inner.next_back()
    }
}

impl ExactSizeIterator for ConstantIter<'_> {}

/// Persistent, deterministic name resolution for checker-owned constants.
///
/// Each successful extension path-copies only one HAMT path;
/// prior snapshots and every untouched declaration remain shared by `Arc`.
#[derive(Clone, Default)]
pub struct ConstantEnvironment {
    constants: Option<Arc<ConstantNode>>,
    len: usize,
    /// Names occurring as free variables in any constant's type or body, kept
    /// incrementally so fresh local names can avoid them without walking every
    /// constant for every declaration. Empty whenever the constants are closed.
    free_names: Arc<BTreeSet<WireName>>,
}

impl Drop for ConstantEnvironment {
    fn drop(&mut self) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            if self.len < 32_768 || std::thread::panicking() {
                return;
            }
            let Some(root) = self.constants.take() else {
                return;
            };
            let Some(ConstantNode::Branch { children, .. }) = Arc::into_inner(root) else {
                return;
            };
            let owned = children.into_vec();
            let unique_children = owned
                .iter()
                .filter(|child| Arc::strong_count(child) == 1)
                .count();
            if unique_children < 16 || unique_children.saturating_mul(2) < owned.len() {
                return;
            }
            // Sample up to 4 uniquely-owned top-level branch children so incremental
            // path-copied snapshots never spawn teardown threads.
            let mut sampled_grandchildren = 0usize;
            let mut unique_grandchildren = 0usize;
            let mut sampled_branches = 0usize;
            for child in &owned {
                if Arc::strong_count(child) != 1 {
                    continue;
                }
                if let ConstantNode::Branch {
                    children: grand, ..
                } = child.as_ref()
                {
                    sampled_grandchildren += grand.len();
                    unique_grandchildren +=
                        grand.iter().filter(|gc| Arc::strong_count(gc) == 1).count();
                    sampled_branches += 1;
                    if sampled_branches >= 4 {
                        break;
                    }
                }
            }
            if sampled_branches > 0
                && (unique_grandchildren < 8
                    || unique_grandchildren.saturating_mul(2) < sampled_grandchildren)
            {
                return;
            }
            let workers = 16usize.min(owned.len());
            let chunk_size = owned.len().div_ceil(workers);
            let mut iter = owned.into_iter();
            let mut chunks: Vec<Vec<Arc<ConstantNode>>> = Vec::with_capacity(workers);
            loop {
                let chunk: Vec<_> = iter.by_ref().take(chunk_size).collect();
                if chunk.is_empty() {
                    break;
                }
                chunks.push(chunk);
            }
            std::thread::scope(|scope| {
                for chunk in chunks {
                    let _ = std::thread::Builder::new()
                        .name("fln-cenv-drop".to_owned())
                        .spawn_scoped(scope, move || drop(chunk));
                }
            });
        }
    }
}

impl fmt::Debug for ConstantEnvironment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.constants()).finish()
    }
}

impl PartialEq for ConstantEnvironment {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.constants().eq(other.constants())
    }
}

impl Eq for ConstantEnvironment {}

/// Lazy 128-slot direct-mapped lookup cache bound to one immutable
/// [`ConstantEnvironment`] for the life of a single checker engine/reducer.
/// Allocates nothing until 4 probes occur; hits skip the 64-way HAMT walk
/// and fast-path identical `WireName` `Arc` slices without `memcmp`.
type ConstantLookupSlot = (u64, WireName, Option<Arc<ConstantDeclaration>>);

#[derive(Default)]
pub(crate) struct ConstantLookupCache {
    slots: Option<Box<[Option<ConstantLookupSlot>]>>,
    probes: u32,
}

impl ConstantLookupCache {
    const SLOT_COUNT: usize = 128;
    const SLOT_MASK: usize = Self::SLOT_COUNT - 1;
    const ALLOC_THRESHOLD: u32 = 4;

    #[inline]
    pub(crate) fn find<'a>(
        &'a mut self,
        env: &'a ConstantEnvironment,
        name: &WireName,
    ) -> Option<&'a ConstantDeclaration> {
        if self.slots.is_none() {
            self.probes = self.probes.saturating_add(1);
            if self.probes < Self::ALLOC_THRESHOLD {
                return env.find(name);
            }
            self.slots = Some(vec![None; Self::SLOT_COUNT].into_boxed_slice());
        }
        let hash = name.cached_hash();
        let idx = (hash as usize) & Self::SLOT_MASK;
        let slots = self.slots.as_mut().expect("allocated above");
        let slot = &mut slots[idx];
        let hit = slot
            .as_ref()
            .is_some_and(|(h, cached_name, _)| *h == hash && cached_name == name);
        if !hit {
            let decl = env.find_arc(name).cloned();
            *slot = Some((hash, name.clone(), decl));
        }
        slot.as_ref().and_then(|(_, _, decl)| decl.as_deref())
    }

    #[inline]
    pub(crate) fn find_cloned(
        &mut self,
        env: &ConstantEnvironment,
        name: &WireName,
    ) -> Option<Arc<ConstantDeclaration>> {
        if self.slots.is_none() {
            self.probes = self.probes.saturating_add(1);
            if self.probes < Self::ALLOC_THRESHOLD {
                return env.find_arc(name).cloned();
            }
            self.slots = Some(vec![None; Self::SLOT_COUNT].into_boxed_slice());
        }
        let hash = name.cached_hash();
        let idx = (hash as usize) & Self::SLOT_MASK;
        let slots = self.slots.as_mut().expect("allocated above");
        let slot = &mut slots[idx];
        let hit = slot
            .as_ref()
            .is_some_and(|(h, cached_name, _)| *h == hash && cached_name == name);
        if !hit {
            let decl = env.find_arc(name).cloned();
            *slot = Some((hash, name.clone(), decl));
        }
        slot.as_ref().and_then(|(_, _, decl)| decl.clone())
    }
}

impl ConstantEnvironment {
    pub fn empty() -> ConstantEnvironment {
        ConstantEnvironment::default()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn find(&self, name: &WireName) -> Option<&ConstantDeclaration> {
        self.find_arc(name).map(Arc::as_ref)
    }

    pub(crate) fn find_arc(&self, name: &WireName) -> Option<&Arc<ConstantDeclaration>> {
        let hash = name.cached_hash();
        let mut shift = 0u32;
        let mut current = self.constants.as_deref()?;
        loop {
            match current {
                ConstantNode::Leaf {
                    hash: existing_hash,
                    name: existing_name,
                    declaration,
                } => {
                    return (*existing_hash == hash && existing_name == name)
                        .then_some(declaration);
                }
                ConstantNode::Collision {
                    hash: existing_hash,
                    entries,
                } => {
                    if *existing_hash != hash && shift < 64 {
                        return None;
                    }
                    return entries
                        .iter()
                        .find(|(existing_name, _)| existing_name == name)
                        .map(|(_, decl)| decl);
                }
                ConstantNode::Branch { bitmap, children } => {
                    let bit = hamt_bit(hash, shift);
                    if (*bitmap & bit) == 0 {
                        return None;
                    }
                    current = children[hamt_index(*bitmap, bit)].as_ref();
                    shift += 6;
                }
            }
        }
    }

    pub fn constants(&self) -> ConstantIter<'_> {
        ConstantIter::new(&self.constants, self.len)
    }

    /// Whether `name` occurs as a free variable in any constant's type or body.
    pub fn has_free_name(&self, name: &WireName) -> bool {
        self.free_names.contains(name)
    }

    /// Whether any constant in this environment contains any free variable.
    #[inline]
    pub(crate) fn has_any_free_names(&self) -> bool {
        !self.free_names.is_empty()
    }

    pub fn build(entries: Vec<ConstantEntry>, budget: EnvironmentBudget) -> EnvironmentOutcome {
        Self::build_with(entries, budget, || false)
    }

    pub fn build_with(
        entries: Vec<ConstantEntry>,
        budget: EnvironmentBudget,
        mut cancelled: impl FnMut() -> bool,
    ) -> EnvironmentOutcome {
        build_environment(entries, budget, &mut cancelled)
    }

    /// Validate and retain one new constant without rebuilding the base map.
    ///
    /// Progress and limits cover the candidate only. The immutable base has
    /// already passed this constructor's validation and is structurally shared
    /// on success; refusal, cancellation, exhaustion, and faults leave it intact.
    pub fn extend(&self, entry: ConstantEntry, budget: EnvironmentBudget) -> EnvironmentOutcome {
        self.extend_with(entry, budget, || false)
    }

    pub fn extend_with(
        &self,
        entry: ConstantEntry,
        budget: EnvironmentBudget,
        mut cancelled: impl FnMut() -> bool,
    ) -> EnvironmentOutcome {
        extend_environment(self, entry, budget, &mut cancelled)
    }

    /// Validate a single constant entry once so the resulting [`ValidatedConstant`]
    /// can be structurally shared across multiple [`ConstantEnvironment`]s via
    /// [`ConstantEnvironment::extend_validated`] without re-validating or
    /// duplicating its `WireExpr` slices.
    pub fn validate_entry(
        entry: ConstantEntry,
        budget: EnvironmentBudget,
    ) -> Result<ValidatedConstant, EnvironmentOutcome> {
        validate_single_entry(entry, budget)
    }

    /// Insert an already-validated constant into this environment by `Arc::clone`,
    /// preserving exact `free_names` tracking and duplicate-name refusal.
    pub fn extend_validated(
        &self,
        entry: &ValidatedConstant,
    ) -> Result<ConstantEnvironment, WireName> {
        let constants = insert_constant(
            &self.constants,
            entry.name.clone(),
            Arc::clone(&entry.declaration),
        )?;
        let free_names = if entry.free_names.is_empty() {
            Arc::clone(&self.free_names)
        } else {
            let mut names = (*self.free_names).clone();
            names.extend(entry.free_names.iter().cloned());
            Arc::new(names)
        };
        Ok(ConstantEnvironment {
            constants,
            len: self.len.saturating_add(1),
            free_names,
        })
    }

    /// Upgrade an existing header-only `Theorem` entry in this environment to
    /// carry its validated proof body, verifying that the header (kind, safety,
    /// universe parameters, and type) matches the retained header exactly.
    pub fn hydrate_theorem(
        &self,
        entry: ConstantEntry,
        budget: EnvironmentBudget,
    ) -> EnvironmentOutcome {
        self.hydrate_theorem_with(entry, budget, || false)
    }

    pub fn hydrate_theorem_with(
        &self,
        entry: ConstantEntry,
        budget: EnvironmentBudget,
        mut cancelled: impl FnMut() -> bool,
    ) -> EnvironmentOutcome {
        hydrate_theorem_environment(self, entry, budget, &mut cancelled)
    }
}

/// Aggregate limits for one environment build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EnvironmentBudget {
    pub max_steps: u64,
    pub max_constants: u64,
    pub max_level_parameters: u64,
    /// Maximum names retained in declaration-specific metadata. This includes
    /// mutual body lists and inductive/constructor/recursor block links.
    pub max_block_members: u64,
    pub max_arena_nodes: u64,
    pub max_owned_units: u64,
}

impl EnvironmentBudget {
    pub const fn new(
        max_steps: u64,
        max_constants: u64,
        max_level_parameters: u64,
        max_block_members: u64,
        max_arena_nodes: u64,
        max_owned_units: u64,
    ) -> EnvironmentBudget {
        EnvironmentBudget {
            max_steps,
            max_constants,
            max_level_parameters,
            max_block_members,
            max_arena_nodes,
            max_owned_units,
        }
    }

    pub const fn unlimited() -> EnvironmentBudget {
        EnvironmentBudget::new(u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX)
    }
}

/// Exact completed work. Stops report this without promoting a partial map.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EnvironmentProgress {
    pub steps: u64,
    pub constants: u64,
    pub level_parameters: u64,
    pub block_members: u64,
    pub arena_nodes: u64,
    pub owned_units: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnvironmentLimit {
    Steps,
    Constants,
    LevelParameters,
    BlockMembers,
    ArenaNodes,
    OwnedUnits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnvironmentField {
    Name,
    LevelParameter,
    MutualMember,
    InductiveMember,
    InductiveConstructor,
    ConstructorInductive,
    RecursorMember,
    RecursorRuleConstructor,
    TypeLevel,
    TypeExpression,
    ValueLevel,
    ValueExpression,
    RecursorRuleLevel,
    RecursorRuleExpression,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EnvironmentPosition {
    pub constant: usize,
    pub field: EnvironmentField,
    pub index: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvironmentStop {
    Resource {
        limit: EnvironmentLimit,
        allowed: u64,
        observed: u64,
        at: EnvironmentPosition,
        progress: EnvironmentProgress,
    },
    Cancelled {
        at: EnvironmentPosition,
        polls: u64,
        progress: EnvironmentProgress,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvironmentRefusal {
    DuplicateConstant {
        name: WireName,
    },
    DuplicateLevelParameter {
        constant: usize,
        first: usize,
        second: usize,
    },
    HydrationMismatch {
        name: WireName,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnvironmentTerm {
    Type,
    Value,
    RecursorRule { rule: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvironmentFault {
    MissingExpression {
        constant: usize,
        term: EnvironmentTerm,
        index: usize,
    },
    NonBackwardExpressionReference {
        constant: usize,
        term: EnvironmentTerm,
        parent: usize,
        child: usize,
    },
    MissingLevel {
        constant: usize,
        term: EnvironmentTerm,
        index: usize,
    },
    NonBackwardLevelReference {
        constant: usize,
        term: EnvironmentTerm,
        parent: usize,
        child: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvironmentOutcome {
    Complete {
        environment: ConstantEnvironment,
        progress: EnvironmentProgress,
    },
    Refused {
        refusal: EnvironmentRefusal,
        progress: EnvironmentProgress,
    },
    Inconclusive(EnvironmentStop),
    InternalFault {
        fault: EnvironmentFault,
        progress: EnvironmentProgress,
    },
}

enum Halt {
    Stop(EnvironmentStop),
    Fault(EnvironmentFault),
}

struct Control<'a> {
    budget: EnvironmentBudget,
    progress: EnvironmentProgress,
    polls: u64,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl<'a> Control<'a> {
    fn new(budget: EnvironmentBudget, cancelled: &'a mut dyn FnMut() -> bool) -> Control<'a> {
        Control {
            budget,
            progress: EnvironmentProgress::default(),
            polls: 0,
            cancelled,
        }
    }

    fn poll(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            return Err(EnvironmentStop::Cancelled {
                at,
                polls: self.polls,
                progress: self.progress,
            });
        }
        Ok(())
    }

    fn admit(
        &mut self,
        limit: EnvironmentLimit,
        allowed: u64,
        completed: u64,
        at: EnvironmentPosition,
    ) -> Result<u64, EnvironmentStop> {
        let observed = completed.saturating_add(1);
        if observed > allowed {
            return Err(EnvironmentStop::Resource {
                limit,
                allowed,
                observed,
                at,
                progress: self.progress,
            });
        }
        Ok(observed)
    }

    fn step(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.poll(at)?;
        self.progress.steps = self.admit(
            EnvironmentLimit::Steps,
            self.budget.max_steps,
            self.progress.steps,
            at,
        )?;
        Ok(())
    }

    fn constant(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.progress.constants = self.admit(
            EnvironmentLimit::Constants,
            self.budget.max_constants,
            self.progress.constants,
            at,
        )?;
        Ok(())
    }

    fn level_parameter(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.progress.level_parameters = self.admit(
            EnvironmentLimit::LevelParameters,
            self.budget.max_level_parameters,
            self.progress.level_parameters,
            at,
        )?;
        Ok(())
    }

    fn block_member(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.progress.block_members = self.admit(
            EnvironmentLimit::BlockMembers,
            self.budget.max_block_members,
            self.progress.block_members,
            at,
        )?;
        Ok(())
    }

    fn arena_node(&mut self, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        self.progress.arena_nodes = self.admit(
            EnvironmentLimit::ArenaNodes,
            self.budget.max_arena_nodes,
            self.progress.arena_nodes,
            at,
        )?;
        Ok(())
    }

    fn owned_units(&mut self, units: u64, at: EnvironmentPosition) -> Result<(), EnvironmentStop> {
        let observed = self.progress.owned_units.saturating_add(units);
        if observed > self.budget.max_owned_units {
            return Err(EnvironmentStop::Resource {
                limit: EnvironmentLimit::OwnedUnits,
                allowed: self.budget.max_owned_units,
                observed,
                at,
                progress: self.progress,
            });
        }
        self.progress.owned_units = observed;
        Ok(())
    }
}

fn name_owned_units(name: &WireName) -> u64 {
    name.parts().iter().fold(0u64, |units, part| {
        let payload = match part {
            NamePart::Numeric { .. } => 0,
            NamePart::Text(text) => u64::try_from(text.len()).unwrap_or(u64::MAX),
        };
        units.saturating_add(1).saturating_add(payload)
    })
}

fn expression_children(node: &ExprNode) -> impl Iterator<Item = ExprId> {
    let children = match node {
        ExprNode::Apply { function, argument } => [Some(*function), Some(*argument), None],
        ExprNode::Lambda {
            binder_type, body, ..
        }
        | ExprNode::Forall {
            binder_type, body, ..
        } => [Some(*binder_type), Some(*body), None],
        ExprNode::Let {
            type_, value, body, ..
        } => [Some(*type_), Some(*value), Some(*body)],
        ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
            [Some(*expression), None, None]
        }
        ExprNode::Bound { .. }
        | ExprNode::Free { .. }
        | ExprNode::Meta { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Constant { .. }
        | ExprNode::NatLiteral { .. }
        | ExprNode::StringLiteral(_) => [None, None, None],
    };
    children.into_iter().flatten()
}

fn level_children(node: &LevelNode) -> impl Iterator<Item = LevelId> {
    let children = match node {
        LevelNode::Succ(child) => [Some(*child), None],
        LevelNode::Max(left, right) | LevelNode::IMax(left, right) => [Some(*left), Some(*right)],
        LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => [None, None],
    };
    children.into_iter().flatten()
}

fn field(term: EnvironmentTerm, levels: bool) -> EnvironmentField {
    match (term, levels) {
        (EnvironmentTerm::Type, true) => EnvironmentField::TypeLevel,
        (EnvironmentTerm::Type, false) => EnvironmentField::TypeExpression,
        (EnvironmentTerm::Value, true) => EnvironmentField::ValueLevel,
        (EnvironmentTerm::Value, false) => EnvironmentField::ValueExpression,
        (EnvironmentTerm::RecursorRule { .. }, true) => EnvironmentField::RecursorRuleLevel,
        (EnvironmentTerm::RecursorRule { .. }, false) => EnvironmentField::RecursorRuleExpression,
    }
}

fn missing_level(constant: usize, term: EnvironmentTerm, index: usize) -> Halt {
    Halt::Fault(EnvironmentFault::MissingLevel {
        constant,
        term,
        index,
    })
}

fn validate_level_child(
    levels: &[LevelNode],
    constant: usize,
    term: EnvironmentTerm,
    parent: usize,
    child: LevelId,
) -> Result<(), Halt> {
    if child.index() >= parent {
        return Err(Halt::Fault(EnvironmentFault::NonBackwardLevelReference {
            constant,
            term,
            parent,
            child: child.index(),
        }));
    }
    if levels.get(child.index()).is_none() {
        return Err(missing_level(constant, term, child.index()));
    }
    Ok(())
}

fn validate_expression_child(
    nodes: &[ExprNode],
    constant: usize,
    term: EnvironmentTerm,
    parent: usize,
    child: ExprId,
) -> Result<(), Halt> {
    if child.index() >= parent {
        return Err(Halt::Fault(
            EnvironmentFault::NonBackwardExpressionReference {
                constant,
                term,
                parent,
                child: child.index(),
            },
        ));
    }
    if nodes.get(child.index()).is_none() {
        return Err(Halt::Fault(EnvironmentFault::MissingExpression {
            constant,
            term,
            index: child.index(),
        }));
    }
    Ok(())
}

fn validate_term(
    control: &mut Control<'_>,
    constant: usize,
    term_kind: EnvironmentTerm,
    term: &WireExpr,
) -> Result<(), Halt> {
    if term.node(term.root()).is_none() {
        return Err(Halt::Fault(EnvironmentFault::MissingExpression {
            constant,
            term: term_kind,
            index: term.root().index(),
        }));
    }

    for (index, node) in term.levels().iter().enumerate() {
        let at = EnvironmentPosition {
            constant,
            field: field(term_kind, true),
            index,
        };
        control.step(at).map_err(Halt::Stop)?;
        control.arena_node(at).map_err(Halt::Stop)?;
        control
            .owned_units(level_owned_units(node), at)
            .map_err(Halt::Stop)?;
        for child in level_children(node) {
            validate_level_child(term.levels(), constant, term_kind, index, child)?;
        }
    }

    for (index, node) in term.nodes().iter().enumerate() {
        let at = EnvironmentPosition {
            constant,
            field: field(term_kind, false),
            index,
        };
        control.step(at).map_err(Halt::Stop)?;
        control.arena_node(at).map_err(Halt::Stop)?;
        control
            .owned_units(expression_owned_units(node), at)
            .map_err(Halt::Stop)?;
        for child in expression_children(node) {
            validate_expression_child(term.nodes(), constant, term_kind, index, child)?;
        }
        match node {
            ExprNode::Sort { level } => {
                if term.level(*level).is_none() {
                    return Err(missing_level(constant, term_kind, level.index()));
                }
            }
            ExprNode::Constant { levels, .. } => {
                for level in levels {
                    if term.level(*level).is_none() {
                        return Err(missing_level(constant, term_kind, level.index()));
                    }
                }
            }
            ExprNode::Bound { .. }
            | ExprNode::Free { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Apply { .. }
            | ExprNode::Lambda { .. }
            | ExprNode::Forall { .. }
            | ExprNode::Let { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_)
            | ExprNode::Metadata { .. }
            | ExprNode::Projection { .. } => {}
        }
    }
    Ok(())
}

enum ValidationFailure {
    Refusal(EnvironmentRefusal),
    Halt(Halt),
}

fn validate_constant(
    control: &mut Control<'_>,
    constant_index: usize,
    declaration: &ConstantDeclaration,
) -> Result<(), ValidationFailure> {
    fn validate_metadata_name(
        control: &mut Control<'_>,
        constant: usize,
        field: EnvironmentField,
        index: usize,
        name: &WireName,
    ) -> Result<(), ValidationFailure> {
        let at = EnvironmentPosition {
            constant,
            field,
            index,
        };
        control
            .step(at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        control
            .block_member(at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        control
            .owned_units(name_owned_units(name), at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        Ok(())
    }

    let mut parameters = BTreeMap::new();
    for (parameter_index, parameter) in declaration.level_parameters.iter().enumerate() {
        let at = EnvironmentPosition {
            constant: constant_index,
            field: EnvironmentField::LevelParameter,
            index: parameter_index,
        };
        control
            .step(at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        control
            .level_parameter(at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        control
            .owned_units(name_owned_units(parameter), at)
            .map_err(|stop| ValidationFailure::Halt(Halt::Stop(stop)))?;
        if let Some(first) = parameters.insert(parameter, parameter_index) {
            return Err(ValidationFailure::Refusal(
                EnvironmentRefusal::DuplicateLevelParameter {
                    constant: constant_index,
                    first,
                    second: parameter_index,
                },
            ));
        }
    }

    validate_term(
        control,
        constant_index,
        EnvironmentTerm::Type,
        &declaration.type_,
    )
    .map_err(ValidationFailure::Halt)?;

    if let Some(mutual) = declaration.body_mutual() {
        for (member_index, member) in mutual.iter().enumerate() {
            validate_metadata_name(
                control,
                constant_index,
                EnvironmentField::MutualMember,
                member_index,
                member,
            )?;
        }
    }
    if let Some(value) = declaration.body_value() {
        validate_term(control, constant_index, EnvironmentTerm::Value, value)
            .map_err(ValidationFailure::Halt)?;
    }

    match &declaration.metadata {
        ConstantMetadata::None | ConstantMetadata::Quotient(_) => {}
        ConstantMetadata::Inductive(metadata) => {
            for (index, member) in metadata.mutual().iter().enumerate() {
                validate_metadata_name(
                    control,
                    constant_index,
                    EnvironmentField::InductiveMember,
                    index,
                    member,
                )?;
            }
            for (index, constructor) in metadata.constructors().iter().enumerate() {
                validate_metadata_name(
                    control,
                    constant_index,
                    EnvironmentField::InductiveConstructor,
                    index,
                    constructor,
                )?;
            }
        }
        ConstantMetadata::Constructor(metadata) => validate_metadata_name(
            control,
            constant_index,
            EnvironmentField::ConstructorInductive,
            0,
            metadata.inductive(),
        )?,
        ConstantMetadata::Recursor(metadata) => {
            for (index, member) in metadata.mutual().iter().enumerate() {
                validate_metadata_name(
                    control,
                    constant_index,
                    EnvironmentField::RecursorMember,
                    index,
                    member,
                )?;
            }
            for (index, rule) in metadata.rules().iter().enumerate() {
                validate_metadata_name(
                    control,
                    constant_index,
                    EnvironmentField::RecursorRuleConstructor,
                    index,
                    rule.constructor(),
                )?;
                validate_term(
                    control,
                    constant_index,
                    EnvironmentTerm::RecursorRule { rule: index },
                    rule.rhs(),
                )
                .map_err(ValidationFailure::Halt)?;
            }
        }
    }
    Ok(())
}

fn validation_outcome(
    failure: ValidationFailure,
    progress: EnvironmentProgress,
) -> EnvironmentOutcome {
    match failure {
        ValidationFailure::Refusal(refusal) => EnvironmentOutcome::Refused { refusal, progress },
        ValidationFailure::Halt(Halt::Stop(stop)) => EnvironmentOutcome::Inconclusive(stop),
        ValidationFailure::Halt(Halt::Fault(fault)) => {
            EnvironmentOutcome::InternalFault { fault, progress }
        }
    }
}

/// Free-variable names in one constant's type and body, the terms fresh local
/// names must avoid.
fn declaration_free_names(declaration: &ConstantDeclaration) -> Vec<WireName> {
    let mut names = Vec::new();
    for term in std::iter::once(declaration.type_()).chain(declaration.body_value()) {
        for node in term.nodes() {
            if let ExprNode::Free { name } = node {
                names.push(name.clone());
            }
        }
    }
    names
}

/// A constant entry that has passed [`ConstantEnvironment`] validation under a
/// caller-chosen [`EnvironmentBudget`].
///
/// Sharing one `ValidatedConstant` across distinct environments via
/// [`ConstantEnvironment::extend_validated`] avoids re-validating and
/// duplicating identical `WireExpr` slices while keeping every lookup,
/// `free_names` set, and admission verdict identical.
#[derive(Clone)]
pub struct ValidatedConstant {
    name: WireName,
    declaration: Arc<ConstantDeclaration>,
    free_names: Arc<[WireName]>,
}

impl ValidatedConstant {
    pub fn name(&self) -> &WireName {
        &self.name
    }

    pub fn declaration(&self) -> &ConstantDeclaration {
        self.declaration.as_ref()
    }
}

fn validate_single_entry(
    entry: ConstantEntry,
    budget: EnvironmentBudget,
) -> Result<ValidatedConstant, EnvironmentOutcome> {
    let mut cancelled = || false;
    let mut control = Control::new(budget, &mut cancelled);
    let at = EnvironmentPosition {
        constant: 0,
        field: EnvironmentField::Name,
        index: 0,
    };
    if let Err(stop) = control.step(at) {
        return Err(EnvironmentOutcome::Inconclusive(stop));
    }
    if let Err(stop) = control.constant(at) {
        return Err(EnvironmentOutcome::Inconclusive(stop));
    }
    let (name, declaration) = entry.into_parts();
    if let Err(stop) = control.owned_units(name_owned_units(&name), at) {
        return Err(EnvironmentOutcome::Inconclusive(stop));
    }
    if let Err(failure) = validate_constant(&mut control, 0, &declaration) {
        return Err(validation_outcome(failure, control.progress));
    }
    let added = declaration_free_names(&declaration);
    Ok(ValidatedConstant {
        name,
        declaration: Arc::new(declaration),
        free_names: Arc::from(added),
    })
}

fn extend_environment(
    environment: &ConstantEnvironment,
    entry: ConstantEntry,
    budget: EnvironmentBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> EnvironmentOutcome {
    let mut control = Control::new(budget, cancelled);
    let at = EnvironmentPosition {
        constant: 0,
        field: EnvironmentField::Name,
        index: 0,
    };
    if let Err(stop) = control.step(at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    if let Err(stop) = control.constant(at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    let (name, declaration) = entry.into_parts();
    if let Err(stop) = control.owned_units(name_owned_units(&name), at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    if environment.find(&name).is_some() {
        return EnvironmentOutcome::Refused {
            refusal: EnvironmentRefusal::DuplicateConstant { name },
            progress: control.progress,
        };
    }
    if let Err(failure) = validate_constant(&mut control, 0, &declaration) {
        return validation_outcome(failure, control.progress);
    }
    let added = declaration_free_names(&declaration);
    let free_names = if added.is_empty() {
        Arc::clone(&environment.free_names)
    } else {
        let mut names = (*environment.free_names).clone();
        names.extend(added);
        Arc::new(names)
    };
    let constants = match insert_constant(&environment.constants, name, Arc::new(declaration)) {
        Ok(constants) => constants,
        Err(name) => {
            return EnvironmentOutcome::Refused {
                refusal: EnvironmentRefusal::DuplicateConstant { name },
                progress: control.progress,
            };
        }
    };
    EnvironmentOutcome::Complete {
        environment: ConstantEnvironment {
            constants,
            len: environment.len.saturating_add(1),
            free_names,
        },
        progress: control.progress,
    }
}

fn hydrate_theorem_environment(
    environment: &ConstantEnvironment,
    entry: ConstantEntry,
    budget: EnvironmentBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> EnvironmentOutcome {
    let mut control = Control::new(budget, cancelled);
    let at = EnvironmentPosition {
        constant: 0,
        field: EnvironmentField::Name,
        index: 0,
    };
    if let Err(stop) = control.step(at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    if let Err(stop) = control.constant(at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    let (name, declaration) = entry.into_parts();
    if let Err(stop) = control.owned_units(name_owned_units(&name), at) {
        return EnvironmentOutcome::Inconclusive(stop);
    }
    let Some(existing) = environment.find(&name) else {
        return EnvironmentOutcome::Refused {
            refusal: EnvironmentRefusal::HydrationMismatch { name },
            progress: control.progress,
        };
    };
    let header_matches = existing.kind == ConstantKind::Theorem
        && existing.body_value().is_none()
        && declaration.kind == ConstantKind::Theorem
        && declaration.body_value().is_some()
        && existing.safety == declaration.safety
        && existing.level_parameters == declaration.level_parameters
        && existing.type_ == declaration.type_;
    if !header_matches {
        return EnvironmentOutcome::Refused {
            refusal: EnvironmentRefusal::HydrationMismatch { name },
            progress: control.progress,
        };
    }
    if let Err(failure) = validate_constant(&mut control, 0, &declaration) {
        return validation_outcome(failure, control.progress);
    }
    let added = declaration_free_names(&declaration);
    let free_names = if added.is_empty() {
        Arc::clone(&environment.free_names)
    } else {
        let mut names = (*environment.free_names).clone();
        names.extend(added);
        Arc::new(names)
    };
    let constants = match replace_constant(&environment.constants, name, Arc::new(declaration)) {
        Ok(constants) => constants,
        Err(name) => {
            return EnvironmentOutcome::Refused {
                refusal: EnvironmentRefusal::HydrationMismatch { name },
                progress: control.progress,
            };
        }
    };
    EnvironmentOutcome::Complete {
        environment: ConstantEnvironment {
            constants,
            len: environment.len,
            free_names,
        },
        progress: control.progress,
    }
}

fn build_environment(
    entries: Vec<ConstantEntry>,
    budget: EnvironmentBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> EnvironmentOutcome {
    let mut control = Control::new(budget, cancelled);
    let mut constants = BTreeMap::new();
    let mut duplicates = BTreeSet::new();

    for (input, entry) in entries.into_iter().enumerate() {
        let at = EnvironmentPosition {
            constant: input,
            field: EnvironmentField::Name,
            index: 0,
        };
        if let Err(stop) = control.step(at) {
            return EnvironmentOutcome::Inconclusive(stop);
        }
        if let Err(stop) = control.constant(at) {
            return EnvironmentOutcome::Inconclusive(stop);
        }
        let (name, declaration) = entry.into_parts();
        if let Err(stop) = control.owned_units(name_owned_units(&name), at) {
            return EnvironmentOutcome::Inconclusive(stop);
        }
        match constants.entry(name) {
            Entry::Vacant(entry) => {
                entry.insert(declaration);
            }
            Entry::Occupied(entry) => {
                duplicates.insert(entry.key().clone());
            }
        }
    }

    if let Some(name) = duplicates.into_iter().next() {
        return EnvironmentOutcome::Refused {
            refusal: EnvironmentRefusal::DuplicateConstant { name },
            progress: control.progress,
        };
    }

    for (constant_index, declaration) in constants.values().enumerate() {
        if let Err(failure) = validate_constant(&mut control, constant_index, declaration) {
            return validation_outcome(failure, control.progress);
        }
    }

    let mut free_names = BTreeSet::new();
    for declaration in constants.values() {
        free_names.extend(declaration_free_names(declaration));
    }
    let len = constants.len();
    let mut persistent = None;
    for (name, declaration) in constants {
        persistent = match insert_constant(&persistent, name, Arc::new(declaration)) {
            Ok(constants) => constants,
            Err(name) => {
                return EnvironmentOutcome::Refused {
                    refusal: EnvironmentRefusal::DuplicateConstant { name },
                    progress: control.progress,
                };
            }
        };
    }

    EnvironmentOutcome::Complete {
        environment: ConstantEnvironment {
            constants: persistent,
            len,
            free_names: Arc::new(free_names),
        },
        progress: control.progress,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf() -> WireExpr {
        let root = ExprId::from_index(0).expect("zero is a valid expression index");
        WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: crate::wire::SmallLimbs::one(0),
            }],
            Vec::new(),
            root,
        )
    }

    fn entry(value: WireExpr) -> ConstantEntry {
        ConstantEntry::new(
            WireName::default(),
            ConstantDeclaration::definition(
                Vec::new(),
                leaf(),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    value,
                    ReducibilityHint::Regular(0),
                    DefinitionSafety::Safe,
                    Vec::new(),
                ),
            ),
        )
    }

    fn named_entry(name: &str) -> ConstantEntry {
        let name = WireName::from_parts(vec![NamePart::Text(name.to_owned())]);
        ConstantEntry::new(
            name,
            ConstantDeclaration::header(
                Vec::new(),
                leaf(),
                ConstantKind::Axiom,
                ConstantSafety::Safe,
            ),
        )
    }

    fn declaration_arc(
        environment: &ConstantEnvironment,
        name: &WireName,
    ) -> Option<Arc<ConstantDeclaration>> {
        let hash = name.cached_hash();
        let mut shift = 0u32;
        let mut current = environment.constants.as_deref();
        while let Some(node) = current {
            match node {
                ConstantNode::Leaf {
                    hash: leaf_hash,
                    name: leaf_name,
                    declaration,
                } => {
                    return (*leaf_hash == hash && leaf_name == name)
                        .then(|| Arc::clone(declaration));
                }
                ConstantNode::Collision { entries, .. } => {
                    return entries
                        .iter()
                        .find(|(entry_name, _)| entry_name == name)
                        .map(|(_, declaration)| Arc::clone(declaration));
                }
                ConstantNode::Branch { bitmap, children } => {
                    let bit = hamt_bit(hash, shift);
                    if (*bitmap & bit) == 0 {
                        return None;
                    }
                    let idx = hamt_index(*bitmap, bit);
                    current = Some(children[idx].as_ref());
                    shift += 6;
                }
            }
        }
        None
    }

    fn assert_hamt_invariants(node: &Option<Arc<ConstantNode>>, depth: u32) -> (u32, usize) {
        let Some(node) = node else {
            return (depth, 0);
        };
        assert!(
            depth <= 16,
            "HAMT depth must stay bounded by 64-bit hash nibbles"
        );
        match node.as_ref() {
            ConstantNode::Leaf { .. } => (depth + 1, 1),
            ConstantNode::Collision { entries, .. } => {
                assert!(entries.len() >= 2);
                (depth + 1, entries.len())
            }
            ConstantNode::Branch { bitmap, children } => {
                assert_eq!(bitmap.count_ones() as usize, children.len());
                assert!(!children.is_empty());
                let mut max_depth = depth + 1;
                let mut total = 0usize;
                for child in children.iter() {
                    let (d, n) = assert_hamt_invariants(&Some(Arc::clone(child)), depth + 1);
                    max_depth = max_depth.max(d);
                    total += n;
                }
                (max_depth, total)
            }
        }
    }

    #[test]
    fn reverse_order_extensions_remain_balanced_and_canonically_iterable() {
        let mut environment = ConstantEnvironment::empty();
        for index in (0..127).rev() {
            let outcome = environment.extend(
                named_entry(&format!("constant_{index:03}")),
                EnvironmentBudget::unlimited(),
            );
            assert!(
                matches!(&outcome, EnvironmentOutcome::Complete { .. }),
                "each unique valid extension must complete"
            );
            let EnvironmentOutcome::Complete {
                environment: successor,
                ..
            } = outcome
            else {
                return;
            };
            environment = successor;
        }

        let (max_depth, count) = assert_hamt_invariants(&environment.constants, 0);
        assert_eq!(count, 127);
        assert!(max_depth <= 16);
        let names = environment
            .constants()
            .map(|(name, _)| name.parts().last().cloned())
            .collect::<Vec<_>>();
        let mut sorted = names.clone();
        sorted.sort();
        assert_eq!(names, sorted);
        assert_eq!(environment.constants().rev().count(), 127);
    }

    #[test]
    fn extension_structurally_shares_every_retained_declaration() {
        let outcome = ConstantEnvironment::build(
            vec![
                named_entry("alpha"),
                named_entry("middle"),
                named_entry("zeta"),
            ],
            EnvironmentBudget::unlimited(),
        );
        assert!(
            matches!(&outcome, EnvironmentOutcome::Complete { .. }),
            "the valid base fixture must build"
        );
        let EnvironmentOutcome::Complete {
            environment: base, ..
        } = outcome
        else {
            return;
        };
        let retained = ["alpha", "middle", "zeta"].map(|name| {
            let name = WireName::from_parts(vec![NamePart::Text(name.to_owned())]);
            (name.clone(), declaration_arc(&base, &name))
        });
        let outcome = base.extend(named_entry("omega"), EnvironmentBudget::unlimited());
        assert!(
            matches!(&outcome, EnvironmentOutcome::Complete { .. }),
            "the valid extension fixture must build"
        );
        let EnvironmentOutcome::Complete {
            environment: extended,
            ..
        } = outcome
        else {
            return;
        };

        for (name, before) in retained {
            assert!(before.is_some(), "the base must retain every fixture row");
            let Some(before) = before else {
                return;
            };
            let after = declaration_arc(&extended, &name);
            assert!(after.is_some(), "the extension must retain every base row");
            let Some(after) = after else {
                return;
            };
            assert!(Arc::ptr_eq(&before, &after));
        }
        assert_eq!(base.len(), 3);
        assert_eq!(extended.len(), 4);
    }

    #[test]
    fn private_type_and_value_corruption_are_distinct_faults_and_recovery_is_exact() {
        let root = ExprId::from_index(0).expect("zero is a valid expression index");
        let broken = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: root,
                argument: root,
            }],
            Vec::new(),
            root,
        );
        let broken_type = ConstantEntry::new(
            WireName::default(),
            ConstantDeclaration::header(
                Vec::new(),
                broken.clone(),
                ConstantKind::Axiom,
                ConstantSafety::Safe,
            ),
        );
        assert!(matches!(
            ConstantEnvironment::build(vec![broken_type], EnvironmentBudget::unlimited()),
            EnvironmentOutcome::InternalFault {
                fault: EnvironmentFault::NonBackwardExpressionReference {
                    constant: 0,
                    term: EnvironmentTerm::Type,
                    parent: 0,
                    child: 0,
                },
                ..
            }
        ));
        assert!(matches!(
            ConstantEnvironment::build(vec![entry(broken)], EnvironmentBudget::unlimited()),
            EnvironmentOutcome::InternalFault {
                fault: EnvironmentFault::NonBackwardExpressionReference {
                    constant: 0,
                    term: EnvironmentTerm::Value,
                    parent: 0,
                    child: 0,
                },
                ..
            }
        ));
        assert!(matches!(
            ConstantEnvironment::build(vec![entry(leaf())], EnvironmentBudget::unlimited()),
            EnvironmentOutcome::Complete { .. }
        ));
    }

    #[test]
    fn theorem_header_projection_and_on_demand_hydration_validate_header_and_upgrade() {
        let thm_name = WireName::from_parts(vec![NamePart::Text("ThmHydrate".to_owned())]);
        let def_name = WireName::from_parts(vec![NamePart::Text("DefHydrate".to_owned())]);
        let prop_ty = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let alt_ty = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: WireName::from_parts(vec![NamePart::Text("Other".to_owned())]),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        let body = leaf();
        let full_thm = ConstantEntry::new(
            thm_name.clone(),
            ConstantDeclaration::theorem(Vec::new(), prop_ty.clone(), body.clone(), Vec::new()),
        );
        let header_thm = full_thm.clone().into_header_if_non_definition_body();
        assert_eq!(header_thm.declaration().kind(), ConstantKind::Theorem);
        assert!(header_thm.declaration().body_value().is_none());

        let def_entry = ConstantEntry::new(
            def_name.clone(),
            ConstantDeclaration::definition(
                Vec::new(),
                prop_ty.clone(),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    body.clone(),
                    ReducibilityHint::Regular(0),
                    DefinitionSafety::Safe,
                    Vec::new(),
                ),
            ),
        );
        // Definitions must keep their body under into_header_if_non_definition_body.
        assert!(
            def_entry
                .clone()
                .into_header_if_non_definition_body()
                .declaration()
                .body_value()
                .is_some()
        );

        let EnvironmentOutcome::Complete {
            environment: base, ..
        } = ConstantEnvironment::build(vec![header_thm, def_entry], EnvironmentBudget::unlimited())
        else {
            panic!("base environment must build");
        };
        assert!(base.find(&thm_name).unwrap().body_value().is_none());

        // Negative control 1: mismatched type must be refused.
        let wrong_type = ConstantEntry::new(
            thm_name.clone(),
            ConstantDeclaration::theorem(Vec::new(), alt_ty, body.clone(), Vec::new()),
        );
        assert!(matches!(
            base.hydrate_theorem(wrong_type, EnvironmentBudget::unlimited()),
            EnvironmentOutcome::Refused {
                refusal: EnvironmentRefusal::HydrationMismatch { .. },
                ..
            }
        ));

        // Negative control 2: hydrating a definition slot must be refused.
        let wrong_kind = ConstantEntry::new(
            def_name,
            ConstantDeclaration::theorem(Vec::new(), prop_ty, body.clone(), Vec::new()),
        );
        assert!(matches!(
            base.hydrate_theorem(wrong_kind, EnvironmentBudget::unlimited()),
            EnvironmentOutcome::Refused {
                refusal: EnvironmentRefusal::HydrationMismatch { .. },
                ..
            }
        ));

        // Positive case: matching header upgrades in place and exposes the body.
        let EnvironmentOutcome::Complete {
            environment: hydrated,
            ..
        } = base.hydrate_theorem(full_thm, EnvironmentBudget::unlimited())
        else {
            panic!("matching theorem hydration must succeed");
        };
        assert_eq!(hydrated.len(), base.len());
        assert_eq!(hydrated.find(&thm_name).unwrap().body_value(), Some(&body));
    }

    #[test]
    fn extend_validated_matches_extend_and_rejects_duplicates() {
        let fvar_name = WireName::from_parts(vec![NamePart::Text("x".into())]);
        let root = ExprId::from_index(0).expect("zero is a valid expression index");
        let fvar_ty = WireExpr::from_parts(
            vec![ExprNode::Free {
                name: fvar_name.clone(),
            }],
            Vec::new(),
            root,
        );
        let ax_name = WireName::from_parts(vec![NamePart::Text("Ax".into())]);
        let entry = ConstantEntry::new(
            ax_name.clone(),
            ConstantDeclaration::header(
                Vec::new(),
                fvar_ty,
                ConstantKind::Axiom,
                ConstantSafety::Safe,
            ),
        );
        let validated =
            ConstantEnvironment::validate_entry(entry.clone(), EnvironmentBudget::unlimited())
                .expect("valid axiom entry must validate");
        let base = ConstantEnvironment::empty();
        let EnvironmentOutcome::Complete {
            environment: via_extend,
            ..
        } = base.extend(entry, EnvironmentBudget::unlimited())
        else {
            panic!("extend must succeed");
        };
        let via_validated = base
            .extend_validated(&validated)
            .expect("extend_validated must succeed");
        assert_eq!(via_validated, via_extend);
        assert!(via_validated.has_free_name(&fvar_name));
        assert_eq!(via_validated.extend_validated(&validated), Err(ax_name));
    }
}
