//! Checker-owned values and decoder for the shared canonical term schemas.
//!
//! Only the frozen schema identities are imported from `fln-hash`. The parser,
//! arenas, budgets, cancellation checkpoints, and error taxonomy live here. In
//! particular, successful decoding never constructs `fln-core` expression or level
//! heap nodes. Flat arenas also make destruction independent of input nesting.

use fln_hash::canon::{SCHEMA_EXPR, SCHEMA_LEVEL, SCHEMA_NAME, SchemaId};

pub(crate) const MAX_LEVEL_DEPTH: u32 = 16_777_215;
// The packed covenant stores `index + 1` in 20 bits, so the largest index is
// one below the largest representable span.
pub(crate) const MAX_BVAR_INDEX: u32 = (1 << 20) - 2;

const NAME_ANON: u8 = 0;
const NAME_STR: u8 = 1;
const NAME_NUM: u8 = 2;
const NAME_NUM_OVERFLOW: u8 = 3;

const LEVEL_ZERO: u8 = 0;
const LEVEL_SUCC: u8 = 1;
const LEVEL_MAX: u8 = 2;
const LEVEL_IMAX: u8 = 3;
const LEVEL_PARAM: u8 = 4;
const LEVEL_MVAR: u8 = 5;

// Expression record tags. Public because the shared transport
// ([`SCHEMA_EXPR_DAG`]) is written outside this crate; they are the same
// numbers as [`SCHEMA_EXPR`]'s.
pub const EXPR_BVAR: u8 = 0;
pub const EXPR_FVAR: u8 = 1;
pub const EXPR_MVAR: u8 = 2;
pub const EXPR_SORT: u8 = 3;
pub const EXPR_CONST: u8 = 4;
pub const EXPR_APP: u8 = 5;
pub const EXPR_LAM: u8 = 6;
pub const EXPR_FORALL: u8 = 7;
pub const EXPR_LET: u8 = 8;
pub const EXPR_LIT_NAT: u8 = 9;
pub const EXPR_LIT_STR: u8 = 10;
pub const EXPR_MDATA: u8 = 11;
pub const EXPR_PROJ: u8 = 12;

const DATA_STRING: u8 = 0;
const DATA_BOOL: u8 = 1;
const DATA_NAME: u8 = 2;
const DATA_NAT: u8 = 3;
const DATA_INT: u8 = 4;
const DATA_SYNTAX: u8 = 5;

/// One component of a hierarchical Lean name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NamePart {
    Numeric { value: u64, overflowed: bool },
    Text(String),
}

#[derive(Debug, PartialEq, Eq)]
struct WireNameInner {
    hash: u64,
    owned_units: u32,
    retained_bytes: u32,
    parts: Box<[NamePart]>,
}

/// Checker-owned name representation: thin 8-byte `Arc` to pre-hashed
/// root-to-leaf components, keeping `ExprNode` and `LevelNode` compact in
/// cache while making clones a single atomic increment + 8-byte copy.
#[derive(Debug, Clone, Eq)]
pub struct WireName {
    inner: std::sync::Arc<WireNameInner>,
}

impl Default for WireName {
    #[inline]
    fn default() -> WireName {
        static ANONYMOUS: std::sync::OnceLock<std::sync::Arc<WireNameInner>> =
            std::sync::OnceLock::new();
        WireName {
            inner: std::sync::Arc::clone(ANONYMOUS.get_or_init(|| {
                std::sync::Arc::new(WireNameInner {
                    hash: WireName::compute_hash(&[]),
                    owned_units: 0,
                    retained_bytes: u32::try_from(2 * std::mem::size_of::<usize>())
                        .unwrap_or(u32::MAX),
                    parts: Vec::new().into_boxed_slice(),
                })
            })),
        }
    }
}

impl PartialEq for WireName {
    #[inline]
    fn eq(&self, other: &WireName) -> bool {
        std::sync::Arc::ptr_eq(&self.inner, &other.inner)
            || (self.inner.hash == other.inner.hash && *self.inner.parts == *other.inner.parts)
    }
}

impl std::hash::Hash for WireName {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.inner.hash);
    }
}

impl WireName {
    fn compute_hash(parts: &[NamePart]) -> u64 {
        use std::hash::{Hash as _, Hasher as _};
        let mut hasher = WireExprHasher::default();
        parts.hash(&mut hasher);
        hasher.finish()
    }

    fn compute_retained_bytes(parts: &[NamePart]) -> usize {
        let part_bytes = parts.len().saturating_mul(std::mem::size_of::<NamePart>());
        parts.iter().fold(
            (2 * std::mem::size_of::<usize>()).saturating_add(part_bytes),
            |bytes, part| {
                bytes.saturating_add(match part {
                    NamePart::Text(text) => text.capacity(),
                    NamePart::Numeric { .. } => 0,
                })
            },
        )
    }

    fn compute_owned_units(parts: &[NamePart]) -> u64 {
        parts.iter().fold(0u64, |units, part| {
            let payload = match part {
                NamePart::Numeric { .. } => 0,
                NamePart::Text(text) => usize_units(text.len()),
            };
            units.saturating_add(1).saturating_add(payload)
        })
    }

    #[inline]
    pub fn parts(&self) -> &[NamePart] {
        &self.inner.parts
    }

    #[inline]
    pub(crate) fn cached_hash(&self) -> u64 {
        self.inner.hash
    }

    #[inline]
    pub fn is_anonymous(&self) -> bool {
        self.inner.parts.is_empty()
    }

    /// Storage kept alive by this name, including unused string capacity.
    /// Shared names are deliberately charged in full at each occurrence.
    #[inline]
    pub(crate) fn retained_bytes(&self) -> usize {
        if self.inner.retained_bytes != u32::MAX {
            self.inner.retained_bytes as usize
        } else {
            Self::compute_retained_bytes(&self.inner.parts)
        }
    }

    #[inline]
    pub(crate) fn owned_units(&self) -> u64 {
        if self.inner.owned_units != u32::MAX {
            u64::from(self.inner.owned_units)
        } else {
            Self::compute_owned_units(&self.inner.parts)
        }
    }

    pub(crate) fn from_parts(parts: Vec<NamePart>) -> WireName {
        if parts.is_empty() {
            return WireName::default();
        }
        let hash = Self::compute_hash(&parts);
        let owned_units = u32::try_from(Self::compute_owned_units(&parts)).unwrap_or(u32::MAX);
        let retained_bytes =
            u32::try_from(Self::compute_retained_bytes(&parts)).unwrap_or(u32::MAX);
        WireName {
            inner: std::sync::Arc::new(WireNameInner {
                hash,
                owned_units,
                retained_bytes,
                parts: parts.into_boxed_slice(),
            }),
        }
    }
}

/// Lean's `Name.lt`: compare outer leaf constructors before prefixes, but compare
/// prefixes before component values when those constructors agree.
///
/// The parts are stored root-to-leaf, so a derived `Vec` order would be wrong for
/// names such as `z.1` and `a.x`: numeric leaves sort before string leaves without
/// consulting those prefixes. The first pass checks constructors leaf-to-root; only
/// when all constructors and lengths agree may values be compared root-to-leaf.
impl Ord for WireName {
    fn cmp(&self, other: &WireName) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        if std::sync::Arc::ptr_eq(&self.inner, &other.inner) {
            return Ordering::Equal;
        }
        let left_parts = &*self.inner.parts;
        let right_parts = &*other.inner.parts;
        let mut left = left_parts.len();
        let mut right = right_parts.len();
        while left > 0 && right > 0 {
            match (&left_parts[left - 1], &right_parts[right - 1]) {
                (NamePart::Numeric { .. }, NamePart::Text(_)) => return Ordering::Less,
                (NamePart::Text(_), NamePart::Numeric { .. }) => return Ordering::Greater,
                (NamePart::Numeric { .. }, NamePart::Numeric { .. })
                | (NamePart::Text(_), NamePart::Text(_)) => {
                    left -= 1;
                    right -= 1;
                }
            }
        }
        match left.cmp(&right) {
            Ordering::Equal => left_parts.iter().cmp(right_parts.iter()),
            order => order,
        }
    }
}

impl PartialOrd for WireName {
    fn partial_cmp(&self, other: &WireName) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Index into a [`WireLevel`] arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelId(u32);

impl LevelId {
    pub(crate) const ZERO: LevelId = LevelId(0);

    pub const fn index(self) -> usize {
        self.0 as usize
    }

    pub(crate) fn from_index(index: usize) -> Option<LevelId> {
        (index < u32::MAX as usize).then_some(LevelId(index as u32))
    }
}

/// Checker-owned universe node. Child references always point backward in the arena.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Parameter(WireName),
    Meta(WireName),
}

/// One independently decoded universe value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireLevel {
    nodes: Vec<LevelNode>,
    root: LevelId,
}

impl WireLevel {
    pub fn nodes(&self) -> &[LevelNode] {
        &self.nodes
    }

    pub const fn root(&self) -> LevelId {
        self.root
    }

    pub fn node(&self, id: LevelId) -> Option<&LevelNode> {
        self.nodes.get(id.index())
    }

    pub(crate) fn from_parts(nodes: Vec<LevelNode>, root: LevelId) -> WireLevel {
        WireLevel { nodes, root }
    }
}

/// Index into a [`WireExpr`] term arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(u32);

impl ExprId {
    pub(crate) const ZERO: ExprId = ExprId(0);

    pub const fn index(self) -> usize {
        self.0 as usize
    }

    pub(crate) fn from_index(index: usize) -> Option<ExprId> {
        (index < u32::MAX as usize).then_some(ExprId(index as u32))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinderStyle {
    Default,
    Implicit,
    StrictImplicit,
    InstanceImplicit,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MetadataValue {
    Text(String),
    Bool(bool),
    Name(WireName),
    Nat(u64),
    Int(i64),
    Syntax(u64),
}

/// Compact inline-first storage for `ExprNode::Constant` universe level lists.
///
/// Up to 3 universe levels are stored inline without heap allocation; larger
/// lists (or explicitly over-provisioned vectors whose spare capacity must be
/// retained for byte-budget accounting) spill behind a thin `Box<Vec<_>>`,
/// keeping `size_of::<SmallLevels>() == 16` and `size_of::<ExprNode>() <= 32`
/// (32B on 64-bit, 24B on 32-bit/wasm32).
#[derive(Clone)]
pub struct SmallLevels(SmallLevelsRepr);

#[derive(Clone)]
enum SmallLevelsRepr {
    Inline {
        len: u8,
        elems: [LevelId; 3],
    },
    /// Thin pointer so `SmallLevels` stays 16 bytes and `ExprNode` stays <= 32 bytes.
    #[allow(clippy::box_collection)]
    Heap(Box<Vec<LevelId>>),
}

impl SmallLevels {
    #[inline]
    pub const fn new() -> Self {
        Self(SmallLevelsRepr::Inline {
            len: 0,
            elems: [LevelId::ZERO; 3],
        })
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        if capacity <= 3 {
            Self::new()
        } else {
            Self(SmallLevelsRepr::Heap(Box::new(Vec::with_capacity(
                capacity,
            ))))
        }
    }

    #[inline]
    pub fn from_slice(slice: &[LevelId]) -> Self {
        match slice {
            [] => Self::new(),
            [a] => Self(SmallLevelsRepr::Inline {
                len: 1,
                elems: [*a, LevelId::ZERO, LevelId::ZERO],
            }),
            [a, b] => Self(SmallLevelsRepr::Inline {
                len: 2,
                elems: [*a, *b, LevelId::ZERO],
            }),
            [a, b, c] => Self(SmallLevelsRepr::Inline {
                len: 3,
                elems: [*a, *b, *c],
            }),
            many => Self(SmallLevelsRepr::Heap(Box::new(many.to_vec()))),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[LevelId] {
        match &self.0 {
            SmallLevelsRepr::Inline { len, elems } => &elems[..usize::from(*len)],
            SmallLevelsRepr::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [LevelId] {
        match &mut self.0 {
            SmallLevelsRepr::Inline { len, elems } => &mut elems[..usize::from(*len)],
            SmallLevelsRepr::Heap(vec) => vec.as_mut_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, value: LevelId) {
        match &mut self.0 {
            SmallLevelsRepr::Inline { len, elems } => {
                let idx = usize::from(*len);
                if idx < 3 {
                    elems[idx] = value;
                    *len += 1;
                } else {
                    let mut vec = Vec::with_capacity(4);
                    vec.extend_from_slice(elems);
                    vec.push(value);
                    self.0 = SmallLevelsRepr::Heap(Box::new(vec));
                }
            }
            SmallLevelsRepr::Heap(vec) => vec.push(value),
        }
    }

    #[inline]
    pub fn try_reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        let needed = self.len().saturating_add(additional);
        if needed <= 3 && matches!(self.0, SmallLevelsRepr::Inline { .. }) {
            return Ok(());
        }
        match &mut self.0 {
            SmallLevelsRepr::Inline { len, elems } => {
                let mut vec = Vec::new();
                vec.try_reserve_exact(needed)?;
                vec.extend_from_slice(&elems[..usize::from(*len)]);
                self.0 = SmallLevelsRepr::Heap(Box::new(vec));
                Ok(())
            }
            SmallLevelsRepr::Heap(vec) => vec.try_reserve_exact(additional),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        match &self.0 {
            SmallLevelsRepr::Inline { .. } => 0,
            SmallLevelsRepr::Heap(vec) => vec.capacity(),
        }
    }

    #[inline]
    pub fn retained_heap_bytes(&self) -> usize {
        match &self.0 {
            SmallLevelsRepr::Inline { .. } => 0,
            SmallLevelsRepr::Heap(vec) => std::mem::size_of::<Vec<LevelId>>().saturating_add(
                vec.capacity()
                    .saturating_mul(std::mem::size_of::<LevelId>()),
            ),
        }
    }
}

impl Default for SmallLevels {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl std::ops::Deref for SmallLevels {
    type Target = [LevelId];

    #[inline]
    fn deref(&self) -> &[LevelId] {
        self.as_slice()
    }
}

impl AsRef<[LevelId]> for SmallLevels {
    #[inline]
    fn as_ref(&self) -> &[LevelId] {
        self.as_slice()
    }
}

impl std::fmt::Debug for SmallLevels {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}

impl PartialEq for SmallLevels {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SmallLevels {}

impl PartialEq<[LevelId]> for SmallLevels {
    #[inline]
    fn eq(&self, other: &[LevelId]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[LevelId]> for SmallLevels {
    #[inline]
    fn eq(&self, other: &&[LevelId]) -> bool {
        self.as_slice() == *other
    }
}

impl PartialEq<Vec<LevelId>> for SmallLevels {
    #[inline]
    fn eq(&self, other: &Vec<LevelId>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<[LevelId; N]> for SmallLevels {
    #[inline]
    fn eq(&self, other: &[LevelId; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl std::hash::Hash for SmallLevels {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl From<Vec<LevelId>> for SmallLevels {
    #[inline]
    fn from(vec: Vec<LevelId>) -> Self {
        if vec.len() <= 3 && vec.capacity() <= 3 {
            Self::from_slice(&vec)
        } else {
            Self(SmallLevelsRepr::Heap(Box::new(vec)))
        }
    }
}

impl From<&[LevelId]> for SmallLevels {
    #[inline]
    fn from(slice: &[LevelId]) -> Self {
        Self::from_slice(slice)
    }
}

impl<const N: usize> From<[LevelId; N]> for SmallLevels {
    #[inline]
    fn from(array: [LevelId; N]) -> Self {
        Self::from_slice(&array)
    }
}

impl FromIterator<LevelId> for SmallLevels {
    #[inline]
    fn from_iter<I: IntoIterator<Item = LevelId>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        let mut out = Self::with_capacity(lower);
        for level in iter {
            out.push(level);
        }
        out
    }
}

impl<'a> IntoIterator for &'a SmallLevels {
    type Item = &'a LevelId;
    type IntoIter = std::slice::Iter<'a, LevelId>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<'a> IntoIterator for &'a mut SmallLevels {
    type Item = &'a mut LevelId;
    type IntoIter = std::slice::IterMut<'a, LevelId>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl std::ops::DerefMut for SmallLevels {
    #[inline]
    fn deref_mut(&mut self) -> &mut [LevelId] {
        self.as_mut_slice()
    }
}

/// Compact inline-first storage for `ExprNode::NatLiteral` little-endian limbs.
///
/// Zero- and single-limb literals (`0..2^64`) require zero heap allocation;
/// multi-limb or explicitly over-provisioned vectors spill behind `Box<Vec<u64>>`.
#[derive(Clone)]
pub struct SmallLimbs(SmallLimbsRepr);

#[derive(Clone)]
enum SmallLimbsRepr {
    Inline {
        len: u8,
        limb: u64,
    },
    /// Thin pointer so `SmallLimbs` stays 16 bytes and `ExprNode` stays <= 32 bytes.
    #[allow(clippy::box_collection)]
    Heap(Box<Vec<u64>>),
}

impl SmallLimbs {
    #[inline]
    pub const fn new() -> Self {
        Self(SmallLimbsRepr::Inline { len: 0, limb: 0 })
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        if capacity <= 1 {
            Self::new()
        } else {
            Self(SmallLimbsRepr::Heap(Box::new(Vec::with_capacity(capacity))))
        }
    }

    #[inline]
    pub const fn one(value: u64) -> Self {
        Self(SmallLimbsRepr::Inline {
            len: 1,
            limb: value,
        })
    }

    #[inline]
    pub fn from_u64(value: u64) -> Self {
        if value == 0 {
            Self::new()
        } else {
            Self::one(value)
        }
    }

    #[inline]
    pub fn from_slice(slice: &[u64]) -> Self {
        match slice {
            [] => Self::new(),
            [value] => Self::one(*value),
            many => Self(SmallLimbsRepr::Heap(Box::new(many.to_vec()))),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u64] {
        match &self.0 {
            SmallLimbsRepr::Inline { len: 0, .. } => &[],
            SmallLimbsRepr::Inline { limb, .. } => std::slice::from_ref(limb),
            SmallLimbsRepr::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, value: u64) {
        match &mut self.0 {
            SmallLimbsRepr::Inline { len, limb } => {
                if *len == 0 {
                    *limb = value;
                    *len = 1;
                } else {
                    self.0 = SmallLimbsRepr::Heap(Box::new(vec![*limb, value]));
                }
            }
            SmallLimbsRepr::Heap(vec) => vec.push(value),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<u64> {
        match &mut self.0 {
            SmallLimbsRepr::Inline { len, limb } => {
                if *len == 0 {
                    None
                } else {
                    *len = 0;
                    Some(*limb)
                }
            }
            SmallLimbsRepr::Heap(vec) => vec.pop(),
        }
    }

    #[inline]
    pub fn retained_heap_bytes(&self) -> usize {
        match &self.0 {
            SmallLimbsRepr::Inline { .. } => 0,
            SmallLimbsRepr::Heap(vec) => std::mem::size_of::<Vec<u64>>()
                .saturating_add(vec.capacity().saturating_mul(std::mem::size_of::<u64>())),
        }
    }
}

impl Default for SmallLimbs {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl std::ops::Deref for SmallLimbs {
    type Target = [u64];

    #[inline]
    fn deref(&self) -> &[u64] {
        self.as_slice()
    }
}

impl AsRef<[u64]> for SmallLimbs {
    #[inline]
    fn as_ref(&self) -> &[u64] {
        self.as_slice()
    }
}

impl std::fmt::Debug for SmallLimbs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}

impl PartialEq for SmallLimbs {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SmallLimbs {}

impl PartialEq<[u64]> for SmallLimbs {
    #[inline]
    fn eq(&self, other: &[u64]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u64]> for SmallLimbs {
    #[inline]
    fn eq(&self, other: &&[u64]) -> bool {
        self.as_slice() == *other
    }
}

impl PartialEq<Vec<u64>> for SmallLimbs {
    #[inline]
    fn eq(&self, other: &Vec<u64>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<[u64; N]> for SmallLimbs {
    #[inline]
    fn eq(&self, other: &[u64; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<&[u64; N]> for SmallLimbs {
    #[inline]
    fn eq(&self, other: &&[u64; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl std::hash::Hash for SmallLimbs {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl From<Vec<u64>> for SmallLimbs {
    #[inline]
    fn from(vec: Vec<u64>) -> Self {
        if vec.len() <= 1 && vec.capacity() <= 1 {
            Self::from_slice(&vec)
        } else {
            Self(SmallLimbsRepr::Heap(Box::new(vec)))
        }
    }
}

impl From<&[u64]> for SmallLimbs {
    #[inline]
    fn from(slice: &[u64]) -> Self {
        Self::from_slice(slice)
    }
}

impl<const N: usize> From<[u64; N]> for SmallLimbs {
    #[inline]
    fn from(array: [u64; N]) -> Self {
        Self::from_slice(&array)
    }
}

impl FromIterator<u64> for SmallLimbs {
    #[inline]
    fn from_iter<I: IntoIterator<Item = u64>>(iter: I) -> Self {
        let mut out = Self::new();
        for limb in iter {
            out.push(limb);
        }
        out
    }
}

impl<'a> IntoIterator for &'a SmallLimbs {
    type Item = &'a u64;
    type IntoIter = std::slice::Iter<'a, u64>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

/// Checker-owned expression node. Recursive shape is represented by arena indexes.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ExprNode {
    Bound {
        index: u32,
    },
    Free {
        name: WireName,
    },
    Meta {
        name: WireName,
    },
    Sort {
        level: LevelId,
    },
    Constant {
        name: WireName,
        levels: SmallLevels,
    },
    Apply {
        function: ExprId,
        argument: ExprId,
    },
    Lambda {
        binder_name: WireName,
        binder_type: ExprId,
        body: ExprId,
        style: BinderStyle,
    },
    Forall {
        binder_name: WireName,
        binder_type: ExprId,
        body: ExprId,
        style: BinderStyle,
    },
    Let {
        declaration_name: WireName,
        type_: ExprId,
        value: ExprId,
        body: ExprId,
        non_dependent: bool,
    },
    NatLiteral {
        limbs_le: SmallLimbs,
    },
    StringLiteral(String),
    Metadata {
        entries: Vec<(WireName, MetadataValue)>,
        expression: ExprId,
    },
    Projection {
        structure_name: WireName,
        index: u64,
        expression: ExprId,
    },
}

const _: () = assert!(std::mem::size_of::<SmallLevels>() == 16);
const _: () = assert!(std::mem::size_of::<SmallLimbs>() == 16);
const _: () = assert!(std::mem::size_of::<ExprNode>() <= 32);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<ExprNode>() == 32);
#[cfg(target_pointer_width = "32")]
const _: () = assert!(std::mem::size_of::<ExprNode>() == 24);

impl ExprNode {
    /// Structural node equality ignoring binder names, binder styles, let
    /// declaration names, and metadata payloads (Lean 4 alpha-equivalence).
    #[inline]
    pub(crate) fn alpha_eq(&self, other: &ExprNode) -> bool {
        match (self, other) {
            (ExprNode::Bound { index: a }, ExprNode::Bound { index: b }) => a == b,
            (ExprNode::Free { name: a }, ExprNode::Free { name: b }) => a == b,
            (ExprNode::Meta { name: a }, ExprNode::Meta { name: b }) => a == b,
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => a == b,
            (
                ExprNode::Constant {
                    name: na,
                    levels: la,
                },
                ExprNode::Constant {
                    name: nb,
                    levels: lb,
                },
            ) => na == nb && la == lb,
            (
                ExprNode::Apply {
                    function: fa,
                    argument: aa,
                },
                ExprNode::Apply {
                    function: fb,
                    argument: ab,
                },
            ) => fa == fb && aa == ab,
            (
                ExprNode::Lambda {
                    binder_type: ta,
                    body: ba,
                    ..
                },
                ExprNode::Lambda {
                    binder_type: tb,
                    body: bb,
                    ..
                },
            )
            | (
                ExprNode::Forall {
                    binder_type: ta,
                    body: ba,
                    ..
                },
                ExprNode::Forall {
                    binder_type: tb,
                    body: bb,
                    ..
                },
            ) => ta == tb && ba == bb,
            (
                ExprNode::Let {
                    type_: ta,
                    value: va,
                    body: ba,
                    non_dependent: na,
                    ..
                },
                ExprNode::Let {
                    type_: tb,
                    value: vb,
                    body: bb,
                    non_dependent: nb,
                    ..
                },
            ) => ta == tb && va == vb && ba == bb && na == nb,
            (ExprNode::NatLiteral { limbs_le: a }, ExprNode::NatLiteral { limbs_le: b }) => a == b,
            (ExprNode::StringLiteral(a), ExprNode::StringLiteral(b)) => a == b,
            (
                ExprNode::Metadata { expression: a, .. },
                ExprNode::Metadata { expression: b, .. },
            ) => a == b,
            (
                ExprNode::Projection {
                    structure_name: sa,
                    index: ia,
                    expression: ea,
                },
                ExprNode::Projection {
                    structure_name: sb,
                    index: ib,
                    expression: eb,
                },
            ) => sa == sb && ia == ib && ea == eb,
            _ => false,
        }
    }

    #[inline]
    fn alpha_hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use std::hash::Hash as _;
        std::mem::discriminant(self).hash(state);
        match self {
            ExprNode::Bound { index } => index.hash(state),
            ExprNode::Free { name } | ExprNode::Meta { name } => name.hash(state),
            ExprNode::Sort { level } => level.hash(state),
            ExprNode::Constant { name, levels } => {
                name.hash(state);
                levels.hash(state);
            }
            ExprNode::Apply { function, argument } => {
                function.hash(state);
                argument.hash(state);
            }
            ExprNode::Lambda {
                binder_type, body, ..
            }
            | ExprNode::Forall {
                binder_type, body, ..
            } => {
                binder_type.hash(state);
                body.hash(state);
            }
            ExprNode::Let {
                type_,
                value,
                body,
                non_dependent,
                ..
            } => {
                type_.hash(state);
                value.hash(state);
                body.hash(state);
                non_dependent.hash(state);
            }
            ExprNode::NatLiteral { limbs_le } => limbs_le.hash(state),
            ExprNode::StringLiteral(s) => s.hash(state),
            ExprNode::Metadata { expression, .. } => expression.hash(state),
            ExprNode::Projection {
                structure_name,
                index,
                expression,
            } => {
                structure_name.hash(state);
                index.hash(state);
                expression.hash(state);
            }
        }
    }
}

pub(crate) fn usize_units(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

#[inline]
pub(crate) fn name_owned_units(name: &WireName) -> u64 {
    name.owned_units()
}

fn metadata_owned_units(value: &MetadataValue) -> u64 {
    match value {
        MetadataValue::Text(text) => usize_units(text.len()),
        MetadataValue::Name(name) => name_owned_units(name),
        MetadataValue::Bool(_)
        | MetadataValue::Nat(_)
        | MetadataValue::Int(_)
        | MetadataValue::Syntax(_) => 0,
    }
}

#[inline]
pub(crate) fn level_owned_units(node: &LevelNode) -> u64 {
    1u64.saturating_add(match node {
        LevelNode::Parameter(name) | LevelNode::Meta(name) => name_owned_units(name),
        LevelNode::Zero | LevelNode::Succ(_) | LevelNode::Max(_, _) | LevelNode::IMax(_, _) => 0,
    })
}

#[inline]
pub(crate) fn expression_owned_units(node: &ExprNode) -> u64 {
    let payload = match node {
        ExprNode::Bound { .. } | ExprNode::Sort { .. } | ExprNode::Apply { .. } => 0,
        ExprNode::Free { name } | ExprNode::Meta { name } => name_owned_units(name),
        ExprNode::Constant { name, levels } => {
            name_owned_units(name).saturating_add(usize_units(levels.len()))
        }
        ExprNode::Lambda { binder_name, .. } | ExprNode::Forall { binder_name, .. } => {
            name_owned_units(binder_name)
        }
        ExprNode::Let {
            declaration_name, ..
        } => name_owned_units(declaration_name),
        ExprNode::NatLiteral { limbs_le } => usize_units(limbs_le.len()),
        ExprNode::StringLiteral(text) => usize_units(text.len()),
        ExprNode::Metadata { entries, .. } => entries.iter().fold(0u64, |units, (name, value)| {
            units
                .saturating_add(1)
                .saturating_add(name_owned_units(name))
                .saturating_add(metadata_owned_units(value))
        }),
        ExprNode::Projection { structure_name, .. } => name_owned_units(structure_name),
    };
    1u64.saturating_add(payload)
}

#[derive(Default)]
struct WireExprHasher(u64);

impl WireExprHasher {
    #[inline]
    fn mix(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl std::hash::Hasher for WireExprHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.mix(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rest.len()].copy_from_slice(rest);
            self.mix(u64::from_le_bytes(tail));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.mix(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.mix(u64::try_from(value).unwrap_or(u64::MAX));
    }
}

/// Heap payload beyond the inline expression node. Arena capacities account
/// for the inline storage separately; shared names are charged conservatively.
fn expression_retained_bytes(node: &ExprNode) -> usize {
    match node {
        ExprNode::Bound { .. } | ExprNode::Sort { .. } | ExprNode::Apply { .. } => 0,
        ExprNode::Free { name } | ExprNode::Meta { name } => name.retained_bytes(),
        ExprNode::Constant { name, levels } => name
            .retained_bytes()
            .saturating_add(levels.retained_heap_bytes()),
        ExprNode::Lambda { binder_name, .. } | ExprNode::Forall { binder_name, .. } => {
            binder_name.retained_bytes()
        }
        ExprNode::Let {
            declaration_name, ..
        } => declaration_name.retained_bytes(),
        ExprNode::NatLiteral { limbs_le } => limbs_le.retained_heap_bytes(),
        ExprNode::StringLiteral(text) => text.capacity(),
        ExprNode::Metadata { entries, .. } => entries.iter().fold(
            entries
                .capacity()
                .saturating_mul(std::mem::size_of::<(WireName, MetadataValue)>()),
            |bytes, (name, value)| {
                bytes
                    .saturating_add(name.retained_bytes())
                    .saturating_add(match value {
                        MetadataValue::Text(text) => text.capacity(),
                        MetadataValue::Name(name) => name.retained_bytes(),
                        MetadataValue::Bool(_)
                        | MetadataValue::Nat(_)
                        | MetadataValue::Int(_)
                        | MetadataValue::Syntax(_) => 0,
                    })
            },
        ),
        ExprNode::Projection { structure_name, .. } => structure_name.retained_bytes(),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ExpressionSpineHeads {
    pub(crate) direct: ExprId,
    pub(crate) unwrapped: ExprId,
}

fn index_expression_spines(nodes: &[ExprNode]) -> Option<Vec<ExpressionSpineHeads>> {
    let mut heads: Vec<ExpressionSpineHeads> = Vec::new();
    heads.try_reserve_exact(nodes.len()).ok()?;
    for (index, node) in nodes.iter().enumerate() {
        let id = ExprId::from_index(index)?;
        let head = match node {
            ExprNode::Apply { function, .. } => *heads.get(function.index())?,
            ExprNode::Metadata { expression, .. } => ExpressionSpineHeads {
                direct: id,
                unwrapped: heads.get(expression.index())?.unwrapped,
            },
            _ => ExpressionSpineHeads {
                direct: id,
                unwrapped: id,
            },
        };
        heads.push(head);
    }
    Some(heads)
}

struct WireExprData {
    nodes: Vec<ExprNode>,
    levels: Vec<LevelNode>,
    /// Lazily computed index of application heads with and without metadata peeling.
    /// Arenas with forward spine edges yield `None` and use the walked lookup.
    spine_heads: std::sync::OnceLock<Option<Vec<ExpressionSpineHeads>>>,
    /// Lazily computed structural hash of `(nodes, levels)` (`0` = uncomputed;
    /// computed hashes are mapped to non-zero via `h | 1` when zero).
    hash: std::sync::atomic::AtomicU64,
    /// Lazily computed alpha-structural hash ignoring binder names/styles (`0` = uncomputed).
    alpha_hash: std::sync::atomic::AtomicU64,
    /// Lazily computed owned storage estimate for optional retention policies,
    /// never identity or semantic fuel (`0` = uncomputed).
    retained_bytes: std::sync::atomic::AtomicUsize,
    /// Lazily computed total owned units (`expression_owned_units` + `level_owned_units`)
    /// for O(1) materialization-budget fit checks (`0` = uncomputed for non-empty arenas).
    owned_units: std::sync::atomic::AtomicU64,
    /// Lazily computed presence of any `ExprNode::Free` in `nodes` (`0` = uncomputed,
    /// `1` = false, `2` = true).
    contains_free: std::sync::atomic::AtomicU8,
    /// True when constructed by a canonical compact copier/composer whose output
    /// is idempotent under `copy_subterm_with` (strictly backward-only, no dead nodes).
    compact: bool,
}

impl WireExprData {
    #[inline]
    fn cached_hash(&self) -> u64 {
        use std::sync::atomic::Ordering;
        let existing = self.hash.load(Ordering::Relaxed);
        if existing != 0 {
            return existing;
        }
        use std::hash::{Hash as _, Hasher as _};
        let mut hasher = WireExprHasher::default();
        self.nodes.hash(&mut hasher);
        self.levels.hash(&mut hasher);
        let h = hasher.finish();
        let non_zero = if h == 0 { 1 } else { h };
        self.hash.store(non_zero, Ordering::Relaxed);
        non_zero
    }

    #[inline]
    fn alpha_cached_hash(&self) -> u64 {
        use std::sync::atomic::Ordering;
        let existing = self.alpha_hash.load(Ordering::Relaxed);
        if existing != 0 {
            return existing;
        }
        use std::hash::{Hash as _, Hasher as _};
        let mut hasher = WireExprHasher::default();
        self.nodes.len().hash(&mut hasher);
        for node in &self.nodes {
            node.alpha_hash(&mut hasher);
        }
        self.levels.hash(&mut hasher);
        let h = hasher.finish();
        let non_zero = if h == 0 { 1 } else { h };
        self.alpha_hash.store(non_zero, Ordering::Relaxed);
        non_zero
    }

    fn compute_retained_bytes(&self) -> usize {
        let node_bytes = self
            .nodes
            .capacity()
            .saturating_mul(std::mem::size_of::<ExprNode>());
        let level_bytes = self
            .levels
            .capacity()
            .saturating_mul(std::mem::size_of::<LevelNode>());
        let spine_bytes = self
            .spine_heads
            .get()
            .and_then(Option::as_ref)
            .map_or(0, |heads| {
                heads
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ExpressionSpineHeads>())
            });
        let arena_bytes = std::mem::size_of::<WireExprData>()
            .saturating_add(2 * std::mem::size_of::<usize>())
            .saturating_add(node_bytes)
            .saturating_add(level_bytes)
            .saturating_add(spine_bytes);
        let retained_bytes = self.nodes.iter().fold(arena_bytes, |bytes, node| {
            bytes.saturating_add(expression_retained_bytes(node))
        });
        self.levels.iter().fold(retained_bytes, |bytes, level| {
            bytes.saturating_add(match level {
                LevelNode::Parameter(name) | LevelNode::Meta(name) => name.retained_bytes(),
                LevelNode::Zero
                | LevelNode::Succ(_)
                | LevelNode::Max(_, _)
                | LevelNode::IMax(_, _) => 0,
            })
        })
    }
}

/// One independently decoded expression and all levels embedded in it.
///
/// Immutable arenas share their storage on clone through a single `Arc`.
/// Equality and hashing remain strictly structural while short-circuiting on
/// pointer identity and the lazily cached arena hash.
#[derive(Clone)]
pub struct WireExpr {
    data: std::sync::Arc<WireExprData>,
    root: ExprId,
}

impl std::fmt::Debug for WireExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WireExpr")
            .field("nodes", &self.data.nodes)
            .field("levels", &self.data.levels)
            .field("root", &self.root)
            .finish()
    }
}

impl PartialEq for WireExpr {
    fn eq(&self, other: &WireExpr) -> bool {
        if self.root != other.root {
            return false;
        }
        if std::sync::Arc::ptr_eq(&self.data, &other.data) {
            return true;
        }
        if self.data.nodes.len() != other.data.nodes.len()
            || self.data.levels.len() != other.data.levels.len()
        {
            return false;
        }
        if self.data.cached_hash() != other.data.cached_hash() {
            return false;
        }
        self.data.nodes == other.data.nodes && self.data.levels == other.data.levels
    }
}

impl Eq for WireExpr {}

impl std::hash::Hash for WireExpr {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.root.hash(state);
        self.data.cached_hash().hash(state);
    }
}

impl WireExpr {
    pub fn nodes(&self) -> &[ExprNode] {
        &self.data.nodes
    }

    pub fn levels(&self) -> &[LevelNode] {
        &self.data.levels
    }

    pub const fn root(&self) -> ExprId {
        self.root
    }

    #[inline]
    pub(crate) fn contains_free(&self) -> bool {
        use std::sync::atomic::Ordering;
        match self.data.contains_free.load(Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
        let has = self
            .data
            .nodes
            .iter()
            .any(|node| matches!(node, ExprNode::Free { .. }));
        self.data
            .contains_free
            .store(if has { 2 } else { 1 }, Ordering::Relaxed);
        has
    }

    #[inline]
    pub(crate) fn cached_hash(&self) -> u64 {
        use std::hash::{Hash as _, Hasher as _};
        let mut hasher = WireExprHasher::default();
        self.root.hash(&mut hasher);
        self.data.cached_hash().hash(&mut hasher);
        hasher.finish()
    }

    #[inline]
    pub(crate) fn data_addr(&self) -> usize {
        std::sync::Arc::as_ptr(&self.data).addr()
    }

    #[inline]
    pub(crate) fn alpha_cached_hash(&self) -> u64 {
        use std::hash::{Hash as _, Hasher as _};
        let mut hasher = WireExprHasher::default();
        self.root.hash(&mut hasher);
        self.data.alpha_cached_hash().hash(&mut hasher);
        hasher.finish()
    }

    /// Arena-layout alpha equality: ignores binder names, binder styles, let
    /// declaration names, and metadata payloads while short-circuiting on
    /// pointer identity and cached alpha hash.
    #[inline]
    pub(crate) fn alpha_eq(&self, other: &WireExpr) -> bool {
        if self.root != other.root {
            return false;
        }
        if std::sync::Arc::ptr_eq(&self.data, &other.data) {
            return true;
        }
        if self.data.nodes.len() != other.data.nodes.len()
            || self.data.levels.len() != other.data.levels.len()
        {
            return false;
        }
        if self.data.alpha_cached_hash() != other.data.alpha_cached_hash() {
            return false;
        }
        self.data.levels == other.data.levels
            && self
                .data
                .nodes
                .iter()
                .zip(&other.data.nodes)
                .all(|(a, b)| a.alpha_eq(b))
    }

    /// Storage retained by the immutable arena, including universe nodes,
    /// payloads, and spare vector capacity. Computed lazily on first query.
    #[inline]
    pub(crate) fn retained_bytes(&self) -> usize {
        use std::sync::atomic::Ordering;
        let cached = self.data.retained_bytes.load(Ordering::Relaxed);
        if cached != 0 {
            return cached;
        }
        let bytes = self.data.compute_retained_bytes().max(1);
        self.data.retained_bytes.store(bytes, Ordering::Relaxed);
        bytes
    }

    /// Total owned units (`expression_owned_units` + `level_owned_units`), cached lazily.
    #[inline]
    pub(crate) fn owned_units(&self) -> u64 {
        use std::sync::atomic::Ordering;
        if self.data.nodes.is_empty() && self.data.levels.is_empty() {
            return 0;
        }
        let cached = self.data.owned_units.load(Ordering::Relaxed);
        if cached != 0 {
            return cached;
        }
        let units = self
            .data
            .nodes
            .iter()
            .map(expression_owned_units)
            .chain(self.data.levels.iter().map(level_owned_units))
            .fold(0_u64, u64::saturating_add)
            .max(1);
        self.data.owned_units.store(units, Ordering::Relaxed);
        units
    }

    #[inline]
    pub(crate) fn is_compact(&self) -> bool {
        self.data.compact
    }

    pub fn node(&self, id: ExprId) -> Option<&ExprNode> {
        self.data.nodes.get(id.index())
    }

    pub(crate) fn spine_heads(&self, id: ExprId) -> Option<ExpressionSpineHeads> {
        self.data
            .spine_heads
            .get_or_init(|| index_expression_spines(&self.data.nodes))
            .as_ref()?
            .get(id.index())
            .copied()
    }

    /// Return cached spine heads only when already indexed, without triggering
    /// an O(arena) table build on ephemeral one-shot delta-step arenas.
    #[inline]
    pub(crate) fn spine_heads_if_indexed(&self, id: ExprId) -> Option<ExpressionSpineHeads> {
        self.data
            .spine_heads
            .get()?
            .as_ref()?
            .get(id.index())
            .copied()
    }

    pub fn level(&self, id: LevelId) -> Option<&LevelNode> {
        self.data.levels.get(id.index())
    }

    pub(crate) fn from_parts(
        nodes: Vec<ExprNode>,
        levels: Vec<LevelNode>,
        root: ExprId,
    ) -> WireExpr {
        Self::from_parts_inner(nodes, levels, root, false, 0)
    }

    pub(crate) fn from_parts_with_units(
        nodes: Vec<ExprNode>,
        levels: Vec<LevelNode>,
        root: ExprId,
        owned_units: u64,
    ) -> WireExpr {
        let cached = if nodes.is_empty() && levels.is_empty() {
            0
        } else {
            owned_units.max(1)
        };
        Self::from_parts_inner(nodes, levels, root, false, cached)
    }

    pub(crate) fn from_compact_parts(
        nodes: Vec<ExprNode>,
        levels: Vec<LevelNode>,
        root: ExprId,
    ) -> WireExpr {
        Self::from_parts_inner(nodes, levels, root, true, 0)
    }

    pub(crate) fn from_compact_parts_with_units(
        nodes: Vec<ExprNode>,
        levels: Vec<LevelNode>,
        root: ExprId,
        owned_units: u64,
    ) -> WireExpr {
        let cached = if nodes.is_empty() && levels.is_empty() {
            0
        } else {
            owned_units.max(1)
        };
        Self::from_parts_inner(nodes, levels, root, true, cached)
    }

    fn from_parts_inner(
        nodes: Vec<ExprNode>,
        levels: Vec<LevelNode>,
        root: ExprId,
        compact: bool,
        owned_units: u64,
    ) -> WireExpr {
        WireExpr {
            data: std::sync::Arc::new(WireExprData {
                nodes,
                levels,
                spine_heads: std::sync::OnceLock::new(),
                hash: std::sync::atomic::AtomicU64::new(0),
                alpha_hash: std::sync::atomic::AtomicU64::new(0),
                retained_bytes: std::sync::atomic::AtomicUsize::new(0),
                owned_units: std::sync::atomic::AtomicU64::new(owned_units),
                contains_free: std::sync::atomic::AtomicU8::new(0),
                compact,
            }),
            root,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeLimit {
    InputBytes,
    ProducedUnits,
}

/// Caller-owned limits for one decode.
///
/// Produced units count arena nodes, name components, metadata entries, and
/// arbitrary-precision natural limbs. Input bytes are admitted as one bounded
/// slice before semantic parsing starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodeBudget {
    pub max_input_bytes: u64,
    pub max_produced_units: u64,
}

impl DecodeBudget {
    pub const fn new(max_input_bytes: u64, max_produced_units: u64) -> DecodeBudget {
        DecodeBudget {
            max_input_bytes,
            max_produced_units,
        }
    }

    pub const fn unlimited() -> DecodeBudget {
        DecodeBudget::new(u64::MAX, u64::MAX)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecodeStop {
    Resource {
        limit: DecodeLimit,
        allowed: u64,
        observed: u64,
        at: usize,
    },
    Cancelled {
        at: usize,
        polls: u64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MalformedKind {
    Truncated,
    LengthExceedsAddressSpace,
    InvalidUtf8,
    SchemaName,
    SchemaVersion,
    TrailingBytes,
    UnknownNameTag(u8),
    AnonymousNameComponent,
    UnknownLevelTag(u8),
    LevelDepth,
    UnknownExprTag(u8),
    BoundIndex,
    UnknownBinderTag(u8),
    NonCanonicalBool(u8),
    UnknownMetadataTag(u8),
    NonCanonicalNat,
    ArenaOverflow,
    ValueStack,
    /// A shared-transport record names a record at or after itself.
    ForwardReference,
    /// A shared-transport record other than the root is never referenced.
    UnreferencedRecord,
    /// A shared-transport table has no records, so it has no root.
    EmptyTable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Malformed {
    pub at: usize,
    pub kind: MalformedKind,
}

/// Malformedness is a completed verdict about the bytes. Resource/cancellation is a
/// typed non-answer and cannot be collapsed into it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecodeOutcome<T> {
    Complete(Result<T, Malformed>),
    Inconclusive(DecodeStop),
}

enum StepError {
    Malformed(Malformed),
    Stopped(DecodeStop),
}

struct Reader<'a, 'p> {
    bytes: &'a [u8],
    at: usize,
    budget: DecodeBudget,
    produced_units: u64,
    polls: u64,
    cancelled: &'p mut dyn FnMut() -> bool,
}

impl<'a, 'p> Reader<'a, 'p> {
    fn new(
        bytes: &'a [u8],
        budget: DecodeBudget,
        cancelled: &'p mut dyn FnMut() -> bool,
    ) -> Reader<'a, 'p> {
        Reader {
            bytes,
            at: 0,
            budget,
            produced_units: 0,
            polls: 0,
            cancelled,
        }
    }

    fn malformed(&self, kind: MalformedKind) -> StepError {
        StepError::Malformed(Malformed { at: self.at, kind })
    }

    fn admit_input(&mut self) -> Result<(), StepError> {
        self.checkpoint()?;
        let observed = u64::try_from(self.bytes.len())
            .map_err(|_| self.malformed(MalformedKind::LengthExceedsAddressSpace))?;
        if observed > self.budget.max_input_bytes {
            return Err(StepError::Stopped(DecodeStop::Resource {
                limit: DecodeLimit::InputBytes,
                allowed: self.budget.max_input_bytes,
                observed,
                at: self.at,
            }));
        }
        Ok(())
    }

    fn checkpoint(&mut self) -> Result<(), StepError> {
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            return Err(StepError::Stopped(DecodeStop::Cancelled {
                at: self.at,
                polls: self.polls,
            }));
        }
        Ok(())
    }

    fn charge_unit(&mut self) -> Result<(), StepError> {
        self.checkpoint()?;
        let observed = self.produced_units.saturating_add(1);
        if observed > self.budget.max_produced_units {
            return Err(StepError::Stopped(DecodeStop::Resource {
                limit: DecodeLimit::ProducedUnits,
                allowed: self.budget.max_produced_units,
                observed,
                at: self.at,
            }));
        }
        self.produced_units = observed;
        Ok(())
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], StepError> {
        self.checkpoint()?;
        let Some(end) = self.at.checked_add(count) else {
            return Err(self.malformed(MalformedKind::LengthExceedsAddressSpace));
        };
        if end > self.bytes.len() {
            return Err(self.malformed(MalformedKind::Truncated));
        }
        if end as u64 > self.budget.max_input_bytes {
            return Err(StepError::Stopped(DecodeStop::Resource {
                limit: DecodeLimit::InputBytes,
                allowed: self.budget.max_input_bytes,
                observed: end as u64,
                at: self.at,
            }));
        }
        let result = &self.bytes[self.at..end];
        self.at = end;
        Ok(result)
    }

    fn u8(&mut self) -> Result<u8, StepError> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, StepError> {
        let raw = self.take(2)?;
        Ok(u16::from_le_bytes([raw[0], raw[1]]))
    }

    fn u32(&mut self) -> Result<u32, StepError> {
        let raw = self.take(4)?;
        Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn u64(&mut self) -> Result<u64, StepError> {
        let raw = self.take(8)?;
        Ok(u64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn i64(&mut self) -> Result<i64, StepError> {
        let raw = self.take(8)?;
        Ok(i64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn bool(&mut self) -> Result<bool, StepError> {
        let value = self.u8()?;
        match value {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(self.malformed(MalformedKind::NonCanonicalBool(other))),
        }
    }

    fn bytes(&mut self) -> Result<&'a [u8], StepError> {
        let count = self.u64()?;
        let count = usize::try_from(count)
            .map_err(|_| self.malformed(MalformedKind::LengthExceedsAddressSpace))?;
        self.take(count)
    }

    fn text(&mut self) -> Result<&'a str, StepError> {
        let raw = self.bytes()?;
        std::str::from_utf8(raw).map_err(|_| self.malformed(MalformedKind::InvalidUtf8))
    }

    fn schema(&mut self, expected: SchemaId) -> Result<(), StepError> {
        if self.text()? != expected.name {
            return Err(self.malformed(MalformedKind::SchemaName));
        }
        if self.u16()? != expected.version {
            return Err(self.malformed(MalformedKind::SchemaVersion));
        }
        Ok(())
    }

    fn finish(&self) -> Result<(), StepError> {
        if self.at == self.bytes.len() {
            Ok(())
        } else {
            Err(self.malformed(MalformedKind::TrailingBytes))
        }
    }
}

fn outcome<T>(result: Result<T, StepError>) -> DecodeOutcome<T> {
    match result {
        Ok(value) => DecodeOutcome::Complete(Ok(value)),
        Err(StepError::Malformed(error)) => DecodeOutcome::Complete(Err(error)),
        Err(StepError::Stopped(stop)) => DecodeOutcome::Inconclusive(stop),
    }
}

fn decode_name_value(reader: &mut Reader<'_, '_>) -> Result<WireName, StepError> {
    let count = reader.u64()?;
    let mut parts = Vec::new();
    for _ in 0..count {
        reader.charge_unit()?;
        let part = match reader.u8()? {
            NAME_STR => NamePart::Text(reader.text()?.to_owned()),
            NAME_NUM => NamePart::Numeric {
                value: reader.u64()?,
                overflowed: false,
            },
            NAME_NUM_OVERFLOW => NamePart::Numeric {
                value: reader.u64()?,
                overflowed: true,
            },
            NAME_ANON => return Err(reader.malformed(MalformedKind::AnonymousNameComponent)),
            tag => return Err(reader.malformed(MalformedKind::UnknownNameTag(tag))),
        };
        parts.push(part);
    }
    Ok(WireName::from_parts(parts))
}

struct LevelBuilder {
    nodes: Vec<LevelNode>,
    depths: Vec<u32>,
}

impl LevelBuilder {
    fn new() -> LevelBuilder {
        LevelBuilder {
            nodes: Vec::new(),
            depths: Vec::new(),
        }
    }

    fn push(&mut self, node: LevelNode, depth: u32, at: usize) -> Result<LevelId, StepError> {
        if depth > MAX_LEVEL_DEPTH || self.nodes.len() >= u32::MAX as usize {
            return Err(StepError::Malformed(Malformed {
                at,
                kind: if depth > MAX_LEVEL_DEPTH {
                    MalformedKind::LevelDepth
                } else {
                    MalformedKind::ArenaOverflow
                },
            }));
        }
        let id = LevelId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.depths.push(depth);
        Ok(id)
    }

    fn depth(&self, id: LevelId, at: usize) -> Result<u32, StepError> {
        self.depths.get(id.index()).copied().ok_or({
            StepError::Malformed(Malformed {
                at,
                kind: MalformedKind::ValueStack,
            })
        })
    }
}

#[derive(Clone, Copy)]
enum LevelTask {
    Read,
    BuildSucc,
    BuildMax,
    BuildIMax,
}

fn decode_level_value(
    reader: &mut Reader<'_, '_>,
    builder: &mut LevelBuilder,
) -> Result<LevelId, StepError> {
    let mut tasks = vec![LevelTask::Read];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            LevelTask::Read => {
                reader.charge_unit()?;
                let value = match reader.u8()? {
                    LEVEL_ZERO => Some(builder.push(LevelNode::Zero, 0, reader.at)?),
                    LEVEL_SUCC => {
                        tasks.push(LevelTask::BuildSucc);
                        tasks.push(LevelTask::Read);
                        None
                    }
                    LEVEL_MAX => {
                        tasks.push(LevelTask::BuildMax);
                        tasks.push(LevelTask::Read);
                        tasks.push(LevelTask::Read);
                        None
                    }
                    LEVEL_IMAX => {
                        tasks.push(LevelTask::BuildIMax);
                        tasks.push(LevelTask::Read);
                        tasks.push(LevelTask::Read);
                        None
                    }
                    LEVEL_PARAM => Some(builder.push(
                        LevelNode::Parameter(decode_name_value(reader)?),
                        0,
                        reader.at,
                    )?),
                    LEVEL_MVAR => Some(builder.push(
                        LevelNode::Meta(decode_name_value(reader)?),
                        0,
                        reader.at,
                    )?),
                    tag => return Err(reader.malformed(MalformedKind::UnknownLevelTag(tag))),
                };
                if let Some(value) = value {
                    values.push(value);
                }
            }
            LevelTask::BuildSucc => {
                let child = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let depth = builder.depth(child, reader.at)?.saturating_add(1);
                values.push(builder.push(LevelNode::Succ(child), depth, reader.at)?);
            }
            LevelTask::BuildMax | LevelTask::BuildIMax => {
                let right = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let left = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let depth = builder
                    .depth(left, reader.at)?
                    .max(builder.depth(right, reader.at)?)
                    .saturating_add(1);
                let node = match task {
                    LevelTask::BuildMax => LevelNode::Max(left, right),
                    LevelTask::BuildIMax => LevelNode::IMax(left, right),
                    LevelTask::Read | LevelTask::BuildSucc => {
                        return Err(reader.malformed(MalformedKind::ValueStack));
                    }
                };
                values.push(builder.push(node, depth, reader.at)?);
            }
        }
    }
    if values.len() == 1 {
        Ok(values[0])
    } else {
        Err(reader.malformed(MalformedKind::ValueStack))
    }
}

fn push_expr(nodes: &mut Vec<ExprNode>, node: ExprNode, at: usize) -> Result<ExprId, StepError> {
    if nodes.len() >= u32::MAX as usize {
        return Err(StepError::Malformed(Malformed {
            at,
            kind: MalformedKind::ArenaOverflow,
        }));
    }
    let id = ExprId(nodes.len() as u32);
    nodes.push(node);
    Ok(id)
}

fn binder_style(reader: &mut Reader<'_, '_>) -> Result<BinderStyle, StepError> {
    let tag = reader.u8()?;
    match tag {
        0 => Ok(BinderStyle::Default),
        1 => Ok(BinderStyle::Implicit),
        2 => Ok(BinderStyle::StrictImplicit),
        3 => Ok(BinderStyle::InstanceImplicit),
        other => Err(reader.malformed(MalformedKind::UnknownBinderTag(other))),
    }
}

fn metadata_entries(
    reader: &mut Reader<'_, '_>,
) -> Result<Vec<(WireName, MetadataValue)>, StepError> {
    let count = reader.u64()?;
    let mut entries = Vec::new();
    for _ in 0..count {
        reader.charge_unit()?;
        let key = decode_name_value(reader)?;
        let value = match reader.u8()? {
            DATA_STRING => MetadataValue::Text(reader.text()?.to_owned()),
            DATA_BOOL => MetadataValue::Bool(reader.bool()?),
            DATA_NAME => MetadataValue::Name(decode_name_value(reader)?),
            DATA_NAT => MetadataValue::Nat(reader.u64()?),
            DATA_INT => MetadataValue::Int(reader.i64()?),
            DATA_SYNTAX => MetadataValue::Syntax(reader.u64()?),
            tag => return Err(reader.malformed(MalformedKind::UnknownMetadataTag(tag))),
        };
        entries.push((key, value));
    }
    Ok(entries)
}

enum ExprTask {
    Read,
    BuildApply,
    BuildLambda(WireName),
    BuildForall(WireName),
    BuildLet(WireName),
    BuildMetadata(Vec<(WireName, MetadataValue)>),
    BuildProjection(WireName, u64),
}

fn decode_expr_value(
    reader: &mut Reader<'_, '_>,
    levels: &mut LevelBuilder,
) -> Result<(Vec<ExprNode>, ExprId), StepError> {
    let mut tasks = vec![ExprTask::Read];
    let mut values = Vec::new();
    let mut nodes = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            ExprTask::Read => {
                reader.charge_unit()?;
                let value = match reader.u8()? {
                    EXPR_BVAR => {
                        let index = reader.u32()?;
                        if index > MAX_BVAR_INDEX {
                            return Err(reader.malformed(MalformedKind::BoundIndex));
                        }
                        Some(push_expr(&mut nodes, ExprNode::Bound { index }, reader.at)?)
                    }
                    EXPR_FVAR => Some(push_expr(
                        &mut nodes,
                        ExprNode::Free {
                            name: decode_name_value(reader)?,
                        },
                        reader.at,
                    )?),
                    EXPR_MVAR => Some(push_expr(
                        &mut nodes,
                        ExprNode::Meta {
                            name: decode_name_value(reader)?,
                        },
                        reader.at,
                    )?),
                    EXPR_SORT => Some(push_expr(
                        &mut nodes,
                        ExprNode::Sort {
                            level: decode_level_value(reader, levels)?,
                        },
                        reader.at,
                    )?),
                    EXPR_CONST => {
                        let name = decode_name_value(reader)?;
                        let count = reader.u64()?;
                        let mut arguments = SmallLevels::new();
                        for _ in 0..count {
                            arguments.push(decode_level_value(reader, levels)?);
                        }
                        Some(push_expr(
                            &mut nodes,
                            ExprNode::Constant {
                                name,
                                levels: arguments,
                            },
                            reader.at,
                        )?)
                    }
                    EXPR_APP => {
                        tasks.push(ExprTask::BuildApply);
                        tasks.push(ExprTask::Read);
                        tasks.push(ExprTask::Read);
                        None
                    }
                    EXPR_LAM => {
                        let name = decode_name_value(reader)?;
                        tasks.push(ExprTask::BuildLambda(name));
                        tasks.push(ExprTask::Read);
                        tasks.push(ExprTask::Read);
                        None
                    }
                    EXPR_FORALL => {
                        let name = decode_name_value(reader)?;
                        tasks.push(ExprTask::BuildForall(name));
                        tasks.push(ExprTask::Read);
                        tasks.push(ExprTask::Read);
                        None
                    }
                    EXPR_LET => {
                        let name = decode_name_value(reader)?;
                        tasks.push(ExprTask::BuildLet(name));
                        tasks.push(ExprTask::Read);
                        tasks.push(ExprTask::Read);
                        tasks.push(ExprTask::Read);
                        None
                    }
                    EXPR_LIT_NAT => {
                        let count = reader.u64()?;
                        let mut limbs = SmallLimbs::new();
                        for _ in 0..count {
                            reader.charge_unit()?;
                            limbs.push(reader.u64()?);
                        }
                        if limbs.last() == Some(&0) {
                            return Err(reader.malformed(MalformedKind::NonCanonicalNat));
                        }
                        Some(push_expr(
                            &mut nodes,
                            ExprNode::NatLiteral { limbs_le: limbs },
                            reader.at,
                        )?)
                    }
                    EXPR_LIT_STR => Some(push_expr(
                        &mut nodes,
                        ExprNode::StringLiteral(reader.text()?.to_owned()),
                        reader.at,
                    )?),
                    EXPR_MDATA => {
                        let entries = metadata_entries(reader)?;
                        tasks.push(ExprTask::BuildMetadata(entries));
                        tasks.push(ExprTask::Read);
                        None
                    }
                    EXPR_PROJ => {
                        let name = decode_name_value(reader)?;
                        let index = reader.u64()?;
                        tasks.push(ExprTask::BuildProjection(name, index));
                        tasks.push(ExprTask::Read);
                        None
                    }
                    tag => return Err(reader.malformed(MalformedKind::UnknownExprTag(tag))),
                };
                if let Some(value) = value {
                    values.push(value);
                }
            }
            ExprTask::BuildApply => {
                let argument = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let function = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Apply { function, argument },
                    reader.at,
                )?);
            }
            ExprTask::BuildLambda(binder_name) => {
                let body = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let binder_type = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let style = binder_style(reader)?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Lambda {
                        binder_name,
                        binder_type,
                        body,
                        style,
                    },
                    reader.at,
                )?);
            }
            ExprTask::BuildForall(binder_name) => {
                let body = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let binder_type = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let style = binder_style(reader)?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Forall {
                        binder_name,
                        binder_type,
                        body,
                        style,
                    },
                    reader.at,
                )?);
            }
            ExprTask::BuildLet(declaration_name) => {
                let body = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let value = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let type_ = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                let non_dependent = reader.bool()?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Let {
                        declaration_name,
                        type_,
                        value,
                        body,
                        non_dependent,
                    },
                    reader.at,
                )?);
            }
            ExprTask::BuildMetadata(entries) => {
                let expression = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Metadata {
                        entries,
                        expression,
                    },
                    reader.at,
                )?);
            }
            ExprTask::BuildProjection(structure_name, index) => {
                let expression = values
                    .pop()
                    .ok_or_else(|| reader.malformed(MalformedKind::ValueStack))?;
                values.push(push_expr(
                    &mut nodes,
                    ExprNode::Projection {
                        structure_name,
                        index,
                        expression,
                    },
                    reader.at,
                )?);
            }
        }
    }

    if values.len() == 1 {
        Ok((nodes, values[0]))
    } else {
        Err(reader.malformed(MalformedKind::ValueStack))
    }
}

/// The sharing-preserving expression transport. Node payloads are exactly those
/// of [`SCHEMA_EXPR`] (names, levels and metadata stay inline), but the term is
/// a post-order table of records whose expression children are `u32` indices of
/// earlier records, and the last record is the root. A subterm shared in memory
/// is therefore sent, decoded and stored once: Init has proofs whose tree
/// encoding is 64 million nodes over 7,419 distinct ones.
pub const SCHEMA_EXPR_DAG: SchemaId = SchemaId {
    name: "fln.checker.expr-dag",
    version: 1,
};

fn dag_child(reader: &mut Reader<'_, '_>, referenced: &mut [bool]) -> Result<ExprId, StepError> {
    let index = reader.u32()? as usize;
    // Every record before the current one has a slot, so this bound is exactly
    // "an earlier record".
    let Some(slot) = referenced.get_mut(index) else {
        return Err(reader.malformed(MalformedKind::ForwardReference));
    };
    *slot = true;
    Ok(ExprId(index as u32))
}

fn decode_expr_dag_value(
    reader: &mut Reader<'_, '_>,
    levels: &mut LevelBuilder,
) -> Result<(Vec<ExprNode>, ExprId), StepError> {
    let count = reader.u64()?;
    let mut nodes = Vec::new();
    let mut referenced: Vec<bool> = Vec::new();
    for _ in 0..count {
        reader.charge_unit()?;
        let node = match reader.u8()? {
            EXPR_BVAR => {
                let index = reader.u32()?;
                if index > MAX_BVAR_INDEX {
                    return Err(reader.malformed(MalformedKind::BoundIndex));
                }
                ExprNode::Bound { index }
            }
            EXPR_FVAR => ExprNode::Free {
                name: decode_name_value(reader)?,
            },
            EXPR_MVAR => ExprNode::Meta {
                name: decode_name_value(reader)?,
            },
            EXPR_SORT => ExprNode::Sort {
                level: decode_level_value(reader, levels)?,
            },
            EXPR_CONST => {
                let name = decode_name_value(reader)?;
                let level_count = reader.u64()?;
                let mut arguments = SmallLevels::new();
                for _ in 0..level_count {
                    arguments.push(decode_level_value(reader, levels)?);
                }
                ExprNode::Constant {
                    name,
                    levels: arguments,
                }
            }
            EXPR_APP => {
                let function = dag_child(reader, &mut referenced)?;
                let argument = dag_child(reader, &mut referenced)?;
                ExprNode::Apply { function, argument }
            }
            tag @ (EXPR_LAM | EXPR_FORALL) => {
                let binder_name = decode_name_value(reader)?;
                let binder_type = dag_child(reader, &mut referenced)?;
                let body = dag_child(reader, &mut referenced)?;
                let style = binder_style(reader)?;
                if tag == EXPR_LAM {
                    ExprNode::Lambda {
                        binder_name,
                        binder_type,
                        body,
                        style,
                    }
                } else {
                    ExprNode::Forall {
                        binder_name,
                        binder_type,
                        body,
                        style,
                    }
                }
            }
            EXPR_LET => {
                let declaration_name = decode_name_value(reader)?;
                let type_ = dag_child(reader, &mut referenced)?;
                let value = dag_child(reader, &mut referenced)?;
                let body = dag_child(reader, &mut referenced)?;
                let non_dependent = reader.bool()?;
                ExprNode::Let {
                    declaration_name,
                    type_,
                    value,
                    body,
                    non_dependent,
                }
            }
            EXPR_LIT_NAT => {
                let limb_count = reader.u64()?;
                let mut limbs = SmallLimbs::new();
                for _ in 0..limb_count {
                    reader.charge_unit()?;
                    limbs.push(reader.u64()?);
                }
                if limbs.last() == Some(&0) {
                    return Err(reader.malformed(MalformedKind::NonCanonicalNat));
                }
                ExprNode::NatLiteral { limbs_le: limbs }
            }
            EXPR_LIT_STR => ExprNode::StringLiteral(reader.text()?.to_owned()),
            EXPR_MDATA => {
                let entries = metadata_entries(reader)?;
                let expression = dag_child(reader, &mut referenced)?;
                ExprNode::Metadata {
                    entries,
                    expression,
                }
            }
            EXPR_PROJ => {
                let structure_name = decode_name_value(reader)?;
                let index = reader.u64()?;
                let expression = dag_child(reader, &mut referenced)?;
                ExprNode::Projection {
                    structure_name,
                    index,
                    expression,
                }
            }
            tag => return Err(reader.malformed(MalformedKind::UnknownExprTag(tag))),
        };
        push_expr(&mut nodes, node, reader.at)?;
        referenced.push(false);
    }
    let Some(root) = nodes.len().checked_sub(1) else {
        return Err(reader.malformed(MalformedKind::EmptyTable));
    };
    // A table is one term: every record but the root feeds a later one.
    if referenced[..root].contains(&false) {
        return Err(reader.malformed(MalformedKind::UnreferencedRecord));
    }
    Ok((nodes, ExprId(root as u32)))
}

fn run_expr_dag(
    bytes: &[u8],
    budget: DecodeBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, StepError> {
    let mut reader = Reader::new(bytes, budget, cancelled);
    reader.admit_input()?;
    reader.schema(SCHEMA_EXPR_DAG)?;
    let mut levels = LevelBuilder::new();
    let (nodes, root) = decode_expr_dag_value(&mut reader, &mut levels)?;
    reader.finish()?;
    Ok(WireExpr::from_compact_parts(nodes, levels.nodes, root))
}

fn run_name(
    bytes: &[u8],
    budget: DecodeBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireName, StepError> {
    let mut reader = Reader::new(bytes, budget, cancelled);
    reader.admit_input()?;
    reader.schema(SCHEMA_NAME)?;
    let value = decode_name_value(&mut reader)?;
    reader.finish()?;
    Ok(value)
}

fn run_level(
    bytes: &[u8],
    budget: DecodeBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireLevel, StepError> {
    let mut reader = Reader::new(bytes, budget, cancelled);
    reader.admit_input()?;
    reader.schema(SCHEMA_LEVEL)?;
    let mut builder = LevelBuilder::new();
    let root = decode_level_value(&mut reader, &mut builder)?;
    reader.finish()?;
    Ok(WireLevel {
        nodes: builder.nodes,
        root,
    })
}

fn run_expr(
    bytes: &[u8],
    budget: DecodeBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, StepError> {
    let mut reader = Reader::new(bytes, budget, cancelled);
    reader.admit_input()?;
    reader.schema(SCHEMA_EXPR)?;
    let mut levels = LevelBuilder::new();
    let (nodes, root) = decode_expr_value(&mut reader, &mut levels)?;
    reader.finish()?;
    Ok(WireExpr::from_compact_parts(nodes, levels.nodes, root))
}

pub fn decode_name(bytes: &[u8], budget: DecodeBudget) -> DecodeOutcome<WireName> {
    decode_name_with(bytes, budget, || false)
}

pub fn decode_name_with(
    bytes: &[u8],
    budget: DecodeBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DecodeOutcome<WireName> {
    outcome(run_name(bytes, budget, &mut cancelled))
}

pub fn decode_level(bytes: &[u8], budget: DecodeBudget) -> DecodeOutcome<WireLevel> {
    decode_level_with(bytes, budget, || false)
}

pub fn decode_level_with(
    bytes: &[u8],
    budget: DecodeBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DecodeOutcome<WireLevel> {
    outcome(run_level(bytes, budget, &mut cancelled))
}

pub fn decode_expr(bytes: &[u8], budget: DecodeBudget) -> DecodeOutcome<WireExpr> {
    decode_expr_with(bytes, budget, || false)
}

pub fn decode_expr_with(
    bytes: &[u8],
    budget: DecodeBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DecodeOutcome<WireExpr> {
    outcome(run_expr(bytes, budget, &mut cancelled))
}

/// Decode the [`SCHEMA_EXPR_DAG`] transport into an arena that keeps its
/// sharing: a record referenced twice is one arena node.
pub fn decode_expr_dag(bytes: &[u8], budget: DecodeBudget) -> DecodeOutcome<WireExpr> {
    decode_expr_dag_with(bytes, budget, || false)
}

pub fn decode_expr_dag_with(
    bytes: &[u8],
    budget: DecodeBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DecodeOutcome<WireExpr> {
    outcome(run_expr_dag(bytes, budget, &mut cancelled))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{Hash, Hasher};

    fn padded_text(capacity: usize) -> String {
        let mut text = String::with_capacity(capacity);
        text.push('x');
        text
    }

    fn padded_name(capacity: usize) -> WireName {
        WireName::from_parts(vec![NamePart::Text(padded_text(capacity))])
    }

    fn fingerprint(term: &WireExpr) -> u64 {
        let mut hasher = WireExprHasher::default();
        term.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn spine_index_preserves_metadata_barriers_and_leaves_forward_edges_to_the_walk() {
        let local = ExprId(0);
        let projection = ExprId(1);
        let metadata = ExprId(2);
        let raw_application = ExprId(3);
        let wrapped_application = ExprId(4);
        let expr = WireExpr::from_parts(
            vec![
                ExprNode::StringLiteral("argument".to_owned()),
                ExprNode::Projection {
                    structure_name: padded_name(1),
                    index: 0,
                    expression: local,
                },
                ExprNode::Metadata {
                    entries: Vec::new(),
                    expression: projection,
                },
                ExprNode::Apply {
                    function: projection,
                    argument: local,
                },
                ExprNode::Apply {
                    function: metadata,
                    argument: local,
                },
            ],
            Vec::new(),
            wrapped_application,
        );
        let raw = expr.spine_heads(raw_application).unwrap();
        let wrapped = expr.spine_heads(wrapped_application).unwrap();
        assert_eq!((raw.direct, raw.unwrapped), (projection, projection));
        assert_eq!((wrapped.direct, wrapped.unwrapped), (metadata, projection));

        let forward = WireExpr::from_parts(
            vec![
                ExprNode::Apply {
                    function: ExprId(1),
                    argument: ExprId(1),
                },
                ExprNode::StringLiteral("head".to_owned()),
            ],
            Vec::new(),
            local,
        );
        assert!(forward.spine_heads(forward.root()).is_none());
    }

    #[test]
    fn spare_storage_changes_retention_but_not_expression_identity() {
        let tight = WireExpr::from_parts(
            vec![ExprNode::StringLiteral("x".to_owned())],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let mut nodes = Vec::with_capacity(512);
        nodes.push(ExprNode::StringLiteral(padded_text(4096)));
        let mut levels = Vec::with_capacity(512);
        levels.push(LevelNode::Zero);
        let reserved = WireExpr::from_parts(nodes, levels, ExprId::ZERO);
        assert_eq!(tight, reserved);
        assert_eq!(fingerprint(&tight), fingerprint(&reserved));
        assert!(reserved.retained_bytes() >= tight.retained_bytes() + 4095);
        assert_eq!(reserved.clone().retained_bytes(), reserved.retained_bytes());
    }

    #[test]
    fn retained_payloads_include_names_levels_literals_and_metadata() {
        const CAPACITY: usize = 4096;
        let mut limbs = Vec::with_capacity(CAPACITY);
        limbs.push(42);
        let numeric = WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: limbs.into(),
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        assert!(numeric.retained_bytes() >= CAPACITY * std::mem::size_of::<u64>());

        let universe = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Parameter(padded_name(CAPACITY))],
            ExprId::ZERO,
        );
        assert!(universe.retained_bytes() >= CAPACITY);

        let mut arguments = Vec::with_capacity(CAPACITY);
        arguments.push(LevelId::ZERO);
        let constant = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: padded_name(CAPACITY),
                levels: arguments.into(),
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        assert!(constant.retained_bytes() >= CAPACITY * (1 + std::mem::size_of::<LevelId>()));

        let metadata = WireExpr::from_parts(
            vec![
                ExprNode::Bound { index: 0 },
                ExprNode::Metadata {
                    entries: vec![
                        (
                            padded_name(CAPACITY),
                            MetadataValue::Text(padded_text(CAPACITY)),
                        ),
                        (
                            padded_name(CAPACITY),
                            MetadataValue::Name(padded_name(CAPACITY)),
                        ),
                    ],
                    expression: ExprId::ZERO,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("small index"),
        );
        assert!(metadata.retained_bytes() >= 4 * CAPACITY);
    }

    #[test]
    fn alpha_eq_ignores_binder_names_styles_and_metadata_while_preserving_structure() {
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.to_owned())]);
        let id = |n: usize| ExprId::from_index(n).expect("small id");
        let a_ty = ExprNode::Constant {
            name: name("A"),
            levels: SmallLevels::new(),
        };
        let b0 = ExprNode::Bound { index: 0 };
        let lam_x = WireExpr::from_parts(
            vec![
                a_ty.clone(),
                b0.clone(),
                ExprNode::Metadata {
                    entries: vec![(name("m1"), MetadataValue::Bool(true))],
                    expression: id(1),
                },
                ExprNode::Lambda {
                    binder_name: name("x"),
                    binder_type: id(0),
                    body: id(2),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(3),
        );
        let lam_y = WireExpr::from_parts(
            vec![
                a_ty.clone(),
                b0,
                ExprNode::Metadata {
                    entries: vec![(name("m2"), MetadataValue::Nat(99))],
                    expression: id(1),
                },
                ExprNode::Lambda {
                    binder_name: name("y"),
                    binder_type: id(0),
                    body: id(2),
                    style: BinderStyle::Implicit,
                },
            ],
            Vec::new(),
            id(3),
        );
        assert_ne!(lam_x, lam_y);
        assert!(lam_x.alpha_eq(&lam_y));
        assert_eq!(lam_x.alpha_cached_hash(), lam_y.alpha_cached_hash());

        let lam_other_bvar = WireExpr::from_parts(
            vec![
                a_ty,
                ExprNode::Bound { index: 1 },
                ExprNode::Metadata {
                    entries: vec![(name("m2"), MetadataValue::Nat(99))],
                    expression: id(1),
                },
                ExprNode::Lambda {
                    binder_name: name("y"),
                    binder_type: id(0),
                    body: id(2),
                    style: BinderStyle::Implicit,
                },
            ],
            Vec::new(),
            id(3),
        );
        assert!(!lam_x.alpha_eq(&lam_other_bvar));
    }
}
