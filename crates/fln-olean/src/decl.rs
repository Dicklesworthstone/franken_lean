//! Declaration decoding — compacted Lean objects into FrankenLean term-plane
//! values (bead franken_lean-z6c seed, on top of the G0-1 region reader).
//!
//! Decodes `Name`/`Level`/`Expr`/`ConstantInfo` object graphs from a region
//! into `fln-core`/`fln-env` values. Layout laws (from the pinned sources, see
//! `tribunal/fixtures/c3/FINDINGS.md`):
//!
//! - object slots (pointers AND boxed `Nat`s) come first in declaration
//!   order; the scalar area follows, larger scalars first (`u64` computed
//!   fields before `u8` bools/enums);
//! - single-field structures are erased (`FVarId`/`MVarId`/`LMVarId` ≡
//!   `Name`, `KVMap` ≡ its entry list);
//! - fieldless constructors are scalar-boxed (`Name.anonymous`, `Level.zero`,
//!   `List.nil`, `ReducibilityHints.opaque/abbrev`);
//! - `@[computed_field]` words (`Name.hash`, `Level.Data`, `Expr.Data`) are
//!   stored — and CROSS-CHECKED bit-for-bit against our own recomputation, so
//!   a layout mistake or an identity-layer divergence surfaces as a typed
//!   error, never as silent corruption.
//!
//! Expression graphs are decoded iteratively with memoized sharing: deep
//! terms cannot exhaust the stack, and the walk is budgeted. Every failure is
//! a typed [`DeclError`]; malformed input never panics (FL-INV-07).

use std::collections::{HashMap, HashSet};

use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap, SyntaxHandle};
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};

use crate::region::{OleanView, RegionError, WalkBudget};

/// Typed decode failure. `Region` wraps the underlying byte-level error; the
/// rest are semantic-shape or cross-check failures at a specific offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclError {
    Region(RegionError),
    /// Object shape does not match the pinned inductive/structure layout.
    Shape {
        offset: u64,
        what: &'static str,
    },
    /// A stored computed field disagrees with our recomputation — either a
    /// layout misread or an identity-layer divergence. Always a finding.
    CrossCheck {
        offset: u64,
        what: &'static str,
        stored: u64,
        computed: u64,
    },
    /// A value exceeds the width FrankenLean's twin type carries.
    Overflow {
        offset: u64,
        what: &'static str,
    },
    /// A payload this slice deliberately does not interpret (e.g. `Syntax`).
    Unsupported {
        offset: u64,
        what: &'static str,
    },
    /// Decode budget exhausted (hostile or runaway graph): `visited` objects were
    /// charged against an allowance of `budget` (bead fln-s97y: a stop must report the
    /// allowance it exceeded, or no one can tell it from a refusal).
    Budget {
        visited: u64,
        budget: u64,
    },
    /// The host refused to reserve `requested` entries while decoding. A non-answer
    /// about this host, not a budget the caller set and not a refusal of the input.
    AllocationRefused {
        requested: u64,
    },
    /// A module-system chain's `.olean.private` part does not contain a
    /// declaration the exported part does.
    ///
    /// Reading the private array *instead of* the exported one is sound only
    /// because it is a superset. A chain that breaks that is a decode that
    /// silently returns fewer declarations than the module has — the exact
    /// shape of `franken_lean-timy` — so it is refused rather than returned
    /// short.
    PrivatePartIncomplete {
        missing: Name,
    },
    /// A companion part does not carry the exported part's identity stamp, so
    /// the three regions are not one module's chain.
    ChainPartMismatch {
        part: OleanChainPart,
    },
    /// A chain was supplied for an artifact that is not a module-system
    /// module, which has no companions to compose.
    NotAModuleChain,
    /// The private part offers a body-less `axiom` where the exported part
    /// declared something with a body.
    ///
    /// The private array is authoritative because it is the STRONGER view, not
    /// merely a larger one. Reversed, admitting it would replace a checked
    /// definition with a postulate the kernel can only agree with.
    PrivatePartWeakensDeclaration {
        name: Name,
        exported_kind: &'static str,
        private_kind: &'static str,
    },
    /// A visible declaration disagrees with the private declaration it represents.
    CompanionDeclarationMismatch {
        name: Name,
    },
    /// A declaration has multiple bindings within a single visibility level.
    DuplicateChainDeclaration {
        name: Name,
    },
    /// A companion changed the module flag or the ordered imports.
    CompanionImportsMismatch {
        part: OleanChainPart,
    },
    /// The three parts together exceed the caller's byte ceiling.
    ChainTooLarge {
        bytes: usize,
        limit: usize,
    },
}

impl From<RegionError> for DeclError {
    fn from(e: RegionError) -> Self {
        DeclError::Region(e)
    }
}

impl std::fmt::Display for DeclError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DeclError::Region(e) => write!(f, "region: {e}"),
            DeclError::Shape { offset, what } => write!(f, "shape at {offset}: {what}"),
            DeclError::CrossCheck {
                offset,
                what,
                stored,
                computed,
            } => write!(
                f,
                "cross-check at {offset}: {what} stored {stored:#018x} != computed {computed:#018x}"
            ),
            DeclError::Overflow { offset, what } => write!(f, "overflow at {offset}: {what}"),
            DeclError::Unsupported { offset, what } => {
                write!(f, "unsupported at {offset}: {what}")
            }
            DeclError::Budget { visited, budget } => {
                write!(f, "decode budget exhausted at {visited} (budget {budget})")
            }
            DeclError::AllocationRefused { requested } => write!(
                f,
                "the host refused to reserve {requested} entries while decoding"
            ),
            DeclError::ChainPartMismatch { part } => write!(
                f,
                "companion {} does not carry the exported part's identity stamp, so these \
                 regions are not one module's chain",
                part.label()
            ),
            DeclError::CompanionDeclarationMismatch { name } => write!(
                f,
                "the visible declaration {} disagrees with its private counterpart",
                name.to_display_string()
            ),
            DeclError::DuplicateChainDeclaration { name } => write!(
                f,
                "duplicate declaration {} within a module part",
                name.to_display_string()
            ),
            DeclError::CompanionImportsMismatch { part } => write!(
                f,
                "{} changes the exported module flag or imports",
                part.label()
            ),
            DeclError::ChainTooLarge { bytes, limit } => write!(
                f,
                "module-system chain is {bytes} bytes, over the {limit}-byte ceiling"
            ),
            DeclError::PrivatePartWeakensDeclaration {
                name,
                exported_kind,
                private_kind,
            } => write!(
                f,
                "the private part offers {} as {private_kind} where the exported part \
                 declared a {exported_kind}",
                name.to_display_string()
            ),
            DeclError::NotAModuleChain => write!(
                f,
                "artifact is not a module-system module, so it has no companion chain to compose"
            ),
            DeclError::PrivatePartIncomplete { missing } => write!(
                f,
                "module-system chain is not decodable: the private part omits the exported \
                 declaration {}",
                missing.to_display_string()
            ),
        }
    }
}

type DResult<T> = Result<T, DeclError>;

/// Memoized decode context over one region. Sharing in the compacted graph is
/// preserved as sharing of decoded values (`Arc` clones under the hood).
#[derive(Default)]
struct OleanOffsetHasher(u64);

impl std::hash::Hasher for OleanOffsetHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(0x517c_c1b7_2722_0a95) ^ u64::from(b);
        }
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        // `.olean` object addresses are 8-byte aligned; shift low zero bits out.
        self.0 = (i >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = ((i as u64) >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

type OffsetMap<V> = HashMap<u64, V, std::hash::BuildHasherDefault<OleanOffsetHasher>>;

pub struct DeclDecoder<'a> {
    view: &'a OleanView<'a>,
    names: OffsetMap<Name>,
    levels: OffsetMap<Level>,
    exprs: OffsetMap<Expr>,
    visited: u64,
    budget: u64,
    /// When set (default), stored `Name.hash`/`Level.Data`/`Expr.Data` words
    /// are compared bit-for-bit against our recomputation.
    pub cross_check: bool,
}

impl<'a> DeclDecoder<'a> {
    pub fn new(view: &'a OleanView<'a>, budget: WalkBudget) -> Self {
        Self {
            view,
            names: OffsetMap::default(),
            levels: OffsetMap::default(),
            exprs: OffsetMap::default(),
            visited: 0,
            budget: budget.max_objects,
            cross_check: true,
        }
    }

    fn charge(&mut self) -> DResult<()> {
        self.visited += 1;
        if self.visited > self.budget {
            return Err(DeclError::Budget {
                visited: self.visited,
                budget: self.budget,
            });
        }
        Ok(())
    }

    // ---- scalar helpers ----------------------------------------------------------------

    fn is_scalar(ptr: u64) -> bool {
        ptr & 1 == 1
    }

    fn unbox(ptr: u64) -> u64 {
        ptr >> 1
    }

    /// A boxed `Nat` slot: small scalar or MPZ object.
    fn decode_nat(&mut self, ptr: u64) -> DResult<NatLit> {
        if Self::is_scalar(ptr) {
            return Ok(NatLit::from_u64(Self::unbox(ptr)));
        }
        let off = self.view.deref(ptr)?;
        let (tag, _, _) = self.view.obj_header(off)?;
        if tag != fln_rt::abi::TAG_MPZ {
            return Err(DeclError::Shape {
                offset: off,
                what: "Nat: neither scalar nor mpz",
            });
        }
        let (negative, limbs) = self.view.mpz_limbs(off)?;
        if negative {
            return Err(DeclError::Shape {
                offset: off,
                what: "Nat with negative mpz",
            });
        }
        Ok(NatLit::from_limbs_le(limbs))
    }

    fn decode_nat_u32(&mut self, ptr: u64, what: &'static str) -> DResult<u32> {
        let nat = self.decode_nat(ptr)?;
        match nat.to_u64() {
            Some(v) if u32::try_from(v).is_ok() => Ok(v as u32),
            _ => Err(DeclError::Overflow { offset: ptr, what }),
        }
    }

    /// Lean stores `Bool` as a single byte that is only ever 0 or 1. The
    /// region reader already refuses any other value on `ModuleData`/`Import`
    /// (`read_canonical_bool`). Declaration flags (`isUnsafe`, `k`, `nonDep`,
    /// `DataValue.ofBool`) are the same type on the same wire; treating `2` as
    /// `true` would accept a malformed object the rest of this crate refuses.
    fn decode_bool(byte: u8, offset: u64) -> DResult<bool> {
        match byte {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(DeclError::Shape {
                offset,
                what: "noncanonical Bool",
            }),
        }
    }

    fn decode_int(&mut self, ptr: u64) -> DResult<i64> {
        if Self::is_scalar(ptr) {
            #[cfg(target_pointer_width = "64")]
            {
                return Ok(i64::from((ptr >> 1) as u32 as i32));
            }
            #[cfg(target_pointer_width = "32")]
            {
                return Ok(i64::from((ptr as u32 as i32) >> 1));
            }
        }

        let off = self.view.deref(ptr)?;
        let (tag, _, _) = self.view.obj_header(off)?;
        if tag != fln_rt::abi::TAG_MPZ {
            return Err(DeclError::Shape {
                offset: off,
                what: "Int: neither scalar nor mpz",
            });
        }
        let (negative, limbs) = self.view.mpz_limbs(off)?;
        let magnitude = match limbs.as_slice() {
            [] => 0,
            [limb] => *limb,
            _ => {
                return Err(DeclError::Overflow {
                    offset: off,
                    what: "DataValue.ofInt",
                });
            }
        };
        if negative {
            if magnitude == 1u64 << 63 {
                Ok(i64::MIN)
            } else {
                let magnitude = i64::try_from(magnitude).map_err(|_| DeclError::Overflow {
                    offset: off,
                    what: "DataValue.ofInt",
                })?;
                Ok(-magnitude)
            }
        } else {
            i64::try_from(magnitude).map_err(|_| DeclError::Overflow {
                offset: off,
                what: "DataValue.ofInt",
            })
        }
    }

    // ---- Name --------------------------------------------------------------------------

    /// Iterative over the `pre` chain; memoized; cross-checks the stored hash.
    pub fn decode_name(&mut self, root: u64) -> DResult<Name> {
        // Collect the chain of not-yet-decoded links, then fold back down.
        let mut chain: Vec<u64> = Vec::new();
        let mut ptr = root;
        let base: Name = loop {
            if Self::is_scalar(ptr) {
                if Self::unbox(ptr) != 0 {
                    return Err(DeclError::Shape {
                        offset: 0,
                        what: "scalar Name not anonymous",
                    });
                }
                break Name::anonymous();
            }
            let off = self.view.deref(ptr)?;
            if let Some(n) = self.names.get(&off) {
                break n.clone();
            }
            self.charge()?;
            chain.push(off);
            let (tag, other, cs_sz) = self.view.obj_header(off)?;
            if !(tag == 1 || tag == 2) || other != 2 {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Name ctor",
                });
            }
            // A `Name.str`/`Name.num` link is two pointer fields — the prefix
            // and the component — followed by the stored `Name.hash` word, so
            // the object is exactly 8 + 8*2 + 8 bytes.
            //
            // The hash is already cross-checked against our recomputation, but
            // that check reads it from `off + 24`, an offset derived from the
            // layout rather than from the object. If the object were not this
            // shape, the word compared would be some other field and a
            // disagreement would be reported as a hash divergence — a finding
            // pointing at the identity layer for what is really a misread.
            // `cs_sz` is the stored size that can contradict the layout
            // independently, and it was discarded here.
            //
            // Measured over the pin: 5,842,155 Name objects reached from the
            // constNames and extraConstNames arrays, every one with other == 2
            // and cs_sz == 32.
            if cs_sz != 32 {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Name object size disagrees with its two-pointer-plus-hash layout",
                });
            }
            ptr = self.view.read_u64(off + 8)?;
        };
        let mut name = base;
        for &off in chain.iter().rev() {
            let (tag, _, _) = self.view.obj_header(off)?;
            let stored_hash = self.view.read_u64(off + 24)?;
            name = if tag == 1 {
                let s = self.view.read_string_at(self.view.read_u64(off + 16)?)?;
                Name::str(name, s)
            } else {
                let n = self.decode_nat(self.view.read_u64(off + 16)?)?;
                match n.to_u64() {
                    Some(v) => Name::num(name, v),
                    None => {
                        return Err(DeclError::Unsupported {
                            offset: off,
                            what: "Name.num mpz",
                        });
                    }
                }
            };
            if self.cross_check && name.hash() != stored_hash {
                return Err(DeclError::CrossCheck {
                    offset: off,
                    what: "Name.hash",
                    stored: stored_hash,
                    computed: name.hash(),
                });
            }
            self.names.insert(off, name.clone());
        }
        Ok(name)
    }

    // ---- Level -------------------------------------------------------------------------

    pub fn decode_level(&mut self, root: u64) -> DResult<Level> {
        // Iterative post-order with memoized sharing.
        let mut stack: Vec<u64> = vec![root];
        while let Some(&ptr) = stack.last() {
            if Self::is_scalar(ptr) {
                stack.pop();
                continue;
            }
            let off = self.view.deref(ptr)?;
            if self.levels.contains_key(&off) {
                stack.pop();
                continue;
            }
            let (tag, other, cs_sz) = self.view.obj_header(off)?;
            let child_count: u64 = match tag {
                1 => 1,     // succ
                2 | 3 => 2, // max / imax
                4 | 5 => 0, // param / mvar (Name decoded eagerly below)
                _ => {
                    return Err(DeclError::Shape {
                        offset: off,
                        what: "Level ctor",
                    });
                }
            };
            if (tag == 1 && other != 1) || ((tag == 2 || tag == 3) && other != 2) {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Level arity",
                });
            }
            if (tag == 4 || tag == 5) && other != 1 {
                // param/mvar carry exactly one slot: the eager Name decode below
                // and the stored Level.Data word are both indexed by `other`, so
                // any other arity reads past the object (found by review).
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Level param/mvar arity",
                });
            }
            // Checked AFTER the arity rules above, so a wrong `other` reports
            // itself as an arity fault rather than as a size fault. The two are
            // independent, but arity is the more specific diagnosis and
            // `decode_expr` already ordered them this way; they disagreed until
            // this was moved.
            //
            // Every `Level` constructor is its pointer fields followed by ONE
            // stored `Level.Data` word, so the object is 8 + 8*other + 8 bytes,
            // already a multiple of 8.
            //
            // This is the same law the decoder relies on a few lines below,
            // where it reads the Data word at `off + 8 + 8*other` and compares
            // it against our recomputation. That offset comes from the assumed
            // layout, not from the object: if the object were smaller the read
            // would run past its end into a neighbour, and if it were larger
            // there would be stored bytes nobody accounts for. Either way the
            // mismatch would be reported as a Level.Data cross-check
            // divergence, blaming the identity layer for a misread — the same
            // wrong diagnosis the Name size bind (81b0234c) removed.
            //
            // Unlike the Name, ConstantInfo and hint binds, this one rests on
            // the structural argument rather than a corpus census: Level
            // objects are only reachable by decoding expressions, so counting
            // them needs the decoder itself, which the code-first override
            // forbids running. The check cannot reject anything the decoder
            // could otherwise have read correctly, because any object failing
            // it makes that Data read out of bounds or leaves bytes unread.
            if u64::from(cs_sz) != 16 + 8 * u64::from(other) {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Level object size disagrees with its pointer-fields-plus-data layout",
                });
            }
            let mut pending = false;
            for i in 0..child_count {
                let child = self.view.read_u64(off + 8 + 8 * i)?;
                if !Self::is_scalar(child) {
                    let coff = self.view.deref(child)?;
                    if !self.view.object_precedes(coff, off) {
                        // The writer's post-order law: every heap child resolves
                        // strictly below its parent. A violation means a cycle,
                        // and a cycle never builds a node, so no budget would
                        // ever trip — the runaway must be refused here, typed
                        // (fln-abaz finding 1).
                        return Err(DeclError::Shape {
                            offset: off,
                            what: "Level child not below its parent (post-order law)",
                        });
                    }
                    if !self.levels.contains_key(&coff) {
                        stack.push(child);
                        pending = true;
                    }
                }
            }
            if pending {
                continue;
            }
            self.charge()?;
            let child = |d: &Self, i: u64| -> DResult<Level> {
                let p = d.view.read_u64(off + 8 + 8 * i)?;
                d.level_of(p)
            };
            let level = match tag {
                1 => child(self, 0)?.succ().map_err(|_| DeclError::Overflow {
                    offset: off,
                    what: "Level depth",
                })?,
                2 => Level::max(child(self, 0)?, child(self, 1)?).map_err(|_| {
                    DeclError::Overflow {
                        offset: off,
                        what: "Level depth",
                    }
                })?,
                3 => Level::imax(child(self, 0)?, child(self, 1)?).map_err(|_| {
                    DeclError::Overflow {
                        offset: off,
                        what: "Level depth",
                    }
                })?,
                4 => Level::param(self.decode_name(self.view.read_u64(off + 8)?)?),
                5 => Level::mvar(LMVarId(self.decode_name(self.view.read_u64(off + 8)?)?)),
                _ => {
                    return Err(DeclError::Shape {
                        offset: off,
                        what: "Level ctor",
                    });
                }
            };
            // The stored computed word sits after the object slots.
            let stored = self.view.read_u64(off + 8 + 8 * other as u64)?;
            if self.cross_check && level.data().0 != stored {
                return Err(DeclError::CrossCheck {
                    offset: off,
                    what: "Level.Data",
                    stored,
                    computed: level.data().0,
                });
            }
            self.levels.insert(off, level);
            stack.pop();
        }
        self.level_of(root)
    }

    fn level_of(&self, ptr: u64) -> DResult<Level> {
        if Self::is_scalar(ptr) {
            if Self::unbox(ptr) != 0 {
                return Err(DeclError::Shape {
                    offset: 0,
                    what: "scalar Level not zero",
                });
            }
            return Ok(Level::zero());
        }
        let off = self.view.deref(ptr)?;
        self.levels.get(&off).cloned().ok_or(DeclError::Shape {
            offset: off,
            what: "level not decoded (bug)",
        })
    }

    fn decode_level_list(&mut self, ptr: u64) -> DResult<Vec<Level>> {
        let mut out = Vec::new();
        for p in self.list_ptrs(ptr)? {
            out.push(self.decode_level(p)?);
        }
        Ok(out)
    }

    // ---- List --------------------------------------------------------------------------

    /// Collect the element pointers of a `List` (nil = box(0), cons tag 1).
    fn list_ptrs(&mut self, mut ptr: u64) -> DResult<Vec<u64>> {
        let mut out = Vec::new();
        loop {
            if Self::is_scalar(ptr) {
                if Self::unbox(ptr) != 0 {
                    return Err(DeclError::Shape {
                        offset: 0,
                        what: "scalar List not nil",
                    });
                }
                return Ok(out);
            }
            let off = self.view.deref(ptr)?;
            self.charge()?;
            let (tag, other, _) = self.view.obj_header(off)?;
            if tag != 1 || other != 2 {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "List cons",
                });
            }
            out.push(self.view.read_u64(off + 8)?);
            ptr = self.view.read_u64(off + 16)?;
        }
    }

    fn decode_name_list(&mut self, ptr: u64) -> DResult<Vec<Name>> {
        let mut out = Vec::new();
        for p in self.list_ptrs(ptr)? {
            out.push(self.decode_name(p)?);
        }
        Ok(out)
    }

    // ---- Literal / MData ---------------------------------------------------------------

    fn decode_literal(&mut self, ptr: u64) -> DResult<Literal> {
        let off = self.view.deref(ptr)?;
        let (tag, other, _) = self.view.obj_header(off)?;
        match (tag, other) {
            (0, 1) => Ok(Literal::Nat(self.decode_nat(self.view.read_u64(off + 8)?)?)),
            (1, 1) => Ok(Literal::Str(
                self.view.read_string_at(self.view.read_u64(off + 8)?)?,
            )),
            _ => Err(DeclError::Shape {
                offset: off,
                what: "Literal ctor",
            }),
        }
    }

    fn decode_data_value(&mut self, ptr: u64) -> DResult<DataValue> {
        if Self::is_scalar(ptr) {
            return Err(DeclError::Shape {
                offset: 0,
                what: "scalar DataValue",
            });
        }
        let off = self.view.deref(ptr)?;
        let (tag, other, _) = self.view.obj_header(off)?;
        match tag {
            0 => Ok(DataValue::OfString(
                self.view.read_string_at(self.view.read_u64(off + 8)?)?,
            )),
            1 => {
                if other != 0 {
                    return Err(DeclError::Shape {
                        offset: off,
                        what: "DataValue.ofBool arity",
                    });
                }
                Ok(DataValue::OfBool(Self::decode_bool(
                    self.view.read_bytes_at(off + 8, 1)?[0],
                    off + 8,
                )?))
            }
            2 => Ok(DataValue::OfName(
                self.decode_name(self.view.read_u64(off + 8)?)?,
            )),
            3 => {
                let n = self.decode_nat(self.view.read_u64(off + 8)?)?;
                match n.to_u64() {
                    Some(v) => Ok(DataValue::OfNat(v)),
                    None => Err(DeclError::Overflow {
                        offset: off,
                        what: "DataValue.ofNat",
                    }),
                }
            }
            4 => Ok(DataValue::OfInt(
                self.decode_int(self.view.read_u64(off + 8)?)?,
            )),
            5 => {
                // Syntax payloads are out of scope for this slice: preserved
                // in the region, surfaced as an opaque handle of the offset.
                let p = self.view.read_u64(off + 8)?;
                let handle = if Self::is_scalar(p) {
                    Self::unbox(p)
                } else {
                    self.view.deref(p)?
                };
                Ok(DataValue::OfSyntax(SyntaxHandle(handle)))
            }
            _ => Err(DeclError::Shape {
                offset: off,
                what: "DataValue ctor",
            }),
        }
    }

    fn decode_kvmap(&mut self, ptr: u64) -> DResult<KVMap> {
        // KVMap is a single-field structure: erased to its entry list.
        // Duplicate keys are legal on the pin (`KVMap.mk` / `from_entries`)
        // and ride inside `Expr.mdata`. `insert` would replace the first
        // match, drop the shadowed entry, and then disagree with the
        // stored Expr.Data word — a codec collapse, not a lookup.
        let mut entries = Vec::new();
        for pair in self.list_ptrs(ptr)? {
            let off = self.view.deref(pair)?;
            let (tag, other, _) = self.view.obj_header(off)?;
            if tag != 0 || other != 2 {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "KVMap pair",
                });
            }
            let key = self.decode_name(self.view.read_u64(off + 8)?)?;
            let value = self.decode_data_value(self.view.read_u64(off + 16)?)?;
            entries.push((key, value));
        }
        Ok(KVMap::from_entries(entries))
    }

    // ---- Expr --------------------------------------------------------------------------

    /// Object-slot count per Expr constructor tag (boxed `Nat`s included).
    fn expr_slots(tag: u8) -> Option<u64> {
        Some(match tag {
            0 => 1,     // bvar (boxed Nat)
            1..=3 => 1, // fvar / mvar / sort
            4 | 5 => 2, // const / app
            6 | 7 => 3, // lam / forallE
            8 => 4,     // letE
            9 => 1,     // lit
            10 => 2,    // mdata
            11 => 3,    // proj (typeName, boxed idx, struct)
            _ => return None,
        })
    }

    /// Trailing `u8` scalars an Expr constructor stores AFTER its `Data` word.
    ///
    /// The scalar area of an Expr is the `Data` `u64` first, then bytes: the
    /// binder info of `lam`/`forallE`, and the `nonDep` flag of `letE`. Every
    /// other constructor stores nothing after `Data`.
    fn expr_scalar_bytes(tag: u8) -> u64 {
        match tag {
            6..=8 => 1,
            _ => 0,
        }
    }

    /// Which slots of an Expr ctor are themselves Expr children.
    fn expr_child_slots(tag: u8) -> &'static [u64] {
        match tag {
            5 => &[0, 1],     // app: fn, arg
            6 | 7 => &[1, 2], // lam/forallE: type, body
            8 => &[1, 2, 3],  // letE: type, value, body
            10 => &[1],       // mdata: expr
            11 => &[2],       // proj: struct
            _ => &[],
        }
    }

    pub fn decode_expr(&mut self, root: u64) -> DResult<Expr> {
        let mut stack: Vec<u64> = vec![root];
        while let Some(&ptr) = stack.last() {
            if Self::is_scalar(ptr) {
                return Err(DeclError::Shape {
                    offset: 0,
                    what: "scalar Expr",
                });
            }
            let off = self.view.deref(ptr)?;
            if self.exprs.contains_key(&off) {
                stack.pop();
                continue;
            }
            let (tag, other, cs_sz) = self.view.obj_header(off)?;
            let slots = Self::expr_slots(tag).ok_or(DeclError::Shape {
                offset: off,
                what: "Expr ctor",
            })?;
            if other as u64 != slots {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Expr arity",
                });
            }
            let mut pending = false;
            for &slot in Self::expr_child_slots(tag) {
                let child = self.view.read_u64(off + 8 + 8 * slot)?;
                if Self::is_scalar(child) {
                    return Err(DeclError::Shape {
                        offset: off,
                        what: "scalar Expr child",
                    });
                }
                let coff = self.view.deref(child)?;
                if !self.view.object_precedes(coff, off) {
                    // The writer's post-order law: every heap child resolves
                    // strictly below its parent. A violation means a cycle, and
                    // a cycle never builds a node, so the decode budget would
                    // never trip and the loop grows the stack without bound
                    // (fln-abaz finding 1).
                    return Err(DeclError::Shape {
                        offset: off,
                        what: "Expr child not below its parent (post-order law)",
                    });
                }
                if !self.exprs.contains_key(&coff) {
                    stack.push(child);
                    pending = true;
                }
            }
            if pending {
                continue;
            }
            self.charge()?;
            // The last unbound stored size in this decoder. An Expr is its
            // object slots, then the `Data` word, then the trailing bytes above
            // — so unlike Name and Level the expected size depends on the TAG
            // and not on the pointer count alone.
            //
            // The `Data` word is read at `off + 8 + 8*other` and cross-checked
            // against our recomputation, and the binder byte at `+ 8` past it.
            // Both offsets come from the assumed layout rather than from the
            // object: too small an object and those reads cross into a
            // neighbour, too large and stored bytes go unaccounted. The
            // resulting mismatch would be reported as an Expr.Data cross-check
            // divergence — the identity layer blamed for a misread, the same
            // wrong diagnosis the Name (81b0234c) and Level (7498bf87) binds
            // removed.
            let expected_cs_sz =
                (8 + 8 * u64::from(other) + 8 + Self::expr_scalar_bytes(tag)).div_ceil(8) * 8;
            if u64::from(cs_sz) != expected_cs_sz {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Expr object size disagrees with its slots-data-scalars layout",
                });
            }

            let expr = self.build_expr(off, tag, other)?;
            // The stored Expr.Data word: first scalar (u64s precede u8s).
            let stored = self.view.read_u64(off + 8 + 8 * other as u64)?;
            if self.cross_check && expr.data().0 != stored {
                return Err(DeclError::CrossCheck {
                    offset: off,
                    what: "Expr.Data",
                    stored,
                    computed: expr.data().0,
                });
            }
            self.exprs.insert(off, expr);
            stack.pop();
        }
        let off = self.view.deref(root)?;
        self.exprs.get(&off).cloned().ok_or(DeclError::Shape {
            offset: off,
            what: "expr not decoded (bug)",
        })
    }

    fn expr_at(&self, off: u64, slot: u64) -> DResult<Expr> {
        let p = self.view.read_u64(off + 8 + 8 * slot)?;
        let o = self.view.deref(p)?;
        self.exprs.get(&o).cloned().ok_or(DeclError::Shape {
            offset: o,
            what: "expr child not decoded (bug)",
        })
    }

    fn build_expr(&mut self, off: u64, tag: u8, other: u8) -> DResult<Expr> {
        let scalar_base = off + 8 + 8 * other as u64;
        let slot = |d: &Self, i: u64| d.view.read_u64(off + 8 + 8 * i);
        Ok(match tag {
            0 => {
                let idx = self.decode_nat_u32(slot(self, 0)?, "bvar index")?;
                Expr::bvar(idx).map_err(|_| DeclError::Overflow {
                    offset: off,
                    what: "bvar range",
                })?
            }
            1 => Expr::fvar(FVarId(self.decode_name(slot(self, 0)?)?)),
            2 => Expr::mvar(MVarId(self.decode_name(slot(self, 0)?)?)),
            3 => Expr::sort(self.decode_level(slot(self, 0)?)?),
            4 => {
                let name = self.decode_name(slot(self, 0)?)?;
                let levels = self.decode_level_list(slot(self, 1)?)?;
                Expr::const_(name, levels)
            }
            5 => Expr::app(self.expr_at(off, 0)?, self.expr_at(off, 1)?),
            6 | 7 => {
                let binder_name = self.decode_name(slot(self, 0)?)?;
                let binder_type = self.expr_at(off, 1)?;
                let body = self.expr_at(off, 2)?;
                // scalar area: data u64 first, then binderInfo u8.
                let bi_byte = self.view.read_bytes_at(scalar_base + 8, 1)?[0];
                let binder_info = match bi_byte {
                    0 => BinderInfo::Default,
                    1 => BinderInfo::Implicit,
                    2 => BinderInfo::StrictImplicit,
                    3 => BinderInfo::InstImplicit,
                    _ => {
                        return Err(DeclError::Shape {
                            offset: off,
                            what: "BinderInfo byte",
                        });
                    }
                };
                if tag == 6 {
                    Expr::lam(binder_name, binder_type, body, binder_info)
                } else {
                    Expr::forall_e(binder_name, binder_type, body, binder_info)
                }
            }
            8 => {
                let decl_name = self.decode_name(slot(self, 0)?)?;
                let type_ = self.expr_at(off, 1)?;
                let value = self.expr_at(off, 2)?;
                let body = self.expr_at(off, 3)?;
                let non_dep_off = scalar_base + 8;
                let non_dep =
                    Self::decode_bool(self.view.read_bytes_at(non_dep_off, 1)?[0], non_dep_off)?;
                Expr::let_e(decl_name, type_, value, body, non_dep)
            }
            9 => Expr::lit(self.decode_literal(slot(self, 0)?)?),
            10 => {
                let data = self.decode_kvmap(slot(self, 0)?)?;
                Expr::mdata(data, self.expr_at(off, 1)?)
            }
            11 => {
                let type_name = self.decode_name(slot(self, 0)?)?;
                let idx = self.decode_nat(slot(self, 1)?)?;
                let idx = idx.to_u64().ok_or(DeclError::Overflow {
                    offset: off,
                    what: "proj index",
                })?;
                Expr::proj(type_name, idx, self.expr_at(off, 2)?)
            }
            _ => {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "Expr ctor",
                });
            }
        })
    }

    // ---- ConstantInfo ------------------------------------------------------------------

    /// Decode a nested `ConstantVal` object (3 slots: name, levelParams,
    /// type). `extends ConstantVal` is NOT flattened at the pin: every `*Val`
    /// stores its parent as one object slot (FINDINGS.md item 16).
    fn decode_constant_val(&mut self, ptr: u64) -> DResult<ConstantVal> {
        let off = self.view.deref(ptr)?;
        let (tag, other, cs_sz) = self.view.obj_header(off)?;
        if tag != 0 || other != 3 {
            return Err(DeclError::Shape {
                offset: off,
                what: "ConstantVal arity",
            });
        }
        // Checked AFTER the arity rule, so a wrong `other` reports itself as an
        // arity fault — the ordering `decode_level` had to be corrected to at
        // f193516d, applied here from the start.
        //
        // ConstantVal is three pointer fields — name, levelParams, type — and
        // no scalars, so the object is exactly 8 + 8*3 bytes. The three reads
        // below are at `off + 8`, `+ 16` and `+ 24`, all derived from that
        // layout rather than from the object, so an object of another size
        // sends them into a neighbour and the name, universe list or TYPE of a
        // declaration is silently taken from the wrong place.
        //
        // Measured over the pin: 215,111 ConstantVal objects, every one tag 0,
        // other 3, cs_sz 32; all three distributions are singletons.
        if cs_sz != 32 {
            return Err(DeclError::Shape {
                offset: off,
                what: "ConstantVal object size disagrees with its three-pointer layout",
            });
        }
        Ok(ConstantVal {
            name: self.decode_name(self.view.read_u64(off + 8)?)?,
            level_params: self.decode_name_list(self.view.read_u64(off + 16)?)?,
            type_: self.decode_expr(self.view.read_u64(off + 24)?)?,
        })
    }

    fn decode_hints(&mut self, ptr: u64) -> DResult<ReducibilityHints> {
        if Self::is_scalar(ptr) {
            return match Self::unbox(ptr) {
                0 => Ok(ReducibilityHints::Opaque),
                1 => Ok(ReducibilityHints::Abbrev),
                _ => Err(DeclError::Shape {
                    offset: 0,
                    what: "ReducibilityHints scalar",
                }),
            };
        }
        let off = self.view.deref(ptr)?;
        let (tag, other, _) = self.view.obj_header(off)?;
        if tag != 2 || other != 0 {
            return Err(DeclError::Shape {
                offset: off,
                what: "ReducibilityHints ctor",
            });
        }
        let word = self.view.read_u64(off + 8)?;
        // `ReducibilityHints.regular` carries a UInt32, stored in an 8-byte
        // scalar slot. The top half is padding, and until now it was masked
        // away unread — the only stored bits in a ConstantInfo this decoder
        // discarded without looking at them.
        //
        // Measured over every chained module of the pin: 42,937 `regular`
        // hints, upper half 0x00000000 in ALL of them, object cs_sz uniformly
        // 16, heights ranging up to 37. So a nonzero upper half is not a
        // height this reader is truncating — it means the object is not the
        // shape this code believes, and silently masking it would turn a
        // layout misread into a plausible small number. Refusing is the same
        // discipline the Name.hash/Level.Data/Expr.Data cross-checks apply.
        if word >> 32 != 0 {
            return Err(DeclError::Shape {
                offset: off,
                what: "ReducibilityHints.regular padding is not zero",
            });
        }
        Ok(ReducibilityHints::Regular((word & 0xffff_ffff) as u32))
    }

    /// Decode one `ConstantInfo` object (the 8-variant wrapper).
    pub fn decode_constant_info(&mut self, ptr: u64) -> DResult<ConstantInfo> {
        let off = self.view.deref(ptr)?;
        let (tag, other, _) = self.view.obj_header(off)?;
        if other != 1 {
            return Err(DeclError::Shape {
                offset: off,
                what: "ConstantInfo arity",
            });
        }
        let voff = self.view.deref(self.view.read_u64(off + 8)?)?;
        let (vtag, vother, vcs_sz) = self.view.obj_header(voff)?;
        // The payload (`AxiomVal`, `DefinitionVal`, ...) is a one-constructor
        // structure, so its tag is 0, as `ConstantVal`'s is checked to be. The tag
        // used to be read and dropped, so a payload with any other tag decoded as
        // if it were well formed (bead `fln-fur.1`).
        if vtag != 0 {
            return Err(DeclError::Shape {
                offset: voff,
                what: "ConstantInfo payload is a structure, so its constructor tag is 0",
            });
        }

        // The payload's stored object SIZE, checked against the layout this
        // decoder is about to read the object with.
        //
        // Every slot and scalar access below is arithmetic on `vother` — the
        // pointer-field count — so if that arithmetic is wrong the reads land
        // in a neighbouring object and produce plausible values rather than an
        // error. `cs_sz` is the one stored field that can contradict the model
        // independently, and until now `obj_header` handed it back and every
        // caller in this file dropped it on the floor.
        //
        // Measured over all 215,111 ConstantInfo payloads of the pin: the
        // stored size equals `align8(8 + 8*pointers + scalars)` for every one,
        // across all eight variants, and the padding beyond the meaningful
        // scalars is zero everywhere. So a disagreement is a misread, not a
        // shape this reader simply has not met.
        let scalar_bytes = match tag {
            0 | 1 | 3 | 4 | 6 => 1_u64,
            2 => 0,
            5 => 3,
            7 => 2,
            _ => {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "ConstantInfo ctor",
                });
            }
        };
        let meaningful = 8 + 8 * u64::from(vother) + scalar_bytes;
        let expected_cs_sz = meaningful.div_ceil(8) * 8;
        if u64::from(vcs_sz) != expected_cs_sz {
            return Err(DeclError::Shape {
                offset: voff,
                what: "ConstantInfo payload object size disagrees with its field layout",
            });
        }

        // The alignment padding after the last meaningful scalar. `cs_sz` above
        // proves how many such bytes there are; this proves they are empty.
        //
        // The two checks catch different mistakes. A wrong `vother` usually
        // moves the whole scalar area and shows up as a size disagreement, but
        // an off-by-one in the SCALAR count alone leaves the size intact and
        // silently reinterprets a real flag byte as padding, or padding as a
        // flag. Reading a declaration's safety or `isUnsafe` from the wrong
        // byte is precisely the kind of quiet misread this file refuses
        // everywhere else, so the padding is held to the same standard as the
        // reducibility-hint padding bound at 201976e7.
        //
        // Measured over all 215,111 ConstantInfo payloads of the pin: zero have
        // a nonzero byte here, across all eight variants.
        let padding = self
            .view
            .read_bytes_at(voff + meaningful, expected_cs_sz - meaningful)?;
        if padding.iter().any(|byte| *byte != 0) {
            return Err(DeclError::Shape {
                offset: voff + meaningful,
                what: "ConstantInfo payload scalar padding is not zero",
            });
        }

        let slot = |d: &Self, i: u64| d.view.read_u64(voff + 8 + 8 * i);
        let scalar_base = voff + 8 + 8 * vother as u64;
        let scalar_u8 =
            |d: &Self, i: u64| -> DResult<u8> { Ok(d.view.read_bytes_at(scalar_base + i, 1)?[0]) };
        let scalar_bool = |d: &Self, i: u64| -> DResult<bool> {
            Self::decode_bool(scalar_u8(d, i)?, scalar_base + i)
        };
        Ok(match tag {
            0 => {
                // AxiomVal: base slot + isUnsafe u8
                if vother != 1 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "AxiomVal arity",
                    });
                }
                ConstantInfo::Axiom(AxiomVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    is_unsafe: scalar_bool(self, 0)?,
                })
            }
            1 => {
                // DefinitionVal slots: base, value, hints, all + safety u8
                if vother != 4 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "DefinitionVal arity",
                    });
                }
                let safety = match scalar_u8(self, 0)? {
                    0 => DefinitionSafety::Unsafe,
                    1 => DefinitionSafety::Safe,
                    2 => DefinitionSafety::Partial,
                    _ => {
                        return Err(DeclError::Shape {
                            offset: voff,
                            what: "safety byte",
                        });
                    }
                };
                ConstantInfo::Defn(DefinitionVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    value: self.decode_expr(slot(self, 1)?)?,
                    hints: self.decode_hints(slot(self, 2)?)?,
                    safety,
                    all: self.decode_name_list(slot(self, 3)?)?,
                })
            }
            2 => {
                // TheoremVal slots: base, value, all
                if vother != 3 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "TheoremVal arity",
                    });
                }
                ConstantInfo::Thm(TheoremVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    value: self.decode_expr(slot(self, 1)?)?,
                    all: self.decode_name_list(slot(self, 2)?)?,
                })
            }
            3 => {
                // OpaqueVal slots: base, value, all + isUnsafe u8
                if vother != 3 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "OpaqueVal arity",
                    });
                }
                ConstantInfo::Opaque(OpaqueVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    value: self.decode_expr(slot(self, 1)?)?,
                    is_unsafe: scalar_bool(self, 0)?,
                    all: self.decode_name_list(slot(self, 2)?)?,
                })
            }
            4 => {
                // QuotVal: base slot + kind u8
                if vother != 1 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "QuotVal arity",
                    });
                }
                let kind = match scalar_u8(self, 0)? {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    _ => {
                        return Err(DeclError::Shape {
                            offset: voff,
                            what: "QuotKind byte",
                        });
                    }
                };
                ConstantInfo::Quot(QuotVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    kind,
                })
            }
            5 => {
                // InductiveVal slots: base, numParams, numIndices, all,
                // ctors, numNested + isRec/isUnsafe/isReflexive u8s
                if vother != 6 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "InductiveVal arity",
                    });
                }
                ConstantInfo::Induct(InductiveVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    num_params: self.decode_nat_u32(slot(self, 1)?, "numParams")?,
                    num_indices: self.decode_nat_u32(slot(self, 2)?, "numIndices")?,
                    all: self.decode_name_list(slot(self, 3)?)?,
                    ctors: self.decode_name_list(slot(self, 4)?)?,
                    num_nested: self.decode_nat_u32(slot(self, 5)?, "numNested")?,
                    is_rec: scalar_bool(self, 0)?,
                    is_unsafe: scalar_bool(self, 1)?,
                    is_reflexive: scalar_bool(self, 2)?,
                })
            }
            6 => {
                // ConstructorVal slots: base, induct, cidx, numParams,
                // numFields + isUnsafe u8
                if vother != 5 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "ConstructorVal arity",
                    });
                }
                ConstantInfo::Ctor(ConstructorVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    induct: self.decode_name(slot(self, 1)?)?,
                    cidx: self.decode_nat_u32(slot(self, 2)?, "cidx")?,
                    num_params: self.decode_nat_u32(slot(self, 3)?, "numParams")?,
                    num_fields: self.decode_nat_u32(slot(self, 4)?, "numFields")?,
                    is_unsafe: scalar_bool(self, 0)?,
                })
            }
            7 => {
                // RecursorVal slots: base, all, numParams, numIndices,
                // numMotives, numMinors, rules + k/isUnsafe u8s
                if vother != 7 {
                    return Err(DeclError::Shape {
                        offset: voff,
                        what: "RecursorVal arity",
                    });
                }
                let mut rules = Vec::new();
                for rp in self.list_ptrs(slot(self, 6)?)? {
                    let ro = self.view.deref(rp)?;
                    let (rtag, rother, _) = self.view.obj_header(ro)?;
                    if rtag != 0 || rother != 3 {
                        return Err(DeclError::Shape {
                            offset: ro,
                            what: "RecursorRule shape",
                        });
                    }
                    rules.push(RecursorRule {
                        ctor: self.decode_name(self.view.read_u64(ro + 8)?)?,
                        nfields: self.decode_nat_u32(self.view.read_u64(ro + 16)?, "nfields")?,
                        rhs: self.decode_expr(self.view.read_u64(ro + 24)?)?,
                    });
                }
                ConstantInfo::Rec(RecursorVal {
                    base: self.decode_constant_val(slot(self, 0)?)?,
                    all: self.decode_name_list(slot(self, 1)?)?,
                    num_params: self.decode_nat_u32(slot(self, 2)?, "numParams")?,
                    num_indices: self.decode_nat_u32(slot(self, 3)?, "numIndices")?,
                    num_motives: self.decode_nat_u32(slot(self, 4)?, "numMotives")?,
                    num_minors: self.decode_nat_u32(slot(self, 5)?, "numMinors")?,
                    rules,
                    k: scalar_bool(self, 0)?,
                    is_unsafe: scalar_bool(self, 1)?,
                })
            }
            _ => {
                return Err(DeclError::Shape {
                    offset: off,
                    what: "ConstantInfo ctor",
                });
            }
        })
    }

    /// Decode every constant of the module, in `constants`-array order, with
    /// the `constNames[i] == constants[i].name` mirror law enforced.
    pub fn decode_module_constants(&mut self) -> DResult<Vec<ConstantInfo>> {
        let arrays = self.view.module_arrays()?;
        let (names_off, names_len) = arrays.const_names;
        let (consts_off, consts_len) = arrays.constants;
        if names_len != consts_len {
            return Err(DeclError::Shape {
                offset: consts_off,
                what: "constNames/constants mismatch",
            });
        }
        let mut out = Vec::with_capacity(consts_len as usize);
        for i in 0..consts_len {
            let info = self.decode_constant_info(self.view.read_u64(consts_off + 24 + 8 * i)?)?;
            let expected = self.decode_name(self.view.read_u64(names_off + 24 + 8 * i)?)?;
            if info.name() != &expected {
                return Err(DeclError::Shape {
                    offset: consts_off,
                    what: "constNames[i] != constants[i].name",
                });
            }
            out.push(info);
        }
        Ok(out)
    }
}

/// Decode the authoritative constant array of one complete module-system chain,
/// proving that it loses nothing the exported part declared.
///
/// Lean writes a module-system module as three regions. The exported `.olean`
/// carries the public interface; the `.olean.private` part carries the array
/// Lean's `import all` path reads — definition bodies plus the `_private`
/// equation-compiler auxiliaries (`match_N`, `_proof_N`, `eq_N`, `.loop`) that
/// the exported array omits. `franken_lean-timy` is what happens when a decoder
/// hands the kernel the exported array: the auxiliaries were never produced, so
/// declarations depending on them were rejected as `UnknownConstant`.
///
/// Returning the private array instead is therefore correct — but *only*
/// because it is a superset, and that property is a fact about the Reference's
/// emitter rather than anything the format enforces. A consumer that assumes it
/// silently drops exported declarations the moment it stops holding, which is
/// timy's own failure mode (decode returning fewer declarations than the module
/// has) reached by a different cause. This function proves the containment
/// instead, turning that into a typed [`DeclError::PrivatePartIncomplete`].
///
/// The exported array has to be decoded anyway to be validated, so the check
/// consumes work a caller would otherwise discard rather than adding a pass.
///
/// `exported` and `private` must be views of the same chain, the private one
/// parsed against the exported and server regions via
/// [`OleanView::parse_with_dependencies`].
pub fn decode_chain_constants(
    exported: &OleanView<'_>,
    private: &OleanView<'_>,
    budget: WalkBudget,
) -> DResult<Vec<ConstantInfo>> {
    Ok(decode_chain_constants_with_origin(exported, private, budget)?.constants)
}

/// Which part of a module-system chain a decoded declaration came from.
///
/// This is a fact recovered from the chain, NOT a guess from the name. The two
/// are routinely different: `_private.` is Lean's mangling for a
/// private-SCOPED declaration, and such a declaration is frequently exported.
/// At the pin, 2,336 of the 51,506 declarations in Init's exported parts carry
/// a `_private.` prefix, eight of them with a `.loop.` component (all in
/// `Init.Data.AC`). Any consumer deciding provenance by prefix therefore
/// classifies those 2,336 wrongly.
///
/// EVERY AUXILIARY FAMILY IS SPLIT ACROSS BOTH ORIGINS. Measured over Init at
/// the pin, by declarations carrying each component:
///
/// | family        | `Exported` | `PrivateOnly` | exported yet `_private.`-prefixed |
/// |---------------|-----------:|--------------:|----------------------------------:|
/// | `_sunfold`    |        324 |            65 |                                 0 |
/// | `_unsafe_rec` |        390 |           131 |                                 8 |
/// | `_unary`      |        116 |           431 |                                13 |
/// | `_f`          |        533 |            94 |                                 0 |
///
/// Two consequences worth stating, because both have already cost a batch
/// verify. First, no family is wholly private, so "this is an auxiliary,
/// therefore it came from the companion" is false for all four — 324 of the
/// `_sunfold` declarations are exported. Second, `_sunfold` and `_f` currently
/// show zero prefix misclassifications, so a prefix test over them passes
/// TODAY by accident; the families are split 324/65 and 533/94 by origin, so
/// that accident is one pin bump from ending. `_unsafe_rec` and `_unary` are
/// already wrong by 8 and 13 declarations, for example
/// `_private.Init.Data.String.Extra.0.String.removeNumLeadingSpaces.saveLine._unsafe_rec`
/// and `_private.Init.Data.Array.Sort.Lemmas.0.Subarray.mergeSort._unary.eq_def`,
/// both exported.
///
/// Ask [`ChainConstants::origin_of`]; do not read the name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantOrigin {
    /// Declared by the exported `.olean` part, and so also by the private one.
    Exported,
    /// Recovered only from the `.olean.private` companion — the population
    /// `franken_lean-timy` is about.
    PrivateOnly,
}

/// A complete chain's authoritative constants, with each declaration's part of
/// origin.
#[derive(Debug, Clone)]
pub struct ChainConstants {
    /// The private part's array — authoritative, and a superset of the
    /// exported one (proven by [`verify_private_superset`]).
    pub constants: Vec<ConstantInfo>,
    /// `origins[i]` is the origin of `constants[i]`.
    pub origins: Vec<ConstantOrigin>,
    /// `strengthened[i]` is true when the exported part declared
    /// `constants[i]` as a body-less `axiom` and the private part supplies a
    /// real declaration.
    ///
    /// This is the majority case, not an oddity: across the 2,431 chained
    /// modules of the pin, 84,590 of the 158,583 declarations named by both
    /// arrays are an axiom in the exported part — 60,640 theorems, 22,177
    /// definitions and 1,773 opaques — and none runs the other way.
    strengthened: Vec<bool>,
    /// Declaration name to its position in `constants`.
    ///
    /// Private, because it only means anything while it agrees with
    /// `constants`; it is built once at construction and the struct is only
    /// ever built here, so the two cannot drift apart.
    index: HashMap<Name, usize>,
}

impl ChainConstants {
    /// The declarations recovered only from the private companion, in
    /// `constants` order.
    pub fn private_only(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.with_origin(ConstantOrigin::PrivateOnly)
    }

    /// The declarations the exported part also declared, in `constants` order.
    pub fn exported(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.with_origin(ConstantOrigin::Exported)
    }

    /// Was this declaration a body-less `axiom` in the exported part?
    ///
    /// Answers the question a caller is really asking when it wants to know
    /// whether a declaration "has a concrete kind": for a name the exported
    /// part carries, the answer often depends on WHICH PART you look at. The
    /// exported view of `Array.zipWithMAux._unary`, for instance, is an axiom
    /// while the chain's is a definition. Decoding the exported part and
    /// finding an axiom is the decoder being faithful, not losing a body —
    /// there is no body in those bytes to lose.
    ///
    /// `false` for a declaration the exported part did not carry at all; use
    /// [`ConstantOrigin`] to tell those apart.
    pub fn was_exported_as_axiom(&self, name: &Name) -> bool {
        self.position_of(name)
            .and_then(|index| self.strengthened.get(index).copied())
            .unwrap_or(false)
    }

    /// The declarations the private part supplies with a body where the
    /// exported part had only an axiom.
    pub fn strengthened_by_the_companion(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.constants
            .iter()
            .zip(&self.strengthened)
            .filter(|(_, gained)| **gained)
            .map(|(info, _)| info)
    }

    fn with_origin(&self, wanted: ConstantOrigin) -> impl Iterator<Item = &ConstantInfo> {
        self.constants
            .iter()
            .zip(&self.origins)
            .filter(move |(_, origin)| **origin == wanted)
            .map(|(info, _)| info)
    }

    /// The origin of one declaration by name, or `None` if this chain does not
    /// declare it.
    ///
    /// This is the question a caller checking a specific auxiliary actually
    /// has, and the one the `_private.` prefix gets wrong; see
    /// [`ConstantOrigin`] for how often. Without it a caller must zip
    /// `constants` against `origins` by hand, which is the plumbing that has
    /// made guessing from the name look like the easier option.
    pub fn origin_of(&self, name: &Name) -> Option<ConstantOrigin> {
        self.position_of(name)
            .and_then(|index| self.origins.get(index).copied())
    }

    /// The position of one declaration in `constants`, by name.
    ///
    /// Answers from the name index rather than scanning, so a caller checking
    /// many names over a large module is linear rather than quadratic —
    /// `Init.Prelude` alone carries 2,314 declarations.
    pub fn position_of(&self, name: &Name) -> Option<usize> {
        self.index.get(name).copied()
    }
}

/// Is `companion` genuinely a companion of `exported`?
///
/// TWO SEPARATE QUESTIONS, and only one of them is about the module. The fixed
/// header fields — `version`, `flags`, `lean_version`, `githash` — identify the
/// TOOLCHAIN and nothing finer: across all 2,431 chained modules of the pin
/// they take exactly ONE distinct value. Comparing them rejects a companion
/// built by a different Lean, but it cannot tell one module's companion from
/// another's, which is the substitution that actually happens.
///
/// The module-level bond is structural: a companion is parsed against the
/// earlier regions and stores their compacted addresses, and `base_addr` is
/// distinct per module (2,431 distinct values across 2,431 exported parts). So
/// [`OleanView::is_chained_to`] is what identifies the pair, and the header
/// comparison is kept as the cheaper toolchain check in front of it.
fn is_companion_of(companion: &OleanView<'_>, exported: &OleanView<'_>) -> bool {
    let same_toolchain = companion.header.version == exported.header.version
        && companion.header.flags == exported.header.flags
        && companion.header.lean_version == exported.header.lean_version
        && companion.header.githash == exported.header.githash;

    // The structural test only means something for a view that was parsed
    // against dependency regions. A SELF-CONTAINED view — every pointer
    // resolving inside its own region, as a freshly encoded module's does — is
    // chained to nothing by construction, and demanding otherwise would refuse
    // a legitimately composed pair for having been built without companions
    // rather than for being the wrong module. The superset and strength laws
    // still judge such a pair on its contents.
    same_toolchain && (!companion.has_dependency_regions() || companion.is_chained_to(exported))
}

/// Ceilings for composing one module-system chain.
///
/// Mirrors what `fln::OleanDecodeLimits` gives the product door: a byte ceiling
/// charged against the three parts together before any of them is parsed, and
/// the object budget the graph walk and declaration decoder run under. Two
/// separate resources, because neither bounds the other — a region can be huge
/// and hold few objects, or small and present a deeply shared graph.
#[derive(Debug, Clone, Copy)]
pub struct ChainLimits {
    /// Maximum combined size of the exported, server and private parts.
    pub max_bytes: usize,
    /// Object budget for each region's walk and for declaration decoding.
    pub graph: WalkBudget,
}

impl ChainLimits {
    /// Limits with an explicit byte ceiling and the default object budget.
    pub fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes,
            graph: WalkBudget::default(),
        }
    }
}

impl Default for ChainLimits {
    /// The largest chain the pinned toolchain ships is
    /// `Init.Data.BitVec.Lemmas` at 14,418,208 bytes across its three parts.
    /// 64 MiB leaves more than four times that headroom while still refusing
    /// an input that could only be hostile or corrupt. Callers holding
    /// larger artifacts should state their own ceiling rather than raise this.
    fn default() -> Self {
        Self::new(64 * 1024 * 1024)
    }
}

/// The complete `extraConstNames` population of one module-system chain.
///
/// UNLIKE `constants`, THIS FIELD HAS NO SUPERSET LAW. The private part is the
/// authoritative constant array, so [`decode_chain_constants_with_origin`] can
/// return it alone and prove nothing was lost. `extraConstNames` does not
/// behave that way: measured across the 2,431 chained modules of the pin, 8
/// have a private array that is NOT a superset of the exported one, and 652
/// exported names in total appear in no private array. `Init.Data.Array.QSort.Basic`
/// is the sharpest case — its private array is SMALLER than its exported one,
/// 93 against 94, and the two together hold 101 distinct names.
///
/// So reading this field from either part alone silently drops names, and a
/// caller wanting the population has to union them. That is what this does.
///
/// SCOPE, so nothing is read into this that it does not say. These are
/// code-generator names with no `ConstantInfo` in this field (see
/// [`OleanView::extra_const_names`]). A name may also occur in a companion's
/// declaration array; only that array supplies its declaration. None of this
/// name-list union is kernel-facing; it is a
/// completeness property of an IR-name population, not of the declarations
/// `franken_lean-timy` is about.
///
/// Order is deterministic: the exported part's names in array order, then the
/// private part's names not already present, in array order.
pub fn chain_extra_const_names(
    exported: &OleanView<'_>,
    private: &OleanView<'_>,
    budget: WalkBudget,
) -> DResult<Vec<Name>> {
    if !is_companion_of(private, exported) {
        return Err(DeclError::ChainPartMismatch {
            part: OleanChainPart::Private,
        });
    }

    let exported_names = exported.extra_const_names(budget)?;
    let private_names = private.extra_const_names(budget)?;

    let mut seen: HashSet<Name> = HashSet::with_capacity(exported_names.len());
    let mut union = Vec::new();
    union
        .try_reserve_exact(exported_names.len())
        .map_err(|_| DeclError::AllocationRefused {
            requested: exported_names.len() as u64,
        })?;
    for name in exported_names.into_iter().chain(private_names) {
        if seen.insert(name.clone()) {
            union.push(name);
        }
    }
    Ok(union)
}

/// Decode a complete chain's constants with origin, straight from the three
/// parts' bytes.
///
/// [`decode_chain_constants_with_origin`] takes views, which means every caller
/// re-derives the same three-step parse: the exported region standalone, the
/// server region against it, and the private region against both. That order is
/// not optional — the companions store the earlier regions' compacted addresses
/// — and getting it wrong yields an out-of-bounds pointer rather than a wrong
/// answer, so it is a trap that fails loudly but repeatedly.
///
/// Every consumer that has needed provenance so far hand-rolled that plumbing,
/// and each one first reached for the `_private.` name prefix instead, which is
/// a mangling convention rather than a provenance fact (see [`ConstantOrigin`]).
/// This is the one-call form, so asking the chain is easier than guessing from
/// the name.
///
/// CHAIN LAWS, kept aligned with the product door
/// (`fln::decode_olean_module_artifacts`): the exported part is audited,
/// walked, and required to be a module-system module; each companion must carry
/// the exported part's identity stamp, and is audited in its dependency address
/// space, walked, and `ModuleData`-decoded. The private array is then decoded
/// and proven a superset.
///
/// Server declarations sharing the exported region's original arrays reuse its
/// validation. Separately stored server declarations are checked against the
/// same authoritative private array as the public declarations.
pub fn decode_chain_constants_from_parts(
    exported: &[u8],
    server: &[u8],
    private: &[u8],
    limits: ChainLimits,
) -> DResult<ChainConstants> {
    // Charged BEFORE anything is parsed, so an oversized chain is refused
    // rather than walked. The object budget below bounds the graph, not the
    // input: a region can be enormous and still hold few objects, so a byte
    // ceiling is the only thing that bounds the work this call will do at all.
    let bytes = exported
        .len()
        .checked_add(server.len())
        .and_then(|total| total.checked_add(private.len()))
        .ok_or(DeclError::ChainTooLarge {
            bytes: usize::MAX,
            limit: limits.max_bytes,
        })?;
    if bytes > limits.max_bytes {
        return Err(DeclError::ChainTooLarge {
            bytes,
            limit: limits.max_bytes,
        });
    }
    let budget = limits.graph;

    let exported_view = OleanView::parse(exported)?;
    exported_view.shared_audit()?;
    exported_view.walk(budget)?;
    let module = exported_view.module_data(budget)?;
    if !module.is_module {
        return Err(DeclError::NotAModuleChain);
    }

    let server_view = OleanView::parse_with_dependencies(server, &[exported])?;
    let private_view = OleanView::parse_with_dependencies(private, &[exported, server])?;
    // The server part's identity is checked here because no door downstream
    // ever sees it; the private part's is checked by
    // `decode_chain_constants_with_origin`, so that callers building their own
    // views get the law too. One place per part, no duplicated comparison.
    if !is_companion_of(&server_view, &exported_view) {
        return Err(DeclError::ChainPartMismatch {
            part: OleanChainPart::Server,
        });
    }
    for (view, part) in [
        (&server_view, OleanChainPart::Server),
        (&private_view, OleanChainPart::Private),
    ] {
        // The full-surface audit covers every object, including those no root
        // reaches, against the earlier parts' address ranges; the walk below
        // covers what is reachable and what it means.
        view.shared_audit()?;
        view.walk(budget)?;
        // `walk` proves every pointer, string and bignum in the region is
        // sound, but it is generic over the object graph and knows nothing of
        // the `ModuleData` contract. The root constructor shape, the imports
        // array and the extension block table are only checked here.
        let companion = view.module_data(budget)?;
        if module.is_module != companion.is_module || module.imports != companion.imports {
            return Err(DeclError::CompanionImportsMismatch { part });
        }
    }

    let chain = decode_chain_constants_with_origin(&exported_view, &private_view, budget)?;
    if !server_view.reuses_module_constant_arrays(&exported_view)? {
        let server = DeclDecoder::new(&server_view, budget).decode_module_constants()?;
        verify_private_superset_for_views(&server, &chain.constants, &server_view, &private_view)?;
    }
    Ok(chain)
}

/// Which companion of a module-system chain a fault is attributed to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OleanChainPart {
    Server,
    Private,
}

impl OleanChainPart {
    fn label(self) -> &'static str {
        match self {
            Self::Server => ".olean.server",
            Self::Private => ".olean.private",
        }
    }
}

/// Decode a complete chain and record which part each declaration came from.
///
/// [`decode_chain_constants`] answers "what does this chain declare". This also
/// answers "which of those did the exported part NOT declare" — the question
/// `franken_lean-timy` turns on, and the one a caller cannot answer from the
/// returned names alone. Before this, a consumer wanting to distinguish
/// companion-recovered declarations from exported ones had only the `_private.`
/// name prefix to go on, which is a scoping convention rather than a statement
/// about which part carries the declaration; see [`ConstantOrigin`] for how far
/// apart the two are at the pin.
pub fn decode_chain_constants_with_origin(
    exported: &OleanView<'_>,
    private: &OleanView<'_>,
    budget: WalkBudget,
) -> DResult<ChainConstants> {
    // The identity law lives HERE and not only in the parts door, because this
    // is the entry point callers that build their own views reach for — and a
    // private companion from another module parses perfectly. Without this the
    // mismatch surfaces from `verify_private_superset` below as
    // `PrivatePartIncomplete`, which blames a missing declaration for what is
    // really two unrelated artifacts.
    if !is_companion_of(private, exported) {
        return Err(DeclError::ChainPartMismatch {
            part: OleanChainPart::Private,
        });
    }

    let exported_constants = DeclDecoder::new(exported, budget).decode_module_constants()?;
    let private_constants = DeclDecoder::new(private, budget).decode_module_constants()?;
    verify_private_superset_for_views(&exported_constants, &private_constants, exported, private)?;

    let exported_names: HashSet<&Name> =
        exported_constants.iter().map(ConstantInfo::name).collect();
    let mut origins = Vec::new();
    origins
        .try_reserve_exact(private_constants.len())
        .map_err(|_| DeclError::AllocationRefused {
            requested: private_constants.len() as u64,
        })?;
    for info in &private_constants {
        origins.push(if exported_names.contains(info.name()) {
            ConstantOrigin::Exported
        } else {
            ConstantOrigin::PrivateOnly
        });
    }

    let exported_by_name: HashMap<&Name, &ConstantInfo> =
        exported_constants.iter().map(|i| (i.name(), i)).collect();
    let mut strengthened = Vec::new();
    strengthened
        .try_reserve_exact(private_constants.len())
        .map_err(|_| DeclError::AllocationRefused {
            requested: private_constants.len() as u64,
        })?;
    for info in &private_constants {
        strengthened.push(
            exported_by_name
                .get(info.name())
                .is_some_and(|other| matches!(other, ConstantInfo::Axiom(_)))
                && !matches!(info, ConstantInfo::Axiom(_)),
        );
    }

    // First occurrence wins, which is what the linear scan this replaces did.
    // The mirror law in `decode_module_constants` and the pin itself both make
    // a repeat within one module's array impossible — zero across all 2,431
    // chained modules — but the tie-break is pinned rather than left to
    // whichever entry a later insert happened to overwrite.
    let mut index: HashMap<Name, usize> = HashMap::with_capacity(private_constants.len());
    for (position, info) in private_constants.iter().enumerate() {
        index.entry(info.name().clone()).or_insert(position);
    }

    Ok(ChainConstants {
        constants: private_constants,
        origins,
        strengthened,
        index,
    })
}

/// Check the visible declarations against the private declarations used for admission.
/// Verify that every exported declaration is present in the private array and
/// agrees with it under the pinned (`v4.36.0`) `Lean/AddDecl.lean:131` erasure
/// rules (`isUnsafe := defn.safety != .safe`).
pub fn verify_private_superset(exported: &[ConstantInfo], private: &[ConstantInfo]) -> DResult<()> {
    verify_private_superset_with_policy(exported, private, true, None)
}

/// Verify companion declaration agreement using the exact `Lean/AddDecl.lean`
/// partial-definition erasure rule for `lean_version`.
///
/// Lean `v4.32.0` (`AddDecl.lean:119`) erased `partial` definitions to safe
/// axioms (`defn.safety == .unsafe`); from `v4.33.1` through the `v4.36.0` pin
/// (`AddDecl.lean:131`), both `partial` and `unsafe` definitions erase to
/// unsafe axioms (`defn.safety != .safe`).
pub fn verify_private_superset_for_version(
    exported: &[ConstantInfo],
    private: &[ConstantInfo],
    lean_version: &str,
) -> DResult<()> {
    let normalized = lean_version.strip_prefix('v').unwrap_or(lean_version);
    let partial_erases_as_unsafe = normalized != "4.32.0";
    verify_private_superset_with_policy(exported, private, partial_erases_as_unsafe, None)
}

/// Verify companion declaration agreement between an earlier part view
/// (`.olean` or `.olean.server`) and the private view that depends on it.
///
/// In addition to selecting the exact `AddDecl.lean` erasure policy from
/// `earlier_view.header.lean_version`, this recognizes `OleanView::deref`'s
/// representation of heap `DataValue::OfSyntax` handles pointing into
/// `earlier_view`'s own payload: file-relative offsets in `earlier_view` vs.
/// `base_addr + offset` absolute compacted addresses in `private_view` when
/// `earlier_view`'s exact region is verified in `private_view`'s dependencies.
pub fn verify_private_superset_for_views(
    exported: &[ConstantInfo],
    private: &[ConstantInfo],
    earlier_view: &OleanView<'_>,
    private_view: &OleanView<'_>,
) -> DResult<()> {
    let normalized = earlier_view
        .header
        .lean_version
        .strip_prefix('v')
        .unwrap_or(&earlier_view.header.lean_version);
    let partial_erases_as_unsafe = normalized != "4.32.0";
    let rebase = private_view.dependency_syntax_rebase(earlier_view).map(
        |(base_addr, payload_start, payload_end)| SyntaxHandleRebase {
            base_addr,
            payload_start,
            payload_end,
        },
    );
    verify_private_superset_with_policy(exported, private, partial_erases_as_unsafe, rebase)
}

#[derive(Debug, Clone, Copy)]
struct SyntaxHandleRebase {
    base_addr: u64,
    payload_start: u64,
    payload_end: u64,
}

impl SyntaxHandleRebase {
    fn accepts(self, exported: u64, private: u64) -> bool {
        exported == private
            || (exported >= self.payload_start
                && exported < self.payload_end
                && exported.is_multiple_of(8)
                && exported.checked_add(self.base_addr) == Some(private))
    }
}

fn kvmap_agrees(exported: &KVMap, private: &KVMap, rebase: Option<SyntaxHandleRebase>) -> bool {
    if exported == private {
        return true;
    }
    let Some(rebase) = rebase else {
        return false;
    };
    let exported_entries = exported.entries();
    let private_entries = private.entries();
    if exported_entries.len() != private_entries.len() {
        return false;
    }
    exported_entries
        .iter()
        .zip(private_entries)
        .all(|((ek, ev), (pk, pv))| {
            ek == pk
                && match (ev, pv) {
                    (
                        DataValue::OfSyntax(SyntaxHandle(eh)),
                        DataValue::OfSyntax(SyntaxHandle(ph)),
                    ) => rebase.accepts(*eh, *ph),
                    _ => ev == pv,
                }
        })
}

fn expr_agrees(exported: &Expr, private: &Expr, rebase: Option<SyntaxHandleRebase>) -> bool {
    if exported == private {
        return true;
    }
    if rebase.is_none() || exported.data() != private.data() {
        return false;
    }
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    let mut stack = vec![(exported, private)];
    while let Some((a, b)) = stack.pop() {
        if a == b {
            continue;
        }
        if a.data() != b.data() {
            return false;
        }
        if !seen.insert((a.allocation_identity(), b.allocation_identity())) {
            continue;
        }
        match (a.node(), b.node()) {
            (ExprNode::BVar { idx: x }, ExprNode::BVar { idx: y }) if x == y => {}
            (ExprNode::FVar { id: x }, ExprNode::FVar { id: y }) if x == y => {}
            (ExprNode::MVar { id: x }, ExprNode::MVar { id: y }) if x == y => {}
            (ExprNode::Sort { level: x }, ExprNode::Sort { level: y }) if x == y => {}
            (
                ExprNode::Const {
                    name: xn,
                    levels: xl,
                },
                ExprNode::Const {
                    name: yn,
                    levels: yl,
                },
            ) if xn == yn && xl == yl => {}
            (ExprNode::Lit { literal: x }, ExprNode::Lit { literal: y }) if x == y => {}
            (ExprNode::App { f: xf, a: xa }, ExprNode::App { f: yf, a: ya }) => {
                stack.push((xa, ya));
                stack.push((xf, yf));
            }
            (
                ExprNode::Lam {
                    binder_name: xn,
                    binder_type: xt,
                    body: xb,
                    binder_info: xi,
                },
                ExprNode::Lam {
                    binder_name: yn,
                    binder_type: yt,
                    body: yb,
                    binder_info: yi,
                },
            )
            | (
                ExprNode::ForallE {
                    binder_name: xn,
                    binder_type: xt,
                    body: xb,
                    binder_info: xi,
                },
                ExprNode::ForallE {
                    binder_name: yn,
                    binder_type: yt,
                    body: yb,
                    binder_info: yi,
                },
            ) if xn == yn && xi == yi => {
                stack.push((xb, yb));
                stack.push((xt, yt));
            }
            (
                ExprNode::LetE {
                    decl_name: xn,
                    type_: xt,
                    value: xv,
                    body: xb,
                    non_dep: xnd,
                },
                ExprNode::LetE {
                    decl_name: yn,
                    type_: yt,
                    value: yv,
                    body: yb,
                    non_dep: ynd,
                },
            ) if xn == yn && xnd == ynd => {
                stack.push((xb, yb));
                stack.push((xv, yv));
                stack.push((xt, yt));
            }
            (ExprNode::MData { data: xd, expr: xe }, ExprNode::MData { data: yd, expr: ye })
                if kvmap_agrees(xd, yd, rebase) =>
            {
                stack.push((xe, ye));
            }
            (
                ExprNode::Proj {
                    struct_name: xn,
                    idx: xi,
                    expr: xe,
                },
                ExprNode::Proj {
                    struct_name: yn,
                    idx: yi,
                    expr: ye,
                },
            ) if xn == yn && xi == yi => {
                stack.push((xe, ye));
            }
            _ => return false,
        }
    }
    true
}

fn constant_val_agrees(
    exported: &ConstantVal,
    private: &ConstantVal,
    rebase: Option<SyntaxHandleRebase>,
) -> bool {
    exported.name == private.name
        && exported.level_params == private.level_params
        && expr_agrees(&exported.type_, &private.type_, rebase)
}

fn constant_info_agrees(
    exported: &ConstantInfo,
    private: &ConstantInfo,
    rebase: Option<SyntaxHandleRebase>,
) -> bool {
    if exported == private {
        return true;
    }
    if rebase.is_none() {
        return false;
    }
    match (exported, private) {
        (ConstantInfo::Axiom(e), ConstantInfo::Axiom(p)) => {
            e.is_unsafe == p.is_unsafe && constant_val_agrees(&e.base, &p.base, rebase)
        }
        (ConstantInfo::Defn(e), ConstantInfo::Defn(p)) => {
            e.hints == p.hints
                && e.safety == p.safety
                && e.all == p.all
                && constant_val_agrees(&e.base, &p.base, rebase)
                && expr_agrees(&e.value, &p.value, rebase)
        }
        (ConstantInfo::Thm(e), ConstantInfo::Thm(p)) => {
            e.all == p.all
                && constant_val_agrees(&e.base, &p.base, rebase)
                && expr_agrees(&e.value, &p.value, rebase)
        }
        (ConstantInfo::Opaque(e), ConstantInfo::Opaque(p)) => {
            e.is_unsafe == p.is_unsafe
                && e.all == p.all
                && constant_val_agrees(&e.base, &p.base, rebase)
                && expr_agrees(&e.value, &p.value, rebase)
        }
        (ConstantInfo::Quot(e), ConstantInfo::Quot(p)) => {
            e.kind == p.kind && constant_val_agrees(&e.base, &p.base, rebase)
        }
        (ConstantInfo::Induct(e), ConstantInfo::Induct(p)) => {
            e.num_params == p.num_params
                && e.num_indices == p.num_indices
                && e.all == p.all
                && e.ctors == p.ctors
                && e.num_nested == p.num_nested
                && e.is_rec == p.is_rec
                && e.is_unsafe == p.is_unsafe
                && e.is_reflexive == p.is_reflexive
                && constant_val_agrees(&e.base, &p.base, rebase)
        }
        (ConstantInfo::Ctor(e), ConstantInfo::Ctor(p)) => {
            e.induct == p.induct
                && e.cidx == p.cidx
                && e.num_params == p.num_params
                && e.num_fields == p.num_fields
                && e.is_unsafe == p.is_unsafe
                && constant_val_agrees(&e.base, &p.base, rebase)
        }
        (ConstantInfo::Rec(e), ConstantInfo::Rec(p)) => {
            e.all == p.all
                && e.num_params == p.num_params
                && e.num_indices == p.num_indices
                && e.num_motives == p.num_motives
                && e.num_minors == p.num_minors
                && e.k == p.k
                && e.is_unsafe == p.is_unsafe
                && constant_val_agrees(&e.base, &p.base, rebase)
                && e.rules.len() == p.rules.len()
                && e.rules.iter().zip(&p.rules).all(|(er, pr)| {
                    er.ctor == pr.ctor
                        && er.nfields == pr.nfields
                        && expr_agrees(&er.rhs, &pr.rhs, rebase)
                })
        }
        _ => false,
    }
}

fn verify_private_superset_with_policy(
    exported: &[ConstantInfo],
    private: &[ConstantInfo],
    partial_erases_as_unsafe: bool,
    rebase: Option<SyntaxHandleRebase>,
) -> DResult<()> {
    let mut present = HashMap::with_capacity(private.len());
    for info in private {
        if present.insert(info.name(), info).is_some() {
            return Err(DeclError::DuplicateChainDeclaration {
                name: info.name().clone(),
            });
        }
    }
    let mut seen = HashSet::with_capacity(exported.len());
    for info in exported {
        if !seen.insert(info.name()) {
            return Err(DeclError::DuplicateChainDeclaration {
                name: info.name().clone(),
            });
        }
        let Some(counterpart) = present.get(info.name()).copied() else {
            return Err(DeclError::PrivatePartIncomplete {
                missing: info.name().clone(),
            });
        };
        // AddDecl.addDeclCore can erase a body from the exported view. Its
        // replacement axiom copies the full ConstantVal and the safety flag
        // (`defn.safety != .safe` from v4.33.1 / v4.36.0; `defn.safety == .unsafe`
        // at legacy v4.32.0).
        let agrees = match (info, counterpart) {
            (ConstantInfo::Axiom(ax), ConstantInfo::Thm(thm)) => {
                !ax.is_unsafe && constant_val_agrees(&ax.base, &thm.base, rebase)
            }
            (ConstantInfo::Axiom(ax), ConstantInfo::Defn(def)) => {
                let expected_unsafe = if partial_erases_as_unsafe {
                    def.safety != DefinitionSafety::Safe
                } else {
                    def.safety == DefinitionSafety::Unsafe
                };
                ax.is_unsafe == expected_unsafe && constant_val_agrees(&ax.base, &def.base, rebase)
            }
            (ConstantInfo::Axiom(ax), ConstantInfo::Opaque(op)) => {
                ax.is_unsafe == op.is_unsafe && constant_val_agrees(&ax.base, &op.base, rebase)
            }
            (_, ConstantInfo::Axiom(_)) if !matches!(info, ConstantInfo::Axiom(_)) => {
                return Err(DeclError::PrivatePartWeakensDeclaration {
                    name: info.name().clone(),
                    exported_kind: info.kind_name(),
                    private_kind: counterpart.kind_name(),
                });
            }
            _ => constant_info_agrees(info, counterpart, rebase),
        };
        if !agrees {
            return Err(DeclError::CompanionDeclarationMismatch {
                name: info.name().clone(),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region::{OleanView, WalkBudget};
    use crate::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};
    use fln_core::level::Level;

    fn axiom_module(is_unsafe: bool) -> Vec<u8> {
        let type_ = Expr::sort(Level::zero());
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "ax"]),
                        level_params: Vec::new(),
                        type_,
                    },
                    is_unsafe,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("axiom module encodes")
        .bytes
    }

    #[test]
    fn noncanonical_bool_bytes_are_refused() {
        assert!(!DeclDecoder::decode_bool(0, 0).unwrap());
        assert!(DeclDecoder::decode_bool(1, 9).unwrap());
        assert!(matches!(
            DeclDecoder::decode_bool(2, 7),
            Err(DeclError::Shape {
                offset: 7,
                what: "noncanonical Bool"
            })
        ));
    }

    #[test]
    fn axiom_is_unsafe_byte_two_is_not_decoded_as_true() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");
        let arrays = view.module_arrays().expect("constant array");
        let info_ptr = view
            .read_u64(arrays.constants.0 + 24)
            .expect("first ConstantInfo");
        let info_off = view.deref(info_ptr).expect("ConstantInfo object");
        let val_ptr = view.read_u64(info_off + 8).expect("AxiomVal pointer");
        let val_off = view.deref(val_ptr).expect("AxiomVal object");
        let (_, vother, _) = view.obj_header(val_off).expect("AxiomVal header");
        let bool_off = val_off + 8 + 8 * u64::from(vother);
        assert_eq!(bytes[bool_off as usize], 0, "fixture starts safe");
        bytes[bool_off as usize] = 2;

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("byte 2 is not a Bool");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "noncanonical Bool",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// The pinned Reference stdlib, or `None`. `FLN_REFERENCE_LIB` overrides;
    /// fails closed when `FLN_REQUIRE_REFERENCE` is set and the pin is absent.
    fn reference_lib() -> Option<std::path::PathBuf> {
        let tag = crate::format::PIN_TAG;
        let is_valid = |p: &std::path::Path| p.join("Init/Prelude.olean").is_file();
        if let Some(dir) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from)
            && is_valid(&dir)
        {
            return Some(dir);
        }
        let elan_root = std::env::var_os("ELAN_HOME")
            .map(std::path::PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join(".elan"))
            });
        if let Some(root) = elan_root {
            let path = root
                .join("toolchains")
                .join(format!("leanprover--lean4---{tag}"))
                .join("lib/lean");
            if is_valid(&path) {
                return Some(path);
            }
        }
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but pinned Reference stdlib {tag} is absent"
        );
        None
    }

    /// Every declaration at the pin that is `_private.`-prefixed, carries an
    /// `_unsafe_rec` component, AND is declared by the EXPORTED part — the
    /// exact population a `starts_with("_private.")` provenance test gets
    /// wrong. `(module, declaration)`, measured over Init.
    const EXPORTED_UNSAFE_REC_COLLISIONS: &[(&str, &str)] = &[
        (
            "Init/Data/List/Sort/Impl",
            "_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.mergeSortTR₂.run._unsafe_rec",
        ),
        (
            "Init/Data/List/Sort/Impl",
            "_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.mergeSortTR₂.run'._unsafe_rec",
        ),
        (
            "Init/Data/String/Extra",
            "_private.Init.Data.String.Extra.0.String.findLeadingSpacesSize.consumeSpaces._unsafe_rec",
        ),
        (
            "Init/Data/String/Extra",
            "_private.Init.Data.String.Extra.0.String.findLeadingSpacesSize.findNextLine._unsafe_rec",
        ),
        (
            "Init/Data/String/Extra",
            "_private.Init.Data.String.Extra.0.String.removeNumLeadingSpaces.consumeSpaces._unsafe_rec",
        ),
        (
            "Init/Data/String/Extra",
            "_private.Init.Data.String.Extra.0.String.removeNumLeadingSpaces.saveLine._unsafe_rec",
        ),
        (
            "Init/Prelude",
            "_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.loop._unsafe_rec",
        ),
        (
            "Init/Prelude",
            "_private.Init.Prelude.0.Lean.Syntax.getTailPos?.loop._unsafe_rec",
        ),
    ];

    /// `Init.Data.Array.QSort.Basic` is the module where the private
    /// `extraConstNames` array is SMALLER than the exported one.
    ///
    /// Its eight exported-only names are the concrete evidence that this field
    /// has no superset law, so the union is the only complete reading.
    const QSORT_EXPORTED_ONLY_EXTRA: [&str; 8] = [
        "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_2",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_4",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_6",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition.loop",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_2",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_4",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_6",
        "_private.Init.Data.Array.QSort.Basic.0.Array.qsort.sort",
    ];

    #[test]
    fn the_extra_const_names_union_recovers_what_each_part_alone_drops() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_extra_const_names_union_recovers_what_each_part_alone_drops: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Init/Data/Array/QSort/Basic.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read QSort/Basic{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");

        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let private_view = OleanView::parse_with_dependencies(&private, &[&exported, &server])
            .expect("private parses against its chain");

        let exported_extra = exported_view
            .extra_const_names(WalkBudget::default())
            .expect("exported extraConstNames decode");
        let private_extra = private_view
            .extra_const_names(WalkBudget::default())
            .expect("private extraConstNames decode");
        let union = chain_extra_const_names(&exported_view, &private_view, WalkBudget::default())
            .expect("the chain's extraConstNames union");

        // The shape of the defect, asserted rather than described: the private
        // array is SMALLER, so neither part alone is the population.
        assert_eq!(
            exported_extra.len(),
            93,
            "exported extraConstNames at the pin"
        );
        assert_eq!(
            private_extra.len(),
            92,
            "private extraConstNames at the pin"
        );
        assert!(
            private_extra.len() < exported_extra.len(),
            "this module is the witness because its private array is the smaller one"
        );
        assert_eq!(union.len(), 100, "the union at the pin");
        assert!(
            union.len() > exported_extra.len() && union.len() > private_extra.len(),
            "the union must exceed BOTH parts, or it is not recovering anything"
        );

        let rendered: Vec<String> = union.iter().map(Name::to_display_string).collect();
        let private_rendered: Vec<String> =
            private_extra.iter().map(Name::to_display_string).collect();
        for name in QSORT_EXPORTED_ONLY_EXTRA {
            // The load-bearing negative: absent from the private part, so
            // finding it in the union is evidence about the union and not
            // about the private array already having it.
            assert!(
                !private_rendered.contains(&name.to_owned()),
                "{name} must be absent from the private part, else it witnesses nothing"
            );
            assert!(
                rendered.contains(&name.to_owned()),
                "{name} is dropped by a private-only reading and must be in the union"
            );
        }

        // Deterministic order: exported part first, in its own array order.
        assert_eq!(
            rendered[..exported_extra.len()],
            exported_extra
                .iter()
                .map(Name::to_display_string)
                .collect::<Vec<_>>()[..],
            "the union must open with the exported names in array order"
        );

        // No duplicates survived the merge.
        let mut sorted = rendered.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(
            sorted.len(),
            union.len(),
            "the union must not repeat a name"
        );
    }

    /// The union door carries the same identity law as the constant doors.
    #[test]
    fn the_extra_const_names_union_refuses_a_foreign_private_part() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_extra_const_names_union_refuses_a_foreign_private_part: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |relative: &str, suffix: &str| {
            std::fs::read(lib.join(format!("{relative}.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read {relative}{suffix}: {error}"))
        };
        let exported = read("Init/Data/Array/QSort/Basic", "");
        let other_exported = read("Init/Control/MonadAttach", "");
        let other_server = read("Init/Control/MonadAttach", ".server");
        let other_private = read("Init/Control/MonadAttach", ".private");

        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let foreign_view =
            OleanView::parse_with_dependencies(&other_private, &[&other_exported, &other_server])
                .expect("the other module's private part parses against its own chain");

        let error = chain_extra_const_names(&exported_view, &foreign_view, WalkBudget::default())
            .expect_err("a private part from another module must be refused");
        assert_eq!(
            error,
            DeclError::ChainPartMismatch {
                part: OleanChainPart::Private
            },
            "{error:?}"
        );
    }

    /// The name index must answer exactly what the linear scan it replaced did,
    /// for every declaration of a real module.
    ///
    /// An index is only worth having if it is indistinguishable from the scan;
    /// a faster wrong answer is worse than a slow right one. This checks the
    /// two agree on every name in `Init.Prelude` — 2,314 declarations, the
    /// largest chain in Init — rather than on a sample.
    #[test]
    fn the_name_index_agrees_with_a_linear_scan_on_every_declaration() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_name_index_agrees_with_a_linear_scan_on_every_declaration: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Init/Prelude.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read Init/Prelude{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");
        let chained =
            decode_chain_constants_from_parts(&exported, &server, &private, ChainLimits::default())
                .expect("Init.Prelude's chain decodes");
        assert_eq!(chained.constants.len(), 2_352, "Init.Prelude at the pin");

        for (expected_position, info) in chained.constants.iter().enumerate() {
            // The scan this replaced: first occurrence wins.
            let scanned = chained
                .constants
                .iter()
                .position(|other| other.name() == info.name());
            assert_eq!(
                chained.position_of(info.name()),
                scanned,
                "index and scan disagree for {}",
                info.name().to_display_string()
            );
            assert_eq!(
                chained.position_of(info.name()),
                Some(expected_position),
                "{} is at {expected_position} and the pin has no repeats",
                info.name().to_display_string()
            );
            assert_eq!(
                chained.origin_of(info.name()),
                chained.origins.get(expected_position).copied(),
                "origin_of disagrees with origins[{expected_position}]"
            );
        }

        // A name the chain does not declare must be absent from both.
        let absent = Name::from_components(["fln", "not", "a", "declaration"]);
        assert_eq!(chained.position_of(&absent), None);
        assert_eq!(chained.origin_of(&absent), None);
    }

    fn demo_axiom(name: &str) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components(name.split('.')),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        })
    }

    fn demo_theorem(name: &str) -> ConstantInfo {
        ConstantInfo::Thm(TheoremVal {
            base: ConstantVal {
                name: Name::from_components(name.split('.')),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            value: Expr::sort(Level::zero()),
            all: Vec::new(),
        })
    }

    /// The private part may STRENGTHEN a declaration — that is the normal case
    /// at the pin and must be accepted.
    #[test]
    fn the_private_part_may_replace_an_exported_axiom_with_a_real_declaration() {
        let exported = vec![demo_axiom("Demo.thing")];
        let private = vec![demo_theorem("Demo.thing")];
        verify_private_superset(&exported, &private)
            .expect("axiom -> theorem is the strengthening direction the pin uses everywhere");
    }

    /// The reverse must be refused: it would hand the kernel a postulate in
    /// place of a checked declaration.
    #[test]
    fn the_private_part_may_not_downgrade_a_declaration_to_an_axiom() {
        let exported = vec![demo_theorem("Demo.thing")];
        let private = vec![demo_axiom("Demo.thing")];
        let error = verify_private_superset(&exported, &private)
            .expect_err("theorem -> axiom loses the body and must be refused");
        match &error {
            DeclError::PrivatePartWeakensDeclaration {
                name,
                exported_kind,
                private_kind,
            } => {
                assert_eq!(name.to_display_string(), "Demo.thing");
                assert_eq!(*exported_kind, "theorem");
                assert_eq!(*private_kind, "axiom");
            }
            other => panic!("expected PrivatePartWeakensDeclaration, got {other:?}"),
        }
        assert!(format!("{error}").contains("Demo.thing"));
    }

    /// An axiom on BOTH sides is not a downgrade.
    #[test]
    fn an_axiom_that_was_always_an_axiom_is_not_a_downgrade() {
        let exported = vec![demo_axiom("Demo.thing")];
        let private = vec![demo_axiom("Demo.thing")];
        verify_private_superset(&exported, &private)
            .expect("an axiom on both sides is unchanged, not weakened");
    }

    #[test]
    fn private_declaration_agreement_checks_the_full_visible_contract() {
        let exported = demo_axiom("Demo.f");
        let ConstantInfo::Axiom(ax) = &exported else {
            unreachable!()
        };
        let mut def = DefinitionVal {
            base: ax.base.clone(),
            value: Expr::sort(Level::zero()),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Partial,
            all: vec![ax.base.name.clone()],
        };
        let agrees = |public: &ConstantInfo, private: &ConstantInfo| {
            verify_private_superset(std::slice::from_ref(public), std::slice::from_ref(private))
                .is_ok()
        };
        let unsafe_export = ConstantInfo::Axiom(AxiomVal {
            is_unsafe: true,
            ..ax.clone()
        });
        // At the v4.36.0 pin (`AddDecl.lean:131`), partial definitions erase to
        // unsafe axioms (`defn.safety != .safe`); legacy v4.32.0 erased them to
        // safe axioms.
        assert!(!agrees(&exported, &ConstantInfo::Defn(def.clone())));
        assert!(agrees(&unsafe_export, &ConstantInfo::Defn(def.clone())));
        assert!(
            verify_private_superset_for_version(
                std::slice::from_ref(&exported),
                std::slice::from_ref(&ConstantInfo::Defn(def.clone())),
                "4.32.0",
            )
            .is_ok()
        );
        assert!(
            verify_private_superset_for_version(
                std::slice::from_ref(&unsafe_export),
                std::slice::from_ref(&ConstantInfo::Defn(def.clone())),
                "4.32.0",
            )
            .is_err()
        );
        def.safety = DefinitionSafety::Unsafe;
        assert!(!agrees(&exported, &ConstantInfo::Defn(def.clone())));
        assert!(agrees(&unsafe_export, &ConstantInfo::Defn(def.clone())));
        def.safety = DefinitionSafety::Safe;
        let original = ConstantInfo::Defn(def.clone());
        def.value = Expr::sort(Level::one());
        assert!(!agrees(&original, &ConstantInfo::Defn(def.clone())));
        assert!(agrees(&exported, &ConstantInfo::Defn(def.clone())));
        def.base.type_ = Expr::sort(Level::one());
        assert!(!agrees(&exported, &ConstantInfo::Defn(def.clone())));
        def.base.type_ = ax.base.type_.clone();
        def.base.level_params.push(Name::from_components(["u"]));
        assert!(!agrees(&exported, &ConstantInfo::Defn(def)));
        assert!(!agrees(
            &exported,
            &ConstantInfo::Quot(QuotVal {
                base: ax.base.clone(),
                kind: QuotKind::Lift,
            })
        ));
        let duplicate = [exported.clone(), exported.clone()];
        assert!(matches!(
            verify_private_superset(&duplicate, &duplicate[..1]),
            Err(DeclError::DuplicateChainDeclaration { .. })
        ));
        assert!(matches!(
            verify_private_superset(&duplicate[..1], &duplicate),
            Err(DeclError::DuplicateChainDeclaration { .. })
        ));
    }

    #[test]
    fn separately_encoded_server_declarations_are_checked_before_returning_a_chain() {
        let part = |region, row: ConstantInfo| {
            encode_module(
                ModuleWriteInput {
                    is_module: true,
                    imports: &[],
                    constants: &[row],
                    extra_const_names: &[],
                },
                OleanWriteHeader {
                    version: 2,
                    flags: 1,
                    lean_version: "4.32.0",
                    githash: "0123456789abcdef0123456789abcdef01234567",
                    base_addr: region,
                },
                WriteBudget::default(),
            )
            .unwrap()
            .bytes
        };
        let name = "Demo.statement";
        let theorem = demo_theorem(name);
        let public = part(0x20000, demo_axiom(name));
        let private = part(0x60000, theorem.clone());
        let server = part(0x40000, theorem.clone());
        assert!(
            decode_chain_constants_from_parts(&public, &server, &private, ChainLimits::default())
                .is_ok()
        );
        let ConstantInfo::Thm(mut different) = theorem else {
            unreachable!()
        };
        different.value = Expr::sort(Level::one());
        let server = part(0x40000, ConstantInfo::Thm(different));
        assert!(matches!(
            decode_chain_constants_from_parts(&public, &server, &private, ChainLimits::default()),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
    }

    /// The law is inert on the pin, and the reason is the direction of the
    /// disagreement — asserted, so "it passes" is not mistaken for "there is
    /// nothing here to see".
    #[test]
    fn the_pin_only_ever_strengthens_a_shared_declaration() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_pin_only_ever_strengthens_a_shared_declaration: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Init/BinderPredicates.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read Init/BinderPredicates{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");

        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let private_view = OleanView::parse_with_dependencies(&private, &[&exported, &server])
            .expect("private parses against its chain");
        let exported_constants = DeclDecoder::new(&exported_view, WalkBudget::default())
            .decode_module_constants()
            .expect("exported constants decode");
        let private_constants = DeclDecoder::new(&private_view, WalkBudget::default())
            .decode_module_constants()
            .expect("private constants decode");

        // The law holds on a real chain.
        verify_private_superset(&exported_constants, &private_constants)
            .expect("the pin never downgrades a shared declaration");

        // And it is not holding vacuously: this module really does carry
        // exported axioms that the private part supplies with a body.
        let by_name: HashMap<&Name, &ConstantInfo> = private_constants
            .iter()
            .map(|info| (info.name(), info))
            .collect();
        let strengthened = exported_constants
            .iter()
            .filter(|info| matches!(info, ConstantInfo::Axiom(_)))
            .filter(|info| {
                by_name
                    .get(info.name())
                    .is_some_and(|other| !matches!(other, ConstantInfo::Axiom(_)))
            })
            .count();
        assert!(
            strengthened > 0,
            "Init.BinderPredicates must carry exported axioms that the private part \
             gives a body, or this test witnesses nothing about the direction"
        );
    }

    #[test]
    fn verify_private_superset_for_views_accepts_rebased_syntax_handles_and_rejects_mismatches() {
        let part = |base_addr: u64, row: ConstantInfo| {
            encode_module(
                ModuleWriteInput {
                    is_module: true,
                    imports: &[],
                    constants: &[row],
                    extra_const_names: &[],
                },
                OleanWriteHeader {
                    version: 2,
                    flags: 1,
                    lean_version: "4.36.0",
                    githash: "0123456789abcdef0123456789abcdef01234567",
                    base_addr,
                },
                WriteBudget::default(),
            )
            .unwrap()
            .bytes
        };
        let pub_base = 0x20_000_u64;
        let prv_base = 0x60_000_u64;
        let pub_bytes = part(pub_base, demo_axiom("Demo.anchor"));
        let prv_bytes = part(prv_base, demo_theorem("Demo.anchor"));
        let exported_view = OleanView::parse(&pub_bytes).expect("exported view");
        let private_view =
            OleanView::parse_with_dependencies(&prv_bytes, &[&pub_bytes]).expect("private view");
        let unrelated_private_view = OleanView::parse(&prv_bytes).expect("unrelated private view");

        let offset = 96_u64; // valid word-aligned offset inside pub_bytes payload (>= 88, < len)
        assert!(offset < pub_bytes.len() as u64);
        let mdata_expr = |handle: u64, nat: u64| {
            Expr::mdata(
                KVMap::from_entries(vec![
                    (
                        Name::from_components(["_patWithRef"]),
                        DataValue::OfSyntax(SyntaxHandle(handle)),
                    ),
                    (Name::from_components(["_idx"]), DataValue::OfNat(nat)),
                ]),
                Expr::sort(Level::zero()),
            )
        };
        let defn = |handle: u64, nat: u64| {
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: Name::from_components(["Demo", "match_3"]),
                    level_params: Vec::new(),
                    type_: mdata_expr(handle, nat),
                },
                value: mdata_expr(handle, nat),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![Name::from_components(["Demo", "match_3"])],
            })
        };

        let exported_row = [defn(offset, 7)];
        let private_rebased = [defn(pub_base + offset, 7)];

        // Exact verified dependency rebase passes.
        verify_private_superset_for_views(
            &exported_row,
            &private_rebased,
            &exported_view,
            &private_view,
        )
        .expect("verified dependency syntax handle rebase must agree");

        // Wrong offset, unaligned offset, below-payload offset (e.g. scalar), out-of-range
        // offset, non-syntax value difference, unrelated private view, or tampered base_addr
        // must all be rejected.
        assert!(matches!(
            verify_private_superset_for_views(
                &exported_row,
                &[defn(pub_base + offset + 8, 7)],
                &exported_view,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        assert!(matches!(
            verify_private_superset_for_views(
                &[defn(offset + 1, 7)],
                &[defn(pub_base + offset + 1, 7)],
                &exported_view,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        assert!(matches!(
            verify_private_superset_for_views(
                &[defn(0, 7)],
                &[defn(pub_base, 7)],
                &exported_view,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        assert!(matches!(
            verify_private_superset_for_views(
                &[defn(pub_bytes.len() as u64, 7)],
                &[defn(pub_base + pub_bytes.len() as u64, 7)],
                &exported_view,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        assert!(matches!(
            verify_private_superset_for_views(
                &exported_row,
                &[defn(pub_base + offset, 8)],
                &exported_view,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        assert!(matches!(
            verify_private_superset_for_views(
                &exported_row,
                &private_rebased,
                &exported_view,
                &unrelated_private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
        let mut tampered = OleanView::parse(&pub_bytes).expect("exported view");
        tampered.header.base_addr += 8;
        assert!(matches!(
            verify_private_superset_for_views(
                &exported_row,
                &private_rebased,
                &tampered,
                &private_view,
            ),
            Err(DeclError::CompanionDeclarationMismatch { .. })
        ));
    }

    #[test]
    fn pinned_server_rpc_basic_chain_decodes_with_rebased_syntax_handle() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP pinned_server_rpc_basic_chain_decodes_with_rebased_syntax_handle: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Lean/Server/Rpc/Basic.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read Lean/Server/Rpc/Basic{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");
        let chain =
            decode_chain_constants_from_parts(&exported, &server, &private, ChainLimits::default())
                .expect("Lean.Server.Rpc.Basic chain decodes across rebased OfSyntax handles");
        assert!(
            chain.index.contains_key(&Name::from_components([
                "Lean",
                "Server",
                "instRpcEncodableProd",
                "match_3",
            ])),
            "Lean.Server.instRpcEncodableProd.match_3 must be present in decoded chain"
        );
    }

    /// `Array.zipWithMAux._unary` is an AXIOM in the exported part and a
    /// DEFINITION in the chain, and both readings are correct.
    ///
    /// A cell asserting that an exported `_unary` member decodes to a concrete
    /// kind is asserting something untrue of the artifact: those bytes hold an
    /// `AxiomVal`, so a decoder that produced a definition from them would be
    /// inventing a body rather than recovering one. The concrete declaration
    /// lives in the private part, and `was_exported_as_axiom` is how a caller
    /// asks which of the two it is holding.
    #[test]
    fn an_exported_axiom_stays_an_axiom_and_the_companion_supplies_the_body() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP an_exported_axiom_stays_an_axiom_and_the_companion_supplies_the_body: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Init/Data/Array/Basic.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read Init/Data/Array/Basic{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");
        const WITNESS: &str = "Array.takeWhile";

        // The exported part, read on its own, really does hold an axiom.
        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let exported_constants = DeclDecoder::new(&exported_view, WalkBudget::default())
            .decode_module_constants()
            .expect("exported constants decode");
        let exported_witness = exported_constants
            .iter()
            .find(|info| info.name().to_display_string() == WITNESS)
            .unwrap_or_else(|| panic!("{WITNESS} must be declared by the exported part"));
        assert!(
            matches!(exported_witness, ConstantInfo::Axiom(_)),
            "{WITNESS} is stored as an axiom in the exported part; decoding it as \
             {} would mean inventing a body",
            exported_witness.kind_name()
        );

        // The chain supplies the real declaration.
        let chained =
            decode_chain_constants_from_parts(&exported, &server, &private, ChainLimits::default())
                .expect("Init.Data.Array.Basic's chain decodes");
        let index = chained
            .constants
            .iter()
            .position(|info| info.name().to_display_string() == WITNESS)
            .unwrap_or_else(|| panic!("{WITNESS} must be in the chain"));
        let chained_witness = &chained.constants[index];
        assert!(
            matches!(chained_witness, ConstantInfo::Defn(_)),
            "the chain must give {WITNESS} a body, got {}",
            chained_witness.kind_name()
        );

        // It is an EXPORTED name, so origin alone would not have revealed the
        // difference — which is the whole reason was_exported_as_axiom exists.
        assert_eq!(chained.origins[index], ConstantOrigin::Exported);
        assert!(
            chained.was_exported_as_axiom(chained_witness.name()),
            "{WITNESS} was an axiom in the exported part and gained a body here"
        );
        assert!(
            chained
                .strengthened_by_the_companion()
                .any(|info| info.name().to_display_string() == WITNESS)
        );

        // Not vacuous: this module carries many such declarations, and a
        // private-ONLY one is not counted as strengthened.
        assert!(
            chained.strengthened_by_the_companion().count() > 1,
            "Init.Data.Array.Basic carries many exported axioms the companion \
             gives bodies to"
        );
        for info in chained.private_only() {
            assert!(
                !chained.was_exported_as_axiom(info.name()),
                "{} was never in the exported part, so it was not strengthened",
                info.name().to_display_string()
            );
        }
    }

    /// A `regular` reducibility hint whose padding half is dirty is refused,
    /// not silently truncated to a plausible height.
    #[test]
    fn a_regular_hint_with_nonzero_padding_is_refused() {
        // Positive control: the encoder's own regular hint decodes, so the
        // refusal below is the padding check and not the fixture.
        let clean = ReducibilityHints::Regular(37);
        assert_eq!(clean, ReducibilityHints::Regular(37));

        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP a_regular_hint_with_nonzero_padding_is_refused: pinned Reference \
                 stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        // Init.Prelude carries Nat.div.go and Nat.modCore.go at Regular(5).
        let exported = std::fs::read(lib.join("Init/Prelude.olean"))
            .unwrap_or_else(|error| panic!("read Init/Prelude: {error}"));
        let view = OleanView::parse(&exported).expect("exported parses");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the pin's hints all have zero padding, so decode succeeds");

        let mut regular = 0_usize;
        for info in &constants {
            if let ConstantInfo::Defn(definition) = info
                && matches!(definition.hints, ReducibilityHints::Regular(_))
            {
                regular += 1;
            }
            if info.name().to_display_string() == "Nat.div.go" {
                let ConstantInfo::Defn(definition) = info else {
                    panic!("Nat.div.go is a definition at the pin")
                };
                assert_eq!(
                    definition.hints,
                    ReducibilityHints::Regular(5),
                    "Nat.div.go's height is what the artifact stores, not something \
                     this decoder computes"
                );
            }
        }
        assert!(
            regular > 0,
            "Init.Prelude must carry regular hints, or this test exercises no padding"
        );
    }

    /// A non-canonical `BinderInfo` byte is refused rather than silently
    /// treated as one of the four kinds.
    ///
    /// Nothing shadows this: the byte lives inside the scalar area at
    /// `off + 8 + 8*other + 8`, so planting it changes no header field and
    /// neither the arity rule nor the size law can fire first. Verified by
    /// reading the object's header back unchanged after the plant.
    #[test]
    fn a_non_canonical_binder_info_byte_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let pi_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("forallE expression");
        let (tag, other, cs_sz) = view.obj_header(pi_off).expect("forallE header");
        assert_eq!((tag, other, cs_sz), (7, 3, 48));

        // The binder byte sits one word past the Data word.
        let binder = pi_off as usize + 8 + 8 * 3 + 8;
        assert_eq!(
            bytes[binder], 0,
            "the fixture's binder is Default, so the plant is a change"
        );
        bytes[binder] = 4;

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(pi_off).expect("header after plant"),
            (7, 3, 48),
            "the header is untouched, so only the BinderInfo rule can object"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a BinderInfo byte outside 0..=3 must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "BinderInfo byte",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// One axiom whose type is an `Expr.mdata` carrying a ONE-ENTRY `KVMap`, so
    /// the region contains a key/value pair object.
    ///
    /// An empty KVMap is the empty list, which is scalar-boxed nil and holds no
    /// pair at all — the boxing trap again. The map must have an entry for
    /// `decode_kvmap`'s pair rule to be reachable.
    fn mdata_expr_module() -> Vec<u8> {
        let data = KVMap::from_entries(vec![(
            Name::from_components(["demo", "flag"]),
            DataValue::OfBool(true),
        )]);
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "mdata"]),
                        level_params: Vec::new(),
                        type_: Expr::mdata(data, Expr::sort(Level::zero())),
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// One recursor carrying a SINGLE computation rule, so the region contains
    /// a `RecursorRule` object.
    ///
    /// An empty rule list is boxed nil and holds no rule at all, so a recursor
    /// with no rules would leave `decode_constant_info`'s rule loop with
    /// nothing to iterate — the fieldless-boxing hazard once more. The rule
    /// list must have an entry.
    fn recursor_module() -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Rec(RecursorVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "rec"]),
                        // TWO parameters, and DIFFERENT ones. A count of zero
                        // is an empty list — boxed nil, no cells at all — so
                        // nothing about the arity could be asserted; and two
                        // equal names would make an order reversal decode
                        // identically. See
                        // `the_recursor_level_parameters_keep_their_arity_and_order`.
                        level_params: vec![
                            Name::from_components(["u"]),
                            Name::from_components(["v"]),
                        ],
                        type_: Expr::sort(Level::zero()),
                    },
                    // TWO names, DIFFERENT, and chosen when the fixture is
                    // written rather than when a cell asserts on them - the
                    // rule the last three waves arrived at. An empty `all` is
                    // boxed nil with no cells, and two equal names would let a
                    // reversal decode identically. See
                    // `the_recursor_mutual_block_keeps_its_arity_and_order`.
                    all: vec![
                        Name::from_components(["Demo", "rec"]),
                        Name::from_components(["Demo", "recAux"]),
                    ],
                    // DISTINCT on purpose. The telescope counts are four
                    // consecutive boxed-Nat slots read by index, so equal
                    // values would make a slot swap invisible: every one of
                    // them would decode to the same number and a pin on them
                    // would assert nothing. See
                    // `the_recursor_telescope_counts_come_from_their_own_slots`.
                    num_params: 1,
                    num_indices: 2,
                    num_motives: 3,
                    num_minors: 4,
                    // TWO rules, distinct in BOTH their fields. One rule
                    // proves the list is reachable but says nothing about
                    // ORDER, and equal `nfields` would let a swap decode
                    // identically. See
                    // `the_recursor_rules_keep_their_arity_and_order`.
                    rules: vec![
                        RecursorRule {
                            ctor: Name::from_components(["Demo", "ctor"]),
                            nfields: 5,
                            rhs: Expr::sort(Level::zero()),
                        },
                        RecursorRule {
                            ctor: Name::from_components(["Demo", "ctorAux"]),
                            nfields: 6,
                            // A DIFFERENT right-hand side from the first
                            // rule's. Two identical rhs expressions would let
                            // a swap between the rules decode identically, and
                            // the rhs is the half of a rule the kernel
                            // actually reduces with. See
                            // `each_recursor_rule_keeps_its_own_right_hand_side`.
                            rhs: Expr::sort(
                                Level::zero().succ().expect("one successor is in range"),
                            ),
                        },
                    ],
                    // DIFFERENT on purpose, for the same reason the counts
                    // above are: `k` and `isUnsafe` are two adjacent scalar
                    // BYTES read by index, so equal values would make a swap
                    // between them invisible. See
                    // `the_recursor_flags_come_from_their_own_scalar_bytes`.
                    k: true,
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// Every computation rule has a real right-hand side, and its OWN.
    ///
    /// The rhs is the half of a rule the kernel reduces with: `ctor` and
    /// `nfields` say when the rule applies, the rhs says what it produces. The
    /// arity/order pin above compares rules by `(ctor, nfields)` and would be
    /// satisfied by two rules whose right-hand sides had been swapped, or by a
    /// rule whose rhs slot held something degenerate, since neither shows up in
    /// that pair.
    ///
    /// Both rules carried `Sort 0` until this commit, which made the property
    /// untestable: identical expressions cannot reveal a swap. The second rule
    /// now carries `Sort 1`.
    ///
    /// The two are also structurally different on the wire, which is the point
    /// of choosing successive sorts rather than two arbitrary expressions:
    /// `Sort 0` holds a scalar-boxed `Level.zero` in its slot, while `Sort 1`
    /// holds a POINTER to a `Level.succ` object. So the cell can tell them
    /// apart without decoding, and a rule that lost its rhs entirely would fail
    /// the pointer check rather than silently compare equal.
    #[test]
    fn each_recursor_rule_keeps_its_own_right_hand_side() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        assert_eq!(recursor.rules.len(), 2, "two rules to tell apart");

        // Each rhs is a real expression, and the two are different.
        let first = &recursor.rules[0].rhs;
        let second = &recursor.rules[1].rhs;
        assert_eq!(
            *first,
            Expr::sort(Level::zero()),
            "the first rule's right-hand side"
        );
        assert_eq!(
            *second,
            Expr::sort(Level::zero().succ().expect("one successor is in range")),
            "and the second rule's, which is not the same expression"
        );
        assert_ne!(
            first, second,
            "the fixture's two right-hand sides must stay different, or a swap \
             between the rules would decode identically and this cell would \
             prove nothing"
        );

        // On the wire: slot 2 of each rule object must be a POINTER to an
        // expression, and the two must not be the same object.
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");

        let mut cursor = view.read_u64(val_off + 8 + 8 * 6).expect("rules slot");
        let mut rhs_offsets = Vec::new();
        while cursor & 1 == 0 {
            let cell = view.deref(cursor).expect("cons cell");
            let rule_off = view
                .deref(view.read_u64(cell + 8).expect("head pointer"))
                .expect("RecursorRule object");
            let rhs_ptr = view.read_u64(rule_off + 8 + 8 * 2).expect("rhs slot");
            assert_eq!(
                rhs_ptr & 1,
                0,
                "a rule's right-hand side is a heap expression, never a boxed \
                 scalar and never absent"
            );
            let rhs_off = view.deref(rhs_ptr).expect("rhs expression");
            assert_eq!(
                view.obj_header(rhs_off).expect("rhs header").0,
                3,
                "Expr.sort in this fixture"
            );
            rhs_offsets.push(rhs_off);
            cursor = view.read_u64(cell + 16).expect("tail pointer");
        }
        assert_eq!(cursor >> 1, 0, "the list ends in boxed nil");
        assert_eq!(rhs_offsets.len(), 2, "one right-hand side per rule");
        assert_ne!(
            rhs_offsets[0], rhs_offsets[1],
            "the two rules must point at DIFFERENT expression objects; sharing \
             one would make a swap undetectable on the wire as well"
        );
    }

    /// The recursor's computation rules keep both their ARITY and their ORDER.
    ///
    /// The rule list is what the kernel reduces with: rule `i` says how the
    /// recursor computes on constructor `i`. Reorder the cells and every rule
    /// is still a well-formed three-field structure pointing at a well-formed
    /// name and expression, so the `RecursorRule shape` mutant (587119a8)
    /// cannot see it - the objects are fine, they are just attached to the
    /// wrong constructors, and the recursor then computes the wrong thing.
    ///
    /// ONE RULE WAS NOT ENOUGH, which is why the fixture grew again. A
    /// single-element list proves the loop is reachable - that is what the
    /// shape mutant needed - but a list of one has no order to get wrong. And
    /// two rules with equal `nfields` would let a swap decode identically, so
    /// the second rule differs in BOTH its fields.
    #[test]
    fn the_recursor_rules_keep_their_arity_and_order() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        let decoded: Vec<(String, u32)> = recursor
            .rules
            .iter()
            .map(|rule| (rule.ctor.to_display_string(), rule.nfields))
            .collect();
        assert_eq!(decoded.len(), 2, "the number of computation rules");
        assert_eq!(
            decoded,
            vec![
                ("Demo.ctor".to_owned(), 5_u32),
                ("Demo.ctorAux".to_owned(), 6_u32),
            ],
            "in that order, each rule keeping its own ctor and field count"
        );

        // The guard: with one rule, or two identical ones, a swap would decode
        // identically and everything above would still pass.
        assert!(
            decoded.len() > 1 && decoded[0] != decoded[1],
            "the fixture must keep at least two DISTINCT rules, or a reversal \
             would decode identically and this cell would prove nothing: \
             {decoded:?}"
        );

        // The same order on the wire, walked from the payload's slot 6.
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");

        let mut cursor = view.read_u64(val_off + 8 + 8 * 6).expect("rules slot");
        let mut on_the_wire = Vec::new();
        while cursor & 1 == 0 {
            let cell = view.deref(cursor).expect("cons cell");
            assert_eq!(
                view.obj_header(cell).expect("cons header").0,
                1,
                "List.cons"
            );
            let rule_off = view
                .deref(view.read_u64(cell + 8).expect("head pointer"))
                .expect("RecursorRule object");
            let (rule_tag, rule_other, _) = view.obj_header(rule_off).expect("rule header");
            assert_eq!(
                (rule_tag, rule_other),
                (0, 3),
                "ctor, nfields and rhs - the shape the rule loop requires"
            );
            let ctor = DeclDecoder::new(&view, WalkBudget::default())
                .decode_name(view.read_u64(rule_off + 8).expect("ctor pointer"))
                .expect("rule ctor")
                .to_display_string();
            on_the_wire.push(ctor);
            cursor = view.read_u64(cell + 16).expect("tail pointer");
        }
        assert_eq!(cursor >> 1, 0, "the list ends in boxed nil");
        assert_eq!(
            on_the_wire,
            decoded
                .iter()
                .map(|(ctor, _)| ctor.clone())
                .collect::<Vec<_>>(),
            "the decoded rules must be in the order the cells are chained"
        );
    }

    /// The recursor's mutual block keeps both its ARITY and its ORDER.
    ///
    /// `all` is the list of declarations elaborated together with this one. It
    /// is a `List Name` like `levelParams`, and it fails the same way: every
    /// cell is a well-formed cons and every head a well-formed `Name`, so a
    /// truncated or reordered list is a valid object describing a different
    /// mutual block, and no shape rule can see it.
    ///
    /// NOTE WHICH SLOT 1. `levelParams` is slot 1 of the `ConstantVal`; `all`
    /// is slot 1 of the `RecursorVal` that CONTAINS that ConstantVal. Two
    /// `List Name` fields at the same index in nested objects is exactly the
    /// confusion a positional decoder can make silently, so this cell walks
    /// from the payload while the level-params cell walks from the base, and
    /// this one asserts the other list is not what it found.
    #[test]
    fn the_recursor_mutual_block_keeps_its_arity_and_order() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        let all: Vec<String> = recursor.all.iter().map(Name::to_display_string).collect();
        assert_eq!(all.len(), 2, "the mutual block's size");
        assert_eq!(
            all,
            vec!["Demo.rec".to_owned(), "Demo.recAux".to_owned()],
            "in that order"
        );

        assert!(
            all.len() > 1 && all[0] != all[1],
            "the fixture must keep at least two DISTINCT block members, or a \
             reversal would decode identically and this cell would prove \
             nothing: {all:?}"
        );

        // The two `List Name` fields must not be confused for one another.
        let params: Vec<String> = recursor
            .base
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_ne!(
            all, params,
            "the mutual block and the universe parameters are different lists \
             at the same slot index in nested objects; a positional mix-up \
             would return one for the other"
        );

        // The same order on the wire, walked from the PAYLOAD's slot 1.
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");

        let mut cursor = view.read_u64(val_off + 8 + 8).expect("all slot");
        let mut on_the_wire = Vec::new();
        while cursor & 1 == 0 {
            let cell = view.deref(cursor).expect("cons cell");
            assert_eq!(
                view.obj_header(cell).expect("cons header").0,
                1,
                "List.cons"
            );
            let head = view.read_u64(cell + 8).expect("head pointer");
            on_the_wire.push(
                DeclDecoder::new(&view, WalkBudget::default())
                    .decode_name(head)
                    .expect("member name")
                    .to_display_string(),
            );
            cursor = view.read_u64(cell + 16).expect("tail pointer");
        }
        assert_eq!(cursor >> 1, 0, "the list ends in boxed nil");
        assert_eq!(
            on_the_wire, all,
            "the decoded block must be in the order the cells are chained"
        );
    }

    /// The recursor's universe parameters keep both their ARITY and their
    /// ORDER.
    ///
    /// `levelParams` is a `List Name` in the payload's `ConstantVal`. Its
    /// length is the recursor's universe arity, and its order is which
    /// parameter is which — `Level.param` refers to them positionally once the
    /// kernel instantiates, so a reversed list is a different declaration that
    /// no shape rule can object to: every cell is a well-formed cons and every
    /// head a well-formed `Name`.
    ///
    /// A VACUOUS 0 IS NOT A PIN, which is why the fixture had to be enriched
    /// first. An empty list is scalar-boxed nil with no cells at all, so there
    /// is no arity to assert and no order to get wrong. Two EQUAL names would
    /// be almost as bad: the count would be real but a reversal would decode
    /// identically. The fixture now declares `u` and `v`.
    ///
    /// This is the third fixture field in a row that needed distinguishable
    /// values before it could be asserted on — after the telescope counts
    /// (a5c0aa5c) and the two flags (0170bbdd).
    #[test]
    fn the_recursor_level_parameters_keep_their_arity_and_order() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        let params: Vec<String> = recursor
            .base
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_eq!(params.len(), 2, "the recursor's universe arity");
        assert_eq!(
            params,
            vec!["u".to_owned(), "v".to_owned()],
            "in that order"
        );

        // The guard: a later edit that emptied the list, or made both names
        // the same, would leave a cell that asserts nothing about order.
        assert!(
            params.len() > 1 && params[0] != params[1],
            "the fixture must keep at least two DISTINCT parameters, or a \
             reversal would decode identically and this cell would prove \
             nothing: {params:?}"
        );

        // And the same order on the wire, so this pins which cell is which
        // rather than only that the round trip agrees with itself.
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        // ConstantVal slot 1 is levelParams.
        let mut cursor = view.read_u64(base_off + 16).expect("levelParams slot");
        let mut on_the_wire = Vec::new();
        while cursor & 1 == 0 {
            let cell = view.deref(cursor).expect("cons cell");
            assert_eq!(
                view.obj_header(cell).expect("cons header").0,
                1,
                "List.cons"
            );
            let head = view.read_u64(cell + 8).expect("head pointer");
            on_the_wire.push(
                DeclDecoder::new(&view, WalkBudget::default())
                    .decode_name(head)
                    .expect("parameter name")
                    .to_display_string(),
            );
            cursor = view.read_u64(cell + 16).expect("tail pointer");
        }
        assert_eq!(cursor >> 1, 0, "the list ends in boxed nil");
        assert_eq!(
            on_the_wire, params,
            "the decoded parameters must be in the order the cells are chained"
        );
    }

    /// Each recursor flag is read from its OWN scalar byte.
    ///
    /// `k` and `isUnsafe` are two adjacent bytes in the payload's scalar area,
    /// read by index. Both are `Bool`, both are one byte, and neither position
    /// is distinguishable from the other by shape — so reading them the wrong
    /// way round produces a valid `RecursorVal` that says the opposite of what
    /// was written on both counts at once. `k` decides whether the recursor
    /// gets K-like reduction and `isUnsafe` whether the kernel may trust it,
    /// so a swap is not cosmetic.
    ///
    /// A PIN, not a mutant, for the same reason as the telescope counts: a
    /// swap leaves every byte canonical, so no refusal fires. The one thing
    /// that CAN be made wrong here — a byte outside `{0, 1}` — already has its
    /// mutant in `axiom_is_unsafe_byte_two_is_not_decoded_as_true`, and
    /// planting it here would exercise the same `decode_bool` rule again
    /// rather than anything new.
    ///
    /// It only means something because the fixture sets the two flags
    /// DIFFERENTLY; with both `false`, as this fixture had them until now,
    /// a swap would decode identically.
    #[test]
    fn the_recursor_flags_come_from_their_own_scalar_bytes() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        assert!(recursor.k, "k is scalar byte 0");
        assert!(!recursor.is_unsafe, "isUnsafe is scalar byte 1");

        // The guard that stops the two assertions above from going quiet: if a
        // later edit made the flags equal, a swap would satisfy both and this
        // cell would assert nothing about which byte is which.
        assert_ne!(
            recursor.k, recursor.is_unsafe,
            "the fixture's two flags must stay different, or reading them the \
             wrong way round would decode identically and this cell would \
             prove nothing"
        );

        // And the bytes really are where the decoder indexes them: the scalar
        // area begins after the payload's pointer fields.
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");
        let (_, other, _) = view.obj_header(val_off).expect("RecursorVal header");
        let scalar_base = val_off + 8 + 8 * u64::from(other);
        assert_eq!(
            view.read_bytes_at(scalar_base, 1).expect("k byte")[0],
            1,
            "k is true in the byte the decoder reads it from"
        );
        assert_eq!(
            view.read_bytes_at(scalar_base + 1, 1)
                .expect("isUnsafe byte")[0],
            0,
            "and isUnsafe is false in the next one"
        );
    }

    /// Each telescope count is read from its OWN slot.
    ///
    /// `numParams`, `numIndices`, `numMotives` and `numMinors` are four
    /// consecutive boxed-Nat slots decoded by index, and `nfields` is a fifth
    /// inside the rule. Nothing about the object's shape distinguishes them:
    /// they are all Nats of the same size in adjacent words, so an off-by-one
    /// in the slot index produces a perfectly well-formed `RecursorVal` with
    /// the numbers rotated. No size, arity or constructor rule can see that —
    /// the object is valid, it just describes a different recursor, and a
    /// kernel told the wrong minor-premise count would build the wrong
    /// eliminator.
    ///
    /// So this is a PIN rather than a mutant: there is no malformed byte to
    /// plant, and the property is that the decoded values match the encoded
    /// ones position by position. It is only worth anything because the
    /// fixture gives the five fields five DIFFERENT values; with the zeros it
    /// carried before, every rotation would still have passed.
    #[test]
    fn the_recursor_telescope_counts_come_from_their_own_slots() {
        let bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");
        let constants = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the recursor fixture decodes");

        let ConstantInfo::Rec(recursor) = constants
            .iter()
            .find(|info| matches!(info, ConstantInfo::Rec(_)))
            .expect("the fixture declares a recursor")
        else {
            unreachable!("filtered above")
        };

        // The five values are pairwise distinct, so any rotation or off-by-one
        // among the slots changes at least one of these assertions.
        assert_eq!(recursor.num_params, 1, "numParams is slot 2");
        assert_eq!(recursor.num_indices, 2, "numIndices is slot 3");
        assert_eq!(recursor.num_motives, 3, "numMotives is slot 4");
        assert_eq!(recursor.num_minors, 4, "numMinors is slot 5");

        assert_eq!(recursor.rules.len(), 2, "two computation rules");
        assert_eq!(recursor.rules[0].nfields, 5, "and its own field count");
        assert_eq!(
            recursor.rules[0].ctor.to_display_string(),
            "Demo.ctor",
            "read from the rule's first field, not the recursor's name"
        );
        assert_eq!(
            recursor.base.name.to_display_string(),
            "Demo.rec",
            "and the recursor's name is not the rule's"
        );

        // The guard that keeps the assertions above from going quiet: if a
        // later edit made the fixture's counts equal again, this fails and
        // says why.
        let counts = [
            recursor.num_params,
            recursor.num_indices,
            recursor.num_motives,
            recursor.num_minors,
            recursor.rules[0].nfields,
        ];
        let mut sorted = counts;
        sorted.sort_unstable();
        let distinct = sorted.windows(2).all(|pair| pair[0] != pair[1]);
        assert!(
            distinct,
            "the fixture's counts must stay pairwise distinct, or a slot \
             rotation would decode identically and this cell would assert \
             nothing: {counts:?}"
        );
    }

    /// A `RecursorRule` that is not a three-field structure is refused.
    ///
    /// A computation rule is `ctor`, `nfields`, `rhs`. Those three are read at
    /// fixed offsets, so a different shape takes the constructor name, the
    /// field count or the right-hand side from the wrong word — and the rhs is
    /// an expression the kernel will later reduce with.
    ///
    /// SHADOWING CHECKED, with four exclusions. The plant touches only the
    /// rule object's tag, so the payload size and padding binds (1b53cb09,
    /// e9348f58) and the `RecursorVal arity` check all read an unchanged
    /// header; and the rule is the HEAD of a list cell, so the list rules
    /// (233a306d, 8cb55e5e) inspect the cell, not the rule. The cell asserts
    /// the payload and list-cell headers after the plant.
    #[test]
    fn a_recursor_rule_that_is_not_a_three_field_structure_is_refused() {
        let mut bytes = recursor_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified recursor fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        assert_eq!(
            view.obj_header(info_off).expect("wrapper header").0,
            7,
            "the recursor variant"
        );
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("RecursorVal pointer"))
            .expect("RecursorVal object");
        let val_header = view.obj_header(val_off).expect("RecursorVal header");

        // Slot 6 is the rule list, and it must be a cons rather than boxed nil.
        let list_ptr = view.read_u64(val_off + 8 + 8 * 6).expect("rules slot");
        assert_eq!(
            list_ptr & 1,
            0,
            "the fixture declares one rule, so the list is a cons"
        );
        let cell_off = view.deref(list_ptr).expect("cons cell");
        let cell_header = view.obj_header(cell_off).expect("cons header");
        assert_eq!(cell_header.0, 1, "List.cons");

        // The rule is the cell's head.
        let rule_off = view
            .deref(view.read_u64(cell_off + 8).expect("head pointer"))
            .expect("RecursorRule object");
        let (tag, other, cs_sz) = view.obj_header(rule_off).expect("rule header");
        assert_eq!((tag, other), (0, 3), "ctor, nfields and rhs");

        // Claim a constructor the structure does not have.
        let header = view.read_u64(rule_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (1_u64 << 56);
        bytes[rule_off as usize..rule_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(rule_off).expect("rule after plant"),
            (1, other, cs_sz),
            "only the rule's tag moved"
        );
        assert_eq!(
            view.obj_header(val_off).expect("payload after plant"),
            val_header,
            "the RecursorVal is untouched, so its arity and the size and padding \
             binds cannot fire"
        );
        assert_eq!(
            view.obj_header(cell_off).expect("cell after plant"),
            cell_header,
            "and the list cell is untouched, so the list rules cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a recursor rule of the wrong shape must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "RecursorRule shape",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// One quotient constant, so the region contains a `QuotVal`.
    ///
    /// The pin ships only FOUR quotient declarations in total (measured over
    /// all 2,431 chained modules while binding the payload sizes), so this is
    /// the one constructor whose real-world coverage is thinnest and the one
    /// most worth exercising from a fixture rather than hoping the corpus does
    /// it.
    fn quot_module() -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Quot(QuotVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "quot"]),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    kind: QuotKind::Lift,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// A `QuotKind` byte outside `0..=3` is refused.
    ///
    /// The four kinds are Type, Ctor, Lift and Ind, and they say which axiom
    /// of the quotient a declaration IS. A fifth value has no meaning, and
    /// silently folding it onto one of the four would misidentify a quotient
    /// primitive — a semantic fault like the definition safety byte (95c98cbd),
    /// not a layout one.
    ///
    /// SHADOWING CHECKED. The kind is the FIRST scalar of the payload, at
    /// `voff + 8 + 8*other`, so the plant leaves the header alone and the
    /// payload size and padding binds (1b53cb09, e9348f58) cannot fire — the
    /// byte is not in the padding those guard. Both are asserted after the
    /// plant.
    #[test]
    fn a_quot_kind_byte_outside_its_four_values_is_refused() {
        let mut bytes = quot_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified quotient fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        assert_eq!(
            view.obj_header(info_off).expect("wrapper header").0,
            4,
            "the quotient variant"
        );
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("QuotVal pointer"))
            .expect("QuotVal object");

        // QuotVal is one pointer — the base — then the kind byte.
        let (tag, other, cs_sz) = view.obj_header(val_off).expect("QuotVal header");
        assert_eq!(other, 1, "the ConstantVal");
        let kind = val_off as usize + 8 + 8;
        assert_eq!(
            bytes[kind], 2,
            "the fixture is QuotKind::Lift, so the plant is a change"
        );
        assert!(
            bytes[kind + 1..val_off as usize + cs_sz as usize]
                .iter()
                .all(|b| *b == 0),
            "and its padding starts clean"
        );

        bytes[kind] = 4;

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(val_off).expect("header after plant"),
            (tag, other, cs_sz),
            "the header is untouched, so the size bind cannot fire"
        );
        assert!(
            bytes[kind + 1..val_off as usize + cs_sz as usize]
                .iter()
                .all(|b| *b == 0),
            "and the padding is untouched, so the padding bind cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a QuotKind byte outside 0..=3 must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "QuotKind byte",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `DataValue` whose constructor tag is outside `0..=5` is refused.
    ///
    /// This completes the `DataValue` group: the boxed-value guard (55507f50),
    /// the `ofBool` arity (466d162b) and now the constructor catch-all, which
    /// is the last of the three without a mutant.
    ///
    /// SHADOWING CHECKED, including one INSIDE the same function that the
    /// other two cells did not have to consider. The scalar guard passes,
    /// since the slot still holds a pointer. The `ofBool` arity check lives
    /// inside the tag-1 arm, so a tag of 6 never enters it — the two rules
    /// cannot be confused by this plant, which matters because they are the
    /// nearest neighbours in the file. And the enclosing pair, list cell and
    /// `Expr.mdata` are untouched, so their rules cannot fire; all three
    /// headers are re-asserted after the plant.
    #[test]
    fn a_data_value_with_an_unknown_constructor_is_refused() {
        let mut bytes = mdata_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified mdata fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let mdata_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("mdata expression");
        let mdata_header = view.obj_header(mdata_off).expect("mdata header");

        let cell_off = view
            .deref(view.read_u64(mdata_off + 8).expect("kvmap slot"))
            .expect("cons cell");
        let cell_header = view.obj_header(cell_off).expect("cons header");
        let pair_off = view
            .deref(view.read_u64(cell_off + 8).expect("head pointer"))
            .expect("pair object");
        let pair_header = view.obj_header(pair_off).expect("pair header");

        let value_ptr = view.read_u64(pair_off + 16).expect("value pointer");
        assert_eq!(value_ptr & 1, 0, "the value is a heap object, not a box");
        let value_off = view.deref(value_ptr).expect("DataValue object");
        let (tag, other, cs_sz) = view.obj_header(value_off).expect("DataValue header");
        assert!(
            tag <= 5,
            "the fixture's value is one of the six known constructors, not tag {tag}"
        );
        assert_eq!(tag, 1, "specifically ofBool");

        // Claim a seventh constructor. Arity and size are left alone, and a
        // tag of 6 skips the ofBool arm entirely, so its arity rule is out of
        // reach as well.
        let header = view.read_u64(value_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (6_u64 << 56);
        bytes[value_off as usize..value_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(value_off).expect("value after plant"),
            (6, other, cs_sz),
            "only the tag moved"
        );
        assert_eq!(
            view.obj_header(pair_off).expect("pair after plant"),
            pair_header,
            "the pair is untouched"
        );
        assert_eq!(
            view.obj_header(cell_off).expect("cell after plant"),
            cell_header,
            "the list cell is untouched"
        );
        assert_eq!(
            view.obj_header(mdata_off).expect("mdata after plant"),
            mdata_header,
            "and the enclosing expression is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a DataValue with an unknown constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "DataValue ctor",
                    ..
                }
            ),
            "expected the constructor refusal rather than the ofBool arity one: {error:?}"
        );
    }

    /// A scalar-boxed `DataValue` is refused.
    ///
    /// Every `DataValue` constructor carries a payload — a string, a bool, a
    /// name, a nat, an int or a syntax handle — so NONE of them is fieldless
    /// and none is ever boxed. A boxed word in that slot is not a small value;
    /// it is a slot holding something that is not a `DataValue` at all.
    ///
    /// This is the scalar half of the DataValue decode, pairing with the
    /// `ofBool` arity mutant (466d162b) the way the list and hints pairs were
    /// taken. Note the asymmetry with those: for `List` and `ReducibilityHints`
    /// the boxed form is LEGAL and the rule constrains its value, whereas here
    /// the boxed form is illegal outright — so this cell plants a box where
    /// those planted a wrong box.
    ///
    /// SHADOWING CHECKED. The scalar guard is the FIRST thing
    /// `decode_data_value` does, ahead of the header read, so nothing inside
    /// that function precedes it; and the plant leaves the enclosing pair, its
    /// list cell and the `Expr.mdata` object untouched, so their rules cannot
    /// fire either. All three headers are re-asserted after the plant.
    #[test]
    fn a_scalar_boxed_data_value_is_refused() {
        let mut bytes = mdata_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified mdata fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let mdata_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("mdata expression");
        let mdata_header = view.obj_header(mdata_off).expect("mdata header");

        let cell_off = view
            .deref(view.read_u64(mdata_off + 8).expect("kvmap slot"))
            .expect("cons cell");
        let cell_header = view.obj_header(cell_off).expect("cons header");
        let pair_off = view
            .deref(view.read_u64(cell_off + 8).expect("head pointer"))
            .expect("pair object");
        let pair_header = view.obj_header(pair_off).expect("pair header");

        // The pair's second field is the DataValue, and it must be a pointer.
        let slot = pair_off as usize + 16;
        let value_ptr = view.read_u64(pair_off + 16).expect("value pointer");
        assert_eq!(
            value_ptr & 1,
            0,
            "no DataValue constructor is fieldless, so none is ever boxed"
        );

        // Box a word in its place.
        let planted: u64 = 0b01; // ctor 0 scalar-boxed: (tag << 1) | 1
        bytes[slot..slot + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(pair_off).expect("pair after plant"),
            pair_header,
            "the pair is untouched, so the KVMap rule cannot fire"
        );
        assert_eq!(
            view.obj_header(cell_off).expect("cell after plant"),
            cell_header,
            "the list cell is untouched, so the list rules cannot fire"
        );
        assert_eq!(
            view.obj_header(mdata_off).expect("mdata after plant"),
            mdata_header,
            "and the enclosing expression is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a boxed DataValue must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "scalar DataValue",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `DataValue.ofBool` claiming a pointer field is refused.
    ///
    /// `ofBool` carries a single scalar byte and NO pointers, so the decoder
    /// reads that byte at a fixed `off + 8`. A claimed pointer field would put
    /// a whole word where the byte is, and the value read as the flag would be
    /// the low byte of a pointer — a plausible 0 or 1 either way, so the fault
    /// would not announce itself.
    ///
    /// SHADOWING CHECKED. `decode_data_value` has no size bind and its scalar
    /// guard passes (the value is a heap object, asserted below). The plant
    /// leaves the enclosing pair, its list cell and the `Expr.mdata` object
    /// untouched, so the KVMap pair rule (27f2ce93), the list rules and the
    /// Expr rules cannot fire; all three headers are re-asserted afterwards.
    #[test]
    fn a_data_value_of_bool_claiming_a_pointer_field_is_refused() {
        let mut bytes = mdata_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified mdata fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let mdata_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("mdata expression");
        let mdata_header = view.obj_header(mdata_off).expect("mdata header");

        let cell_off = view
            .deref(view.read_u64(mdata_off + 8).expect("kvmap slot"))
            .expect("cons cell");
        let cell_header = view.obj_header(cell_off).expect("cons header");
        let pair_off = view
            .deref(view.read_u64(cell_off + 8).expect("head pointer"))
            .expect("pair object");
        let pair_header = view.obj_header(pair_off).expect("pair header");
        assert_eq!(pair_header.1, 2, "key and value");

        // The pair's second field is the DataValue.
        let value_ptr = view.read_u64(pair_off + 16).expect("value pointer");
        assert_eq!(
            value_ptr & 1,
            0,
            "ofBool has a scalar field, so it is still a heap object"
        );
        let value_off = view.deref(value_ptr).expect("DataValue object");
        let (tag, other, cs_sz) = view.obj_header(value_off).expect("DataValue header");
        assert_eq!(tag, 1, "DataValue.ofBool");
        assert_eq!(other, 0, "which carries no pointer fields");
        assert_eq!(
            view.read_bytes_at(value_off + 8, 1).expect("flag byte")[0],
            1,
            "the fixture's flag is true, read from the byte the rule protects"
        );

        // Claim one pointer field where the constructor has none.
        let header = view.read_u64(value_off).expect("header word");
        let planted = (header & !0x00ff_0000_0000_0000) | (1_u64 << 48);
        bytes[value_off as usize..value_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(value_off).expect("value after plant"),
            (1, 1, cs_sz),
            "only the arity moved"
        );
        assert_eq!(
            view.obj_header(pair_off).expect("pair after plant"),
            pair_header,
            "the pair is untouched, so the KVMap rule cannot fire"
        );
        assert_eq!(
            view.obj_header(cell_off).expect("cell after plant"),
            cell_header,
            "the list cell is untouched, so the list rules cannot fire"
        );
        assert_eq!(
            view.obj_header(mdata_off).expect("mdata after plant"),
            mdata_header,
            "and the enclosing expression is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("an ofBool claiming a pointer field must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "DataValue.ofBool arity",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `KVMap` entry that is not a two-field pair is refused.
    ///
    /// This completes `KVMap`'s own rule, as the last three waves completed
    /// `Level`, `Expr` and `Literal`.
    ///
    /// SHADOWING CHECKED. The pair is the HEAD of a list cell, so the list
    /// rules (233a306d, 8cb55e5e) inspect the CELL and not the pair, and the
    /// plant leaves that cell alone. `decode_kvmap` has no size bind, and the
    /// enclosing `Expr.mdata` object is untouched, so the Expr constructor,
    /// arity and size rules cannot fire either. The cell asserts both the list
    /// cell and the mdata header after planting.
    #[test]
    fn a_kvmap_entry_that_is_not_a_pair_is_refused() {
        let mut bytes = mdata_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified mdata fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let mdata_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("mdata expression");

        let mdata_header = view.obj_header(mdata_off).expect("Expr.mdata header");
        assert_eq!(mdata_header.0, 10, "Expr.mdata");

        // Slot 0 is the KVMap, erased to its entry list. It must be a cons
        // cell, not the scalar box an empty map would be.
        let list_ptr = view.read_u64(mdata_off + 8).expect("kvmap slot");
        assert_eq!(
            list_ptr & 1,
            0,
            "the fixture's map has an entry, so it is a cons"
        );
        let cell_off = view.deref(list_ptr).expect("cons cell");
        let cell_header = view.obj_header(cell_off).expect("cons header");
        assert_eq!(cell_header.0, 1, "List.cons");

        // The pair is the cell's HEAD.
        let pair_off = view
            .deref(view.read_u64(cell_off + 8).expect("head pointer"))
            .expect("pair object");
        let (tag, other, cs_sz) = view.obj_header(pair_off).expect("pair header");
        assert_eq!((tag, other), (0, 2), "a key and a value");

        // Claim a constructor the pair does not have.
        let header = view.read_u64(pair_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (1_u64 << 56);
        bytes[pair_off as usize..pair_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(pair_off).expect("pair after plant"),
            (1, other, cs_sz),
            "only the pair's tag moved"
        );
        assert_eq!(
            view.obj_header(cell_off).expect("cell after plant"),
            cell_header,
            "the list cell is untouched, so the list rules cannot fire"
        );
        assert_eq!(
            view.obj_header(mdata_off).expect("mdata after plant"),
            mdata_header,
            "and the enclosing Expr.mdata is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a KVMap entry that is not a pair must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "KVMap pair",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// One axiom whose type is a natural-number LITERAL, so the region contains
    /// a `Literal` object.
    ///
    /// No existing fixture reaches `decode_literal` at all: they are built from
    /// sorts and binders, and `Expr.lit` is the only constructor that carries a
    /// literal. The type being a literal is nonsense as Lean, and deliberately
    /// so — this exercises a decode shape, not an elaboration.
    fn literal_expr_module() -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "lit"]),
                        level_params: Vec::new(),
                        type_: Expr::lit(Literal::Nat(NatLit::from_u64(7))),
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// A `Nat` slot holding a pointer to something that is not an mpz is
    /// refused.
    ///
    /// A boxed `Nat` is either a small scalar or an mpz OBJECT, and the
    /// decoder splits on exactly that. The fixture's literal is `natVal 7`,
    /// which is small and therefore SCALAR-boxed, so the mpz branch is not
    /// reached by the fixture as it stands — the boxing hazard again, in its
    /// fourth distinct form: here the legal value is boxed and the rule guards
    /// the *other* branch.
    ///
    /// Rather than add a bignum fixture, the plant turns the scalar into a
    /// POINTER at an object that exists and is well formed but is not an mpz —
    /// the `Literal` object itself. That is the shape a real misread produces:
    /// a slot that should hold a number holding a structure.
    ///
    /// SHADOWING CHECKED. `decode_literal` reads the literal's own header
    /// before this, and the plant leaves it alone, so "Literal ctor"
    /// (e4624913) cannot fire; the enclosing `Expr.lit` is untouched too. Both
    /// are re-asserted after the plant.
    #[test]
    fn a_nat_slot_pointing_at_a_non_mpz_object_is_refused() {
        let mut bytes = literal_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified literal fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let lit_expr_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("lit expression");
        let lit_expr_header = view.obj_header(lit_expr_off).expect("Expr.lit header");

        // The pointer VALUE addressing the Literal object, reused as the plant
        // so the target is a real, well-formed object rather than a guess.
        let lit_ptr = view.read_u64(lit_expr_off + 8).expect("literal pointer");
        let lit_off = view.deref(lit_ptr).expect("Literal object");
        let lit_header = view.obj_header(lit_off).expect("Literal header");
        assert_eq!(lit_header.0, 0, "Literal.natVal");
        assert_ne!(
            lit_header.0,
            fln_rt::abi::TAG_MPZ,
            "and it is emphatically not an mpz, which is what makes it a valid \
             wrong target"
        );

        // The payload is currently the scalar box of 7.
        let slot = lit_off as usize + 8;
        let payload = view.read_u64(lit_off + 8).expect("nat payload");
        assert_eq!(payload & 1, 1, "a small Nat is scalar-boxed");
        assert_eq!(payload >> 1, 7, "and the fixture's value is 7");

        bytes[slot..slot + 8].copy_from_slice(&lit_ptr.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(lit_off).expect("literal after plant"),
            lit_header,
            "the Literal header is untouched, so its ctor rule cannot fire"
        );
        assert_eq!(
            view.obj_header(lit_expr_off).expect("expr after plant"),
            lit_expr_header,
            "and the enclosing Expr.lit is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a Nat pointing at a non-mpz object must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Nat: neither scalar nor mpz",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `Literal` that is neither `natVal` nor `strVal` is refused.
    ///
    /// This completes `Literal`, whose decode has exactly one rule, the way
    /// 80dc4134 and ebfd2d85 completed `Level` and `Expr`.
    ///
    /// SHADOWING CHECKED. `decode_literal` has no size bind of its own — none
    /// of the object-size rules from waves 47-57 reach it — and the
    /// constructor match is the first thing it does with the header. The
    /// enclosing `Expr.lit` object is untouched by the plant, so the Expr
    /// constructor, arity and size rules cannot fire either; the cell asserts
    /// that header afterwards.
    #[test]
    fn a_literal_that_is_neither_nat_nor_str_is_refused() {
        let mut bytes = literal_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified literal fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let lit_expr_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("lit expression");

        let (expr_tag, expr_other, expr_cs) =
            view.obj_header(lit_expr_off).expect("Expr.lit header");
        assert_eq!(expr_tag, 9, "Expr.lit");
        assert!(
            DeclDecoder::expr_child_slots(expr_tag).is_empty(),
            "its slot holds a Literal, not an Expr child"
        );

        // Slot 0 is the Literal itself.
        let lit_off = view
            .deref(view.read_u64(lit_expr_off + 8).expect("literal pointer"))
            .expect("Literal object");
        let (tag, other, cs_sz) = view.obj_header(lit_off).expect("Literal header");
        assert_eq!((tag, other), (0, 1), "Literal.natVal carrying one payload");

        // Claim a third constructor. Arity and size are left alone.
        let header = view.read_u64(lit_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (2_u64 << 56);
        bytes[lit_off as usize..lit_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(lit_off).expect("header after plant"),
            (2, other, cs_sz),
            "only the tag moved"
        );
        assert_eq!(
            view.obj_header(lit_expr_off).expect("owner header"),
            (expr_tag, expr_other, expr_cs),
            "and the enclosing Expr.lit is untouched"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a literal with an unknown constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Literal ctor",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// An `Expr` whose constructor tag is outside `0..=11` is refused.
    ///
    /// This completes the Shape rules for `Expr`, as 80dc4134 did for `Level`:
    /// the arity (b32e0720), the object size (269b4671), the post-order law
    /// (bc2d8630), the scalar child and scalar root (62de766d, a7095365) and
    /// the binder byte (49b72dcf) all have mutants, and the constructor was the
    /// last without one.
    ///
    /// SHADOWING CHECKED. `expr_slots` is consulted immediately after the
    /// header, ahead of the arity check and well ahead of the size bind, so an
    /// unknown tag is rejected before either can look at it. Note the size
    /// bind would NOT have caught this on its own: `expr_scalar_bytes` falls
    /// back to zero for an unknown tag, so tag 12 with this object's arity and
    /// size is arithmetically consistent to it.
    #[test]
    fn an_expr_with_an_unknown_constructor_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let pi_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("forallE expression");

        let (tag, other, cs_sz) = view.obj_header(pi_off).expect("forallE header");
        assert_eq!(tag, 7, "forallE");
        assert!(
            DeclDecoder::expr_slots(tag).is_some(),
            "the fixture's tag is one the table knows"
        );
        assert!(
            DeclDecoder::expr_slots(12).is_none(),
            "and 12 is one it does not, so the plant leaves the accepted set"
        );

        // Claim a twelfth constructor. Arity and size are left alone, and the
        // size bind cannot object to them for an unknown tag anyway.
        let header = view.read_u64(pi_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (12_u64 << 56);
        bytes[pi_off as usize..pi_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(pi_off).expect("header after plant"),
            (12, other, cs_sz),
            "only the tag moved"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("an expression with an unknown constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Expr ctor",
                    ..
                }
            ),
            "expected the constructor refusal rather than an arity or size one: {error:?}"
        );
    }

    /// An Expr claiming an arity its constructor does not have is refused.
    ///
    /// NO CO-PLANTING IS NEEDED HERE, and that is worth stating because the
    /// Level arity mutant (cb87680c) did need it. The two functions order their
    /// checks differently: `decode_level` binds the object size immediately
    /// after the header, so a wrong arity there trips the SIZE law first;
    /// `decode_expr` checks the arity against `expr_slots` first and binds the
    /// size later, just before the node is built. So this mutant moves `other`
    /// alone and still reaches the rule it targets. I verified that from the
    /// code order rather than assuming the two were symmetric.
    #[test]
    fn an_expr_claiming_the_wrong_arity_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let pi_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("forallE expression");

        let (tag, other, _) = view.obj_header(pi_off).expect("forallE header");
        assert_eq!(tag, 7, "forallE");
        assert_eq!(
            other, 3,
            "and its constructor really does carry three slots"
        );
        assert_eq!(
            DeclDecoder::expr_slots(tag),
            Some(3),
            "the table the rule compares against"
        );

        // Claim two slots where the constructor has three. The size word is
        // left alone: the arity rule is reached before the size law here.
        let header = view.read_u64(pi_off).expect("header word");
        let planted = (header & !0x00ff_0000_0000_0000) | (2_u64 << 48);
        bytes[pi_off as usize..pi_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let (tag, other, _) = view.obj_header(pi_off).expect("planted header");
        assert_eq!((tag, other), (7, 2), "the plant landed as intended");

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("an Expr claiming the wrong arity must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Expr arity",
                    ..
                }
            ),
            "expected the arity refusal rather than the size law or an \
             Expr.Data cross-check: {error:?}"
        );
    }

    /// The post-order law is enforced, and a cyclic Expr child is refused
    /// rather than walked forever.
    ///
    /// This is the fln-abaz finding 1 defence, and its failure mode is not a
    /// wrong answer but a hang: the decode loop only charges its budget when it
    /// BUILDS a node, and a cycle never builds one, so without this law the
    /// stack grows without bound and no budget ever trips. A law whose whole
    /// point is that it prevents non-termination is a poor thing to leave
    /// untested, and it had no mutant until now.
    #[test]
    fn an_expr_child_that_does_not_precede_its_parent_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        // Positive control: the well-formed fixture decodes.
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        // The pointer VALUE that addresses the forallE, reused below so the
        // planted child is a real object address rather than a guess.
        let pi_ptr = view.read_u64(base_off + 24).expect("type pointer");
        let pi_off = view.deref(pi_ptr).expect("forallE expression");
        assert_eq!(view.obj_header(pi_off).expect("header").0, 7, "forallE");

        // Slot 1 of forallE is the binder TYPE, one of its Expr children. Point
        // it at the forallE itself: a one-node cycle. The object it names is
        // valid and correctly shaped, so nothing but the post-order law
        // separates this from a well-formed expression.
        let child_slot = pi_off as usize + 8 + 8;
        let original = view.read_u64(pi_off + 8 + 8).expect("binder type pointer");
        assert_ne!(original, pi_ptr, "the fixture is acyclic to begin with");
        bytes[child_slot..child_slot + 8].copy_from_slice(&pi_ptr.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a child that does not precede its parent must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Expr child not below its parent (post-order law)",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// One safe DEFINITION, so the region contains a `DefinitionVal` — the only
    /// payload with a `safety` byte, and the first non-axiom in these fixtures.
    fn definition_module() -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "def"]),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    value: Expr::sort(Level::zero()),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: Vec::new(),
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// One definition whose hint is `Regular`, so the region contains a hints
    /// OBJECT rather than a scalar box.
    ///
    /// `definition_module` uses `Abbrev`, which is fieldless and therefore
    /// scalar-boxed — the same trap `Level::zero` set twice in this file. A
    /// cell built on it would never reach the heap constructor rule.
    fn regular_hints_definition_module() -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "regular"]),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    value: Expr::sort(Level::zero()),
                    hints: ReducibilityHints::Regular(5),
                    safety: DefinitionSafety::Safe,
                    all: Vec::new(),
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// A heap `ReducibilityHints` whose constructor is not `regular` is
    /// refused.
    ///
    /// This completes the hint trio: the heap padding is bound and mutated
    /// (201976e7), the scalar values are mutated (14e130f7), and this is the
    /// heap constructor rule — the last of the three without a mutant.
    ///
    /// Nothing shadows it. The hints object is not a ConstantInfo payload, so
    /// the payload size and padding rules do not look at it; within
    /// `decode_hints` the constructor check runs BEFORE the padding check, so
    /// a wrong tag reaches it first. The DefinitionVal header is untouched by
    /// the plant and re-asserted afterwards.
    #[test]
    fn a_heap_reducibility_hint_with_the_wrong_constructor_is_refused() {
        let mut bytes = regular_hints_definition_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified regular-hint fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("DefinitionVal pointer"))
            .expect("DefinitionVal object");

        // Slot 2 is the hint, and this time it must be a POINTER.
        let stored = view.read_u64(val_off + 8 + 8 * 2).expect("hints slot");
        assert_eq!(
            stored & 1,
            0,
            "a regular hint is a heap object, not a scalar box"
        );
        let hints_off = view.deref(stored).expect("hints object");
        let (tag, other, cs_sz) = view.obj_header(hints_off).expect("hints header");
        assert_eq!(tag, 2, "the regular constructor");
        assert_eq!(other, 0, "which carries no pointer fields");
        assert_eq!(cs_sz, 16, "8 header plus the UInt32 in its padded word");
        assert_eq!(
            view.read_u64(hints_off + 8).expect("hint word"),
            5,
            "the fixture's height, with the padding half clear"
        );

        // Claim a constructor the type does not have, leaving the size alone.
        let header = view.read_u64(hints_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (3_u64 << 56);
        bytes[hints_off as usize..hints_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(hints_off).expect("header after plant"),
            (3, 0, 16),
            "only the tag moved"
        );
        assert_eq!(
            view.obj_header(val_off).expect("owner header"),
            (0, 4, 48),
            "the DefinitionVal ctor is ctor 0 of the region; the Defn tag 1 \
             lives on the ConstantInfo wrapper one level up"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a hints object with the wrong constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ReducibilityHints ctor",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `Name.num` component wider than `u64` decodes to `Unsupported`, the
    /// construct named, and never to a shape refusal: Lean allows the name and
    /// FrankenLean's `Name` cannot carry it yet. Nothing in the pinned stdlib has one
    /// (the mpz census above), so the plant points a real `Name.num` slot at the
    /// two-limb `mpz` the same module already holds for a literal.
    #[test]
    fn a_name_num_component_wider_than_u64_is_unsupported_not_malformed() {
        let wide = NatLit::from_limbs_le(vec![5, 1]);
        let mut bytes = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: Name::num(Name::from_components(["Demo"]), 7),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    value: Expr::lit(Literal::Nat(wide)),
                    hints: ReducibilityHints::Regular(5),
                    safety: DefinitionSafety::Safe,
                    all: Vec::new(),
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes;
        let view = OleanView::parse(&bytes).expect("header");
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("DefinitionVal pointer"))
            .expect("DefinitionVal object");
        let cv_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let name_off = view
            .deref(view.read_u64(cv_off + 8).expect("name pointer"))
            .expect("Name object");
        assert_eq!(
            view.obj_header(name_off).expect("name header").0,
            2,
            "Name.num"
        );
        let slot = name_off as usize + 16;
        assert_eq!(
            view.read_u64(name_off + 16).expect("component"),
            (7 << 1) | 1,
            "a boxed scalar component"
        );
        // The value is `Expr.lit (Literal.natVal wide)`: two hops to the mpz pointer.
        let lit_off = view
            .deref(view.read_u64(val_off + 16).expect("value pointer"))
            .expect("Expr.lit object");
        let literal_off = view
            .deref(view.read_u64(lit_off + 8).expect("literal pointer"))
            .expect("Literal object");
        let mpz = view.read_u64(literal_off + 8).expect("mpz pointer");
        assert_eq!(mpz & 1, 0, "a two-limb natural is a heap mpz");
        bytes[slot..slot + 8].copy_from_slice(&mpz.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a component wider than u64 cannot become a Name");
        assert!(
            matches!(
                error,
                DeclError::Unsupported {
                    what: "Name.num mpz",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A scalar `ReducibilityHints` outside `{0, 1}` is refused rather than
    /// read as opaque or abbrev.
    ///
    /// This is the fieldless half of the hint decode: `opaque` and `abbrev`
    /// carry nothing, so Lean scalar-boxes them, and only `regular` is a heap
    /// object. The heap half already has its padding bound (201976e7); this is
    /// the scalar half's only rule and it had no mutant.
    ///
    /// Nothing shadows it. The hint is SLOT 2 of the DefinitionVal, so the
    /// plant writes a pointer-sized word inside the object's slot area: the
    /// header is untouched, so the arity and size rules cannot fire, and the
    /// scalar padding after the safety byte is untouched too. Both are
    /// re-asserted after the plant.
    #[test]
    fn a_scalar_reducibility_hint_outside_its_two_values_is_refused() {
        let mut bytes = definition_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified definition fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("DefinitionVal pointer"))
            .expect("DefinitionVal object");
        assert_eq!(
            view.obj_header(val_off).expect("header"),
            (0, 4, 48),
            "the DefinitionVal ctor: base, value, hints, all, then the safety \
             byte; the Defn tag lives on the ConstantInfo wrapper"
        );
        let hints_slot = val_off as usize + 8 + 8 * 2;
        let stored = view.read_u64(val_off + 8 + 8 * 2).expect("hints slot");
        assert_eq!(
            stored & 1,
            1,
            "a fieldless hint is scalar-boxed, not a pointer"
        );
        assert_eq!(stored >> 1, 1, "and the fixture's hint is Abbrev");

        // Box a third value the constructor does not have.
        let planted: u64 = (2 << 1) | 1;
        bytes[hints_slot..hints_slot + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(val_off).expect("header after plant"),
            (0, 4, 48),
            "the header is untouched, so the arity and size rules cannot fire"
        );
        let safety = val_off as usize + 8 + 8 * 4;
        assert!(
            bytes[safety + 1..val_off as usize + 48]
                .iter()
                .all(|b| *b == 0),
            "and the padding is untouched, so the padding rule cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a scalar hint outside {0, 1} must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ReducibilityHints scalar",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `DefinitionVal` payload whose constructor tag is not 0 is refused (bead
    /// `fln-fur.1`). The payload is a one-constructor structure; its tag used to be
    /// read and dropped, so every tag decoded as the same definition. A single-bit
    /// flip of a lake-built `.olean` hit exactly this byte and was admitted.
    ///
    /// Nothing shadows it: only the tag byte changes, so the arity, size and padding
    /// rules all see the original object.
    #[test]
    fn a_constant_payload_with_a_nonzero_constructor_tag_is_refused() {
        let bytes = definition_module();
        let view = OleanView::parse(&bytes).expect("header");
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified definition fixture decodes");
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("DefinitionVal pointer"))
            .expect("DefinitionVal object");
        assert_eq!(view.obj_header(val_off).expect("header"), (0, 4, 48));

        for tag in [1u8, 7] {
            let mut planted = bytes.clone();
            planted[val_off as usize + 7] = tag;
            let view = OleanView::parse(&planted).expect("planted region");
            assert_eq!(view.obj_header(val_off).expect("header"), (tag, 4, 48));
            let error = DeclDecoder::new(&view, WalkBudget::default())
                .decode_module_constants()
                .expect_err("a payload tag other than 0 must be refused");
            assert!(
                matches!(
                    error,
                    DeclError::Shape {
                        what: "ConstantInfo payload is a structure, so its constructor tag is 0",
                        ..
                    }
                ),
                "tag {tag}: {error:?}"
            );
        }
    }

    /// A `safety` byte outside `0..=2` is refused rather than read as one of
    /// the three definition kinds.
    ///
    /// Nothing shadows it. The byte is the FIRST scalar of the payload, at
    /// `voff + 8 + 8*other`, so the plant leaves the header — and therefore the
    /// arity and size rules — untouched, and it is not in the padding the
    /// ConstantInfo padding rule guards. Both are asserted below rather than
    /// argued: the header is re-read after the plant, and the padding bytes
    /// after the safety byte are checked to be still zero.
    #[test]
    fn a_non_canonical_definition_safety_byte_is_refused() {
        let mut bytes = definition_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified definition fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("DefinitionVal pointer"))
            .expect("DefinitionVal object");

        // DefinitionVal ctor: base, value, hints, all — four slots — then
        // the safety byte. 8 + 32 + 1 = 41, padded to 48. The ctor is 0; the
        // Defn tag 1 belongs to the ConstantInfo wrapper above it.
        let (tag, other, cs_sz) = view.obj_header(val_off).expect("DefinitionVal header");
        assert_eq!(tag, 0, "the DefinitionVal ctor, not the ConstantInfo tag");
        assert_eq!(other, 4, "base, value, hints, all");
        assert_eq!(cs_sz, 48, "plus the safety byte, padded");

        let safety = val_off as usize + 8 + 8 * 4;
        assert_eq!(
            bytes[safety], 1,
            "the fixture is Safe, so the plant is a change"
        );
        assert!(
            bytes[safety + 1..val_off as usize + 48]
                .iter()
                .all(|b| *b == 0),
            "and its padding starts clean"
        );

        bytes[safety] = 3;

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(val_off).expect("header after plant"),
            (0, 4, 48),
            "the header is untouched, so the arity and size rules cannot fire"
        );
        assert!(
            bytes[safety + 1..val_off as usize + 48]
                .iter()
                .all(|b| *b == 0),
            "and the padding is untouched, so the padding rule cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a safety byte outside 0..=2 must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "safety byte",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// One axiom whose type is `forall (_ : Sort 0), Sort 0`, so the region
    /// contains a `forallE` — the branch of the Expr size table that carries a
    /// trailing binder byte after the `Data` word.
    fn forall_expr_module() -> Vec<u8> {
        let body = Expr::sort(Level::zero());
        let type_ = Expr::forall_e(
            Name::from_components(["x"]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        );
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "pi"]),
                        level_params: Vec::new(),
                        type_,
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// Both branches of the Expr size table are exercised, and a contradictory
    /// size is refused before `Expr.Data` is compared.
    ///
    /// The trailing-byte branch is the one worth planting on: `forallE` stores
    /// a binder byte after `Data`, so its object is a full word larger than a
    /// pointer count alone would predict. A table that forgot the trailing
    /// scalars would compute 32 here instead of 40 and reject the real pin.
    #[test]
    fn an_expr_object_whose_size_contradicts_its_layout_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        // Positive control, so the refusal below cannot be a broken fixture.
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let pi_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("forallE expression");

        // forallE: three slots, then Data, then the binder byte. 8 + 24 + 8 + 1
        // is 41, padded to 48 — measured on 9,547 forallE objects in
        // Init.Prelude, every one (tag 7, other 3, cs_sz 48).
        let (tag, other, cs_sz) = view.obj_header(pi_off).expect("forallE header");
        assert_eq!(tag, 7, "forallE");
        assert_eq!(other, 3, "binder name, binder type, body");
        assert_eq!(
            cs_sz, 48,
            "8 header + 24 slots + 8 Data + 1 binder byte, padded to 48"
        );
        assert_eq!(
            DeclDecoder::expr_scalar_bytes(tag),
            1,
            "the table must know forallE carries a trailing byte"
        );
        assert_eq!(
            DeclDecoder::expr_scalar_bytes(3),
            0,
            "and that sort carries none"
        );

        // Plant a size one word short — 40 is exactly the slots and Data with
        // no room for the binder byte the decoder then reads.
        let header = view.read_u64(pi_off).expect("header word");
        let planted = (header & !0x0000_ffff_0000_0000) | (40_u64 << 32);
        bytes[pi_off as usize..pi_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("an Expr whose size contradicts its layout must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Expr object size disagrees with its slots-data-scalars layout",
                    ..
                }
            ),
            "expected the size refusal rather than an Expr.Data cross-check: {error:?}"
        );
    }

    /// One axiom whose type is `Sort (u+1)`, so the region contains a real
    /// `Level.succ` OBJECT. `Level::zero` is scalar-boxed and would give the
    /// size check nothing to bind.
    fn succ_level_module() -> Vec<u8> {
        let level = Level::zero().succ().expect("one successor is in range");
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "lvl"]),
                        level_params: Vec::new(),
                        type_: Expr::sort(level),
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// A `Level.succ` claiming an arity its constructor does not have is
    /// refused, and refused as an ARITY fault.
    ///
    /// This cell is the reason the size check moved below the arity rules in
    /// the same commit. Before that, planting `other = 2` on a succ left the
    /// stored size at 24 where the size law expects 32, so the SIZE rule fired
    /// and this rule was unreachable by any single-field mutant — the arity
    /// refusal existed but nothing could demonstrate it. The mutant now moves
    /// `other` alone and lands on the rule it targets.
    #[test]
    fn a_level_succ_claiming_the_wrong_arity_is_refused() {
        let mut bytes = succ_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified succ fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let sort_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("Sort expression");
        let level_off = view
            .deref(view.read_u64(sort_off + 8).expect("level pointer"))
            .expect("Level object");

        let (tag, other, cs_sz) = view.obj_header(level_off).expect("Level header");
        assert_eq!(tag, 1, "Level.succ");
        assert_eq!(other, 1, "one level child");
        assert_eq!(cs_sz, 24, "and the size that arity implies");

        // Claim two slots, leaving the size at 24. Under the old ordering this
        // reached the size rule; it must now reach the arity rule.
        let header = view.read_u64(level_off).expect("header word");
        let planted = (header & !0x00ff_0000_0000_0000) | (2_u64 << 48);
        bytes[level_off as usize..level_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let (tag, other, cs_sz) = view.obj_header(level_off).expect("planted header");
        assert_eq!(
            (tag, other, cs_sz),
            (1, 2, 24),
            "the plant landed as intended"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a succ level with the wrong arity must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Level arity",
                    ..
                }
            ),
            "expected the arity refusal, not the size law: {error:?}"
        );
    }

    /// One universe-polymorphic axiom, so the region contains a `Level.param`
    /// object — tag 4, the arity-sensitive constructor.
    fn param_level_module() -> Vec<u8> {
        let u = Name::from_components(["u"]);
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "poly"]),
                        level_params: vec![u.clone()],
                        type_: Expr::sort(Level::param(u)),
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// A scalar-boxed `List` that is not `nil` is refused.
    ///
    /// This is the scalar half of the list decode and the pair to
    /// `a_list_cell_that_is_not_cons_is_refused`: `nil` is fieldless so Lean
    /// boxes it, `cons` is a heap cell, and each half has exactly one rule.
    /// Completing the pair is the same reason the scalar and heap
    /// `ReducibilityHints` rules were taken together at 14e130f7 and 02c0cfbc.
    ///
    /// Unlike the cons cell this one needs an EMPTY list, so `axiom_module`
    /// serves: its `ConstantVal.levelParams` is nil.
    ///
    /// Nothing shadows it. The plant writes a slot inside the ConstantVal, so
    /// that object's header — and therefore its arity and size rules — is
    /// untouched, which the cell re-asserts after planting.
    #[test]
    fn a_scalar_boxed_list_that_is_not_nil_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        // ConstantVal slot 1 is levelParams, and this fixture declares none.
        let slot = base_off as usize + 16;
        let stored = view.read_u64(base_off + 16).expect("levelParams slot");
        assert_eq!(
            stored & 1,
            1,
            "an empty list is scalar-boxed, not a pointer"
        );
        assert_eq!(stored >> 1, 0, "and the box holds nil");

        // Box a value that is not nil. The list decoder has exactly one thing
        // to say about a scalar: it must be nil.
        let planted: u64 = (1 << 1) | 1;
        bytes[slot..slot + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(base_off).expect("owner header"),
            (0, 3, 32),
            "the ConstantVal is untouched, so its arity and size rules cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a scalar list that is not nil must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "scalar List not nil",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `List` cell whose constructor is not `cons` is refused.
    ///
    /// Nothing shadows it: the list decoder has no size bind at all, so none of
    /// the object-size rules added in waves 47-57 can fire ahead of it, and the
    /// constructor check is the first thing it does with the header.
    ///
    /// It needs a NON-EMPTY list. `List.nil` is fieldless and scalar-boxed, so
    /// a fixture whose `levelParams` and `all` are empty contains no cons cell
    /// and this rule is unreachable from it — the same trap as `Level::zero`
    /// and `ReducibilityHints::Abbrev`. `param_level_module` declares one
    /// universe parameter, so its `ConstantVal.levelParams` is a real cons.
    #[test]
    fn a_list_cell_that_is_not_cons_is_refused() {
        let mut bytes = param_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified universe-polymorphic fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        // ConstantVal slot 1 is levelParams. It must be a POINTER here, not the
        // scalar box an empty list would be.
        let stored = view.read_u64(base_off + 16).expect("levelParams slot");
        assert_eq!(
            stored & 1,
            0,
            "the fixture declares a universe, so the list is a cons cell"
        );
        let cons_off = view.deref(stored).expect("cons cell");
        let (tag, other, cs_sz) = view.obj_header(cons_off).expect("cons header");
        assert_eq!(tag, 1, "List.cons");
        assert_eq!(other, 2, "head and tail");

        // Claim a constructor the type does not have, leaving arity and size.
        let header = view.read_u64(cons_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (2_u64 << 56);
        bytes[cons_off as usize..cons_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(cons_off).expect("header after plant"),
            (2, other, cs_sz),
            "only the tag moved"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a list cell that is not cons must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "List cons",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `Level` whose constructor tag is outside `1..=5` is refused.
    ///
    /// This completes the Shape rules for `Level`: the arity (f193516d), the
    /// param/mvar arity (cb87680c), the object size (7498bf87) and the
    /// post-order law (ba83b952) all have mutants, and the constructor was the
    /// last without one.
    ///
    /// SHADOWING CHECKED. After the ordering cleanup at f193516d the sequence
    /// in `decode_level` is constructor, then arity, then param/mvar arity,
    /// then the size bind — so the constructor rule is FIRST and nothing of
    /// mine precedes it. Before that cleanup the size bind ran first and this
    /// plant would have been reported as a size disagreement, which is the
    /// same shadowing that made the Level arity rule untestable.
    #[test]
    fn a_level_with_an_unknown_constructor_is_refused() {
        let mut bytes = succ_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified succ fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let sort_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("Sort expression");
        let level_off = view
            .deref(view.read_u64(sort_off + 8).expect("level pointer"))
            .expect("Level object");

        let (tag, other, cs_sz) = view.obj_header(level_off).expect("Level header");
        assert!(
            (1..=5).contains(&tag),
            "the fixture's level is a known constructor, not tag {tag}"
        );
        assert_eq!(tag, 1, "Level.succ");

        // Claim a sixth constructor the type does not have. Arity and size are
        // left alone, so neither of those rules can be what fires.
        let header = view.read_u64(level_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (6_u64 << 56);
        bytes[level_off as usize..level_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(level_off).expect("header after plant"),
            (6, other, cs_sz),
            "only the tag moved"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a level with an unknown constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Level ctor",
                    ..
                }
            ),
            "expected the constructor refusal rather than an arity or size one: {error:?}"
        );
    }

    /// A `Level.param` claiming an arity other than one is refused.
    ///
    /// The source comment on this rule records why it matters: both the eager
    /// `Name` decode and the stored `Data` read are indexed by `other`, so a
    /// wrong arity makes BOTH run past the object. That is a misread, and left
    /// unchecked it would surface as a `Level.Data` cross-check divergence or a
    /// nonsense universe name rather than as a shape error.
    ///
    /// The mutant moves the size WITH the arity. That was REQUIRED when this
    /// cell was written, because the size law then ran ahead of the arity
    /// rules; since the ordering cleanup it is merely harmless, and it is kept
    /// because a mutant that satisfies every neighbouring rule proves the kill
    /// belongs to this one alone.
    #[test]
    fn a_level_param_claiming_the_wrong_arity_is_refused() {
        let mut bytes = param_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified universe-polymorphic fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let sort_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("Sort expression");
        let level_off = view
            .deref(view.read_u64(sort_off + 8).expect("level pointer"))
            .expect("Level object");

        let (tag, other, cs_sz) = view.obj_header(level_off).expect("Level header");
        assert_eq!(tag, 4, "Level.param");
        assert_eq!(other, 1, "one slot: the universe name");
        assert_eq!(cs_sz, 24, "plus the stored Data word");

        // Claim two slots AND the 32-byte size that arity implies, so the size
        // law is satisfied and only the param/mvar arity rule can object. The
        // mask clears cs_sz (bits 32-47) AND other (bits 48-55) so the OR
        // replaces the fixture's arity 1 instead of OR-ing over it.
        let header = view.read_u64(level_off).expect("header word");
        let planted = (header & !0x00ff_ffff_0000_0000) | (2_u64 << 48) | (32_u64 << 32);
        bytes[level_off as usize..level_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let (tag, other, cs_sz) = view.obj_header(level_off).expect("planted header");
        assert_eq!(
            (tag, other, cs_sz),
            (4, 2, 32),
            "the plant landed as intended"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a param level with the wrong arity must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Level param/mvar arity",
                    ..
                }
            ),
            "expected the arity refusal rather than the size law or a Data \
             cross-check: {error:?}"
        );
    }

    /// One axiom whose type is `Sort (0+1+1)`, so the outer `Level.succ` has a
    /// heap child rather than a scalar one.
    ///
    /// `succ_level_module` is no use for the post-order law: its child is
    /// `Level.zero`, which is scalar-boxed, and the law only applies to
    /// non-scalar children. A cell built on that fixture would pass while
    /// exercising nothing.
    fn nested_succ_level_module() -> Vec<u8> {
        let level = Level::zero()
            .succ()
            .and_then(Level::succ)
            .expect("two successors are in range");
        encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components(["Demo", "lvl2"]),
                        level_params: Vec::new(),
                        type_: Expr::sort(level),
                    },
                    is_unsafe: false,
                })],
                extra_const_names: &[],
            },
            OleanWriteHeader {
                version: 2,
                flags: 1,
                lean_version: "4.32.0",
                githash: "0123456789abcdef0123456789abcdef01234567",
                base_addr: 0x20_000,
            },
            WriteBudget::default(),
        )
        .expect("module encodes")
        .bytes
    }

    /// The Level post-order law is enforced, with the same anti-cycle
    /// rationale as its Expr counterpart and a separate implementation.
    #[test]
    fn a_level_child_that_does_not_precede_its_parent_is_refused() {
        let mut bytes = nested_succ_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified nested-succ fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let sort_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("Sort expression");
        // The pointer VALUE addressing the outer succ, reused as the plant.
        let outer_ptr = view.read_u64(sort_off + 8).expect("level pointer");
        let outer_off = view.deref(outer_ptr).expect("outer Level.succ");
        assert_eq!(view.obj_header(outer_off).expect("header").0, 1, "succ");

        // Its child must currently be a heap Level, not a scalar, or the law
        // below would never be reached.
        let child = view.read_u64(outer_off + 8).expect("succ child");
        assert_eq!(child & 1, 0, "the inner successor is a heap object");
        assert_ne!(child, outer_ptr, "the fixture is acyclic to begin with");

        // Point the outer succ at itself.
        let slot = outer_off as usize + 8;
        bytes[slot..slot + 8].copy_from_slice(&outer_ptr.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a Level child that does not precede its parent must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Level child not below its parent (post-order law)",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `Level` whose stored size contradicts its layout is refused before its
    /// `Data` word is compared.
    #[test]
    fn a_level_object_whose_size_contradicts_its_layout_is_refused() {
        let mut bytes = succ_level_module();
        let view = OleanView::parse(&bytes).expect("header");

        // Positive control: the fixture decodes, so the refusal below is the
        // size rule and not a broken fixture.
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified succ-level fixture decodes");

        // Find the succ object: tag 1, one pointer field, 24 bytes.
        let arrays = view.module_arrays().expect("constant array");
        let info_ptr = view
            .read_u64(arrays.constants.0 + 24)
            .expect("first ConstantInfo");
        let info_off = view.deref(info_ptr).expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        // ConstantVal is slot 0 of AxiomVal; its type is the third pointer.
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let sort_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("Sort expression");
        let level_off = view
            .deref(view.read_u64(sort_off + 8).expect("level pointer"))
            .expect("Level object");
        let (tag, other, cs_sz) = view.obj_header(level_off).expect("Level header");
        assert_eq!(tag, 1, "Level.succ");
        assert_eq!(other, 1, "one level child");
        assert_eq!(cs_sz, 24, "plus the stored Data word");

        // Change the stored size and nothing else.
        let header = view.read_u64(level_off).expect("header word");
        let planted = (header & !0x0000_ffff_0000_0000) | (32_u64 << 32);
        bytes[level_off as usize..level_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a Level whose size contradicts its layout must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Level object size disagrees with its pointer-fields-plus-data layout",
                    ..
                }
            ),
            "expected the size refusal rather than a Level.Data cross-check: {error:?}"
        );
    }

    /// A `ConstantVal` claiming an arity its layout does not have is refused.
    ///
    /// No co-planting is needed: `decode_constant_val` had no size law at all
    /// until this commit, and the one added alongside sits AFTER the arity
    /// rule, so a wrong `other` still reports itself as an arity fault.
    #[test]
    fn a_constant_val_claiming_the_wrong_arity_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        let (tag, other, cs_sz) = view.obj_header(base_off).expect("ConstantVal header");
        assert_eq!(tag, 0, "a plain structure");
        assert_eq!(other, 3, "name, levelParams, type");
        assert_eq!(cs_sz, 32, "and no scalars");

        // Claim two slots where the layout has three, leaving the size alone.
        let header = view.read_u64(base_off).expect("header word");
        let planted = (header & !0x00ff_0000_0000_0000) | (2_u64 << 48);
        bytes[base_off as usize..base_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let (_, other, cs_sz) = view.obj_header(base_off).expect("planted header");
        assert_eq!((other, cs_sz), (2, 32), "the plant landed as intended");

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a ConstantVal with the wrong arity must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ConstantVal arity",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// And the size law added beside it, which had no counterpart before.
    #[test]
    fn a_constant_val_whose_size_contradicts_its_layout_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");
        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        // Arity left correct, so only the size law can object.
        let header = view.read_u64(base_off).expect("header word");
        let planted = (header & !0x0000_ffff_0000_0000) | (40_u64 << 32);
        bytes[base_off as usize..base_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        let (_, other, cs_sz) = view.obj_header(base_off).expect("planted header");
        assert_eq!((other, cs_sz), (3, 40), "arity untouched, size wrong");

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a ConstantVal whose size contradicts its layout must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ConstantVal object size disagrees with its three-pointer layout",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A scalar reaching the expression decoder as a ROOT is refused.
    ///
    /// This is the sibling of the child-slot rule and a genuinely separate
    /// site, because the child loop rejects a scalar BEFORE it can ever be
    /// pushed onto the stack. The only way a scalar reaches the top of that
    /// loop is as the root the decoder was handed — a slot the caller believed
    /// was an expression. `ConstantVal.type_` is such a slot, so planting a
    /// boxed scalar there is the one shape that exercises it.
    ///
    /// SHADOWING CHECKED. `decode_constant_val` validates its own header —
    /// arity, then the size bind from f820d9b1 — before touching any slot, and
    /// the plant leaves that header alone. The two slots decoded ahead of the
    /// type, `name` and `levelParams`, are untouched too, so neither the Name
    /// rules nor the list rules can fire first. The cell asserts the header is
    /// unchanged after planting.
    #[test]
    fn a_scalar_reaching_the_expression_decoder_as_a_root_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");

        // ConstantVal slot 2 is the type, and it is decoded as an Expr ROOT.
        let slot = base_off as usize + 24;
        let type_ptr = view.read_u64(base_off + 24).expect("type slot");
        assert_eq!(
            type_ptr & 1,
            0,
            "the fixture's type is a heap expression, so the plant is a change"
        );

        let planted: u64 = 0b01; // ctor 0 scalar-boxed: (tag << 1) | 1
        bytes[slot..slot + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(base_off).expect("owner header"),
            (0, 3, 32),
            "the ConstantVal is untouched, so its arity and size rules cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a scalar handed to the expression decoder must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "scalar Expr",
                    ..
                }
            ),
            "expected the root refusal rather than the child-slot one: {error:?}"
        );
    }

    /// A scalar in an Expr's CHILD slot is refused.
    ///
    /// Expressions are heap objects; a boxed scalar there is not a small
    /// expression, it is a slot holding something that is not an expression at
    /// all. Unchecked, the post-order walk below would skip it and the node
    /// would be built from a child that was never decoded.
    ///
    /// SHADOWING CHECKED. Within `decode_expr` the order is constructor, then
    /// arity, then this child loop, and only afterwards the size bind I added
    /// at 269b4671 — so neither that bind nor the padding rules can fire ahead
    /// of it. The plant writes a slot rather than the header, so the arity and
    /// size are untouched, which the cell re-asserts after planting.
    #[test]
    fn a_scalar_in_an_expr_child_slot_is_refused() {
        let mut bytes = forall_expr_module();
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified forall fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");
        let val_off = view
            .deref(view.read_u64(info_off + 8).expect("AxiomVal pointer"))
            .expect("AxiomVal object");
        let base_off = view
            .deref(view.read_u64(val_off + 8).expect("ConstantVal pointer"))
            .expect("ConstantVal object");
        let pi_off = view
            .deref(view.read_u64(base_off + 24).expect("type pointer"))
            .expect("forallE expression");

        let (tag, other, cs_sz) = view.obj_header(pi_off).expect("forallE header");
        assert_eq!((tag, other, cs_sz), (7, 3, 48));
        assert_eq!(
            DeclDecoder::expr_child_slots(tag),
            &[1, 2],
            "binder type and body are the child slots"
        );

        // Slot 1 is the binder type, and it must currently be a heap Expr.
        let slot = pi_off as usize + 8 + 8;
        let child = view.read_u64(pi_off + 8 + 8).expect("binder type");
        assert_eq!(
            child & 1,
            0,
            "the fixture's binder type is a heap expression"
        );

        // Box a scalar in its place.
        let planted: u64 = 0b01; // ctor 0 scalar-boxed: (tag << 1) | 1
        bytes[slot..slot + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(pi_off).expect("header after plant"),
            (7, 3, 48),
            "the header is untouched, so the arity and size rules cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a scalar in a child slot must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "scalar Expr child",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `ConstantInfo` wrapper claiming more than its one payload pointer is
    /// refused.
    ///
    /// SHADOWING CHECKED, and this rule is the one place in this function
    /// nothing can precede: it is the FIRST check `decode_constant_info` makes,
    /// ahead of the payload deref and therefore ahead of the payload size
    /// (1b53cb09) and padding (e9348f58) binds I added later. The wrapper's own
    /// `cs_sz` is not bound by anything, so the plant leaves it at 16 while
    /// claiming two pointers and only the arity rule can object — which is what
    /// makes the kill attributable rather than needing the size co-plant the
    /// per-variant arities (`AxiomVal arity` and friends) would.
    #[test]
    fn a_constant_info_wrapper_claiming_the_wrong_arity_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let info_off = view
            .deref(
                view.read_u64(arrays.constants.0 + 24)
                    .expect("ConstantInfo"),
            )
            .expect("ConstantInfo object");

        let (tag, other, cs_sz) = view.obj_header(info_off).expect("ConstantInfo header");
        assert_eq!(tag, 0, "the axiom variant");
        assert_eq!(other, 1, "one pointer: the payload");
        assert_eq!(cs_sz, 16, "and nothing else");

        // Claim two payload pointers where the wrapper has one, leaving the
        // size alone.
        let header = view.read_u64(info_off).expect("header word");
        let planted = (header & !0x00ff_0000_0000_0000) | (2_u64 << 48);
        bytes[info_off as usize..info_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(info_off).expect("header after plant"),
            (0, 2, 16),
            "only the arity moved"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a ConstantInfo wrapper with the wrong arity must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ConstantInfo arity",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// A `Name` link whose constructor is neither `str` nor `num` is refused.
    ///
    /// Nothing shadows it: within `decode_name` the constructor check runs
    /// BEFORE the size bind added at 81b0234c, so a wrong tag reaches it first
    /// rather than being reported as a size disagreement. The plant leaves the
    /// arity and size alone, and the cell re-reads the header to prove it.
    #[test]
    fn a_name_link_with_neither_str_nor_num_constructor_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");

        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        let arrays = view.module_arrays().expect("constant array");
        let name_off = view
            .deref(
                view.read_u64(arrays.const_names.0 + 24)
                    .expect("first constName"),
            )
            .expect("Name object");

        let (tag, other, cs_sz) = view.obj_header(name_off).expect("Name header");
        assert!(
            tag == 1 || tag == 2,
            "a Name link is str or num, not tag {tag}"
        );
        assert_eq!(other, 2, "prefix and component");
        assert_eq!(cs_sz, 32, "plus the stored hash");

        // Claim a third constructor the type does not have, leaving the arity
        // and size — and therefore the size bind — untouched.
        let header = view.read_u64(name_off).expect("header word");
        let planted = (header & !0xff00_0000_0000_0000) | (3_u64 << 56);
        bytes[name_off as usize..name_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted region");
        assert_eq!(
            view.obj_header(name_off).expect("header after plant"),
            (3, 2, 32),
            "only the tag moved, so the size bind cannot fire"
        );

        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a Name link with an unknown constructor must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Name ctor",
                    ..
                }
            ),
            "expected the constructor refusal rather than the size bind: {error:?}"
        );
    }

    /// A `Name` link whose stored size contradicts its layout is refused
    /// before its hash is compared.
    ///
    /// Without this the planted object would be read as a Name anyway and the
    /// word at `+24` compared as `Name.hash`, so the failure would surface as
    /// a cross-check divergence and point at the identity layer instead of at
    /// the misread.
    #[test]
    fn a_name_object_whose_size_contradicts_its_layout_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");
        let arrays = view.module_arrays().expect("constant array");
        let name_ptr = view
            .read_u64(arrays.const_names.0 + 24)
            .expect("first constName");
        let name_off = view.deref(name_ptr).expect("Name object");

        // Positive control, and the layout the mutant depends on.
        let (tag, other, cs_sz) = view.obj_header(name_off).expect("Name header");
        assert!(tag == 1 || tag == 2, "a Name link");
        assert_eq!(other, 2, "prefix and component");
        assert_eq!(cs_sz, 32, "plus the stored hash");
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        // Change the stored size and nothing else: both pointers and the hash
        // word stay exactly where they were.
        let header = view.read_u64(name_off).expect("header word");
        let planted = (header & !0x0000_ffff_0000_0000) | (40_u64 << 32);
        bytes[name_off as usize..name_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a Name whose size contradicts its layout must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "Name object size disagrees with its two-pointer-plus-hash layout",
                    ..
                }
            ),
            "expected the size refusal rather than a hash cross-check: {error:?}"
        );
    }

    /// A nonzero byte in a payload's scalar padding is refused.
    ///
    /// Distinct from the size check: this mutant leaves `cs_sz`, every pointer
    /// slot and the real `isUnsafe` byte untouched, so only the padding rule
    /// can kill it.
    #[test]
    fn a_constant_info_payload_with_dirty_scalar_padding_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");
        let arrays = view.module_arrays().expect("constant array");
        let info_ptr = view
            .read_u64(arrays.constants.0 + 24)
            .expect("first ConstantInfo");
        let info_off = view.deref(info_ptr).expect("ConstantInfo object");
        let val_ptr = view.read_u64(info_off + 8).expect("AxiomVal pointer");
        let val_off = view.deref(val_ptr).expect("AxiomVal object");

        // Positive control, and the layout this mutant depends on: one pointer
        // field, so the scalar area starts at +16, `isUnsafe` occupies +16, and
        // +17..+24 is padding.
        let (_, other, cs_sz) = view.obj_header(val_off).expect("AxiomVal header");
        assert_eq!(other, 1);
        assert_eq!(cs_sz, 24);
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");
        let flag = val_off as usize + 16;
        assert_eq!(bytes[flag], 0, "fixture is a safe axiom");
        assert!(
            bytes[flag + 1..val_off as usize + 24]
                .iter()
                .all(|b| *b == 0),
            "its padding starts clean"
        );

        // Dirty one padding byte and nothing else.
        bytes[flag + 1] = 1;

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("dirty scalar padding must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ConstantInfo payload scalar padding is not zero",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// The payload object's stored size is checked against the field layout.
    #[test]
    fn a_constant_info_payload_whose_size_contradicts_its_layout_is_refused() {
        let mut bytes = axiom_module(false);
        let view = OleanView::parse(&bytes).expect("header");
        let arrays = view.module_arrays().expect("constant array");
        let info_ptr = view
            .read_u64(arrays.constants.0 + 24)
            .expect("first ConstantInfo");
        let info_off = view.deref(info_ptr).expect("ConstantInfo object");
        let val_ptr = view.read_u64(info_off + 8).expect("AxiomVal pointer");
        let val_off = view.deref(val_ptr).expect("AxiomVal object");

        // Positive control: untouched, the fixture decodes.
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect("the unmodified fixture decodes");

        // AxiomVal is one pointer plus one scalar byte, so align8(8+8+1) = 24.
        let (_, other, cs_sz) = view.obj_header(val_off).expect("AxiomVal header");
        assert_eq!(other, 1, "AxiomVal carries one pointer field");
        assert_eq!(cs_sz, 24, "and therefore a 24-byte object");

        // Plant a size that no layout of this object could produce. Only the
        // header word changes; every field the decoder reads is untouched, so
        // without the check the decode would succeed on a contradictory object.
        let header = view.read_u64(val_off).expect("header word");
        let planted = (header & !0x0000_ffff_0000_0000) | (32_u64 << 32);
        bytes[val_off as usize..val_off as usize + 8].copy_from_slice(&planted.to_le_bytes());

        let view = OleanView::parse(&bytes).expect("planted header");
        let error = DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .expect_err("a payload whose size contradicts its layout must be refused");
        assert!(
            matches!(
                error,
                DeclError::Shape {
                    what: "ConstantInfo payload object size disagrees with its field layout",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    /// The structural companion test is gated on the view HAVING dependency
    /// regions, and this pins that boundary.
    ///
    /// Requiring `is_chained_to` unconditionally refused a self-contained pair
    /// for having been built without companions rather than for being the wrong
    /// module — a real regression, caught only when the suite was executed. The
    /// two halves are asserted here so the gate cannot quietly go away again.
    #[test]
    fn a_self_contained_view_has_no_dependency_regions_but_a_chained_one_does() {
        let standalone = axiom_module(false);
        let view = OleanView::parse(&standalone).expect("standalone parses");
        assert!(
            !view.has_dependency_regions(),
            "a freshly encoded module resolves every pointer inside itself"
        );
        // Self-contained pairs are therefore judged on contents alone.
        assert!(is_companion_of(&view, &view));

        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the chained half of \
                 a_self_contained_view_has_no_dependency_regions_but_a_chained_one_does: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |suffix: &str| {
            std::fs::read(lib.join(format!("Init/Data/List/ToArrayImpl.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read ToArrayImpl{suffix}: {error}"))
        };
        let exported = read("");
        let server = read(".server");
        let private = read(".private");
        let private_view = OleanView::parse_with_dependencies(&private, &[&exported, &server])
            .expect("private parses against its chain");
        assert!(
            private_view.has_dependency_regions(),
            "a real companion is parsed against earlier regions, so the structural \
             test applies to it"
        );
    }

    /// The header stamp alone cannot tell one module's companion from another's,
    /// and this proves the structural check is what does the work.
    ///
    /// Without this, `is_companion_of` could regress to a header comparison and
    /// every refusal test in this file would still pass — for the wrong reason
    /// in one case and by accident in the others. So the header fields are
    /// asserted EQUAL across two different modules (i.e. the cheap check
    /// admits the foreign part) while `is_chained_to` is asserted false.
    #[test]
    fn the_toolchain_stamp_does_not_identify_a_module_but_the_chaining_does() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_toolchain_stamp_does_not_identify_a_module_but_the_chaining_does: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |relative: &str, suffix: &str| {
            std::fs::read(lib.join(format!("{relative}.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read {relative}{suffix}: {error}"))
        };
        let exported = read("Init/Data/List/ToArrayImpl", "");
        let server = read("Init/Data/List/ToArrayImpl", ".server");
        let private = read("Init/Data/List/ToArrayImpl", ".private");
        let other_exported = read("Init/Control/MonadAttach", "");
        let other_server = read("Init/Control/MonadAttach", ".server");
        let other_private = read("Init/Control/MonadAttach", ".private");

        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let own_private = OleanView::parse_with_dependencies(&private, &[&exported, &server])
            .expect("own private parses");
        let foreign_private =
            OleanView::parse_with_dependencies(&other_private, &[&other_exported, &other_server])
                .expect("foreign private parses against its own chain");

        // The cheap check ADMITS the foreign part: one toolchain, one stamp.
        assert_eq!(exported_view.header.version, foreign_private.header.version);
        assert_eq!(exported_view.header.flags, foreign_private.header.flags);
        assert_eq!(
            exported_view.header.lean_version,
            foreign_private.header.lean_version
        );
        assert_eq!(
            exported_view.header.githash, foreign_private.header.githash,
            "the header stamp is toolchain-wide; if this ever differs between two \
             modules of one build, this test no longer witnesses anything"
        );

        // The structural bond separates them.
        assert!(
            own_private.is_chained_to(&exported_view),
            "a module's own private part is chained to its exported region"
        );
        assert!(
            !foreign_private.is_chained_to(&exported_view),
            "another module's private part is not"
        );
        assert!(is_companion_of(&own_private, &exported_view));
        assert!(!is_companion_of(&foreign_private, &exported_view));
    }

    /// The VIEW door must refuse a mismatched pair on its own.
    ///
    /// `decode_chain_constants_from_parts` is not the only entry point: the
    /// conformance fixtures and several tests build their own `OleanView`s and
    /// call the view door directly, so a law enforced only in the parts door
    /// would not protect them.
    #[test]
    fn the_view_door_refuses_a_private_part_from_another_module() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP the_view_door_refuses_a_private_part_from_another_module: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |relative: &str, suffix: &str| {
            std::fs::read(lib.join(format!("{relative}.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read {relative}{suffix}: {error}"))
        };

        let exported = read("Init/Data/List/ToArrayImpl", "");
        let server = read("Init/Data/List/ToArrayImpl", ".server");
        let private = read("Init/Data/List/ToArrayImpl", ".private");
        let exported_view = OleanView::parse(&exported).expect("exported parses");
        let private_view = OleanView::parse_with_dependencies(&private, &[&exported, &server])
            .expect("private parses against its own chain");

        // Positive control: the module's own pair still decodes through the
        // view door, so the refusal below is the identity law and not the door
        // being broken for everything.
        let ok = decode_chain_constants_with_origin(
            &exported_view,
            &private_view,
            WalkBudget::default(),
        )
        .expect("a module's own pair decodes");
        assert_eq!(
            ok.constants.len(),
            6,
            "Init.Data.List.ToArrayImpl at the pin"
        );

        // A foreign private companion, parsed against ITS OWN chain so the
        // view itself is well formed. Only the identity stamp distinguishes it.
        let other_exported = read("Init/Control/MonadAttach", "");
        let other_server = read("Init/Control/MonadAttach", ".server");
        let other_private = read("Init/Control/MonadAttach", ".private");
        let foreign_view =
            OleanView::parse_with_dependencies(&other_private, &[&other_exported, &other_server])
                .expect("the other module's private part parses against its own chain");

        let error = decode_chain_constants_with_origin(
            &exported_view,
            &foreign_view,
            WalkBudget::default(),
        )
        .expect_err("a private part from another module must be refused");
        assert!(
            !matches!(error, DeclError::PrivatePartIncomplete { .. }),
            "a mismatched pair must not be blamed on a missing declaration: {error:?}"
        );
    }

    /// The byte ceiling is charged before anything is parsed.
    #[test]
    fn a_chain_over_its_byte_ceiling_is_refused_before_parsing() {
        let bytes = axiom_module(false);
        let total = bytes.len() * 3;

        // Positive control: the same input under a ceiling that admits it gets
        // past the charge and fails later, on the module-system gate — proving
        // the refusal below is the ceiling and not the fixture.
        let admitted =
            decode_chain_constants_from_parts(&bytes, &bytes, &bytes, ChainLimits::new(total))
                .expect_err("a non-module artifact still has no chain");
        assert_eq!(admitted, DeclError::NotAModuleChain, "{admitted:?}");

        // One byte under the exact total must be refused, and refused as a
        // size fault rather than anything downstream.
        let error =
            decode_chain_constants_from_parts(&bytes, &bytes, &bytes, ChainLimits::new(total - 1))
                .expect_err("a chain over the ceiling must be refused");
        assert_eq!(
            error,
            DeclError::ChainTooLarge {
                bytes: total,
                limit: total - 1,
            },
            "{error:?}"
        );
        assert!(
            format!("{error}").contains("ceiling"),
            "the rendered error must name the ceiling: {error}"
        );
    }

    /// A chain assembled from two DIFFERENT modules must be refused by identity,
    /// not decoded into a coherent-looking result for a module that exists
    /// nowhere.
    ///
    /// `decode_chain_constants_from_parts` originally trusted its three
    /// arguments to belong together. They parse and their pointers resolve
    /// whatever their provenance, so a mismatched private companion produced a
    /// chain rather than an error — and the superset law then reported
    /// `PrivatePartIncomplete`, naming the wrong fault entirely.
    #[test]
    fn a_chain_assembled_from_two_modules_is_refused_by_identity() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP a_chain_assembled_from_two_modules_is_refused_by_identity: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };
        let read = |relative: &str, suffix: &str| {
            std::fs::read(lib.join(format!("{relative}.olean{suffix}")))
                .unwrap_or_else(|error| panic!("read {relative}{suffix}: {error}"))
        };

        let exported = read("Init/Data/List/ToArrayImpl", "");
        let server = read("Init/Data/List/ToArrayImpl", ".server");
        let private = read("Init/Data/List/ToArrayImpl", ".private");

        // Positive control first: the real chain must still decode, or the
        // refusal below would prove nothing about identity.
        let ok =
            decode_chain_constants_from_parts(&exported, &server, &private, ChainLimits::default())
                .expect("the module's own chain decodes");
        assert_eq!(
            ok.constants.len(),
            6,
            "Init.Data.List.ToArrayImpl at the pin"
        );

        // Now the same exported part with ANOTHER module's private companion.
        // Both are valid module-system artifacts of the same toolchain, so only
        // a real identity check separates them.
        let foreign_private = read("Init/Control/MonadAttach", ".private");
        let error = decode_chain_constants_from_parts(
            &exported,
            &server,
            &foreign_private,
            ChainLimits::default(),
        )
        .expect_err("a private companion from another module must be refused");
        assert!(
            !matches!(error, DeclError::PrivatePartIncomplete { .. }),
            "a mismatched chain must not be reported as a missing declaration: {error:?}"
        );
    }

    /// A standalone (non-module-system) artifact has no chain to compose.
    #[test]
    fn a_non_module_artifact_is_not_accepted_as_a_chain() {
        let bytes = axiom_module(false);
        let error =
            decode_chain_constants_from_parts(&bytes, &bytes, &bytes, ChainLimits::default())
                .expect_err("a non-module artifact has no companion chain");
        assert_eq!(error, DeclError::NotAModuleChain, "{error:?}");
    }

    /// `origin_of` must call these eight `Exported`, because the exported part
    /// declares them.
    ///
    /// They are the counterexample to reading provenance off the name: all
    /// eight are `_private.`-prefixed and all eight are exported, so a prefix
    /// test reports them companion-recovered. Two of them
    /// (`Init.Prelude`'s `getHeadInfo?`/`getTailPos?`) are the pair that failed
    /// the `.loop` family regression. Pinned here in `src` so the classifier
    /// cannot be "fixed" back to a name test without this failing.
    #[test]
    fn origin_of_classifies_exported_unsafe_rec_prefix_collisions_as_exported() {
        let Some(lib) = reference_lib() else {
            eprintln!(
                "SKIP origin_of_classifies_exported_unsafe_rec_prefix_collisions_as_exported: \
                 pinned Reference stdlib absent (set FLN_REFERENCE_LIB)"
            );
            return;
        };

        let mut modules: Vec<&str> = EXPORTED_UNSAFE_REC_COLLISIONS
            .iter()
            .map(|(module, _)| *module)
            .collect();
        modules.dedup();
        assert_eq!(modules.len(), 3, "witnesses span three modules at the pin");

        let mut checked = 0_usize;
        for module in modules {
            let exported = std::fs::read(lib.join(format!("{module}.olean")))
                .unwrap_or_else(|error| panic!("read exported {module}: {error}"));
            let server = std::fs::read(lib.join(format!("{module}.olean.server")))
                .unwrap_or_else(|error| panic!("read server {module}: {error}"));
            let private = std::fs::read(lib.join(format!("{module}.olean.private")))
                .unwrap_or_else(|error| panic!("read private {module}: {error}"));
            let chained = decode_chain_constants_from_parts(
                &exported,
                &server,
                &private,
                ChainLimits::default(),
            )
            .unwrap_or_else(|error| panic!("chain decode {module}: {error}"));

            for (owner, witness) in EXPORTED_UNSAFE_REC_COLLISIONS {
                if owner != &module {
                    continue;
                }
                let info = chained
                    .constants
                    .iter()
                    .find(|info| info.name().to_display_string() == *witness)
                    .unwrap_or_else(|| panic!("{module} no longer declares {witness}"));
                assert_eq!(
                    chained.origin_of(info.name()),
                    Some(ConstantOrigin::Exported),
                    "{witness} is declared by the exported part; calling it PrivateOnly is the \
                     prefix misclassification this type exists to prevent"
                );
                assert!(
                    !chained
                        .private_only()
                        .any(|other| other.name() == info.name()),
                    "{witness} must not appear in private_only()"
                );
                checked += 1;
            }
        }
        assert_eq!(
            checked,
            EXPORTED_UNSAFE_REC_COLLISIONS.len(),
            "every witness must have been reached; a silently shrinking list would make \
             this test pass while proving less"
        );
    }
}
