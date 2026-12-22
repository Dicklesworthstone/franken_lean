//! Grimoire's prototype region reader — the G0-1 ABI-resurrection spike (bead
//! franken_lean-y24, plan §22.1-1, feeds §6/§7.2).
//!
//! Parses a real `.olean` produced by the pinned Reference: fixed header,
//! compacted-region object graph, `ModuleData` traversal. Every decoded field
//! is driven by the GENERATED contract tables (`crate::format` for the header
//! and file laws, `fln_rt::abi` for the object model) — never hand-written
//! constants (Rule D5/D9).
//!
//! This is a pure by-value reader: stored pointers are interpreted against the
//! file's compacted address range and, for module-system sidecars, the ordered
//! ranges of their earlier `.olean` parts. Every dereference is bounds- and
//! alignment-checked, so the reader needs no `unsafe` and no mmap-at-address.
//! Malformed input yields a typed [`RegionError`], never a panic and never a
//! silently-partial success (FL-INV-07 discipline), and traversal is
//! budgeted and iterative (no recursion), so hostile inputs cannot exhaust
//! the stack or run away.
//!
//! Unknown environment-extension payloads are preserved losslessly and
//! reported opaquely — walked for object-graph integrity, never interpreted.

use std::collections::HashSet;
use std::fmt;
use std::path::Path;

use fln_core::name::Name;
use fln_rt::abi;
use fln_unsafe_region::mapping::{MapError, RegionMapping};

use crate::format;

/// Typed failure of header parsing, pointer resolution, object decoding, or
/// budget enforcement. Malformed input must land here — never in a panic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionError {
    /// File shorter than the fixed header, or a read past the end.
    Truncated { wanted_end: u64, len: u64 },
    /// Magic bytes differ from the contract's `OLEAN_MAGIC`.
    BadMagic,
    /// Header version whose envelope framing this reader does not implement.
    UnsupportedVersion(u8),
    /// `base_addr` violates the contract's `REGION_ALIGN` law.
    MisalignedBase { base_addr: u64 },
    /// A stored pointer resolves outside the data region.
    PtrOutOfBounds { ptr: u64, resolved: i128 },
    /// A stored pointer is not 8-byte aligned.
    MisalignedPtr { ptr: u64 },
    /// A compacted object whose reference count is not the persistent 0.
    NonPersistentRc { offset: u64, rc: i32 },
    /// An object tag that must not appear in a compacted region.
    ForbiddenTag { offset: u64, tag: u8 },
    /// Closure relocation is not implemented by this safe by-value reader.
    ClosureUnsupported { offset: u64 },
    /// String object violating its own size/terminator/UTF-8 laws.
    StringIntegrity { offset: u64, reason: &'static str },
    /// Bignum object with an incoherent limb region.
    MpzIntegrity { offset: u64 },
    /// The traversal budget was exhausted — the graph is NOT validated.
    BudgetExhausted { visited: u64, budget: u64 },
    /// Opaque entry capture exceeded the cumulative output byte allowance.
    PayloadBudgetExhausted { required: usize, budget: usize },
    /// The region root does not have the shape the contract requires.
    RootShape { reason: &'static str },
    /// A semantic decode (Name, Import, pair) met an unexpected shape.
    DecodeShape { offset: u64, reason: &'static str },
}

impl fmt::Display for RegionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated { wanted_end, len } => {
                write!(f, "truncated: read to {wanted_end} in {len}-byte file")
            }
            Self::BadMagic => write!(f, "bad magic (not an olean file)"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported olean version {v}"),
            Self::MisalignedBase { base_addr } => {
                write!(f, "base_addr {base_addr:#x} violates REGION_ALIGN")
            }
            Self::PtrOutOfBounds { ptr, resolved } => {
                write!(f, "pointer {ptr:#x} resolves out of bounds ({resolved})")
            }
            Self::MisalignedPtr { ptr } => write!(f, "pointer {ptr:#x} not 8-byte aligned"),
            Self::NonPersistentRc { offset, rc } => {
                write!(f, "object at {offset} has non-persistent rc {rc}")
            }
            Self::ForbiddenTag { offset, tag } => {
                write!(f, "forbidden object tag {tag} at {offset}")
            }
            Self::ClosureUnsupported { offset } => {
                write!(
                    f,
                    "closure object at {offset} requires v3 library relocation support"
                )
            }
            Self::StringIntegrity { offset, reason } => {
                write!(f, "string object at {offset}: {reason}")
            }
            Self::MpzIntegrity { offset } => write!(f, "mpz object at {offset} incoherent"),
            Self::BudgetExhausted { visited, budget } => {
                write!(
                    f,
                    "budget exhausted after {visited} objects (budget {budget})"
                )
            }
            Self::PayloadBudgetExhausted { required, budget } => {
                write!(
                    f,
                    "opaque payload capture requires {required} bytes (budget {budget})"
                )
            }
            Self::RootShape { reason } => write!(f, "root shape: {reason}"),
            Self::DecodeShape { offset, reason } => {
                write!(f, "decode at {offset}: {reason}")
            }
        }
    }
}

type RResult<T> = Result<T, RegionError>;

/// Failure when interpreting captured regions as Name-valued entries.
#[derive(Debug)]
pub enum CapturedNameError {
    Bytes { required: usize, limit: usize },
    Objects { required: u64, limit: u64 },
    Region(fln_rt::region::RegionFault),
    Conversion(fln_rt::convert::ConvertError),
}

impl fmt::Display for CapturedNameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "captured Name decode: {self:?}")
    }
}

impl std::error::Error for CapturedNameError {}

/// Decode a selected batch of standalone captured Name regions at base zero.
/// Byte and object allowances cover the whole batch, including repeated graphs.
/// Only the caller's known schema can justify selecting an entry as a Name.
/// No output escapes if any entry is malformed or exceeds the allowances.
pub fn decode_captured_names(
    payloads: &[&[u8]],
    budget: WalkBudget,
    max_bytes: usize,
) -> Result<Vec<Name>, CapturedNameError> {
    let mut bytes = 0usize;
    for payload in payloads {
        bytes = bytes
            .checked_add(payload.len())
            .ok_or(CapturedNameError::Bytes {
                required: usize::MAX,
                limit: max_bytes,
            })?;
        if bytes > max_bytes {
            return Err(CapturedNameError::Bytes {
                required: bytes,
                limit: max_bytes,
            });
        }
    }
    let mut objects = 0u64;
    let mut names = Vec::new();
    let mut conversion = fln_rt::convert::Conversion::new();
    for payload in payloads {
        let report = fln_rt::region::audit(payload, 0).map_err(CapturedNameError::Region)?;
        objects = objects
            .checked_add(report.objects)
            .ok_or(CapturedNameError::Objects {
                required: u64::MAX,
                limit: budget.max_objects,
            })?;
        if objects > budget.max_objects {
            return Err(CapturedNameError::Objects {
                required: objects,
                limit: budget.max_objects,
            });
        }
        let value = fln_rt::region::materialize(payload, 0).map_err(CapturedNameError::Region)?;
        names.push(
            conversion
                .project_name(&value)
                .map_err(CapturedNameError::Conversion)?,
        );
    }
    Ok(names)
}

/// Map a shared-engine [`fln_rt::region::RegionFault`] into this codec's
/// [`RegionError`], shifting payload-relative offsets by `shift` (the file
/// offset where the payload begins) so diagnostics stay file-addressed.
fn shared_fault(
    fault: fln_rt::region::RegionFault,
    shift: u64,
    base_addr: u64,
    file_len: u64,
) -> RegionError {
    use fln_rt::region::RegionFault as F;
    match fault {
        F::Truncated { offset, wanted } => RegionError::Truncated {
            // Diagnostic only: `wanted` is attacker-influenced, so the end
            // saturates rather than panicking the typed-error path (fln-abaz
            // finding 4).
            wanted_end: shift
                .saturating_add(offset as u64)
                .saturating_add(wanted as u64),
            len: file_len,
        },
        F::BadMagic => RegionError::BadMagic,
        F::UnsupportedVersion(v) => RegionError::UnsupportedVersion(v),
        F::MalformedV3 { offset, reason } => RegionError::DecodeShape {
            offset: offset as u64,
            reason,
        },
        F::MisalignedBase { base } => RegionError::MisalignedBase { base_addr: base },
        F::RaggedPayload { len } => RegionError::DecodeShape {
            offset: shift + len as u64,
            reason: "region payload not word-aligned",
        },
        F::NonPersistentRc { offset, rc } => RegionError::NonPersistentRc {
            offset: shift + offset as u64,
            rc,
        },
        F::PtrOutOfBounds { offset: _, ptr } => RegionError::PtrOutOfBounds {
            ptr,
            resolved: ptr as i128 - base_addr as i128,
        },
        F::MisalignedPtr { offset: _, ptr } => RegionError::MisalignedPtr { ptr },
        F::BadObjectSize { offset, .. } => RegionError::DecodeShape {
            offset: shift + offset as u64,
            reason: "impossible object size",
        },
        F::ForbiddenTag { offset, tag } => RegionError::ForbiddenTag {
            offset: shift + offset as u64,
            tag,
        },
        // The shared audit has no version context; closure support arrives
        // with the plugin-door beads (sno/83r), so any closure is refused.
        F::ClosureUnsupported { offset } => RegionError::ClosureUnsupported {
            offset: shift + offset as u64,
        },
        F::StringIntegrity { offset, reason } => RegionError::StringIntegrity {
            offset: shift + offset as u64,
            reason,
        },
        F::ArrayIntegrity { offset } => RegionError::DecodeShape {
            offset: shift + offset as u64,
            reason: "array header incoherent",
        },
        F::MpzIntegrity { offset } => RegionError::MpzIntegrity {
            offset: shift + offset as u64,
        },
        F::UnsupportedCategory { tag, .. } => RegionError::ForbiddenTag { offset: shift, tag },
        F::BuildShape { reason } => RegionError::DecodeShape {
            offset: shift,
            reason,
        },
        F::CaptureBudgetExhausted { required, limit } => RegionError::PayloadBudgetExhausted {
            required,
            budget: limit,
        },
    }
}

/// Traversal budget: hard cap on visited objects. Exhaustion is a typed
/// outcome, never a partial "valid".
#[derive(Debug, Clone, Copy)]
pub struct WalkBudget {
    pub max_objects: u64,
}

impl Default for WalkBudget {
    fn default() -> Self {
        // The largest pinned-toolchain module holds ~170k objects; 20M leaves
        // three orders of headroom while still bounding hostile inputs.
        Self {
            max_objects: 20_000_000,
        }
    }
}

/// Parsed fixed header, every field read at its generated-contract offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OleanHeader {
    pub version: u8,
    pub flags: u8,
    pub lean_version: String,
    pub githash: String,
    pub base_addr: u64,
}

/// Integrity report of a full-graph walk.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WalkReport {
    /// distinct compacted objects visited
    pub objects: u64,
    pub ctors: u64,
    pub arrays: u64,
    pub scalar_arrays: u64,
    pub strings: u64,
    pub mpz: u64,
    pub thunks: u64,
    pub tasks: u64,
    pub refs: u64,
    /// scalar (boxed-value) references seen in pointer positions
    pub scalar_refs: u64,
}

/// One environment-extension block: the extension's name and its opaque
/// payload count. Payloads are walked for integrity but never interpreted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtensionBlock {
    pub name: String,
    pub entries: u64,
}

/// Exact extension-entry object graphs, with structural names preserved.
/// Each entry is a standalone compacted region at base zero. Only pointers
/// are relocated; no extension schema or native replay semantics are assumed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueExtensionBlock {
    pub name: Name,
    pub entries: Vec<Vec<u8>>,
}

/// One fully audited extension block whose payload bytes are retained only
/// when selected. Block order, structural names, entry counts and exact byte
/// charges are preserved even for omitted payloads. Selection does not grant
/// permission to skip graph validation or its cumulative capture allowance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedExtensionBlock {
    pub name: Name,
    /// `Some`, including an empty vector, exactly when the block was selected.
    pub entries: Option<Vec<Vec<u8>>>,
    pub entry_count: usize,
    /// Total bytes full capture would produce for this block's entries.
    pub payload_bytes: usize,
}

/// One losslessly decoded `Lean.Import` row at the pinned epoch.
///
/// The field inventory and physical pointer/scalar split come from
/// [`format::IMPORT_FIELDS`] plus the generated runtime ABI. Array order and
/// duplicate rows are observable and are therefore preserved by
/// [`ModuleDataView::imports`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleImport {
    pub module: Name,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

/// Decoded `ModuleData` view (fields per the generated `MODULE_DATA_FIELDS`
/// wire order): counts everywhere, plus fully-decoded constant names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleDataView {
    pub is_module: bool,
    pub imports: Vec<ModuleImport>,
    pub const_names: Vec<String>,
    pub constants: u64,
    pub extra_const_names: u64,
    pub extensions: Vec<ExtensionBlock>,
}

/// `(file offset, length)` views of the ModuleData constant arrays.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ModuleArrays {
    pub(crate) const_names: (u64, u64),
    pub(crate) constants: (u64, u64),
}

/// A parsed olean file: header plus a bounds-checked view of the region bytes.
#[derive(Debug)]
pub struct OleanView<'a> {
    bytes: &'a [u8],
    dependencies: Vec<DependencyRegion<'a>>,
    payload_offset: usize,
    payload_len: usize,
    pub header: OleanHeader,
}

#[derive(Debug)]
struct DependencyRegion<'a> {
    bytes: &'a [u8],
    base_addr: u64,
    payload_offset: usize,
    payload_len: usize,
}

fn field_offset(name: &str) -> u64 {
    // The generated contract table is the single source of header layout;
    // a missing row is a build-time contract break, not a runtime input error.
    format::OLEAN_HEADER_FIELDS
        .iter()
        .find(|f| f.name == name)
        .map(|f| f.offset as u64)
        .unwrap_or(u64::MAX)
}

fn field_size(name: &str) -> u64 {
    format::OLEAN_HEADER_FIELDS
        .iter()
        .find(|f| f.name == name)
        .map(|f| f.size as u64)
        .unwrap_or(0)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ConstructorLayout {
    pointer_fields: u8,
    scalar_bytes: u16,
    padded_bytes: u16,
}

/// Derive the compacted constructor layout from a generated Lean structure
/// contract. The two structures decoded in this module contain heap-valued
/// fields plus unboxed `Bool`s; an unknown scalar type is a contract change,
/// not something the reader may guess at.
fn constructor_layout(fields: &[format::LeanField]) -> Option<ConstructorLayout> {
    let pointer_fields = fields
        .iter()
        .filter(|field| field.lean_type != "Bool")
        .count();
    let scalar_bytes = fields
        .iter()
        .filter(|field| field.lean_type == "Bool")
        .count();
    if pointer_fields.checked_add(scalar_bytes)? != fields.len() {
        return None;
    }

    let word_bytes = field_size("base_addr");
    let align = u64::try_from(abi::OBJECT_SIZE_DELTA).ok()?;
    let pointer_bytes = word_bytes.checked_mul(u64::try_from(pointer_fields).ok()?)?;
    let required = word_bytes
        .checked_add(pointer_bytes)?
        .checked_add(u64::try_from(scalar_bytes).ok()?)?;
    let padded = required.checked_add(align.checked_sub(1)?)? / align * align;
    Some(ConstructorLayout {
        pointer_fields: u8::try_from(pointer_fields).ok()?,
        scalar_bytes: u16::try_from(scalar_bytes).ok()?,
        padded_bytes: u16::try_from(padded).ok()?,
    })
}

fn bool_scalar_index(fields: &[format::LeanField], name: &str) -> Option<u64> {
    fields
        .iter()
        .filter(|field| field.lean_type == "Bool")
        .position(|field| field.name == name)
        .and_then(|index| u64::try_from(index).ok())
}

#[derive(Debug, Clone, Copy)]
struct DecodeBudget {
    max_objects: u64,
    visited: u64,
}

#[derive(Debug)]
enum NameComponent {
    Str(String),
    Num(u64),
}

impl DecodeBudget {
    fn new(budget: WalkBudget) -> Self {
        Self {
            max_objects: budget.max_objects,
            visited: 0,
        }
    }

    fn visit(&mut self) -> RResult<()> {
        self.visited = self.visited.saturating_add(1);
        if self.visited > self.max_objects {
            return Err(RegionError::BudgetExhausted {
                visited: self.visited,
                budget: self.max_objects,
            });
        }
        Ok(())
    }
}

impl<'a> OleanView<'a> {
    /// Parse and validate the fixed header. The envelope laws (length gate,
    /// magic, implemented framing subset of the generated accepted-version
    /// set, base alignment) are judged by the SHARED region engine —
    /// `fln_rt::region::parse_olean_envelope`, the same code path the runtime's
    /// mmap loader runs (§6.4 shared-code-path law); this codec adds only the
    /// identity fields the runtime does not need (`lean_version`, `githash`,
    /// `flags`), read at their generated-contract offsets.
    pub fn parse(bytes: &'a [u8]) -> RResult<Self> {
        let envelope = fln_rt::region::parse_olean_envelope(bytes)
            .map_err(|fault| shared_fault(fault, 0, 0, bytes.len() as u64))?;
        let flags = bytes[field_offset("flags") as usize];
        let read_str = |name: &str, len: usize| -> String {
            let off = field_offset(name) as usize;
            let raw = &bytes[off..off + len];
            let end = raw.iter().position(|&b| b == 0).unwrap_or(len);
            String::from_utf8_lossy(&raw[..end]).into_owned()
        };
        Ok(Self {
            bytes,
            dependencies: Vec::new(),
            payload_offset: envelope.payload_offset,
            payload_len: envelope.payload_len,
            header: OleanHeader {
                version: envelope.version,
                flags,
                lean_version: read_str("lean_version", 33),
                githash: read_str("githash", 40),
                base_addr: envelope.base_addr,
            },
        })
    }

    /// Was this view parsed against any dependency regions at all?
    ///
    /// A view with none is self-contained: every pointer it holds resolves
    /// inside its own region, so it cannot be a companion referring to an
    /// earlier part, and [`Self::is_chained_to`] has nothing to answer from.
    pub fn has_dependency_regions(&self) -> bool {
        !self.dependencies.is_empty()
    }

    /// Is `other`'s region one of the dependency regions this view was parsed
    /// against?
    ///
    /// This is the structural bond between the parts of one module's chain, and
    /// the only thing that actually identifies them as belonging together. The
    /// fixed header CANNOT do it: `version`, `flags`, `lean_version` and
    /// `githash` are properties of the TOOLCHAIN, identical across every module
    /// it built — one distinct value across all 2,431 chained modules of the
    /// pin — so comparing them proves two artifacts came from the same Lean,
    /// not from the same module.
    ///
    /// `base_addr` is per-region and distinct for every module (2,431 distinct
    /// values across 2,431 exported parts), and a companion stores the earlier
    /// regions' compacted addresses, so a companion built for a different
    /// module resolves against a different base and is caught here.
    pub fn is_chained_to(&self, other: &OleanView<'_>) -> bool {
        self.dependencies
            .iter()
            .any(|region| region.base_addr == other.header.base_addr)
    }

    /// Whether both declaration arrays are the same objects in an earlier,
    /// self-contained view's immutable storage.
    ///
    /// A successful declaration decode of `earlier` can then be reused under
    /// the same declaration budget. This does not validate this view's header,
    /// region, graph or other `ModuleData` fields; those checks still belong to
    /// the caller. A false result requires the ordinary declaration decoder.
    ///
    /// Matching stored addresses alone is insufficient: the dependency must
    /// borrow the exact same bytes at the same parsed base. The earlier view
    /// must have no dependencies, so every pointer its decoder followed stays
    /// inside that region. `parse_with_dependencies` rejects overlapping
    /// regions and collisions with local file offsets, so no later region can
    /// shadow those pointers.
    pub fn reuses_module_constant_arrays(&self, earlier: &OleanView<'_>) -> RResult<bool> {
        // Headers are public, so a caller may have changed the current base
        // since parsing established disjoint address ranges. The earlier base
        // is bound to its original bytes by the dependency match below.
        if earlier.has_dependency_regions()
            || self.header.base_addr != Self::parse(self.bytes)?.header.base_addr
        {
            return Ok(false);
        }
        let Some(dependency) = self.dependencies.iter().find(|region| {
            std::ptr::eq(region.bytes, earlier.bytes)
                && region.base_addr == earlier.header.base_addr
                && region.payload_offset == earlier.payload_offset
                && region.payload_len == earlier.payload_len
        }) else {
            return Ok(false);
        };
        let previous = earlier.module_arrays()?;
        let current = self.module_arrays()?;
        for ((previous_offset, previous_len), (current_offset, current_len)) in [
            (previous.const_names, current.const_names),
            (previous.constants, current.constants),
        ] {
            if previous_len != current_len
                || dependency.base_addr.checked_add(previous_offset) != Some(current_offset)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Return `(base_addr, payload_start, payload_end)` for `earlier`'s payload
    /// when `self` was parsed with `earlier`'s exact region as a dependency.
    ///
    /// When `earlier` is decoded as its own primary view, heap
    /// `DataValue::OfSyntax` handles inside `earlier`'s payload are recorded
    /// as file-relative offsets in `[payload_start, payload_end)`. When `self`
    /// decodes the same compacted object through its dependency list, `deref`
    /// records the absolute compacted address `base_addr + offset`.
    pub(crate) fn dependency_syntax_rebase(
        &self,
        earlier: &OleanView<'_>,
    ) -> Option<(u64, u64, u64)> {
        let region = self.dependencies.iter().find(|region| {
            std::ptr::eq(region.bytes, earlier.bytes)
                && region.base_addr == earlier.header.base_addr
                && region.payload_offset == earlier.payload_offset
                && region.payload_len == earlier.payload_len
        })?;
        let start = region.payload_offset as u64;
        let end = start.checked_add(region.payload_len as u64)?;
        Some((region.base_addr, start, end))
    }

    /// Parse one module-system sidecar with the compacted regions it may
    /// reference, in load order.
    ///
    /// Lean writes `.olean.server` against the public `.olean` region and
    /// `.olean.private` against both earlier regions. Stored pointers retain
    /// those earlier regions' compacted addresses. A sidecar decoded as a
    /// standalone file therefore has to refuse valid external pointers; this
    /// constructor supplies the same dependency address space that Lean's
    /// `CompactedRegion.read` receives without relocating or mutating bytes.
    pub fn parse_with_dependencies(bytes: &'a [u8], dependencies: &[&'a [u8]]) -> RResult<Self> {
        let mut view = Self::parse(bytes)?;
        let mut regions = Vec::with_capacity(dependencies.len());
        for bytes in dependencies {
            let dependency = Self::parse(bytes)?;
            regions.push(DependencyRegion {
                bytes,
                base_addr: dependency.header.base_addr,
                payload_offset: dependency.payload_offset,
                payload_len: dependency.payload_len,
            });
        }

        let mut ranges = regions
            .iter()
            .map(|region| {
                Self::address_range(region.base_addr, region.payload_offset, region.payload_len)
            })
            .collect::<RResult<Vec<_>>>()?;
        // `deref` keeps the current file on file offsets and earlier parts on
        // absolute compacted addresses, then `read_u64`/`read_bytes` have to
        // tell those two number spaces apart. File offsets live in
        // `[0, bytes.len())`. If a dependency's compacted range intersects
        // that interval, the same integer is both a local offset and a
        // foreign address, and any length-or-range heuristic silently reads
        // the wrong region. Refuse that configuration instead of guessing.
        let local_end = view.bytes.len() as u64;
        if ranges.iter().any(|(start, _end)| *start < local_end) {
            return Err(RegionError::DecodeShape {
                offset: 0,
                reason: "dependency compacted addresses collide with local file offsets",
            });
        }
        ranges.push(Self::address_range(
            view.header.base_addr,
            view.payload_offset,
            view.payload_len,
        )?);
        ranges.sort_unstable_by_key(|range| range.0);
        if ranges.windows(2).any(|pair| pair[0].1 > pair[1].0) {
            return Err(RegionError::DecodeShape {
                offset: 0,
                reason: "compacted dependency address ranges overlap",
            });
        }
        view.dependencies = regions;
        Ok(view)
    }

    fn address_range(
        base_addr: u64,
        payload_offset: usize,
        payload_len: usize,
    ) -> RResult<(u64, u64)> {
        let start =
            base_addr
                .checked_add(payload_offset as u64)
                .ok_or(RegionError::DecodeShape {
                    offset: 0,
                    reason: "compacted region address range overflows",
                })?;
        let end = start
            .checked_add(payload_len as u64)
            .ok_or(RegionError::DecodeShape {
                offset: 0,
                reason: "compacted region address range overflows",
            })?;
        Ok((start, end))
    }

    /// Full-surface integrity audit through the SHARED region engine
    /// (`fln_rt::region::audit_with_dependencies`): every object in the
    /// payload — reachable or not — checked against the category laws at the
    /// stored base, read-only. [`walk`](Self::walk) remains the
    /// reachability/module-policy check; this is the §6.4 single-code-path
    /// integrity authority the runtime's own loader enforces.
    ///
    /// A view built by [`parse_with_dependencies`](Self::parse_with_dependencies)
    /// is audited in that same address space: ordinary pointers may land in an
    /// earlier part's payload, every other law is unchanged. A standalone view
    /// has no dependencies, which is exactly `fln_rt::region::audit`. The
    /// earlier parts are not re-audited here; each is audited as its own view.
    pub fn shared_audit(&self) -> RResult<fln_rt::region::RegionReport> {
        let payload_offset = self.payload_offset as u64;
        let payload = self.read_bytes(payload_offset, self.payload_len as u64)?;
        let base = self.header.base_addr.checked_add(payload_offset).ok_or(
            RegionError::MisalignedBase {
                base_addr: self.header.base_addr,
            },
        )?;
        let mut dependencies = Vec::with_capacity(self.dependencies.len());
        for region in &self.dependencies {
            let (start, _end) =
                Self::address_range(region.base_addr, region.payload_offset, region.payload_len)?;
            dependencies.push(fln_rt::region::RegionDependency {
                base: start,
                len: region.payload_len,
            });
        }
        fln_rt::region::audit_with_dependencies(payload, base, &dependencies).map_err(|fault| {
            shared_fault(
                fault,
                payload_offset,
                self.header.base_addr,
                self.bytes.len() as u64,
            )
        })
    }

    fn dependency_region_containing(
        &self,
        address: u64,
        len: u64,
    ) -> Option<&DependencyRegion<'a>> {
        let end = address.checked_add(len)?;
        self.dependencies.iter().find(|region| {
            let Some(start) = region.base_addr.checked_add(region.payload_offset as u64) else {
                return false;
            };
            let Some(region_end) = start.checked_add(region.payload_len as u64) else {
                return false;
            };
            address >= start && end <= region_end
        })
    }

    fn checked_off(&self, base: u64, delta: u64) -> RResult<u64> {
        base.checked_add(delta).ok_or(RegionError::Truncated {
            wanted_end: u64::MAX,
            len: (self.payload_offset + self.payload_len) as u64,
        })
    }

    fn checked_slot(&self, base: u64, header_bytes: u64, index: u64) -> RResult<u64> {
        let stride = index.checked_mul(8).ok_or(RegionError::Truncated {
            wanted_end: u64::MAX,
            len: (self.payload_offset + self.payload_len) as u64,
        })?;
        let delta = header_bytes
            .checked_add(stride)
            .ok_or(RegionError::Truncated {
                wanted_end: u64::MAX,
                len: (self.payload_offset + self.payload_len) as u64,
            })?;
        self.checked_off(base, delta)
    }

    pub(crate) fn read_u64(&self, off: u64) -> RResult<u64> {
        if self.dependency_region_containing(off, 8).is_some() {
            let bytes = self.read_dependency_bytes(off, 8)?;
            let mut word = [0_u8; 8];
            word.copy_from_slice(bytes);
            return Ok(u64::from_le_bytes(word));
        }
        let end = off.checked_add(8).ok_or(RegionError::Truncated {
            wanted_end: u64::MAX,
            len: (self.payload_offset + self.payload_len) as u64,
        })?;
        let payload_start = self.payload_offset as u64;
        let payload_end = payload_start + self.payload_len as u64;
        if off < payload_start || end > payload_end {
            return Err(RegionError::Truncated {
                wanted_end: end,
                len: payload_end,
            });
        }
        let mut b = [0u8; 8];
        b.copy_from_slice(&self.bytes[off as usize..end as usize]);
        Ok(u64::from_le_bytes(b))
    }

    pub(crate) fn read_bytes(&self, off: u64, len: u64) -> RResult<&'a [u8]> {
        if self.dependency_region_containing(off, len).is_some() {
            return self.read_dependency_bytes(off, len);
        }
        let end = off.checked_add(len).ok_or(RegionError::Truncated {
            wanted_end: u64::MAX,
            len: (self.payload_offset + self.payload_len) as u64,
        })?;
        let payload_start = self.payload_offset as u64;
        let payload_end = payload_start + self.payload_len as u64;
        if off < payload_start || end > payload_end {
            return Err(RegionError::Truncated {
                wanted_end: end,
                len: payload_end,
            });
        }
        Ok(&self.bytes[off as usize..end as usize])
    }

    fn read_dependency_bytes(&self, address: u64, len: u64) -> RResult<&'a [u8]> {
        let end = address.checked_add(len).ok_or(RegionError::Truncated {
            wanted_end: u64::MAX,
            len: 0,
        })?;
        for region in &self.dependencies {
            let data_start = region
                .base_addr
                .saturating_add(region.payload_offset as u64);
            let region_end = data_start.saturating_add(region.payload_len as u64);
            if address >= data_start && end <= region_end {
                let start = (address - region.base_addr) as usize;
                let end = (end - region.base_addr) as usize;
                return Ok(&region.bytes[start..end]);
            }
        }
        Err(RegionError::PtrOutOfBounds {
            ptr: address,
            resolved: address as i128 - self.header.base_addr as i128,
        })
    }

    /// Whether `child` was serialized before `parent` in the compacted
    /// module-part chain. Within one region this is the writer's strict
    /// post-order offset law; every dependency region precedes the regions
    /// loaded after it.
    pub(crate) fn object_precedes(&self, child: u64, parent: u64) -> bool {
        let position = |address: u64| {
            self.dependencies
                .iter()
                .enumerate()
                .find_map(|(index, region)| {
                    let start = region
                        .base_addr
                        .saturating_add(region.payload_offset as u64);
                    let end = start.saturating_add(region.payload_len as u64);
                    (address >= start && address < end).then(|| (index, address - region.base_addr))
                })
                .or_else(|| {
                    (address < self.bytes.len() as u64)
                        .then_some((self.dependencies.len(), address))
                })
        };
        matches!(
            (position(child), position(parent)),
            (Some((child_region, child_offset)), Some((parent_region, parent_offset)))
                if child_region < parent_region
                    || (child_region == parent_region && child_offset < parent_offset)
        )
    }

    /// Resolve a stored pointer to a file offset: the compactor rewrote every
    /// interior pointer to `base_addr + file_offset` (OLEAN_CONTRACT §1).
    pub(crate) fn deref(&self, ptr: u64) -> RResult<u64> {
        let resolved = ptr as i128 - self.header.base_addr as i128;
        let payload_start = self.payload_offset as i128;
        let payload_end = payload_start + self.payload_len as i128;
        if resolved >= payload_start && resolved < payload_end {
            if resolved % 8 != 0 {
                return Err(RegionError::MisalignedPtr { ptr });
            }
            return Ok(resolved as u64);
        }
        for region in &self.dependencies {
            let dependency_offset = ptr as i128 - region.base_addr as i128;
            let dependency_start = region.payload_offset as i128;
            let dependency_end = dependency_start + region.payload_len as i128;
            if dependency_offset >= dependency_start && dependency_offset < dependency_end {
                if dependency_offset % 8 != 0 {
                    return Err(RegionError::MisalignedPtr { ptr });
                }
                // Dependency addresses remain absolute tokens. This preserves
                // ordinary arithmetic (`off + field_offset`) while keeping
                // the primary file's long-standing file-offset diagnostics.
                return Ok(ptr);
            }
        }
        Err(RegionError::PtrOutOfBounds { ptr, resolved })
    }

    /// Does a location returned by [`deref`](Self::deref) name an object
    /// stored in THIS file's payload, rather than one owned by a dependency
    /// region?
    ///
    /// `deref` answers in two number spaces: a file offset for this payload,
    /// and the absolute compacted address for a dependency. The two cannot
    /// meet, because [`parse_with_dependencies`](Self::parse_with_dependencies)
    /// refuses any dependency range that starts below this file's length, so a
    /// payload-range test is exact. A view with no dependencies owns every
    /// location `deref` can return.
    pub(crate) fn owns(&self, location: u64) -> bool {
        let start = self.payload_offset as u64;
        location >= start && location - start < self.payload_len as u64
    }

    /// Read a compacted `lean_object` header at a file offset: `m_rc` (i32),
    /// then the packed bitfield word `m_cs_sz:16 | m_other:8 | m_tag:8`
    /// (low-to-high, per the generated `LEAN_OBJECT_FIELDS` order).
    pub(crate) fn obj_header(&self, off: u64) -> RResult<(u8, u8, u16)> {
        let word = self.read_u64(off)?;
        let rc = (word & 0xffff_ffff) as u32 as i32;
        if rc != 0 {
            return Err(RegionError::NonPersistentRc { offset: off, rc });
        }
        let packed = (word >> 32) as u32;
        let tag = (packed >> 24) as u8;
        let other = ((packed >> 16) & 0xff) as u8;
        let cs_sz = (packed & 0xffff) as u16;
        Ok((tag, other, cs_sz))
    }

    fn root_ptr(&self) -> RResult<u64> {
        // The root slot is the first word of the data region (allocated first,
        // written last by the compactor).
        self.read_u64(self.payload_offset as u64)
    }

    /// Walk the entire object graph from the root, checking every pointer,
    /// header, string, and bignum. Iterative and budgeted: hostile depth or
    /// size becomes a typed error, never a stack fault.
    pub fn walk(&self, budget: WalkBudget) -> RResult<WalkReport> {
        #[derive(Default)]
        struct OffsetHasher(u64);
        impl std::hash::Hasher for OffsetHasher {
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
                self.0 = (i >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            }
        }
        let mut report = WalkReport::default();
        let mut seen: HashSet<u64, std::hash::BuildHasherDefault<OffsetHasher>> =
            HashSet::default();
        let mut stack: Vec<u64> = vec![self.root_ptr()?];
        while let Some(ptr) = stack.pop() {
            if ptr & 1 == 1 {
                report.scalar_refs += 1;
                continue;
            }
            let off = self.deref(ptr)?;
            if !seen.insert(off) {
                continue;
            }
            report.objects += 1;
            if report.objects > budget.max_objects {
                return Err(RegionError::BudgetExhausted {
                    visited: report.objects,
                    budget: budget.max_objects,
                });
            }
            let (tag, other, cs_sz) = self.obj_header(off)?;
            if tag <= abi::TAG_MAX_CTOR_TAG {
                report.ctors += 1;
                // The constructor's full extent is cs_sz bytes; the header and
                // pointer fields are only its front. Mirror the shared engine:
                // the extent must cover 8 + 8*other and be 8-aligned, or the
                // scalar tail overruns (fln-abaz finding 5).
                let min = 8u64 + 8 * u64::from(other);
                let extent = u64::from(cs_sz);
                if extent < min || extent % 8 != 0 {
                    return Err(RegionError::DecodeShape {
                        offset: off,
                        reason: "constructor extent below its minimum or unaligned",
                    });
                }
                for i in 0..other as u64 {
                    stack.push(self.read_u64(self.checked_slot(off, 8, i)?)?);
                }
                self.read_bytes(self.checked_off(off, min)?, extent - min)?;
            } else if tag == abi::TAG_ARRAY {
                report.arrays += 1;
                let size = self.read_u64(self.checked_off(off, 8)?)?;
                let capacity = self.read_u64(self.checked_off(off, 16)?)?;
                if size > capacity {
                    return Err(RegionError::DecodeShape {
                        offset: off,
                        reason: "array size > capacity",
                    });
                }
                // Charge the full capacity allocation (capacity * 8 bytes),
                // matching TAG_SCALAR_ARRAY and the shared engine (fln-abaz
                // finding 5), so spare capacity cannot extend past EOF unseen.
                let cap_bytes = capacity.checked_mul(8).ok_or(RegionError::DecodeShape {
                    offset: off,
                    reason: "array capacity overflows the address space",
                })?;
                self.read_bytes(self.checked_off(off, 24)?, cap_bytes)?;
                for i in 0..size {
                    stack.push(self.read_u64(self.checked_slot(off, 24, i)?)?);
                }
            } else if tag == abi::TAG_SCALAR_ARRAY {
                report.scalar_arrays += 1;
                let size = self.read_u64(self.checked_off(off, 8)?)?;
                let capacity = self.read_u64(self.checked_off(off, 16)?)?;
                if size > capacity {
                    return Err(RegionError::DecodeShape {
                        offset: off,
                        reason: "scalar-array size > capacity",
                    });
                }
                // `m_other` is the element size. Zero is not a Lean sarray:
                // the shared engine refuses it (FL-INV-07) and `.max(1)`
                // would silently charge the wrong extent.
                if other == 0 {
                    return Err(RegionError::DecodeShape {
                        offset: off,
                        reason: "scalar-array element size is 0",
                    });
                }
                // The allocation spans capacity * elem bytes, not `size` bytes —
                // charging only `size` let a payload run past EOF with a clean
                // verdict (fln-abaz finding 5).
                let elem = u64::from(other);
                let extent = capacity.checked_mul(elem).ok_or(RegionError::DecodeShape {
                    offset: off,
                    reason: "scalar-array extent overflows the address space",
                })?;
                self.read_bytes(self.checked_off(off, 24)?, extent)?;
            } else if tag == abi::TAG_STRING {
                report.strings += 1;
                self.check_string(off)?;
            } else if tag == abi::TAG_MPZ {
                report.mpz += 1;
                self.check_mpz(off)?;
            } else if tag == abi::TAG_THUNK {
                report.thunks += 1;
                for i in 0..2u64 {
                    let p = self.read_u64(self.checked_slot(off, 8, i)?)?;
                    if p != 0 {
                        stack.push(p);
                    }
                }
            } else if tag == abi::TAG_TASK {
                report.tasks += 1;
                let p = self.read_u64(self.checked_off(off, 8)?)?;
                if p != 0 {
                    stack.push(p);
                }
            } else if tag == abi::TAG_REF {
                report.refs += 1;
                stack.push(self.read_u64(self.checked_off(off, 8)?)?);
            } else if tag == abi::TAG_CLOSURE {
                return Err(RegionError::ClosureUnsupported { offset: off });
            } else {
                // External can never be compacted; StructArray is unused at
                // the pin; Promise/Reserved must not appear in module data.
                return Err(RegionError::ForbiddenTag { offset: off, tag });
            }
        }
        Ok(report)
    }

    pub(crate) fn check_string(&self, off: u64) -> RResult<()> {
        let size = self.read_u64(self.checked_off(off, 8)?)?;
        let capacity = self.read_u64(self.checked_off(off, 16)?)?;
        if size == 0 || size > capacity {
            return Err(RegionError::StringIntegrity {
                offset: off,
                reason: "size/capacity",
            });
        }
        // Pin `lean_string_object` (`lean.h:203-209`): `m_length` is the UTF-8
        // scalar count, the same field `lean_string_length` boxes. A mismatch
        // is a malformed object, not a different length convention.
        let stored_length = self.read_u64(self.checked_off(off, 24)?)?;
        let data_off = self.checked_off(off, 32)?;
        // Validate that the full declared capacity fits inside the region so
        // oversized slack cannot extend past EOF unseen (fln-abaz finding 5).
        let cap_bytes = self.read_bytes(data_off, capacity)?;
        let bytes = &cap_bytes[..size as usize];
        if bytes[bytes.len() - 1] != 0 {
            return Err(RegionError::StringIntegrity {
                offset: off,
                reason: "missing NUL terminator",
            });
        }
        let content = std::str::from_utf8(&bytes[..bytes.len() - 1]).map_err(|_| {
            RegionError::StringIntegrity {
                offset: off,
                reason: "invalid UTF-8",
            }
        })?;
        let scalars = u64::try_from(content.chars().count()).unwrap_or(u64::MAX);
        if stored_length != scalars {
            return Err(RegionError::StringIntegrity {
                offset: off,
                reason: "m_length is not the UTF-8 scalar count",
            });
        }
        Ok(())
    }

    pub(crate) fn check_mpz(&self, off: u64) -> RResult<()> {
        // GMP encoding (header flags bit 0 set at the pin): the mpz_object
        // carries {alloc: i32, size: i32, limbs: ptr}; the compactor copies
        // the limb array right after the object and rewrites the one pointer.
        // All three of the shared engine's laws are enforced here (fln-abaz
        // finding 6): limbs >= 1, _mp_alloc >= |_mp_size| in the UNSIGNED domain,
        // and the limb block INLINE immediately after the object — the last is
        // the one that stops an mpz from pointing its limbs into another object
        // and decoding foreign bytes as a number.
        let word = self.read_u64(self.checked_off(off, 8)?)?;
        let mpz_size = ((word >> 32) as u32) as i32;
        let limbs = mpz_size.unsigned_abs() as u64;
        let Ok(alloc) = u32::try_from((word as u32) as i32) else {
            return Err(RegionError::MpzIntegrity { offset: off });
        };
        if limbs == 0 || alloc < mpz_size.unsigned_abs() {
            return Err(RegionError::MpzIntegrity { offset: off });
        }
        let limb_ptr = self.read_u64(self.checked_off(off, 16)?)?;
        let limb_off = self
            .deref(limb_ptr)
            .map_err(|_| RegionError::MpzIntegrity { offset: off })?;
        let limb_bytes = limbs
            .checked_mul(8)
            .ok_or(RegionError::MpzIntegrity { offset: off })?;
        let inline_start = off
            .checked_add(24)
            .ok_or(RegionError::MpzIntegrity { offset: off })?;
        // The pin's compactor rewrites the pointer to the start of the
        // inline block. A mid-block address used to pass a range check;
        // `read_bytes(limb_off, limb_bytes)` then treated the next
        // object as this number.
        if limb_off != inline_start {
            return Err(RegionError::MpzIntegrity { offset: off });
        }
        self.read_bytes(limb_off, limb_bytes)
            .map_err(|_| RegionError::MpzIntegrity { offset: off })?;
        Ok(())
    }

    /// Read the sign and little-endian 64-bit limbs of a compacted GMP mpz
    /// object (limbs copied right after the object; one rewritten pointer).
    pub(crate) fn mpz_limbs(&self, off: u64) -> RResult<(bool, Vec<u64>)> {
        self.check_mpz(off)?;
        let word = self.read_u64(self.checked_off(off, 8)?)?;
        let mpz_size = ((word >> 32) as u32) as i32;
        let n = mpz_size.unsigned_abs() as u64;
        let limb_off = self.deref(self.read_u64(self.checked_off(off, 16)?)?)?;
        let mut limbs = Vec::with_capacity(n as usize);
        for i in 0..n {
            limbs.push(self.read_u64(self.checked_slot(limb_off, 0, i)?)?);
        }
        Ok((mpz_size < 0, limbs))
    }

    /// Byte-window alias used by the declaration decoder.
    pub(crate) fn read_bytes_at(&self, off: u64, len: u64) -> RResult<&'a [u8]> {
        self.read_bytes(off, len)
    }

    /// String-object reader used by the declaration decoder.
    pub(crate) fn read_string_at(&self, ptr: u64) -> RResult<String> {
        self.read_string_obj(ptr)
    }

    fn read_string_obj(&self, ptr: u64) -> RResult<String> {
        let off = self.deref(ptr)?;
        let (tag, _, _) = self.obj_header(off)?;
        if tag != abi::TAG_STRING {
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: "expected string object",
            });
        }
        self.check_string(off)?;
        let size = self.read_u64(self.checked_off(off, 8)?)?;
        let bytes = self.read_bytes(self.checked_off(off, 32)?, size)?;
        // check_string proved UTF-8; decode defensively anyway.
        match std::str::from_utf8(&bytes[..bytes.len() - 1]) {
            Ok(s) => Ok(s.to_owned()),
            Err(_) => Err(RegionError::StringIntegrity {
                offset: off,
                reason: "invalid UTF-8",
            }),
        }
    }

    /// Decode a `Name` chain (anonymous | str pre s | num pre i, each with a
    /// cached-hash scalar field) into dot-notation. Iterative on the `pre`
    /// chain; bounded by the budget to survive hostile self-references.
    fn read_name(&self, mut ptr: u64, budget: &mut DecodeBudget) -> RResult<Name> {
        let mut components: Vec<NameComponent> = Vec::new();
        loop {
            if ptr & 1 == 1 {
                // enum ctor without fields is boxed: Name.anonymous == box(0)
                if ptr >> 1 != 0 {
                    return Err(RegionError::DecodeShape {
                        offset: 0,
                        reason: "scalar Name not anonymous",
                    });
                }
                break;
            }
            budget.visit()?;
            let off = self.deref(ptr)?;
            let (tag, other, _) = self.obj_header(off)?;
            match tag {
                1 => {
                    // Name.str (pre : Name) (s : String) + cached hash scalar
                    if other != 2 {
                        return Err(RegionError::DecodeShape {
                            offset: off,
                            reason: "Name.str arity",
                        });
                    }
                    budget.visit()?;
                    let s = self.read_string_obj(self.read_u64(self.checked_off(off, 16)?)?)?;
                    components.push(NameComponent::Str(s));
                    ptr = self.read_u64(self.checked_off(off, 8)?)?;
                }
                2 => {
                    // Name.num (pre : Name) (i : Nat) + cached hash scalar
                    if other != 2 {
                        return Err(RegionError::DecodeShape {
                            offset: off,
                            reason: "Name.num arity",
                        });
                    }
                    let nat = self.read_u64(self.checked_off(off, 16)?)?;
                    let component = if nat & 1 == 1 {
                        nat >> 1
                    } else {
                        budget.visit()?;
                        let nat_off = self.deref(nat)?;
                        let (negative, limbs) = self.mpz_limbs(nat_off)?;
                        if negative || limbs.len() > 1 {
                            return Err(RegionError::DecodeShape {
                                offset: nat_off,
                                reason: "Name.num component exceeds u64",
                            });
                        }
                        limbs.first().copied().unwrap_or(0)
                    };
                    components.push(NameComponent::Num(component));
                    ptr = self.read_u64(self.checked_off(off, 8)?)?;
                }
                _ => {
                    return Err(RegionError::DecodeShape {
                        offset: off,
                        reason: "Name tag",
                    });
                }
            }
        }
        components.reverse();
        Ok(components
            .into_iter()
            .fold(Name::anonymous(), |name, component| match component {
                NameComponent::Str(value) => Name::str(name, value),
                NameComponent::Num(value) => Name::num(name, value),
            }))
    }

    /// The `constNames`/`constants` array views of the root `ModuleData`,
    /// as (file offset, length) pairs for the declaration decoder.
    /// Decode the CONTENTS of `ModuleData.extraConstNames`.
    ///
    /// [`Self::module_data`] reports this array only as a count
    /// ([`ModuleDataView::extra_const_names`]), so until now the one field of
    /// `ModuleData` that names declarations was the one field whose names the
    /// decoder threw away. The writer has always accepted them
    /// (`ModuleWriteInput::extra_const_names`), so the codec could emit a
    /// population it could not read back.
    ///
    /// WHAT THESE NAMES ARE, because it decides what may be built on them. The
    /// pin documents `extraConstNames` as "auxiliary declarations that are NOT
    /// in the mapping `constants`" — the code generator's own names, populated
    /// by `getIRExtraConstNames`. This field stores NAMES ONLY, never a
    /// `ConstantInfo`. That is a per-part distinction: a name listed here can
    /// also have a real declaration in another companion. The pinned
    /// `Init.Data.Array.QSort.Basic` chain has eight such overlaps, including
    /// `_private.Init.Data.Array.QSort.Basic.0.Array.qsort.sort`.
    ///
    /// So this decodes a real population the reader was dropping, and it is
    /// NOT a source of kernel dependencies: no `UnknownConstant` can be
    /// explained or repaired by it, because a name with no `ConstantInfo`
    /// cannot be admitted. Callers that need admissible declarations want
    /// `constNames`/`constants` instead — see `franken_lean-timy`.
    pub fn extra_const_names(&self, budget: WalkBudget) -> RResult<Vec<Name>> {
        let mut budget = DecodeBudget::new(budget);
        budget.visit()?;
        let root = self.root_ptr()?;
        if root & 1 == 1 {
            return Err(RegionError::RootShape {
                reason: "root is a scalar",
            });
        }
        let off = self.deref(root)?;
        let n_ptr_fields = format::MODULE_DATA_FIELDS
            .iter()
            .filter(|f| f.lean_type != "Bool")
            .count() as u8;
        let (tag, other, _) = self.obj_header(off)?;
        if tag != 0 || other != n_ptr_fields {
            return Err(RegionError::RootShape {
                reason: "root is not a ModuleData constructor",
            });
        }
        // extraConstNames is pointer field 3: imports, constNames, constants,
        // extraConstNames, entries.
        let (array_off, len) = self.decode_array_view(
            self.read_u64(self.checked_slot(off, 8, 3)?)?,
            "extraConstNames not an array",
            &mut budget,
        )?;
        let mut names = Vec::new();
        names
            .try_reserve_exact(usize::try_from(len).unwrap_or(usize::MAX))
            .map_err(|_| RegionError::DecodeShape {
                offset: array_off,
                reason: "extraConstNames length exceeds addressable storage",
            })?;
        for index in 0..len {
            names.push(self.read_name(
                self.read_u64(self.checked_slot(array_off, 24, index)?)?,
                &mut budget,
            )?);
        }
        Ok(names)
    }

    pub(crate) fn module_arrays(&self) -> RResult<ModuleArrays> {
        let n_ptr_fields = format::MODULE_DATA_FIELDS
            .iter()
            .filter(|f| f.lean_type != "Bool")
            .count() as u8;
        let root = self.root_ptr()?;
        if root & 1 == 1 {
            return Err(RegionError::RootShape {
                reason: "root is a scalar",
            });
        }
        let off = self.deref(root)?;
        let (tag, other, _) = self.obj_header(off)?;
        if tag != 0 || other != n_ptr_fields {
            return Err(RegionError::RootShape {
                reason: "root is not a ModuleData constructor",
            });
        }
        Ok(ModuleArrays {
            const_names: self.array_view(
                self.read_u64(self.checked_off(off, 16)?)?,
                "constNames not an array",
            )?,
            constants: self.array_view(
                self.read_u64(self.checked_off(off, 24)?)?,
                "constants not an array",
            )?,
        })
    }

    fn array_view(&self, ptr: u64, what: &'static str) -> RResult<(u64, u64)> {
        let off = self.deref(ptr)?;
        let (tag, _, _) = self.obj_header(off)?;
        if tag != abi::TAG_ARRAY {
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: what,
            });
        }
        let len = self.read_u64(self.checked_off(off, 8)?)?;
        let capacity = self.read_u64(self.checked_off(off, 16)?)?;
        // The walk already refuses size > capacity. This reader is the
        // ModuleData path; without the same law it would treat the next
        // object's bytes as extra elements whenever the file was long
        // enough to satisfy the size*8 charge below.
        if len > capacity {
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: "array size > capacity",
            });
        }
        // The length/capacity are attacker-controlled and must be proven to fit
        // BEFORE reaching a caller, because callers size allocations from them.
        // Charging `capacity * 8` (which dominates `len * 8`) also ensures
        // spare capacity cannot run past EOF unseen.
        let elements = capacity.checked_mul(8).ok_or(RegionError::DecodeShape {
            offset: off,
            reason: "array length overflows its element storage",
        })?;
        self.read_bytes(self.checked_off(off, 24)?, elements)?;
        Ok((off, len))
    }

    fn decode_array_view(
        &self,
        ptr: u64,
        what: &'static str,
        budget: &mut DecodeBudget,
    ) -> RResult<(u64, u64)> {
        budget.visit()?;
        self.array_view(ptr, what)
    }

    fn read_canonical_bool(&self, off: u64, reason: &'static str) -> RResult<bool> {
        match self.read_bytes(off, 1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(RegionError::DecodeShape {
                offset: off,
                reason,
            }),
        }
    }

    /// Capture each opaque extension entry as a standalone compacted region.
    /// The byte allowance is cumulative across entries, including shared graphs
    /// copied into separate payloads; failure exposes no partial block list.
    pub fn extension_payloads(
        &self,
        budget: WalkBudget,
        max_payload_bytes: usize,
    ) -> RResult<Vec<OpaqueExtensionBlock>> {
        self.selected_extension_payloads(budget, max_payload_bytes, |_| true)
            .map(|blocks| {
                blocks
                    .into_iter()
                    .map(|block| OpaqueExtensionBlock {
                        name: block.name,
                        entries: block.entries.expect("every extension block was selected"),
                    })
                    .collect()
            })
    }

    /// Audit every extension entry and retain exact payloads only for selected
    /// blocks. Omitted entries have the same byte charge and graph validation
    /// as full capture, including dependency objects and unreachable objects.
    /// The selector runs once per block; it changes neither order nor limits.
    pub fn selected_extension_payloads(
        &self,
        budget: WalkBudget,
        max_payload_bytes: usize,
        selected: impl Fn(&Name) -> bool,
    ) -> RResult<Vec<SelectedExtensionBlock>> {
        // Establish the complete ModuleData shape before interpreting fields.
        self.module_data(budget)?;
        self.walk(budget)?;
        let map_fault = |fault| {
            shared_fault(
                fault,
                self.payload_offset as u64,
                self.header.base_addr,
                self.bytes.len() as u64,
            )
        };
        let region = self.read_bytes(self.payload_offset as u64, self.payload_len as u64)?;
        let mut regions: Vec<_> = self
            .dependencies
            .iter()
            .map(|dependency| {
                (
                    &dependency.bytes[dependency.payload_offset
                        ..dependency.payload_offset + dependency.payload_len],
                    dependency.base_addr + dependency.payload_offset as u64,
                )
            })
            .collect();
        regions.push((region, self.header.base_addr + self.payload_offset as u64));
        let capture = fln_rt::region::SubgraphCapture::from_regions(&regions).map_err(|error| {
            if let Some(dependency) = self.dependencies.get(error.region) {
                // Dependency objects use absolute addresses in this view's
                // diagnostic coordinate space; local objects use file offsets.
                shared_fault(
                    error.fault,
                    dependency.base_addr + dependency.payload_offset as u64,
                    dependency.base_addr,
                    dependency
                        .base_addr
                        .saturating_add(dependency.bytes.len() as u64),
                )
            } else {
                map_fault(error.fault)
            }
        })?;
        let mut walk_budget = DecodeBudget::new(budget);
        let root = self.deref(self.root_ptr()?)?;
        let entries_index = format::MODULE_DATA_FIELDS
            .iter()
            .filter(|field| field.lean_type != "Bool")
            .position(|field| field.name == "entries")
            .ok_or(RegionError::RootShape {
                reason: "ModuleData contract lacks entries",
            })?;
        let (array, count) = self.decode_array_view(
            self.read_u64(self.checked_slot(root, 8, entries_index as u64)?)?,
            "entries not an array",
            &mut walk_budget,
        )?;
        let mut remaining = max_payload_bytes;
        let mut blocks = Vec::new();
        for index in 0..count {
            walk_budget.visit()?;
            let pair = self.deref(self.read_u64(self.checked_slot(array, 24, index)?)?)?;
            let name =
                self.read_name(self.read_u64(self.checked_off(pair, 8)?)?, &mut walk_budget)?;
            let (entries, length) = self.decode_array_view(
                self.read_u64(self.checked_off(pair, 16)?)?,
                "extension payload not an array",
                &mut walk_budget,
            )?;
            let entry_count = usize::try_from(length).map_err(|_| RegionError::DecodeShape {
                offset: entries,
                reason: "extension entry count does not fit the host address space",
            })?;
            let mut payloads = selected(&name).then(Vec::new);
            let before = remaining;
            for ordinal in 0..length {
                walk_budget.visit()?;
                let pointer = self.read_u64(self.checked_slot(entries, 24, ordinal)?)?;
                let map_capture_fault = |fault| match fault {
                    fln_rt::region::RegionFault::CaptureBudgetExhausted { required, .. } => {
                        RegionError::PayloadBudgetExhausted {
                            required: (max_payload_bytes - remaining).saturating_add(required),
                            budget: max_payload_bytes,
                        }
                    }
                    other => map_fault(other),
                };
                let bytes = if let Some(payloads) = &mut payloads {
                    let payload = capture
                        .capture(pointer, remaining)
                        .map_err(map_capture_fault)?;
                    let bytes = payload.len();
                    payloads.push(payload);
                    bytes
                } else {
                    capture
                        .captured_size(pointer, remaining)
                        .map_err(map_capture_fault)?
                };
                remaining -= bytes;
            }
            blocks.push(SelectedExtensionBlock {
                name,
                entries: payloads,
                entry_count,
                payload_bytes: before - remaining,
            });
        }
        Ok(blocks)
    }

    /// Decode the root `ModuleData` object per the generated wire order:
    /// pointer fields `imports, constNames, constants, extraConstNames,
    /// entries`, then the `isModule` scalar byte.
    fn parse_module_header_and_imports(
        &self,
        budget: &mut DecodeBudget,
    ) -> RResult<(u64, bool, Vec<ModuleImport>)> {
        let module_layout =
            constructor_layout(format::MODULE_DATA_FIELDS).ok_or(RegionError::RootShape {
                reason: "unsupported ModuleData contract layout",
            })?;
        budget.visit()?;
        let root = self.root_ptr()?;
        if root & 1 == 1 {
            return Err(RegionError::RootShape {
                reason: "root is a scalar",
            });
        }
        let off = self.deref(root)?;
        let (tag, other, cs_sz) = self.obj_header(off)?;
        if tag != 0 || other != module_layout.pointer_fields || cs_sz != module_layout.padded_bytes
        {
            return Err(RegionError::RootShape {
                reason: "root is not a ModuleData constructor",
            });
        }
        let field = |i: u64| self.read_u64(self.checked_slot(off, 8, i)?);
        let module_scalar_base =
            self.checked_off(off, field_size("base_addr") * (1 + u64::from(other)))?;
        let is_module_index = bool_scalar_index(format::MODULE_DATA_FIELDS, "isModule").ok_or(
            RegionError::RootShape {
                reason: "ModuleData contract lacks isModule",
            },
        )?;
        let is_module = self.read_canonical_bool(
            self.checked_off(module_scalar_base, is_module_index)?,
            "noncanonical ModuleData.isModule Bool",
        )?;

        // imports : Array Import — Import is a ctor with one Name pointer and
        // three scalar Bools (module, importAll, isExported, isMeta).
        let import_layout =
            constructor_layout(format::IMPORT_FIELDS).ok_or(RegionError::DecodeShape {
                offset: off,
                reason: "unsupported Import contract layout",
            })?;
        if import_layout.pointer_fields != 1 || import_layout.scalar_bytes != 3 {
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: "unsupported Import contract field inventory",
            });
        }
        let import_all_index = bool_scalar_index(format::IMPORT_FIELDS, "importAll").ok_or(
            RegionError::DecodeShape {
                offset: off,
                reason: "Import contract lacks importAll",
            },
        )?;
        let is_exported_index = bool_scalar_index(format::IMPORT_FIELDS, "isExported").ok_or(
            RegionError::DecodeShape {
                offset: off,
                reason: "Import contract lacks isExported",
            },
        )?;
        let is_meta_index =
            bool_scalar_index(format::IMPORT_FIELDS, "isMeta").ok_or(RegionError::DecodeShape {
                offset: off,
                reason: "Import contract lacks isMeta",
            })?;
        let (imp_off, imp_len) =
            self.decode_array_view(field(0)?, "imports not an array", budget)?;
        let mut imports = Vec::with_capacity(usize::try_from(imp_len).unwrap_or(0).min(1024));
        for i in 0..imp_len {
            budget.visit()?;
            let p = self.read_u64(self.checked_slot(imp_off, 24, i)?)?;
            let io = self.deref(p)?;
            let (itag, iother, ics_sz) = self.obj_header(io)?;
            if itag != 0
                || iother != import_layout.pointer_fields
                || ics_sz != import_layout.padded_bytes
            {
                return Err(RegionError::DecodeShape {
                    offset: io,
                    reason: "Import shape",
                });
            }
            let scalar_base =
                self.checked_off(io, field_size("base_addr") * (1 + u64::from(iother)))?;
            let module = self.read_name(self.read_u64(self.checked_off(io, 8)?)?, budget)?;
            let import_all = self.read_canonical_bool(
                self.checked_off(scalar_base, import_all_index)?,
                "noncanonical Import.importAll Bool",
            )?;
            let is_exported = self.read_canonical_bool(
                self.checked_off(scalar_base, is_exported_index)?,
                "noncanonical Import.isExported Bool",
            )?;
            let is_meta = self.read_canonical_bool(
                self.checked_off(scalar_base, is_meta_index)?,
                "noncanonical Import.isMeta Bool",
            )?;
            imports.push(ModuleImport {
                module,
                import_all,
                is_exported,
                is_meta,
            });
        }
        Ok((off, is_module, imports))
    }

    /// Decode ONLY `ModuleData.isModule` and `ModuleData.imports` plus array
    /// header sanity checks, skipping decoding 50K+ `constNames` strings and
    /// opaque `entries` during import-closure discovery.
    pub fn module_imports_only(&self, budget: WalkBudget) -> RResult<(bool, Vec<ModuleImport>)> {
        let mut budget = DecodeBudget::new(budget);
        let (off, is_module, imports) = self.parse_module_header_and_imports(&mut budget)?;
        let field = |i: u64| self.read_u64(self.checked_slot(off, 8, i)?);
        let (_, cn_len) =
            self.decode_array_view(field(1)?, "constNames not an array", &mut budget)?;
        let (_, constants) =
            self.decode_array_view(field(2)?, "constants not an array", &mut budget)?;
        let (_, _extra) =
            self.decode_array_view(field(3)?, "extraConstNames not an array", &mut budget)?;
        let (_, _en_len) =
            self.decode_array_view(field(4)?, "entries not an array", &mut budget)?;
        if cn_len != constants {
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: "constNames/constants length mismatch",
            });
        }
        Ok((is_module, imports))
    }

    pub fn module_data(&self, budget: WalkBudget) -> RResult<ModuleDataView> {
        let mut budget = DecodeBudget::new(budget);
        let (off, is_module, imports) = self.parse_module_header_and_imports(&mut budget)?;
        let field = |i: u64| self.read_u64(self.checked_slot(off, 8, i)?);

        let (cn_off, cn_len) =
            self.decode_array_view(field(1)?, "constNames not an array", &mut budget)?;
        let mut const_names = Vec::new();
        for i in 0..cn_len {
            const_names.push(
                self.read_name(
                    self.read_u64(self.checked_slot(cn_off, 24, i)?)?,
                    &mut budget,
                )?
                .to_display_string(),
            );
        }

        let (_, constants) =
            self.decode_array_view(field(2)?, "constants not an array", &mut budget)?;
        let (_, extra) =
            self.decode_array_view(field(3)?, "extraConstNames not an array", &mut budget)?;

        // entries : Array (Name × Array EnvExtensionEntry) — the pair is a
        // two-field ctor; payloads stay opaque (counted, never interpreted).
        let (en_off, en_len) =
            self.decode_array_view(field(4)?, "entries not an array", &mut budget)?;
        let mut extensions = Vec::new();
        for i in 0..en_len {
            budget.visit()?;
            let p = self.read_u64(self.checked_slot(en_off, 24, i)?)?;
            let po = self.deref(p)?;
            let (ptag, pother, _) = self.obj_header(po)?;
            if ptag != 0 || pother != 2 {
                return Err(RegionError::DecodeShape {
                    offset: po,
                    reason: "entries pair shape",
                });
            }
            let name = self
                .read_name(self.read_u64(self.checked_off(po, 8)?)?, &mut budget)?
                .to_display_string();
            let (_, payloads) = self.decode_array_view(
                self.read_u64(self.checked_off(po, 16)?)?,
                "extension payload not an array",
                &mut budget,
            )?;
            extensions.push(ExtensionBlock {
                name,
                entries: payloads,
            });
        }

        if cn_len != constants {
            // Environment.lean documents constNames as exactly the names of
            // `constants`; a mismatch is a malformed module, not a tolerance.
            return Err(RegionError::DecodeShape {
                offset: off,
                reason: "constNames/constants length mismatch",
            });
        }

        Ok(ModuleDataView {
            is_module,
            imports,
            const_names,
            constants,
            extra_const_names: extra,
            extensions,
        })
    }
}

/// Typed failure of the mmap-backed load path: the mapping layer's fault or
/// the codec's region fault, never a panic (FL-INV-07).
#[derive(Debug)]
pub enum MappedOleanError {
    /// The mmap/seal primitive failed.
    Map(MapError),
    /// The envelope or region content failed validation.
    Region(RegionError),
}

impl fmt::Display for MappedOleanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Map(e) => write!(f, "olean mapping: {e}"),
            Self::Region(e) => write!(f, "olean region: {e}"),
        }
    }
}

impl std::error::Error for MappedOleanError {}

/// An olean held open through the production mmap path — the fln-20n ×
/// fln-wgp seam (§6.4): the file is mapped privately via [`RegionMapping`]
/// (untouched pages stay page-cache-shared with every other consumer of the
/// same artifact — the PG-4/PG-6 mechanism), validated through the SHARED
/// engine (envelope parse + full-surface audit), then SEALED read-only, so
/// region hygiene holds while the view is live: hardened builds trap any
/// write. The by-value decoders run over the mapping unchanged — stored
/// pointers stay `base_addr`-relative because this path never relocates, so
/// a load never dirties a shared page.
pub struct MappedOlean {
    mapping: RegionMapping,
    header: OleanHeader,
    payload_offset: usize,
    payload_len: usize,
}

impl MappedOlean {
    /// Map, validate through the shared engine, and seal. Any failure
    /// releases the mapping (no half-open state).
    pub fn open(path: &Path) -> Result<MappedOlean, MappedOleanError> {
        let mut mapping = RegionMapping::map_file_private(path).map_err(MappedOleanError::Map)?;
        let (header, payload_offset, payload_len) = {
            let view = OleanView::parse(mapping.as_slice()).map_err(MappedOleanError::Region)?;
            view.shared_audit().map_err(MappedOleanError::Region)?;
            (view.header, view.payload_offset, view.payload_len)
        };
        mapping.seal().map_err(MappedOleanError::Map)?;
        Ok(MappedOlean {
            mapping,
            header,
            payload_offset,
            payload_len,
        })
    }

    pub fn header(&self) -> &OleanHeader {
        &self.header
    }

    pub fn len(&self) -> usize {
        self.mapping.len()
    }

    pub fn is_empty(&self) -> bool {
        self.mapping.is_empty()
    }

    /// The mapping is sealed by construction; exposed for hygiene asserts.
    pub fn is_sealed(&self) -> bool {
        self.mapping.is_sealed()
    }

    /// Borrow the by-value decoding view over the sealed mapping.
    pub fn view(&self) -> OleanView<'_> {
        OleanView {
            bytes: self.mapping.as_slice(),
            dependencies: Vec::new(),
            payload_offset: self.payload_offset,
            payload_len: self.payload_len,
            header: self.header.clone(),
        }
    }
}

/// Errors returned by [`SealedFileBytes::open_bounded`].
#[derive(Debug)]
pub enum SealedFileBytesError {
    Io(std::io::Error),
    NotRegularFile,
    TooLarge { observed: usize, limit: usize },
    Map(MapError),
}

/// Read-only, kernel-sealed private file mapping (`PROT_READ`) for zero-copy
/// `.olean` artifact loading without 150+ MB heap copies or teardown cost.
pub struct SealedFileBytes {
    mapping: Option<RegionMapping>,
}

impl SealedFileBytes {
    /// Map a regular file privately up to `max_bytes` and seal it read-only.
    /// Empty regular files return an empty slice without issuing `mmap`.
    pub fn open_bounded(path: &Path, max_bytes: usize) -> Result<Self, SealedFileBytesError> {
        let meta = std::fs::metadata(path).map_err(SealedFileBytesError::Io)?;
        if !meta.is_file() {
            return Err(SealedFileBytesError::NotRegularFile);
        }
        let observed = usize::try_from(meta.len()).unwrap_or(usize::MAX);
        if observed > max_bytes {
            return Err(SealedFileBytesError::TooLarge {
                observed,
                limit: max_bytes,
            });
        }
        if observed == 0 {
            return Ok(Self { mapping: None });
        }
        let mut mapping =
            RegionMapping::map_file_private(path).map_err(SealedFileBytesError::Map)?;
        if mapping.len() > max_bytes {
            return Err(SealedFileBytesError::TooLarge {
                observed: mapping.len(),
                limit: max_bytes,
            });
        }
        mapping.seal().map_err(SealedFileBytesError::Map)?;
        Ok(Self {
            mapping: Some(mapping),
        })
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.mapping.as_ref().map_or(&[], RegionMapping::as_slice)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }
}

impl AsRef<[u8]> for SealedFileBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl std::ops::Deref for SealedFileBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

#[cfg(test)]
mod dependency_address_dispatch_tests {
    use super::*;
    use crate::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

    const HASH: &str = "0123456789abcdef0123456789abcdef01234567";

    #[test]
    fn captured_name_batches_preserve_structure_and_bound_total_work() {
        let mut deep = Name::anonymous();
        for _ in 0..400 {
            deep = Name::str(deep, "part");
        }
        let names = vec![
            Name::anonymous(),
            Name::str(Name::anonymous(), "a.b"),
            Name::from_components(["a", "b"]),
            Name::num(Name::from_components(["numeric"]), 7),
            deep,
        ];
        let owned: Vec<_> = names
            .iter()
            .map(|name| fln_rt::region::compact(&fln_rt::convert::inject_name(name), 0).unwrap())
            .collect();
        let payloads: Vec<_> = owned.iter().map(Vec::as_slice).collect();
        let bytes = owned.iter().map(Vec::len).sum();
        let objects = payloads
            .iter()
            .map(|payload| fln_rt::region::audit(payload, 0).unwrap().objects)
            .sum();
        assert_eq!(
            decode_captured_names(
                &payloads,
                WalkBudget {
                    max_objects: objects
                },
                bytes
            )
            .unwrap(),
            names
        );
        assert!(matches!(
            decode_captured_names(
                &payloads,
                WalkBudget {
                    max_objects: objects - 1
                },
                bytes
            ),
            Err(CapturedNameError::Objects { .. })
        ));
        assert!(matches!(
            decode_captured_names(&payloads, WalkBudget::default(), bytes - 1),
            Err(CapturedNameError::Bytes { .. })
        ));
        let mut corrupt = owned[1].clone();
        corrupt[..8].copy_from_slice(&(u64::MAX - 1).to_le_bytes());
        assert!(matches!(
            decode_captured_names(&[&owned[0], &corrupt], WalkBudget::default(), bytes),
            Err(CapturedNameError::Region(_))
        ));
        assert_eq!(
            decode_captured_names(&payloads, WalkBudget::default(), bytes).unwrap(),
            names
        );
    }

    fn header(base_addr: u64) -> OleanWriteHeader<'static> {
        OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: "4.32.0",
            githash: HASH,
            base_addr,
        }
    }

    fn empty_module(base_addr: u64) -> Vec<u8> {
        encode_module(
            ModuleWriteInput {
                is_module: true,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            header(base_addr),
            WriteBudget::default(),
        )
        .expect("empty module encodes")
        .bytes
    }

    #[test]
    fn declaration_array_reuse_requires_both_arrays_and_the_same_backing_region() {
        let base = format::REGION_ALIGN as u64;
        let public = empty_module(base);
        let public_view = OleanView::parse(&public).expect("public view");
        let public_arrays = public_view.module_arrays().expect("public arrays");
        let original_server = empty_module(2 * base);
        let root = {
            let view = OleanView::parse(&original_server).expect("server view");
            view.deref(view.root_ptr().expect("root"))
                .expect("root offset") as usize
        };
        let slot = |field| {
            let index = format::MODULE_DATA_FIELDS
                .iter()
                .filter(|field| field.lean_type != "Bool")
                .position(|candidate| candidate.name == field)
                .expect("generated field");
            root + 8 * (index + 1)
        };

        // Equal empty arrays in another region still require their own decode.
        let server_view =
            OleanView::parse_with_dependencies(&original_server, &[&public]).expect("server view");
        assert!(
            !server_view
                .reuses_module_constant_arrays(&public_view)
                .unwrap()
        );

        let bindings = [
            (slot("constNames"), base + public_arrays.const_names.0),
            (slot("constants"), base + public_arrays.constants.0),
        ];
        for binding in &bindings {
            let mut server = original_server.clone();
            server[binding.0..binding.0 + 8].copy_from_slice(&binding.1.to_le_bytes());
            let view = OleanView::parse_with_dependencies(&server, &[&public]).unwrap();
            assert!(
                !view.reuses_module_constant_arrays(&public_view).unwrap(),
                "one shared array does not validate the other"
            );
        }

        let mut server = original_server.clone();
        for (slot, pointer) in bindings {
            server[slot..slot + 8].copy_from_slice(&pointer.to_le_bytes());
        }
        let server_view = OleanView::parse_with_dependencies(&server, &[&public]).unwrap();
        assert!(
            server_view
                .reuses_module_constant_arrays(&public_view)
                .unwrap()
        );
        let copied_public = public.clone();
        let copied_view = OleanView::parse(&copied_public).unwrap();
        assert!(
            !server_view
                .reuses_module_constant_arrays(&copied_view)
                .unwrap(),
            "equal stored addresses in a different allocation are not a reuse proof"
        );

        // Even unused dependencies make the earlier address space unsuitable
        // for the self-contained-region proof. Overlap is rejected at parsing.
        let other = empty_module(3 * base);
        let earlier_with_dependencies =
            OleanView::parse_with_dependencies(&public, &[&other]).unwrap();
        assert!(
            !server_view
                .reuses_module_constant_arrays(&earlier_with_dependencies)
                .unwrap()
        );
        assert!(OleanView::parse_with_dependencies(&server, &[&public, &copied_public]).is_err());

        // A minimal server whose root itself refers to the public ModuleData.
        // Mutating its public header can overlap an earlier object's address
        // while both declaration arrays still resolve to the earlier region.
        let mut root_only = original_server[..format::OLEAN_HEADER_SIZE + 8].to_vec();
        root_only[format::OLEAN_HEADER_SIZE..]
            .copy_from_slice(&public_view.root_ptr().unwrap().to_le_bytes());
        let mut view = OleanView::parse_with_dependencies(&root_only, &[&public]).unwrap();
        assert!(view.reuses_module_constant_arrays(&public_view).unwrap());
        view.header.base_addr = base;
        assert!(!view.reuses_module_constant_arrays(&public_view).unwrap());
    }

    #[test]
    fn companion_capture_faults_identify_the_dependency_object_address() {
        let base = format::REGION_ALIGN as u64;
        let mut public = empty_module(base);
        let private = empty_module(2 * base);
        assert!(
            OleanView::parse_with_dependencies(&private, &[&public])
                .unwrap()
                .extension_payloads(WalkBudget::default(), 1024)
                .unwrap()
                .is_empty()
        );
        // The dependency is unreachable from the private ModuleData, but the
        // capture index still validates every source object. Do not attribute
        // its bad reference count to the same offset in the private file.
        let object = format::OLEAN_HEADER_SIZE + 8;
        public[object..object + 4].copy_from_slice(&1i32.to_le_bytes());
        let error = OleanView::parse_with_dependencies(&private, &[&public])
            .unwrap()
            .extension_payloads(WalkBudget::default(), 1024)
            .unwrap_err();
        assert_eq!(
            OleanView::parse_with_dependencies(&private, &[&public])
                .unwrap()
                .selected_extension_payloads(WalkBudget::default(), 1024, |_| false)
                .unwrap_err(),
            error,
            "omitting all payloads still audits unreachable dependency objects"
        );
        assert!(
            matches!(error, RegionError::NonPersistentRc { offset, rc: 1 } if offset == base + object as u64)
        );
    }

    #[test]
    fn sidecar_reads_public_objects_through_dependency_address_space() {
        let public_base = format::REGION_ALIGN as u64;
        let sidecar_base = public_base * 2;
        let public = empty_module(public_base);
        let sidecar = empty_module(sidecar_base);
        let public_view = OleanView::parse(&public).expect("public");
        let stored_root = public_view.root_ptr().expect("public root word");
        assert!(
            stored_root >= sidecar.len() as u64,
            "non-colliding fixture requires the public address to sit above the sidecar file"
        );

        let sidecar_view =
            OleanView::parse_with_dependencies(&sidecar, &[&public]).expect("sidecar");
        let public_off = public_view.deref(stored_root).expect("public deref");
        let sidecar_off = sidecar_view.deref(stored_root).expect("sidecar deref");
        assert_eq!(
            public_view.obj_header(public_off).expect("public header"),
            sidecar_view
                .obj_header(sidecar_off)
                .expect("sidecar header")
        );
        sidecar_view
            .walk(WalkBudget::default())
            .expect("reachable walk");
    }

    /// The shared full-surface audit of a sidecar runs in the sidecar's real
    /// dependency address space: a stored pointer into the public region is in
    /// bounds there and only there, and nothing else about the law moves.
    #[test]
    fn sidecar_shared_audit_resolves_pointers_in_the_dependency_address_space() {
        let public_base = format::REGION_ALIGN as u64;
        let sidecar_base = public_base * 2;
        let public = empty_module(public_base);
        let public_view = OleanView::parse(&public).expect("public");
        let public_root = public_view.root_ptr().expect("public root word");
        let mut sidecar = empty_module(sidecar_base);
        let root_word = OleanView::parse(&sidecar).expect("sidecar").payload_offset;
        sidecar[root_word..root_word + 8].copy_from_slice(&public_root.to_le_bytes());

        assert!(
            matches!(
                OleanView::parse(&sidecar).unwrap().shared_audit(),
                Err(RegionError::PtrOutOfBounds { ptr, .. }) if ptr == public_root
            ),
            "standalone, the sidecar's pointer into the public region is out of bounds"
        );
        let chained = OleanView::parse_with_dependencies(&sidecar, &[&public]).expect("sidecar");
        let report = chained
            .shared_audit()
            .expect("in the dependency address space the same pointer is in bounds");
        assert_eq!(report.root, public_root);
        public_view
            .shared_audit()
            .expect("the dependency itself still audits standalone");

        let past_public = public_view
            .header
            .base_addr
            .checked_add((public_view.payload_offset + public_view.payload_len) as u64)
            .unwrap();
        sidecar[root_word..root_word + 8].copy_from_slice(&past_public.to_le_bytes());
        assert!(
            matches!(
                OleanView::parse_with_dependencies(&sidecar, &[&public])
                    .unwrap()
                    .shared_audit(),
                Err(RegionError::PtrOutOfBounds { ptr, .. }) if ptr == past_public
            ),
            "one word past the dependency payload is still out of bounds"
        );
    }

    #[test]
    fn sidecar_refuses_when_dependency_addresses_collide_with_file_offsets() {
        let public_base = format::REGION_ALIGN as u64;
        let sidecar_base = public_base * 2;
        let public = empty_module(public_base);
        let mut sidecar = empty_module(sidecar_base);
        let public_view = OleanView::parse(&public).expect("public");
        let stored_root = public_view.root_ptr().expect("public root word");
        // Grow the sidecar so its file-offset space swallows the public
        // object's compacted address. The previous dispatch
        // (`off >= sidecar.len()`) then treated that address as local and
        // read the padded bytes.
        sidecar.resize(stored_root as usize + 64, 0);
        let error = OleanView::parse_with_dependencies(&sidecar, &[&public])
            .expect_err("colliding address spaces must be refused");
        assert!(
            matches!(
                error,
                RegionError::DecodeShape {
                    reason: "dependency compacted addresses collide with local file offsets",
                    ..
                }
            ),
            "{error:?}"
        );
    }

    #[test]
    fn local_object_order_does_not_subtract_a_dependency_base() {
        let public_base = format::REGION_ALIGN as u64;
        let sidecar_base = public_base * 2;
        let public = empty_module(public_base);
        let sidecar = empty_module(sidecar_base);
        let sidecar_view =
            OleanView::parse_with_dependencies(&sidecar, &[&public]).expect("sidecar");
        let first = sidecar_view.payload_offset as u64;
        let second = first + 8;

        assert!(sidecar_view.object_precedes(first, second));
        assert!(!sidecar_view.object_precedes(second, first));
    }

    #[test]
    fn near_u64_max_dependency_object_returns_truncated_never_overflows() {
        // Place a valid 64 KiB-aligned dependency right below u64::MAX so an
        // object sits at 0xffff_ffff_ffff_fff0 (8 bytes before end). Before
        // checked offset arithmetic, `off + 16` in `read_name` panicked in
        // debug builds and wrapped around u64::MAX in release builds.
        let dep_base: u64 = 0xffff_ffff_ffff_0000;
        let mut dep = empty_module(dep_base);
        dep.resize(0xfff8, 0);
        // Write a Name.str header (rc=0, cs_sz=32, other=2, tag=1) at 0xfff0.
        let hdr_word: u64 = ((1u64 << 24) | (2u64 << 16) | 32u64) << 32;
        dep[0xfff0..0xfff8].copy_from_slice(&hdr_word.to_le_bytes());

        let sidecar = empty_module(format::REGION_ALIGN as u64 * 2);
        let view = OleanView::parse_with_dependencies(&sidecar, &[&dep]).expect("sidecar");
        let mut budget = DecodeBudget::new(WalkBudget::default());
        let err = view
            .read_name(0xffff_ffff_ffff_fff0, &mut budget)
            .expect_err("truncated Name.str near u64::MAX must refuse cleanly");
        assert!(
            matches!(err, RegionError::Truncated { .. }),
            "expected Truncated, got {err:?}"
        );
    }

    #[test]
    fn empty_array_and_string_with_capacity_past_eof_are_refused() {
        let base = format::REGION_ALIGN as u64;
        let mut module = empty_module(base);
        let view = OleanView::parse(&module).expect("valid empty module");
        let arrays = view.module_arrays().expect("arrays");
        // Corrupt the empty `constNames` array's capacity (offset +16) to a
        // huge value past EOF while keeping size == 0.
        let cap_off = (arrays.const_names.0 + 16) as usize;
        module[cap_off..cap_off + 8].copy_from_slice(&1_000_000u64.to_le_bytes());
        let corrupted = OleanView::parse(&module).expect("header still valid");
        assert!(
            corrupted.walk(WalkBudget::default()).is_err(),
            "walk must reject TAG_ARRAY whose capacity runs past EOF"
        );
        assert!(
            corrupted.module_arrays().is_err(),
            "array_view must reject TAG_ARRAY whose capacity runs past EOF"
        );

        // Also craft a TAG_STRING with valid size=1 (NUL) but capacity=1_000_000 past EOF.
        let mut str_mod = empty_module(base);
        let str_off = str_mod.len();
        let str_hdr: u64 = (u64::from(abi::TAG_STRING) << 24 | 1u64) << 32;
        str_mod.extend_from_slice(&str_hdr.to_le_bytes()); // header (rc=0)
        str_mod.extend_from_slice(&1u64.to_le_bytes()); // size = 1
        str_mod.extend_from_slice(&1_000_000u64.to_le_bytes()); // capacity past EOF
        str_mod.extend_from_slice(&0u64.to_le_bytes()); // m_length = 0 scalars
        str_mod.extend_from_slice(&[0u8; 8]); // NUL terminator + padding
        let str_view = OleanView::parse(&str_mod).expect("header valid");
        assert!(
            str_view.check_string(str_off as u64).is_err(),
            "check_string must reject TAG_STRING whose capacity runs past EOF"
        );
    }
}
