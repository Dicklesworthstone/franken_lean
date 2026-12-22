//! Marrow's compacted-region engine (bead fln-wgp, plan §6.4) — relocation,
//! structural audit, graph materialization, and region construction, all in
//! safe Rust over byte slices.
//!
//! The wire semantics mirror the pinned Reference exactly
//! (`vendor/lean4-src/src/runtime/compact.cpp`):
//!
//! * a region is `[root word][objects…]` — the compactor reserves the root
//!   word first, lays objects out in post-order (children before parents,
//!   `operator()`, compact.cpp:167-205), then patches the root;
//! * stored pointers are absolute against the header's `base_addr`; loading
//!   at `target` rewrites each by `target - base` (`region_reader::read`,
//!   compact.cpp:663-734), scalars (odd words) pass through untouched;
//! * per-category fixups: ctor/array/closure fix child slots; thunk, ref,
//!   task, promise fix exactly one slot (a thunk's `m_closure` is NOT fixed
//!   — the Reference leaves it, compact.cpp:622-625); scalar arrays and
//!   strings move without fixes; mpz relocates its inline limb pointer;
//!   external objects cannot appear (compact.cpp:194);
//! * object byte sizes: small-path categories carry their exact size in
//!   `m_cs_sz` (`lean_set_non_heap_header`, compact.cpp:238); big-path
//!   categories (array/sarray/string) store the sentinel `1` and compute
//!   from salient fields; every step advances by the size rounded up to 8
//!   (`region_reader::move`, compact.cpp:590-596).
//!
//! Everything is offset arithmetic over `&[u8]`/`&mut [u8]` — the engine
//! needs no unsafe. Malformed input yields a typed [`RegionFault`], never a
//! panic and never a silently-partial success (FL-INV-07), and every walk is
//! linear and budget-free by construction (one pass over the buffer, ≥ 8
//! bytes consumed per step, no recursion).
//!
//! The mmap primitive driving this engine at production addresses is
//! `fln_unsafe_region::mapping::RegionMapping`; the olean envelope subset
//! lives in the generated [`crate::region_contract`] partition.

use crate::abi;
use crate::obj::Obj;
use crate::region_contract as rc;
use std::collections::HashMap;

/// Envelope framings this shared reader actually implements. The generated
/// Envelope framings implemented by the shared reader. Closure objects inside
/// a v3 payload remain a separate, typed-unsupported runtime category until
/// the relocation table is wired into the object walk.
const OLEAN_READER_VERSIONS: &[u8] = &[2, 3];

/// Typed region failure. Payload-walk variants carry payload-relative offsets;
/// [`RegionFault::MalformedV3`] instead names the offending file-framing byte.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionFault {
    /// Payload shorter than the fixed envelope or a read past its end.
    Truncated { offset: usize, wanted: usize },
    /// Envelope magic differs from the generated contract's.
    BadMagic,
    /// Envelope version outside this reader's implemented framing set.
    UnsupportedVersion(u8),
    /// A v3 length-prefixed section is truncated or structurally incoherent.
    MalformedV3 { offset: usize, reason: &'static str },
    /// `base_addr` violates the contract's alignment law.
    MisalignedBase { base: u64 },
    /// Payload length is not a whole number of 8-byte words.
    RaggedPayload { len: usize },
    /// A compacted object whose reference count is not the persistent 0.
    NonPersistentRc { offset: usize, rc: i32 },
    /// A stored pointer resolves outside the region.
    PtrOutOfBounds { offset: usize, ptr: u64 },
    /// A stored pointer is not 8-byte aligned.
    MisalignedPtr { offset: usize, ptr: u64 },
    /// An object byte size that underruns its category minimum.
    BadObjectSize { offset: usize, size: usize },
    /// A tag that cannot appear in a compacted region.
    ForbiddenTag { offset: usize, tag: u8 },
    /// Closures cannot be relocated or materialized in slice 1 (their
    /// `m_fun` needs the library relocation table — plugin-door beads).
    ClosureUnsupported { offset: usize },
    /// String object violating its stored size/length/NUL/UTF-8 laws.
    StringIntegrity { offset: usize, reason: &'static str },
    /// Array object whose `m_size` is past `m_capacity`.
    ArrayIntegrity { offset: usize },
    /// Mpz object with an incoherent limb block.
    MpzIntegrity { offset: usize },
    /// The category is legal but this operation does not support it.
    UnsupportedCategory { tag: u8, operation: &'static str },
    /// Construction input exceeded a contract bound (ctor shape, size…).
    BuildShape { reason: &'static str },
    /// Lossless subgraph capture exceeded its caller's byte allowance.
    CaptureBudgetExhausted { required: usize, limit: usize },
}

impl std::fmt::Display for RegionFault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Truncated { offset, wanted } => {
                write!(f, "truncated at offset {offset} (wanted {wanted} bytes)")
            }
            Self::BadMagic => write!(f, "bad olean magic"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported olean version {v}"),
            Self::MalformedV3 { offset, reason } => {
                write!(f, "malformed olean v3 section at {offset}: {reason}")
            }
            Self::MisalignedBase { base } => write!(f, "misaligned base_addr {base:#x}"),
            Self::RaggedPayload { len } => write!(f, "payload length {len} not word-aligned"),
            Self::NonPersistentRc { offset, rc } => {
                write!(f, "object at {offset} has non-persistent rc {rc}")
            }
            Self::PtrOutOfBounds { offset, ptr } => {
                write!(f, "pointer {ptr:#x} at {offset} out of bounds")
            }
            Self::MisalignedPtr { offset, ptr } => {
                write!(f, "pointer {ptr:#x} at {offset} misaligned")
            }
            Self::BadObjectSize { offset, size } => {
                write!(f, "object at {offset} has impossible size {size}")
            }
            Self::ForbiddenTag { offset, tag } => write!(f, "forbidden tag {tag} at {offset}"),
            Self::ClosureUnsupported { offset } => {
                write!(f, "closure at {offset} needs the library relocation table")
            }
            Self::StringIntegrity { offset, reason } => {
                write!(f, "string at {offset}: {reason}")
            }
            Self::ArrayIntegrity { offset } => write!(f, "array at {offset} incoherent"),
            Self::MpzIntegrity { offset } => write!(f, "mpz at {offset} incoherent"),
            Self::UnsupportedCategory { tag, operation } => {
                write!(f, "category tag {tag} unsupported by {operation}")
            }
            Self::BuildShape { reason } => write!(f, "build shape: {reason}"),
            Self::CaptureBudgetExhausted { required, limit } => {
                write!(
                    f,
                    "subgraph capture requires {required} bytes, allowance is {limit}"
                )
            }
        }
    }
}

impl std::error::Error for RegionFault {}

type RResult<T> = Result<T, RegionFault>;

/// The parsed olean envelope: version, stored base, and payload bounds
/// (byte offsets into the FILE image).
///
/// Pointer-base law: the Reference maps the WHOLE FILE at `base_addr`
/// (header included), so stored pointers are file-relative addresses; the
/// payload's own pointer base is therefore `base_addr + payload_offset`
/// ([`payload_base`](Self::payload_base)) — pass THAT as `from` when
/// relocating the payload slice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OleanEnvelope {
    pub version: u8,
    pub base_addr: u64,
    pub payload_offset: usize,
    pub payload_len: usize,
}

fn checked_section_end(
    start: usize,
    len: usize,
    file_len: usize,
    reason: &'static str,
) -> RResult<usize> {
    let end = start.checked_add(len).ok_or(RegionFault::MalformedV3 {
        offset: start,
        reason,
    })?;
    if end > file_len {
        return Err(RegionFault::MalformedV3 {
            offset: start,
            reason,
        });
    }
    Ok(end)
}

fn read_v3_u32(file: &[u8], offset: usize, reason: &'static str) -> RResult<u32> {
    let end = checked_section_end(offset, size_of::<u32>(), file.len(), reason)?;
    Ok(u32::from_le_bytes(
        file[offset..end].try_into().expect("checked u32 width"),
    ))
}

fn read_v3_u64(file: &[u8], offset: usize, reason: &'static str) -> RResult<u64> {
    let end = checked_section_end(offset, size_of::<u64>(), file.len(), reason)?;
    Ok(u64::from_le_bytes(
        file[offset..end].try_into().expect("checked u64 width"),
    ))
}

impl OleanEnvelope {
    /// The pointer base of the payload slice (see the type docs).
    pub fn payload_base(&self) -> u64 {
        self.base_addr + self.payload_offset as u64
    }
}

fn header_field(name: &str) -> (usize, usize) {
    let f = rc::OLEAN_HEADER_FIELDS
        .iter()
        .find(|f| f.name == name)
        .expect("generated header table names the field");
    (f.offset, f.size)
}

/// Parse the olean envelope with the generated contract's layout.
pub fn parse_olean_envelope(file: &[u8]) -> RResult<OleanEnvelope> {
    if file.len() < rc::OLEAN_HEADER_SIZE {
        return Err(RegionFault::Truncated {
            offset: 0,
            wanted: rc::OLEAN_HEADER_SIZE,
        });
    }
    let (magic_off, magic_sz) = header_field("marker");
    if &file[magic_off..magic_off + magic_sz] != rc::OLEAN_MAGIC.as_slice() {
        return Err(RegionFault::BadMagic);
    }
    let (ver_off, _) = header_field("version");
    let version = file[ver_off];
    if !rc::OLEAN_ACCEPTED_VERSIONS.contains(&version) {
        return Err(RegionFault::UnsupportedVersion(version));
    }
    if !OLEAN_READER_VERSIONS.contains(&version) {
        return Err(RegionFault::UnsupportedVersion(version));
    }
    let (base_off, base_sz) = header_field("base_addr");
    let base_addr = u64::from_le_bytes(
        file[base_off..base_off + base_sz]
            .try_into()
            .expect("contract-sized field"),
    );
    if !(base_addr as usize).is_multiple_of(rc::REGION_ALIGN) {
        return Err(RegionFault::MisalignedBase { base: base_addr });
    }
    // The one envelope law the rest of the codec leans on: the payload's pointer
    // base plus the file's extent must fit a u64, or every base+offset add
    // downstream either panics (debug) or wraps into an address the audit then
    // cannot tell from a valid one (fln-abaz finding 3).
    let (data_off, _) = header_field("data");
    let extent = base_addr
        .checked_add(file.len() as u64)
        .ok_or(RegionFault::MisalignedBase { base: base_addr })?;
    let _ = extent;

    let (payload_offset, payload_len) = if version == 2 {
        (data_off, file.len() - data_off)
    } else {
        let word_size = base_sz;
        if word_size != size_of::<u64>() {
            return Err(RegionFault::MalformedV3 {
                offset: data_off,
                reason: "generated size_t width is unsupported",
            });
        }
        let data_size = usize::try_from(read_v3_u64(
            file,
            data_off,
            "missing or overflowing data-size prefix",
        )?)
        .map_err(|_| RegionFault::MalformedV3 {
            offset: data_off,
            reason: "data size does not fit the host address space",
        })?;
        let payload_offset = data_off
            .checked_add(word_size)
            .ok_or(RegionFault::MalformedV3 {
                offset: data_off,
                reason: "payload offset overflows",
            })?;
        let payload_end = checked_section_end(
            payload_offset,
            data_size,
            file.len(),
            "data section exceeds the file",
        )?;

        let closure_count = usize::try_from(read_v3_u32(
            file,
            payload_end,
            "missing closure-offset count",
        )?)
        .expect("u32 fits usize");
        let closure_table = payload_end + size_of::<u32>();
        let closure_bytes =
            closure_count
                .checked_mul(size_of::<u64>())
                .ok_or(RegionFault::MalformedV3 {
                    offset: closure_table,
                    reason: "closure-offset table size overflows",
                })?;
        let mut cursor = checked_section_end(
            closure_table,
            closure_bytes,
            file.len(),
            "closure-offset table exceeds the file",
        )?;
        for index in 0..closure_count {
            let offset = usize::try_from(read_v3_u64(
                file,
                closure_table + index * size_of::<u64>(),
                "truncated closure offset",
            )?)
            .map_err(|_| RegionFault::MalformedV3 {
                offset: closure_table + index * size_of::<u64>(),
                reason: "closure offset does not fit the host address space",
            })?;
            if !offset.is_multiple_of(size_of::<u64>())
                || offset
                    .checked_add(size_of::<u64>())
                    .is_none_or(|end| end > data_size)
            {
                return Err(RegionFault::MalformedV3 {
                    offset: closure_table + index * size_of::<u64>(),
                    reason: "closure m_fun offset is outside the data section",
                });
            }
        }

        let library_count = usize::try_from(read_v3_u32(
            file,
            cursor,
            "missing library-relocation count",
        )?)
        .expect("u32 fits usize");
        cursor += size_of::<u32>();
        for _ in 0..library_count {
            cursor = checked_section_end(
                cursor,
                word_size,
                file.len(),
                "truncated library base address",
            )?;
            let id_len = usize::try_from(read_v3_u32(
                file,
                cursor,
                "missing library identifier length",
            )?)
            .expect("u32 fits usize");
            cursor += size_of::<u32>();
            cursor = checked_section_end(
                cursor,
                id_len,
                file.len(),
                "library identifier exceeds the file",
            )?;
        }
        if cursor != file.len() {
            return Err(RegionFault::MalformedV3 {
                offset: cursor,
                reason: "trailing bytes follow the relocation table",
            });
        }
        (payload_offset, data_size)
    };
    Ok(OleanEnvelope {
        version,
        base_addr,
        payload_offset,
        payload_len,
    })
}

/// Relocation/audit report: one entry per completed walk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegionReport {
    /// Objects visited in the linear walk.
    pub objects: u64,
    /// Pointer fields rewritten (0 when `from == to`).
    pub pointers_fixed: u64,
    /// The root word after the walk (a `to`-based address or boxed scalar).
    pub root: u64,
    /// Payload bytes walked.
    pub bytes: usize,
}

// ---- little helpers over the byte buffer -----------------------------------

fn need(buf: &[u8], offset: usize, wanted: usize) -> RResult<()> {
    if offset.checked_add(wanted).is_none_or(|end| end > buf.len()) {
        return Err(RegionFault::Truncated { offset, wanted });
    }
    Ok(())
}

fn read_u64(buf: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(buf[offset..offset + 8].try_into().expect("bounds checked"))
}

fn write_u64(buf: &mut [u8], offset: usize, v: u64) {
    buf[offset..offset + 8].copy_from_slice(&v.to_le_bytes());
}

fn read_u32(buf: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(buf[offset..offset + 4].try_into().expect("bounds checked"))
}

fn read_i32(buf: &[u8], offset: usize) -> i32 {
    read_u32(buf, offset) as i32
}

fn is_scalar_word(v: u64) -> bool {
    v & 1 == 1
}

/// Raw payloads need word alignment and a non-wrapping address range, not the
/// larger mapping alignment of an olean envelope.
fn check_payload_base(base: u64, len: usize) -> RResult<()> {
    if !base.is_multiple_of(size_of::<u64>() as u64) {
        return Err(RegionFault::MisalignedBase { base });
    }
    base.checked_add(len as u64)
        .ok_or(RegionFault::BuildShape {
            reason: "region address range overflows",
        })?;
    Ok(())
}

fn round8(v: usize) -> usize {
    v.div_ceil(8) * 8
}

/// Loaded region header (byte offsets 0..8 of an object).
struct RHeader {
    rc: i32,
    cs_sz: u16,
    other: u8,
    tag: u8,
}

fn read_header(buf: &[u8], offset: usize) -> RHeader {
    RHeader {
        rc: read_i32(buf, offset),
        cs_sz: u16::from_le_bytes(buf[offset + 4..offset + 6].try_into().expect("bounds")),
        other: buf[offset + 6],
        tag: buf[offset + 7],
    }
}

// Fixed struct sizes on the certified LP64 layout, all asserted against the
// generated contract by the fln-unsafe-abi layout suite.
const HDR: usize = 8;
const ARRAY_FIXED: usize = 24; // header + m_size + m_capacity
const SARRAY_FIXED: usize = 24;
const STRING_FIXED: usize = 32; // header + size + capacity + length
const THUNK_SIZE: usize = 24;
const REF_SIZE: usize = 16;
const TASK_SIZE: usize = 24;
const PROMISE_SIZE: usize = 16;
const MPZ_FIXED: usize = 24; // header + _mp_alloc/_mp_size + limb ptr

/// One walked object: its payload span and the byte offsets (within the
/// payload) of every pointer word the Reference's reader would fix.
struct WalkStep {
    /// Total (unrounded) byte size of the object.
    size: usize,
    /// Child slots are consecutive words, even when some contain scalars.
    /// Carry the validated extent through the walk without allocating a list.
    ptr_fields: std::iter::StepBy<std::ops::Range<usize>>,
    /// Payload-relative offset of the mpz limb pointer, if any.
    limb_ptr: Option<usize>,
}

/// Decode one region object at `offset`, mirroring the reader's per-category
/// dispatch. Pure inspection — no writes.
fn walk_step(buf: &[u8], offset: usize) -> RResult<WalkStep> {
    need(buf, offset, HDR)?;
    let h = read_header(buf, offset);
    if h.rc != 0 {
        return Err(RegionFault::NonPersistentRc { offset, rc: h.rc });
    }
    let mut ptr_fields = 0..0;
    let mut limb_ptr = None;
    let size = if h.tag <= abi::TAG_MAX_CTOR_TAG {
        let size = usize::from(h.cs_sz);
        let min = HDR + 8 * usize::from(h.other);
        if size < min || !size.is_multiple_of(8) {
            return Err(RegionFault::BadObjectSize { offset, size });
        }
        need(buf, offset, size)?;
        ptr_fields = offset + HDR..offset + min;
        size
    } else if h.tag == abi::TAG_ARRAY {
        need(buf, offset, ARRAY_FIXED)?;
        let n =
            usize::try_from(read_u64(buf, offset + 8)).map_err(|_| RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            })?;
        let cap = usize::try_from(read_u64(buf, offset + 16)).map_err(|_| {
            RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            }
        })?;
        // The pinned compactor writes `m_capacity = m_size` for every array,
        // scalar array and string (compact.cpp:252, 264, 323). Capacity sets the
        // object's extent in this linear walk, so spare capacity would swallow the
        // objects after it unseen (bead `fln-fur.1`): it is refused, not skipped.
        if n != cap {
            return Err(RegionFault::BadObjectSize { offset, size: n });
        }
        let size = ARRAY_FIXED
            .checked_add(
                cap.checked_mul(8)
                    .ok_or(RegionFault::BadObjectSize { offset, size: cap })?,
            )
            .ok_or(RegionFault::BadObjectSize { offset, size: cap })?;
        need(buf, offset, size)?;
        ptr_fields = offset + ARRAY_FIXED..offset + size;
        size
    } else if h.tag == abi::TAG_SCALAR_ARRAY {
        need(buf, offset, SARRAY_FIXED)?;
        // `m_other` is the element size. Zero is not a Lean sarray: the
        // materializer would hit `Obj::mk_sarray`'s `elem_size > 0` assert
        // (FL-INV-07). Refuse here so audit/relocate/materialize agree.
        if h.other == 0 {
            return Err(RegionFault::BadObjectSize { offset, size: 0 });
        }
        let n =
            usize::try_from(read_u64(buf, offset + 8)).map_err(|_| RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            })?;
        let cap = usize::try_from(read_u64(buf, offset + 16)).map_err(|_| {
            RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            }
        })?;
        // The pinned compactor writes `m_capacity = m_size` for every array,
        // scalar array and string (compact.cpp:252, 264, 323). Capacity sets the
        // object's extent in this linear walk, so spare capacity would swallow the
        // objects after it unseen (bead `fln-fur.1`): it is refused, not skipped.
        if n != cap {
            return Err(RegionFault::BadObjectSize { offset, size: n });
        }
        let size = SARRAY_FIXED
            .checked_add(
                cap.checked_mul(usize::from(h.other))
                    .ok_or(RegionFault::BadObjectSize { offset, size: cap })?,
            )
            .ok_or(RegionFault::BadObjectSize { offset, size: cap })?;
        need(buf, offset, size)?;
        size
    } else if h.tag == abi::TAG_STRING {
        need(buf, offset, STRING_FIXED)?;
        let bytes =
            usize::try_from(read_u64(buf, offset + 8)).map_err(|_| RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            })?;
        let cap = usize::try_from(read_u64(buf, offset + 16)).map_err(|_| {
            RegionFault::BadObjectSize {
                offset,
                size: usize::MAX,
            }
        })?;
        // `m_capacity = m_size`, as the pinned compactor writes it (compact.cpp:264):
        // a larger capacity would extend the string over the objects after it.
        if bytes == 0 || bytes != cap {
            return Err(RegionFault::StringIntegrity {
                offset,
                reason: "size 0 or not equal to capacity",
            });
        }
        let size = STRING_FIXED
            .checked_add(cap)
            .ok_or(RegionFault::BadObjectSize { offset, size: cap })?;
        need(buf, offset, size)?;
        if buf[offset + STRING_FIXED + bytes - 1] != 0 {
            return Err(RegionFault::StringIntegrity {
                offset,
                reason: "missing NUL terminator",
            });
        }
        // Pin `lean_string_object`: `m_length` is the UTF-8 scalar count,
        // the same field `lean_string_length` boxes. Audit/relocate used
        // to check size and NUL only; a drifted `m_length` then passed
        // here and was boxed as a Nat by String.length.
        let payload = &buf[offset + STRING_FIXED..offset + STRING_FIXED + bytes - 1];
        let content = std::str::from_utf8(payload).map_err(|_| RegionFault::StringIntegrity {
            offset,
            reason: "invalid UTF-8",
        })?;
        let stored_length = read_u64(buf, offset + 24);
        let scalars = u64::try_from(content.chars().count()).unwrap_or(u64::MAX);
        if stored_length != scalars {
            return Err(RegionFault::StringIntegrity {
                offset,
                reason: "m_length is not the UTF-8 scalar count",
            });
        }
        size
    } else if h.tag == abi::TAG_CLOSURE {
        return Err(RegionFault::ClosureUnsupported { offset });
    } else if h.tag == abi::TAG_THUNK {
        need(buf, offset, THUNK_SIZE)?;
        // The Reference fixes only m_value (compact.cpp:622-625).
        ptr_fields = offset + 8..offset + 16;
        THUNK_SIZE
    } else if h.tag == abi::TAG_REF {
        need(buf, offset, REF_SIZE)?;
        ptr_fields = offset + 8..offset + 16;
        REF_SIZE
    } else if h.tag == abi::TAG_TASK {
        need(buf, offset, TASK_SIZE)?;
        ptr_fields = offset + 8..offset + 16;
        TASK_SIZE
    } else if h.tag == abi::TAG_PROMISE {
        need(buf, offset, PROMISE_SIZE)?;
        ptr_fields = offset + 8..offset + 16;
        PROMISE_SIZE
    } else if h.tag == abi::TAG_MPZ {
        need(buf, offset, MPZ_FIXED)?;
        let mp_size = read_i32(buf, offset + 12);
        let limbs = usize::try_from(mp_size.unsigned_abs()).expect("u32 fits usize");
        // Both fields are attacker-controlled bytes, so the `_mp_alloc >=
        // |_mp_size|` law is checked in the UNSIGNED domain: `i32::MIN.abs()`
        // panics on overflow (debug) or stays negative (release), and a
        // negative `_mp_alloc` is itself incoherent rather than a comparison
        // operand.
        let Ok(alloc) = u32::try_from(read_i32(buf, offset + 8)) else {
            return Err(RegionFault::MpzIntegrity { offset });
        };
        if limbs == 0 || alloc < mp_size.unsigned_abs() {
            return Err(RegionFault::MpzIntegrity { offset });
        }
        let size = MPZ_FIXED
            .checked_add(
                limbs
                    .checked_mul(8)
                    .ok_or(RegionFault::MpzIntegrity { offset })?,
            )
            .ok_or(RegionFault::MpzIntegrity { offset })?;
        need(buf, offset, size)?;
        limb_ptr = Some(offset + 16);
        size
    } else {
        return Err(RegionFault::ForbiddenTag { offset, tag: h.tag });
    };
    Ok(WalkStep {
        size,
        ptr_fields: ptr_fields.step_by(8),
        limb_ptr,
    })
}

/// The pointer-word law shared by [`relocate`] and [`audit`]: a scalar word
/// passes (`None`); a pointer must land inside the region, 8-byte aligned
/// (`Some(rel)`); anything else is the typed fault.
fn checked_rel(buf: &[u8], field: usize, from: u64, len: usize) -> RResult<Option<u64>> {
    let v = read_u64(buf, field);
    if is_scalar_word(v) {
        return Ok(None);
    }
    let rel = v.wrapping_sub(from);
    if rel >= len as u64 {
        return Err(RegionFault::PtrOutOfBounds {
            offset: field,
            ptr: v,
        });
    }
    if !rel.is_multiple_of(8) {
        return Err(RegionFault::MisalignedPtr {
            offset: field,
            ptr: v,
        });
    }
    Ok(Some(rel))
}

/// [`checked_rel`] widened for [`audit_with_dependencies`]: a pointer inside
/// the current payload is judged by [`checked_rel`] unchanged (so an empty
/// dependency list is exactly [`audit`]'s law), and only a pointer outside it
/// may instead land, word-aligned, inside one predecessor's payload.
fn checked_rel_with_dependencies(
    buf: &[u8],
    field: usize,
    base: u64,
    len: usize,
    dependencies: &[RegionDependency],
) -> RResult<()> {
    let v = read_u64(buf, field);
    if dependencies.is_empty() || is_scalar_word(v) || v.wrapping_sub(base) < len as u64 {
        return checked_rel(buf, field, base, len).map(|_| ());
    }
    for dependency in dependencies {
        let rel = v.wrapping_sub(dependency.base);
        if rel < dependency.len as u64 {
            if !rel.is_multiple_of(8) {
                return Err(RegionFault::MisalignedPtr {
                    offset: field,
                    ptr: v,
                });
            }
            return Ok(());
        }
    }
    Err(RegionFault::PtrOutOfBounds {
        offset: field,
        ptr: v,
    })
}

/// The dependency-list law of [`audit_with_dependencies`]: every predecessor
/// payload is word-aligned and non-empty, and no two address ranges — the
/// predecessors' and the current payload's — overlap, so a stored pointer can
/// resolve into at most one region.
fn validate_dependencies(base: u64, len: usize, dependencies: &[RegionDependency]) -> RResult<()> {
    if dependencies.is_empty() {
        return Ok(());
    }
    let mut ranges = Vec::with_capacity(dependencies.len() + 1);
    for dependency in dependencies {
        if !dependency.base.is_multiple_of(8) {
            return Err(RegionFault::MisalignedBase {
                base: dependency.base,
            });
        }
        if dependency.len == 0 || !dependency.len.is_multiple_of(8) {
            return Err(RegionFault::RaggedPayload {
                len: dependency.len,
            });
        }
        let end =
            dependency
                .base
                .checked_add(dependency.len as u64)
                .ok_or(RegionFault::BuildShape {
                    reason: "dependency region address range overflows",
                })?;
        ranges.push((dependency.base, end));
    }
    let end = base
        .checked_add(len as u64)
        .ok_or(RegionFault::BuildShape {
            reason: "region address range overflows",
        })?;
    ranges.push((base, end));
    ranges.sort_unstable();
    if ranges.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err(RegionFault::BuildShape {
            reason: "dependency region address ranges overlap",
        });
    }
    Ok(())
}

/// The mpz limb-pointer law shared by [`relocate`], [`audit`], and
/// [`materialize`]: the pin's compactor copies live limbs immediately
/// after the object and rewrites the one pointer to that address. A
/// pointer that is merely *somewhere* in the inline block used to
/// pass; reading `|_mp_size|` limbs from there then treated the next
/// object as this number. The only legal address is the start of the
/// inline block.
fn checked_limb_rel(
    buf: &[u8],
    field: usize,
    from: u64,
    offset: usize,
    _size: usize,
) -> RResult<u64> {
    let v = read_u64(buf, field);
    let rel = v.wrapping_sub(from);
    let inline_start = (offset + MPZ_FIXED) as u64;
    if rel != inline_start {
        return Err(RegionFault::MpzIntegrity { offset });
    }
    Ok(rel)
}

/// Rewrite one stored pointer word from `from`-based to `to`-based, with the
/// full bounds/alignment law. Scalar words pass through.
fn fix_word(
    buf: &mut [u8],
    field: usize,
    from: u64,
    to: u64,
    len: usize,
    fixed: &mut u64,
) -> RResult<()> {
    if let Some(rel) = checked_rel(buf, field, from, len)?
        && from != to
    {
        write_u64(buf, field, to.wrapping_add(rel));
        *fixed += 1;
    }
    Ok(())
}

/// Relocate (or, with `from == to`, audit) a region payload in place: the
/// root word, then the linear object walk with per-category fixups —
/// `region_reader::read` exactly. On success every stored pointer is a
/// `to`-based address within the payload and every object satisfied its
/// category laws; on fault the buffer may be partially rewritten and must be
/// discarded (the caller's mapping is CoW-private, so discarding is free).
pub fn relocate(buf: &mut [u8], from: u64, to: u64) -> RResult<RegionReport> {
    if !buf.len().is_multiple_of(8) {
        return Err(RegionFault::RaggedPayload { len: buf.len() });
    }
    need(buf, 0, 8)?;
    check_payload_base(from, buf.len())?;
    check_payload_base(to, buf.len())?;
    let len = buf.len();
    let mut fixed = 0u64;
    fix_word(buf, 0, from, to, len, &mut fixed)?;
    let mut offset = 8usize;
    let mut objects = 0u64;
    while offset < len {
        let step = walk_step(buf, offset)?;
        for field in step.ptr_fields {
            fix_word(buf, field, from, to, len, &mut fixed)?;
        }
        if let Some(field) = step.limb_ptr {
            // The limb pointer must land INSIDE this object's inline block.
            let rel = checked_limb_rel(buf, field, from, offset, step.size)?;
            if from != to {
                write_u64(buf, field, to.wrapping_add(rel));
                fixed += 1;
            }
        }
        objects += 1;
        offset += round8(step.size);
    }
    Ok(RegionReport {
        objects,
        pointers_fixed: fixed,
        root: read_u64(buf, 0),
        bytes: len,
    })
}

/// Read-only full-surface audit: exactly [`relocate`]'s walk and category
/// laws at `from == to`, over an immutable buffer — the entry the olean
/// codec runs on shared/sealed mappings where no mutable view exists (the
/// §6.4 shared-code-path law). `base` is the payload's current pointer
/// base; the report's `pointers_fixed` is always 0.
pub fn audit(buf: &[u8], base: u64) -> RResult<RegionReport> {
    audit_with_dependencies(buf, base, &[])
}

/// One earlier compacted region that a payload's stored pointers may name.
///
/// `base` is the absolute address of the dependency's payload (its root word,
/// not its file header) and `len` is the payload's byte length — the same pair
/// [`audit`] takes for the current region. The Reference writes a module-system
/// chain's `.olean.server` against the exported `.olean` region and
/// `.olean.private` against both, so their ordinary object pointers keep the
/// earlier regions' compacted addresses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegionDependency {
    pub base: u64,
    pub len: usize,
}

/// [`audit`] for one part of a multi-region image: the identical linear walk
/// and every object-local law over the current payload, where an ordinary
/// stored pointer may also resolve into one of `dependencies`.
///
/// Only the pointer-range law widens. A pointer into the current payload is
/// judged exactly as [`audit`] judges it; a pointer into a dependency must be
/// word-aligned relative to that dependency's base; anything else is
/// [`RegionFault::PtrOutOfBounds`]. Mpz limb pointers are object-local and
/// never resolve into a dependency. The dependencies themselves are not walked
/// here — each is audited as its own current region, against its own
/// predecessors.
///
/// The dependency list is input, so it is validated rather than trusted: a
/// misaligned base or ragged length is refused with the same faults [`audit`]
/// uses for the current region, and address ranges that overlap one another or
/// the current payload are refused as a build shape, mirroring
/// [`SubgraphCapture::from_regions`]. Supplied order is not an observable.
pub fn audit_with_dependencies(
    buf: &[u8],
    base: u64,
    dependencies: &[RegionDependency],
) -> RResult<RegionReport> {
    if !buf.len().is_multiple_of(8) {
        return Err(RegionFault::RaggedPayload { len: buf.len() });
    }
    need(buf, 0, 8)?;
    check_payload_base(base, buf.len())?;
    let len = buf.len();
    validate_dependencies(base, len, dependencies)?;
    checked_rel_with_dependencies(buf, 0, base, len, dependencies)?;
    let mut offset = 8usize;
    let mut objects = 0u64;
    while offset < len {
        let step = walk_step(buf, offset)?;
        for field in step.ptr_fields {
            checked_rel_with_dependencies(buf, field, base, len, dependencies)?;
        }
        if let Some(field) = step.limb_ptr {
            checked_limb_rel(buf, field, base, offset, step.size)?;
        }
        objects += 1;
        offset += round8(step.size);
    }
    Ok(RegionReport {
        objects,
        pointers_fixed: 0,
        root: read_u64(buf, 0),
        bytes: len,
    })
}

/// An indexed, validated compacted region for lossless opaque-entry capture.
/// The index is shared across entries; it never materializes or interprets them.
pub struct SubgraphCapture<'a> {
    regions: Vec<(&'a [u8], u64)>,
    objects: Vec<CaptureObject>,
    // Store validated (field offset, child index) pairs in walk order.
    // Most objects have few edges, so allocating a Vec for each costs more
    // than the edges themselves on full import closures.
    pointers: Vec<(usize, usize)>,
    // Sorted by address for lookup. Ordinals still follow dependency order.
    addresses: Vec<CaptureRegionIndex>,
}

struct CaptureRegionIndex {
    base: u64,
    blocks: Vec<ObjectStarts>,
}

/// One bit per aligned word, plus the ordinal of the first object in the
/// block. The input walk visits starts in ascending offset order, so the
/// number of lower set bits gives the ordinal within the block.
#[derive(Clone, Copy, Default)]
struct ObjectStarts {
    first: usize,
    bits: u64,
}

impl CaptureRegionIndex {
    const WORDS: usize = u64::BITS as usize;

    fn insert(&mut self, offset: usize, index: usize) {
        let word = offset / 8;
        let block = &mut self.blocks[word / Self::WORDS];
        if block.bits == 0 {
            block.first = index;
        }
        block.bits |= 1 << (word % Self::WORDS);
    }

    fn lookup(regions: &[Self], pointer: u64) -> Option<usize> {
        if !pointer.is_multiple_of(8) {
            return None;
        }
        let end = regions.partition_point(|r| r.base <= pointer);
        let region = regions[..end].last()?;
        let word = usize::try_from((pointer - region.base) / 8).ok()?;
        let block = region.blocks.get(word / Self::WORDS)?;
        let bit = 1_u64 << (word % Self::WORDS);
        // Unvisited objects, gaps and unused bits in the tail remain zero.
        if block.bits & bit == 0 {
            return None;
        }
        Some(block.first + (block.bits & (bit - 1)).count_ones() as usize)
    }
}

struct CaptureObject {
    region: usize,
    offset: usize,
    /// The validated, word-rounded byte extent.
    size: usize,
    /// This object's non-scalar fields in SubgraphCapture::pointers.
    pointers: std::ops::Range<usize>,
    limb_ptr: Option<usize>,
}

/// A capture-index failure with its position in the supplied region list.
/// Offsets in `fault` are relative to that region's payload, not the last part.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureRegionFault {
    pub region: usize,
    pub fault: RegionFault,
}

impl std::fmt::Display for CaptureRegionFault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "capture region {}: {}", self.region, self.fault)
    }
}

impl std::error::Error for CaptureRegionFault {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.fault)
    }
}

impl<'a> SubgraphCapture<'a> {
    /// Validate object boundaries and the compactor's children-before-parent law.
    pub fn new(bytes: &'a [u8], base: u64) -> RResult<Self> {
        Self::from_regions(&[(bytes, base)]).map_err(|error| error.fault)
    }

    /// Index disjoint regions in dependency/load order. Each region may point
    /// only to earlier objects in itself or in preceding regions. Address order
    /// is irrelevant: canonical output follows load order and object offsets.
    /// Every pair contains payload bytes (including the root word) and the
    /// absolute address of those bytes, without an `.olean` envelope.
    pub fn from_regions(regions: &[(&'a [u8], u64)]) -> Result<Self, CaptureRegionFault> {
        let mut ranges = Vec::new();
        for (region, &(bytes, base)) in regions.iter().enumerate() {
            let source = |fault| CaptureRegionFault { region, fault };
            if !base.is_multiple_of(8) || base.checked_add(bytes.len() as u64).is_none() {
                return Err(source(RegionFault::MisalignedBase { base }));
            }
            if !bytes.len().is_multiple_of(8) {
                return Err(source(RegionFault::RaggedPayload { len: bytes.len() }));
            }
            need(bytes, 0, 8).map_err(source)?;
            ranges.push((base, base + bytes.len() as u64, region));
        }
        ranges.sort_unstable();
        if let Some(pair) = ranges.windows(2).find(|pair| pair[0].1 > pair[1].0) {
            return Err(CaptureRegionFault {
                region: pair[1].2,
                fault: RegionFault::BuildShape {
                    reason: "capture region address ranges overlap",
                },
            });
        }
        let mut objects = Vec::new();
        let mut pointers = Vec::new();
        let mut addresses: Vec<_> = ranges
            .iter()
            .map(|&(base, _, _)| CaptureRegionIndex {
                base,
                blocks: Vec::new(),
            })
            .collect();
        for (region, &(bytes, base)) in regions.iter().enumerate() {
            let source = |fault| CaptureRegionFault { region, fault };
            let slot = addresses.partition_point(|r| r.base < base);
            let blocks = (bytes.len() / 8).div_ceil(CaptureRegionIndex::WORDS);
            addresses[slot].blocks = vec![ObjectStarts::default(); blocks];
            let mut offset = 8;
            while offset < bytes.len() {
                let step = walk_step(bytes, offset).map_err(source)?;
                need(bytes, offset, round8(step.size)).map_err(source)?;
                let first_pointer = pointers.len();
                for field in step.ptr_fields {
                    let pointer = read_u64(bytes, field);
                    if is_scalar_word(pointer) {
                        continue;
                    }
                    if !pointer.is_multiple_of(8) {
                        return Err(source(RegionFault::MisalignedPtr {
                            offset: field,
                            ptr: pointer,
                        }));
                    }
                    let child =
                        CaptureRegionIndex::lookup(&addresses, pointer).ok_or_else(|| {
                            source(RegionFault::PtrOutOfBounds {
                                offset: field,
                                ptr: pointer,
                            })
                        })?;
                    pointers.push((field, child));
                }
                if let Some(field) = step.limb_ptr {
                    checked_limb_rel(bytes, field, base, offset, step.size).map_err(source)?;
                }
                let size = round8(step.size);
                // Publish only after validating all outgoing edges. Self and
                // forward references must fail just like interior pointers.
                addresses[slot].insert(offset, objects.len());
                objects.push(CaptureObject {
                    region,
                    offset,
                    size,
                    pointers: first_pointer..pointers.len(),
                    limb_ptr: step.limb_ptr,
                });
                offset += size;
            }
        }
        Ok(Self {
            regions: regions.to_vec(),
            objects,
            pointers,
            addresses,
        })
    }

    /// Copy precisely the objects reachable from `root`, retaining sharing,
    /// object/scalar bytes and entry identity. Only addresses change: the output
    /// is a standalone region at base zero. Padding is retained verbatim.
    /// Unknown categories and invalid child pointers are refused by the shared
    /// reader; an exhausted allowance never returns a partial payload.
    pub fn capture(&self, root: u64, max_bytes: usize) -> RResult<Vec<u8>> {
        let (reachable, total) = self.reachable_objects(root, max_bytes)?;
        if is_scalar_word(root) {
            return Ok(root.to_le_bytes().to_vec());
        }
        let mut output = Vec::with_capacity(total);
        output.extend_from_slice(&[0; 8]);
        let mut relocated = HashMap::new();
        for index in reachable {
            let object = &self.objects[index];
            let offset = object.offset;
            let bytes = self.regions[object.region].0;
            let new_offset = output.len();
            output.extend_from_slice(&bytes[offset..offset + object.size]);
            for &(field, child) in &self.pointers[object.pointers.clone()] {
                // Construction established strict post-order, and reachability
                // included every child. Still refuse a broken join.
                let target =
                    relocated
                        .get(&child)
                        .copied()
                        .ok_or_else(|| RegionFault::PtrOutOfBounds {
                            offset: field,
                            ptr: read_u64(bytes, field),
                        })?;
                write_u64(&mut output, new_offset + field - offset, target);
            }
            if let Some(field) = object.limb_ptr {
                write_u64(
                    &mut output,
                    new_offset + field - offset,
                    (new_offset + MPZ_FIXED) as u64,
                );
            }
            relocated.insert(index, new_offset as u64);
        }
        let root_offset = CaptureRegionIndex::lookup(&self.addresses, root)
            .and_then(|index| relocated.get(&index))
            .ok_or(RegionFault::PtrOutOfBounds {
                offset: 0,
                ptr: root,
            })?;
        write_u64(&mut output, 0, *root_offset);
        Ok(output)
    }

    /// The exact byte length [`Self::capture`] would produce, with the same
    /// reachable-object traversal and allowance. The complete source regions
    /// were validated when this index was constructed. No payload is copied or
    /// relocated, so callers can charge uninterpreted entries without retaining
    /// their object bytes.
    pub fn captured_size(&self, root: u64, max_bytes: usize) -> RResult<usize> {
        self.reachable_objects(root, max_bytes)
            .map(|(_, total)| total)
    }

    fn reachable_objects(
        &self,
        root: u64,
        max_bytes: usize,
    ) -> RResult<(std::collections::BTreeSet<usize>, usize)> {
        if max_bytes < 8 {
            return Err(RegionFault::CaptureBudgetExhausted {
                required: 8,
                limit: max_bytes,
            });
        }
        if is_scalar_word(root) {
            return Ok((std::collections::BTreeSet::new(), 8));
        }
        let root_index = CaptureRegionIndex::lookup(&self.addresses, root).ok_or(
            RegionFault::PtrOutOfBounds {
                offset: 0,
                ptr: root,
            },
        )?;
        let mut pending = vec![root_index];
        let mut reachable = std::collections::BTreeSet::new();
        let mut total = 8usize;
        while let Some(index) = pending.pop() {
            if !reachable.insert(index) {
                continue;
            }
            let object = &self.objects[index];
            let required = total.saturating_add(object.size);
            if required > max_bytes {
                return Err(RegionFault::CaptureBudgetExhausted {
                    required,
                    limit: max_bytes,
                });
            }
            total = required;
            pending.extend(
                self.pointers[object.pointers.clone()]
                    .iter()
                    .map(|&(_, child)| child),
            );
        }
        Ok((reachable, total))
    }
}

/// Canonical relocation-invariant digest: FNV-1a over the linear object
/// stream with every pointer normalized to its region-relative offset. Two
/// loads of one region at different addresses digest identically — the
/// relocate-or-copy proof. `base` is the payload's CURRENT pointer base.
pub fn canonical_digest(buf: &[u8], base: u64) -> RResult<u64> {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x100_0000_01b3;
    let mut hash = OFFSET_BASIS;
    let mut eat = |bytes: &[u8]| {
        for b in bytes {
            hash ^= u64::from(*b);
            hash = hash.wrapping_mul(PRIME);
        }
    };
    if !buf.len().is_multiple_of(8) {
        return Err(RegionFault::RaggedPayload { len: buf.len() });
    }
    need(buf, 0, 8)?;
    check_payload_base(base, buf.len())?;
    let norm = |v: u64| {
        if is_scalar_word(v) {
            v
        } else {
            v.wrapping_sub(base)
        }
    };
    eat(&norm(read_u64(buf, 0)).to_le_bytes());
    let mut offset = 8usize;
    while offset < buf.len() {
        let step = walk_step(buf, offset)?;
        let mut cursor = offset;
        // Child slots are ordered. Only mpz has a limb pointer, and it
        // has no child slots, so the combined iterator is ordered too.
        for field in step.ptr_fields.chain(step.limb_ptr) {
            eat(&buf[cursor..field]);
            eat(&norm(read_u64(buf, field)).to_le_bytes());
            cursor = field + 8;
        }
        eat(&buf[cursor..offset + step.size]);
        offset += round8(step.size);
    }
    Ok(hash)
}

/// Materialize the region graph as live CompatHeap objects, sharing
/// preserved via an offset memo (region offsets ARE object identity). The
/// payload must already be relocated to `base`.
///
/// The walk is one LINEAR pass exploiting the writer's post-order law:
/// children are compacted before their parents, so every child pointer
/// refers to a strictly earlier offset (`object_compactor::operator()`).
/// A forward or self pointer is therefore a hostile input, reported as a
/// typed fault — which is also the termination proof (offsets strictly
/// increase, each object is built exactly once).
pub fn materialize(buf: &[u8], base: u64) -> RResult<Obj> {
    if !buf.len().is_multiple_of(8) {
        return Err(RegionFault::RaggedPayload { len: buf.len() });
    }
    need(buf, 0, 8)?;
    check_payload_base(base, buf.len())?;
    let root_word = read_u64(buf, 0);
    if is_scalar_word(root_word) {
        return Ok(Obj::mk_nat(usize::try_from(root_word >> 1).expect("word")));
    }

    let mut memo: HashMap<usize, Obj> = HashMap::new();
    // Resolve a child word to an already-built Obj (post-order law: the
    // child's offset must be strictly below the current object's).
    let child_of =
        |memo: &HashMap<usize, Obj>, v: u64, at: usize, current: usize| -> RResult<Obj> {
            if is_scalar_word(v) {
                return Ok(Obj::mk_nat(usize::try_from(v >> 1).expect("word")));
            }
            let rel = v.wrapping_sub(base);
            if rel >= buf.len() as u64 || !rel.is_multiple_of(8) {
                return Err(RegionFault::PtrOutOfBounds { offset: at, ptr: v });
            }
            let off = usize::try_from(rel).expect("bounded by len");
            match memo.get(&off) {
                Some(o) if off < current => Ok(o.clone_ref()),
                _ => Err(RegionFault::PtrOutOfBounds { offset: at, ptr: v }),
            }
        };

    let mut off = 8usize;
    while off < buf.len() {
        let step = walk_step(buf, off)?;
        let h = read_header(buf, off);
        let mut children: Vec<Obj> = Vec::with_capacity(step.ptr_fields.len());
        for field in step.ptr_fields {
            children.push(child_of(&memo, read_u64(buf, field), field, off)?);
        }
        let built = if h.tag <= abi::TAG_MAX_CTOR_TAG {
            let n = usize::from(h.other);
            let scalar = &buf[off + HDR + 8 * n..off + step.size];
            if scalar.len() >= 1024 {
                return Err(RegionFault::BuildShape {
                    reason: "ctor scalar area exceeds the contract maximum",
                });
            }
            Obj::mk_ctor(h.tag, children, scalar)
        } else if h.tag == abi::TAG_ARRAY {
            Obj::mk_array(children)
        } else if h.tag == abi::TAG_SCALAR_ARRAY {
            let n = usize::try_from(read_u64(buf, off + 8)).expect("validated");
            let elem = usize::from(h.other);
            Obj::mk_sarray(
                h.other,
                &buf[off + SARRAY_FIXED..off + SARRAY_FIXED + n * elem],
            )
        } else if h.tag == abi::TAG_STRING {
            let bytes = usize::try_from(read_u64(buf, off + 8)).expect("validated");
            let data = &buf[off + STRING_FIXED..off + STRING_FIXED + bytes - 1];
            let s = std::str::from_utf8(data).map_err(|_| RegionFault::StringIntegrity {
                offset: off,
                reason: "invalid UTF-8",
            })?;
            Obj::mk_string(s)
        } else if h.tag == abi::TAG_THUNK {
            Obj::mk_thunk_value(children.pop().expect("one fixed slot"))
        } else if h.tag == abi::TAG_REF {
            Obj::mk_ref(children.pop().expect("one fixed slot"))
        } else if h.tag == abi::TAG_TASK {
            Obj::mk_task_pure(children.pop().expect("one fixed slot"))
        } else if h.tag == abi::TAG_PROMISE {
            let child = children.pop().expect("one fixed slot");
            if child.obj_tag() != usize::from(abi::TAG_TASK) {
                return Err(RegionFault::BuildShape {
                    reason: "promise result is not a task",
                });
            }
            Obj::mk_promise(child)
        } else if h.tag == abi::TAG_MPZ {
            // `walk_step` proved alloc/size coherence and the inline
            // extent. It does not see `base`, so the limb POINTER is
            // this reader's job. Audit already refused a foreign or
            // mid-block pointer; materialize used to ignore it and
            // always copy from `off + MPZ_FIXED`.
            checked_limb_rel(buf, off + 16, base, off, step.size)?;
            let mp_size = read_i32(buf, off + 12);
            let limbs = usize::try_from(mp_size.unsigned_abs()).expect("u32");
            let mut vals = Vec::with_capacity(limbs);
            for i in 0..limbs {
                vals.push(read_u64(buf, off + MPZ_FIXED + 8 * i));
            }
            Obj::mk_mpz(&vals, mp_size < 0)
        } else {
            return Err(RegionFault::UnsupportedCategory {
                tag: h.tag,
                operation: "materialize",
            });
        };
        memo.insert(off, built);
        off += round8(step.size);
    }
    // The root points at one of the walked objects (usually the last).
    let rel = root_word.wrapping_sub(base);
    let root_off = usize::try_from(rel).map_err(|_| RegionFault::PtrOutOfBounds {
        offset: 0,
        ptr: root_word,
    })?;
    memo.get(&root_off)
        .map(Obj::clone_ref)
        .ok_or(RegionFault::PtrOutOfBounds {
            offset: 0,
            ptr: root_word,
        })
}

// Only the compactor's own live object identities enter this table. Fold
// high bits down so aligned allocations also spread across the low buckets.
// Full token equality decides sharing. Never iterate this map to emit data.
#[derive(Default)]
struct IdentityHasher(u64);

impl std::hash::Hasher for IdentityHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write_usize(&mut self, token: usize) {
        let word = (self.0 ^ token as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.0 = word ^ (word >> 32);
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_usize(usize::from(byte));
        }
    }
}

type ObjectOffsets = HashMap<usize, u64, std::hash::BuildHasherDefault<IdentityHasher>>;

/// Compact a live object graph into region bytes against `base` — the
/// writer half of the shared code path (`object_compactor`): root word
/// reserved first, objects in post-order (children before parents), sharing
/// preserved via identity, headers in the persistent non-heap form, padding
/// zeroed. Slice-1 categories: scalars, ctors, arrays, strings, and mpz —
/// the shapes real pinned-toolchain regions contain (G0-1 item 11); the
/// cell categories (thunk/ref/task, no live read view yet), scalar arrays
/// (same), and closures (no library table) are typed-unsupported.
pub fn compact(root: &Obj, base: u64) -> RResult<Vec<u8>> {
    check_payload_base(base, size_of::<u64>())?;
    let mut out = vec![0u8; 8];
    let mut memo = ObjectOffsets::default();

    // The Reference's retry loop (`object_compactor::operator()`): an object
    // stays on the stack until every heap child is already compacted, so a
    // child shared by two parents is emitted exactly once and always before
    // either parent. Termination: handle-built graphs are structurally
    // acyclic (constructors consume their children), each object is emitted
    // once, and a retry only runs after new children enter the memo.
    let mut stack: Vec<Obj> = vec![root.clone_ref()];
    // One attempt's constructor or array slots, bounded by the widest object.
    // A retry discards the partial words and reads the slots afresh.
    let mut child_words = Vec::new();
    while let Some(o) = stack.last() {
        if o.is_scalar() || memo.contains_key(&o.identity_token()) {
            stack.pop();
            continue;
        }
        let o = o.clone_ref();
        let tag = o.header().tag;
        let depth = stack.len();
        child_words.clear();
        let mut resolve_slot = |child: Obj| {
            let word = if child.is_scalar() {
                ((child.unbox() as u64) << 1) | 1
            } else if let Some(&offset) = memo.get(&child.identity_token()) {
                base.wrapping_add(offset)
            } else {
                // Push every miss in slot order, including repeated children.
                // The stack still emits the rightmost pending child first.
                stack.push(child);
                return;
            };
            child_words.push(word.to_le_bytes());
        };
        let mut cell_child = None;
        if tag <= abi::TAG_MAX_CTOR_TAG {
            for i in 0..usize::from(o.header().other) {
                let Some(child) = o.try_ctor_child(i) else {
                    return Err(RegionFault::BuildShape {
                        reason: "ctor slot is past the allocated object",
                    });
                };
                resolve_slot(child);
            }
        } else if tag == abi::TAG_ARRAY {
            let Some((n, _)) = o.try_array_view() else {
                // The region has not been emitted yet, so there is no
                // file offset to name. 0 is the pre-placement form.
                return Err(RegionFault::ArrayIntegrity { offset: 0 });
            };
            for i in 0..n {
                resolve_slot(o.array_child(i));
            }
        } else if tag == abi::TAG_STRING || tag == abi::TAG_MPZ || tag == abi::TAG_SCALAR_ARRAY {
            // leaves
        } else if tag == abi::TAG_REF {
            let Some(child) = o.try_ref_get() else {
                return Err(RegionFault::BuildShape {
                    reason: "ref cell is empty",
                });
            };
            cell_child = Some(child);
        } else if tag == abi::TAG_THUNK {
            let Some(child) = o.evaluated_thunk_value() else {
                return Err(RegionFault::BuildShape {
                    reason: "thunk is not evaluated",
                });
            };
            cell_child = Some(child);
        } else if tag == abi::TAG_TASK {
            let Some(child) = o.finished_task_value() else {
                return Err(RegionFault::BuildShape {
                    reason: "task is not finished",
                });
            };
            cell_child = Some(child);
        } else if tag == abi::TAG_PROMISE {
            let Some(child) = o.try_promise_result() else {
                return Err(RegionFault::BuildShape {
                    reason: "promise result is missing",
                });
            };
            cell_child = Some(child);
        } else {
            return Err(RegionFault::UnsupportedCategory {
                tag,
                operation: "compact",
            });
        }
        // Cell values are read again at emission, never taken from scratch.
        if let Some(child) = cell_child
            && !child.is_scalar()
            && !memo.contains_key(&child.identity_token())
        {
            stack.push(child);
        }
        if stack.len() != depth {
            continue;
        }
        {
            {
                let h = o.header();
                let offset = out.len() as u64;
                let word_of = |c: &Obj, memo: &ObjectOffsets| -> u64 {
                    if c.is_scalar() {
                        ((c.unbox() as u64) << 1) | 1
                    } else {
                        base.wrapping_add(memo[&c.identity_token()])
                    }
                };
                let emit_header = |out: &mut Vec<u8>, sz: usize, tag: u8, other: u8| {
                    // lean_set_non_heap_header: rc=0, exact size for the
                    // small path; big-path categories store the sentinel 1.
                    let cs: u16 = if tag == abi::TAG_ARRAY
                        || tag == abi::TAG_SCALAR_ARRAY
                        || tag == abi::TAG_STRING
                    {
                        1
                    } else {
                        u16::try_from(sz).expect("small-path size fits u16")
                    };
                    out.extend_from_slice(&0i32.to_le_bytes());
                    out.extend_from_slice(&cs.to_le_bytes());
                    out.push(other);
                    out.push(tag);
                };
                if h.tag <= abi::TAG_MAX_CTOR_TAG {
                    let n = usize::from(h.other);
                    let heap_size = usize::from(h.cs_sz);
                    // Walk refuses an unaligned ctor extent. The scalar
                    // loop below steps by 8 and then `ctor_scalar_u64`
                    // asserts `off + 8 <= cs_sz - 8`. A leftover tail
                    // shorter than a word used to abort instead of a
                    // typed BuildShape (FL-INV-07).
                    if heap_size < HDR + 8 * n || !heap_size.is_multiple_of(8) {
                        return Err(RegionFault::BuildShape {
                            reason: "constructor extent below its minimum or unaligned",
                        });
                    }
                    emit_header(&mut out, heap_size, h.tag, h.other);
                    debug_assert_eq!(child_words.len(), n);
                    out.extend_from_slice(child_words.as_flattened());
                    // Scalar area (incl. the zeroed padding law) via the
                    // word-aligned safe reads.
                    let mut off = 8 * n;
                    while off < heap_size - HDR {
                        out.extend_from_slice(&o.ctor_scalar_u64(off).to_le_bytes());
                        off += 8;
                    }
                } else if h.tag == abi::TAG_ARRAY {
                    let Some((n, _)) = o.try_array_view() else {
                        return Err(RegionFault::ArrayIntegrity {
                            offset: offset as usize,
                        });
                    };
                    emit_header(&mut out, ARRAY_FIXED + 8 * n, h.tag, 0);
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    debug_assert_eq!(child_words.len(), n);
                    out.extend_from_slice(child_words.as_flattened());
                } else if h.tag == abi::TAG_SCALAR_ARRAY {
                    let Some((elem, n, _, data)) = o.try_sarray_view() else {
                        return Err(RegionFault::BadObjectSize {
                            offset: offset as usize,
                            size: 0,
                        });
                    };
                    emit_header(&mut out, SARRAY_FIXED + data.len(), h.tag, elem);
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    out.extend_from_slice(&data);
                } else if h.tag == abi::TAG_STRING {
                    let Some((size, _, length, data)) = o.try_string_view() else {
                        return Err(RegionFault::StringIntegrity {
                            offset: offset as usize,
                            reason: "hostile or inconsistent string header",
                        });
                    };
                    emit_header(&mut out, STRING_FIXED + size, h.tag, 0);
                    out.extend_from_slice(&(size as u64).to_le_bytes());
                    out.extend_from_slice(&(size as u64).to_le_bytes());
                    out.extend_from_slice(&(length as u64).to_le_bytes());
                    out.extend_from_slice(&data);
                } else if h.tag == abi::TAG_REF {
                    let Some(child) = o.try_ref_get() else {
                        return Err(RegionFault::BuildShape {
                            reason: "ref cell is empty",
                        });
                    };
                    emit_header(&mut out, REF_SIZE, h.tag, 0);
                    out.extend_from_slice(&word_of(&child, &memo).to_le_bytes());
                } else if h.tag == abi::TAG_THUNK {
                    let Some(child) = o.evaluated_thunk_value() else {
                        return Err(RegionFault::BuildShape {
                            reason: "thunk is not evaluated",
                        });
                    };
                    emit_header(&mut out, THUNK_SIZE, h.tag, 0);
                    out.extend_from_slice(&word_of(&child, &memo).to_le_bytes());
                    // Pin relocates only m_value (compact.cpp:622-625).
                    out.extend_from_slice(&0u64.to_le_bytes());
                } else if h.tag == abi::TAG_TASK {
                    let Some(child) = o.finished_task_value() else {
                        return Err(RegionFault::BuildShape {
                            reason: "task is not finished",
                        });
                    };
                    emit_header(&mut out, TASK_SIZE, h.tag, 0);
                    out.extend_from_slice(&word_of(&child, &memo).to_le_bytes());
                    // m_imp is not a region pointer; a finished task has none.
                    out.extend_from_slice(&0u64.to_le_bytes());
                } else if h.tag == abi::TAG_PROMISE {
                    let Some(child) = o.try_promise_result() else {
                        return Err(RegionFault::BuildShape {
                            reason: "promise result is missing",
                        });
                    };
                    emit_header(&mut out, PROMISE_SIZE, h.tag, 0);
                    out.extend_from_slice(&word_of(&child, &memo).to_le_bytes());
                } else if h.tag == abi::TAG_MPZ {
                    let Some((_, mp_size, limbs)) = o.try_mpz_view() else {
                        return Err(RegionFault::MpzIntegrity {
                            offset: offset as usize,
                        });
                    };
                    emit_header(&mut out, MPZ_FIXED + 8 * limbs.len(), h.tag, 0);
                    let alloc =
                        i32::try_from(limbs.len()).map_err(|_| RegionFault::MpzIntegrity {
                            offset: offset as usize,
                        })?;
                    out.extend_from_slice(&alloc.to_le_bytes());
                    out.extend_from_slice(&mp_size.to_le_bytes());
                    let limb_addr = base.wrapping_add(offset + MPZ_FIXED as u64);
                    out.extend_from_slice(&limb_addr.to_le_bytes());
                    for l in limbs {
                        out.extend_from_slice(&l.to_le_bytes());
                    }
                } else {
                    return Err(RegionFault::UnsupportedCategory {
                        tag: h.tag,
                        operation: "compact",
                    });
                }
                // Padding law: alloc() zero-fills to the 8-byte quantum.
                while !out.len().is_multiple_of(8) {
                    out.push(0);
                }
                memo.insert(o.identity_token(), offset);
            }
        }
        stack.pop();
    }
    let root_word = if root.is_scalar() {
        ((root.unbox() as u64) << 1) | 1
    } else {
        base.wrapping_add(memo[&root.identity_token()])
    };
    out[0..8].copy_from_slice(&root_word.to_le_bytes());
    check_payload_base(base, out.len())?;
    Ok(out)
}

/// The staging file name for `path` in THIS process and THIS thread.
///
/// The token is per-(process, thread, target) rather than per-process. Keying
/// it on the pid alone means two THREADS publishing the same target share one
/// staging file, and `File::create` truncates: T1 writes half its bytes, T2
/// truncates and writes its own, T1 fsyncs and renames a MIXTURE into place.
/// That is a corrupt artifact published through the path whose whole job is to
/// make publication atomic, and it is reachable the moment anything publishes
/// in parallel — which is the point of a deterministic-parallel build fabric.
///
/// Keeping it a pure function of (pid, thread, target) is what lets
/// [`atomic_staging_path`] still predict it for the crash drill; a counter or a
/// random token would be unique but unpredictable.
fn staging_name(path: &std::path::Path) -> String {
    let thread: String = format!("{:?}", std::thread::current().id())
        .chars()
        .filter(char::is_ascii_digit)
        .collect();
    format!(
        ".{}.tmp.{}.{}",
        path.file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| "artifact".to_string()),
        std::process::id(),
        thread
    )
}

/// Atomically publish a file: write to a sibling temp file, fsync it,
/// rename over the target, fsync the directory. A crash at ANY point leaves
/// either the old target or no target — never a half-published file (the
/// fln-wgp staging drill kills the process between temp write and rename and
/// asserts exactly that).
///
/// Concurrency: safe for two threads publishing the SAME target, because the
/// staging file is per-thread (see [`staging_name`]) and `rename` is atomic —
/// the target ends up as exactly one caller's bytes, never a mixture. Which
/// caller wins is the last rename, which is the caller's problem to care about,
/// not this function's.
pub fn write_file_atomic(bytes: &[u8], path: &std::path::Path) -> std::io::Result<()> {
    let mut control = |_step| Ok::<(), std::convert::Infallible>(());
    match write_file_atomic_controlled(bytes, path, &mut control) {
        Ok(()) => Ok(()),
        Err(AtomicWriteError::Io { source, .. }) => Err(source),
        Err(AtomicWriteError::Control { source, .. }) => match source {},
    }
}

static NEW_FILE_STAGING_SEQUENCE: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
const NEW_FILE_STAGING_ATTEMPTS: usize = 1_024;

/// The directory that hosts `path`, with one trap closed: `Path::parent()`
/// answers `Some("")` for a bare filename, and opening "" is ENOENT — the
/// empty fallback arm below never fired for exactly the relative-path shape
/// callers actually use. Normalize the empty parent to ".".
fn parent_or_dot(path: &std::path::Path) -> &std::path::Path {
    match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => std::path::Path::new("."),
    }
}

fn new_file_staging_path(path: &std::path::Path, sequence: u64) -> std::path::PathBuf {
    let dir = parent_or_dot(path);
    let thread: String = format!("{:?}", std::thread::current().id())
        .chars()
        .filter(char::is_ascii_digit)
        .collect();
    let name = path
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_else(|| "artifact".to_owned());
    dir.join(format!(
        ".{name}.new.{}.{}.{sequence}",
        std::process::id(),
        thread
    ))
}

/// One fallible boundary in atomic no-clobber publication.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AtomicCreateStep {
    CreateStaging,
    WriteChunk {
        offset: u64,
        chunk_len: u64,
        total_len: u64,
    },
    SyncStaging,
    LinkTarget,
    SyncDirectoryAfterLink,
    RemoveStaging,
    SyncDirectoryAfterCleanup,
}

impl std::fmt::Display for AtomicCreateStep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::CreateStaging => f.write_str("create unique staging file"),
            Self::WriteChunk {
                offset,
                chunk_len,
                total_len,
            } => write!(
                f,
                "write {chunk_len} bytes at offset {offset} of {total_len}"
            ),
            Self::SyncStaging => f.write_str("sync staging file"),
            Self::LinkTarget => f.write_str("create target link"),
            Self::SyncDirectoryAfterLink => f.write_str("sync target directory after link"),
            Self::RemoveStaging => f.write_str("remove staging link"),
            Self::SyncDirectoryAfterCleanup => {
                f.write_str("sync target directory after staging cleanup")
            }
        }
    }
}

/// Typed failure from [`write_file_atomic_new_controlled`].
///
/// `target_created` is the linearization boundary. When true, the final name
/// already denotes the complete, file-synced bytes even though later cleanup or
/// directory durability work failed.
#[derive(Debug)]
pub enum AtomicCreateError<E> {
    Control {
        step: AtomicCreateStep,
        target_created: bool,
        source: E,
    },
    Io {
        step: AtomicCreateStep,
        target_created: bool,
        source: std::io::Error,
    },
    Cleanup {
        primary: Box<Self>,
        cleanup: Box<Self>,
    },
}

impl<E> AtomicCreateError<E> {
    pub const fn step(&self) -> AtomicCreateStep {
        match self {
            Self::Control { step, .. } | Self::Io { step, .. } => *step,
            Self::Cleanup { primary, .. } => primary.step(),
        }
    }

    pub const fn target_created(&self) -> bool {
        match self {
            Self::Control { target_created, .. } | Self::Io { target_created, .. } => {
                *target_created
            }
            Self::Cleanup { primary, .. } => primary.target_created(),
        }
    }

    /// Returns the primary I/O failure kind, retaining the cause that made
    /// publication fail even when removing its staging link also failed.
    pub fn primary_io_error_kind(&self) -> Option<std::io::ErrorKind> {
        match self {
            Self::Control { .. } => None,
            Self::Io { source, .. } => Some(source.kind()),
            Self::Cleanup { primary, .. } => primary.primary_io_error_kind(),
        }
    }
}

impl<E: std::fmt::Display> std::fmt::Display for AtomicCreateError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let state = if self.target_created() {
            "complete target already created"
        } else {
            "target not created"
        };
        match self {
            Self::Control { step, source, .. } => {
                write!(
                    f,
                    "publication control refused at {step} ({state}): {source}"
                )
            }
            Self::Io { step, source, .. } => {
                write!(f, "publication I/O failed at {step} ({state}): {source}")
            }
            Self::Cleanup { primary, cleanup } => write!(
                f,
                "{primary}; staging cleanup also failed without replacing the primary cause: {cleanup}"
            ),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for AtomicCreateError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Control { source, .. } => Some(source),
            Self::Io { source, .. } => Some(source),
            Self::Cleanup { primary, .. } => Some(primary.as_ref()),
        }
    }
}

fn atomic_create_checkpoint<E, C>(
    control: &mut C,
    step: AtomicCreateStep,
    target_created: bool,
) -> Result<(), AtomicCreateError<E>>
where
    C: FnMut(AtomicCreateStep) -> Result<(), E> + ?Sized,
{
    control(step).map_err(|source| AtomicCreateError::Control {
        step,
        target_created,
        source,
    })
}

fn atomic_create_io<E>(
    step: AtomicCreateStep,
    target_created: bool,
    source: std::io::Error,
) -> AtomicCreateError<E> {
    AtomicCreateError::Io {
        step,
        target_created,
        source,
    }
}

fn cleanup_staging_after_create_failure<E, C>(
    tmp: &std::path::Path,
    control: &mut C,
    primary: AtomicCreateError<E>,
) -> AtomicCreateError<E>
where
    C: FnMut(AtomicCreateStep) -> Result<(), E> + ?Sized,
{
    let cleanup = atomic_create_checkpoint(control, AtomicCreateStep::RemoveStaging, false)
        .and_then(|()| {
            std::fs::remove_file(tmp)
                .map_err(|error| atomic_create_io(AtomicCreateStep::RemoveStaging, false, error))
        });
    match cleanup {
        Ok(()) => primary,
        Err(cleanup) => AtomicCreateError::Cleanup {
            primary: Box::new(primary),
            cleanup: Box::new(cleanup),
        },
    }
}

fn create_exclusive_sibling<E>(
    path: &std::path::Path,
    mut allow: impl FnMut(&std::path::Path) -> Result<bool, E>,
    io: impl Fn(std::io::Error) -> E,
) -> Result<(std::path::PathBuf, std::fs::File), E> {
    for _ in 0..NEW_FILE_STAGING_ATTEMPTS {
        let sequence = NEW_FILE_STAGING_SEQUENCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let candidate = new_file_staging_path(path, sequence);
        if !allow(&candidate)? {
            continue;
        }
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => return Ok((candidate, file)),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(io(error)),
        }
    }
    Err(io(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "no unique staging name remained within the bounded attempt budget",
    )))
}

/// A complete sibling write awaiting its file sync. A family publisher can
/// issue a bounded group of writes before waiting for the first sync, while
/// retaining the original descriptors for writeback error reporting.
pub struct StagedReplacement<'a> {
    file: std::fs::File,
    pending: SyncedReplacement<'a>,
}

impl<'a> StagedReplacement<'a> {
    /// The parent must be a stable, trusted directory. Exclude all other
    /// requested names, even ones which do not yet exist, via `reserved`.
    pub fn write(
        bytes: &[u8],
        path: &'a std::path::Path,
        reserved: impl Fn(&std::path::Path) -> bool,
    ) -> std::io::Result<Self> {
        // Keep the staging component short even for a NAME_MAX target.
        let (tmp, file) = create_exclusive_sibling(
            &path.with_file_name("fln-stage"),
            |candidate| Ok(candidate != path && !reserved(candidate)),
            std::convert::identity,
        )?;
        let mut staged = Self {
            file,
            pending: SyncedReplacement {
                tmp: Some(tmp),
                path,
            },
        };
        std::io::Write::write_all(&mut staged.file, bytes)?;
        Ok(staged)
    }

    pub fn sync(self) -> std::io::Result<SyncedReplacement<'a>> {
        self.file.sync_all()?;
        Ok(self.pending)
    }
}

/// Only obtained after a successful file sync. An abandoned staging entry
/// is cleaned up on drop, including on an error elsewhere in the family.
pub struct SyncedReplacement<'a> {
    tmp: Option<std::path::PathBuf>,
    path: &'a std::path::Path,
}

impl SyncedReplacement<'_> {
    /// The caller must sync the parent after the last rename in its group.
    pub fn rename(mut self) -> std::io::Result<()> {
        std::fs::rename(self.tmp.as_ref().expect("unpublished sibling"), self.path)?;
        self.tmp = None;
        Ok(())
    }
}

impl Drop for SyncedReplacement<'_> {
    fn drop(&mut self) {
        if let Some(tmp) = &self.tmp {
            let _ = std::fs::remove_file(tmp);
        }
    }
}

/// Atomically publish a new file without replacing any existing directory entry.
///
/// The bytes are written and synced through a sibling staging file, then linked
/// into place with [`std::fs::hard_link`]. Creating that final hard link is one
/// atomic no-clobber operation: if another process, a symlink, a directory, or
/// any prior file already names `path`, publication fails and the existing entry
/// is untouched. A check followed by [`std::fs::rename`] cannot provide this
/// property because another publisher can win between those two operations.
///
/// Filesystems without same-directory hard-link support refuse this operation;
/// they never fall back to replacement or expose a partially written target.
/// The parent directory is assumed to be a trusted, stable namespace; safe
/// `std` does not expose directory-handle-relative operations that would defend
/// against a same-user ancestor or staging-name replacement race.
pub fn write_file_atomic_new(
    bytes: &[u8],
    path: &std::path::Path,
) -> Result<(), AtomicCreateError<std::convert::Infallible>> {
    let mut control = |_step| Ok::<(), std::convert::Infallible>(());
    write_file_atomic_new_controlled(bytes, path, &mut control)
}

/// Controlled form of [`write_file_atomic_new`] for exact fault drills.
pub fn write_file_atomic_new_controlled<E, C>(
    bytes: &[u8],
    path: &std::path::Path,
    control: &mut C,
) -> Result<(), AtomicCreateError<E>>
where
    C: FnMut(AtomicCreateStep) -> Result<(), E> + ?Sized,
{
    let dir = parent_or_dot(path);
    let (tmp, mut file) = create_exclusive_sibling(
        path,
        |_| {
            atomic_create_checkpoint(control, AtomicCreateStep::CreateStaging, false)?;
            Ok(true)
        },
        |error| atomic_create_io(AtomicCreateStep::CreateStaging, false, error),
    )?;
    let staged = (|| -> Result<(), AtomicCreateError<E>> {
        let mut offset = 0_u64;
        for chunk in bytes.chunks(ATOMIC_WRITE_CHUNK_BYTES) {
            let step = AtomicCreateStep::WriteChunk {
                offset,
                chunk_len: chunk.len() as u64,
                total_len: bytes.len() as u64,
            };
            atomic_create_checkpoint(control, step, false)?;
            std::io::Write::write_all(&mut file, chunk)
                .map_err(|error| atomic_create_io(step, false, error))?;
            offset = offset.saturating_add(chunk.len() as u64);
        }
        atomic_create_checkpoint(control, AtomicCreateStep::SyncStaging, false)?;
        file.sync_all()
            .map_err(|error| atomic_create_io(AtomicCreateStep::SyncStaging, false, error))
    })();
    drop(file);
    if let Err(error) = staged {
        return Err(cleanup_staging_after_create_failure(&tmp, control, error));
    }
    if let Err(error) = atomic_create_checkpoint(control, AtomicCreateStep::LinkTarget, false) {
        return Err(cleanup_staging_after_create_failure(&tmp, control, error));
    }
    if let Err(error) = std::fs::hard_link(&tmp, path) {
        let primary = atomic_create_io(AtomicCreateStep::LinkTarget, false, error);
        return Err(cleanup_staging_after_create_failure(&tmp, control, primary));
    }
    atomic_create_checkpoint(control, AtomicCreateStep::SyncDirectoryAfterLink, true)?;
    let directory = std::fs::File::open(dir)
        .map_err(|error| atomic_create_io(AtomicCreateStep::SyncDirectoryAfterLink, true, error))?;
    directory
        .sync_all()
        .map_err(|error| atomic_create_io(AtomicCreateStep::SyncDirectoryAfterLink, true, error))?;
    atomic_create_checkpoint(control, AtomicCreateStep::RemoveStaging, true)?;
    std::fs::remove_file(&tmp)
        .map_err(|error| atomic_create_io(AtomicCreateStep::RemoveStaging, true, error))?;
    atomic_create_checkpoint(control, AtomicCreateStep::SyncDirectoryAfterCleanup, true)?;
    directory
        .sync_all()
        .map_err(|error| atomic_create_io(AtomicCreateStep::SyncDirectoryAfterCleanup, true, error))
}

const ATOMIC_WRITE_CHUNK_BYTES: usize = 64 * 1024;

/// The next externally fallible step in an atomic file replacement.
///
/// A controller observes each value immediately before the named operation.
/// `WriteChunk::offset` is the number of bytes already written, so a refusal
/// there can model a full device after an exact prefix without publishing a
/// partial target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicWriteStep {
    CreateStaging,
    WriteChunk {
        offset: u64,
        chunk_len: u64,
        total_len: u64,
    },
    SyncStaging,
    RenameTarget,
    SyncDirectory,
}

impl std::fmt::Display for AtomicWriteStep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::CreateStaging => f.write_str("create staging file"),
            Self::WriteChunk {
                offset,
                chunk_len,
                total_len,
            } => write!(
                f,
                "write {chunk_len} bytes at offset {offset} of {total_len}"
            ),
            Self::SyncStaging => f.write_str("sync staging file"),
            Self::RenameTarget => f.write_str("replace target"),
            Self::SyncDirectory => f.write_str("sync target directory"),
        }
    }
}

/// Typed failure from [`write_file_atomic_controlled`].
///
/// `target_replaced` is the transaction boundary. If it is false, the target
/// still names the prior complete file. If it is true, the rename succeeded
/// and the new complete file is visible, but the directory sync failed or was
/// refused, so crash durability is not established.
#[derive(Debug)]
pub enum AtomicWriteError<E> {
    Control {
        step: AtomicWriteStep,
        target_replaced: bool,
        source: E,
    },
    Io {
        step: AtomicWriteStep,
        target_replaced: bool,
        source: std::io::Error,
    },
}

impl<E> AtomicWriteError<E> {
    pub const fn step(&self) -> AtomicWriteStep {
        match self {
            Self::Control { step, .. } | Self::Io { step, .. } => *step,
        }
    }

    pub const fn target_replaced(&self) -> bool {
        match self {
            Self::Control {
                target_replaced, ..
            }
            | Self::Io {
                target_replaced, ..
            } => *target_replaced,
        }
    }
}

impl<E: std::fmt::Display> std::fmt::Display for AtomicWriteError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Control {
                step,
                target_replaced,
                source,
            } => write!(
                f,
                "atomic write control refused `{step}` after target replacement={target_replaced}: \
                 {source}"
            ),
            Self::Io {
                step,
                target_replaced,
                source,
            } => write!(
                f,
                "atomic write failed during `{step}` after target replacement={target_replaced}: \
                 {source}"
            ),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for AtomicWriteError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Control { source, .. } => Some(source),
            Self::Io { source, .. } => Some(source),
        }
    }
}

fn atomic_write_checkpoint<E, C>(
    control: &mut C,
    step: AtomicWriteStep,
    target_replaced: bool,
) -> Result<(), AtomicWriteError<E>>
where
    C: FnMut(AtomicWriteStep) -> Result<(), E> + ?Sized,
{
    control(step).map_err(|source| AtomicWriteError::Control {
        step,
        target_replaced,
        source,
    })
}

/// Atomically replace `path`, consulting `control` immediately before every
/// fallible filesystem step.
///
/// This is the fault-drill and cancellation-capable form of
/// [`write_file_atomic`]. A control refusal is structurally distinct from an
/// operating-system error, and both report whether the rename already
/// linearized. The controller is never called after a successful directory
/// sync.
pub fn write_file_atomic_controlled<E, C>(
    bytes: &[u8],
    path: &std::path::Path,
    control: &mut C,
) -> Result<(), AtomicWriteError<E>>
where
    C: FnMut(AtomicWriteStep) -> Result<(), E> + ?Sized,
{
    let dir = parent_or_dot(path);
    let tmp = dir.join(staging_name(path));
    let mut target_replaced = false;
    atomic_write_checkpoint(control, AtomicWriteStep::CreateStaging, target_replaced)?;
    {
        let mut file = std::fs::File::create(&tmp).map_err(|source| AtomicWriteError::Io {
            step: AtomicWriteStep::CreateStaging,
            target_replaced,
            source,
        })?;
        let mut offset = 0u64;
        for chunk in bytes.chunks(ATOMIC_WRITE_CHUNK_BYTES) {
            let step = AtomicWriteStep::WriteChunk {
                offset,
                chunk_len: chunk.len() as u64,
                total_len: bytes.len() as u64,
            };
            atomic_write_checkpoint(control, step, target_replaced)?;
            std::io::Write::write_all(&mut file, chunk).map_err(|source| AtomicWriteError::Io {
                step,
                target_replaced,
                source,
            })?;
            offset = offset.saturating_add(chunk.len() as u64);
        }
        atomic_write_checkpoint(control, AtomicWriteStep::SyncStaging, target_replaced)?;
        file.sync_all().map_err(|source| AtomicWriteError::Io {
            step: AtomicWriteStep::SyncStaging,
            target_replaced,
            source,
        })?;
    }
    atomic_write_checkpoint(control, AtomicWriteStep::RenameTarget, target_replaced)?;
    std::fs::rename(&tmp, path).map_err(|source| AtomicWriteError::Io {
        step: AtomicWriteStep::RenameTarget,
        target_replaced,
        source,
    })?;
    target_replaced = true;
    atomic_write_checkpoint(control, AtomicWriteStep::SyncDirectory, target_replaced)?;
    std::fs::File::open(dir)
        .and_then(|directory| directory.sync_all())
        .map_err(|source| AtomicWriteError::Io {
            step: AtomicWriteStep::SyncDirectory,
            target_replaced,
            source,
        })
}

/// The staging temp path [`write_file_atomic`] uses for `path` in THIS process
/// and THIS thread — exposed so the crash drill can assert "temp present,
/// target absent". Call it from the thread that publishes, or it will name a
/// different file.
pub fn atomic_staging_path(path: &std::path::Path) -> std::path::PathBuf {
    let dir = parent_or_dot(path);
    dir.join(staging_name(path))
}
