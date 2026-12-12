//! The region re-emitter seed: rebuild a compacted `.olean` region from its parsed
//! object graph and hold the output to BYTE IDENTITY (bead `franken_lean-0vf`,
//! G0-5; plan §7.3, FL-INV-04, §18.2 codec rigs).
//!
//! # What "rebuild" means here, stated so the identity is not vacuous
//!
//! Copying the input to the output would prove nothing. This module re-DERIVES
//! every byte class it understands from parsed semantics — object header words
//! from `(tag, other, cs_sz)` with the persistent-rc law, pointer fields from
//! `base_addr + target_offset` (the absolute-pointer law increment 2 measured),
//! tagged scalars from `(value << 1) | 1`, array/string size and capacity words
//! from their parsed values — and COPIES only declared content classes (string
//! bytes, scalar-array payloads, ctor scalar tails, mpz limbs), each counted in
//! the report. Inter-object padding is measured, not assumed: a nonzero pad byte
//! is a named finding, because pad content is exactly where a hidden emission
//! freedom would live. The byte-diff at the end then says: parsed semantics plus
//! declared content classes SUFFICE to regenerate the artifact.
//!
//! The original fixed header is preserved, including `base_addr` (read→rebuild
//! reproduces; only fresh emission faces the R3 choice). The shared envelope
//! parser determines the payload bounds for both v2 and v3. V3's size prefix and
//! relocation-table words are re-derived, and library identifiers are a separate
//! declared copy class, never padding. Nonempty closure-relocation tables remain
//! a typed refusal: byte identity must not certify unimplemented code relocation.
//!
//! # Module-system companion parts
//!
//! A module-system module is up to three physical parts written in load order:
//! the exported `.olean`, then `.olean.server`, then `.olean.private`. Lean
//! compacts each later part against the earlier ones, so a companion stores
//! ordinary pointers holding an EARLIER part's compacted addresses and does not
//! re-emit the objects they name. A companion is therefore not a standalone
//! region and [`rebuild`] refuses it. [`rebuild_with_dependencies`] rebuilds it
//! in the address space [`OleanView::parse_with_dependencies`] binds: objects
//! the part owns are re-derived and emitted exactly as above, while a pointer
//! into an earlier part is re-derived from its validated compacted address, its
//! target must carry a persistent object header there, and that object is left
//! to the part that owns it. [`rebuild_module_parts`] rebuilds a whole ordered
//! chain that way.

use crate::format;
use crate::region::{OleanView, RegionError, WalkBudget};
use fln_rt::abi;

/// Versioned schema of the serialization-freedom table (acceptance b of the
/// G0-5 spike). Bump on any row change; a consumer refuses unknown versions.
pub const FREEDOM_TABLE_SCHEMA: &str = "fln-g05-freedom-table/1";

/// One enumerated serialization freedom with its pinned per-direction policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SerializationFreedom {
    pub name: &'static str,
    /// What varies, measured.
    pub class: &'static str,
    /// The pinned policy for the read->rebuild direction (FL-INV-04's byte law).
    pub read_rebuild_policy: &'static str,
    /// The pinned policy for fresh emission (the R3-reserved direction).
    pub fresh_emission_policy: &'static str,
}

/// THE EXHAUSTIVE ENUMERATION, and the exhaustiveness is measured rather than
/// asserted: one row, because the corpus sweep
/// (`every_shipped_stdlib_olean_rebuilds_byte_identical`: all 2,433 shipped
/// module images, 7,295 physical parts counting the 2,431 module-system
/// chains' `.olean.server` and `.olean.private` companions) reproduced every
/// byte from parsed semantics plus declared content classes with ZERO
/// findings — no nonzero padding, no capacity surprises, no undeclared byte
/// class anywhere at the pin. A new freedom cannot enter silently: it would
/// surface as a byte divergence or a named finding in that same sweep. The
/// companions add no row: each part keeps its own `base_addr`, and a pointer
/// into an earlier part holds that part's address, which the same policy
/// already reproduces.
pub const SERIALIZATION_FREEDOMS: &[SerializationFreedom] = &[SerializationFreedom {
    name: "base_addr",
    class: "per-emission mmap placement: six different values across six shipped \
            oleans within ONE toolchain build, yet deterministic across repeated \
            quiet single-process emissions on one host (bead franken_lean-0vf, \
            comment 1710); region pointers are stored absolute, so the freedom \
            rebases every pointer in the file",
    read_rebuild_policy: "REPRODUCE the original file's base_addr from its own \
            header and rebase identically - byte identity survives with no R3 \
            scope-down (held by the pilot and corpus rebuild suites)",
    fresh_emission_policy: "byte-matching a Reference fixture requires ADOPTING \
            that fixture's base_addr (CGSE-registered choice); a canonical fixed \
            base is load-compatible but not byte-identical to arbitrary fixtures. \
            This is the R3 fallback shape, reserved for fresh emission only and \
            unexercised until Athanor exists",
}];

/// How the rebuild accounted for each byte of the file.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RebuildReport {
    pub objects: usize,
    /// Bytes re-derived from parsed semantics (headers, pointers, tagged
    /// scalars, size/capacity words, the root slot, and v3 framing words), plus
    /// the preserved fixed file header.
    pub rederived_bytes: u64,
    /// Bytes copied as declared content (strings, scalar arrays, ctor scalar
    /// tails, mpz limbs), by class.
    pub copied_string_bytes: u64,
    pub copied_sarray_bytes: u64,
    pub copied_ctor_tail_bytes: u64,
    pub copied_mpz_limb_bytes: u64,
    /// Opaque library identifier bytes in the v3 relocation trailer. These
    /// are metadata content, not object payload or inter-object padding.
    pub copied_library_id_bytes: u64,
    /// Inter-object padding bytes, and how many of them were NONZERO — the
    /// candidate-freedom count. Zero padding is layout; nonzero padding is a
    /// finding.
    pub padding_bytes: u64,
    pub nonzero_padding_bytes: u64,
    /// Unused array/string capacity slack measured (capacity beyond size).
    pub slack_bytes: u64,
    /// Pointer words (the root slot included) re-derived as references to an
    /// object owned by an earlier part of the module chain. Always zero for a
    /// standalone image. Those words are part of `rederived_bytes`; this only
    /// counts how many crossed into a dependency region.
    pub dependency_pointers: u64,
    pub findings: Vec<String>,
}

/// One reconstructed span of the data region.
struct Span {
    off: u64,
    bytes: Vec<u8>,
    kind: &'static str,
}

fn header_word(tag: u8, other: u8, cs_sz: u16) -> u64 {
    let packed = ((tag as u32) << 24) | ((other as u32) << 16) | cs_sz as u32;
    (packed as u64) << 32
}

/// Read framing bytes outside the object payload. OleanView intentionally does
/// not expose these through its object readers. Keep checked reads here even
/// though the shared envelope parser has already validated the entire frame.
fn frame_bytes<'a>(
    bytes: &'a [u8],
    cursor: &mut usize,
    len: usize,
) -> Result<&'a [u8], RegionError> {
    let end = cursor.checked_add(len).ok_or(RegionError::DecodeShape {
        offset: *cursor as u64,
        reason: "rebuild framing extent overflows",
    })?;
    let value = bytes.get(*cursor..end).ok_or(RegionError::DecodeShape {
        offset: *cursor as u64,
        reason: "truncated rebuild framing",
    })?;
    *cursor = end;
    Ok(value)
}

fn frame_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, RegionError> {
    Ok(u32::from_le_bytes(
        frame_bytes(bytes, cursor, 4)?
            .try_into()
            .expect("checked u32 width"),
    ))
}

fn frame_u64(bytes: &[u8], cursor: &mut usize) -> Result<u64, RegionError> {
    Ok(u64::from_le_bytes(
        frame_bytes(bytes, cursor, 8)?
            .try_into()
            .expect("checked u64 width"),
    ))
}

fn rebuild_v3_trailer(
    bytes: &[u8],
    payload_start: usize,
    payload_end: usize,
    report: &mut RebuildReport,
) -> Result<Vec<u8>, RegionError> {
    let mut cursor = payload_end;
    let closure_count = frame_u32(bytes, &mut cursor)?;
    if closure_count != 0 {
        // Offsets name m_fun slots relative to the payload, not file offsets
        // or heap pointers. The shared parser has validated their bounds.
        let relative = frame_u64(bytes, &mut cursor)?;
        return Err(RegionError::ClosureUnsupported {
            offset: payload_start as u64 + relative,
        });
    }
    let mut trailer = Vec::new();
    trailer.extend_from_slice(&closure_count.to_le_bytes());
    let library_count = frame_u32(bytes, &mut cursor)?;
    trailer.extend_from_slice(&library_count.to_le_bytes());
    report.rederived_bytes += 8;
    for _ in 0..library_count {
        let base = frame_u64(bytes, &mut cursor)?;
        let id_len = frame_u32(bytes, &mut cursor)?;
        let id = frame_bytes(bytes, &mut cursor, id_len as usize)?;
        trailer.extend_from_slice(&base.to_le_bytes());
        trailer.extend_from_slice(&id_len.to_le_bytes());
        trailer.extend_from_slice(id);
        report.rederived_bytes += 12;
        report.copied_library_id_bytes += u64::from(id_len);
    }
    if cursor != bytes.len() {
        return Err(RegionError::DecodeShape {
            offset: cursor as u64,
            reason: "trailing bytes follow the rebuilt relocation table",
        });
    }
    Ok(trailer)
}

/// Rebuild the whole file from its parsed form. Returns the rebuilt bytes and
/// the accounting report; the caller byte-diffs against the original.
///
/// Supports v2 and v3 payload framing. Closure/code relocations are deliberately
/// refused until their semantic reconstruction is implemented.
///
/// The file must be a standalone region. A module-system companion
/// (`.olean.server`, `.olean.private`) points into earlier parts and is
/// refused here; rebuild it with [`rebuild_with_dependencies`].
pub fn rebuild(bytes: &[u8]) -> Result<(Vec<u8>, RebuildReport), RegionError> {
    rebuild_with_dependencies(bytes, &[])
}

/// Rebuild every physical part of one module image, in load order: the
/// exported `.olean`, then `.olean.server`, then `.olean.private`.
///
/// Part `i` is rebuilt against parts `0..i`, the address space Lean loads it
/// in. The result has one `(bytes, report)` entry per input part, in input
/// order, and the caller byte-diffs each against its original. A refusal names
/// no part; rebuild the parts one at a time with [`rebuild_with_dependencies`]
/// to attribute it.
pub fn rebuild_module_parts(parts: &[&[u8]]) -> Result<Vec<(Vec<u8>, RebuildReport)>, RegionError> {
    parts
        .iter()
        .enumerate()
        .map(|(loaded, bytes)| rebuild_with_dependencies(bytes, &parts[..loaded]))
        .collect()
}

/// Rebuild one physical part of a module image against the earlier parts it
/// was compacted after, supplied in load order.
///
/// `dependencies` is the same list [`OleanView::parse_with_dependencies`]
/// takes: empty for the exported `.olean` (exactly [`rebuild`]), the exported
/// part for `.olean.server`, and the exported and server parts for
/// `.olean.private`. Only objects stored in `bytes` are emitted. A pointer
/// into a dependency is re-derived from its validated compacted address and
/// must name a persistent object header there; the object itself belongs to
/// the dependency's own rebuild.
pub fn rebuild_with_dependencies(
    bytes: &[u8],
    dependencies: &[&[u8]],
) -> Result<(Vec<u8>, RebuildReport), RegionError> {
    let view = if dependencies.is_empty() {
        OleanView::parse(bytes)?
    } else {
        OleanView::parse_with_dependencies(bytes, dependencies)?
    };
    // OleanView uses this same parser, so failures have already been mapped to
    // its precise public errors above. Reuse the authoritative payload bounds
    // rather than assuming that the fixed header is followed by the root slot.
    let envelope =
        fln_rt::region::parse_olean_envelope(bytes).map_err(|_| RegionError::DecodeShape {
            offset: 0,
            reason: "rebuild envelope disagrees with the parsed view",
        })?;
    let base = view.header.base_addr;
    let data_start = envelope.payload_offset as u64;
    let data_end = envelope.payload_offset + envelope.payload_len;
    let mut report = RebuildReport::default();
    let trailer = if envelope.version == 3 {
        rebuild_v3_trailer(bytes, envelope.payload_offset, data_end, &mut report)?
    } else {
        Vec::new()
    };
    let mut spans: Vec<Span> = Vec::new();

    let encode_ptr = |file_off: u64| -> Result<u64, RegionError> {
        // The pointer base plus an in-file offset must fit a u64, or the
        // re-emitted word silently encodes a wrapped address (fln-abaz finding 3).
        base.checked_add(file_off).ok_or(RegionError::DecodeShape {
            offset: file_off,
            reason: "pointer base plus file offset overflows u64",
        })
    };
    let reencode_word = |view: &OleanView, raw: u64| -> Result<u64, RegionError> {
        if raw & 1 == 1 {
            // Tagged scalar: re-derive from the value.
            Ok(((raw >> 1) << 1) | 1)
        } else if raw == 0 {
            Ok(0)
        } else {
            let location = view.deref(raw)?;
            if view.owns(location) {
                encode_ptr(location)
            } else {
                // `deref` answers a dependency hit with the compacted address
                // it validated: word-aligned, inside exactly one earlier
                // part's payload. That address IS the stored form, because
                // each part keeps its own base_addr (freedom-table row 1).
                Ok(location)
            }
        }
    };

    // The root slot is the first data word, after v3's data-size prefix.
    let root_raw = view.read_u64(data_start)?;
    spans.push(Span {
        off: data_start,
        bytes: reencode_word(&view, root_raw)?.to_le_bytes().to_vec(),
        kind: "root",
    });

    // DFS over the graph, reconstructing each object once.
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![root_raw];
    let budget = WalkBudget::default();
    while let Some(ptr) = stack.pop() {
        if ptr & 1 == 1 || ptr == 0 {
            continue;
        }
        let off = view.deref(ptr)?;
        if !view.owns(off) {
            // An earlier part's object: its pointer word was re-derived where
            // it was read, and the object is emitted by that part's rebuild.
            // Still require a persistent object header at the target, so a
            // pointer into the middle of a foreign object is refused rather
            // than reproduced.
            view.obj_header(off)?;
            report.dependency_pointers += 1;
            continue;
        }
        if !seen.insert(off) {
            continue;
        }
        report.objects += 1;
        if report.objects as u64 > budget.max_objects {
            return Err(RegionError::BudgetExhausted {
                visited: report.objects as u64,
                budget: budget.max_objects,
            });
        }
        let (tag, other, cs_sz) = view.obj_header(off)?;
        let mut out = header_word(tag, other, cs_sz).to_le_bytes().to_vec();
        let kind: &'static str;
        if tag <= abi::TAG_MAX_CTOR_TAG {
            kind = "ctor";
            for i in 0..other as u64 {
                let raw = view.read_u64(off + 8 + 8 * i)?;
                out.extend_from_slice(&reencode_word(&view, raw)?.to_le_bytes());
                if raw != 0 && raw & 1 == 0 {
                    stack.push(raw);
                }
            }
            let fields_end = 8 + 8 * other as u64;
            let total = cs_sz as u64;
            // Walk refuses an unaligned ctor extent. Copying a 1..7-byte
            // tail would re-emit a shape the shared engine never mints.
            if total < fields_end || !total.is_multiple_of(8) {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "constructor extent below its minimum or unaligned",
                });
            }
            let tail = total - fields_end;
            if tail > 0 {
                out.extend_from_slice(view.read_bytes(off + fields_end, tail)?);
                report.copied_ctor_tail_bytes += tail;
            }
        } else if tag == abi::TAG_ARRAY {
            kind = "array";
            let size = view.read_u64(off + 8)?;
            let capacity = view.read_u64(off + 16)?;
            if size > capacity {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "array size > capacity",
                });
            }
            out.extend_from_slice(&size.to_le_bytes());
            out.extend_from_slice(&capacity.to_le_bytes());
            for i in 0..size {
                let raw = view.read_u64(off + 24 + 8 * i)?;
                out.extend_from_slice(&reencode_word(&view, raw)?.to_le_bytes());
                if raw != 0 && raw & 1 == 0 {
                    stack.push(raw);
                }
            }
            // Unused capacity is slack: measured and copied, never assumed.
            let slack = capacity
                .checked_sub(size)
                .and_then(|rest| rest.checked_mul(8))
                .ok_or(RegionError::DecodeShape {
                    offset: off,
                    reason: "array slack overflows the address space",
                })?;
            if slack > 0 {
                let slack_off = off
                    .checked_add(24)
                    .and_then(|base| base.checked_add(size.checked_mul(8)?))
                    .ok_or(RegionError::DecodeShape {
                        offset: off,
                        reason: "array slack offset overflows the address space",
                    })?;
                out.extend_from_slice(view.read_bytes(slack_off, slack)?);
                report.slack_bytes += slack;
            }
        } else if tag == abi::TAG_SCALAR_ARRAY {
            kind = "sarray";
            let size = view.read_u64(off + 8)?;
            let capacity = view.read_u64(off + 16)?;
            // The walk already refuses size > capacity. Copying `size * elem`
            // first would treat the next object's bytes as this payload
            // whenever the file was long enough, then fail only at slack
            // `checked_sub` with the wrong reason.
            if size > capacity {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "scalar-array size > capacity",
                });
            }
            out.extend_from_slice(&size.to_le_bytes());
            out.extend_from_slice(&capacity.to_le_bytes());
            if other == 0 {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "scalar-array element size is 0",
                });
            }
            let elem = u64::from(other);
            let payload = size.checked_mul(elem).ok_or(RegionError::DecodeShape {
                offset: off,
                reason: "scalar-array payload overflows the address space",
            })?;
            out.extend_from_slice(view.read_bytes(off + 24, payload)?);
            report.copied_sarray_bytes += payload;
            let slack = capacity
                .checked_sub(size)
                .and_then(|rest| rest.checked_mul(elem))
                .ok_or(RegionError::DecodeShape {
                    offset: off,
                    reason: "scalar-array slack overflows the address space",
                })?;
            if slack > 0 {
                let slack_off = off
                    .checked_add(24)
                    .and_then(|base| base.checked_add(payload))
                    .ok_or(RegionError::DecodeShape {
                        offset: off,
                        reason: "scalar-array slack offset overflows the address space",
                    })?;
                out.extend_from_slice(view.read_bytes(slack_off, slack)?);
                report.slack_bytes += slack;
            }
        } else if tag == abi::TAG_STRING {
            kind = "string";
            let size = view.read_u64(off + 8)?;
            let capacity = view.read_u64(off + 16)?;
            let length = view.read_u64(off + 24)?;
            // Walk's `check_string` refuses size == 0 and size > capacity
            // before touching the payload. Copying `size` bytes first would
            // read the next object as string content (or emit a NUL-less
            // size-0 string the walk already rejects).
            if size == 0 {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "string size is 0",
                });
            }
            if size > capacity {
                return Err(RegionError::DecodeShape {
                    offset: off,
                    reason: "string size exceeds capacity",
                });
            }
            // Walk's `check_string` also refuses a missing NUL, invalid
            // UTF-8, and a stored m_length that is not the scalar count.
            // Rebuild used to copy the payload and re-emit those lies.
            view.check_string(off)?;
            out.extend_from_slice(&size.to_le_bytes());
            out.extend_from_slice(&capacity.to_le_bytes());
            out.extend_from_slice(&length.to_le_bytes());
            out.extend_from_slice(view.read_bytes(off + 32, size)?);
            report.copied_string_bytes += size;
            let slack = capacity.checked_sub(size).ok_or(RegionError::DecodeShape {
                offset: off,
                reason: "string size exceeds capacity",
            })?;
            if slack > 0 {
                out.extend_from_slice(view.read_bytes(off + 32 + size, slack)?);
                report.slack_bytes += slack;
            }
        } else if tag == abi::TAG_MPZ {
            kind = "mpz";
            // Walk's `check_mpz` refuses zero live limbs, alloc < |size|,
            // and a limb pointer that is not the inline block after this
            // object. Copying from `deref(limb_raw)` first would treat
            // another object's bytes as this number whenever that address
            // was in-file, then only fail later if the new span overlapped.
            view.check_mpz(off)?;
            let packed = view.read_u64(off + 8)?;
            out.extend_from_slice(&packed.to_le_bytes());
            let limb_raw = view.read_u64(off + 16)?;
            let limb_off = view.deref(limb_raw)?;
            out.extend_from_slice(&encode_ptr(limb_off)?.to_le_bytes());
            let limbs = (((packed >> 32) as u32) as i32).unsigned_abs() as u64;
            let limb_bytes = limbs.checked_mul(8).ok_or(RegionError::DecodeShape {
                offset: off,
                reason: "mpz limb extent overflows the address space",
            })?;
            spans.push(Span {
                off: limb_off,
                bytes: view.read_bytes(limb_off, limb_bytes)?.to_vec(),
                kind: "mpz-limbs",
            });
            report.copied_mpz_limb_bytes += limb_bytes;
        } else if tag == abi::TAG_THUNK || tag == abi::TAG_TASK || tag == abi::TAG_REF {
            // Present in the walk's vocabulary but not expected in module data
            // at the pin; refuse rather than guess a size law.
            return Err(RegionError::ForbiddenTag { offset: off, tag });
        } else {
            return Err(RegionError::ForbiddenTag { offset: off, tag });
        }
        report.rederived_bytes += 8; // the header word
        spans.push(Span {
            off,
            bytes: out,
            kind,
        });
    }

    // Assemble the payload independently of its framing and trailer. Metadata
    // must never be classified as trailing object padding.
    let mut output = vec![0u8; bytes.len()];
    output[..format::OLEAN_HEADER_SIZE].copy_from_slice(&bytes[..format::OLEAN_HEADER_SIZE]);
    if envelope.version == 3 {
        output[format::OLEAN_HEADER_SIZE..envelope.payload_offset]
            .copy_from_slice(&(envelope.payload_len as u64).to_le_bytes());
    }
    report.rederived_bytes += data_start;
    spans.sort_by_key(|s| s.off);
    let mut cursor = data_start;
    for span in &spans {
        if span.off < cursor {
            return Err(RegionError::DecodeShape {
                offset: span.off,
                reason: "overlapping object spans in rebuild",
            });
        }
        let start = usize::try_from(span.off).map_err(|_| RegionError::DecodeShape {
            offset: span.off,
            reason: "rebuilt span offset exceeds the host address space",
        })?;
        let end = start
            .checked_add(span.bytes.len())
            .filter(|&end| end <= data_end)
            .ok_or(RegionError::DecodeShape {
                offset: span.off,
                reason: "rebuilt span exceeds the payload",
            })?;
        if span.off > cursor {
            let pad = &bytes[cursor as usize..start];
            let nonzero = pad.iter().filter(|&&b| b != 0).count() as u64;
            report.padding_bytes += pad.len() as u64;
            if nonzero > 0 {
                report.nonzero_padding_bytes += nonzero;
                report.findings.push(format!(
                    "nonzero padding: {nonzero} of {} bytes before {} at {:#x}",
                    pad.len(),
                    span.kind,
                    span.off
                ));
            }
            output[cursor as usize..start].copy_from_slice(pad);
        }
        output[start..end].copy_from_slice(&span.bytes);
        cursor = end as u64;
    }
    if cursor < data_end as u64 {
        let pad = &bytes[cursor as usize..data_end];
        let nonzero = pad.iter().filter(|&&b| b != 0).count() as u64;
        report.padding_bytes += pad.len() as u64;
        if nonzero > 0 {
            report.nonzero_padding_bytes += nonzero;
            report.findings.push(format!(
                "nonzero trailing padding: {nonzero} of {} bytes",
                pad.len()
            ));
        }
        output[cursor as usize..data_end].copy_from_slice(pad);
    }
    output[data_end..].copy_from_slice(&trailer);
    // Pointer/scalar re-derivation accounting: everything in spans minus the
    // declared object copy classes. Framing is accounted separately above.
    let span_total: u64 = spans.iter().map(|s| s.bytes.len() as u64).sum();
    report.rederived_bytes += span_total
        - report.copied_string_bytes
        - report.copied_sarray_bytes
        - report.copied_ctor_tail_bytes
        - report.copied_mpz_limb_bytes
        - report.slack_bytes
        - 8 * report.objects as u64;
    Ok((output, report))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The committed pilot: emitted by the pinned binary (regeneration protocol
    /// on bead franken_lean-0vf, comments 1707/1710), byte-deterministic.
    const PILOT: &[u8] = include_bytes!("../fixtures/g05_pilot.olean");

    #[test]
    fn the_rebuilt_pilot_is_byte_identical_and_the_accounting_is_pinned() {
        let (out, report) = rebuild(PILOT).expect("the pilot rebuilds");
        assert_eq!(out.len(), PILOT.len());
        let first_diff = out.iter().zip(PILOT.iter()).position(|(a, b)| a != b);
        assert_eq!(
            first_diff, None,
            "rebuild diverges at byte {first_diff:?}; report: {report:#?}"
        );
        // The identity is not a copy: most of the file is re-derived.
        // The full accounting, pinned from measurement (a regenerated fixture
        // moves these WITH the fixture, in one commit). The mutation campaign's
        // design pass demanded exact pins: without them, a mutant that shuffles
        // bytes between accounting classes (slack vs padding) survives because
        // the byte-diff cannot see bookkeeping.
        assert_eq!(report.objects, 2407, "object census");
        assert_eq!(report.rederived_bytes, 69_888, "re-derived census");
        assert_eq!(report.copied_string_bytes, 1_315, "string census");
        assert_eq!(report.copied_sarray_bytes, 0, "sarray census");
        assert_eq!(report.copied_ctor_tail_bytes, 14_576, "ctor-tail census");
        assert_eq!(
            report.copied_mpz_limb_bytes, 16,
            "mpz-limb census (the big literal)"
        );
        assert_eq!(report.copied_library_id_bytes, 0, "v2 has no library table");
        assert_eq!(report.padding_bytes, 589, "padding census");
        assert_eq!(
            report.nonzero_padding_bytes, 0,
            "nonzero padding is a hidden freedom"
        );
        assert_eq!(report.slack_bytes, 0, "slack census");
        assert!(report.findings.is_empty(), "{:?}", report.findings);
        assert!(
            report.rederived_bytes > report.copied_string_bytes + report.copied_ctor_tail_bytes,
            "re-derivation must dominate declared copies"
        );
        // The freedom table is bound to the measurement that makes it
        // exhaustive: exactly one row (base_addr), versioned, every field
        // non-empty - and the zero-findings corpus sweep above is what earns
        // the word "exhaustive".
        assert!(
            FREEDOM_TABLE_SCHEMA
                .rsplit_once('/')
                .is_some_and(|(_, v)| v.bytes().all(|b| b.is_ascii_digit())),
            "{FREEDOM_TABLE_SCHEMA}"
        );
        assert_eq!(SERIALIZATION_FREEDOMS.len(), 1, "freedom census");
        let row = &SERIALIZATION_FREEDOMS[0];
        assert_eq!(row.name, "base_addr");
        for field in [
            row.class,
            row.read_rebuild_policy,
            row.fresh_emission_policy,
        ] {
            assert!(
                !field.trim().is_empty(),
                "a freedom row with an empty policy"
            );
        }
    }

    /// Locate the pinned Reference stdlib (the kernel_replay pattern): override
    /// with FLN_REFERENCE_LIB, default to the elan-installed pin, fail closed
    /// when `FLN_REQUIRE_REFERENCE` is set, or typed skip when absent — the
    /// committed pilot covers the format; this cell is the corpus-scale claim.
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
            let p = root
                .join("toolchains")
                .join(format!("leanprover--lean4---{tag}"))
                .join("lib/lean");
            if is_valid(&p) {
                return Some(p);
            }
        }
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but pinned Reference stdlib {tag} is absent"
        );
        None
    }

    #[test]
    fn every_shipped_stdlib_olean_rebuilds_byte_identical() {
        // The corpus-scale half of acceptance (a): EVERY shipped module image —
        // no sampling, because a filter that continues is a sampler — rebuilds
        // byte-identical in EVERY physical part, with every finding named. A
        // module-system chain's `.olean.server` and `.olean.private` are
        // rebuilt against the earlier parts, the address space Lean loads them
        // in (bead franken_lean-etj.1). Typed skip without the pin.
        let Some(lib) = reference_lib() else {
            eprintln!("SKIP: pinned Reference stdlib not installed");
            return;
        };
        let mut paths = Vec::new();
        let mut stack = vec![lib];
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).expect("readable stdlib dir") {
                let p = entry.expect("dir entry").path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|e| e == "olean") {
                    paths.push(p);
                }
            }
        }
        paths.sort();
        // The pin's population, held exactly: 2,591 module images, of which
        // 2,588 are module-system chains (`.olean`, `.olean.server`,
        // `.olean.private`), so 7,767 physical parts and 5,176 companions.
        assert_eq!(
            paths.len(),
            2_591,
            "the pinned v4.36.0 stdlib ships 2,591 module images"
        );
        // The private parts alone are ~1.3 GiB at the pin, four times the
        // exported parts, so the images are swept on scoped threads. Every
        // image is still visited; only the tallies are merged.
        #[derive(Default)]
        struct Sweep {
            chains: usize,
            physical_parts: usize,
            identical: usize,
            companions_identical: usize,
            // Pointer words crossing into an earlier part, by load position.
            dependency_pointers: [u64; 3],
            failures: Vec<String>,
            findings: Vec<String>,
        }
        fn sweep(images: &[std::path::PathBuf]) -> Sweep {
            let companion = |exported: &std::path::Path, suffix: &str| {
                let mut name = exported.as_os_str().to_os_string();
                name.push(suffix);
                std::path::PathBuf::from(name)
            };
            let mut s = Sweep::default();
            for p in images {
                let server = companion(p, ".server");
                let private = companion(p, ".private");
                let part_paths = match (server.is_file(), private.is_file()) {
                    (false, false) => vec![p.clone()],
                    (true, true) => {
                        s.chains += 1;
                        vec![p.clone(), server, private]
                    }
                    _ => {
                        s.failures
                            .push(format!("{}: partial module-system chain", p.display()));
                        continue;
                    }
                };
                let originals: Vec<Vec<u8>> = part_paths
                    .iter()
                    .map(|path| std::fs::read(path).expect("readable olean part"))
                    .collect();
                let loaded: Vec<&[u8]> = originals.iter().map(Vec::as_slice).collect();
                s.physical_parts += originals.len();
                for (index, (path, original)) in part_paths.iter().zip(&originals).enumerate() {
                    // Each part against exactly the parts Lean loads before it.
                    match rebuild_with_dependencies(original, &loaded[..index]) {
                        Ok((out, report)) => {
                            if out == *original {
                                s.identical += 1;
                                s.companions_identical += usize::from(index > 0);
                            } else {
                                let first = out
                                    .iter()
                                    .zip(original.iter())
                                    .position(|(a, b)| a != b)
                                    .map(|i| i as i64)
                                    .unwrap_or(-1);
                                s.failures
                                    .push(format!("{}: diverges at byte {first}", path.display()));
                            }
                            s.dependency_pointers[index] += report.dependency_pointers;
                            for f in report.findings {
                                s.findings.push(format!("{}: {f}", path.display()));
                            }
                        }
                        Err(e) => s
                            .failures
                            .push(format!("{}: refused: {e:?}", path.display())),
                    }
                }
                if s.failures.len() > 10 {
                    break; // ten named failures is a report, not a sampler
                }
            }
            s
        }
        let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(16));
        let swept: Vec<Sweep> = std::thread::scope(|scope| {
            let handles: Vec<_> = paths
                .chunks(paths.len().div_ceil(workers))
                .map(|images| scope.spawn(move || sweep(images)))
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().expect("sweep worker"))
                .collect()
        });
        let mut chains = 0usize;
        let mut physical_parts = 0usize;
        let mut identical = 0usize;
        let mut companions_identical = 0usize;
        let mut dependency_pointers = [0u64; 3];
        let mut failures: Vec<String> = Vec::new();
        let mut findings: Vec<String> = Vec::new();
        for s in swept {
            chains += s.chains;
            physical_parts += s.physical_parts;
            identical += s.identical;
            companions_identical += s.companions_identical;
            for (total, part) in dependency_pointers.iter_mut().zip(s.dependency_pointers) {
                *total += part;
            }
            failures.extend(s.failures);
            findings.extend(s.findings);
        }
        assert!(
            failures.is_empty(),
            "rebuild failures ({} of {} physical parts identical):\n{}",
            identical,
            physical_parts,
            failures.join("\n")
        );
        assert_eq!(chains, 2_588, "module-system chains at the pin");
        assert_eq!(physical_parts, 7_767, "physical parts at the pin");
        assert_eq!(identical, physical_parts);
        assert_eq!(companions_identical, 2 * chains, "every companion part");
        // Anti-vacuity for the companion path: an exported part owns every
        // object it names, and both companion kinds really do point into
        // earlier parts, so the cross-part re-derivation is what was measured.
        assert_eq!(dependency_pointers[0], 0, "exported parts are standalone");
        assert!(
            dependency_pointers[1] > 0 && dependency_pointers[2] > 0,
            "companions never crossed into an earlier part: {dependency_pointers:?}"
        );
        eprintln!(
            "rebuilt {physical_parts} parts byte-identical: {} module images, {chains} chains, \
             {companions_identical} companion parts; dependency pointers server={} private={}",
            paths.len(),
            dependency_pointers[1],
            dependency_pointers[2]
        );
        assert!(
            findings.is_empty(),
            "named findings (candidate freedom rows):\n{}",
            findings.join("\n")
        );
    }

    /// A companion part built against the committed pilot, which stands in for
    /// the exported part: the root is a local one-field constructor whose
    /// field is `field`, a word the companion stores but whose target it does
    /// not own.
    fn pilot_companion(field: u64) -> Vec<u8> {
        let pilot = OleanView::parse(PILOT).expect("pilot").header.base_addr;
        // Two alignment units above the pilot's base, which keeps the two
        // address ranges disjoint only while the pilot is shorter than two
        // units: asserted, not assumed.
        let base = pilot + 2 * format::REGION_ALIGN as u64;
        assert!(
            PILOT.len() < 2 * format::REGION_ALIGN,
            "pilot outgrew the gap"
        );
        let base_field = format::OLEAN_HEADER_FIELDS
            .iter()
            .find(|field| field.name == "base_addr")
            .expect("generated base_addr field");
        let mut file = PILOT[..format::OLEAN_HEADER_SIZE].to_vec();
        file[base_field.offset..base_field.offset + 8].copy_from_slice(&base.to_le_bytes());
        let ctor = base + format::OLEAN_HEADER_SIZE as u64 + 8;
        file.extend_from_slice(&ctor.to_le_bytes());
        file.extend_from_slice(&header_word(0, 1, 16).to_le_bytes());
        file.extend_from_slice(&field.to_le_bytes());
        file
    }

    fn pilot_root() -> u64 {
        let root = format::OLEAN_HEADER_SIZE;
        u64::from_le_bytes(PILOT[root..root + 8].try_into().expect("root word"))
    }

    #[test]
    fn a_companion_rebuilds_against_its_predecessor_and_never_emits_its_objects() {
        let sidecar = pilot_companion(pilot_root());

        // Standalone, the pointer into the pilot is out of bounds: this is
        // the shape that kept every companion from round-tripping.
        assert!(
            matches!(
                rebuild(&sidecar),
                Err(RegionError::PtrOutOfBounds { ptr, .. }) if ptr == pilot_root()
            ),
            "a companion is not a standalone region"
        );

        let (out, report) =
            rebuild_with_dependencies(&sidecar, &[PILOT]).expect("companion rebuild");
        assert_eq!(out, sidecar);
        assert_eq!(report.objects, 1, "only the companion's own constructor");
        assert_eq!(report.dependency_pointers, 1, "its one field crosses");
        assert_eq!(report.padding_bytes, 0);
        assert!(report.findings.is_empty(), "{:?}", report.findings);

        // The chain door rebuilds both parts, each in its own address space,
        // and the exported part's accounting is exactly the standalone one.
        let chain = rebuild_module_parts(&[PILOT, &sidecar]).expect("chain rebuild");
        assert_eq!(chain.len(), 2);
        assert_eq!(chain[0].0, PILOT);
        assert_eq!(chain[0].1, rebuild(PILOT).expect("pilot").1);
        assert_eq!(chain[0].1.dependency_pointers, 0);
        assert_eq!((&chain[1].0, &chain[1].1), (&out, &report));
    }

    #[test]
    fn a_companion_pointer_into_the_middle_of_a_foreign_object_is_refused() {
        // Word-aligned and inside the pilot's payload, so `deref` accepts it;
        // but it names the root object's first field, not an object.
        let sidecar = pilot_companion(pilot_root() + 8);
        assert!(
            matches!(
                rebuild_with_dependencies(&sidecar, &[PILOT]),
                Err(RegionError::NonPersistentRc { offset, .. }) if offset == pilot_root() + 8
            ),
            "a mid-object pointer must refuse, never be reproduced"
        );
    }

    #[test]
    fn a_flipped_pointer_field_is_refused_not_reproduced() {
        // Corrupt one high byte of the root slot's pointer: deref must refuse
        // (out of bounds), never silently rebuild a different graph.
        let mut bad = PILOT.to_vec();
        let root_off = crate::format::OLEAN_HEADER_SIZE;
        bad[root_off + 6] ^= 0x40;
        assert!(
            rebuild(&bad).is_err(),
            "a corrupted root pointer must refuse"
        );
    }

    #[test]
    fn a_nonzero_padding_byte_is_reported_and_still_reproduced() {
        // The finding path guards an empty population (pilot and the whole
        // 2433-file corpus both measure zero nonzero-padding), so only a plant
        // keeps it alive — the repaired-population lesson. Scan for the first
        // inter-object pad byte by flipping candidates until the report says
        // exactly one nonzero pad byte; the rebuild must still reproduce it
        // (padding is copied) while NAMING it.
        let mut found = false;
        for i in (crate::format::OLEAN_HEADER_SIZE + 8)..PILOT.len() {
            let mut planted = PILOT.to_vec();
            if planted[i] != 0 {
                continue;
            }
            planted[i] = 0xAA;
            let Ok((out, report)) = rebuild(&planted) else {
                continue; // flipped a structural zero, not padding
            };
            if report.nonzero_padding_bytes == 1 {
                assert_eq!(out, planted, "padding must be reproduced, not laundered");
                assert!(
                    report
                        .findings
                        .iter()
                        .any(|f| f.contains("nonzero padding")),
                    "the finding must be NAMED: {:?}",
                    report.findings
                );
                found = true;
                break;
            }
        }
        assert!(
            found,
            "no pad byte locatable — the plant lost its population"
        );
    }

    #[test]
    fn a_string_whose_size_exceeds_capacity_refuses_typed() {
        // The campaign's M9: relaxing checked_sub to saturating_sub survived
        // every other cell because nothing constructs the inconsistent shape.
        // Locate a real string object in the pilot and corrupt its capacity
        // below its size: the rebuild must REFUSE, never saturate slack to
        // zero and reproduce a structurally-lying object.
        let view = OleanView::parse(PILOT).expect("pilot parses");
        let data_start = crate::format::OLEAN_HEADER_SIZE as u64;
        let mut string_off = None;
        let mut probe = data_start + 8;
        while probe + 8 < PILOT.len() as u64 {
            if let Ok((tag, _, _)) = view.obj_header(probe)
                && tag == abi::TAG_STRING
                && view.read_u64(probe + 8).unwrap_or(0) > 1
            {
                string_off = Some(probe);
                break;
            }
            probe += 8;
        }
        let off = string_off.expect("the pilot contains a string object") as usize;
        let mut bad = PILOT.to_vec();
        bad[off + 16..off + 24].copy_from_slice(&0u64.to_le_bytes());
        match rebuild(&bad) {
            Err(RegionError::DecodeShape { reason, .. }) => {
                assert!(reason.contains("capacity"), "wrong refusal: {reason}");
            }
            Err(other) => panic!("refused, but not by the capacity law: {other:?}"),
            Ok(_) => panic!("a size>capacity string was rebuilt instead of refused"),
        }

        // Walk refuses size == 0 before touching the payload. Rebuild used
        // to emit a NUL-less string and only trip size>capacity via slack.
        let mut empty = PILOT.to_vec();
        empty[off + 8..off + 16].copy_from_slice(&0u64.to_le_bytes());
        match rebuild(&empty) {
            Err(RegionError::DecodeShape { reason, .. }) => {
                assert!(reason.contains("size is 0"), "wrong refusal: {reason}");
            }
            Err(other) => panic!("refused, but not by the size-0 law: {other:?}"),
            Ok(_) => panic!("a size-0 string was rebuilt instead of refused"),
        }
    }

    #[test]
    fn hostile_headers_refuse_typed_never_panic() {
        for junk in [&b""[..], &b"olean"[..], &[0u8; 100][..]] {
            assert!(rebuild(junk).is_err());
        }
        let mut truncated = PILOT.to_vec();
        truncated.truncate(PILOT.len() / 2);
        assert!(
            rebuild(&truncated).is_err(),
            "a truncated region must refuse"
        );
    }

    fn v3_file(payload: &[u8], libraries: &[(u64, &[u8])]) -> Vec<u8> {
        let mut file = PILOT[..format::OLEAN_HEADER_SIZE].to_vec();
        let version = format::OLEAN_HEADER_FIELDS
            .iter()
            .find(|field| field.name == "version")
            .expect("generated version field");
        file[version.offset] = 3;
        file.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        file.extend_from_slice(payload);
        file.extend_from_slice(&0u32.to_le_bytes());
        file.extend_from_slice(&(libraries.len() as u32).to_le_bytes());
        for &(base, id) in libraries {
            file.extend_from_slice(&base.to_le_bytes());
            file.extend_from_slice(&(id.len() as u32).to_le_bytes());
            file.extend_from_slice(id);
        }
        file
    }

    fn accounted_bytes(report: &RebuildReport) -> u64 {
        report.rederived_bytes
            + report.copied_string_bytes
            + report.copied_sarray_bytes
            + report.copied_ctor_tail_bytes
            + report.copied_mpz_limb_bytes
            + report.copied_library_id_bytes
            + report.padding_bytes
            + report.slack_bytes
    }

    #[test]
    fn v3_scalar_roots_rebuild_after_the_size_prefix() {
        for root in [0u64, 1, 3, u64::MAX] {
            let file = v3_file(&root.to_le_bytes(), &[]);
            let (out, report) = rebuild(&file).expect("v3 scalar-root rebuild");
            assert_eq!(out, file);
            assert_eq!(report.objects, 0);
            assert_eq!(report.padding_bytes, 0);
            assert_eq!(report.rederived_bytes, file.len() as u64);
            assert_eq!(accounted_bytes(&report), file.len() as u64);
            assert!(report.findings.is_empty());
        }
    }

    #[test]
    fn v3_rebuild_preserves_shared_object_pointers() {
        let base = OleanView::parse(PILOT).expect("pilot").header.base_addr;
        let start = format::OLEAN_HEADER_SIZE as u64 + 8;
        // Root -> ctor with two pointers to the same zero-field ctor.
        let child = base + start + 8 + 24;
        let mut payload = (base + start + 8).to_le_bytes().to_vec();
        payload.extend_from_slice(&header_word(0, 2, 24).to_le_bytes());
        payload.extend_from_slice(&child.to_le_bytes());
        payload.extend_from_slice(&child.to_le_bytes());
        payload.extend_from_slice(&header_word(0, 0, 8).to_le_bytes());
        let file = v3_file(&payload, &[]);
        let (out, report) = rebuild(&file).expect("shared v3 object graph");
        assert_eq!(out, file);
        assert_eq!(report.objects, 2, "the shared child is rebuilt once");
        assert_eq!(report.padding_bytes, 0);
        assert_eq!(accounted_bytes(&report), file.len() as u64);
    }

    #[test]
    fn v3_library_identifiers_are_content_not_padding() {
        let libraries: &[(u64, &[u8])] = &[
            (0x1234_0000, b"libleanshared.so"),
            (0, b""),
            (u64::MAX, &[0xff, 0, 0x80]),
        ];
        let file = v3_file(&1u64.to_le_bytes(), libraries);
        let (out, report) = rebuild(&file).expect("v3 library metadata rebuild");
        assert_eq!(out, file);
        assert_eq!(report.copied_library_id_bytes, 19);
        assert_eq!(report.padding_bytes, 0);
        assert_eq!(report.nonzero_padding_bytes, 0);
        assert!(report.findings.is_empty());
        assert_eq!(accounted_bytes(&report), file.len() as u64);
    }

    #[test]
    fn v3_payload_padding_does_not_absorb_relocation_metadata() {
        let mut payload = 1u64.to_le_bytes().to_vec();
        payload.extend_from_slice(&[0, 0xaa, 0, 0, 0, 0, 0, 0]);
        let file = v3_file(&payload, &[(0x10000, b"library")]);
        let (out, report) = rebuild(&file).expect("v3 padded payload rebuild");
        assert_eq!(out, file);
        assert_eq!(report.padding_bytes, 8);
        assert_eq!(report.nonzero_padding_bytes, 1);
        assert_eq!(report.copied_library_id_bytes, 7);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(accounted_bytes(&report), file.len() as u64);
    }

    #[test]
    fn v3_code_relocations_refuse_instead_of_becoming_padding() {
        let mut file = v3_file(&1u64.to_le_bytes(), &[]);
        let trailer = format::OLEAN_HEADER_SIZE + 8 + 8;
        file.truncate(trailer);
        file.extend_from_slice(&1u32.to_le_bytes());
        file.extend_from_slice(&0u64.to_le_bytes());
        file.extend_from_slice(&0u32.to_le_bytes());
        assert!(matches!(
            rebuild(&file),
            Err(RegionError::ClosureUnsupported { offset })
                if offset == (format::OLEAN_HEADER_SIZE + 8) as u64
        ));
    }

    #[test]
    fn v3_truncation_and_trailing_bytes_refuse_without_panics() {
        let file = v3_file(&1u64.to_le_bytes(), &[(0x10000, b"library")]);
        for end in 0..file.len() {
            assert!(
                rebuild(&file[..end]).is_err(),
                "accepted truncation at {end}"
            );
        }
        let mut trailing = file.clone();
        trailing.push(0);
        assert!(rebuild(&trailing).is_err());
        let mut oversized = file;
        oversized[format::OLEAN_HEADER_SIZE..format::OLEAN_HEADER_SIZE + 8]
            .copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(rebuild(&oversized).is_err());
    }

    #[test]
    fn v3_root_cannot_point_into_the_library_trailer() {
        let mut file = v3_file(&1u64.to_le_bytes(), &[(0x10000, b"library")]);
        let base = OleanView::parse(&file)
            .expect("v3 envelope")
            .header
            .base_addr;
        let root = format::OLEAN_HEADER_SIZE + 8;
        let trailer_pointer = base + root as u64 + 8;
        file[root..root + 8].copy_from_slice(&trailer_pointer.to_le_bytes());
        assert!(rebuild(&file).is_err(), "metadata is not an object region");
    }
}
