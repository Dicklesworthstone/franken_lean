//! fln-wgp slice 1: the compacted-region engine end to end — compact /
//! relocate / audit / materialize round-trips with sharing, the corruption
//! fault matrix, and the REAL-olean mmap path (G0-1 promoted to the
//! production machinery). Safe code throughout (`forbid(unsafe_code)`).

#![forbid(unsafe_code)]

use fln_rt::obj::Obj;
use fln_rt::region::{
    AtomicCreateError, AtomicCreateStep, AtomicWriteError, AtomicWriteStep, RegionFault,
    atomic_staging_path, canonical_digest, compact, materialize, parse_olean_envelope, relocate,
    write_file_atomic_controlled, write_file_atomic_new, write_file_atomic_new_controlled,
};
use fln_unsafe_region::mapping::RegionMapping;
use std::sync::{Mutex, MutexGuard};

static TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

/// A representative graph over every slice-1 category, with real sharing
/// (the string leaf is referenced from two parents).
fn sample_graph() -> Obj {
    let shared = Obj::mk_string("shared-leaf");
    let pair = Obj::mk_ctor(2, vec![shared.clone_ref(), Obj::mk_nat(41)], &[0xEE; 4]);
    let big = Obj::mk_mpz(&[0xDEAD_BEEF_u64, 7], true);
    let scalars = Obj::mk_sarray(4, &[1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]);
    let cell = Obj::mk_ref(shared.clone_ref());
    let delayed = Obj::mk_thunk_value(Obj::mk_nat(7));
    let done = Obj::mk_task_pure(shared.clone_ref());
    let promised = Obj::mk_promise(done.clone_ref());
    Obj::mk_array(vec![
        pair,
        shared,
        big,
        scalars,
        cell,
        delayed,
        done,
        promised,
        Obj::mk_nat(0),
    ])
}

const BASE_A: u64 = 0x7000_0000_0000;
const BASE_B: u64 = 0x9000_0500_0000;

#[test]
fn compact_relocate_materialize_fixpoint() {
    let _g = lock();
    let bytes1 = compact(&sample_graph(), BASE_A).expect("compact");

    // Audit at the stored base: zero pointer rewrites, every law checked.
    let mut audit_copy = bytes1.clone();
    let audit = relocate(&mut audit_copy, BASE_A, BASE_A).expect("audit");
    assert_eq!(audit.pointers_fixed, 0);
    assert_eq!(audit_copy, bytes1, "auditing must not rewrite anything");
    assert!(
        audit.objects >= 4,
        "graph has at least array+ctor+string+mpz"
    );

    // Relocate to a different base: digests are relocation-invariant.
    let mut moved = bytes1.clone();
    let report = relocate(&mut moved, BASE_A, BASE_B).expect("relocate");
    assert!(report.pointers_fixed > 0);
    assert_eq!(
        canonical_digest(&bytes1, BASE_A).expect("digest a"),
        canonical_digest(&moved, BASE_B).expect("digest b"),
        "canonical digest must not depend on the load address"
    );

    // Materialize from the moved image and re-compact: the fixpoint law.
    let rebuilt = materialize(&moved, BASE_B).expect("materialize");
    let bytes2 = compact(&rebuilt, BASE_A).expect("recompact");
    assert_eq!(
        bytes1, bytes2,
        "compact ∘ materialize is the identity on region bytes"
    );
}

#[test]
fn sharing_is_preserved_not_duplicated() {
    let _g = lock();
    // Two parents share one string; the region must contain the string once.
    let shared = Obj::mk_string("only-once");
    let root = Obj::mk_array(vec![
        Obj::mk_ctor(0, vec![shared.clone_ref()], &[]),
        Obj::mk_ctor(0, vec![shared.clone_ref()], &[]),
        shared,
    ]);
    let bytes = compact(&root, BASE_A).expect("compact");
    let needle = b"only-once";
    let count = bytes.windows(needle.len()).filter(|w| w == needle).count();
    assert_eq!(count, 1, "shared subgraphs are deduplicated by identity");
    // And the round trip keeps the dedup (fixpoint again).
    let rebuilt = {
        let mut moved = bytes.clone();
        relocate(&mut moved, BASE_A, BASE_B).expect("relocate");
        materialize(&moved, BASE_B).expect("materialize")
    };
    assert_eq!(compact(&rebuilt, BASE_A).expect("recompact"), bytes);
}

#[test]
fn compact_preserves_reverse_emission_and_forward_slots_across_retries() {
    let _g = lock();
    let shared = Obj::mk_ctor(1, vec![], &[]);
    let twin = Obj::mk_ctor(1, vec![], &[]);
    let nested = Obj::mk_ctor(
        2,
        vec![shared.clone_ref(), Obj::mk_nat(3), twin, shared.clone_ref()],
        &[0x5a; 3],
    );
    let root = Obj::mk_array(vec![
        Obj::mk_nat(0),
        nested.clone_ref(),
        Obj::mk_array(vec![]),
        nested,
        shared,
    ]);
    // Word 0 is the root pointer. The rightmost sibling is emitted first
    // (1), then its distinct twin (2) during the nested ctor's retry (3).
    // The empty array (9) follows the padded ctor, then the root (12).
    for base in [0, BASE_A] {
        let bytes = compact(&root, base).unwrap();
        let (chunks, remainder) = bytes.as_chunks::<8>();
        assert!(remainder.is_empty());
        let words: Vec<_> = chunks.iter().copied().map(u64::from_le_bytes).collect();
        let ptr = |index: u64| base + 8 * index;
        assert_eq!(words.len(), 20);
        assert_eq!(words[0], ptr(12));
        assert_eq!(words[1], words[2]);
        assert_eq!(&words[4..8], &[ptr(1), 7, ptr(2), ptr(1)]);
        assert_eq!(words[8], 0x5a5a5a);
        assert_eq!(&words[10..12], &[0, 0]);
        assert_eq!(&words[13..], &[5, 5, 1, ptr(3), ptr(9), ptr(3), ptr(1)]);
        assert_eq!(fln_rt::region::audit(&bytes, base).unwrap().objects, 5);
    }
}

#[test]
fn compact_reports_the_rightmost_pending_child_fault_first() {
    let _g = lock();
    let empty = Obj::mk_ref(Obj::mk_nat(1));
    let _ = empty.ref_take();
    let closure = Obj::mk_closure(1, vec![]);
    let array = Obj::mk_array(vec![closure.clone_ref(), Obj::mk_nat(0), empty.clone_ref()]);
    assert_eq!(
        compact(&array, BASE_A),
        Err(RegionFault::BuildShape {
            reason: "ref cell is empty",
        })
    );
    let ctor = Obj::mk_ctor(0, vec![empty, Obj::mk_nat(0), closure], &[]);
    assert_eq!(
        compact(&ctor, BASE_A),
        Err(RegionFault::UnsupportedCategory {
            tag: fln_rt::abi::TAG_CLOSURE,
            operation: "compact",
        })
    );
}

#[test]
fn scalar_root_region() {
    let _g = lock();
    let bytes = compact(&Obj::mk_nat(77), BASE_A).expect("compact scalar");
    assert_eq!(bytes.len(), 8, "a scalar root is just the root word");
    let m = materialize(&bytes, BASE_A).expect("materialize scalar");
    assert!(m.is_scalar());
    assert_eq!(m.unbox(), 77);
}

#[test]
fn opaque_subgraph_capture_preserves_bytes_sharing_and_relocation() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let graph = sample_graph();
    let bytes = compact(&graph, BASE_A).expect("source region");
    let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let index = SubgraphCapture::new(&bytes, BASE_A).expect("index");
    let captured = index.capture(root, bytes.len()).expect("capture");
    assert_eq!(
        index.captured_size(root, bytes.len()).unwrap(),
        captured.len()
    );
    // Independent existing writer and materializer establish that all payload
    // categories and shared edges survived, rather than checking just a digest.
    assert_eq!(
        captured,
        compact(&graph, 0).expect("independent compaction")
    );
    let rebuilt = materialize(&captured, 0).expect("captured region is executable data");
    assert_eq!(compact(&rebuilt, BASE_A).expect("round trip"), bytes);
    assert!(matches!(
        index.capture(root, captured.len() - 1),
        Err(RegionFault::CaptureBudgetExhausted { .. })
    ));
    assert_eq!(index.capture(root, captured.len()).unwrap(), captured);
    for budget in 0..=captured.len() {
        assert_eq!(
            index.captured_size(root, budget),
            index.capture(root, budget).map(|payload| payload.len()),
            "sizing and copying have identical byte-boundary refusals at {budget}"
        );
    }

    let mut relocated = bytes.clone();
    relocate(&mut relocated, BASE_A, BASE_B).unwrap();
    let relocated_root = u64::from_le_bytes(relocated[..8].try_into().unwrap());
    assert_eq!(
        SubgraphCapture::new(&relocated, BASE_B)
            .unwrap()
            .capture(relocated_root, bytes.len())
            .unwrap(),
        captured
    );
}

#[test]
fn opaque_capture_across_three_regions_preserves_shared_graphs_in_load_order() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let graph = sample_graph();
    let earlier = compact(&graph, BASE_B).unwrap();
    let earlier_root = u64::from_le_bytes(earlier[..8].try_into().unwrap());
    let middle_value = Obj::mk_ctor(3, vec![graph.clone_ref()], &[0xAB; 8]);
    let mut middle = compact(&Obj::mk_ctor(3, vec![Obj::mk_nat(0)], &[0xAB; 8]), BASE_A).unwrap();
    let middle_root = u64::from_le_bytes(middle[..8].try_into().unwrap());
    middle[16..24].copy_from_slice(&earlier_root.to_le_bytes());
    let later_base = BASE_A + 0x10000;
    let mut later = compact(
        &Obj::mk_array(vec![Obj::mk_nat(0), Obj::mk_nat(0), Obj::mk_nat(0)]),
        later_base,
    )
    .unwrap();
    let later_root = u64::from_le_bytes(later[..8].try_into().unwrap());
    for (index, pointer) in [earlier_root, middle_root, earlier_root]
        .into_iter()
        .enumerate()
    {
        later[32 + index * 8..40 + index * 8].copy_from_slice(&pointer.to_le_bytes());
    }
    let index = SubgraphCapture::from_regions(&[
        (&earlier, BASE_B),
        (&middle, BASE_A),
        (&later, later_base),
    ])
    .expect("dependencies follow load order even when addresses decrease");
    let expected_value = Obj::mk_array(vec![graph.clone_ref(), middle_value, graph]);
    let expected = compact(&expected_value, 0).unwrap();
    let captured = index.capture(later_root, expected.len()).unwrap();
    assert_eq!(
        index.captured_size(later_root, expected.len()).unwrap(),
        expected.len()
    );
    assert_eq!(
        captured, expected,
        "independent writer pins all categories and sharing"
    );
    let rebuilt = materialize(&captured, 0).unwrap();
    assert_eq!(compact(&rebuilt, 0).unwrap(), expected);
    assert!(matches!(
        index.capture(later_root, expected.len() - 1),
        Err(RegionFault::CaptureBudgetExhausted { .. })
    ));
    assert_eq!(index.capture(later_root, expected.len()).unwrap(), expected);
    assert_eq!(
        index.captured_size(later_root, expected.len() - 1),
        index
            .capture(later_root, expected.len() - 1)
            .map(|payload| payload.len())
    );
    assert_eq!(
        index.capture(earlier_root, earlier.len()).unwrap(),
        compact(&sample_graph(), 0).unwrap()
    );
}

#[test]
fn opaque_capture_keeps_canonical_bytes_across_fresh_address_indexes() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let shared = Obj::mk_string("shared λ🙂 leaf");
    let graph = Obj::mk_array(
        (0..257)
            .map(|index| Obj::mk_ctor(3, vec![shared.clone_ref(), Obj::mk_nat(index)], &[0xAB; 8]))
            .collect(),
    );
    let expected = compact(&graph, 0).unwrap();
    for base in [BASE_A, BASE_B] {
        let bytes = compact(&graph, base).unwrap();
        let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        for _ in 0..4 {
            // Rebuilding the index or relocating the input must preserve
            // object order, sharing, padding and byte charges.
            let capture = SubgraphCapture::new(&bytes, base).unwrap();
            assert_eq!(capture.capture(root, expected.len()).unwrap(), expected);
            assert_eq!(
                capture.captured_size(root, expected.len()).unwrap(),
                expected.len()
            );
            assert_eq!(
                capture.capture(root, expected.len() - 1),
                Err(RegionFault::CaptureBudgetExhausted {
                    required: expected.len(),
                    limit: expected.len() - 1,
                })
            );
        }
    }
}

#[test]
fn opaque_capture_accepts_exactly_the_compacted_object_starts() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    // Three-word objects exercise every bit position of a 64-word block.
    // The string then spans several blocks with no object starts.
    let mut values: Vec<_> = (0..129)
        .map(|i| Obj::mk_ctor(2, vec![Obj::mk_nat(i)], &[0xAA; 8]))
        .collect();
    values.push(Obj::mk_string(&"λ".repeat(1024)));
    values.push(Obj::mk_string("after the gap"));
    let expected: Vec<_> = values.iter().map(|v| compact(v, 0).unwrap()).collect();
    let graph = Obj::mk_array(values);
    let canonical = compact(&graph, 0).unwrap();
    for base in [0, BASE_B + 8, u64::MAX - 7 - canonical.len() as u64] {
        let bytes = compact(&graph, base).unwrap();
        let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let index = SubgraphCapture::new(&bytes, base).unwrap();
        // Read the writer's actual array slots independently of the index.
        let slots = &bytes[(root - base) as usize + 24..];
        let mut entries = std::collections::BTreeMap::new();
        assert_eq!(slots.len(), 8 * expected.len());
        for (&slot, value) in slots.as_chunks::<8>().0.iter().zip(&expected) {
            let pointer = u64::from_le_bytes(slot);
            assert!(entries.insert(pointer, value).is_none());
        }
        entries.insert(root, &canonical);
        for offset in (0..=bytes.len()).step_by(2) {
            let pointer = base + offset as u64;
            if let Some(want) = entries.get(&pointer) {
                assert_eq!(&index.capture(pointer, want.len()).unwrap(), *want);
                assert_eq!(index.captured_size(pointer, want.len()), Ok(want.len()));
            } else {
                let fault = RegionFault::PtrOutOfBounds {
                    offset: 0,
                    ptr: pointer,
                };
                assert_eq!(index.capture(pointer, bytes.len()), Err(fault.clone()));
                assert_eq!(index.captured_size(pointer, bytes.len()), Err(fault));
            }
        }
    }
}

#[test]
fn opaque_capture_keeps_interleaved_scalar_slots_and_shared_child_positions() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let shared = Obj::mk_string("shared λ🙂");
    let nested = Obj::mk_ctor(
        3,
        vec![
            Obj::mk_nat(13),
            shared.clone_ref(),
            Obj::mk_nat(0),
            shared.clone_ref(),
        ],
        &[0xAB; 8],
    );
    let graph = Obj::mk_array(vec![
        Obj::mk_nat(11),
        shared.clone_ref(),
        Obj::mk_nat(0),
        nested,
        Obj::mk_nat(2),
        shared,
        Obj::mk_nat(3),
    ]);
    let expected = compact(&graph, 0).unwrap();
    for base in [BASE_A, BASE_B] {
        let bytes = compact(&graph, base).unwrap();
        let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let capture = SubgraphCapture::new(&bytes, base).unwrap();
        assert_eq!(capture.capture(root, expected.len()).unwrap(), expected);
        assert_eq!(
            capture.captured_size(root, expected.len()).unwrap(),
            expected.len()
        );
        assert_eq!(
            capture.capture(root, expected.len() - 1),
            Err(RegionFault::CaptureBudgetExhausted {
                required: expected.len(),
                limit: expected.len() - 1,
            })
        );
        // A boxed scalar is a root value, never a cached object index.
        let scalar = compact(&Obj::mk_nat(13), 0).unwrap();
        let scalar_root = u64::from_le_bytes(scalar[..8].try_into().unwrap());
        assert_eq!(capture.capture(scalar_root, scalar.len()).unwrap(), scalar);
    }
}

#[test]
fn opaque_capture_keeps_each_roots_edges_separate_across_index_growth() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let mut regions = Vec::new();
    let mut expected = Vec::new();
    for width in [1, 0, 129, 3, 0, 1025, 2] {
        let leaf = Obj::mk_string(&format!("shared leaf {width}"));
        let value = Obj::mk_array((0..width).map(|_| leaf.clone_ref()).collect());
        let base = BASE_B - regions.len() as u64 * 0x10000;
        regions.push((compact(&value, base).unwrap(), base));
        expected.push(compact(&value, 0).unwrap());
    }
    let parts: Vec<_> = regions.iter().map(|(b, a)| (b.as_slice(), *a)).collect();
    let index = SubgraphCapture::from_regions(&parts).unwrap();
    for ((bytes, _), want) in parts.iter().zip(expected).rev() {
        let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        assert_eq!(index.captured_size(root, want.len()).unwrap(), want.len());
        assert_eq!(index.capture(root, want.len()).unwrap(), want);
        assert_eq!(
            index.captured_size(root, want.len() - 1),
            Err(RegionFault::CaptureBudgetExhausted {
                required: want.len(),
                limit: want.len() - 1,
            })
        );
    }
}

#[test]
fn raw_region_entry_points_refuse_misaligned_bases_before_rewriting() {
    use fln_rt::region::{audit, audit_with_dependencies};
    let _g = lock();
    let graph = Obj::mk_string("heap λ🙂");
    for base in [0, 8, BASE_A, BASE_A + size_of::<u64>() as u64, BASE_B] {
        // Raw payloads need word alignment, not an envelope's larger mapping
        // alignment. In particular an aligned offset must remain valid.
        let bytes = compact(&graph, base).unwrap();
        audit(&bytes, base).unwrap();
        let rebuilt = materialize(&bytes, base).unwrap();
        assert!(!rebuilt.is_scalar());
        assert_eq!(compact(&rebuilt, base).unwrap(), bytes);
    }
    let bytes = compact(&graph, BASE_A).unwrap();
    for base in 1..8 {
        let expected = RegionFault::MisalignedBase { base };
        assert_eq!(compact(&graph, base), Err(expected.clone()));
        assert_eq!(audit(&bytes, base), Err(expected.clone()));
        assert_eq!(
            audit_with_dependencies(
                &bytes,
                base,
                &[fln_rt::region::RegionDependency {
                    base: BASE_B,
                    len: 8,
                }],
            ),
            Err(expected.clone())
        );
        assert_eq!(canonical_digest(&bytes, base), Err(expected.clone()));
        assert!(matches!(
            materialize(&bytes, base),
            Err(RegionFault::MisalignedBase { base: observed }) if observed == base
        ));
        let mut moved = bytes.clone();
        assert_eq!(relocate(&mut moved, BASE_A, base), Err(expected.clone()));
        assert_eq!(
            moved, bytes,
            "invalid target {base} must not rewrite a pointer"
        );
        assert_eq!(relocate(&mut moved, base, BASE_B), Err(expected));
        assert_eq!(
            moved, bytes,
            "invalid source {base} must not rewrite a pointer"
        );
    }
    // Without the base check an odd relocated heap root is mistaken for a Nat
    // before materialize even inspects the heap object that follows it.
    let mut odd_image = bytes;
    odd_image[..8].copy_from_slice(&9u64.to_le_bytes());
    assert!(matches!(
        materialize(&odd_image, 1),
        Err(RegionFault::MisalignedBase { base: 1 })
    ));
}

#[test]
fn raw_region_entry_points_refuse_wrapping_address_ranges() {
    use fln_rt::region::audit;
    let _g = lock();
    let graph = Obj::mk_string("heap λ🙂");
    let bytes = compact(&graph, BASE_A).unwrap();
    let expected = RegionFault::BuildShape {
        reason: "region address range overflows",
    };
    for base in [u64::MAX - 7, u64::MAX - 15, u64::MAX - 31] {
        assert_eq!(compact(&graph, base), Err(expected.clone()));
        assert_eq!(audit(&bytes, base), Err(expected.clone()));
        assert_eq!(canonical_digest(&bytes, base), Err(expected.clone()));
        assert!(matches!(
            materialize(&bytes, base),
            Err(RegionFault::BuildShape {
                reason: "region address range overflows"
            })
        ));
        let mut moved = bytes.clone();
        assert_eq!(relocate(&mut moved, BASE_A, base), Err(expected.clone()));
        assert_eq!(moved, bytes);
        assert_eq!(relocate(&mut moved, base, BASE_B), Err(expected.clone()));
        assert_eq!(moved, bytes);
    }
    // Permit a representable range near the address-space end, including a
    // scalar region that fits where the larger string region above cannot.
    let base = u64::MAX - 7 - bytes.len() as u64;
    let mut moved = bytes;
    relocate(&mut moved, BASE_A, base).unwrap();
    assert!(!materialize(&moved, base).unwrap().is_scalar());
    assert_eq!(compact(&graph, base).unwrap(), moved);
    let scalar = compact(&Obj::mk_nat(77), u64::MAX - 15).unwrap();
    assert_eq!(materialize(&scalar, u64::MAX - 15).unwrap().unbox(), 77);
}

#[test]
fn opaque_capture_refuses_foreign_interior_forward_and_overlapping_regions() {
    use fln_rt::region::{CaptureRegionFault, SubgraphCapture};
    let _g = lock();
    let earlier = compact(&Obj::mk_string("shared earlier leaf"), BASE_B).unwrap();
    let earlier_root = u64::from_le_bytes(earlier[..8].try_into().unwrap());
    let mut later = compact(&Obj::mk_ctor(0, vec![Obj::mk_nat(0)], &[]), BASE_A).unwrap();
    let later_root = u64::from_le_bytes(later[..8].try_into().unwrap());
    later[16..24].copy_from_slice(&earlier_root.to_le_bytes());
    SubgraphCapture::from_regions(&[(&earlier, BASE_B), (&later, BASE_A)]).unwrap();
    assert!(matches!(
        SubgraphCapture::from_regions(&[(&later, BASE_A), (&earlier, BASE_B)]),
        Err(CaptureRegionFault {
            region: 0,
            fault: RegionFault::PtrOutOfBounds { .. }
        })
    ));
    for pointer in [
        BASE_B,
        earlier_root + 8,
        later_root,
        BASE_A + 0x10000,
        earlier_root + 2,
    ] {
        let mut corrupt = later.clone();
        corrupt[16..24].copy_from_slice(&pointer.to_le_bytes());
        assert!(
            matches!(
                SubgraphCapture::from_regions(&[(&earlier, BASE_B), (&corrupt, BASE_A)]),
                Err(CaptureRegionFault {
                    region: 1,
                    fault: RegionFault::PtrOutOfBounds { .. } | RegionFault::MisalignedPtr { .. }
                })
            ),
            "invalid child {pointer:#x}"
        );
    }
    assert!(matches!(
        SubgraphCapture::from_regions(&[(&earlier, BASE_B), (&later, BASE_B + 8)]),
        Err(CaptureRegionFault {
            region: 1,
            fault: RegionFault::BuildShape { .. }
        })
    ));
}

/// The full-surface audit for one part of a multi-region image (a module-system
/// `.olean.server`/`.olean.private`): the pointer-range law widens to the named
/// predecessors and NOTHING else does. Ported from FoggyForge's unlanded
/// "feat(olean): mmap persistent part chains" (archived at tag
/// `archive/foggyforge/kernel-corpus-fixes-20260730`), adapted to the existing
/// fault vocabulary.
#[test]
fn audit_with_dependencies_widens_only_the_pointer_range_law() {
    use fln_rt::region::{RegionDependency, audit, audit_with_dependencies};
    let _g = lock();
    let earlier = compact(&Obj::mk_string("shared earlier leaf"), BASE_B).unwrap();
    let earlier_root = u64::from_le_bytes(earlier[..8].try_into().unwrap());
    let earlier_dependency = RegionDependency {
        base: BASE_B,
        len: earlier.len(),
    };
    let plain = compact(&Obj::mk_ctor(0, vec![Obj::mk_nat(0)], &[]), BASE_A).unwrap();
    let mut later = plain.clone();
    later[16..24].copy_from_slice(&earlier_root.to_le_bytes());

    // The single-region audit must refuse the cross-region child — otherwise the
    // dependency-aware entry would be widening nothing.
    assert!(matches!(
        audit(&later, BASE_A),
        Err(RegionFault::PtrOutOfBounds { offset: 16, .. })
    ));
    let report = audit_with_dependencies(&later, BASE_A, &[earlier_dependency])
        .expect("a child in the named predecessor is in bounds");
    assert_eq!(report, audit(&plain, BASE_A).unwrap());

    // No dependencies is exactly `audit`, on a graph exercising every category.
    let every_category = compact(&sample_graph(), BASE_A).unwrap();
    assert_eq!(
        audit_with_dependencies(&every_category, BASE_A, &[]),
        audit(&every_category, BASE_A)
    );

    // A dependency admits pointers into ITS payload only, still word-aligned.
    for (pointer, misaligned) in [
        (earlier_root + 2, true),
        (BASE_B + earlier.len() as u64, false),
        (BASE_B - 8, false),
        (BASE_A + 0x10000, false),
    ] {
        let mut corrupt = later.clone();
        corrupt[16..24].copy_from_slice(&pointer.to_le_bytes());
        let outcome = audit_with_dependencies(&corrupt, BASE_A, &[earlier_dependency]);
        if misaligned {
            assert_eq!(
                outcome,
                Err(RegionFault::MisalignedPtr {
                    offset: 16,
                    ptr: pointer
                })
            );
        } else {
            assert_eq!(
                outcome,
                Err(RegionFault::PtrOutOfBounds {
                    offset: 16,
                    ptr: pointer
                }),
                "child {pointer:#x} lies outside every named region"
            );
        }
    }

    // The dependency list is input: validated with the current region's own faults.
    for (dependency, expected) in [
        (
            RegionDependency {
                base: BASE_B + 4,
                len: earlier.len(),
            },
            RegionFault::MisalignedBase { base: BASE_B + 4 },
        ),
        (
            RegionDependency {
                base: BASE_B,
                len: earlier.len() - 1,
            },
            RegionFault::RaggedPayload {
                len: earlier.len() - 1,
            },
        ),
        (
            RegionDependency {
                base: BASE_B,
                len: 0,
            },
            RegionFault::RaggedPayload { len: 0 },
        ),
        (
            RegionDependency {
                base: BASE_A,
                len: 8,
            },
            RegionFault::BuildShape {
                reason: "dependency region address ranges overlap",
            },
        ),
        (
            RegionDependency {
                base: u64::MAX - 7,
                len: 16,
            },
            RegionFault::BuildShape {
                reason: "dependency region address range overflows",
            },
        ),
    ] {
        assert_eq!(
            audit_with_dependencies(&later, BASE_A, &[dependency]),
            Err(expected),
            "{dependency:?}"
        );
    }
    let overlapping = RegionDependency {
        base: BASE_B + 8,
        len: earlier.len(),
    };
    assert_eq!(
        audit_with_dependencies(&later, BASE_A, &[earlier_dependency, overlapping]),
        Err(RegionFault::BuildShape {
            reason: "dependency region address ranges overlap"
        })
    );
    // Supplied order is not an observable: two disjoint predecessors in either order.
    let unrelated = compact(&Obj::mk_string("unrelated"), BASE_B + 0x10000).unwrap();
    let unrelated_dependency = RegionDependency {
        base: BASE_B + 0x10000,
        len: unrelated.len(),
    };
    assert_eq!(
        audit_with_dependencies(&later, BASE_A, &[earlier_dependency, unrelated_dependency]),
        Ok(report)
    );
    assert_eq!(
        audit_with_dependencies(&later, BASE_A, &[unrelated_dependency, earlier_dependency]),
        Ok(report)
    );

    // Object-local laws do not widen: an mpz limb pointer aimed into a named
    // predecessor is still refused.
    let mut mpz = compact(&Obj::mk_mpz(&[3, 5], false), BASE_A).unwrap();
    let mpz_root = u64::from_le_bytes(mpz[..8].try_into().unwrap());
    let mpz_offset = usize::try_from(mpz_root - BASE_A).unwrap();
    audit_with_dependencies(&mpz, BASE_A, &[earlier_dependency])
        .expect("the uncorrupted mpz audits");
    mpz[mpz_offset + 16..mpz_offset + 24].copy_from_slice(&earlier_root.to_le_bytes());
    assert_eq!(
        audit_with_dependencies(&mpz, BASE_A, &[earlier_dependency]),
        Err(RegionFault::MpzIntegrity { offset: mpz_offset })
    );
}

#[test]
fn opaque_subgraph_capture_excludes_unreachable_objects_and_refuses_bad_roots() {
    use fln_rt::region::SubgraphCapture;
    let _g = lock();
    let scalar_region = 1u64.to_le_bytes();
    for base in [1, u64::MAX - 7] {
        assert!(matches!(
            SubgraphCapture::new(&scalar_region, base),
            Err(RegionFault::MisalignedBase { .. })
        ));
    }
    assert_eq!(
        SubgraphCapture::new(&scalar_region, u64::MAX - 15)
            .unwrap()
            .capture(1, 8)
            .unwrap(),
        scalar_region
    );
    let wanted = Obj::mk_string("retained payload");
    let container = Obj::mk_array(vec![Obj::mk_string("unrelated"), wanted.clone_ref()]);
    let bytes = compact(&container, BASE_A).unwrap();
    let root = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let slot = (root - BASE_A) as usize + 24 + 8;
    let entry = u64::from_le_bytes(bytes[slot..slot + 8].try_into().unwrap());
    let index = SubgraphCapture::new(&bytes, BASE_A).unwrap();
    assert_eq!(
        index.capture(entry, bytes.len()).unwrap(),
        compact(&wanted, 0).unwrap()
    );
    assert_eq!(index.capture(155, 8).unwrap(), 155u64.to_le_bytes());
    assert_eq!(index.captured_size(155, 8).unwrap(), 8);
    assert_eq!(
        index.captured_size(155, 7),
        index.capture(155, 7).map(|payload| payload.len())
    );
    for invalid in [BASE_A, entry + 8, BASE_A + bytes.len() as u64] {
        assert!(matches!(
            index.capture(invalid, bytes.len()),
            Err(RegionFault::PtrOutOfBounds { .. })
        ));
        assert_eq!(
            index.captured_size(invalid, bytes.len()),
            index
                .capture(invalid, bytes.len())
                .map(|payload| payload.len())
        );
    }
    // An in-range pointer into an object's body must not pass as an object root.
    let mut corrupt = bytes.clone();
    corrupt[slot..slot + 8].copy_from_slice(&(entry + 8).to_le_bytes());
    assert!(matches!(
        SubgraphCapture::new(&corrupt, BASE_A),
        Err(RegionFault::PtrOutOfBounds { .. })
    ));
}

#[test]
fn corruption_fault_matrix() {
    let _g = lock();
    let bytes = compact(&sample_graph(), BASE_A).expect("compact");

    // Ragged payload.
    let mut ragged = bytes.clone();
    ragged.push(0);
    assert!(matches!(
        relocate(&mut ragged, BASE_A, BASE_B),
        Err(RegionFault::RaggedPayload { .. })
    ));

    // Truncation mid-object.
    let mut short = bytes.clone();
    short.truncate(bytes.len() - 8);
    assert!(relocate(&mut short, BASE_A, BASE_B).is_err());

    // Non-persistent rc in a compacted object (first object header at 8).
    let mut hot = bytes.clone();
    hot[8] = 1;
    assert!(matches!(
        relocate(&mut hot, BASE_A, BASE_B),
        Err(RegionFault::NonPersistentRc { .. })
    ));

    // Forbidden tag.
    let mut alien = bytes.clone();
    alien[8 + 7] = 254; // external
    assert!(matches!(
        relocate(&mut alien, BASE_A, BASE_B),
        Err(RegionFault::ForbiddenTag { .. })
    ));

    // Out-of-bounds root pointer.
    let mut wild = bytes.clone();
    wild[0..8].copy_from_slice(&(BASE_A + (1 << 40)).to_le_bytes());
    assert!(relocate(&mut wild, BASE_A, BASE_B).is_err());

    // Forward pointer: legal for the (order-free) relocator, but the
    // materializer enforces the writer's post-order law and must fault
    // rather than loop.
    let root_word = u64::from_le_bytes(bytes[0..8].try_into().expect("root"));
    let root_off = root_word - BASE_A;
    let mut forward = bytes.clone();
    // Point the root object's first child slot at the root itself (a cycle).
    let slot = usize::try_from(root_off).expect("off") + 24;
    if slot + 8 <= forward.len() {
        forward[slot..slot + 8].copy_from_slice(&root_word.to_le_bytes());
        if relocate(&mut forward.clone(), BASE_A, BASE_A).is_ok() {
            assert!(
                materialize(&forward, BASE_A).is_err(),
                "self/forward pointers must fault, never loop"
            );
        }
    }
}

#[test]
fn a_string_whose_m_length_drifted_from_the_payload_is_refused() {
    let _g = lock();
    let bytes = compact(&Obj::mk_string("m-length-probe"), BASE_A).expect("compact");
    assert!(
        fln_rt::region::audit(&bytes, BASE_A).is_ok(),
        "a freshly compacted string must audit clean"
    );

    let needle = b"m-length-probe";
    let payload = bytes
        .windows(needle.len())
        .position(|window| window == needle)
        .expect("compacted payload contains the string bytes");
    let length_field = payload
        .checked_sub(8)
        .expect("m_length sits immediately before the payload");
    let mut drifted = bytes.clone();
    drifted[length_field..length_field + 8].copy_from_slice(&99u64.to_le_bytes());

    assert!(
        matches!(
            fln_rt::region::audit(&drifted, BASE_A),
            Err(RegionFault::StringIntegrity {
                reason: "m_length is not the UTF-8 scalar count",
                ..
            })
        ),
        "audit must refuse a drifted m_length"
    );
    assert!(
        matches!(
            relocate(&mut drifted.clone(), BASE_A, BASE_B),
            Err(RegionFault::StringIntegrity {
                reason: "m_length is not the UTF-8 scalar count",
                ..
            })
        ),
        "relocate shares walk_step with audit"
    );
    assert!(
        matches!(
            materialize(&drifted, BASE_A),
            Err(RegionFault::StringIntegrity {
                reason: "m_length is not the UTF-8 scalar count",
                ..
            })
        ),
        "materialize must not heal a drifted m_length by recounting"
    );
}

/// A scalar-array whose `m_other` (element size) is 0 used to pass the
/// walk and then panic in `Obj::mk_sarray` on materialize (FL-INV-07).
#[test]
fn a_sarray_with_zero_element_size_is_a_typed_fault_not_a_panic() {
    let _g = lock();
    // [root word][sarray]: root points at the object at offset 8 so
    // materialize actually builds it instead of taking the scalar-root door.
    let mut buf = vec![0u8; 32];
    buf[0..8].copy_from_slice(&(BASE_A + 8).to_le_bytes());
    buf[12..14].copy_from_slice(&1u16.to_le_bytes()); // big-path cs_sz sentinel
    buf[14] = 0; // hostile element size
    buf[15] = fln_rt::abi::TAG_SCALAR_ARRAY;
    assert_eq!(
        fln_rt::region::audit(&buf, BASE_A),
        Err(RegionFault::BadObjectSize { offset: 8, size: 0 }),
        "audit must refuse a zero element size"
    );
    assert_eq!(
        relocate(&mut buf.clone(), BASE_A, BASE_B),
        Err(RegionFault::BadObjectSize { offset: 8, size: 0 }),
        "relocate shares walk_step with audit"
    );
    assert!(
        matches!(
            materialize(&buf, BASE_A),
            Err(RegionFault::BadObjectSize { offset: 8, size: 0 })
        ),
        "materialize must not reach mk_sarray's elem_size assert"
    );
}

/// Live scalar arrays used to fall through compact's first loop and
/// emit arm as `UnsupportedCategory`, while materialize could already
/// *build* them from a walk-validated buffer. Compact now emits them
/// as leaves (size = capacity = live count) and the join is a fixpoint.
#[test]
fn compact_emits_a_live_sarray_and_materialize_recovers_the_payload() {
    let _g = lock();
    let payload = [1u8, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0];
    let live = Obj::mk_sarray(4, &payload);
    let bytes = compact(&live, BASE_A).expect("compact a live sarray");
    let rebuilt = materialize(&bytes, BASE_A).expect("materialize the emitted sarray");
    let (elem, n, cap, data) = rebuilt
        .try_sarray_view()
        .expect("materialized object is a well-formed sarray");
    assert_eq!((elem, n, cap), (4, 3, 3));
    assert_eq!(data, payload);
    let bytes2 = compact(&rebuilt, BASE_A).expect("recompact");
    assert_eq!(
        bytes, bytes2,
        "compact ∘ materialize is the identity on an sarray"
    );

    let empty = Obj::mk_sarray(4, &[]);
    let empty_bytes = compact(&empty, BASE_A).expect("empty sarray is legal");
    let empty_rebuilt = materialize(&empty_bytes, BASE_A).expect("materialize empty sarray");
    let (elem, n, cap, data) = empty_rebuilt
        .try_sarray_view()
        .expect("empty sarray survives the join");
    assert_eq!((elem, n, cap), (4, 0, 0));
    assert!(data.is_empty());
}

/// Walk and materialize already handled evaluated thunks, refs, and
/// finished tasks. Compact refused the whole tags as UnsupportedCategory.
#[test]
fn compact_emits_evaluated_thunk_ref_and_finished_task() {
    let _g = lock();

    let cell = Obj::mk_ref(Obj::mk_string("cell"));
    let cell_bytes = compact(&cell, BASE_A).expect("compact a live ref");
    let cell_back = materialize(&cell_bytes, BASE_A).expect("materialize the emitted ref");
    let occupant = cell_back
        .try_ref_get()
        .expect("materialized object is a ref");
    let (size, _, _, bytes) = occupant
        .try_string_view()
        .expect("ref occupant is the original string");
    assert_eq!(&bytes[..size - 1], b"cell");
    assert_eq!(
        compact(&cell_back, BASE_A).expect("recompact ref"),
        cell_bytes,
        "compact ∘ materialize is the identity on a ref"
    );

    let delayed = Obj::mk_thunk_value(Obj::mk_nat(9));
    let thunk_bytes = compact(&delayed, BASE_A).expect("compact an evaluated thunk");
    let thunk_back = materialize(&thunk_bytes, BASE_A).expect("materialize the emitted thunk");
    let value = thunk_back
        .evaluated_thunk_value()
        .expect("materialized object is an evaluated thunk");
    assert_eq!(value.unbox(), 9);
    assert_eq!(
        compact(&thunk_back, BASE_A).expect("recompact thunk"),
        thunk_bytes
    );

    let done = Obj::mk_task_pure(Obj::mk_nat(3));
    let task_bytes = compact(&done, BASE_A).expect("compact a finished task");
    let task_back = materialize(&task_bytes, BASE_A).expect("materialize the emitted task");
    let value = task_back
        .finished_task_value()
        .expect("materialized object is a finished task");
    assert_eq!(value.unbox(), 3);
    assert_eq!(
        compact(&task_back, BASE_A).expect("recompact task"),
        task_bytes
    );

    let empty = Obj::mk_ref(Obj::mk_nat(1));
    let _ = empty.ref_take();
    assert!(
        matches!(
            compact(&empty, BASE_A),
            Err(RegionFault::BuildShape {
                reason: "ref cell is empty",
            })
        ),
        "a taken ref must refuse, not abort"
    );

    let unevaluated = Obj::mk_thunk_closure(Obj::mk_closure(1, Vec::new()));
    assert!(
        matches!(
            compact(&unevaluated, BASE_A),
            Err(RegionFault::BuildShape {
                reason: "thunk is not evaluated",
            })
        ),
        "an unevaluated thunk stays a typed refusal"
    );
}

/// Walk already accepted TAG_PROMISE. Materialize and compact refused
/// the whole category, so a live IO.Promise could never re-enter a region.
#[test]
fn compact_emits_a_promise_whose_result_is_a_finished_task() {
    let _g = lock();
    let promised = Obj::mk_promise(Obj::mk_task_pure(Obj::mk_nat(4)));
    let bytes = compact(&promised, BASE_A).expect("compact a live promise");
    let rebuilt = materialize(&bytes, BASE_A).expect("materialize the emitted promise");
    let task = rebuilt
        .try_promise_result()
        .expect("materialized object is a promise");
    let value = task
        .finished_task_value()
        .expect("the result is a finished task");
    assert_eq!(value.unbox(), 4);
    assert_eq!(
        compact(&rebuilt, BASE_A).expect("recompact promise"),
        bytes,
        "compact ∘ materialize is the identity on a promise"
    );
}

#[test]
fn envelope_laws() {
    let _g = lock();
    // Short garbage is length-gated before the magic check.
    assert!(matches!(
        parse_olean_envelope(b"not-an-olean-file-at-all-padpadpad"),
        Err(RegionFault::Truncated { .. })
    ));
    let mut long_garbage = vec![0x5Au8; 128];
    long_garbage[0] = b'x';
    assert!(matches!(
        parse_olean_envelope(&long_garbage),
        Err(RegionFault::BadMagic)
    ));
    assert!(matches!(
        parse_olean_envelope(b"ol"),
        Err(RegionFault::Truncated { .. })
    ));
}

fn fixture(name: &str) -> Option<std::path::PathBuf> {
    let p = fln_core::checked_workspace_root!()
        .join("tribunal/fixtures/c3")
        .join(name);
    p.exists().then_some(p)
}

/// The G0-1 promotion: a REAL pinned-toolchain olean loads via mmap, its
/// region relocates to the live mapping address, every object satisfies the
/// category laws at its final address, the graph materializes as live
/// CompatHeap objects, and the canonical digest is identical across two
/// mappings at different addresses.
#[test]
fn real_olean_mmap_relocate_materialize() {
    let _g = lock();
    let Some(path) = fixture("Init.SizeOfLemmas.olean") else {
        eprintln!("SKIP (typed limitation): c3 fixture olean not present");
        return;
    };

    let load = |target_tag: &str| -> (u64, u64, u64) {
        let mut m = RegionMapping::map_file_private(&path).expect("mmap olean");
        let env = parse_olean_envelope(m.as_slice()).expect("envelope");
        let target = (m.addr() + env.payload_offset) as u64;
        let payload_end = env.payload_offset + env.payload_len;
        let buf = &mut m.as_mut_slice().expect("mut")[env.payload_offset..payload_end];
        let report = relocate(buf, env.payload_base(), target).expect("relocate");
        assert!(report.objects > 0, "{target_tag}: region walked");
        let digest = canonical_digest(buf, target).expect("digest");
        // Live traversal: materialize the whole module graph through the
        // handle layer (sharing preserved via region offsets).
        let root = materialize(buf, target).expect("materialize");
        assert!(!root.is_scalar(), "ModuleData root is a ctor");
        let sealed_ok = m.seal().is_ok();
        assert!(sealed_ok, "region hygiene: seal after relocation");
        (report.objects, report.pointers_fixed, digest)
    };

    let (objects_a, fixed_a, digest_a) = load("first mapping");
    let (objects_b, _fixed_b, digest_b) = load("second mapping");
    assert_eq!(objects_a, objects_b, "same file, same object count");
    assert!(fixed_a > 0, "relocation really rewrote pointers");
    assert_eq!(
        digest_a, digest_b,
        "two loads at different addresses are canonically identical"
    );
}

/// The real-olean fixpoint: materialize the module graph, compact it with
/// OUR writer, and prove the engine is self-consistent on real-world shapes
/// (compact ∘ materialize ∘ relocate ∘ compact = identity).
#[test]
fn real_olean_recompaction_fixpoint() {
    let _g = lock();
    let Some(path) = fixture("Init.SizeOfLemmas.olean") else {
        eprintln!("SKIP (typed limitation): c3 fixture olean not present");
        return;
    };
    let file = std::fs::read(&path).expect("read olean");
    let env = parse_olean_envelope(&file).expect("envelope");
    let payload_end = env.payload_offset + env.payload_len;
    let mut payload = file[env.payload_offset..payload_end].to_vec();
    relocate(&mut payload, env.payload_base(), BASE_A).expect("relocate");
    let graph = materialize(&payload, BASE_A).expect("materialize");

    let ours1 = compact(&graph, BASE_B).expect("compact real graph");
    let again = {
        let mut moved = ours1.clone();
        relocate(&mut moved, BASE_B, BASE_A).expect("relocate ours");
        materialize(&moved, BASE_A).expect("materialize ours")
    };
    let ours2 = compact(&again, BASE_B).expect("recompact");
    assert_eq!(ours1, ours2, "fixpoint holds on a real module graph");
}

/// Extreme mpz header fields must be a TYPED fault, not a panic and not a
/// misfiled one (FL-INV-07; the module contract is "malformed input yields a
/// typed RegionFault, never a panic").
///
/// `_mp_size` and `_mp_alloc` are four attacker-controlled bytes each, and the
/// coherence law `_mp_alloc >= |_mp_size|` used to be checked with
/// `mp_size.abs()`. On `i32::MIN` that negation overflows: it PANICKED in a
/// debug build, and in release it silently stayed negative, so the comparison
/// was false, the object passed its integrity check, and the fault surfaced
/// later and wrongly as `Truncated` (from the absurd 17 GB size) instead of
/// `MpzIntegrity`. Checking in the unsigned domain fixes both.
///
/// `audit` is the entry the olean codec runs over shared/sealed mappings, so
/// the input here is exactly a corrupt `.olean` byte range.
#[test]
fn mpz_header_extremes_are_typed_faults_not_panics() {
    // A region is [root word][objects…]; the root is a scalar (odd) word so
    // the walk reaches the object at offset 8.
    let region_with = |alloc: i32, mp_size: i32| {
        let mut buf = vec![0u8; 32];
        buf[0..8].copy_from_slice(&1u64.to_le_bytes());
        buf[15] = fln_rt::abi::TAG_MPZ;
        buf[16..20].copy_from_slice(&alloc.to_le_bytes());
        buf[20..24].copy_from_slice(&mp_size.to_le_bytes());
        buf
    };

    for (alloc, mp_size, what) in [
        (0, i32::MIN, "the negation that overflowed"),
        (i32::MIN, i32::MIN, "both fields extreme"),
        (i32::MIN, 1, "negative _mp_alloc"),
        (-1, 1, "_mp_alloc below |_mp_size|"),
        (4, 0, "zero limb count"),
    ] {
        let buf = region_with(alloc, mp_size);
        assert_eq!(
            fln_rt::region::audit(&buf, 0),
            Err(RegionFault::MpzIntegrity { offset: 8 }),
            "{what}: must be MpzIntegrity at the offending object"
        );
    }

    // And the coherent shape still walks: 2 limbs, alloc >= |size|, limb
    // pointer inside this object's own inline block.
    // Object at 8 spans MPZ_FIXED(24) + 2 limbs * 8 = 40 bytes, so the region
    // is 8 + 40 = 48 and the inline limb block is [32, 48).
    let mut ok = vec![0u8; 48];
    ok[0..8].copy_from_slice(&1u64.to_le_bytes());
    ok[15] = fln_rt::abi::TAG_MPZ;
    ok[16..20].copy_from_slice(&2i32.to_le_bytes());
    ok[20..24].copy_from_slice(&(-2i32).to_le_bytes()); // negative size = sign, |size| = 2
    ok[24..32].copy_from_slice(&32u64.to_le_bytes()); // limb ptr -> the block start
    assert!(
        fln_rt::region::audit(&ok, 0).is_ok(),
        "a coherent mpz must still audit clean"
    );
}

/// Audit already refused a limb pointer outside the inline block.
/// Materialize used to ignore the pointer and copy from `off + 24`,
/// so a foreign-limb mpz became a live number (FL-INV-07).
#[test]
fn a_mpz_with_foreign_or_midblock_limbs_is_refused_by_materialize() {
    let _g = lock();
    // Root points at the mpz so materialize actually builds it.
    let mut buf = vec![0u8; 48];
    buf[0..8].copy_from_slice(&8u64.to_le_bytes());
    buf[15] = fln_rt::abi::TAG_MPZ;
    buf[16..20].copy_from_slice(&2i32.to_le_bytes());
    buf[20..24].copy_from_slice(&2i32.to_le_bytes());
    // Inline block is [32, 48). Point at the root word.
    buf[24..32].copy_from_slice(&0u64.to_le_bytes());
    assert_eq!(
        fln_rt::region::audit(&buf, 0),
        Err(RegionFault::MpzIntegrity { offset: 8 }),
        "audit must refuse a foreign limb pointer"
    );
    assert!(
        matches!(
            materialize(&buf, 0),
            Err(RegionFault::MpzIntegrity { offset: 8 })
        ),
        "materialize must not mint a Nat from a foreign limb pointer"
    );

    // Mid-block: start is in the inline span, but reading 2 limbs from
    // there overruns the object into whatever follows.
    buf[24..32].copy_from_slice(&40u64.to_le_bytes());
    assert_eq!(
        fln_rt::region::audit(&buf, 0),
        Err(RegionFault::MpzIntegrity { offset: 8 }),
        "audit must refuse a mid-block limb pointer"
    );
    assert!(
        matches!(
            materialize(&buf, 0),
            Err(RegionFault::MpzIntegrity { offset: 8 })
        ),
        "materialize must not read past the minted mpz"
    );

    buf[24..32].copy_from_slice(&32u64.to_le_bytes());
    assert!(
        fln_rt::region::audit(&buf, 0).is_ok(),
        "the unmutated inline start still audits"
    );
    assert!(
        materialize(&buf, 0).is_ok(),
        "the unmutated inline start still materializes"
    );
}

/// Two threads publishing the SAME target must never produce a mixture.
///
/// The staging file used to be keyed on the process id alone, so two threads
/// publishing one target shared it: `File::create` truncates, so T1 could write
/// half its bytes, T2 truncate and write its own, and T1 then fsync and rename
/// the MIXTURE into place — a corrupt artifact published through the very path
/// whose job is to make publication atomic. Keying the staging name on
/// (process, thread, target) fixes it; `rename` does the rest.
///
/// The assertion is deliberately "equals one input exactly", not "is
/// non-empty": a torn publication is usually still a plausible-looking file,
/// which is exactly why it would survive a weaker check.
///
/// This test is part of the Miri concurrency guard and runs under it in ~2 s —
/// see `crates/fln-unsafe-abi/MIRI_CONCURRENCY_GUARD.md` for the command, the
/// flags each arm needs, and the proof that the guard fails on the real defect.
#[test]
fn concurrent_publication_of_one_target_never_yields_a_mixture() {
    let dir = std::env::temp_dir().join(format!("fln-rt-pubrace-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let target = dir.join("region.bin");

    // Distinct, equal-length payloads so a mixture is detectable but a
    // truncation-based tear would not change the length.
    let a = vec![0xAAu8; 64 * 1024];
    let b = vec![0xBBu8; 64 * 1024];

    for _round in 0..8 {
        std::thread::scope(|s| {
            for payload in [&a, &b] {
                let target = target.clone();
                s.spawn(move || {
                    let _ = fln_rt::region::write_file_atomic(payload, &target);
                });
            }
        });
        let got = std::fs::read(&target).expect("target published");
        assert!(
            got == a || got == b,
            "published region is a MIXTURE: len {}, first byte {:#x}, \
             distinct bytes {:?}",
            got.len(),
            got.first().copied().unwrap_or(0),
            {
                let mut seen: Vec<u8> = got.to_vec();
                seen.sort_unstable();
                seen.dedup();
                seen
            }
        );
    }

    // The staging names must actually differ per thread, which is the property
    // the fix rests on.
    let mine = fln_rt::region::atomic_staging_path(&target);
    let theirs = std::thread::scope(|s| {
        s.spawn(|| fln_rt::region::atomic_staging_path(&target))
            .join()
            .expect("thread")
    });
    assert_ne!(
        mine, theirs,
        "two threads must not share a staging file for the same target"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn concurrent_no_clobber_publication_admits_exactly_one_complete_file() {
    let dir = std::env::temp_dir().join(format!(
        "fln-rt-pubnew-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let target = dir.join("new-region.bin");
    let a = vec![0xA5; 2 * 64 * 1024 + 17];
    let b = vec![0x5A; 2 * 64 * 1024 + 17];

    let outcomes = std::thread::scope(|scope| {
        let a_bytes = &a;
        let first_target = target.clone();
        let first = scope.spawn(move || write_file_atomic_new(a_bytes, &first_target));
        let b_bytes = &b;
        let second_target = target.clone();
        let second = scope.spawn(move || write_file_atomic_new(b_bytes, &second_target));
        [
            first.join().expect("first publisher"),
            second.join().expect("second publisher"),
        ]
    });
    assert_eq!(
        outcomes.iter().filter(|outcome| outcome.is_ok()).count(),
        1,
        "the atomic no-clobber link must elect exactly one publisher"
    );
    let loser = outcomes
        .iter()
        .find_map(|outcome| outcome.as_ref().err())
        .expect("one publisher loses the target-link race");
    assert!(!loser.target_created());
    assert_eq!(loser.step(), AtomicCreateStep::LinkTarget);
    assert!(matches!(
        loser,
        AtomicCreateError::Io { source, .. }
            if source.kind() == std::io::ErrorKind::AlreadyExists
    ));
    let published = std::fs::read(&target).expect("one complete target was published");
    assert!(
        published == a || published == b,
        "the winning target must equal one caller's bytes exactly"
    );
    let refused = write_file_atomic_new(b"replacement", &target)
        .expect_err("a later publisher must not replace the existing target");
    assert!(!refused.target_created());
    assert_eq!(refused.step(), AtomicCreateStep::LinkTarget);
    assert!(matches!(
        refused,
        AtomicCreateError::Io { ref source, .. }
            if source.kind() == std::io::ErrorKind::AlreadyExists
    ));
    assert_eq!(std::fs::read(&target).expect("retained winner"), published);
    assert!(
        std::fs::read_dir(&dir)
            .expect("list publication directory")
            .all(|entry| !entry
                .expect("directory entry")
                .file_name()
                .to_string_lossy()
                .contains(".new.")),
        "successful and losing publishers must both remove their staging links"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn controlled_no_clobber_publication_names_every_linearization_boundary() {
    const CHUNK: u64 = 64 * 1024;
    let dir = std::env::temp_dir().join(format!(
        "fln-rt-pubnew-fault-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let payload = vec![0xC3; (2 * CHUNK + 17) as usize];
    let cases = [
        ("create", AtomicCreateStep::CreateStaging, false, false),
        (
            "write",
            AtomicCreateStep::WriteChunk {
                offset: CHUNK,
                chunk_len: CHUNK,
                total_len: payload.len() as u64,
            },
            false,
            false,
        ),
        ("stage-sync", AtomicCreateStep::SyncStaging, false, false),
        ("link", AtomicCreateStep::LinkTarget, false, false),
        (
            "link-dir-sync",
            AtomicCreateStep::SyncDirectoryAfterLink,
            true,
            true,
        ),
        ("cleanup", AtomicCreateStep::RemoveStaging, true, true),
        (
            "cleanup-dir-sync",
            AtomicCreateStep::SyncDirectoryAfterCleanup,
            true,
            false,
        ),
    ];

    for (label, fault_step, target_created, staging_remains) in cases {
        let target = dir.join(format!("{label}.flbc"));
        let error = write_file_atomic_new_controlled(&payload, &target, &mut |step| {
            (step != fault_step)
                .then_some(())
                .ok_or(std::io::Error::from(std::io::ErrorKind::StorageFull))
        })
        .expect_err("the selected no-clobber boundary is refused");
        assert_eq!(error.step(), fault_step, "{label}");
        assert_eq!(error.target_created(), target_created, "{label}");
        assert!(matches!(error, AtomicCreateError::Control { .. }));
        match std::fs::read(&target) {
            Ok(bytes) => {
                assert!(target_created, "{label}: unexpected target");
                assert_eq!(bytes, payload, "{label}: target must already be complete");
            }
            Err(error) => {
                assert!(!target_created, "{label}: missing created target");
                assert_eq!(error.kind(), std::io::ErrorKind::NotFound, "{label}");
            }
        }
        let staging_count = std::fs::read_dir(&dir)
            .expect("list fault directory")
            .filter_map(Result::ok)
            .filter(|entry| {
                entry
                    .file_name()
                    .to_string_lossy()
                    .starts_with(&format!(".{label}.flbc.new."))
            })
            .count();
        assert_eq!(staging_count, usize::from(staging_remains), "{label}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_clobber_cleanup_failure_retains_the_primary_publication_cause() {
    let dir = std::env::temp_dir().join(format!(
        "fln-rt-pubnew-compound-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let target = dir.join("compound.flbc");
    let write_step = AtomicCreateStep::WriteChunk {
        offset: 0,
        chunk_len: 7,
        total_len: 7,
    };
    let mut primary_injected = false;
    let mut cleanup_injected = false;
    let error = write_file_atomic_new_controlled(b"payload", &target, &mut |step| {
        if step == write_step && !primary_injected {
            primary_injected = true;
            Err(std::io::Error::from(std::io::ErrorKind::StorageFull))
        } else if step == AtomicCreateStep::RemoveStaging && !cleanup_injected {
            cleanup_injected = true;
            Err(std::io::Error::from(std::io::ErrorKind::PermissionDenied))
        } else {
            Ok(())
        }
    })
    .expect_err("both the write and its staging cleanup are refused");

    assert!(primary_injected);
    assert!(cleanup_injected);
    assert_eq!(error.step(), write_step);
    assert!(!error.target_created());
    let rendered = error.to_string();
    assert!(rendered.contains("publication control refused at write"));
    assert!(rendered.contains("staging cleanup also failed"));
    let AtomicCreateError::Cleanup { primary, cleanup } = error else {
        panic!("cleanup failure must retain both typed causes");
    };
    assert!(matches!(
        primary.as_ref(),
        AtomicCreateError::Control { step, source, .. }
            if *step == write_step && source.kind() == std::io::ErrorKind::StorageFull
    ));
    assert!(matches!(
        cleanup.as_ref(),
        AtomicCreateError::Control {
            step: AtomicCreateStep::RemoveStaging,
            source,
            ..
        } if source.kind() == std::io::ErrorKind::PermissionDenied
    ));
    assert!(!target.exists());
    assert_eq!(
        std::fs::read_dir(&dir)
            .expect("list compound fault directory")
            .filter_map(Result::ok)
            .filter(|entry| entry.file_name().to_string_lossy().contains(".new."))
            .count(),
        1,
        "a refused cleanup must leave the exact staging entry visible"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn controlled_atomic_publication_distinguishes_pre_and_post_rename_faults() {
    const CHUNK: u64 = 64 * 1024;
    let dir = std::env::temp_dir().join(format!("fln-rt-pubfault-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let old = b"old-complete".to_vec();
    let payload = vec![0xA5; (2 * CHUNK + 17) as usize];
    let cases = [
        ("create", AtomicWriteStep::CreateStaging, false, false),
        (
            "second-chunk",
            AtomicWriteStep::WriteChunk {
                offset: CHUNK,
                chunk_len: CHUNK,
                total_len: payload.len() as u64,
            },
            false,
            true,
        ),
        ("file-sync", AtomicWriteStep::SyncStaging, false, true),
        ("rename", AtomicWriteStep::RenameTarget, false, true),
        (
            "directory-sync",
            AtomicWriteStep::SyncDirectory,
            true,
            false,
        ),
    ];

    for (label, fault_step, target_replaced, staging_remains) in cases {
        let target = dir.join(format!("{label}.bin"));
        std::fs::write(&target, &old).expect("seed prior complete target");
        let staging = atomic_staging_path(&target);
        let mut injected = false;
        let error = write_file_atomic_controlled(&payload, &target, &mut |step| {
            if step == fault_step {
                injected = true;
                Err(std::io::Error::from(std::io::ErrorKind::StorageFull))
            } else {
                Ok(())
            }
        })
        .expect_err("the selected atomic-write step is refused");

        assert!(injected, "{label}: selected step was not reached");
        assert_eq!(error.step(), fault_step, "{label}");
        assert_eq!(error.target_replaced(), target_replaced, "{label}");
        assert!(
            matches!(&error, AtomicWriteError::Control { .. }),
            "{label}: injected failure was misclassified"
        );
        if let AtomicWriteError::Control { source, .. } = error {
            assert_eq!(source.kind(), std::io::ErrorKind::StorageFull, "{label}");
        }

        let visible = std::fs::read(&target).expect("visible target remains complete");
        if target_replaced {
            assert_eq!(
                visible, payload,
                "{label}: renamed target is the new whole file"
            );
        } else {
            assert_eq!(visible, old, "{label}: prior target remains byte-identical");
        }
        assert_eq!(staging.exists(), staging_remains, "{label}");
    }

    let _ = std::fs::remove_dir_all(&dir);
}
