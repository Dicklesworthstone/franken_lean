//! fln-wgp slice-1 verification for the mapping primitive: CoW isolation,
//! the at-base fast path, sealing, page facts, and typed failure paths.
//! Everything drives the public safe surface — no unsafe in tests.

use crate::mapping::{MapError, RegionMapping, page_size};
use std::io::Write;
use std::path::PathBuf;

fn scratch(name: &str, bytes: &[u8]) -> PathBuf {
    // Deliberately NOT std::env::temp_dir(): /tmp is a shared tmpfs that
    // other agents can fill; scratch lives next to the build artifacts.
    let dir = fln_core::checked_manifest_dir!().join("../../target_local/fln-unsafe-region-tests");
    std::fs::create_dir_all(&dir).expect("scratch dir");
    #[cfg(not(target_arch = "wasm32"))]
    let tag = std::process::id();
    #[cfg(target_arch = "wasm32")]
    let tag = 0u32;
    let path = dir.join(format!("{name}-{tag}"));
    let mut f = std::fs::File::create(&path).expect("create");
    f.write_all(bytes).expect("write");
    f.sync_all().expect("sync");
    path
}

#[test]
fn page_size_is_sane() {
    let p = page_size();
    assert!(p.is_power_of_two() && p >= 4096, "page size {p}");
    #[cfg(target_os = "windows")]
    {
        let (native_page, allocation) = crate::windows::page_geometry();
        assert_eq!(native_page, p);
        assert!(allocation.is_power_of_two() && allocation >= p);
        assert!(allocation.is_multiple_of(p));
    }
}

#[test]
fn maps_and_reads_file_bytes() {
    let path = scratch("read", b"region-bytes-0123456789");
    let m = RegionMapping::map_file_private(&path).expect("map");
    assert_eq!(m.len(), 23);
    assert!(!m.is_empty());
    assert!(!m.is_sealed());
    assert_eq!(m.as_slice(), b"region-bytes-0123456789");
    assert!(m.addr().is_multiple_of(page_size()));
}

#[test]
fn cow_writes_never_reach_the_file_or_other_mappings() {
    let path = scratch("cow", &[7u8; 64]);
    let mut a = RegionMapping::map_file_private(&path).expect("map a");
    let b = RegionMapping::map_file_private(&path).expect("map b");
    a.as_mut_slice().expect("mut")[0] = 99;
    assert_eq!(a.as_slice()[0], 99);
    assert_eq!(
        b.as_slice()[0],
        7,
        "private CoW must not leak across mappings"
    );
    drop(a);
    assert_eq!(
        std::fs::read(&path).expect("reread")[0],
        7,
        "private CoW must never reach the file"
    );
}

#[test]
fn seal_refuses_mutation_and_double_seal() {
    let path = scratch("seal", &[1u8; 32]);
    let mut m = RegionMapping::map_file_private(&path).expect("map");
    m.as_mut_slice().expect("pre-seal mut")[1] = 2;
    m.seal().expect("seal");
    assert!(m.is_sealed());
    assert!(matches!(m.as_mut_slice(), Err(MapError::Sealed)));
    assert!(matches!(m.seal(), Err(MapError::Sealed)));
    // Reads stay valid after sealing.
    assert_eq!(m.as_slice()[1], 2);
}

/// The permission string for the VMA starting exactly at `addr`, from
/// /proc/self/maps (e.g. "rw-p"). Safe kernel-side observation of what
/// mprotect actually did — no signal handling required.
#[cfg(target_os = "linux")]
fn vma_perms(addr: usize) -> String {
    let maps = std::fs::read_to_string("/proc/self/maps").expect("maps readable");
    let prefix = format!("{addr:x}-");
    for line in maps.lines() {
        if line.starts_with(&prefix) {
            return line
                .split_whitespace()
                .nth(1)
                .expect("maps line has perms")
                .to_string();
        }
    }
    panic!("no VMA starts at {addr:#x}");
}

#[test]
fn seal_narrows_kernel_protection_to_read_only() {
    // The trap-on-write law's kernel-side half (fln-wgp slice 2): seal must
    // actually narrow the VMA to read-only — a seal that only flips the Rust
    // flag (the mutable-published-region mutant) fails here, and the e2e
    // raw-write drill proves the resulting hardware trap.
    let path = scratch("prot", &[9u8; 100]); // deliberately not page-sized
    let mut m = RegionMapping::map_file_private(&path).expect("map");
    #[cfg(target_os = "linux")]
    assert!(
        vma_perms(m.addr()).starts_with("rw"),
        "pre-seal mapping must be read-write"
    );
    #[cfg(target_os = "windows")]
    assert_eq!(
        crate::windows::page_protection(m.addr()).expect("query private view"),
        crate::windows::PAGE_WRITECOPY,
        "pre-seal view must be copy-on-write in Windows page accounting",
    );
    m.seal().expect("seal");
    #[cfg(target_os = "linux")]
    assert_eq!(
        vma_perms(m.addr()),
        "r--p",
        "sealed mapping must be read-only and private in the kernel's own accounting"
    );
    #[cfg(target_os = "windows")]
    assert_eq!(
        crate::windows::page_protection(m.addr()).expect("query sealed view"),
        crate::windows::PAGE_READONLY,
        "VirtualProtect must narrow the actual Windows page permissions",
    );
    // The whole rounded range is one read-only VMA: reads anywhere stay valid.
    assert_eq!(m.as_slice()[99], 9);
}

#[test]
fn at_base_fast_path_and_occupied_fallback() {
    let path = scratch("atbase", &[3u8; 4096]);
    // Learn a plausibly-free page-aligned address by mapping and dropping.
    let probe = RegionMapping::map_file_private(&path).expect("probe");
    let base = probe.addr();
    drop(probe);
    // A racing thread may have taken the range; the typed None is the honest
    // fallback (the relocate-or-copy law), so only the Some arm asserts.
    if let Some(m) = RegionMapping::try_map_file_private_at(&path, base).expect("try at freed base")
    {
        assert_eq!(m.addr(), base, "fixed mapping lands at the requested base");
    }
    // An occupied range must come back None, never clobbered (NOREPLACE).
    let holder = RegionMapping::map_file_private(&path).expect("holder");
    let taken = holder.addr();
    assert!(
        RegionMapping::try_map_file_private_at(&path, taken)
            .expect("try at occupied base")
            .is_none(),
        "fixed mapping must refuse an occupied range"
    );
    assert_eq!(holder.as_slice()[0], 3, "holder mapping untouched");
    // Misaligned base is a typed error.
    assert!(matches!(
        RegionMapping::try_map_file_private_at(&path, taken + 1),
        Err(MapError::MisalignedBase { .. })
    ));
}

#[test]
fn partial_page_mapping_preserves_cow_and_seals_the_whole_view() {
    let page = page_size();
    let bytes = vec![37; 2 * page + 17];
    let path = scratch("partial-pages", &bytes);
    let mut mapping = RegionMapping::map_file_private(&path).expect("private view");
    let peer = RegionMapping::map_file_private(&path).expect("second private view");
    for index in [0, page, bytes.len() - 1] {
        mapping.as_mut_slice().expect("private bytes")[index] = 91;
        assert_eq!(peer.as_slice()[index], 37);
    }
    mapping.seal().expect("seal all pages");
    for index in [0, page, bytes.len() - 1] {
        assert_eq!(mapping.as_slice()[index], 91);
        #[cfg(target_os = "windows")]
        assert_eq!(
            crate::windows::page_protection(mapping.addr() + index).expect("query sealed page"),
            crate::windows::PAGE_READONLY,
        );
    }
    assert!(matches!(mapping.as_mut_slice(), Err(MapError::Sealed)));
    drop(mapping);
    assert_eq!(std::fs::read(path).expect("unchanged artifact"), bytes);
    assert_eq!(peer.as_slice(), bytes);
}

#[test]
fn null_fixed_base_is_unavailable_and_does_not_create_a_view() {
    let path = scratch("null-base", &[17; 23]);
    assert!(
        RegionMapping::try_map_file_private_at(&path, 0)
            .expect("null is an unavailable address")
            .is_none()
    );
    assert_eq!(std::fs::read(path).expect("unchanged artifact"), [17; 23]);
}

#[cfg(target_os = "windows")]
#[test]
fn fixed_view_requires_windows_allocation_granularity() {
    let (page, allocation) = crate::windows::page_geometry();
    let path = scratch("allocation-alignment", &[29; 31]);
    let holder = RegionMapping::map_file_private(&path).expect("holder");
    assert!(holder.addr().is_multiple_of(allocation));
    // When Windows has a larger allocation unit than a protection page,
    // being page-aligned alone must not admit a fixed view.
    if allocation > page {
        assert!(matches!(
            RegionMapping::try_map_file_private_at(&path, holder.addr() + page),
            Err(MapError::MisalignedBase { .. })
        ));
    }
    assert_eq!(holder.as_slice(), &[29; 31]);
}

#[test]
fn typed_failures_for_bad_sources() {
    let empty = scratch("empty", b"");
    assert!(matches!(
        RegionMapping::map_file_private(&empty),
        Err(MapError::Empty)
    ));
    assert!(matches!(
        RegionMapping::map_file_private(std::path::Path::new("/nonexistent/fln-region-test-path")),
        Err(MapError::Io(_))
    ));
    assert!(matches!(
        RegionMapping::map_file_private(empty.parent().expect("scratch dir")),
        Err(MapError::Io(_))
    ));
}

#[cfg(target_os = "linux")]
#[test]
fn linux_auxv_page_size_parser_respects_at_null_and_rejects_malformed_values() {
    use crate::mapping::{parse_linux_auxv_page_size, round_up_pages_checked};

    let encode = |pairs: &[(usize, usize)]| -> Vec<u8> {
        let mut out = Vec::new();
        for &(k, v) in pairs {
            out.extend_from_slice(&k.to_ne_bytes());
            out.extend_from_slice(&v.to_ne_bytes());
        }
        out
    };
    // Valid 64 KiB page size before AT_NULL.
    assert_eq!(
        parse_linux_auxv_page_size(&encode(&[(3, 123), (6, 65536), (0, 0)])),
        65536
    );
    // Entry after AT_NULL must be ignored (fallback 4096).
    assert_eq!(
        parse_linux_auxv_page_size(&encode(&[(0, 0), (6, 65536)])),
        4096
    );
    // Sub-page power-of-two or non-power-of-two values must fall back to 4096.
    assert_eq!(parse_linux_auxv_page_size(&encode(&[(6, 1), (0, 0)])), 4096);
    assert_eq!(
        parse_linux_auxv_page_size(&encode(&[(6, 6000), (0, 0)])),
        4096
    );
    // Checked page rounding rejects usize::MAX instead of panicking/wrapping.
    assert_eq!(round_up_pages_checked(usize::MAX), None);
    assert_eq!(round_up_pages_checked(1), Some(page_size()));
}
