use super::{FileIoError, Obj, file_result_transport};
use crate::shadow::{self, EventKind};
use crate::tests::lock;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static SERIAL: AtomicUsize = AtomicUsize::new(0);

fn path(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "fln-file-io-{}-{}-{label}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    ))
}

fn text(value: &Obj) -> String {
    let (size, _, _, bytes) = value.try_string_view().unwrap();
    String::from_utf8(bytes[..size - 1].to_vec()).unwrap()
}

fn field(value: &Obj, index: usize) -> Obj {
    assert_eq!(value.header().tag, 0);
    assert_eq!(value.header().other, 7);
    assert_eq!(value.byte_size(), size_of::<[usize; 8]>());
    value.try_ctor_child(index).unwrap()
}

fn open(path: &std::path::Path, mode: usize) -> Obj {
    Obj::try_file_open(
        &Obj::mk_string(path.to_str().unwrap()),
        &Obj::mk_nat(mode),
        &Obj::mk_nat(0),
    )
    .unwrap()
}

fn handle(opened: &Obj) -> Obj {
    assert_eq!(field(opened, 1).unbox(), 1);
    let result = field(opened, 0);
    assert!(result.is_file_handle());
    result
}

fn no_leaks() {
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "every file/result reference must settle");
    let faults: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                EventKind::DoubleRelease | EventKind::ForeignPointer
            )
        })
        .collect();
    assert!(faults.is_empty(), "ownership faults: {faults:?}");
}

fn mutation_succeeded(result: Result<Obj, FileIoError>) {
    let packet = result.unwrap();
    assert_eq!(field(&packet, 1).unbox(), 1);
    assert_eq!(field(&packet, 0).unbox(), 0);
}

#[test]
fn terminal_observation_checks_native_handles_worlds_and_borrowed_ownership() {
    let _guard = lock();
    let path = path("terminal-observation");
    std::fs::write(&path, b"unchanged").unwrap();
    shadow::enable();
    {
        let world = Obj::mk_nat(0);
        let opened = open(&path, 0);
        let handle = handle(&opened);
        let alias = handle.clone_ref();
        let before = handle.header().rc;
        assert!(!handle.try_file_is_tty(&world).unwrap());
        assert!(!alias.try_file_is_tty(&world).unwrap());
        assert_eq!(handle.header().rc, before);
        assert_eq!(
            handle.try_file_is_tty(&Obj::mk_nat(1)),
            Err(FileIoError::InvalidWorld)
        );
        for invalid in [
            Obj::mk_nat(0),
            Obj::mk_string("not a native Handle"),
            Obj::mk_ctor(0, vec![], &[]),
            Obj::mk_ref(Obj::mk_nat(0)),
        ] {
            assert_eq!(
                invalid.try_file_is_tty(&world),
                Err(FileIoError::InvalidHandle)
            );
        }
    }
    no_leaks();
    assert_eq!(std::fs::read(path).unwrap(), b"unchanged");
}

#[test]
fn path_mutations_preserve_borrows_and_native_filesystem_semantics() {
    let _guard = lock();
    let directory = path("mutations-λ🙂");
    let original = directory.join("original");
    let linked = directory.join("link");
    let renamed = directory.join("renamed");
    shadow::enable();
    {
        let world = Obj::mk_nat(0);
        let dirname = Obj::mk_string(directory.to_str().unwrap());
        let from = Obj::mk_string(original.to_str().unwrap());
        let link = Obj::mk_string(linked.to_str().unwrap());
        let to = Obj::mk_string(renamed.to_str().unwrap());
        let aliases = [
            dirname.clone_ref(),
            from.clone_ref(),
            link.clone_ref(),
            to.clone_ref(),
        ];
        mutation_succeeded(Obj::try_create_dir(&dirname, &world));
        assert!(directory.is_dir());
        let duplicate = Obj::try_create_dir(&dirname, &world).unwrap();
        assert_eq!(field(&duplicate, 1).unbox(), 0);
        assert_eq!(text(&field(&duplicate, 5)), text(&dirname));
        drop(duplicate);

        std::fs::write(&original, b"original bytes").unwrap();
        mutation_succeeded(Obj::try_hard_link(&from, &link, &world));
        std::fs::write(&original, "shared λ bytes").unwrap();
        assert_eq!(std::fs::read(&linked).unwrap(), "shared λ bytes".as_bytes());
        mutation_succeeded(Obj::try_rename(&link, &to, &world));
        assert!(!linked.exists());
        assert_eq!(
            std::fs::read(&renamed).unwrap(),
            "shared λ bytes".as_bytes()
        );
        let nonempty = Obj::try_remove_dir(&dirname, &world).unwrap();
        assert_eq!(field(&nonempty, 1).unbox(), 0);
        assert!(original.exists() && renamed.exists());
        drop(nonempty);

        mutation_succeeded(Obj::try_remove_file(&from, &world));
        assert!(!original.exists());
        assert_eq!(
            std::fs::read(&renamed).unwrap(),
            "shared λ bytes".as_bytes()
        );
        mutation_succeeded(Obj::try_remove_file(&to, &world));
        mutation_succeeded(Obj::try_remove_dir(&dirname, &world));
        assert!(!directory.exists());

        let rename_error = Obj::try_rename(&from, &to, &world).unwrap();
        assert_eq!(field(&rename_error, 1).unbox(), 0);
        assert_eq!(
            text(&field(&rename_error, 5)),
            format!("{} and/or {}", text(&from), text(&to))
        );
        drop(rename_error);
        let link_error = Obj::try_hard_link(&from, &to, &world).unwrap();
        assert_eq!(field(&link_error, 1).unbox(), 0);
        assert_eq!(text(&field(&link_error, 5)), text(&from));
        drop(link_error);
        for (value, alias) in [&dirname, &from, &link, &to].into_iter().zip(&aliases) {
            assert_eq!(value.header().rc, 2);
            assert_eq!(text(value), text(alias));
        }
    }
    no_leaks();
}

#[test]
fn path_mutations_validate_all_inputs_before_effects() {
    let _guard = lock();
    let directory = path("mutation-preconditions");
    std::fs::create_dir(&directory).unwrap();
    let original = directory.join("original");
    let destination = directory.join("destination");
    std::fs::write(&original, b"preserved").unwrap();
    let from = Obj::mk_string(original.to_str().unwrap());
    let to = Obj::mk_string(destination.to_str().unwrap());
    let dirname = Obj::mk_string(directory.to_str().unwrap());
    let world = Obj::mk_nat(0);
    let bad = Obj::mk_nat(1);
    for operation in [
        Obj::try_create_dir,
        Obj::try_remove_dir,
        Obj::try_remove_file,
    ] {
        assert_eq!(
            operation(&bad, &world).err().unwrap(),
            FileIoError::InvalidFilename
        );
        assert_eq!(
            operation(&from, &bad).err().unwrap(),
            FileIoError::InvalidWorld
        );
    }
    for operation in [Obj::try_rename, Obj::try_hard_link] {
        assert_eq!(
            operation(&bad, &to, &world).err().unwrap(),
            FileIoError::InvalidFilename
        );
        assert_eq!(
            operation(&from, &bad, &world).err().unwrap(),
            FileIoError::InvalidFilename
        );
        assert_eq!(
            operation(&from, &to, &bad).err().unwrap(),
            FileIoError::InvalidWorld
        );
    }
    let from_nul = Obj::mk_string(&format!("{}\0suffix", original.display()));
    let to_nul = Obj::mk_string(&format!("{}\0suffix", destination.display()));
    let directory_nul = Obj::mk_string(&format!("{}\0suffix", directory.display()));
    for result in [
        Obj::try_create_dir(&to_nul, &world),
        Obj::try_remove_dir(&directory_nul, &world),
        Obj::try_remove_file(&from_nul, &world),
        Obj::try_rename(&from, &to_nul, &world),
        Obj::try_rename(&from_nul, &to, &world),
        Obj::try_hard_link(&from, &to_nul, &world),
        Obj::try_hard_link(&from_nul, &to, &world),
    ] {
        assert_eq!(field(&result.unwrap(), 1).unbox(), 0);
    }
    assert!(directory.is_dir());
    assert_eq!(std::fs::read(original).unwrap(), b"preserved");
    assert!(!destination.exists());
    assert_eq!(text(&dirname), directory.to_str().unwrap());
}

#[test]
fn path_observations_preserve_native_results_errors_and_filename_ownership() {
    let _guard = lock();
    let root = path("path-observations-λ");
    std::fs::create_dir(&root).unwrap();
    std::fs::create_dir(root.join("child")).unwrap();
    shadow::enable();
    {
        let world = Obj::mk_nat(0);
        let current = Obj::try_current_dir(&world).unwrap();
        assert_eq!(field(&current, 1).unbox(), 1);
        assert_eq!(
            text(&field(&current, 0)),
            std::env::current_dir().unwrap().to_str().unwrap()
        );
        let filename = Obj::mk_string(root.join("child/..").to_str().unwrap());
        let alias = filename.clone_ref();
        let before = filename.header().rc;
        let resolved = Obj::try_real_path(&filename, &world).unwrap();
        assert_eq!(field(&resolved, 1).unbox(), 1);
        assert_eq!(
            text(&field(&resolved, 0)),
            root.canonicalize().unwrap().to_str().unwrap()
        );
        assert_eq!(filename.header().rc, before);
        assert_eq!(text(&filename), text(&alias));
        let missing = Obj::mk_string(root.join("absent").to_str().unwrap());
        let failed = Obj::try_real_path(&missing, &world).unwrap();
        assert_eq!(field(&failed, 1).unbox(), 0);
        assert_eq!(field(&failed, 4).unbox(), 1);
        assert_eq!(text(&field(&failed, 5)), text(&missing));
        assert_eq!(text(&field(&failed, 6)), "");
        assert_eq!(
            missing.header().rc,
            2,
            "the error retains the borrowed filename"
        );
        let nul = Obj::mk_string(&format!("{}\0ignored", root.display()));
        let failed = Obj::try_real_path(&nul, &world).unwrap();
        assert_eq!(
            field(&failed, 1).unbox(),
            0,
            "an embedded NUL is never truncated to the existing path"
        );
    }
    no_leaks();
}

#[test]
fn monotonic_clocks_share_the_native_epoch_and_preserve_ownership() {
    fn nat(value: &Obj) -> u64 {
        if value.is_scalar() {
            value.unbox() as u64
        } else {
            let (_, size, limbs) = value.mpz_view();
            assert_eq!(size, 1);
            assert_eq!(limbs.len(), 1);
            limbs[0]
        }
    }

    let _guard = lock();
    shadow::enable();
    {
        let world = Obj::mk_nat(0);
        let first = Obj::try_mono_nanos_now(&world).unwrap();
        let milliseconds = Obj::try_mono_ms_now(&world).unwrap();
        let last = Obj::try_mono_nanos_now(&world).unwrap();
        let first_alias = first.clone_ref();
        assert!(nat(&first) > 0);
        assert!(nat(&first) <= nat(&last));
        assert!(nat(&first) / 1_000_000 <= nat(&milliseconds));
        assert!(nat(&milliseconds) <= nat(&last) / 1_000_000);
        assert_eq!(nat(&first_alias), nat(&first));
        assert_eq!(world.unbox(), 0);
    }
    no_leaks();
}

#[test]
fn process_observations_refuse_invalid_inputs_before_native_calls() {
    let _guard = lock();
    for world in [Obj::mk_nat(1), Obj::mk_ctor(0, vec![], &[])] {
        assert!(matches!(
            Obj::try_current_dir(&world),
            Err(FileIoError::InvalidWorld)
        ));
        assert!(matches!(
            Obj::try_real_path(&Obj::mk_string("."), &world),
            Err(FileIoError::InvalidWorld)
        ));
        assert!(matches!(
            Obj::try_get_env(&Obj::mk_string("PATH"), &world),
            Err(FileIoError::InvalidWorld)
        ));
        assert!(matches!(
            Obj::try_mono_ms_now(&world),
            Err(FileIoError::InvalidWorld)
        ));
        assert!(matches!(
            Obj::try_mono_nanos_now(&world),
            Err(FileIoError::InvalidWorld)
        ));
    }
    for bad in [
        Obj::mk_nat(0),
        Obj::mk_ctor(0, vec![], &[]),
        Obj::mk_array(vec![]),
    ] {
        assert!(matches!(
            Obj::try_real_path(&bad, &Obj::mk_nat(0)),
            Err(FileIoError::InvalidFilename)
        ));
        assert!(matches!(
            Obj::try_get_env(&bad, &Obj::mk_nat(0)),
            Err(FileIoError::InvalidString)
        ));
    }
}

#[test]
fn environment_observation_distinguishes_missing_empty_unicode_and_embedded_nul() {
    const CHILD: &str = "FLN_ENV_OBSERVATION_CHILD";
    const TEXT: &str = "FLN_ENV_OBSERVATION_TEXT";
    const EMPTY: &str = "FLN_ENV_OBSERVATION_EMPTY";
    const ABSENT: &str = "FLN_ENV_OBSERVATION_ABSENT";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--exact")
            .arg("handle::fs::tests::environment_observation_distinguishes_missing_empty_unicode_and_embedded_nul")
            .arg("--nocapture")
            .env(CHILD, "1")
            .env(TEXT, "aλ🙂z")
            .env(EMPTY, "")
            .env_remove(ABSENT)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    let _guard = lock();
    shadow::enable();
    {
        for (variable, present, expected) in [
            (TEXT.to_owned(), 1, "aλ🙂z"),
            (EMPTY.to_owned(), 1, ""),
            (ABSENT.to_owned(), 0, ""),
            (format!("{TEXT}\0ignored"), 0, ""),
        ] {
            let input = Obj::mk_string(&variable);
            let alias = input.clone_ref();
            let before = input.header().rc;
            let result = Obj::try_get_env(&input, &Obj::mk_nat(0)).unwrap();
            assert_eq!(result.header().tag, 0);
            assert_eq!(result.header().other, 2);
            assert_eq!(result.try_ctor_child(0).unwrap().unbox(), present);
            assert_eq!(text(&result.try_ctor_child(1).unwrap()), expected);
            assert_eq!(input.header().rc, before);
            assert_eq!(text(&input), text(&alias));
        }
    }
    no_leaks();
}

#[test]
fn file_io_preserves_borrows_aliases_unicode_nuls_and_finalizes_the_last_handle() {
    let _guard = lock();
    let path = path("aliases");
    shadow::enable();
    {
        let opened = open(&path, 1);
        let original = handle(&opened);
        let alias = original.clone_ref();
        drop(opened);
        drop(original);
        for source in ["first\n", "λ🙂\0tail"] {
            let input = Obj::mk_string(source);
            let before = (alias.header().rc, input.header().rc);
            let result = alias.try_file_put_str(&input, &Obj::mk_nat(0)).unwrap();
            assert_eq!(field(&result, 1).unbox(), 1);
            assert_eq!(field(&result, 0).unbox(), 0);
            assert_eq!((alias.header().rc, input.header().rc), before);
            assert_eq!(text(&input), source);
        }
    }
    no_leaks();
    assert_eq!(std::fs::read(path).unwrap(), "first\nλ🙂\0tail".as_bytes());
}

#[test]
fn file_flush_publishes_buffered_bytes_and_preserves_live_aliases() {
    let _guard = lock();
    let path = path("flush-aliases");
    shadow::enable();
    {
        let opened = open(&path, 1);
        let original = handle(&opened);
        let alias = original.clone_ref();
        drop(opened);
        let first = "buffered λ🙂\0tail";
        let written = original
            .try_file_put_str(&Obj::mk_string(first), &Obj::mk_nat(0))
            .unwrap();
        assert_eq!(field(&written, 1).unbox(), 1);
        assert!(std::fs::read(&path).unwrap().is_empty());
        let before = original.header().rc;
        for _ in 0..2 {
            let result = alias.try_file_flush(&Obj::mk_nat(0)).unwrap();
            assert_eq!(field(&result, 0).unbox(), 0);
            assert_eq!(field(&result, 1).unbox(), 1);
            for index in 2..5 {
                assert_eq!(field(&result, index).unbox(), 0);
            }
            assert!(text(&field(&result, 5)).is_empty());
            assert!(text(&field(&result, 6)).is_empty());
            assert_eq!(original.header().rc, before);
            assert_eq!(std::fs::read(&path).unwrap(), first.as_bytes());
        }
        drop(original);
        let written = alias
            .try_file_put_str(&Obj::mk_string("\nsecond"), &Obj::mk_nat(0))
            .unwrap();
        assert_eq!(field(&written, 1).unbox(), 1);
        let result = alias.try_file_flush(&Obj::mk_nat(0)).unwrap();
        assert_eq!(field(&result, 1).unbox(), 1);
        assert_eq!(
            std::fs::read(&path).unwrap(),
            "buffered λ🙂\0tail\nsecond".as_bytes()
        );
        assert!(alias.is_file_handle());
    }
    no_leaks();
}

#[test]
fn file_flush_rejects_invalid_inputs_before_flushing_any_handle() {
    let _guard = lock();
    let path = path("flush-preconditions");
    let opened = open(&path, 1);
    let handle = handle(&opened);
    let written = handle
        .try_file_put_str(&Obj::mk_string("still buffered"), &Obj::mk_nat(0))
        .unwrap();
    assert_eq!(field(&written, 1).unbox(), 1);
    assert!(std::fs::read(&path).unwrap().is_empty());
    for world in [Obj::mk_nat(1), Obj::mk_ctor(0, vec![], &[])] {
        assert!(matches!(
            handle.try_file_flush(&world),
            Err(FileIoError::InvalidWorld)
        ));
        assert!(std::fs::read(&path).unwrap().is_empty());
    }
    for other in [
        Obj::mk_nat(0),
        Obj::mk_ctor(0, vec![], &[]),
        Obj::mk_ref(Obj::mk_nat(0)),
        Obj::mk_external_counting(),
        Obj::mk_closure(2, vec![]),
        Obj::mk_string("not a handle"),
    ] {
        assert!(matches!(
            other.try_file_flush(&Obj::mk_nat(0)),
            Err(FileIoError::InvalidHandle)
        ));
        assert!(std::fs::read(&path).unwrap().is_empty());
    }
    let flushed = handle.try_file_flush(&Obj::mk_nat(0)).unwrap();
    assert_eq!(field(&flushed, 1).unbox(), 1);
    assert_eq!(std::fs::read(path).unwrap(), b"still buffered");
}

#[test]
fn file_flush_reports_real_buffered_write_failure() {
    use std::os::unix::fs::{FileTypeExt, MetadataExt};

    let _guard = lock();
    let full = std::path::Path::new("/dev/full");
    let Ok(metadata) = std::fs::symlink_metadata(full) else {
        return;
    };
    // Only Linux's actual full device (major 1, minor 7), never a regular
    // file or a symlink supplied at the same host path, may receive this write.
    if !metadata.file_type().is_char_device() || metadata.rdev() != 0x107 {
        return;
    }
    shadow::enable();
    {
        let opened = open(full, 1);
        let handle = handle(&opened);
        let written = handle
            .try_file_put_str(&Obj::mk_string("buffered"), &Obj::mk_nat(0))
            .unwrap();
        assert_eq!(field(&written, 1).unbox(), 1);
        let before = handle.header().rc;
        let result = handle.try_file_flush(&Obj::mk_nat(0)).unwrap();
        assert_eq!(field(&result, 0).unbox(), 0);
        assert_eq!(field(&result, 1).unbox(), 0);
        assert_eq!(field(&result, 2).unbox(), 14); // resourceExhausted.
        assert_eq!(field(&result, 3).unbox(), crate::stdio::ENOSPC as usize);
        assert_eq!(field(&result, 4).unbox(), 0);
        assert!(text(&field(&result, 5)).is_empty());
        assert!(!text(&field(&result, 6)).is_empty());
        assert_eq!(handle.header().rc, before);
    }
    no_leaks();
}

#[test]
fn file_flush_decodes_every_errno_without_a_filename() {
    let _guard = lock();
    shadow::enable();
    for (code, constructor) in [
        (crate::stdio::EPIPE, 3),   // resourceVanished
        (crate::stdio::EINTR, 10),  // interrupted, with an empty filename
        (crate::stdio::ENOENT, 11), // noFileOrDirectory, likewise
    ] {
        let native = Obj(crate::stdio::checked_flush_result(Err(code)));
        let result = file_result_transport(&native, false).unwrap();
        assert_eq!(field(&result, 1).unbox(), 0);
        assert_eq!(field(&result, 2).unbox(), constructor);
        assert_eq!(field(&result, 3).unbox(), code as usize);
        assert!(text(&field(&result, 5)).is_empty());
        assert!(!text(&field(&result, 6)).is_empty());
    }
    no_leaks();
}

#[test]
fn file_io_modes_keep_truncate_append_exclusive_and_read_only_semantics() {
    let _guard = lock();
    let path = path("modes");
    std::fs::write(&path, "old content").unwrap();
    for (mode, content, expected) in [
        (1, "first", "first"),
        (4, "!", "first!"),
        (3, "XY", "XYrst!"),
    ] {
        {
            let opened = open(&path, mode);
            let handle = handle(&opened);
            assert_eq!(
                field(
                    &handle
                        .try_file_put_str(&Obj::mk_string(content), &Obj::mk_nat(0))
                        .unwrap(),
                    1
                )
                .unbox(),
                1
            );
        }
        assert_eq!(std::fs::read_to_string(&path).unwrap(), expected);
    }
    let exclusive = open(&path, 2);
    assert_eq!(field(&exclusive, 1).unbox(), 0);
    assert_eq!(field(&exclusive, 3).unbox(), 17); // EEXIST, measured Linux contract.
    assert_eq!(text(&field(&exclusive, 5)), path.to_str().unwrap());
    assert_eq!(std::fs::read(&path).unwrap(), b"XYrst!");
    let created = path.with_extension("exclusive-new");
    drop(open(&created, 2));
    assert!(created.exists());
    let opened = open(&path, 0);
    let handle = handle(&opened);
    let failed = handle
        .try_file_put_str(&Obj::mk_string("refused"), &Obj::mk_nat(0))
        .unwrap();
    assert_eq!(field(&failed, 1).unbox(), 0);
    assert_eq!(field(&failed, 2).unbox(), 12);
    assert_eq!(field(&failed, 3).unbox(), crate::stdio::EBADF as usize);
    assert_eq!(field(&failed, 4).unbox(), 0);
    assert_eq!(std::fs::read(&path).unwrap(), b"XYrst!");
}

#[test]
fn file_io_rejects_invalid_inputs_before_effects_and_keeps_filename_nul_as_error() {
    let _guard = lock();
    let path = path("preconditions");
    std::fs::write(&path, "untouched").unwrap();
    let filename = Obj::mk_string(path.to_str().unwrap());
    assert!(matches!(
        Obj::try_file_open(&filename, &Obj::mk_nat(5), &Obj::mk_nat(0)),
        Err(FileIoError::InvalidMode)
    ));
    assert!(matches!(
        Obj::try_file_open(&filename, &Obj::mk_nat(1), &Obj::mk_nat(1)),
        Err(FileIoError::InvalidWorld)
    ));
    assert!(matches!(
        Obj::try_file_open(&Obj::mk_nat(0), &Obj::mk_nat(1), &Obj::mk_nat(0)),
        Err(FileIoError::InvalidFilename)
    ));
    let with_nul = format!("{}\0ignored", path.display());
    let error =
        Obj::try_file_open(&Obj::mk_string(&with_nul), &Obj::mk_nat(1), &Obj::mk_nat(0)).unwrap();
    assert_eq!(field(&error, 1).unbox(), 0);
    assert_eq!(field(&error, 2).unbox(), 12);
    assert_eq!(field(&error, 4).unbox(), 1);
    assert_eq!(text(&field(&error, 5)), with_nul);
    assert_eq!(text(&field(&error, 6)), "string contains NUL bytes");
    assert_eq!(std::fs::read(&path).unwrap(), b"untouched");
    let opened = open(&path, 3);
    let handle = handle(&opened);
    assert!(matches!(
        handle.try_file_put_str(&Obj::mk_string("bad"), &Obj::mk_nat(1)),
        Err(FileIoError::InvalidWorld)
    ));
    assert!(matches!(
        handle.try_file_put_str(&Obj::mk_ctor(0, vec![], &[]), &Obj::mk_nat(0)),
        Err(FileIoError::InvalidString)
    ));
    for other in [
        Obj::mk_nat(0),
        Obj::mk_ref(Obj::mk_nat(0)),
        Obj::mk_external_counting(),
        Obj::mk_closure(2, vec![]),
    ] {
        assert!(!other.is_file_handle());
        assert!(matches!(
            other.try_file_put_str(&Obj::mk_string("bad"), &Obj::mk_nat(0)),
            Err(FileIoError::InvalidHandle)
        ));
    }
    drop(handle);
    drop(opened);
    assert_eq!(std::fs::read(path).unwrap(), b"untouched");
}

#[test]
fn file_io_transport_refuses_fake_handles_logical_results_and_malformed_errors() {
    let _guard = lock();
    for payload in [
        Obj::mk_nat(0),
        Obj::mk_external_counting(),
        Obj::mk_ref(Obj::mk_nat(42)),
    ] {
        assert!(file_result_transport(&Obj::mk_ctor(0, vec![payload], &[]), true).is_none());
    }
    let logical = Obj::mk_ctor(0, vec![Obj::mk_nat(0), Obj::mk_nat(0)], &[]);
    assert!(file_result_transport(&logical, false).is_none());
    let malformed = Obj::mk_ctor(1, vec![Obj::mk_ctor(10, vec![Obj::mk_nat(0)], &[])], &[]);
    assert!(file_result_transport(&malformed, true).is_none());
    let missing = path("absent-parent").join("missing");
    let error = open(&missing, 0);
    assert_eq!(field(&error, 1).unbox(), 0);
    assert_eq!(field(&error, 2).unbox(), 11);
    assert_eq!(field(&error, 4).unbox(), 1);
    assert_eq!(text(&field(&error, 5)), missing.to_str().unwrap());
}

#[test]
fn file_io_is_not_swallowed_by_an_active_stdout_capture() {
    let _guard = lock();
    let path = path("capture-isolation");
    let capture = crate::handle::stdout_capture::StdoutCapture::begin(1).unwrap();
    {
        let opened = open(&path, 1);
        let handle = handle(&opened);
        let result = handle
            .try_file_put_str(&Obj::mk_string("file λ🙂\0\n"), &Obj::mk_nat(0))
            .unwrap();
        assert_eq!(field(&result, 1).unbox(), 1);
    }
    let output = capture.finish();
    assert_eq!(output.error, None);
    assert!(output.bytes.is_empty());
    assert_eq!(std::fs::read(path).unwrap(), "file λ🙂\0\n".as_bytes());
}

// Test-only OS fixtures: raw descriptors are uniquely owned and every path
// transfers them to FILE or closes them. No production native callback escapes.
// UNSAFE-LEDGER: FLN-UL-0635
#[allow(unsafe_code)]
unsafe extern "C" {
    fn close(fd: i32) -> i32;
    fn pipe(fds: *mut i32) -> i32;
    fn fdopen(fd: i32, mode: *const core::ffi::c_char) -> *mut core::ffi::c_void;
    fn signal(signum: i32, handler: usize) -> usize;
}

#[test]
fn file_io_failed_fdopen_closes_the_owned_descriptor_and_preserves_errno() {
    use std::os::fd::IntoRawFd;
    // The second close below must meet a free descriptor number. In a process
    // shared with other tests, one of them may have just been given it, and
    // the close would take their file away. So run alone in a child.
    const NAME: &str =
        "handle::fs::tests::file_io_failed_fdopen_closes_the_owned_descriptor_and_preserves_errno";
    if std::env::var_os("FLN_FILE_FDOPEN_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture", "--test-threads=1"])
            .env("FLN_FILE_FDOPEN_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "child status {:?}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        return;
    }
    let _guard = lock();
    let path = path("fdopen-failure");
    let descriptor = std::fs::File::create(&path).unwrap().into_raw_fd();
    let filename = Obj::mk_string(path.to_str().unwrap());
    // SAFETY: descriptor is uniquely transferred; null models fdopen failure
    // after real open. The second close observes EBADF, never another owner.
    // UNSAFE-LEDGER: FLN-UL-0636
    #[allow(unsafe_code)]
    unsafe {
        let result = Obj(crate::stdio::finish_handle_open(
            descriptor,
            core::ptr::null_mut(),
            22,
            filename.0,
        ));
        let error = file_result_transport(&result, true).unwrap();
        assert_eq!(field(&error, 3).unbox(), 22);
        assert_eq!(text(&field(&error, 5)), path.to_str().unwrap());
        assert_eq!(close(descriptor), -1);
        assert_eq!(crate::stdio::errno(), crate::stdio::EBADF);
    }
    assert!(path.exists(), "the already-created file is not rolled back");
}

#[test]
fn file_io_initializes_sigpipe_without_default_streams() {
    const NAME: &str = "handle::fs::tests::file_io_initializes_sigpipe_without_default_streams";
    if std::env::var_os("FLN_FILE_SIGPIPE_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture", "--test-threads=1"])
            .env("FLN_FILE_SIGPIPE_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "child status {:?}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        return;
    }
    // SAFETY: isolated child resets only its own signal policy, closes the
    // pipe reader, and transfers its uniquely owned writer to native Handle.
    // The safe write must establish SIG_IGN before fwrite can raise SIGPIPE.
    // UNSAFE-LEDGER: FLN-UL-0637
    #[allow(unsafe_code)]
    unsafe {
        signal(13, 0); // Linux SIGPIPE, SIG_DFL.
        let mut descriptors = [-1; 2];
        assert_eq!(pipe(descriptors.as_mut_ptr()), 0);
        assert_eq!(close(descriptors[0]), 0);
        let file = fdopen(descriptors[1], c"w".as_ptr());
        assert!(!file.is_null());
        let handle = Obj(crate::stdio::io_wrap_handle(file));
        let result = handle
            .try_file_put_str(&Obj::mk_string(&"x".repeat(128 * 1024)), &Obj::mk_nat(0))
            .unwrap();
        assert_eq!(field(&result, 1).unbox(), 0);
        assert_eq!(field(&result, 3).unbox(), 32); // EPIPE.
        assert!(!text(&field(&result, 6)).is_empty());
    }
}

#[test]
fn file_flush_initializes_sigpipe_without_default_streams() {
    const NAME: &str = "handle::fs::tests::file_flush_initializes_sigpipe_without_default_streams";
    if std::env::var_os("FLN_FILE_FLUSH_SIGPIPE_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture", "--test-threads=1"])
            .env("FLN_FILE_FLUSH_SIGPIPE_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "child status {:?}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        return;
    }
    // SAFETY: the isolated child owns the pipe descriptors, transfers the
    // writer FILE to one Handle, and buffers one byte before closing its own
    // reader. Raw putStr does not seed the SIGPIPE policy; safe flush must.
    // UNSAFE-LEDGER: FLN-UL-0663
    #[allow(unsafe_code)]
    unsafe {
        signal(13, 0); // Linux SIGPIPE, SIG_DFL.
        let mut descriptors = [-1; 2];
        assert_eq!(pipe(descriptors.as_mut_ptr()), 0);
        let file = fdopen(descriptors[1], c"w".as_ptr());
        assert!(!file.is_null());
        let handle = Obj(crate::stdio::io_wrap_handle(file));
        let input = Obj::mk_string("x");
        let written = Obj(crate::stdio::prim_handle_put_str(handle.0, input.0));
        assert_eq!(written.header().tag, 0);
        assert_eq!(close(descriptors[0]), 0);
        let result = handle.try_file_flush(&Obj::mk_nat(0)).unwrap();
        assert_eq!(field(&result, 1).unbox(), 0);
        assert_eq!(field(&result, 3).unbox(), crate::stdio::EPIPE as usize);
        assert!(!text(&field(&result, 6)).is_empty());
    }
}
