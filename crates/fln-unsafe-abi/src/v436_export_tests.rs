//! Unit & RC-balance tests for the 8 Lean v4.36.0 `lean.h` C-ABI exports
//! added under bead `fln-rc1218-bridge-program-gtxv.17`:
//! - `lean_byte_array_compare`, `lean_byte_array_lt`
//! - `lean_copy_sarray`, `lean_copy_sarray_nonlinear`
//! - `lean_copy_string`, `lean_copy_string_nonlinear`
//! - `lean_nat_powmod`, `lean_nat_size_in_bytes`

use crate::export::{
    export_lean_byte_array_compare, export_lean_byte_array_lt, export_lean_copy_sarray,
    export_lean_copy_sarray_nonlinear, export_lean_copy_string, export_lean_copy_string_nonlinear,
    export_lean_cstr_to_nat, export_lean_io_prim_handle_get_line,
    export_lean_io_prim_handle_put_str, export_lean_io_process_child_kill,
    export_lean_io_process_child_pid, export_lean_io_process_child_take_stdin,
    export_lean_io_process_child_try_wait, export_lean_io_process_child_wait,
    export_lean_io_process_get_current_dir, export_lean_io_process_set_current_dir,
    export_lean_io_process_spawn, export_lean_nat_powmod, export_lean_nat_size_in_bytes,
};
use crate::{object, rc, tagged};
use std::ffi::CString;

// UNSAFE-LEDGER: FLN-UL-0707
#[allow(unsafe_code)]
#[test]
fn v436_byte_array_compare_and_lt_match_upstream() {
    let _guard = crate::tests::lock();
    // SAFETY: allocates owned byte sarrays, borrows them for compare/lt,
    // and releases every allocation before returning.
    unsafe {
        let mk_ba = |bytes: &[u8]| {
            let o = object::alloc_sarray(1, bytes.len(), bytes.len());
            if !bytes.is_empty() {
                let (_, _, _, dst) = object::sarray_fields(o);
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
            }
            o
        };
        let empty = mk_ba(&[]);
        let ab = mk_ba(b"ab");
        let abc = mk_ba(b"abc");
        let ac = mk_ba(b"ac");

        assert_eq!(export_lean_byte_array_compare(empty, empty), 1);
        assert_eq!(export_lean_byte_array_compare(empty, ab), 0);
        assert_eq!(export_lean_byte_array_compare(ab, empty), 2);
        assert_eq!(export_lean_byte_array_compare(ab, abc), 0);
        assert_eq!(export_lean_byte_array_compare(abc, ab), 2);
        assert_eq!(export_lean_byte_array_compare(abc, ac), 0);
        assert_eq!(export_lean_byte_array_compare(ac, abc), 2);
        assert_eq!(export_lean_byte_array_compare(abc, abc), 1);

        assert!(!export_lean_byte_array_lt(empty, empty));
        assert!(export_lean_byte_array_lt(empty, ab));
        assert!(!export_lean_byte_array_lt(ab, empty));
        assert!(export_lean_byte_array_lt(ab, abc));
        assert!(export_lean_byte_array_lt(abc, ac));
        assert!(!export_lean_byte_array_lt(ac, abc));

        rc::dec_ref(empty);
        rc::dec_ref(ab);
        rc::dec_ref(abc);
        rc::dec_ref(ac);
    }
}

// UNSAFE-LEDGER: FLN-UL-0708
#[allow(unsafe_code)]
#[test]
fn v436_copy_sarray_and_copy_string_preserve_payload_and_rc() {
    let _guard = crate::tests::lock();
    // SAFETY: every owned object passed to `lean_copy_*` is consumed by the
    // callee per the `lean_obj_arg` contract; returned copies are inspected
    // and released via `rc::dec_ref`.
    unsafe {
        let sa = object::alloc_sarray(1, 4, 4);
        let (_, _, _, dst) = object::sarray_fields(sa);
        core::ptr::copy_nonoverlapping(b"lean".as_ptr(), dst, 4);

        let sa2 = export_lean_copy_sarray(sa, 16);
        let (esz, sz, cap, p) = object::sarray_fields(sa2);
        assert_eq!((esz, sz, cap), (1, 4, 16));
        assert_eq!(core::slice::from_raw_parts(p, sz), b"lean");

        let sa3 = export_lean_copy_sarray_nonlinear(sa2, 32);
        let (esz3, sz3, cap3, p3) = object::sarray_fields(sa3);
        assert_eq!((esz3, sz3, cap3), (1, 4, 32));
        assert_eq!(core::slice::from_raw_parts(p3, sz3), b"lean");
        rc::dec_ref(sa3);

        let text = "∀ α, α → α";
        let sz_bytes = text.len() + 1;
        let char_len = text.chars().count();
        let s1 = object::alloc_string_cap(sz_bytes, sz_bytes, char_len);
        let s1_dst = (&raw mut (*s1.cast::<crate::layout::LeanStringObject>()).m_data).cast::<u8>();
        core::ptr::copy_nonoverlapping(text.as_ptr(), s1_dst, text.len());
        s1_dst.add(text.len()).write(0);

        let s2 = export_lean_copy_string(s1, 64);
        let (nsz2, ncap2, nlen2, bytes2) = object::string_fields(s2);
        assert_eq!((nsz2, ncap2, nlen2), (sz_bytes, 64, char_len));
        assert_eq!(&bytes2[..nsz2 - 1], text.as_bytes());
        assert_eq!(bytes2[nsz2 - 1], 0);

        let s3 = export_lean_copy_string_nonlinear(s2, 128);
        let (nsz3, ncap3, nlen3, bytes3) = object::string_fields(s3);
        assert_eq!((nsz3, ncap3, nlen3), (sz_bytes, 128, char_len));
        assert_eq!(&bytes3[..nsz3 - 1], text.as_bytes());
        rc::dec_ref(s3);
    }
}

// UNSAFE-LEDGER: FLN-UL-0709
#[allow(unsafe_code)]
#[test]
fn v436_nat_powmod_and_size_in_bytes_match_upstream() {
    let _guard = crate::tests::lock();
    // SAFETY: allocates borrowed Nat operands (scalar & big mpz), inspects
    // returned normalized Nat objects, and releases all heap allocations.
    unsafe {
        let scalar_0 = tagged::boxi(0);
        let scalar_1 = tagged::boxi(1);
        let scalar_2 = tagged::boxi(2);
        let scalar_7 = tagged::boxi(7);
        let scalar_10 = tagged::boxi(10);
        let scalar_13 = tagged::boxi(13);

        // Scalar size_in_bytes == sizeof(usize) (8 on 64-bit).
        assert_eq!(
            export_lean_nat_size_in_bytes(scalar_0),
            core::mem::size_of::<usize>()
        );
        assert_eq!(
            export_lean_nat_size_in_bytes(scalar_13),
            core::mem::size_of::<usize>()
        );

        // 2^10 mod 13 = 1024 mod 13 = 10.
        let r1 = export_lean_nat_powmod(scalar_2, scalar_10, scalar_13);
        assert!(tagged::is_scalar(r1));
        assert_eq!(tagged::unbox(r1), 10);

        // m == 0 falls back to b ^ e: 2^7 mod 0 = 128.
        let r2 = export_lean_nat_powmod(scalar_2, scalar_7, scalar_0);
        assert!(tagged::is_scalar(r2));
        assert_eq!(tagged::unbox(r2), 128);

        // m == 1 always returns 0.
        let r3 = export_lean_nat_powmod(scalar_7, scalar_10, scalar_1);
        assert!(tagged::is_scalar(r3));
        assert_eq!(tagged::unbox(r3), 0);

        // Big 128-bit Mersenne prime p = 2^127 - 1 = 170141183460469231731687303715884105727.
        let p_cstr = CString::new("170141183460469231731687303715884105727").unwrap();
        let pm1_cstr = CString::new("170141183460469231731687303715884105726").unwrap();
        let p_obj = export_lean_cstr_to_nat(p_cstr.as_ptr());
        let pm1_obj = export_lean_cstr_to_nat(pm1_cstr.as_ptr());
        assert!(!tagged::is_scalar(p_obj));
        // 127-bit integer occupies 2 x 64-bit limbs = 16 bytes.
        assert_eq!(export_lean_nat_size_in_bytes(p_obj), 16);

        // Fermat's Little Theorem: 7^(p-1) mod p == 1.
        let flt = export_lean_nat_powmod(scalar_7, pm1_obj, p_obj);
        assert!(tagged::is_scalar(flt));
        assert_eq!(tagged::unbox(flt), 1);

        rc::dec_ref(p_obj);
        rc::dec_ref(pm1_obj);
    }
}

// UNSAFE-LEDGER: FLN-UL-0727
#[allow(unsafe_code)]
#[test]
fn v436_process_get_and_set_current_dir_match_upstream() {
    let _guard = crate::tests::lock();
    // SAFETY: allocates and releases owned Lean String and EIO result objects
    // while keeping process-wide cwd invariant (no race with sibling tests).
    unsafe {
        let res = export_lean_io_process_get_current_dir();
        assert_eq!((*res).m_tag, 0, "get_current_dir should return EIO.ok");
        let cwd_obj = object::ctor_get(res, 0);
        let (_, _, _, cwd_bytes) = object::string_fields(cwd_obj);
        let cwd_str = std::str::from_utf8(&cwd_bytes[..cwd_bytes.len() - 1]).unwrap();
        assert!(!cwd_str.is_empty());

        // Setting cwd to itself succeeds without perturbing concurrent tests.
        let set_ok = export_lean_io_process_set_current_dir(cwd_obj);
        assert_eq!((*set_ok).m_tag, 0, "set_current_dir(cwd) should succeed");
        rc::dec_ref(set_ok);
        rc::dec_ref(res);

        // Setting cwd to a nonexistent path returns EIO.error.
        let missing = crate::stdio::mk_string("/nonexistent_fln_v436_dir_should_fail");
        let set_err = export_lean_io_process_set_current_dir(missing);
        assert_eq!((*set_err).m_tag, 1, "missing dir must return EIO.error");
        rc::dec_ref(set_err);
        rc::dec_ref(missing);

        // Embedded NUL returns typed refusal error.
        let nul_str = object::mk_string_unchecked(b"a\0b", 3);
        let nul_err = export_lean_io_process_set_current_dir(nul_str);
        assert_eq!((*nul_err).m_tag, 1, "embedded NUL must return EIO.error");
        rc::dec_ref(nul_err);
        rc::dec_ref(nul_str);
    }
}

// UNSAFE-LEDGER: FLN-UL-0728
#[allow(unsafe_code)]
#[test]
fn v436_process_spawn_pipe_take_stdin_wait_try_wait_kill_and_pid() {
    let _guard = crate::tests::lock();
    // SAFETY: exercises the full Lean IO.Process C-ABI lifecycle over real OS
    // subprocesses and settles every allocated Lean object cleanly.
    unsafe {
        let ptr_sz = core::mem::size_of::<*mut crate::layout::LeanObject>();

        let mk_spawn_args =
            |cmd: &str, argv: &[&str], stdin_m: u8, stdout_m: u8, stderr_m: u8, setsid: bool| {
                let stdio = object::alloc_ctor(0, 0, 3);
                object::ctor_set_scalar::<u8>(stdio, 0, stdin_m);
                object::ctor_set_scalar::<u8>(stdio, 1, stdout_m);
                object::ctor_set_scalar::<u8>(stdio, 2, stderr_m);

                let cmd_o = crate::stdio::mk_string(cmd);
                let arr = object::alloc_array(argv.len(), argv.len());
                for (i, a) in argv.iter().enumerate() {
                    object::array_set_core(arr, i, crate::stdio::mk_string(a));
                }
                let cwd_none = tagged::boxi(0);
                let env_empty = object::alloc_array(0, 0);

                let sa = object::alloc_ctor(0, 5, 2);
                object::ctor_set(sa, 0, stdio);
                object::ctor_set(sa, 1, cmd_o);
                object::ctor_set(sa, 2, arr);
                object::ctor_set(sa, 3, cwd_none);
                object::ctor_set(sa, 4, env_empty);
                object::ctor_set_scalar::<u8>(sa, 5 * ptr_sz, 1); // inheritEnv = true
                object::ctor_set_scalar::<u8>(sa, 5 * ptr_sz + 1, u8::from(setsid));
                sa
            };

        // 1. Piped echo via `cat`: test spawn, child_pid, take_stdin, put_str,
        //    closing stdin via dec_ref, reading stdout via get_line, and wait == 0.
        let sa_cat = mk_spawn_args("/bin/cat", &[], 0, 0, 2, false);
        let spawned = export_lean_io_process_spawn(sa_cat);
        assert_eq!((*spawned).m_tag, 0, "spawn /bin/cat should return EIO.ok");
        let child = object::ctor_get(spawned, 0);
        rc::inc_ref_n(child, 1);
        rc::dec_ref(spawned);

        let pid = export_lean_io_process_child_pid(tagged::boxi(0), child);
        assert!(pid > 0, "spawned child pid must be > 0");

        // While cat waits for EOF on stdin, try_wait returns Option.none (scalar 0).
        let tw_none = export_lean_io_process_child_try_wait(tagged::boxi(0), child);
        assert_eq!((*tw_none).m_tag, 0);
        assert!(tagged::is_scalar(object::ctor_get(tw_none, 0)));
        assert_eq!(tagged::unbox(object::ctor_get(tw_none, 0)), 0);
        rc::dec_ref(tw_none);

        // Take stdin (consumes `child`), write a line, then release stdin handle to send EOF.
        let taken = export_lean_io_process_child_take_stdin(tagged::boxi(0), child);
        assert_eq!((*taken).m_tag, 0);
        let pair = object::ctor_get(taken, 0);
        let stdin_h = object::ctor_get(pair, 0);
        let child2 = object::ctor_get(pair, 1);
        rc::inc_ref_n(stdin_h, 1);
        rc::inc_ref_n(child2, 1);
        rc::dec_ref(taken);

        assert_eq!(
            export_lean_io_process_child_pid(tagged::boxi(0), child2),
            pid
        );
        let msg = crate::stdio::mk_string("frankenlean-abi-ok\n");
        let put = export_lean_io_prim_handle_put_str(stdin_h, msg);
        assert_eq!((*put).m_tag, 0);
        rc::dec_ref(put);
        rc::dec_ref(msg);
        // Drop stdin handle -> fclose -> EOF for `cat`.
        rc::dec_ref(stdin_h);

        let stdout_h = object::ctor_get(child2, 1);
        let line_res = export_lean_io_prim_handle_get_line(stdout_h);
        assert_eq!((*line_res).m_tag, 0);
        let line_obj = object::ctor_get(line_res, 0);
        let (_, _, _, line_bytes) = object::string_fields(line_obj);
        assert_eq!(&line_bytes[..line_bytes.len() - 1], b"frankenlean-abi-ok\n");
        rc::dec_ref(line_res);

        let waited = export_lean_io_process_child_wait(tagged::boxi(0), child2);
        assert_eq!((*waited).m_tag, 0);
        assert_eq!(tagged::unbox(object::ctor_get(waited, 0)), 0);
        rc::dec_ref(waited);
        rc::dec_ref(child2);

        // 2. Spawn sleeper with setsid=true, kill it via child_kill, verify wait == 128 + 9 = 137.
        let sa_sleep = mk_spawn_args("/bin/sleep", &["30"], 2, 2, 2, true);
        let sp_sleep = export_lean_io_process_spawn(sa_sleep);
        assert_eq!((*sp_sleep).m_tag, 0, "spawn /bin/sleep should succeed");
        let sleep_child = object::ctor_get(sp_sleep, 0);
        let killed = export_lean_io_process_child_kill(tagged::boxi(0), sleep_child);
        assert_eq!((*killed).m_tag, 0, "child_kill should succeed");
        rc::dec_ref(killed);
        let kill_wait = export_lean_io_process_child_wait(tagged::boxi(0), sleep_child);
        assert_eq!((*kill_wait).m_tag, 0);
        assert_eq!(
            tagged::unbox(object::ctor_get(kill_wait, 0)),
            137,
            "SIGKILL must decode to bash convention 128 + 9 = 137"
        );
        rc::dec_ref(kill_wait);
        rc::dec_ref(sp_sleep);

        // 3. Spawning a missing executable returns EIO.error cleanly without leaking `args`.
        let sa_missing = mk_spawn_args("/nonexistent_fln_binary_xyz", &[], 2, 2, 2, false);
        let sp_err = export_lean_io_process_spawn(sa_missing);
        assert_eq!((*sp_err).m_tag, 1, "missing binary must return EIO.error");
        rc::dec_ref(sp_err);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn v436_plugin_door_revocation_first_and_receipts() {
    let _guard = crate::tests::lock();
    use crate::plugin::{NativePlugin, PluginDoorEventKind};
    use std::path::Path;

    // Open standard platform libm (or libc) read-only to test the revocation-first
    // product plugin door lifecycle and receipt stream without executing foreign Lean code.
    let candidates = [
        "/lib/x86_64-linux-gnu/libm.so.6",
        "/usr/lib/x86_64-linux-gnu/libm.so.6",
        "/lib64/libm.so.6",
        "libm.so.6",
    ];
    let plugin = candidates
        .iter()
        .find_map(|p| NativePlugin::open(Path::new(p), false).ok())
        .expect("platform libm.so.6 must open via NativePlugin::open");

    let pid = plugin.plugin_id();
    assert!(pid >= 1);
    assert!(!plugin.is_revoked());

    // Binding a real symbol before revocation succeeds and emits SymbolResolved + ClosureBound.
    let bound = plugin
        .bind_boxed_closure("sin", 1)
        .expect("binding existing symbol before revocation succeeds");
    drop(bound);

    // Revoke FIRST: latches immediately and is idempotent.
    plugin.revoke();
    assert!(plugin.is_revoked());
    plugin.revoke();

    // Post-revocation init_module and bind_boxed_closure MUST refuse before touching code pages.
    let Err(err_init) = plugin.init_module("sin", false) else {
        panic!("init_module must refuse after revoke");
    };
    assert!(err_init.contains("revoked"), "got: {err_init}");

    let Err(err_bind) = plugin.bind_boxed_closure("sin", 1) else {
        panic!("bind_boxed_closure must refuse after revoke");
    };
    assert!(err_bind.contains("revoked"), "got: {err_bind}");

    // Verify receipt ordering and exact event stream before close.
    let pre_close = plugin.receipts();
    let kinds: Vec<PluginDoorEventKind> = pre_close.iter().map(|r| r.kind).collect();
    assert_eq!(
        kinds,
        vec![
            PluginDoorEventKind::Opened,
            PluginDoorEventKind::SymbolResolved,
            PluginDoorEventKind::ClosureBound,
            PluginDoorEventKind::Revoked,
            PluginDoorEventKind::RefusedRevoked,
            PluginDoorEventKind::RefusedRevoked,
        ]
    );
    assert!(pre_close.iter().all(|r| r.plugin_id == pid));

    // Explicit receipted close returns exact platform dlclose status == 0.
    let closed = plugin.close();
    assert_eq!(closed.kind, PluginDoorEventKind::Closed);
    assert_eq!(closed.plugin_id, pid);
    assert_eq!(closed.dlclose_status, Some(0));
}

#[test]
fn v436_plugin_pre_dlopen_hash_revocation_and_init_dag() {
    let _guard = crate::tests::lock();
    use crate::plugin::{
        NativePlugin, is_plugin_digest_revoked, order_plugin_initializers, plugin_file_sha256,
        revoke_plugin_digest,
    };

    // 1. Write a sentinel non-ELF file; revoking its SHA-256 must refuse BEFORE dlopen
    //    (dlopen would otherwise report an invalid ELF header error).
    let scratch =
        fln_core::scratch::ScratchRoot::suite("revoked-plugin").expect("create temp plugin dir");
    let tmp = scratch.join("probe.so");
    std::fs::write(&tmp, b"NOT_AN_ELF_SENTINEL_REVOKED_PLUGIN_PAYLOAD")
        .expect("write temp plugin probe");
    let digest = plugin_file_sha256(&tmp).expect("compute sha256");
    assert_eq!(digest.len(), 64);
    assert!(!is_plugin_digest_revoked(&digest));

    revoke_plugin_digest(&digest).expect("revoke valid hex digest");
    assert!(is_plugin_digest_revoked(&digest));

    let err = match NativePlugin::open(&tmp, false) {
        Ok(_) => panic!("revoked digest must refuse before dlopen"),
        Err(err) => err,
    };
    assert!(
        err.contains("refusing dlopen") && err.contains(&digest),
        "must refuse pre-dlopen by digest, got: {err}"
    );

    // 2. Deterministic acyclic initializer DAG topological order.
    let ordered = order_plugin_initializers(&[
        ("App.Main", &["Std.Data", "Init.Core"]),
        ("Std.Data", &["Init.Core"]),
        ("Init.Core", &[]),
    ])
    .expect("acyclic init DAG orders cleanly");
    assert_eq!(ordered, vec!["Init.Core", "Std.Data", "App.Main"]);

    // 3. Cyclic initializer DAG refuses with exact cycle node receipt.
    let cycle_err = order_plugin_initializers(&[
        ("Mod.A", &["Mod.C"]),
        ("Mod.B", &["Mod.A"]),
        ("Mod.C", &["Mod.B"]),
    ])
    .expect_err("cyclic init DAG must refuse");
    assert_eq!(cycle_err.cycle, vec!["Mod.A", "Mod.B", "Mod.C"]);
    assert!(cycle_err.message.contains("cyclic plugin initializer DAG"));
}
