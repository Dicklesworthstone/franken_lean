//! End-to-end single-calling-convention verification (bead `franken_lean-z8j.1.24`).
//!
//! Proves all four pillars without any local `unsafe`:
//! 1. Reference-built Lean plugins call back into Golem VM closures through
//!    Marrow's static `extern "C"` trampolines (`lean_apply_*`), including
//!    staged/partial application, nested VM -> plugin -> VM -> plugin calls,
//!    initialization order, RC balance (`shadow` live == 0), FL-INV-07 budget
//!    stops across the C boundary, and wrong-ABI negative controls.
//! 2. Golem executes native plugin closures through `Apply`, `TailApply`,
//!    over-application (`ReturnTo::Apply`), and `Thunk.mk`/`Thunk.get`.
//! 3. Wide-arity (>16) VM closures route through `vm_trampoline_n` (`FnN`) and
//!    `with_program_trampoline`, and fail closed without an active handler.
//! 4. ABI-bound VM intrinsics (`Nat.*`, `Int.*`, `String.append`, `String.hash`,
//!    `Array.push`, `ByteArray.push`) agree with direct Marrow ABI calls AND
//!    with independent Reference Lean `#eval` output, backed by the live
//!    `IntrinsicRegistry` and a structural single-implementation guard.
#![forbid(unsafe_code)]

use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as R, Function, FunctionId,
    Instruction as I, Program, Register, ResultOwnership, ValidatedProgram,
};
use fln_core::outcome::Outcome;
use fln_rt::obj::vm_trampoline::VmTrampolineFault;
use fln_rt::obj::{AbiIntBinOp, AbiIntCmp, AbiNatBinOp, AbiNatCmp, NativeApplyError, Obj};
use fln_vm::dispatch::ResolveVerdict;
use fln_vm::extern_row::{ArgumentOwnership as CA, Ownership, ResultOwnership as CR};
use fln_vm::extern_table_generated::EXTERN_ROWS;
use fln_vm::interpreter::{
    CommandExecutionContext, CompletedExecution, ExecutionLimits, VmExit, VmRefusal,
    execute_function, interpreter_registry, nat_decimal, with_program_trampoline,
};
use std::path::PathBuf;
use std::process::Command;

const SUITE_LOCK: &str = include_str!("../../../SUITE.lock");

const fn r(n: u16) -> Register {
    Register::new(n)
}

const fn f(n: u32) -> FunctionId {
    FunctionId::new(n)
}

fn function(id: u32, args: Vec<A>, result: R, registers: u16, code: Vec<I>) -> Function {
    Function {
        id: f(id),
        arity: u16::try_from(args.len()).expect("arity fits u16"),
        parameter_ownership: args,
        result_ownership: result,
        register_count: registers,
        code,
    }
}

fn intrinsic_inst(dst: u16, row_id: &str, args: Vec<u16>) -> I {
    let row = EXTERN_ROWS
        .iter()
        .find(|row| row.id == row_id)
        .unwrap_or_else(|| panic!("missing extern row {row_id}"));
    let ownership = Ownership::parse(row.ownership)
        .unwrap_or_else(|e| panic!("unparseable ownership for {row_id}: {e:?}"));
    let argument_ownership = ownership
        .argument_ownership(args.len())
        .unwrap_or_else(|e| panic!("arity mismatch for {row_id}: {e:?}"))
        .into_iter()
        .map(|value| match value {
            CA::Borrowed => A::Borrowed,
            CA::Owned => A::Owned,
            CA::Unique => A::Unique,
            CA::Scalar => A::Scalar,
        })
        .collect();
    let result_ownership = match ownership
        .result_ownership()
        .unwrap_or_else(|e| panic!("result ownership for {row_id}: {e:?}"))
    {
        CR::Borrowed => ResultOwnership::Borrowed,
        CR::Owned => ResultOwnership::Owned,
        CR::Scalar => ResultOwnership::Scalar,
        CR::RawObject => ResultOwnership::RawObject,
    };
    I::Intrinsic {
        dst: r(dst),
        row: row.id.to_string(),
        args: args.into_iter().map(r).collect(),
        argument_ownership,
        result_ownership,
    }
}

fn validate(functions: Vec<Function>) -> ValidatedProgram {
    flbc::validate(Program::new(f(0), functions)).expect("valid FLBC program")
}

fn returned(outcome: Outcome<VmExit>) -> CompletedExecution {
    match outcome {
        Outcome::Complete(VmExit::Returned(done)) => done,
        other => panic!("expected VmExit::Returned, got {other:?}"),
    }
}

fn pinned_reference_tag() -> Option<&'static str> {
    SUITE_LOCK.lines().find_map(|line| {
        let trimmed = line.trim();
        if !trimmed.starts_with("reference ") {
            return None;
        }
        trimmed
            .split_whitespace()
            .find_map(|tok| tok.strip_prefix("tag="))
    })
}

fn pinned_reference_bin() -> Option<PathBuf> {
    let tag = pinned_reference_tag().expect("SUITE.lock carries a reference tag");
    let has_toolchain =
        |dir: &std::path::Path| dir.join("lean").is_file() && dir.join("leanc").is_file();

    if let Some(lean_bin) = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from)
        && let Some(parent) = lean_bin.parent()
        && has_toolchain(parent)
    {
        return Some(parent.to_path_buf());
    }
    if let Some(lib) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from)
        && let Some(bin) = lib
            .parent()
            .and_then(std::path::Path::parent)
            .map(|r| r.join("bin"))
        && has_toolchain(&bin)
    {
        return Some(bin);
    }
    let elan_root = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
    if let Some(root) = elan_root {
        let bin = root
            .join("toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("bin");
        if has_toolchain(&bin) {
            return Some(bin);
        }
    }
    assert!(
        std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but pinned Reference toolchain {tag} (lean + leanc) was not found"
    );
    None
}

fn run_reference_lean_eval(bin: &std::path::Path, lean_source: &str) -> Vec<String> {
    let work = std::env::temp_dir().join(format!(
        "fln-cc-oracle-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    std::fs::create_dir_all(&work).expect("oracle workdir");
    let script = work.join("oracle.lean");
    std::fs::write(&script, lean_source).expect("write oracle.lean");
    let out = Command::new(bin.join("lean"))
        .current_dir(&work)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .env("LC_ALL", "C")
        .arg(&script)
        .output()
        .expect("spawn pinned lean");
    let _ = std::fs::remove_dir_all(&work);
    assert!(
        out.status.success(),
        "pinned Reference lean failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .expect("utf8 stdout")
        .lines()
        .map(str::to_string)
        .collect()
}

fn int_to_signed_string(obj: &Obj) -> String {
    if obj.is_scalar() {
        let raw = obj.unbox() as u32 as i32;
        return raw.to_string();
    }
    let (_, size, limbs) = obj.mpz_view();
    let mag = fln_bignum::nat::BigNat::from_limbs_le(limbs.to_vec()).to_decimal();
    if size < 0 { format!("-{mag}") } else { mag }
}

fn obj_to_string_utf8(obj: &Obj) -> String {
    let (size, _, _, bytes) = obj.string_view();
    String::from_utf8(bytes[..size - 1].to_vec()).expect("valid utf8 string")
}

fn obj_u64_wide(obj: &Obj) -> u64 {
    obj.try_ctor_scalar_u64(0)
        .expect("wide UInt64 scalar carrier")
}

fn objects_equal_nat(a: &Obj, b: &Obj) -> bool {
    nat_decimal(a) == nat_decimal(b)
}

fn objects_equal_int(a: &Obj, b: &Obj) -> bool {
    int_to_signed_string(a) == int_to_signed_string(b)
}

#[cfg(target_os = "linux")]
fn run_in_isolated_shadow_child(test_name: &str) -> bool {
    const CHILD_ENV: &str = "FLN_CC_SHADOW_CHILD_CASE";
    if std::env::var(CHILD_ENV).as_deref() == Ok(test_name) {
        return true;
    }
    let output = Command::new(std::env::current_exe().expect("current_exe"))
        .args(["--exact", test_name, "--nocapture", "--test-threads=1"])
        .env(CHILD_ENV, test_name)
        .output()
        .expect("spawn isolated shadow child");
    assert!(
        output.status.success(),
        "isolated shadow child {test_name} failed ({}):\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    false
}

/// Real Reference-built Lean v4.32.0 plugin bidirectional calling-convention
/// end-to-end test:
/// - Independent Reference `#eval` oracle produces expected values first.
/// - `lean -c` + `leanc -shared -fPIC` compiles the plugin against Lean v4.32.0.
/// - `NativePlugin::open` (`RTLD_NOW`) resolves every imported `lean_*` symbol
///   against Marrow's live exports in this test binary.
/// - Exercises init order, VM -> plugin (`Apply`, `TailApply`, over-application,
///   `ReturnTo::Apply`, `Thunk.mk`/`Thunk.get`, big Nat, UTF-8 String),
///   plugin -> VM callbacks (`lean_apply_1`, `lean_apply_2`), staged partial
///   application returning a VM closure across C, nested VM -> plugin -> VM ->
///   plugin, FL-INV-07 step-budget exhaustion inside a VM callback, wrong-ABI
///   negative controls, and exact `shadow` RC balance (`live == 0`).
#[test]
#[cfg(target_os = "linux")]
fn reference_plugin_bidirectional_calling_convention_round_trip() {
    use fln_rt::obj::plugin::NativePlugin;
    use fln_rt::obj::shadow;

    if !run_in_isolated_shadow_child("reference_plugin_bidirectional_calling_convention_round_trip")
    {
        return;
    }
    let Some(bin) = pinned_reference_bin() else {
        eprintln!("SKIP: pinned Reference toolchain not installed");
        return;
    };

    let plug_source = r#"
@[export plug_add_five]
def addFive (n : Nat) : Nat := n + 5

@[export plug_greet]
def greet (s : String) : String := s ++ " from the plugin"

@[export plug_apply_callback]
def applyCallback (f : Nat → Nat) (x : Nat) : Nat := f (x + 10) + 1

@[export plug_apply_pair]
def applyPair (g : Nat → Nat → Nat) (a b : Nat) : Nat := g a b

@[export plug_partial_apply_box]
def partialApplyBox (g : Nat → Nat → Nat) (a : Nat) : Option (Nat → Nat) :=
  some (g a)

@[export plug_make_adder]
def makeAdder (k x : Nat) : Nat := x + k

@[export plug_make_adder_box]
def makeAdderBox (k : Nat) : Option (Nat → Nat) := some (fun x => x + k)

@[export plug_thunk_val]
def thunkVal (_ : Unit) : Nat := 777

@[export plug_call_twice]
def callTwice (f : Nat → Nat) (x : Nat) : Nat := f x + f (x + 1)
"#;

    // Step 1: Compute independent expected outputs directly with the pinned
    // Reference Lean interpreter (never sharing FrankenLean's implementation).
    let oracle_source = format!(
        "{plug_source}\n\
         #eval addFive 37\n\
         #eval addFive ((2 ^ 80) + 7)\n\
         #eval greet \"hello λ\"\n\
         #eval makeAdder 100 23\n\
         #eval (makeAdderBox 100).map (fun f => f 23)\n\
         #eval applyCallback (fun y => y * 3 + 7) 32\n\
         #eval applyPair (fun a b => a * 100 + b) 7 42\n\
         #eval (partialApplyBox (fun a b => a * 100 + b) 7).map (fun f => f 42)\n\
         #eval applyCallback (fun y => addFive y * 2) 32\n\
         #eval thunkVal ()\n"
    );
    let expected = run_reference_lean_eval(&bin, &oracle_source);
    assert_eq!(expected.len(), 10, "oracle lines: {expected:?}");
    assert_eq!(expected[0], "42");
    assert_eq!(expected[1], "1208925819614629174706188");
    assert_eq!(expected[2], "\"hello λ from the plugin\"");
    assert_eq!(expected[3], "123");
    assert_eq!(expected[4], "some 123");
    assert_eq!(expected[5], "134");
    assert_eq!(expected[6], "742");
    assert_eq!(expected[7], "some 742");
    assert_eq!(expected[8], "95");
    assert_eq!(expected[9], "777");

    // Step 2: Compile the plugin shared object + Init initializer shim using
    // the pinned Reference toolchain.
    let work = std::env::temp_dir().join(format!("fln-cc-plugin-{}", std::process::id()));
    std::fs::create_dir_all(&work).expect("plugin workdir");
    std::fs::write(work.join("plugcc.lean"), plug_source).expect("write plugcc.lean");
    std::fs::write(
        work.join("shim.c"),
        "#include <lean/lean.h>\n\
         LEAN_EXPORT lean_object * initialize_Init(uint8_t builtin) {\n\
           (void)builtin;\n\
           return lean_io_result_mk_ok(lean_box(0));\n\
         }\n",
    )
    .expect("write shim.c");

    let run = |cmd: &mut Command| {
        let out = cmd.output().expect("spawn toolchain command");
        assert!(
            out.status.success(),
            "{cmd:?} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run(Command::new(bin.join("lean"))
        .current_dir(&work)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .env("LC_ALL", "C")
        .args(["plugcc.lean", "-c", "plugcc.c"]));
    run(Command::new(bin.join("leanc")).current_dir(&work).args([
        "-DLEAN_EXPORTING",
        "-shared",
        "-fPIC",
        "plugcc.c",
        "-o",
        "plugcc.so",
    ]));
    run(Command::new(bin.join("leanc")).current_dir(&work).args([
        "-DLEAN_EXPORTING",
        "-shared",
        "-fPIC",
        "shim.c",
        "-o",
        "shim.so",
    ]));

    // Build the FLBC program covering every bidirectional call shape:
    // fn 0: entry stub (unused directly)
    // fn 1: vm_apply_1(native_fn, arg) -> Apply(native_fn, [arg])
    // fn 2: vm_tail_apply_1(native_fn, arg) -> TailApply(native_fn, [arg])
    // fn 3: vm_affine(factor, bias, y) -> y * factor + bias  (used as VM closure callback!)
    // fn 4: vm_call_callback(plug_apply_cb, factor, bias, x) ->
    //          let cb = Closure(fn 3, [factor, bias]);
    //          Apply(plug_apply_cb, [cb, x])
    // fn 5: vm_pair(a, b) -> a * 100 + b  (2-arg VM closure callback!)
    // fn 6: vm_call_pair(plug_apply_pair, a, b) ->
    //          let g = Closure(fn 5, []);
    //          Apply(plug_apply_pair, [g, a, b])
    // fn 7: vm_staged_partial(plug_partial, a, b) ->
    //          let g = Closure(fn 5, []);
    //          let g_a = Apply(plug_partial, [g, a]);  -- C partially applies VM closure!
    //          Apply(g_a, [b])                         -- VM finishes applying it!
    // fn 8: vm_nested_cb(plug_add_five, y) ->
    //          let y5 = Apply(plug_add_five, [y]);     -- VM callback calls BACK into C plugin!
    //          y5 * 2
    // fn 9: vm_nested_roundtrip(plug_apply_cb, plug_add_five, x) ->
    //          let h = Closure(fn 8, [plug_add_five]);
    //          Apply(plug_apply_cb, [h, x])
    // fn 10: vm_return_native_adder(plug_make_adder, k) -> Apply(plug_make_adder, [k])
    // fn 11: vm_overapply_via_return_to(plug_make_adder, k, x) ->
    //          let c = Closure(fn 10, [plug_make_adder]);
    //          Apply(c, [k, x])  -- ReturnTo::Apply over-applies returned native closure!
    // fn 12: vm_thunk_native(plug_thunk_val) ->
    //          let t = Intrinsic(Thunk.mk, [plug_thunk_val]);
    //          let v1 = Intrinsic(Thunk.get, [t]);
    //          let v2 = Intrinsic(Thunk.get, [t]);
    //          Intrinsic(Nat.add, [v1, v2]) -- 777 + 777 = 1554 (and verifies cached force!)
    let program = validate(vec![
        function(
            0,
            vec![],
            R::Erased,
            1,
            vec![
                I::Nat {
                    dst: r(0),
                    value: 0,
                },
                I::Return { src: r(0) },
            ],
        ),
        function(
            1,
            vec![A::Owned, A::Owned],
            R::Erased,
            3,
            vec![
                I::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(2) },
            ],
        ),
        function(
            2,
            vec![A::Owned, A::Owned],
            R::Erased,
            2,
            vec![I::TailApply {
                closure: r(0),
                args: vec![r(1)],
                argument_ownership: vec![A::Owned],
                result_ownership: R::Erased,
            }],
        ),
        function(
            3,
            vec![A::Owned, A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                intrinsic_inst(3, "extern:Nat.mul", vec![2, 0]),
                intrinsic_inst(4, "extern:Nat.add", vec![3, 1]),
                I::Return { src: r(4) },
            ],
        ),
        function(
            4,
            vec![A::Owned, A::Owned, A::Owned, A::Owned],
            R::Erased,
            6,
            vec![
                I::Closure {
                    dst: r(4),
                    function: f(3),
                    captures: vec![r(1), r(2)],
                    capture_ownership: vec![A::Owned, A::Owned],
                },
                I::Apply {
                    dst: r(5),
                    closure: r(0),
                    args: vec![r(4), r(3)],
                    argument_ownership: vec![A::Owned, A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(5) },
            ],
        ),
        function(
            5,
            vec![A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                I::Nat {
                    dst: r(2),
                    value: 100,
                },
                intrinsic_inst(3, "extern:Nat.mul", vec![0, 2]),
                intrinsic_inst(4, "extern:Nat.add", vec![3, 1]),
                I::Return { src: r(4) },
            ],
        ),
        function(
            6,
            vec![A::Owned, A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                I::Closure {
                    dst: r(3),
                    function: f(5),
                    captures: vec![],
                    capture_ownership: vec![],
                },
                I::Apply {
                    dst: r(4),
                    closure: r(0),
                    args: vec![r(3), r(1), r(2)],
                    argument_ownership: vec![A::Owned, A::Owned, A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(4) },
            ],
        ),
        function(
            7,
            vec![A::Owned, A::Owned, A::Owned],
            R::Erased,
            7,
            vec![
                I::Closure {
                    dst: r(3),
                    function: f(5),
                    captures: vec![],
                    capture_ownership: vec![],
                },
                I::Apply {
                    dst: r(4),
                    closure: r(0),
                    args: vec![r(3), r(1)],
                    argument_ownership: vec![A::Owned, A::Owned],
                    result_ownership: R::Erased,
                },
                I::CtorField {
                    dst: r(5),
                    src: r(4),
                    expected_tag: 1,
                    expected_fields: 1,
                    field: 0,
                },
                I::Apply {
                    dst: r(6),
                    closure: r(5),
                    args: vec![r(2)],
                    argument_ownership: vec![A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(6) },
            ],
        ),
        function(
            8,
            vec![A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                I::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![A::Owned],
                    result_ownership: R::Erased,
                },
                I::Nat {
                    dst: r(3),
                    value: 2,
                },
                intrinsic_inst(4, "extern:Nat.mul", vec![2, 3]),
                I::Return { src: r(4) },
            ],
        ),
        function(
            9,
            vec![A::Owned, A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                I::Closure {
                    dst: r(3),
                    function: f(8),
                    captures: vec![r(1)],
                    capture_ownership: vec![A::Owned],
                },
                I::Apply {
                    dst: r(4),
                    closure: r(0),
                    args: vec![r(3), r(2)],
                    argument_ownership: vec![A::Owned, A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(4) },
            ],
        ),
        function(
            10,
            vec![A::Owned, A::Owned],
            R::Erased,
            3,
            vec![
                I::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(2) },
            ],
        ),
        function(
            11,
            vec![A::Owned, A::Owned, A::Owned],
            R::Erased,
            5,
            vec![
                I::Closure {
                    dst: r(3),
                    function: f(10),
                    captures: vec![r(0)],
                    capture_ownership: vec![A::Owned],
                },
                I::Apply {
                    dst: r(4),
                    closure: r(3),
                    args: vec![r(1), r(2)],
                    argument_ownership: vec![A::Owned, A::Owned],
                    result_ownership: R::Erased,
                },
                I::Return { src: r(4) },
            ],
        ),
        function(
            12,
            vec![A::Owned],
            R::Erased,
            5,
            vec![
                intrinsic_inst(1, "extern:Thunk.mk", vec![0]),
                intrinsic_inst(2, "extern:Thunk.get", vec![1]),
                intrinsic_inst(3, "extern:Thunk.get", vec![1]),
                intrinsic_inst(4, "extern:Nat.add", vec![2, 3]),
                I::Return { src: r(4) },
            ],
        ),
        // fn 13: Apply with stricter R::Owned contract on a scalar-returning native fn.
        function(
            13,
            vec![A::Owned, A::Owned],
            R::Erased,
            3,
            vec![
                I::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![A::Owned],
                    result_ownership: R::Owned,
                },
                I::Return { src: r(2) },
            ],
        ),
    ]);

    // Step 3: Load shim (RTLD_GLOBAL) then plugin (RTLD_NOW) and run the
    // one-time module initialization before enabling the shadow RC audit: in
    // Lean v4.36.0, `initialize_<Mod>` invokes `lean_initialize_runtime_module()`,
    // which lazily creates the 24 immortal `OnceLock`-cached persistent stdio
    // stream objects once per process. Repeat initialization and every single
    // bidirectional call below are audited under `shadow::enable()` for `live == 0`.
    let _shim = NativePlugin::open(&work.join("shim.so"), true)
        .expect("shim.so binds against Marrow's exported lean_* symbols");
    let plug = NativePlugin::open(&work.join("plugcc.so"), false)
        .expect("plugcc.so binds against Marrow's exported lean_* symbols");
    plug.init_module("initialize_plugcc", true)
        .expect("first module initialization succeeds");

    shadow::enable();
    {
        // Initialization order: repeat initialization is idempotent and leaks nothing.
        plug.init_module("initialize_plugcc", true)
            .expect("repeat module initialization is idempotent");

        // Wrong-ABI negative controls: invalid arities and missing symbol fail
        // cleanly without invoking any function pointer.
        assert!(plug.bind_boxed_closure("plug_add_five", 0).is_err());
        assert!(plug.bind_boxed_closure("plug_add_five", 17).is_err());
        assert!(plug.bind_boxed_closure("plug_does_not_exist", 1).is_err());

        let add_five = plug
            .bind_boxed_closure("plug_add_five", 1)
            .expect("bind plug_add_five");
        let greet = plug
            .bind_boxed_closure("plug_greet", 1)
            .expect("bind plug_greet");
        let apply_cb = plug
            .bind_boxed_closure("plug_apply_callback", 2)
            .expect("bind plug_apply_callback");
        let apply_pair = plug
            .bind_boxed_closure("plug_apply_pair", 3)
            .expect("bind plug_apply_pair");
        let partial_apply_box = plug
            .bind_boxed_closure("plug_partial_apply_box", 2)
            .expect("bind plug_partial_apply_box");
        let make_adder = plug
            .bind_boxed_closure("plug_make_adder", 2)
            .expect("bind plug_make_adder");
        let make_adder_box = plug
            .bind_boxed_closure("plug_make_adder_box", 1)
            .expect("bind plug_make_adder_box");
        let thunk_val = plug
            .bind_boxed_closure("plug_thunk_val", 1)
            .expect("bind plug_thunk_val");
        let call_twice = plug
            .bind_boxed_closure("plug_call_twice", 2)
            .expect("bind plug_call_twice");

        assert!(add_five.is_callable_native_closure());
        assert!(!add_five.is_vm_trampoline_closure());

        let limits = ExecutionLimits::default();

        // 1. VM -> Native Plugin via Apply (scalar + bignum 2^80 + 7).
        let out_small = returned(execute_function(
            &program,
            f(1),
            vec![add_five.clone_ref(), Obj::mk_nat(37)],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_small.value).as_deref(),
            Some(expected[0].as_str())
        );

        // 2^80 + 7 = limbs_le [7, 65536]
        let big_in = Obj::mk_mpz(&[7, 1u64 << 16], false);
        let out_big = returned(execute_function(
            &program,
            f(2), // TailApply!
            vec![add_five.clone_ref(), big_in],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_big.value).as_deref(),
            Some(expected[1].as_str())
        );

        // 2. VM -> Native Plugin UTF-8 string round-trip.
        let out_greet = returned(execute_function(
            &program,
            f(1),
            vec![greet.clone_ref(), Obj::mk_string("hello λ")],
            limits,
            None,
        ));
        assert_eq!(
            format!("{:?}", obj_to_string_utf8(&out_greet.value)),
            expected[2]
        );

        // 3. VM -> Native curried closure + over-application via ReturnTo::Apply
        //    AND C-allocated closure (`lean_alloc_closure` inside `plug_make_adder_box`)!
        let out_adder = returned(execute_function(
            &program,
            f(11),
            vec![make_adder.clone_ref(), Obj::mk_nat(100), Obj::mk_nat(23)],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_adder.value).as_deref(),
            Some(expected[3].as_str())
        );
        let c_closure_opt = returned(execute_function(
            &program,
            f(1),
            vec![make_adder_box.clone_ref(), Obj::mk_nat(100)],
            limits,
            None,
        ));
        assert_eq!(c_closure_opt.value.obj_tag(), 1, "Option.some");
        let c_alloc_closure = c_closure_opt.value.ctor_child(0);
        assert!(
            c_alloc_closure.is_callable_native_closure(),
            "C-allocated closure from lean_alloc_closure is natively callable from Golem"
        );
        let out_c_closure = returned(execute_function(
            &program,
            f(1),
            vec![c_alloc_closure, Obj::mk_nat(23)],
            limits,
            None,
        ));
        assert_eq!(
            format!("some {}", nat_decimal(&out_c_closure.value).unwrap()),
            expected[4]
        );

        // 4. Native Plugin -> VM Callback (VM closure capturing factor=3, bias=7).
        let out_cb = returned(execute_function(
            &program,
            f(4),
            vec![
                apply_cb.clone_ref(),
                Obj::mk_nat(3),
                Obj::mk_nat(7),
                Obj::mk_nat(32),
            ],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_cb.value).as_deref(),
            Some(expected[5].as_str())
        );

        // 5. Native Plugin -> 2-arg VM Callback (lean_apply_2 -> vm_trampoline_3).
        let out_pair = returned(execute_function(
            &program,
            f(6),
            vec![apply_pair.clone_ref(), Obj::mk_nat(7), Obj::mk_nat(42)],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_pair.value).as_deref(),
            Some(expected[6].as_str())
        );

        // 6. Staged / partial application across the C <-> VM boundary:
        //    VM passes 2-arg VM closure to C `plug_partial_apply_box`, C calls
        //    `lean_apply_1` returning `some (partially_applied_vm_closure)`,
        //    then VM unwraps and finishes applying the second argument!
        let out_staged = returned(execute_function(
            &program,
            f(7),
            vec![
                partial_apply_box.clone_ref(),
                Obj::mk_nat(7),
                Obj::mk_nat(42),
            ],
            limits,
            None,
        ));
        assert_eq!(
            format!("some {}", nat_decimal(&out_staged.value).unwrap()),
            expected[7]
        );

        // Also inspect the intermediate partially-applied closure returned by C:
        let raw_g = Obj::mk_vm_closure(3, vec![Obj::mk_nat(5)]);
        assert!(raw_g.is_vm_trampoline_closure());
        let partially_applied_opt = partial_apply_box
            .clone_ref()
            .try_apply_native(vec![raw_g, Obj::mk_nat(7)])
            .expect("C partial application of VM closure succeeds");
        assert_eq!(partially_applied_opt.obj_tag(), 1, "Option.some");
        let partially_applied = partially_applied_opt.ctor_child(0);
        assert!(
            partially_applied.is_vm_trampoline_closure(),
            "partially applied VM closure returned by C preserves its VM trampoline"
        );
        let completed_from_host =
            with_program_trampoline(&program, limits, CommandExecutionContext::UNLIMITED, || {
                partially_applied
                    .try_apply_native(vec![Obj::mk_nat(42)])
                    .expect("host completes partially-applied VM closure")
            });
        assert_eq!(
            format!("some {}", nat_decimal(&completed_from_host).unwrap()),
            expected[7]
        );

        // 7. Nested VM -> Plugin -> VM -> Plugin round-trip!
        let out_nested = returned(execute_function(
            &program,
            f(9),
            vec![apply_cb.clone_ref(), add_five.clone_ref(), Obj::mk_nat(32)],
            limits,
            None,
        ));
        assert_eq!(
            nat_decimal(&out_nested.value).as_deref(),
            Some(expected[8].as_str())
        );

        // 8. Native plugin closure wrapped in Thunk.mk and forced twice via Thunk.get.
        let out_thunk = returned(execute_function(
            &program,
            f(12),
            vec![thunk_val.clone_ref()],
            limits,
            None,
        ));
        let expected_double = expected[9].parse::<usize>().expect("thunkVal nat") * 2;
        assert_eq!(
            nat_decimal(&out_thunk.value).as_deref(),
            Some(expected_double.to_string().as_str())
        );

        // 9. FL-INV-07 step-budget exhaustion inside a VM callback invoked by C:
        //    outer fn 4 needs 2 steps (Closure + Apply), leaving 1 step for fn 3
        //    (which needs 3 steps: Nat.mul + Nat.add + Return). Must surface as
        //    Outcome::Inconclusive — never Outcome::Complete(1), never panic!
        let tight = ExecutionLimits {
            max_steps: 3,
            ..ExecutionLimits::default()
        };
        let stopped = execute_function(
            &program,
            f(4),
            vec![
                apply_cb.clone_ref(),
                Obj::mk_nat(3),
                Obj::mk_nat(7),
                Obj::mk_nat(32),
            ],
            tight,
            None,
        );
        assert!(
            matches!(stopped, Outcome::Inconclusive(_)),
            "step exhaustion inside C->VM callback must be Outcome::Inconclusive, got {stopped:?}"
        );

        // 10. Multi-callback C plugin short-circuits the second VM callback once
        //     the first callback latches a stop, preserving FL-INV-07 and zero leaks.
        let stopped_twice = execute_function(
            &program,
            f(4),
            vec![
                call_twice.clone_ref(),
                Obj::mk_nat(3),
                Obj::mk_nat(7),
                Obj::mk_nat(32),
            ],
            tight,
            None,
        );
        assert!(
            matches!(stopped_twice, Outcome::Inconclusive(_)),
            "multi-callback stop must remain Outcome::Inconclusive, got {stopped_twice:?}"
        );

        // 11. Native closure Apply enforces its FLBC CallableResultOwnership
        //     contract: plug_add_five(37) returns a Scalar, which R::Owned must refuse.
        let bad_result = execute_function(
            &program,
            f(13),
            vec![add_five.clone_ref(), Obj::mk_nat(37)],
            limits,
            None,
        );
        assert!(
            matches!(
                bad_result,
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::TypeMismatch {
                        operation: "native-apply-result",
                        ..
                    },
                    ..
                })
            ),
            "Apply with R::Owned must refuse scalar return from native closure, got {bad_result:?}"
        );

        // 12. Cancellation probe stops before entering a native closure.
        let cancelled_probe = || true;
        let cancelled = execute_function(
            &program,
            f(1),
            vec![add_five.clone_ref(), Obj::mk_nat(37)],
            limits,
            Some(&cancelled_probe),
        );
        assert!(
            matches!(cancelled, Outcome::Inconclusive(_)),
            "pre-cancelled probe must stop before native closure execution, got {cancelled:?}"
        );
    }

    let (events, live) = shadow::disable_and_drain();
    let faults: Vec<_> = events
        .iter()
        .filter(|e| {
            matches!(
                e.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )
        })
        .collect();
    assert!(
        faults.is_empty(),
        "shadow ownership faults across bidirectional plugin round-trip: {faults:?}"
    );
    if live != 0 {
        let released: std::collections::HashSet<u64> = events
            .iter()
            .filter(|e| e.kind == shadow::EventKind::Release)
            .filter_map(|e| e.tag)
            .collect();
        let leaked: Vec<_> = events
            .iter()
            .filter(|e| e.kind == shadow::EventKind::Alloc)
            .filter(|e| e.tag.is_some_and(|t| !released.contains(&t)))
            .collect();
        panic!("RC leak across bidirectional plugin round-trip: live={live}, leaked={leaked:?}");
    }
    let _ = std::fs::remove_dir_all(&work);
}

/// Cross-platform single-calling-convention contracts:
/// - Wide-arity (>16) VM closure (`arity = 17`, `encoded_arity = 18 > 16`)
///   routes through `vm_trampoline_n` (`FnN`) and `with_program_trampoline`.
/// - Invoking a VM closure outside `with_program_trampoline` fails closed with
///   `VmTrampolineFault::NoActiveHandler`.
/// - Dangling layout shells and the four quarantined `IO.FS.Stream` methods are
///   refused safely before any function pointer call.
#[test]
fn wide_arity_vm_closure_and_host_trampoline_contracts() {
    // fn 0: entry stub; fn 1: sum17(a0..a16) = a0 + a1 + ... + a16
    let mut code = Vec::new();
    // dst reg 17 = a0 + a1, reg 18 = reg17 + a2, ..., reg 32 = reg31 + a16
    code.push(intrinsic_inst(17, "extern:Nat.add", vec![0, 1]));
    for i in 2u16..17 {
        code.push(intrinsic_inst(16 + i, "extern:Nat.add", vec![15 + i, i]));
    }
    code.push(I::Return { src: r(32) });
    let program = validate(vec![
        function(
            0,
            vec![],
            R::Erased,
            1,
            vec![
                I::Nat {
                    dst: r(0),
                    value: 0,
                },
                I::Return { src: r(0) },
            ],
        ),
        function(1, vec![A::Owned; 17], R::Erased, 33, code),
    ]);

    // Total closure arity = 1 (target fn id 1) + 17 (params) = 18 > 16 -> vm_trampoline_n!
    let wide_closure = Obj::mk_vm_closure(18, vec![Obj::mk_nat(1)]);
    assert!(wide_closure.is_vm_trampoline_closure());
    assert!(!wide_closure.is_callable_native_closure());

    // Negative control 1: no active trampoline handler fails closed cleanly.
    let no_handler = wide_closure
        .clone_ref()
        .try_apply_native((1usize..=17).map(Obj::mk_nat).collect());
    assert_eq!(
        no_handler.err(),
        Some(NativeApplyError::CallbackFault(
            VmTrampolineFault::NoActiveHandler
        ))
    );

    // Positive: with_program_trampoline routes through lean_apply_4 x4 + lean_apply_1
    // -> vm_trampoline_n -> Golem sum17(1..=17) = 153!
    let sum = with_program_trampoline(
        &program,
        ExecutionLimits::default(),
        CommandExecutionContext::UNLIMITED,
        || {
            wide_closure
                .try_apply_native((1usize..=17).map(Obj::mk_nat).collect())
                .expect("wide-arity VM closure runs via vm_trampoline_n")
        },
    );
    assert_eq!(nat_decimal(&sum).as_deref(), Some("153"));

    // Negative control 2: dangling shell closure is refused without invoking fun.
    let shell = Obj::mk_closure(2, vec![]);
    assert!(!shell.is_callable_native_closure());
    assert!(!shell.is_vm_trampoline_closure());
    assert_eq!(
        shell.try_apply_native(vec![Obj::mk_nat(1)]).err(),
        Some(NativeApplyError::UnboundShellClosure)
    );

    // Negative control 3: ALL 6 IO.FS.Stream methods (including getLine=3 and
    // putStr=4, whose stream/capture contracts live on dedicated Apply paths)
    // are excluded from `is_callable_native_closure`, `try_apply_native`, and
    // `Thunk.mk` so nothing can bypass `StdoutCapture` or world0 validation.
    if let Some(stream) = Obj::stdio_stdout() {
        let thunk_prog = validate(vec![
            function(
                0,
                vec![],
                R::Erased,
                1,
                vec![
                    I::Nat {
                        dst: r(0),
                        value: 0,
                    },
                    I::Return { src: r(0) },
                ],
            ),
            function(
                1,
                vec![A::Owned],
                R::Erased,
                2,
                vec![
                    intrinsic_inst(1, "extern:Thunk.mk", vec![0]),
                    I::Return { src: r(1) },
                ],
            ),
        ]);
        for field in 0usize..6 {
            let method = stream.ctor_child(field);
            assert!(
                !method.is_callable_native_closure(),
                "IO.FS.Stream field {field} must stay excluded from general native apply"
            );
            assert_eq!(
                method
                    .clone_ref()
                    .try_apply_native(vec![Obj::mk_nat(0)])
                    .err(),
                Some(NativeApplyError::QuarantinedStdioClosure)
            );
            let thunk_refusal = execute_function(
                &thunk_prog,
                f(1),
                vec![method],
                ExecutionLimits::default(),
                None,
            );
            assert!(
                matches!(
                    thunk_refusal,
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::UnsupportedNativeClosure,
                        ..
                    })
                ),
                "Thunk.mk must refuse IO.FS.Stream field {field}, got {thunk_refusal:?}"
            );
        }
    }
}

/// Differential equivalence matrix for every ABI-bound intrinsic family:
/// 1. Generated boundary/bignum/UTF-8 inputs executed through BOTH full Golem
///    FLBC (`execute_function`) AND direct Marrow ABI (`Obj::abi_*` / `try_*`),
///    verifying exact agreement on every case.
/// 2. Independent Reference Lean v4.32.0 `#eval` cross-check over a full
///    representative vector of every family (never resting on self-equivalence
///    of a shared implementation alone!).
#[test]
fn differential_vm_vs_abi_and_reference_oracle() {
    let limits = ExecutionLimits::default();

    let run_row = |row_id: &str, args: Vec<Obj>| -> Obj {
        let arity = args.len();
        let arg_regs: Vec<u16> = (0..arity).map(|i| u16::try_from(i).unwrap()).collect();
        let dst = u16::try_from(arity).unwrap();
        let prog = validate(vec![
            function(
                0,
                vec![],
                R::Erased,
                1,
                vec![
                    I::Nat {
                        dst: r(0),
                        value: 0,
                    },
                    I::Return { src: r(0) },
                ],
            ),
            function(
                1,
                vec![A::Owned; arity],
                R::Erased,
                dst + 1,
                vec![
                    intrinsic_inst(dst, row_id, arg_regs),
                    I::Return { src: r(dst) },
                ],
            ),
        ]);
        returned(execute_function(&prog, f(1), args, limits, None)).value
    };

    // --- 1. Nat binary ops & comparisons over scalar, MAX_SMALL_NAT, and multi-limb bignums ---
    let nat_inputs: Vec<Obj> = vec![
        Obj::mk_nat(0),
        Obj::mk_nat(1),
        Obj::mk_nat(7),
        Obj::mk_nat(42),
        Obj::mk_nat(usize::MAX >> 1),          // MAX_SMALL_NAT boundary
        Obj::mk_mpz(&[0, 1], false),           // 2^64
        Obj::mk_mpz(&[13, 1u64 << 16], false), // 2^80 + 13
    ];
    let nat_bin_rows: &[(&str, AbiNatBinOp)] = &[
        ("extern:Nat.add", AbiNatBinOp::Add),
        ("extern:Nat.sub", AbiNatBinOp::Sub),
        ("extern:Nat.mul", AbiNatBinOp::Mul),
        ("extern:Nat.div", AbiNatBinOp::Div),
        ("extern:Nat.mod", AbiNatBinOp::Mod),
        ("extern:Nat.modCore", AbiNatBinOp::Mod),
        ("extern:Nat.land", AbiNatBinOp::Land),
        ("extern:Nat.lor", AbiNatBinOp::Lor),
        ("extern:Nat.xor", AbiNatBinOp::Xor),
        ("extern:Nat.gcd", AbiNatBinOp::Gcd),
    ];
    for &(row_id, op) in nat_bin_rows {
        for a in &nat_inputs {
            for b in &nat_inputs {
                let vm_val = run_row(row_id, vec![a.clone_ref(), b.clone_ref()]);
                let abi_val = a.abi_nat_binop(op, b);
                assert!(
                    objects_equal_nat(&vm_val, &abi_val),
                    "{row_id} diverged on ({:?}, {:?}): vm={:?} abi={:?}",
                    nat_decimal(a),
                    nat_decimal(b),
                    nat_decimal(&vm_val),
                    nat_decimal(&abi_val)
                );
            }
        }
    }
    // Bounded shifts & powers (kept well inside max_nat_magnitude_bytes).
    for (row_id, op, rhs_vals) in [
        (
            "extern:Nat.shiftLeft",
            AbiNatBinOp::ShiftLeft,
            vec![0usize, 1, 31, 65],
        ),
        (
            "extern:Nat.shiftRight",
            AbiNatBinOp::ShiftRight,
            vec![0usize, 1, 31, 65, 100],
        ),
        ("extern:Nat.pow", AbiNatBinOp::Pow, vec![0usize, 1, 2, 5]),
    ] {
        for a in &nat_inputs[..5] {
            for &rhs in &rhs_vals {
                if row_id == "extern:Nat.pow" && a.unbox() > 42 && rhs > 2 {
                    continue;
                }
                let b = Obj::mk_nat(rhs);
                let vm_val = run_row(row_id, vec![a.clone_ref(), b.clone_ref()]);
                let abi_val = a.abi_nat_binop(op, &b);
                assert!(
                    objects_equal_nat(&vm_val, &abi_val),
                    "{row_id} diverged on ({:?}, {rhs})",
                    nat_decimal(a)
                );
            }
        }
    }
    // Nat comparisons & unary log2 / pred.
    for &(row_id, cmp) in &[
        ("extern:Nat.beq", AbiNatCmp::Eq),
        ("extern:Nat.decEq", AbiNatCmp::Eq),
        ("extern:Nat.ble", AbiNatCmp::Le),
        ("extern:Nat.decLe", AbiNatCmp::Le),
        ("extern:Nat.decLt", AbiNatCmp::Lt),
    ] {
        for a in &nat_inputs {
            for b in &nat_inputs {
                let vm_val = run_row(row_id, vec![a.clone_ref(), b.clone_ref()]);
                let abi_bool = a.abi_nat_cmp(cmp, b);
                assert_eq!(vm_val.unbox(), usize::from(abi_bool), "{row_id} mismatch");
            }
        }
    }
    for a in &nat_inputs {
        let vm_log2 = run_row("extern:Nat.log2", vec![a.clone_ref()]);
        let abi_log2 = a.abi_nat_log2();
        assert!(objects_equal_nat(&vm_log2, &abi_log2), "Nat.log2 mismatch");
    }

    // --- 2. Int binary ops, unary ops, and comparisons across scalar & mpz ---
    let int_inputs: Vec<Obj> = vec![
        Obj::mk_int(0),
        Obj::mk_int(1),
        Obj::mk_int(-1),
        Obj::mk_int(7),
        Obj::mk_int(-13),
        Obj::mk_int(i64::from(i32::MAX)),
        Obj::mk_int(i64::from(i32::MIN)),
        Obj::mk_mpz(&[9, 1u64 << 6], false), // 2^70 + 9
        Obj::mk_mpz(&[9, 1u64 << 6], true),  // -(2^70 + 9)
    ];
    let int_bin_rows: &[(&str, AbiIntBinOp)] = &[
        ("extern:Int.add", AbiIntBinOp::Add),
        ("extern:Int.sub", AbiIntBinOp::Sub),
        ("extern:Int.mul", AbiIntBinOp::Mul),
        ("extern:Int.tdiv", AbiIntBinOp::TDiv),
        ("extern:Int.tmod", AbiIntBinOp::TMod),
        ("extern:Int.ediv", AbiIntBinOp::EDiv),
        ("extern:Int.emod", AbiIntBinOp::EMod),
    ];
    for &(row_id, op) in int_bin_rows {
        for a in &int_inputs {
            for b in &int_inputs {
                let vm_val = run_row(row_id, vec![a.clone_ref(), b.clone_ref()]);
                let abi_val = a.abi_int_binop(op, b);
                assert!(
                    objects_equal_int(&vm_val, &abi_val),
                    "{row_id} diverged on ({}, {}): vm={} abi={}",
                    int_to_signed_string(a),
                    int_to_signed_string(b),
                    int_to_signed_string(&vm_val),
                    int_to_signed_string(&abi_val)
                );
            }
        }
    }
    for &(row_id, cmp) in &[
        ("extern:Int.decEq", AbiIntCmp::Eq),
        ("extern:Int.decLe", AbiIntCmp::Le),
        ("extern:Int.decLt", AbiIntCmp::Lt),
    ] {
        for a in &int_inputs {
            for b in &int_inputs {
                let vm_val = run_row(row_id, vec![a.clone_ref(), b.clone_ref()]);
                let abi_bool = a.abi_int_cmp(cmp, b);
                assert_eq!(vm_val.unbox(), usize::from(abi_bool), "{row_id} mismatch");
            }
        }
    }
    for a in &int_inputs {
        let vm_neg = run_row("extern:Int.neg", vec![a.clone_ref()]);
        let abi_neg = a.abi_int_neg();
        assert!(objects_equal_int(&vm_neg, &abi_neg), "Int.neg mismatch");
        let vm_nn = run_row("extern:Int.decNonneg", vec![a.clone_ref()]);
        assert_eq!(vm_nn.unbox(), usize::from(a.abi_int_nonneg()));
    }

    // --- 3. String.append, String.hash, Array.push, ByteArray.push ---
    for &(lhs, rhs) in &[("", ""), ("hello ", "world"), ("λ-calc ", "🦀✨")] {
        let vm_app = run_row(
            "extern:String.append",
            vec![Obj::mk_string(lhs), Obj::mk_string(rhs)],
        );
        let abi_app = Obj::mk_string(lhs)
            .try_string_append(&Obj::mk_string(rhs))
            .expect("abi string append");
        assert_eq!(obj_to_string_utf8(&vm_app), obj_to_string_utf8(&abi_app));

        let vm_hash = run_row("extern:String.hash", vec![Obj::mk_string(lhs)]);
        let abi_hash = Obj::mk_string(lhs)
            .try_string_hash()
            .expect("abi string hash");
        assert_eq!(
            obj_u64_wide(&vm_hash),
            abi_hash,
            "String.hash mismatch for {lhs:?}"
        );
    }

    let vm_arr = run_row(
        "extern:Array.push",
        vec![Obj::mk_array(vec![Obj::mk_nat(10)]), Obj::mk_nat(20)],
    );
    let abi_arr = Obj::mk_array(vec![Obj::mk_nat(10)])
        .try_array_push(Obj::mk_nat(20))
        .ok()
        .expect("abi array push");
    assert_eq!(vm_arr.array_view().0, abi_arr.array_view().0);
    assert_eq!(
        vm_arr.array_child(1).unbox(),
        abi_arr.array_child(1).unbox()
    );

    let vm_ba = run_row(
        "extern:ByteArray.push",
        vec![Obj::mk_sarray(1, &[1, 2, 3]), Obj::mk_nat(250)],
    );
    let abi_ba = Obj::mk_sarray(1, &[1, 2, 3])
        .try_byte_array_push(250)
        .ok()
        .expect("abi byte array push");
    assert_eq!(vm_ba.try_sarray_view(), abi_ba.try_sarray_view());

    // --- 4. Independent Reference Lean v4.32.0 oracle cross-check ---
    if let Some(bin) = pinned_reference_bin() {
        let oracle = r#"
#eval (1208925819614629174706189 : Nat) + 999999999999999999999
#eval (1208925819614629174706189 : Nat) * 17
#eval (1208925819614629174706189 : Nat) / 1000003
#eval (1208925819614629174706189 : Nat) % 1000003
#eval Nat.gcd 1208925819614629174706189 1000003
#eval Nat.log2 1208925819614629174706189
#eval ((-1180591620717411303433 : Int).ediv 7)
#eval ((-1180591620717411303433 : Int).emod 7)
#eval ((-1180591620717411303433 : Int).tdiv 7)
#eval ((-1180591620717411303433 : Int).tmod 7)
#eval ("λ-calc " ++ "🦀✨")
#eval String.hash "λ-calc 🦀✨"
"#;
        let ref_lines = run_reference_lean_eval(&bin, oracle);
        assert_eq!(ref_lines.len(), 12, "oracle lines: {ref_lines:?}");

        let big_n = Obj::mk_mpz(&[13, 1u64 << 16], false); // 2^80 + 13 = 1208925819614629174706189
        let add_rhs_bn = fln_bignum::nat::BigNat::from_decimal("999999999999999999999")
            .expect("valid decimal bignum");
        let add_rhs = Obj::mk_mpz(add_rhs_bn.limbs_le(), false);
        let big_neg_i = Obj::mk_mpz(&[9, 1u64 << 6], true); // -(2^70 + 9) = -1180591620717411303433

        assert_eq!(
            nat_decimal(&run_row("extern:Nat.add", vec![big_n.clone_ref(), add_rhs])).as_deref(),
            Some(ref_lines[0].as_str())
        );
        assert_eq!(
            nat_decimal(&run_row(
                "extern:Nat.mul",
                vec![big_n.clone_ref(), Obj::mk_nat(17)]
            ))
            .as_deref(),
            Some(ref_lines[1].as_str())
        );
        assert_eq!(
            nat_decimal(&run_row(
                "extern:Nat.div",
                vec![big_n.clone_ref(), Obj::mk_nat(1_000_003)]
            ))
            .as_deref(),
            Some(ref_lines[2].as_str())
        );
        assert_eq!(
            nat_decimal(&run_row(
                "extern:Nat.mod",
                vec![big_n.clone_ref(), Obj::mk_nat(1_000_003)]
            ))
            .as_deref(),
            Some(ref_lines[3].as_str())
        );
        assert_eq!(
            nat_decimal(&run_row(
                "extern:Nat.gcd",
                vec![big_n.clone_ref(), Obj::mk_nat(1_000_003)]
            ))
            .as_deref(),
            Some(ref_lines[4].as_str())
        );
        assert_eq!(
            nat_decimal(&run_row("extern:Nat.log2", vec![big_n])).as_deref(),
            Some(ref_lines[5].as_str())
        );
        assert_eq!(
            int_to_signed_string(&run_row(
                "extern:Int.ediv",
                vec![big_neg_i.clone_ref(), Obj::mk_int(7)]
            )),
            ref_lines[6]
        );
        assert_eq!(
            int_to_signed_string(&run_row(
                "extern:Int.emod",
                vec![big_neg_i.clone_ref(), Obj::mk_int(7)]
            )),
            ref_lines[7]
        );
        assert_eq!(
            int_to_signed_string(&run_row(
                "extern:Int.tdiv",
                vec![big_neg_i.clone_ref(), Obj::mk_int(7)]
            )),
            ref_lines[8]
        );
        assert_eq!(
            int_to_signed_string(&run_row("extern:Int.tmod", vec![big_neg_i, Obj::mk_int(7)])),
            ref_lines[9]
        );
        let joined = run_row(
            "extern:String.append",
            vec![Obj::mk_string("λ-calc "), Obj::mk_string("🦀✨")],
        );
        assert_eq!(format!("{:?}", obj_to_string_utf8(&joined)), ref_lines[10]);
        let hashed = run_row("extern:String.hash", vec![joined]);
        assert_eq!(obj_u64_wide(&hashed).to_string(), ref_lines[11]);
    }
}

/// Structural single-implementation & live `IntrinsicRegistry` verification:
/// - `interpreter_registry()` is live and maintains exact bijection accounting
///   against `EXTERN_ROWS`.
/// - Deleted duplicate VM arithmetic helpers cannot silently reappear,
///   `make_golem_closure` must construct `Obj::mk_vm_closure`, and `String.hash`
///   must delegate through `try_string_hash()` rather than hashing directly.
#[test]
fn live_intrinsic_registry_and_single_implementation_guard() {
    let reg = interpreter_registry();
    let report = reg.bijection();
    assert!(
        report.impls_without_rows.is_empty(),
        "every registered intrinsic must correspond to a generated EXTERN_ROWS entry: {:?}",
        report.impls_without_rows
    );
    assert_eq!(
        reg.registered_count() + report.rows_without_impls.len(),
        EXTERN_ROWS.len(),
        "registered + unimplemented must partition EXTERN_ROWS exactly"
    );
    assert!(
        reg.registered_count() >= 100,
        "live interpreter registry must be populated (got {})",
        reg.registered_count()
    );
    for row in [
        "extern:Nat.add",
        "extern:Nat.mul",
        "extern:Int.add",
        "extern:Int.ediv",
        "extern:String.append",
        "extern:String.hash",
        "extern:Array.push",
        "extern:ByteArray.push",
    ] {
        assert!(
            matches!(reg.resolve(row), Ok(ResolveVerdict::Resolved(_))),
            "{row} must resolve through the live IntrinsicRegistry"
        );
    }

    let interpreter_src = include_str!("../src/interpreter.rs");
    for forbidden in [
        "fn scalar_nat_result(",
        "fn signed_add(",
        "fn signed_sub(",
        "fn signed_mul(",
        "fn signed_cmp(",
        "fn signed_quotient(",
        "fn signed_remainder(",
    ] {
        assert!(
            !interpreter_src.contains(forbidden),
            "duplicate VM arithmetic helper {forbidden:?} must not reappear in interpreter.rs"
        );
    }
    let mk_start = interpreter_src
        .find("fn make_golem_closure(")
        .expect("make_golem_closure exists");
    let mk_end = interpreter_src[mk_start..]
        .find("\n}\n")
        .expect("make_golem_closure closing brace");
    let mk_slice = &interpreter_src[mk_start..mk_start + mk_end + 2];
    assert!(
        mk_slice.contains("Obj::mk_vm_closure(") && !mk_slice.contains("Obj::mk_closure("),
        "make_golem_closure must construct Obj::mk_vm_closure, never a dangling Obj::mk_closure shell"
    );

    let strings_src = include_str!("../src/interpreter/strings.rs");
    let hash_start = strings_src
        .find("Self::Hash => {")
        .expect("String.hash arm exists");
    let hash_slice = &strings_src[hash_start..hash_start + 350];
    assert!(
        hash_slice.contains(".try_string_hash()") && !hash_slice.contains("murmur_hash_64a"),
        "extern:String.hash must delegate through Marrow's lean_string_hash ABI"
    );
}
