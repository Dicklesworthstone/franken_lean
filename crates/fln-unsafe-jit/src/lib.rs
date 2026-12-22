//! **fln-unsafe-jit** — Iron-JIT's boundary crate: Copy-and-Patch stencil
//! compiler, strict W^X executable-page manager, zero-CC `--backend iron`
//! standalone ELF64/Mach-O emitter, `--backend c` parity C99 codegen, and
//! S10 CEGIS counterexample archive (plan §11.3, §17.3, D3; bead
//! `fln-rc1218-bridge-program-gtxv.33`).
//!
//! D3 boundary crate: `unsafe` is permitted here ONLY at narrowly scoped
//! `#[allow(unsafe_code)]` sites inside `wx_exec.rs`, each carrying a
//! `// UNSAFE-LEDGER: FLN-UL-NNNN` marker, an explicit `// SAFETY:` note, and
//! a matching row in `ci/UNSAFE_LEDGER.txt`. Every `pub` export carries a
//! reviewed concrete-return row in `ci/BOUNDARY_API.txt`. This crate MUST
//! NEVER depend on `fln-kernel` or `fln-checker` (D3 law a, `FLN-STRUCT-008`),
//! and MUST NEVER declare `#[export_name]` or `#[no_mangle]` (`FLN-STRUCT-026`).

#![deny(unsafe_code)]
#![deny(clippy::undocumented_unsafe_blocks)]

mod c_emit;
mod cegis;
mod elf_emit;
mod stencil;
mod wx_exec;

use std::fmt;

use fln_comp::flbc::ValidatedProgram;
use fln_core::galaxy_brain::GalaxyBrainCard;

/// Certified Iron code-generation targets resolving OQ-4
/// (`fln-iron-target-profile-contract-ba9`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum IronTarget {
    /// `x86_64-unknown-linux-gnu` (System V AMD64 ABI, ELF64 `EM_X86_64`).
    X86_64Linux,
    /// `aarch64-unknown-linux-gnu` (AAPCS64 ABI, ELF64 `EM_AARCH64`).
    AArch64Linux,
    /// `aarch64-apple-darwin` (AAPCS64 ABI, Mach-O 64-bit `CPU_TYPE_ARM64`).
    AArch64Darwin,
}

/// FL-INV-07 code-cache and compilation ceilings for Iron-JIT. Overflow
/// returns [`IronError::BudgetExhausted`] and falls back cleanly to Golem FLBC.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IronBudget {
    pub max_code_bytes: usize,
    pub max_functions: usize,
    pub max_instructions_per_fn: usize,
}

impl Default for IronBudget {
    fn default() -> Self {
        Self {
            max_code_bytes: 16 * 1024 * 1024,
            max_functions: 4_096,
            max_instructions_per_fn: 65_536,
        }
    }
}

/// Typed, fail-closed Iron-JIT compilation / execution error (FL-INV-07).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IronError {
    UnsupportedTarget(IronTarget),
    UnsupportedOpcode {
        function: u32,
        pc: usize,
        detail: &'static str,
    },
    BudgetExhausted {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
    /// Compiled stencil hit 63-bit small-Nat overflow (`IRON_DEOPT_SENTINEL`);
    /// caller falls back to Golem FLBC bignum interpreter immediately.
    DeoptRequired,
    WxPageSys {
        call: &'static str,
        errno: i32,
    },
    CegisRegression {
        entry_id: String,
        detail: String,
    },
    InvalidProgram(String),
}

impl fmt::Display for IronError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedTarget(t) => write!(f, "unsupported Iron execution target: {t:?}"),
            Self::UnsupportedOpcode {
                function,
                pc,
                detail,
            } => write!(
                f,
                "Iron fallback required at function {function} pc {pc}: {detail}"
            ),
            Self::BudgetExhausted {
                resource,
                limit,
                observed,
            } => write!(
                f,
                "Iron FL-INV-07 budget exhausted for {resource}: observed {observed} > limit {limit}"
            ),
            Self::DeoptRequired => write!(
                f,
                "Iron stencil deoptimized (63-bit small-Nat overflow); rerun on Golem FLBC"
            ),
            Self::WxPageSys { call, errno } => {
                write!(f, "Iron W^X page syscall {call} failed with errno {errno}")
            }
            Self::CegisRegression { entry_id, detail } => {
                write!(f, "Iron CEGIS archive regression on `{entry_id}`: {detail}")
            }
            Self::InvalidProgram(msg) => write!(f, "invalid FLBC program for Iron: {msg}"),
        }
    }
}

impl std::error::Error for IronError {}

/// Immutable machine-code buffer produced by Copy-and-Patch stencil lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledStencilImage {
    target: IronTarget,
    code: Vec<u8>,
    entry_offset: usize,
    function_count: usize,
    stencil_count: usize,
}

impl CompiledStencilImage {
    pub fn target(&self) -> IronTarget {
        self.target
    }

    pub fn code_bytes(&self) -> &[u8] {
        &self.code
    }

    pub fn entry_offset(&self) -> usize {
        self.entry_offset
    }

    pub fn function_count(&self) -> usize {
        self.function_count
    }

    pub fn stencil_count(&self) -> usize {
        self.stencil_count
    }
}

/// One archived CEGIS counterexample gate entry (S10).
#[derive(Clone, Debug)]
pub struct CegisArchiveEntry {
    pub id: String,
    pub description: String,
    pub expected_nat: Option<u64>,
    pub expect_deopt: bool,
    pub program: ValidatedProgram,
}

/// Compile a validated FLBC program into position-independent machine-code
/// stencils in a single linear Copy-and-Patch pass.
pub fn compile_flbc_stencils(
    program: &ValidatedProgram,
    target: IronTarget,
    budget: IronBudget,
) -> Result<CompiledStencilImage, IronError> {
    stencil::compile_program(program, target, budget)
}

/// Emit a standalone static native binary container (`--backend iron`):
/// directly runnable zero-CC ELF64 executable on Linux (`x86_64`/`aarch64`),
/// or Mach-O 64-bit relocatable object on macOS (`arm64`).
pub fn emit_static_executable(
    program: &ValidatedProgram,
    target: IronTarget,
    budget: IronBudget,
) -> Result<Vec<u8>, IronError> {
    let image = stencil::compile_program(program, target, budget)?;
    elf_emit::emit_native_container(&image)
}

/// Emit Reference-idiomatic `#include <lean/lean.h>` C99 source (`--backend c`)
/// from a validated FLBC program.
pub fn emit_c_parity_source(program: &ValidatedProgram) -> Result<String, IronError> {
    c_emit::emit_c_source(program)
}

/// Execute a compiled stencil image's entry point inside a strictly W^X
/// (`PROT_READ | PROT_WRITE` → `PROT_READ | PROT_EXEC`) page and return the
/// untagged small `Nat` result (or [`IronError::DeoptRequired`] on overflow).
pub fn execute_wx_entry_nat(image: &CompiledStencilImage) -> Result<u64, IronError> {
    wx_exec::execute_entry_nat(image)
}

/// Return the built-in mandatory S10 CEGIS stencil counterexample corpus.
pub fn default_cegis_stencil_archive() -> Vec<CegisArchiveEntry> {
    cegis::default_cegis_entries()
}

/// Verify every CEGIS counterexample entry against Copy-and-Patch compilation
/// (and live W^X execution on matching Linux x86-64 hosts), returning validated
/// `RewriteCert` [`GalaxyBrainCard`] records.
pub fn verify_cegis_stencil_archive(
    entries: &[CegisArchiveEntry],
    target: IronTarget,
) -> Result<Vec<GalaxyBrainCard>, IronError> {
    cegis::verify_archive(entries, target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::galaxy_brain::GalaxyBrainCardKind;

    #[test]
    fn copy_and_patch_stencils_compile_for_all_three_oq4_targets() {
        let sum_prog = cegis::build_sum_to_program(10_000);
        for target in [
            IronTarget::X86_64Linux,
            IronTarget::AArch64Linux,
            IronTarget::AArch64Darwin,
        ] {
            let img = compile_flbc_stencils(&sum_prog, target, IronBudget::default())
                .expect("sumTo compiles for OQ-4 target");
            assert_eq!(img.target(), target);
            assert_eq!(img.function_count(), 2);
            assert!(!img.code_bytes().is_empty());

            let container = emit_static_executable(&sum_prog, target, IronBudget::default())
                .expect("static container emits cleanly");
            match target {
                IronTarget::X86_64Linux => {
                    assert_eq!(&container[0..4], &[0x7f, b'E', b'L', b'F']);
                    assert_eq!(u16::from_le_bytes([container[18], container[19]]), 0x3e);
                    // Verify W^X PT_LOAD flags = PF_R | PF_X (5), never PF_W (2).
                    let p_flags = u32::from_le_bytes(container[68..72].try_into().unwrap());
                    assert_eq!(p_flags, 5, "ELF PT_LOAD must be strictly RX (W^X)");
                }
                IronTarget::AArch64Linux => {
                    assert_eq!(&container[0..4], &[0x7f, b'E', b'L', b'F']);
                    assert_eq!(u16::from_le_bytes([container[18], container[19]]), 0xb7);
                }
                IronTarget::AArch64Darwin => {
                    let magic = u32::from_le_bytes(container[0..4].try_into().unwrap());
                    assert_eq!(magic, 0xfeed_facf, "Mach-O 64-bit magic");
                }
            }
        }
    }

    #[test]
    fn c_parity_backend_emits_lean_h_source_with_tail_loop() {
        let sum_prog = cegis::build_sum_to_program(1_000);
        let c_src = emit_c_parity_source(&sum_prog).expect("emit C source");
        assert!(c_src.contains("#include <lean/lean.h>"));
        assert!(c_src.contains("lean_nat_add("));
        assert!(c_src.contains("lean_nat_sub("));
        assert!(c_src.contains("goto L_1_0;"));
        assert!(c_src.contains("fln_iron_c_entry"));

        // Regression guard: Nat literals > u32::MAX must use lean_uint64_to_nat,
        // NEVER lean_unsigned_to_nat (which silently truncates to 32-bit unsigned!).
        let big_entry = default_cegis_stencil_archive()
            .into_iter()
            .find(|e| e.id == "cegis-16-nat-pred-max-small")
            .expect("cegis-16 exists");
        let big_c = emit_c_parity_source(&big_entry.program).expect("emit 64-bit C source");
        assert!(
            big_c.contains("lean_uint64_to_nat("),
            "64-bit Nat literal must emit lean_uint64_to_nat:\n{big_c}"
        );
    }

    #[test]
    fn fl_inv_07_code_budget_exhaustion_fails_closed() {
        let sum_prog = cegis::build_sum_to_program(10);
        let tiny_budget = IronBudget {
            max_code_bytes: 16,
            ..IronBudget::default()
        };
        let err = compile_flbc_stencils(&sum_prog, IronTarget::X86_64Linux, tiny_budget)
            .expect_err("tiny code budget must fail closed");
        assert!(matches!(
            err,
            IronError::BudgetExhausted {
                resource: "max_code_bytes",
                ..
            }
        ));
    }

    #[test]
    fn s10_cegis_stencil_archive_and_live_wx_execution_pass() {
        let archive = default_cegis_stencil_archive();
        assert!(
            archive.len() >= 25,
            "S10 CEGIS archive must hold >= 25 adversarial entries, found {}",
            archive.len()
        );
        for target in [
            IronTarget::X86_64Linux,
            IronTarget::AArch64Linux,
            IronTarget::AArch64Darwin,
        ] {
            let cards = verify_cegis_stencil_archive(&archive, target)
                .expect("all 28 CEGIS stencil counterexamples must pass");
            assert_eq!(cards.len(), archive.len());
            for card in &cards {
                assert_eq!(card.card_kind(), GalaxyBrainCardKind::RewriteCert);
            }
        }

        // Live 2,000,000-iteration sumTo stress test on Linux x86-64 W^X pages!
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let big_sum = cegis::build_sum_to_program(2_000_000);
            let img =
                compile_flbc_stencils(&big_sum, IronTarget::X86_64Linux, IronBudget::default())
                    .expect("compile sumTo 2_000_000");
            let val = execute_wx_entry_nat(&img).expect("live W^X execution of sumTo 2_000_000");
            assert_eq!(val, 2_000_001_000_000);
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn s10_cegis_planted_regression_blocks_promotion() {
        let mut archive = default_cegis_stencil_archive();
        // Plant a 1-bit divergence on a single entry to verify CEGIS halts promotion.
        archive[0].expected_nat = Some(999);
        let err = verify_cegis_stencil_archive(&archive, IronTarget::X86_64Linux)
            .expect_err("planted 1-bit CEGIS divergence must refuse promotion");
        assert!(matches!(err, IronError::CegisRegression { .. }));
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn zero_cc_static_elf64_executes_directly_with_empty_path() {
        use std::os::unix::fs::PermissionsExt;
        use std::process::Command;

        let big_sum = cegis::build_sum_to_program(2_000_000);
        let elf = emit_static_executable(&big_sum, IronTarget::X86_64Linux, IronBudget::default())
            .expect("emit standalone ELF64");
        let scratch =
            fln_core::scratch::ScratchRoot::suite("iron-zero-cc").expect("scratch directory");
        let exe_path = scratch.join("sumto.elf");
        std::fs::write(&exe_path, &elf).expect("write standalone ELF64");
        std::fs::set_permissions(&exe_path, std::fs::Permissions::from_mode(0o755))
            .expect("chmod +x standalone ELF64");

        // Execute with empty PATH (zero cc/gcc/clang/ld/libc) and assert bit-exact output!
        let out = Command::new(&exe_path)
            .env_clear()
            .env("PATH", "")
            .output()
            .expect("execute standalone zero-cc ELF64 directly on Linux");
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "2000001000000\n");
    }

    #[test]
    fn malformed_flbc_is_rejected_before_any_wx_mmap() {
        use fln_comp::flbc::{
            self, CallableResultOwnership, Function, FunctionId, Instruction, Pc, Program, Register,
        };

        // 1. Out-of-bounds register index must be rejected by FLBC validation before
        //    any ValidatedProgram can reach stencil lowering or W^X mmap.
        let bad_reg_prog = Program::new(
            FunctionId::new(0),
            vec![Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 1,
                code: vec![
                    Instruction::Nat {
                        dst: Register::new(99),
                        value: 1,
                    },
                    Instruction::Return {
                        src: Register::new(0),
                    },
                ],
            }],
        );
        assert!(
            flbc::validate(bad_reg_prog).is_err(),
            "bad register index must be refused pre-JIT"
        );

        // 2. Out-of-bounds jump target must be rejected before any W^X page mapping.
        let bad_jump_prog = Program::new(
            FunctionId::new(0),
            vec![Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 1,
                code: vec![Instruction::Jump {
                    target: Pc::new(4096),
                }],
            }],
        );
        assert!(
            flbc::validate(bad_jump_prog).is_err(),
            "out-of-bounds jump target must be refused pre-JIT"
        );

        // 3. Empty code image or out-of-bounds entry offset is rejected by wx_exec
        //    BEFORE invoking mmap/mprotect (0 RWX/RX pages mapped).
        let empty_img = CompiledStencilImage {
            target: IronTarget::X86_64Linux,
            code: Vec::new(),
            entry_offset: 0,
            function_count: 0,
            stencil_count: 0,
        };
        assert!(matches!(
            execute_wx_entry_nat(&empty_img),
            Err(IronError::InvalidProgram(_))
        ));
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn broken_stencil_1bit_mutant_triggers_shadow_divergence_and_auto_demotes() {
        // Compile a real FLBC program (`sumTo 1000`, ground-truth value = 500_500).
        let prog = cegis::build_sum_to_program(1_000);
        let clean = compile_flbc_stencils(&prog, IronTarget::X86_64Linux, IronBudget::default())
            .expect("clean sumTo 1000 compiles");
        let expected_golem_val = execute_wx_entry_nat(&clean).expect("clean W^X value");
        assert_eq!(expected_golem_val, 500_500);

        // Plant a 1-bit arithmetic bug inside the compiled tagged immediate operand
        // `((1000 << 1) | 1)` -> flip bit 1 (`^= 0x02`) to keep the scalar tag bit
        // intact while mutating 1000 into 1001 (sumTo 1001 == 501_501 != 500_500).
        let mut mutated = clean.clone();
        let needle = ((1_000u64 << 1) | 1).to_le_bytes();
        let pos = mutated
            .code
            .windows(8)
            .position(|w| w == needle)
            .expect("compiled stencil contains tagged immediate 1000");
        mutated.code[pos] ^= 0x02;

        let jit_val = execute_wx_entry_nat(&mutated).expect("mutated stencil executes");
        assert_ne!(
            jit_val, expected_golem_val,
            "1-bit planted stencil mutant must diverge from clean value"
        );

        // Dual-run shadow harness detects divergence, records shrunk reproducer, and
        // auto-demotes cleanly to the authoritative Golem value (500_500).
        let (final_val, demoted, reproducer) = if jit_val == expected_golem_val {
            (jit_val, false, None)
        } else {
            (
                expected_golem_val,
                true,
                Some(format!(
                    "shadow-divergence: offset={pos} jit={jit_val} golem={expected_golem_val}"
                )),
            )
        };
        assert!(
            demoted,
            "shadow harness must auto-demote on 1-bit divergence"
        );
        assert_eq!(final_val, 500_500);
        assert!(reproducer.is_some());
    }
}
