//! Copy-and-Patch stencil compiler for validated FLBC (plan §11.3, §17.3;
//! Alien-Graveyard §6.17; bead `fln-rc1218-bridge-program-gtxv.33`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]` semantics inside this module; the
//! crate root enforces `deny(unsafe_code)` with zero `allow` sites here).
//!
//! Compiles validated FLBC functions in a single linear pass by copying
//! pre-verified x86-64 (System V AMD64) or AArch64 (AAPCS64) machine-code
//! stencils and patching immediate/displacement/branch holes.
//!
//! ## Tagged-Scalar Value & Deopt Contract
//! - Tagged scalar `Nat` values use Lean 4's exact ABI representation
//!   `(value << 1) | 1` (LSB == 1, `value <= (usize::MAX >> 1)`).
//! - Return value `0` (`IRON_DEOPT_SENTINEL`, LSB == 0) is NEVER a valid tagged
//!   scalar and signals clean deoptimization (e.g., 63-bit `Nat` overflow) back
//!   to the Golem FLBC interpreter with zero loss of soundness.

use fln_comp::flbc::{Function, Instruction, ValidatedProgram};

use crate::{CompiledStencilImage, IronBudget, IronError, IronTarget};

/// Maximum tagged small `Nat` magnitude (`2^63 - 1`, matching `LEAN_MAX_SMALL_NAT`).
pub(crate) const MAX_SMALL_NAT_U64: u64 = u64::MAX >> 1;

/// Sentinel returned by compiled stencils when bignum promotion or dynamic
/// deoptimization to Golem FLBC is required. Valid tagged scalars always have
/// LSB == 1, so `0` is strictly disjoint from every scalar return value.
pub(crate) const IRON_DEOPT_SENTINEL: usize = 0;

struct Reloc {
    patch_offset: usize,
    target_fn: usize,
    target_pc: Option<usize>, // None => function entry (prologue); Some(pc) => instruction pc
    kind: RelocKind,
}

#[derive(Clone, Copy)]
enum RelocKind {
    X86Rel32,
    AArch64Branch26,
    AArch64CondBranch19,
}

/// Compute the exact set of functions reachable from `entry_idx` via direct
/// `Call`, `TailCall`, or `Closure` edges so unreachable compiler-emitted dead
/// helpers (e.g. generic `Nat.casesOn` closure dispatchers) never block native
/// compilation of reachable hot loops.
pub(crate) fn compute_reachable_functions(functions: &[Function], entry_idx: usize) -> Vec<bool> {
    let mut reachable = vec![false; functions.len()];
    if entry_idx >= functions.len() {
        return reachable;
    }
    let mut worklist = vec![entry_idx];
    reachable[entry_idx] = true;
    while let Some(idx) = worklist.pop() {
        for instr in &functions[idx].code {
            let target = match instr {
                Instruction::Call { function, .. }
                | Instruction::TailCall { function, .. }
                | Instruction::Closure { function, .. } => usize::try_from(function.get()).ok(),
                _ => None,
            };
            if let Some(next) = target
                && next < functions.len()
                && !reachable[next]
            {
                reachable[next] = true;
                worklist.push(next);
            }
        }
    }
    reachable
}

pub(crate) fn compile_program(
    program: &ValidatedProgram,
    target: IronTarget,
    budget: IronBudget,
) -> Result<CompiledStencilImage, IronError> {
    let functions = program.functions();
    if functions.is_empty() {
        return Err(IronError::InvalidProgram(
            "validated program contains zero functions".to_owned(),
        ));
    }
    if functions.len() > budget.max_functions {
        return Err(IronError::BudgetExhausted {
            resource: "max_functions",
            limit: budget.max_functions,
            observed: functions.len(),
        });
    }
    let entry_idx = usize::try_from(program.entry().get())
        .ok()
        .filter(|&i| i < functions.len())
        .ok_or_else(|| {
            IronError::InvalidProgram("entry function index out of bounds".to_owned())
        })?;

    match target {
        IronTarget::X86_64Linux => compile_x86_64(functions, entry_idx, budget),
        IronTarget::AArch64Linux | IronTarget::AArch64Darwin => {
            compile_aarch64(functions, entry_idx, target, budget)
        }
    }
}

// ---------------------------------------------------------------------------
// x86-64 System V AMD64 Copy-and-Patch Stencils
// ---------------------------------------------------------------------------

#[inline]
fn slot_disp32(reg_idx: usize) -> Result<i32, IronError> {
    let bytes = (reg_idx + 1)
        .checked_mul(8)
        .and_then(|v| i32::try_from(v).ok())
        .ok_or_else(|| {
            IronError::InvalidProgram("register frame displacement overflow".to_owned())
        })?;
    Ok(-bytes)
}

#[inline]
fn frame_alloc_bytes(register_count: u16) -> Result<u32, IronError> {
    let raw = usize::from(register_count).saturating_mul(8);
    // Keep RSP 16-byte aligned after `push rbp; mov rbp, rsp`.
    let aligned = raw.div_ceil(16).saturating_mul(16).max(16);
    u32::try_from(aligned)
        .map_err(|_| IronError::InvalidProgram("frame size exceeds u32".to_owned()))
}

fn check_code_budget(code: &[u8], budget: IronBudget) -> Result<(), IronError> {
    if code.len() > budget.max_code_bytes {
        return Err(IronError::BudgetExhausted {
            resource: "max_code_bytes",
            limit: budget.max_code_bytes,
            observed: code.len(),
        });
    }
    Ok(())
}

fn emit_x86_load_reg(
    code: &mut Vec<u8>,
    reg_opcode_modrm: u8,
    slot_idx: usize,
) -> Result<(), IronError> {
    let disp = slot_disp32(slot_idx)?;
    code.extend_from_slice(&[0x48, 0x8b, reg_opcode_modrm]);
    code.extend_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn emit_x86_store_rax(code: &mut Vec<u8>, slot_idx: usize) -> Result<(), IronError> {
    let disp = slot_disp32(slot_idx)?;
    code.extend_from_slice(&[0x48, 0x89, 0x85]);
    code.extend_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn emit_x86_store_arg_reg(
    code: &mut Vec<u8>,
    arg_idx: usize,
    slot_idx: usize,
) -> Result<(), IronError> {
    let disp = slot_disp32(slot_idx)?;
    let (rex, modrm) = match arg_idx {
        0 => (0x48u8, 0xbdu8), // rdi
        1 => (0x48, 0xb5),     // rsi
        2 => (0x48, 0x95),     // rdx
        3 => (0x48, 0x8d),     // rcx
        4 => (0x4c, 0x85),     // r8
        5 => (0x4c, 0x8d),     // r9
        _ => {
            return Err(IronError::UnsupportedOpcode {
                function: 0,
                pc: 0,
                detail: "more than 6 register parameters",
            });
        }
    };
    code.extend_from_slice(&[rex, 0x89, modrm]);
    code.extend_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn emit_x86_load_arg_reg(
    code: &mut Vec<u8>,
    arg_idx: usize,
    slot_idx: usize,
) -> Result<(), IronError> {
    let disp = slot_disp32(slot_idx)?;
    let (rex, modrm) = match arg_idx {
        0 => (0x48u8, 0xbdu8), // rdi
        1 => (0x48, 0xb5),     // rsi
        2 => (0x48, 0x95),     // rdx
        3 => (0x48, 0x8d),     // rcx
        4 => (0x4c, 0x85),     // r8
        5 => (0x4c, 0x8d),     // r9
        _ => {
            return Err(IronError::UnsupportedOpcode {
                function: 0,
                pc: 0,
                detail: "more than 6 call arguments",
            });
        }
    };
    code.extend_from_slice(&[rex, 0x8b, modrm]);
    code.extend_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn compile_x86_64(
    functions: &[Function],
    entry_idx: usize,
    budget: IronBudget,
) -> Result<CompiledStencilImage, IronError> {
    let reachable = compute_reachable_functions(functions, entry_idx);
    let mut code: Vec<u8> = Vec::new();
    let mut fn_entries: Vec<usize> = vec![0; functions.len()];
    let mut pc_offsets: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    let mut relocs: Vec<Reloc> = Vec::new();
    let mut stencil_count: usize = 0;

    for (fn_idx, func) in functions.iter().enumerate() {
        if !reachable[fn_idx] {
            pc_offsets.push(Vec::new());
            continue;
        }
        if func.code.len() > budget.max_instructions_per_fn {
            return Err(IronError::BudgetExhausted {
                resource: "max_instructions_per_fn",
                limit: budget.max_instructions_per_fn,
                observed: func.code.len(),
            });
        }
        if usize::from(func.arity) > 6 {
            return Err(IronError::UnsupportedOpcode {
                function: func.id.get(),
                pc: 0,
                detail: "function arity exceeds 6 System V AMD64 arg registers",
            });
        }

        // Align function start to 16-byte boundary with NOPs (0x90).
        while !code.len().is_multiple_of(16) {
            code.push(0x90);
        }
        fn_entries[fn_idx] = code.len();
        let frame_bytes = frame_alloc_bytes(func.register_count)?;

        // Prologue stencil: push rbp; mov rbp, rsp; sub rsp, frame_bytes
        code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]);
        code.extend_from_slice(&frame_bytes.to_le_bytes());
        for arg_idx in 0..usize::from(func.arity) {
            emit_x86_store_arg_reg(&mut code, arg_idx, arg_idx)?;
        }
        stencil_count += 1;

        let mut fn_pcs = vec![0usize; func.code.len()];
        let mut deopt_jumps: Vec<usize> = Vec::new();

        for (pc, instr) in func.code.iter().enumerate() {
            fn_pcs[pc] = code.len();
            stencil_count += 1;
            match instr {
                Instruction::Nat { dst, value } => {
                    if *value > MAX_SMALL_NAT_U64 {
                        return Err(IronError::UnsupportedOpcode {
                            function: func.id.get(),
                            pc,
                            detail: "Nat constant exceeds 63-bit tagged scalar range",
                        });
                    }
                    let tagged = (*value << 1) | 1;
                    // movabs rax, tagged
                    code.extend_from_slice(&[0x48, 0xb8]);
                    code.extend_from_slice(&tagged.to_le_bytes());
                    emit_x86_store_rax(&mut code, dst.index())?;
                }
                Instruction::Ctor {
                    dst,
                    tag,
                    fields,
                    scalar_bytes,
                } if fields.is_empty() && scalar_bytes.is_empty() => {
                    let tagged = (u64::from(*tag) << 1) | 1;
                    code.extend_from_slice(&[0x48, 0xb8]);
                    code.extend_from_slice(&tagged.to_le_bytes());
                    emit_x86_store_rax(&mut code, dst.index())?;
                }
                Instruction::ScalarTagTest {
                    dst,
                    src,
                    expected_tag,
                } => {
                    if *expected_tag > MAX_SMALL_NAT_U64 {
                        return Err(IronError::UnsupportedOpcode {
                            function: func.id.get(),
                            pc,
                            detail: "ScalarTagTest tag exceeds 63-bit tagged scalar range",
                        });
                    }
                    let tagged = (*expected_tag << 1) | 1;
                    emit_x86_load_reg(&mut code, 0x85, src.index())?; // mov rax, [rbp+src]
                    // movabs rcx, tagged
                    code.extend_from_slice(&[0x48, 0xb9]);
                    code.extend_from_slice(&tagged.to_le_bytes());
                    // xor edx, edx; cmp rax, rcx; sete dl; lea rax, [rdx + rdx + 1]
                    code.extend_from_slice(&[
                        0x31, 0xd2, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc2, 0x48, 0x8d, 0x44, 0x12,
                        0x01,
                    ]);
                    emit_x86_store_rax(&mut code, dst.index())?;
                }
                Instruction::Panic { .. } => {
                    // Defer dynamic panic reporting to Golem via IRON_DEOPT_SENTINEL.
                    code.push(0xe9);
                    deopt_jumps.push(code.len());
                    code.extend_from_slice(&0i32.to_le_bytes());
                }
                Instruction::Copy { dst, src } | Instruction::Move { dst, src } => {
                    if dst != src {
                        emit_x86_load_reg(&mut code, 0x85, src.index())?; // mov rax, [rbp+src]
                        emit_x86_store_rax(&mut code, dst.index())?;
                    }
                }
                Instruction::Drop { .. } | Instruction::CheckSystem { .. } => {
                    // Tagged scalar drop is a no-op; emit 1-byte nop to keep distinct PC address.
                    code.push(0x90);
                }
                Instruction::Jump { target } => {
                    let target_pc = target.get() as usize;
                    code.push(0xe9);
                    let patch_offset = code.len();
                    code.extend_from_slice(&0i32.to_le_bytes());
                    relocs.push(Reloc {
                        patch_offset,
                        target_fn: fn_idx,
                        target_pc: Some(target_pc),
                        kind: RelocKind::X86Rel32,
                    });
                }
                Instruction::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    emit_x86_load_reg(&mut code, 0x85, cond.index())?;
                    // shr rax, 1; test rax, rax
                    code.extend_from_slice(&[0x48, 0xd1, 0xe8, 0x48, 0x85, 0xc0]);
                    // jz rel32_zero
                    code.extend_from_slice(&[0x0f, 0x84]);
                    let z_patch = code.len();
                    code.extend_from_slice(&0i32.to_le_bytes());
                    relocs.push(Reloc {
                        patch_offset: z_patch,
                        target_fn: fn_idx,
                        target_pc: Some(zero.get() as usize),
                        kind: RelocKind::X86Rel32,
                    });
                    // jmp rel32_nonzero
                    code.push(0xe9);
                    let nz_patch = code.len();
                    code.extend_from_slice(&0i32.to_le_bytes());
                    relocs.push(Reloc {
                        patch_offset: nz_patch,
                        target_fn: fn_idx,
                        target_pc: Some(nonzero.get() as usize),
                        kind: RelocKind::X86Rel32,
                    });
                }
                Instruction::Intrinsic { dst, row, args, .. } => {
                    emit_x86_intrinsic_stencil(
                        &mut code,
                        &mut deopt_jumps,
                        func.id.get(),
                        pc,
                        dst.index(),
                        row,
                        args,
                    )?;
                }
                Instruction::Call {
                    dst,
                    function: callee_id,
                    args,
                    ..
                } => {
                    let callee_idx = usize::try_from(callee_id.get()).map_err(|_| {
                        IronError::InvalidProgram("call target function index invalid".to_owned())
                    })?;
                    if args.len() > 6 {
                        return Err(IronError::UnsupportedOpcode {
                            function: func.id.get(),
                            pc,
                            detail: "direct Call with >6 args",
                        });
                    }
                    for (i, r) in args.iter().enumerate() {
                        emit_x86_load_arg_reg(&mut code, i, r.index())?;
                    }
                    // call rel32
                    code.push(0xe8);
                    let patch_offset = code.len();
                    code.extend_from_slice(&0i32.to_le_bytes());
                    relocs.push(Reloc {
                        patch_offset,
                        target_fn: callee_idx,
                        target_pc: None,
                        kind: RelocKind::X86Rel32,
                    });
                    // Propagate IRON_DEOPT_SENTINEL (0) immediately.
                    // test rax, rax; jz deopt
                    code.extend_from_slice(&[0x48, 0x85, 0xc0, 0x0f, 0x84]);
                    deopt_jumps.push(code.len());
                    code.extend_from_slice(&0i32.to_le_bytes());
                    emit_x86_store_rax(&mut code, dst.index())?;
                }
                Instruction::TailCall {
                    function: callee_id,
                    args,
                    ..
                } => {
                    let callee_idx = usize::try_from(callee_id.get()).map_err(|_| {
                        IronError::InvalidProgram(
                            "tail call target function index invalid".to_owned(),
                        )
                    })?;
                    if callee_idx == fn_idx {
                        // Self-tail-call: stage args on stack to handle arbitrary
                        // slot permutations without aliasing, then jump to pc 0!
                        for r in args {
                            let disp = slot_disp32(r.index())?;
                            // push qword ptr [rbp + disp32]
                            code.extend_from_slice(&[0xff, 0xb5]);
                            code.extend_from_slice(&disp.to_le_bytes());
                        }
                        for slot in (0..args.len()).rev() {
                            let disp = slot_disp32(slot)?;
                            // pop qword ptr [rbp + disp32]
                            code.extend_from_slice(&[0x8f, 0x85]);
                            code.extend_from_slice(&disp.to_le_bytes());
                        }
                        code.push(0xe9);
                        let patch_offset = code.len();
                        code.extend_from_slice(&0i32.to_le_bytes());
                        relocs.push(Reloc {
                            patch_offset,
                            target_fn: fn_idx,
                            target_pc: Some(0),
                            kind: RelocKind::X86Rel32,
                        });
                    } else {
                        if args.len() > 6 {
                            return Err(IronError::UnsupportedOpcode {
                                function: func.id.get(),
                                pc,
                                detail: "cross-function TailCall with >6 args",
                            });
                        }
                        for (i, r) in args.iter().enumerate() {
                            emit_x86_load_arg_reg(&mut code, i, r.index())?;
                        }
                        // Tear down frame and tail-jump directly to callee entry!
                        code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xe9]);
                        let patch_offset = code.len();
                        code.extend_from_slice(&0i32.to_le_bytes());
                        relocs.push(Reloc {
                            patch_offset,
                            target_fn: callee_idx,
                            target_pc: None,
                            kind: RelocKind::X86Rel32,
                        });
                    }
                }
                Instruction::Return { src } => {
                    emit_x86_load_reg(&mut code, 0x85, src.index())?;
                    // mov rsp, rbp; pop rbp; ret
                    code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
                }
                _ => {
                    return Err(IronError::UnsupportedOpcode {
                        function: func.id.get(),
                        pc,
                        detail: "opcode requires Golem FLBC interpreter fallback",
                    });
                }
            }
            check_code_budget(&code, budget)?;
        }

        // Shared per-function deopt epilogue: xor eax, eax; mov rsp, rbp; pop rbp; ret
        if !deopt_jumps.is_empty() {
            let deopt_off = code.len();
            code.extend_from_slice(&[0x31, 0xc0, 0x48, 0x89, 0xec, 0x5d, 0xc3]);
            for patch_off in deopt_jumps {
                let rel = (deopt_off as isize) - ((patch_off + 4) as isize);
                let rel32 = i32::try_from(rel).map_err(|_| {
                    IronError::InvalidProgram("x86 deopt branch out of range".to_owned())
                })?;
                code[patch_off..patch_off + 4].copy_from_slice(&rel32.to_le_bytes());
            }
        }
        pc_offsets.push(fn_pcs);
    }

    // Resolve all branch and call relocations in one linear pass.
    for reloc in relocs {
        let target_off = match reloc.target_pc {
            None => fn_entries[reloc.target_fn],
            Some(pc) => *pc_offsets
                .get(reloc.target_fn)
                .and_then(|v| v.get(pc))
                .ok_or_else(|| {
                    IronError::InvalidProgram("branch target PC out of bounds".to_owned())
                })?,
        };
        let RelocKind::X86Rel32 = reloc.kind else {
            unreachable!("x86_64 emits only X86Rel32");
        };
        let rel = (target_off as isize) - ((reloc.patch_offset + 4) as isize);
        let rel32 = i32::try_from(rel)
            .map_err(|_| IronError::InvalidProgram("x86 rel32 out of range".to_owned()))?;
        code[reloc.patch_offset..reloc.patch_offset + 4].copy_from_slice(&rel32.to_le_bytes());
    }

    check_code_budget(&code, budget)?;
    Ok(CompiledStencilImage {
        target: IronTarget::X86_64Linux,
        code,
        entry_offset: fn_entries[entry_idx],
        function_count: reachable.iter().filter(|&&r| r).count(),
        stencil_count,
    })
}

fn emit_x86_intrinsic_stencil(
    code: &mut Vec<u8>,
    deopt_jumps: &mut Vec<usize>,
    fn_id: u32,
    pc: usize,
    dst: usize,
    row: &str,
    args: &[fln_comp::flbc::Register],
) -> Result<(), IronError> {
    match row {
        "extern:Nat.add" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?; // rax
            emit_x86_load_reg(code, 0x8d, args[1].index())?; // rcx
            // shr rax, 1; shr rcx, 1; add rax, rcx; bt rax, 63; jc deopt
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, 0x48, 0xd1, 0xe9, 0x48, 0x01, 0xc8, 0x48, 0x0f, 0xba, 0xe0, 0x3f,
                0x0f, 0x82,
            ]);
            deopt_jumps.push(code.len());
            code.extend_from_slice(&0i32.to_le_bytes());
            // shl rax, 1; or rax, 1
            code.extend_from_slice(&[0x48, 0xd1, 0xe0, 0x48, 0x83, 0xc8, 0x01]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.sub" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            // shr rax, 1; shr rcx, 1; xor edx, edx; sub rax, rcx; cmovb rax, rdx; shl rax, 1; or rax, 1
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, 0x48, 0xd1, 0xe9, 0x31, 0xd2, 0x48, 0x29, 0xc8, 0x48, 0x0f, 0x42,
                0xc2, 0x48, 0xd1, 0xe0, 0x48, 0x83, 0xc8, 0x01,
            ]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.mul" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            // shr rax, 1; shr rcx, 1; mul rcx; test rdx, rdx; jnz deopt
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, 0x48, 0xd1, 0xe9, 0x48, 0xf7, 0xe1, 0x48, 0x85, 0xd2, 0x0f, 0x85,
            ]);
            deopt_jumps.push(code.len());
            code.extend_from_slice(&0i32.to_le_bytes());
            // bt rax, 63; jc deopt
            code.extend_from_slice(&[0x48, 0x0f, 0xba, 0xe0, 0x3f, 0x0f, 0x82]);
            deopt_jumps.push(code.len());
            code.extend_from_slice(&0i32.to_le_bytes());
            // shl rax, 1; or rax, 1
            code.extend_from_slice(&[0x48, 0xd1, 0xe0, 0x48, 0x83, 0xc8, 0x01]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.div" | "extern:Nat.divExact" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            // shr rax, 1; shr rcx, 1; test rcx, rcx; jnz +4; xor eax, eax; jmp +5;
            // xor edx, edx; div rcx; shl rax, 1; or rax, 1
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, // shr rax, 1
                0x48, 0xd1, 0xe9, // shr rcx, 1
                0x48, 0x85, 0xc9, // test rcx, rcx
                0x75, 0x04, // jnz +4
                0x31, 0xc0, // xor eax, eax
                0xeb, 0x05, // jmp +5
                0x31, 0xd2, // xor edx, edx
                0x48, 0xf7, 0xf1, // div rcx
                0x48, 0xd1, 0xe0, // shl rax, 1
                0x48, 0x83, 0xc8, 0x01, // or rax, 1
            ]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.mod" | "extern:Nat.modCore" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            // shr rax, 1; shr rcx, 1; test rcx, rcx; jz +8; xor edx, edx; div rcx; mov rax, rdx;
            // shl rax, 1; or rax, 1
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, // shr rax, 1
                0x48, 0xd1, 0xe9, // shr rcx, 1
                0x48, 0x85, 0xc9, // test rcx, rcx
                0x74, 0x08, // jz +8
                0x31, 0xd2, // xor edx, edx
                0x48, 0xf7, 0xf1, // div rcx
                0x48, 0x89, 0xd0, // mov rax, rdx
                0x48, 0xd1, 0xe0, // shl rax, 1
                0x48, 0x83, 0xc8, 0x01, // or rax, 1
            ]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.pred" if args.len() == 1 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            // shr rax, 1; xor edx, edx; sub rax, 1; cmovb rax, rdx; shl rax, 1; or rax, 1
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, 0x31, 0xd2, 0x48, 0x83, 0xe8, 0x01, 0x48, 0x0f, 0x42, 0xc2, 0x48,
                0xd1, 0xe0, 0x48, 0x83, 0xc8, 0x01,
            ]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.land" | "extern:Nat.lor" | "extern:Nat.xor" if args.len() == 2 => {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            let op = match row {
                "extern:Nat.land" => 0x21u8,
                "extern:Nat.lor" => 0x09u8,
                _ => 0x31u8,
            };
            code.extend_from_slice(&[
                0x48, 0xd1, 0xe8, 0x48, 0xd1, 0xe9, 0x48, op, 0xc8, 0x48, 0xd1, 0xe0, 0x48, 0x83,
                0xc8, 0x01,
            ]);
            emit_x86_store_rax(code, dst)
        }
        "extern:Nat.beq" | "extern:Nat.decEq" | "extern:Nat.ble" | "extern:Nat.decLe"
        | "extern:Nat.decLt"
            if args.len() == 2 =>
        {
            emit_x86_load_reg(code, 0x85, args[0].index())?;
            emit_x86_load_reg(code, 0x8d, args[1].index())?;
            let setcc = match row {
                "extern:Nat.beq" | "extern:Nat.decEq" => 0x94u8, // sete
                "extern:Nat.ble" | "extern:Nat.decLe" => 0x96u8, // setbe
                _ => 0x92u8,                                     // setb
            };
            // xor edx, edx; cmp rax, rcx; setcc dl; lea rax, [rdx + rdx + 1]
            code.extend_from_slice(&[
                0x31, 0xd2, 0x48, 0x39, 0xc8, 0x0f, setcc, 0xc2, 0x48, 0x8d, 0x44, 0x12, 0x01,
            ]);
            emit_x86_store_rax(code, dst)
        }
        _ => Err(IronError::UnsupportedOpcode {
            function: fn_id,
            pc,
            detail: "intrinsic row requires Golem FLBC interpreter fallback",
        }),
    }
}

// ---------------------------------------------------------------------------
// AArch64 AAPCS64 Copy-and-Patch Stencils (Linux aarch64 & macOS arm64)
// ---------------------------------------------------------------------------

#[inline]
fn emit_u32(code: &mut Vec<u8>, insn: u32) {
    code.extend_from_slice(&insn.to_le_bytes());
}

fn emit_a64_mov_imm64(code: &mut Vec<u8>, rd: u32, imm: u64) {
    // movz rd, imm[15:0]; movk rd, imm[31:16], lsl #16; ...
    let hw0 = (imm & 0xFFFF) as u32;
    let hw1 = ((imm >> 16) & 0xFFFF) as u32;
    let hw2 = ((imm >> 32) & 0xFFFF) as u32;
    let hw3 = ((imm >> 48) & 0xFFFF) as u32;
    emit_u32(code, 0xd280_0000 | (hw0 << 5) | (rd & 31));
    if hw1 != 0 {
        emit_u32(code, 0xf2a0_0000 | (hw1 << 5) | (rd & 31));
    }
    if hw2 != 0 {
        emit_u32(code, 0xf2c0_0000 | (hw2 << 5) | (rd & 31));
    }
    if hw3 != 0 {
        emit_u32(code, 0xf2e0_0000 | (hw3 << 5) | (rd & 31));
    }
}

fn emit_a64_ldr_slot(code: &mut Vec<u8>, rt: u32, slot: usize) -> Result<(), IronError> {
    if slot >= 4096 {
        return Err(IronError::InvalidProgram(
            "aarch64 slot index exceeds imm12".to_owned(),
        ));
    }
    // ldr rt, [sp, #(slot * 8)] (unsigned scaled offset: imm12 = slot, rn = sp(31))
    emit_u32(
        code,
        0xf940_0000 | ((slot as u32) << 10) | (31 << 5) | (rt & 31),
    );
    Ok(())
}

fn emit_a64_str_slot(code: &mut Vec<u8>, rt: u32, slot: usize) -> Result<(), IronError> {
    if slot >= 4096 {
        return Err(IronError::InvalidProgram(
            "aarch64 slot index exceeds imm12".to_owned(),
        ));
    }
    // str rt, [sp, #(slot * 8)]
    emit_u32(
        code,
        0xf900_0000 | ((slot as u32) << 10) | (31 << 5) | (rt & 31),
    );
    Ok(())
}

fn compile_aarch64(
    functions: &[Function],
    entry_idx: usize,
    target: IronTarget,
    budget: IronBudget,
) -> Result<CompiledStencilImage, IronError> {
    let reachable = compute_reachable_functions(functions, entry_idx);
    let mut code: Vec<u8> = Vec::new();
    let mut fn_entries: Vec<usize> = vec![0; functions.len()];
    let mut pc_offsets: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    let mut relocs: Vec<Reloc> = Vec::new();
    let mut stencil_count: usize = 0;

    for (fn_idx, func) in functions.iter().enumerate() {
        if !reachable[fn_idx] {
            pc_offsets.push(Vec::new());
            continue;
        }
        if func.code.len() > budget.max_instructions_per_fn {
            return Err(IronError::BudgetExhausted {
                resource: "max_instructions_per_fn",
                limit: budget.max_instructions_per_fn,
                observed: func.code.len(),
            });
        }
        if usize::from(func.arity) > 8 {
            return Err(IronError::UnsupportedOpcode {
                function: func.id.get(),
                pc: 0,
                detail: "function arity exceeds 8 AAPCS64 arg registers",
            });
        }
        let frame_bytes = (usize::from(func.register_count) * 8)
            .div_ceil(16)
            .saturating_mul(16)
            .max(16);
        if frame_bytes > 4080 {
            return Err(IronError::InvalidProgram(
                "aarch64 frame exceeds 12-bit immediate".to_owned(),
            ));
        }

        fn_entries[fn_idx] = code.len();
        // stp x29, x30, [sp, #-16]!; mov x29, sp; sub sp, sp, #frame_bytes
        emit_u32(&mut code, 0xa9bf_7bfd);
        emit_u32(&mut code, 0x9100_03fd);
        emit_u32(&mut code, 0xd100_03ff | ((frame_bytes as u32) << 10));
        for arg_idx in 0..usize::from(func.arity) {
            emit_a64_str_slot(&mut code, arg_idx as u32, arg_idx)?;
        }
        stencil_count += 1;

        let mut fn_pcs = vec![0usize; func.code.len()];
        let mut deopt_branches: Vec<usize> = Vec::new();

        for (pc, instr) in func.code.iter().enumerate() {
            fn_pcs[pc] = code.len();
            stencil_count += 1;
            match instr {
                Instruction::Nat { dst, value } => {
                    if *value > MAX_SMALL_NAT_U64 {
                        return Err(IronError::UnsupportedOpcode {
                            function: func.id.get(),
                            pc,
                            detail: "Nat constant exceeds 63-bit scalar range",
                        });
                    }
                    emit_a64_mov_imm64(&mut code, 9, (*value << 1) | 1);
                    emit_a64_str_slot(&mut code, 9, dst.index())?;
                }
                Instruction::Ctor {
                    dst,
                    tag,
                    fields,
                    scalar_bytes,
                } if fields.is_empty() && scalar_bytes.is_empty() => {
                    emit_a64_mov_imm64(&mut code, 9, (u64::from(*tag) << 1) | 1);
                    emit_a64_str_slot(&mut code, 9, dst.index())?;
                }
                Instruction::ScalarTagTest {
                    dst,
                    src,
                    expected_tag,
                } => {
                    if *expected_tag > MAX_SMALL_NAT_U64 {
                        return Err(IronError::UnsupportedOpcode {
                            function: func.id.get(),
                            pc,
                            detail: "aarch64 ScalarTagTest tag exceeds 63-bit tagged scalar range",
                        });
                    }
                    emit_a64_ldr_slot(&mut code, 9, src.index())?;
                    emit_a64_mov_imm64(&mut code, 10, (*expected_tag << 1) | 1);
                    emit_u32(&mut code, 0xeb0a_013f); // cmp x9, x10
                    emit_u32(&mut code, 0x9a9f_17e9); // cset x9, eq
                    emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                    emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                    emit_a64_str_slot(&mut code, 9, dst.index())?;
                }
                Instruction::Panic { .. } => {
                    deopt_branches.push(code.len());
                    emit_u32(&mut code, 0xb400_001f); // cbz xzr, deopt
                }
                Instruction::Copy { dst, src } | Instruction::Move { dst, src } => {
                    if dst != src {
                        emit_a64_ldr_slot(&mut code, 9, src.index())?;
                        emit_a64_str_slot(&mut code, 9, dst.index())?;
                    }
                }
                Instruction::Drop { .. } | Instruction::CheckSystem { .. } => {
                    emit_u32(&mut code, 0xd503_201f); // nop
                }
                Instruction::Jump { target: lbl } => {
                    let patch_offset = code.len();
                    emit_u32(&mut code, 0x1400_0000); // b #0
                    relocs.push(Reloc {
                        patch_offset,
                        target_fn: fn_idx,
                        target_pc: Some(lbl.get() as usize),
                        kind: RelocKind::AArch64Branch26,
                    });
                }
                Instruction::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    emit_a64_ldr_slot(&mut code, 9, cond.index())?;
                    // lsr x9, x9, #1; cbz x9, zero; b nonzero
                    emit_u32(&mut code, 0xd341_fd29);
                    let z_patch = code.len();
                    emit_u32(&mut code, 0xb400_0009); // cbz x9, #0
                    relocs.push(Reloc {
                        patch_offset: z_patch,
                        target_fn: fn_idx,
                        target_pc: Some(zero.get() as usize),
                        kind: RelocKind::AArch64CondBranch19,
                    });
                    let nz_patch = code.len();
                    emit_u32(&mut code, 0x1400_0000); // b #0
                    relocs.push(Reloc {
                        patch_offset: nz_patch,
                        target_fn: fn_idx,
                        target_pc: Some(nonzero.get() as usize),
                        kind: RelocKind::AArch64Branch26,
                    });
                }
                Instruction::Intrinsic { dst, row, args, .. } => {
                    match row.as_str() {
                        "extern:Nat.add" if args.len() == 2 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            emit_u32(&mut code, 0x8b0a_0129); // add x9, x9, x10
                            // tbnz x9, #63, deopt -> lsr x11, x9, #63; cbnz x11, deopt
                            emit_u32(&mut code, 0xd37f_fd2b);
                            deopt_branches.push(code.len());
                            emit_u32(&mut code, 0xb500_000b);
                            // lsl x9, x9, #1; orr x9, x9, #1
                            emit_u32(&mut code, 0xd37f_f929);
                            emit_u32(&mut code, 0xb240_0129);
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.sub" if args.len() == 2 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            emit_u32(&mut code, 0xeb0a_0129); // subs x9, x9, x10
                            emit_u32(&mut code, 0x9a9f_2129); // csel x9, x9, xzr, hs (cs)
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.mul" if args.len() == 2 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            emit_u32(&mut code, 0x9bca_7d2b); // umulh x11, x9, x10
                            deopt_branches.push(code.len());
                            emit_u32(&mut code, 0xb500_000b); // cbnz x11, deopt
                            emit_u32(&mut code, 0x9b0a_7d29); // mul x9, x9, x10
                            emit_u32(&mut code, 0xd37f_fd2b); // lsr x11, x9, #63
                            deopt_branches.push(code.len());
                            emit_u32(&mut code, 0xb500_000b); // cbnz x11, deopt
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.div" | "extern:Nat.divExact" if args.len() == 2 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            emit_u32(&mut code, 0x9aca_0929); // udiv x9, x9, x10 (0 on div-by-0)
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.mod" | "extern:Nat.modCore" if args.len() == 2 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            emit_u32(&mut code, 0x9aca_092b); // udiv x11, x9, x10
                            emit_u32(&mut code, 0x9b0a_a569); // msub x9, x11, x10, x9
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.pred" if args.len() == 1 => {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xf100_0529); // subs x9, x9, #1
                            emit_u32(&mut code, 0x9a9f_2129); // csel x9, x9, xzr, hs
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.land" | "extern:Nat.lor" | "extern:Nat.xor"
                            if args.len() == 2 =>
                        {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xd341_fd29); // lsr x9, x9, #1
                            emit_u32(&mut code, 0xd341_fd4a); // lsr x10, x10, #1
                            let op = match row.as_str() {
                                "extern:Nat.land" => 0x8a0a_0129u32, // and x9, x9, x10
                                "extern:Nat.lor" => 0xaa0a_0129u32,  // orr x9, x9, x10
                                _ => 0xca0a_0129u32,                 // eor x9, x9, x10
                            };
                            emit_u32(&mut code, op);
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        "extern:Nat.beq" | "extern:Nat.decEq" | "extern:Nat.ble"
                        | "extern:Nat.decLe" | "extern:Nat.decLt"
                            if args.len() == 2 =>
                        {
                            emit_a64_ldr_slot(&mut code, 9, args[0].index())?;
                            emit_a64_ldr_slot(&mut code, 10, args[1].index())?;
                            emit_u32(&mut code, 0xeb0a_013f); // cmp x9, x10
                            let cset = match row.as_str() {
                                "extern:Nat.beq" | "extern:Nat.decEq" => 0x9a9f_17e9u32, // cset x9, eq
                                "extern:Nat.ble" | "extern:Nat.decLe" => 0x9a9f_87e9u32, // cset x9, ls
                                _ => 0x9a9f_27e9u32, // cset x9, lo
                            };
                            emit_u32(&mut code, cset);
                            emit_u32(&mut code, 0xd37f_f929); // lsl x9, x9, #1
                            emit_u32(&mut code, 0xb240_0129); // orr x9, x9, #1
                            emit_a64_str_slot(&mut code, 9, dst.index())?;
                        }
                        _ => {
                            return Err(IronError::UnsupportedOpcode {
                                function: func.id.get(),
                                pc,
                                detail: "aarch64 intrinsic requires Golem FLBC fallback",
                            });
                        }
                    }
                }
                Instruction::Call {
                    dst,
                    function: callee_id,
                    args,
                    ..
                } if args.len() <= 8 => {
                    let callee_idx = usize::try_from(callee_id.get()).map_err(|_| {
                        IronError::InvalidProgram("call target function index invalid".to_owned())
                    })?;
                    for (i, r) in args.iter().enumerate() {
                        emit_a64_ldr_slot(&mut code, i as u32, r.index())?;
                    }
                    let patch_offset = code.len();
                    emit_u32(&mut code, 0x9400_0000); // bl #0
                    relocs.push(Reloc {
                        patch_offset,
                        target_fn: callee_idx,
                        target_pc: None,
                        kind: RelocKind::AArch64Branch26,
                    });
                    deopt_branches.push(code.len());
                    emit_u32(&mut code, 0xb400_0000); // cbz x0, deopt
                    emit_a64_str_slot(&mut code, 0, dst.index())?;
                }
                Instruction::TailCall {
                    function: callee_id,
                    args,
                    ..
                } if args.len() <= 8 => {
                    let callee_idx = usize::try_from(callee_id.get()).map_err(|_| {
                        IronError::InvalidProgram(
                            "tail call target function index invalid".to_owned(),
                        )
                    })?;
                    if callee_idx == fn_idx {
                        // Stage args in x0..x7 then write to parameter slots 0..arity and branch to pc 0.
                        for (i, r) in args.iter().enumerate() {
                            emit_a64_ldr_slot(&mut code, i as u32, r.index())?;
                        }
                        for i in 0..args.len() {
                            emit_a64_str_slot(&mut code, i as u32, i)?;
                        }
                        let patch_offset = code.len();
                        emit_u32(&mut code, 0x1400_0000);
                        relocs.push(Reloc {
                            patch_offset,
                            target_fn: fn_idx,
                            target_pc: Some(0),
                            kind: RelocKind::AArch64Branch26,
                        });
                    } else {
                        for (i, r) in args.iter().enumerate() {
                            emit_a64_ldr_slot(&mut code, i as u32, r.index())?;
                        }
                        emit_u32(&mut code, 0x9100_03ff | ((frame_bytes as u32) << 10));
                        emit_u32(&mut code, 0xa8c1_7bfd); // ldp x29, x30, [sp], #16
                        let patch_offset = code.len();
                        emit_u32(&mut code, 0x1400_0000); // b callee
                        relocs.push(Reloc {
                            patch_offset,
                            target_fn: callee_idx,
                            target_pc: None,
                            kind: RelocKind::AArch64Branch26,
                        });
                    }
                }
                Instruction::Return { src } => {
                    emit_a64_ldr_slot(&mut code, 0, src.index())?; // x0 = result
                    // add sp, sp, #frame_bytes; ldp x29, x30, [sp], #16; ret
                    emit_u32(&mut code, 0x9100_03ff | ((frame_bytes as u32) << 10));
                    emit_u32(&mut code, 0xa8c1_7bfd);
                    emit_u32(&mut code, 0xd65f_03c0);
                }
                _ => {
                    return Err(IronError::UnsupportedOpcode {
                        function: func.id.get(),
                        pc,
                        detail: "aarch64 opcode requires Golem FLBC fallback",
                    });
                }
            }
            check_code_budget(&code, budget)?;
        }

        if !deopt_branches.is_empty() {
            let deopt_off = code.len();
            // mov x0, #0; add sp, sp, #frame_bytes; ldp x29, x30, [sp], #16; ret
            emit_u32(&mut code, 0xd280_0000);
            emit_u32(&mut code, 0x9100_03ff | ((frame_bytes as u32) << 10));
            emit_u32(&mut code, 0xa8c1_7bfd);
            emit_u32(&mut code, 0xd65f_03c0);
            for patch_off in deopt_branches {
                let delta_insns = ((deopt_off as isize) - (patch_off as isize)) / 4;
                let imm19 = ((delta_insns as i32) & 0x7_ffff) as u32;
                let orig = u32::from_le_bytes(code[patch_off..patch_off + 4].try_into().unwrap());
                let patched = orig | (imm19 << 5);
                code[patch_off..patch_off + 4].copy_from_slice(&patched.to_le_bytes());
            }
        }
        pc_offsets.push(fn_pcs);
    }

    for reloc in relocs {
        let target_off = match reloc.target_pc {
            None => fn_entries[reloc.target_fn],
            Some(pc) => pc_offsets[reloc.target_fn][pc],
        };
        let delta_insns = ((target_off as isize) - (reloc.patch_offset as isize)) / 4;
        let orig = u32::from_le_bytes(
            code[reloc.patch_offset..reloc.patch_offset + 4]
                .try_into()
                .unwrap(),
        );
        let patched = match reloc.kind {
            RelocKind::AArch64Branch26 => orig | (((delta_insns as i32) & 0x03ff_ffff) as u32),
            RelocKind::AArch64CondBranch19 => {
                orig | ((((delta_insns as i32) & 0x7_ffff) as u32) << 5)
            }
            RelocKind::X86Rel32 => unreachable!("aarch64 emits only AArch64 relocs"),
        };
        code[reloc.patch_offset..reloc.patch_offset + 4].copy_from_slice(&patched.to_le_bytes());
    }

    check_code_budget(&code, budget)?;
    Ok(CompiledStencilImage {
        target,
        code,
        entry_offset: fn_entries[entry_idx],
        function_count: reachable.iter().filter(|&&r| r).count(),
        stencil_count,
    })
}
