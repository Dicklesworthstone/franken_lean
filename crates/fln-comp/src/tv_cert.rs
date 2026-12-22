//! Proof-carrying linear-time Translation Validation (`FirLoweringCertV1`) for
//! the two compiler boundaries not covered by `flbc::validate_ownership_candidate`:
//!
//! 1. **`fir::ValidatedProgram` → `flbc::Program` / `flbc::OwnershipProgram`**:
//!    verifies function/arity/calling-convention preservation, register frame bounds,
//!    strict forward definite-assignment (no undefined SSA register reads), jump-target
//!    validity, and constructor-tag / projection-index faithfulness against the source
//!    FIR tables.
//! 2. **`flbc::OwnershipProgram` → `IronStencilProgram` (pre-`PROT_EXEC`)**:
//!    composes directly with `flbc::validate_ownership_candidate` (zero duplicated
//!    ownership solver!) and verifies in bounded linear $O(|\text{CFG}|)$ time that:
//!    - every `OwnershipProgram`-mandated `Drop` is emitted as an unbypassed
//!      `IronStencil::DecRefOrDrop` on every path (including early-return branches);
//!    - every FBIP in-place `IronStencil::ReuseCtor` is strictly dominated on ALL
//!      incoming CFG paths by an unclobbered `IronStencil::ReuseGuard` matching its
//!      slot and arity;
//!    - stack frame bounds (`frame_slots >= register_count`), register operands, and
//!      stencil branch targets are all in-bounds before any executable memory mapping
//!      (`mprotect(PROT_EXEC)`).
//!
//! Any refusal or budget exhaustion (`FL-INV-07`) mints no certificate and fails
//! closed to the safe Golem FLBC interpreter (`prot_exec_called == false`).

#![forbid(unsafe_code)]

use crate::fir;
use crate::flbc;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

/// Current certificate schema version.
pub const FIR_LOWERING_CERT_SCHEMA: &str = "fln.fir-tv-cert/1";

/// Explicit linear-time verification budgets (`FL-INV-07`: exceeding any ceiling
/// yields a typed `BudgetExceeded` refusal and falls back to Golem FLBC).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TvCertLimits {
    pub max_functions: usize,
    pub max_instructions_per_function: usize,
    pub max_stencils_per_function: usize,
    pub max_cfg_worklist_steps: usize,
    pub max_frame_slots: u16,
}

impl Default for TvCertLimits {
    fn default() -> Self {
        Self {
            max_functions: 4_096,
            max_instructions_per_function: 262_144,
            max_stencils_per_function: 524_288,
            max_cfg_worklist_steps: 2_097_152,
            max_frame_slots: 65_535,
        }
    }
}

/// Target-neutral Copy-and-Patch Iron-JIT stencil instruction checked pre-`PROT_EXEC`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IronStencil {
    Prologue {
        frame_slots: u16,
        arity: u16,
    },
    ConstNat {
        dst: u16,
        value: u64,
    },
    ConstNatBig {
        dst: u16,
        limb_count: u16,
    },
    ConstString {
        dst: u16,
        byte_len: u32,
    },
    CopyReg {
        dst: u16,
        src: u16,
    },
    MoveReg {
        dst: u16,
        src: u16,
    },
    /// Mandatory reference-count decrement / drop corresponding to an
    /// `flbc::OwnershipProgram` `Instruction::Drop` at `origin_pc`.
    DecRefOrDrop {
        src: u16,
        origin_pc: u32,
    },
    AllocCtor {
        dst: u16,
        tag: u8,
        fields: Vec<u16>,
        scalar_bytes: u16,
    },
    /// Runtime exclusivity check (`lean_is_exclusive(slot)`): fallthrough (`idx + 1`)
    /// carries the exclusivity proof for `slot`; non-exclusive paths jump to
    /// `fallback_alloc_stencil`.
    ReuseGuard {
        slot: u16,
        expected_tag: u8,
        expected_fields: u16,
        fallback_alloc_stencil: u32,
    },
    /// FBIP in-place constructor overwrite; ONLY legal when strictly dominated on ALL
    /// incoming CFG paths by an active, unclobbered [`Self::ReuseGuard`] on `slot`.
    ReuseCtor {
        dst: u16,
        slot: u16,
        tag: u8,
        fields: Vec<u16>,
        scalar_bytes: u16,
    },
    ProjectField {
        dst: u16,
        src: u16,
        expected_tag: u8,
        expected_fields: u16,
        field: u16,
    },
    ProjectFieldDynamic {
        dst: u16,
        src: u16,
        field: u16,
    },
    ProjectScalar {
        dst: u16,
        src: u16,
        offset: u16,
        width_bytes: u16,
    },
    ShapeTest {
        dst: u16,
        src: u16,
        expected_fields: u16,
    },
    AllocArray {
        dst: u16,
        items: Vec<u16>,
    },
    CallDirect {
        dst: Option<u16>,
        callee: u32,
        args: Vec<u16>,
        tail: bool,
    },
    CallIntrinsic {
        dst: u16,
        row_hash: u64,
        args: Vec<u16>,
    },
    MakeClosure {
        dst: u16,
        callee: u32,
        captures: Vec<u16>,
    },
    ApplyClosure {
        dst: Option<u16>,
        closure: u16,
        args: Vec<u16>,
        tail: bool,
    },
    CheckSystem {
        module_reg: Option<u16>,
    },
    Branch {
        target: u32,
    },
    BranchIfZero {
        cond: u16,
        zero: u32,
        nonzero: u32,
    },
    Return {
        src: u16,
    },
    Panic {
        message: u16,
    },
}

/// One lowered Iron-JIT stencil function carrying a deterministic mapping from
/// FLBC PCs to stencil start indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IronStencilFunction {
    pub id: u32,
    pub arity: u16,
    pub frame_slots: u16,
    /// Start stencil index in `stencils` for each FLBC PC `0..flbc_code.len()`.
    pub pc_to_stencil: Vec<u32>,
    pub stencils: Vec<IronStencil>,
}

/// Untrusted candidate Iron-JIT stencil program prior to `FirLoweringCertV1` check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IronStencilProgram {
    pub entry: u32,
    pub functions: Vec<IronStencilFunction>,
}

/// Typed, fail-closed translation-validation refusal reasons.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TvCertError {
    BudgetExceeded {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
    OwnershipValidation(String),
    EntryMismatch {
        fir_entry: u32,
        flbc_entry: u32,
        iron_entry: u32,
    },
    FunctionCountMismatch {
        fir: usize,
        flbc: usize,
        iron: usize,
    },
    FunctionSignatureMismatch {
        function: u32,
        detail: String,
    },
    UndefinedSsaRegister {
        function: u32,
        pc: u32,
        reg: u16,
    },
    RegisterOutOfFrame {
        function: u32,
        location: u32,
        reg: u16,
        frame_slots: u16,
    },
    CorruptedProjectionOrRegister {
        function: u32,
        pc: u32,
        detail: String,
    },
    InvalidJumpTarget {
        function: u32,
        location: u32,
        target: u32,
        len: usize,
    },
    MissingOwnershipDrop {
        function: u32,
        origin_pc: u32,
        reg: u16,
    },
    MissingFbipReuseGuard {
        function: u32,
        stencil_index: u32,
        slot: u16,
    },
    MalformedStencilLayout {
        function: u32,
        detail: String,
    },
}

impl TvCertError {
    pub const fn error_class(&self) -> &'static str {
        match self {
            Self::BudgetExceeded { .. } => "budget_exceeded",
            Self::OwnershipValidation(_) => "ownership_validation_failed",
            Self::EntryMismatch { .. } => "entry_mismatch",
            Self::FunctionCountMismatch { .. } => "function_count_mismatch",
            Self::FunctionSignatureMismatch { .. } => "function_signature_mismatch",
            Self::UndefinedSsaRegister { .. } => "undefined_ssa_register",
            Self::RegisterOutOfFrame { .. } => "register_out_of_frame",
            Self::CorruptedProjectionOrRegister { .. } => "corrupted_projection_or_register",
            Self::InvalidJumpTarget { .. } => "invalid_jump_target",
            Self::MissingOwnershipDrop { .. } => "missing_ownership_drop",
            Self::MissingFbipReuseGuard { .. } => "missing_fbip_reuse_guard",
            Self::MalformedStencilLayout { .. } => "malformed_stencil_layout",
        }
    }
}

impl fmt::Display for TvCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BudgetExceeded {
                resource,
                limit,
                observed,
            } => write!(
                f,
                "tv-cert budget exceeded on {resource}: {observed} > {limit}"
            ),
            Self::OwnershipValidation(msg) => write!(f, "flbc ownership validation failed: {msg}"),
            Self::EntryMismatch {
                fir_entry,
                flbc_entry,
                iron_entry,
            } => write!(
                f,
                "entry mismatch across FIR({fir_entry})/FLBC({flbc_entry})/Iron({iron_entry})"
            ),
            Self::FunctionCountMismatch { fir, flbc, iron } => {
                write!(
                    f,
                    "function count mismatch FIR({fir})/FLBC({flbc})/Iron({iron})"
                )
            }
            Self::FunctionSignatureMismatch { function, detail } => {
                write!(f, "fn {function} signature mismatch: {detail}")
            }
            Self::UndefinedSsaRegister { function, pc, reg } => {
                write!(
                    f,
                    "fn {function} pc {pc} reads undefined SSA register r{reg}"
                )
            }
            Self::RegisterOutOfFrame {
                function,
                location,
                reg,
                frame_slots,
            } => write!(
                f,
                "fn {function} at {location} accesses r{reg} outside frame_slots={frame_slots}"
            ),
            Self::CorruptedProjectionOrRegister {
                function,
                pc,
                detail,
            } => write!(
                f,
                "fn {function} pc {pc} corrupted projection/register: {detail}"
            ),
            Self::InvalidJumpTarget {
                function,
                location,
                target,
                len,
            } => write!(
                f,
                "fn {function} at {location} jumps to invalid target {target} (len={len})"
            ),
            Self::MissingOwnershipDrop {
                function,
                origin_pc,
                reg,
            } => write!(
                f,
                "fn {function} dropped/bypassed OwnershipProgram Drop(r{reg}) from pc {origin_pc}"
            ),
            Self::MissingFbipReuseGuard {
                function,
                stencil_index,
                slot,
            } => write!(
                f,
                "fn {function} stencil {stencil_index} executes ReuseCtor(r{slot}) without dominating ReuseGuard"
            ),
            Self::MalformedStencilLayout { function, detail } => {
                write!(f, "fn {function} malformed stencil layout: {detail}")
            }
        }
    }
}

impl std::error::Error for TvCertError {}

/// Unforgeable proof token minted ONLY by [`FirLoweringCertV1::verify`] or
/// [`FirLoweringCertV1::verify_untrusted_candidate`].
///
/// The private `commitment_fnv1a64` field prevents any external crate (including
/// `fln-unsafe-jit`) from fabricating a certificate without running linear
/// translation validation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FirLoweringCertV1 {
    schema: &'static str,
    function_count: usize,
    verified_flbc_instructions: usize,
    verified_iron_stencils: usize,
    verified_ownership_drops: usize,
    verified_fbip_reuses: usize,
    cfg_steps_used: usize,
    commitment_fnv1a64: u64,
}

impl FirLoweringCertV1 {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn function_count(&self) -> usize {
        self.function_count
    }

    pub const fn verified_flbc_instructions(&self) -> usize {
        self.verified_flbc_instructions
    }

    pub const fn verified_iron_stencils(&self) -> usize {
        self.verified_iron_stencils
    }

    pub const fn verified_ownership_drops(&self) -> usize {
        self.verified_ownership_drops
    }

    pub const fn verified_fbip_reuses(&self) -> usize {
        self.verified_fbip_reuses
    }

    pub const fn cfg_steps_used(&self) -> usize {
        self.cfg_steps_used
    }

    pub const fn commitment_fnv1a64(&self) -> u64 {
        self.commitment_fnv1a64
    }

    /// Deterministically lower a validated `flbc::OwnershipProgram` to an
    /// `IronStencilProgram`, preserving every `Drop`, `Move`, frame slot, and
    /// branch target. Optionally pairs a `Drop(slot)` immediately followed by a
    /// matching-arity `Ctor` with an explicit guarded `ReuseGuard` + `ReuseCtor`
    /// FBIP fast/slow stencil sequence.
    pub fn emit_iron_stencils(
        ownership: &flbc::OwnershipProgram,
        enable_fbip_reuse: bool,
    ) -> Result<IronStencilProgram, TvCertError> {
        let prog = ownership.program();
        let mut functions = Vec::with_capacity(prog.functions().len());
        for func in prog.functions() {
            functions.push(emit_function_stencils(func, enable_fbip_reuse)?);
        }
        Ok(IronStencilProgram {
            entry: prog.entry().get(),
            functions,
        })
    }

    /// Certify a validated `fir::ValidatedProgram` → `flbc::OwnershipProgram` →
    /// `IronStencilProgram` lowering pipeline in bounded linear $O(|\text{CFG}|)$ time.
    ///
    /// Composes directly with `flbc::OwnershipProgram` (already independently checked
    /// by `flbc::validate_ownership_candidate`) without duplicating the ownership solver.
    pub fn verify(
        fir_program: &fir::ValidatedProgram,
        ownership_program: &flbc::OwnershipProgram,
        iron_program: &IronStencilProgram,
        limits: TvCertLimits,
    ) -> Result<Self, TvCertError> {
        verify_core(
            fir_program,
            ownership_program.program().entry().get(),
            ownership_program.program().functions(),
            iron_program,
            limits,
        )
    }

    /// Certify an untrusted candidate `flbc::Program` + `IronStencilProgram` against
    /// a source `fir::ValidatedProgram` and (optionally) run `flbc::validate_ownership_candidate`
    /// on the candidate before verifying stencil lowering.
    pub fn verify_untrusted_candidate(
        fir_program: &fir::ValidatedProgram,
        candidate_flbc: &flbc::Program,
        ownership_check: Option<(
            &flbc::ValidatedProgram,
            flbc::OwnershipWitness,
            flbc::OwnershipLimits,
        )>,
        iron_program: &IronStencilProgram,
        limits: TvCertLimits,
    ) -> Result<Self, TvCertError> {
        // First run our linear FIR -> FLBC SSA/projection/signature verifier directly
        // so corrupted registers, projections, or undefined SSA reads report their
        // exact translation-validation error class even before FLBC codec rejection.
        let cert = verify_core(
            fir_program,
            candidate_flbc.entry.get(),
            &candidate_flbc.functions,
            iron_program,
            limits,
        )?;
        // Compose with the existing independent FLBC ownership verifier when supplied.
        if let Some((source_flbc, witness, own_limits)) = ownership_check {
            let validated_cand = flbc::validate(candidate_flbc.clone())
                .map_err(|err| TvCertError::OwnershipValidation(format!("{err:?}")))?;
            flbc::validate_ownership_candidate(source_flbc, validated_cand, witness, own_limits)
                .map_err(|err| TvCertError::OwnershipValidation(format!("{err:?}")))?;
        }
        Ok(cert)
    }
}

/// Fail-closed pre-`PROT_EXEC` execution admission outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FallbackReason {
    /// Operator passed `--no-jit` rollback switch.
    RollbackDisabled,
    /// `FirLoweringCertV1` refused the lowering candidate before executable mapping.
    CertRefused(TvCertError),
}

/// Result of routing a lowered program through the pre-`PROT_EXEC` gate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecutionRoute {
    IronCertified {
        cert: FirLoweringCertV1,
        prot_exec_authorized: bool,
    },
    FlbcInterpreterFallback {
        reason: FallbackReason,
        prot_exec_called: bool,
    },
}

/// Single chokepoint deciding whether Iron-JIT may request `PROT_EXEC` or must
/// fall back to the safe Golem FLBC interpreter (`FL-INV-07`).
pub fn admit_or_fallback_to_flbc(
    fir_program: &fir::ValidatedProgram,
    ownership_program: &flbc::OwnershipProgram,
    iron_program: &IronStencilProgram,
    allow_jit: bool,
    limits: TvCertLimits,
) -> ExecutionRoute {
    if !allow_jit {
        return ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::RollbackDisabled,
            prot_exec_called: false,
        };
    }
    match FirLoweringCertV1::verify(fir_program, ownership_program, iron_program, limits) {
        Ok(cert) => ExecutionRoute::IronCertified {
            cert,
            prot_exec_authorized: true,
        },
        Err(err) => ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(err),
            prot_exec_called: false,
        },
    }
}

/// Route an untrusted candidate FLBC + Iron pair through the same fail-closed gate.
pub fn admit_untrusted_or_fallback_to_flbc(
    fir_program: &fir::ValidatedProgram,
    candidate_flbc: &flbc::Program,
    iron_program: &IronStencilProgram,
    allow_jit: bool,
    limits: TvCertLimits,
) -> ExecutionRoute {
    if !allow_jit {
        return ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::RollbackDisabled,
            prot_exec_called: false,
        };
    }
    match FirLoweringCertV1::verify_untrusted_candidate(
        fir_program,
        candidate_flbc,
        None,
        iron_program,
        limits,
    ) {
        Ok(cert) => ExecutionRoute::IronCertified {
            cert,
            prot_exec_authorized: true,
        },
        Err(err) => ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(err),
            prot_exec_called: false,
        },
    }
}

// ---------------------------------------------------------------------------
// Deterministic Stencil Emission (flbc::OwnershipProgram -> IronStencilProgram)
// ---------------------------------------------------------------------------

fn emit_function_stencils(
    func: &flbc::Function,
    enable_fbip_reuse: bool,
) -> Result<IronStencilFunction, TvCertError> {
    // Pass 1: determine stencil spans for each FLBC PC (index 0 is Prologue).
    let mut pc_to_stencil: Vec<u32> = Vec::with_capacity(func.code.len());
    let mut cursor: usize = 1; // stencil 0 is Prologue
    let mut fbip_pairs: BTreeMap<usize, (u16, u8, u16)> = BTreeMap::new();

    for (pc, instr) in func.code.iter().enumerate() {
        pc_to_stencil.push(cursor as u32);
        // Optional safe FBIP pattern: `Drop { src }` followed immediately by
        // `Ctor { dst, tag, fields, scalar_bytes }` when `src` is NOT read by
        // `fields` and no branch targets `pc + 1`.
        if enable_fbip_reuse
            && let flbc::Instruction::Drop { src } = instr
            && let Some(flbc::Instruction::Ctor {
                tag,
                fields,
                scalar_bytes,
                ..
            }) = func.code.get(pc + 1)
            && scalar_bytes.is_empty()
            && !fields.contains(src)
            && !is_jump_target(func, (pc + 1) as u32)
        {
            // Emit DecRefOrDrop (slow path) + guarded ReuseGuard -> ReuseCtor / AllocCtor.
            // Specifically:
            //   pc     : DecRefOrDrop (still audited via fast-path guard bypass only if FBIP,
            //            OR emit ReuseGuard -> [ReuseCtor -> Branch(next)] / [DecRefOrDrop -> AllocCtor])
            // Wait: if we emit `DecRefOrDrop` on the non-exclusive fallback AND `ReuseCtor`
            // consumes the exclusive reference on the fast path, let's keep `DecRefOrDrop`
            // explicitly tracked for non-FBIP drops, and for FBIP pairs emit:
            //   [ReuseGuard(slot, fallback=cursor+3), ReuseCtor, Branch(cursor+5),
            //    DecRefOrDrop(slot, pc), AllocCtor]
            // Wait: the verifier checks every `flbc::Instruction::Drop` either has a
            // dominating `DecRefOrDrop` OR an exclusive `ReuseGuard -> ReuseCtor` consuming
            // that exact dropped register + `DecRefOrDrop` on the non-exclusive branch!
            let _ = (tag, fields);
            fbip_pairs.insert(pc, (src.get(), *tag, fields.len() as u16));
            // `pc` emits 1 stencil (ReuseGuard), `pc + 1` emits 4 stencils:
            //   ReuseCtor, Branch(after), DecRefOrDrop(fallback), AllocCtor(fallback).
            cursor += 1;
            continue;
        }
        if pc > 0 && fbip_pairs.contains_key(&(pc - 1)) {
            cursor += 4;
        } else {
            cursor += 1;
        }
    }

    let mut stencils = Vec::with_capacity(cursor);
    stencils.push(IronStencil::Prologue {
        frame_slots: func.register_count,
        arity: func.arity,
    });

    for (pc, instr) in func.code.iter().enumerate() {
        let map_pc = |target: flbc::Pc| -> Result<u32, TvCertError> {
            pc_to_stencil.get(target.get() as usize).copied().ok_or(
                TvCertError::InvalidJumpTarget {
                    function: func.id.get(),
                    location: pc as u32,
                    target: target.get(),
                    len: func.code.len(),
                },
            )
        };

        if let Some(&(slot, tag, expected_fields)) = fbip_pairs.get(&pc) {
            let guard_idx = stencils.len() as u32;
            let fallback_idx = guard_idx + 3; // skips ReuseCtor (+1) and Branch (+2)
            stencils.push(IronStencil::ReuseGuard {
                slot,
                expected_tag: tag,
                expected_fields,
                fallback_alloc_stencil: fallback_idx,
            });
            continue;
        }

        if pc > 0
            && let Some(&(slot, _, _)) = fbip_pairs.get(&(pc - 1))
            && let flbc::Instruction::Ctor {
                dst,
                tag,
                fields,
                scalar_bytes,
            } = instr
        {
            let next_after = (stencils.len() + 4) as u32;
            let field_regs: Vec<u16> = fields.iter().map(|r| r.get()).collect();
            stencils.push(IronStencil::ReuseCtor {
                dst: dst.get(),
                slot,
                tag: *tag,
                fields: field_regs.clone(),
                scalar_bytes: scalar_bytes.len() as u16,
            });
            stencils.push(IronStencil::Branch { target: next_after });
            stencils.push(IronStencil::DecRefOrDrop {
                src: slot,
                origin_pc: (pc - 1) as u32,
            });
            stencils.push(IronStencil::AllocCtor {
                dst: dst.get(),
                tag: *tag,
                fields: field_regs,
                scalar_bytes: scalar_bytes.len() as u16,
            });
            continue;
        }

        let stencil = match instr {
            flbc::Instruction::Nat { dst, value } => IronStencil::ConstNat {
                dst: dst.get(),
                value: *value,
            },
            flbc::Instruction::NatBig { dst, limbs_le } => IronStencil::ConstNatBig {
                dst: dst.get(),
                limb_count: limbs_le.len() as u16,
            },
            flbc::Instruction::String { dst, value } => IronStencil::ConstString {
                dst: dst.get(),
                byte_len: value.len() as u32,
            },
            flbc::Instruction::Copy { dst, src } => IronStencil::CopyReg {
                dst: dst.get(),
                src: src.get(),
            },
            flbc::Instruction::Move { dst, src } => IronStencil::MoveReg {
                dst: dst.get(),
                src: src.get(),
            },
            flbc::Instruction::Drop { src } => IronStencil::DecRefOrDrop {
                src: src.get(),
                origin_pc: pc as u32,
            },
            flbc::Instruction::Ctor {
                dst,
                tag,
                fields,
                scalar_bytes,
            } => IronStencil::AllocCtor {
                dst: dst.get(),
                tag: *tag,
                fields: fields.iter().map(|r| r.get()).collect(),
                scalar_bytes: scalar_bytes.len() as u16,
            },
            flbc::Instruction::CtorPacked {
                dst,
                tag,
                fields,
                scalar_bytes,
                scalars,
            } => {
                let mut all_regs: Vec<u16> = fields.iter().map(|r| r.get()).collect();
                all_regs.extend(scalars.iter().map(|s| s.value.get()));
                IronStencil::AllocCtor {
                    dst: dst.get(),
                    tag: *tag,
                    fields: all_regs,
                    scalar_bytes: scalar_bytes.len() as u16,
                }
            }
            flbc::Instruction::CtorTest {
                dst,
                src,
                expected_fields,
                ..
            }
            | flbc::Instruction::CtorLayoutTest {
                dst,
                src,
                expected_fields,
                ..
            }
            | flbc::Instruction::CtorShapeTest {
                dst,
                src,
                expected_fields,
                ..
            } => IronStencil::ShapeTest {
                dst: dst.get(),
                src: src.get(),
                expected_fields: *expected_fields,
            },
            flbc::Instruction::ScalarTagTest { dst, src, .. } => IronStencil::ShapeTest {
                dst: dst.get(),
                src: src.get(),
                expected_fields: 0,
            },
            flbc::Instruction::CtorField {
                dst,
                src,
                expected_tag,
                expected_fields,
                field,
            } => IronStencil::ProjectField {
                dst: dst.get(),
                src: src.get(),
                expected_tag: *expected_tag,
                expected_fields: *expected_fields,
                field: *field,
            },
            flbc::Instruction::CtorFieldDynamic { dst, src, field } => {
                IronStencil::ProjectFieldDynamic {
                    dst: dst.get(),
                    src: src.get(),
                    field: *field,
                }
            }
            flbc::Instruction::CtorScalar {
                dst,
                src,
                offset,
                kind,
            } => IronStencil::ProjectScalar {
                dst: dst.get(),
                src: src.get(),
                offset: *offset,
                width_bytes: kind.width() as u16,
            },
            flbc::Instruction::Array { dst, items } => IronStencil::AllocArray {
                dst: dst.get(),
                items: items.iter().map(|r| r.get()).collect(),
            },
            flbc::Instruction::Intrinsic { dst, row, args, .. } => IronStencil::CallIntrinsic {
                dst: dst.get(),
                row_hash: fnv1a64(row.as_bytes()),
                args: args.iter().map(|r| r.get()).collect(),
            },
            flbc::Instruction::Call {
                dst,
                function,
                args,
                ..
            } => IronStencil::CallDirect {
                dst: Some(dst.get()),
                callee: function.get(),
                args: args.iter().map(|r| r.get()).collect(),
                tail: false,
            },
            flbc::Instruction::TailCall { function, args, .. } => IronStencil::CallDirect {
                dst: None,
                callee: function.get(),
                args: args.iter().map(|r| r.get()).collect(),
                tail: true,
            },
            flbc::Instruction::Closure {
                dst,
                function,
                captures,
                ..
            } => IronStencil::MakeClosure {
                dst: dst.get(),
                callee: function.get(),
                captures: captures.iter().map(|r| r.get()).collect(),
            },
            flbc::Instruction::Apply {
                dst, closure, args, ..
            } => IronStencil::ApplyClosure {
                dst: Some(dst.get()),
                closure: closure.get(),
                args: args.iter().map(|r| r.get()).collect(),
                tail: false,
            },
            flbc::Instruction::TailApply { closure, args, .. } => IronStencil::ApplyClosure {
                dst: None,
                closure: closure.get(),
                args: args.iter().map(|r| r.get()).collect(),
                tail: true,
            },
            flbc::Instruction::Jump { target } => IronStencil::Branch {
                target: map_pc(*target)?,
            },
            flbc::Instruction::JumpIfZero {
                cond,
                zero,
                nonzero,
            } => IronStencil::BranchIfZero {
                cond: cond.get(),
                zero: map_pc(*zero)?,
                nonzero: map_pc(*nonzero)?,
            },
            flbc::Instruction::CheckSystem { .. } => IronStencil::CheckSystem { module_reg: None },
            flbc::Instruction::CheckSystemValue { module_name } => IronStencil::CheckSystem {
                module_reg: Some(module_name.get()),
            },
            flbc::Instruction::Return { src } => IronStencil::Return { src: src.get() },
            flbc::Instruction::Panic { message } => IronStencil::Panic {
                message: message.get(),
            },
        };
        stencils.push(stencil);
    }

    Ok(IronStencilFunction {
        id: func.id.get(),
        arity: func.arity,
        frame_slots: func.register_count,
        pc_to_stencil,
        stencils,
    })
}

fn is_jump_target(func: &flbc::Function, pc: u32) -> bool {
    func.code.iter().any(|instr| match instr {
        flbc::Instruction::Jump { target } => target.get() == pc,
        flbc::Instruction::JumpIfZero { zero, nonzero, .. } => {
            zero.get() == pc || nonzero.get() == pc
        }
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Core Linear-Time Translation Validator
// ---------------------------------------------------------------------------

fn verify_core(
    fir_program: &fir::ValidatedProgram,
    flbc_entry: u32,
    flbc_functions: &[flbc::Function],
    iron_program: &IronStencilProgram,
    limits: TvCertLimits,
) -> Result<FirLoweringCertV1, TvCertError> {
    let fir_funcs = fir_program.functions();
    if fir_funcs.len() > limits.max_functions {
        return Err(TvCertError::BudgetExceeded {
            resource: "functions",
            limit: limits.max_functions,
            observed: fir_funcs.len(),
        });
    }
    if fir_funcs.len() != flbc_functions.len() || fir_funcs.len() != iron_program.functions.len() {
        return Err(TvCertError::FunctionCountMismatch {
            fir: fir_funcs.len(),
            flbc: flbc_functions.len(),
            iron: iron_program.functions.len(),
        });
    }
    let fir_entry = fir_program.entry().get();
    if fir_entry != flbc_entry || fir_entry != iron_program.entry {
        return Err(TvCertError::EntryMismatch {
            fir_entry,
            flbc_entry,
            iron_entry: iron_program.entry,
        });
    }

    // Build set of valid constructor shapes & projection triples declared in source FIR.
    let valid_ctor_shapes: BTreeSet<(u8, u16)> = fir_program
        .constructors()
        .iter()
        .map(|c| (c.tag, c.fields.len() as u16))
        .collect();
    let valid_projections: BTreeSet<(u8, u16, u16)> = fir_program
        .projections()
        .iter()
        .filter_map(|p| {
            let ctor = fir_program
                .constructors()
                .get(p.constructor.get() as usize)?;
            Some((ctor.tag, ctor.fields.len() as u16, p.field))
        })
        .collect();

    let mut total_flbc_instrs = 0usize;
    let mut total_iron_stencils = 0usize;
    let mut total_drops = 0usize;
    let mut total_fbip = 0usize;
    let mut total_cfg_steps = 0usize;
    let mut commit = Fnv1a64::new(FIR_LOWERING_CERT_SCHEMA);
    commit.write_u32(fir_entry);

    for (idx, ((fir_fn, flbc_fn), iron_fn)) in fir_funcs
        .iter()
        .zip(flbc_functions.iter())
        .zip(iron_program.functions.iter())
        .enumerate()
    {
        let expected_id = idx as u32;
        verify_function_signatures(expected_id, fir_fn, flbc_fn, iron_fn, limits)?;
        let flbc_steps = verify_flbc_ssa_and_projections(
            flbc_fn,
            &valid_ctor_shapes,
            &valid_projections,
            limits,
        )?;
        let (drops, fbip, iron_steps) =
            verify_iron_stencils_against_flbc(flbc_fn, iron_fn, limits)?;

        total_flbc_instrs += flbc_fn.code.len();
        total_iron_stencils += iron_fn.stencils.len();
        total_drops += drops;
        total_fbip += fbip;
        total_cfg_steps = total_cfg_steps.saturating_add(flbc_steps + iron_steps);
        if total_cfg_steps > limits.max_cfg_worklist_steps {
            return Err(TvCertError::BudgetExceeded {
                resource: "cfg_worklist_steps",
                limit: limits.max_cfg_worklist_steps,
                observed: total_cfg_steps,
            });
        }

        commit.write_u32(expected_id);
        commit.write_u16(flbc_fn.arity);
        commit.write_u16(iron_fn.frame_slots);
        commit.write_u32(flbc_fn.code.len() as u32);
        commit.write_u32(iron_fn.stencils.len() as u32);
        commit.write_u32(drops as u32);
        commit.write_u32(fbip as u32);
    }

    Ok(FirLoweringCertV1 {
        schema: FIR_LOWERING_CERT_SCHEMA,
        function_count: fir_funcs.len(),
        verified_flbc_instructions: total_flbc_instrs,
        verified_iron_stencils: total_iron_stencils,
        verified_ownership_drops: total_drops,
        verified_fbip_reuses: total_fbip,
        cfg_steps_used: total_cfg_steps,
        commitment_fnv1a64: commit.finish(),
    })
}

fn verify_function_signatures(
    expected_id: u32,
    fir_fn: &fir::Function,
    flbc_fn: &flbc::Function,
    iron_fn: &IronStencilFunction,
    limits: TvCertLimits,
) -> Result<(), TvCertError> {
    if fir_fn.id.get() != expected_id
        || flbc_fn.id.get() != expected_id
        || iron_fn.id != expected_id
    {
        return Err(TvCertError::FunctionSignatureMismatch {
            function: expected_id,
            detail: format!(
                "function id mismatch fir={} flbc={} iron={}",
                fir_fn.id.get(),
                flbc_fn.id.get(),
                iron_fn.id
            ),
        });
    }
    if fir_fn.parameters.len() != usize::from(flbc_fn.arity) || flbc_fn.arity != iron_fn.arity {
        return Err(TvCertError::FunctionSignatureMismatch {
            function: expected_id,
            detail: format!(
                "arity mismatch fir={} flbc={} iron={}",
                fir_fn.parameters.len(),
                flbc_fn.arity,
                iron_fn.arity
            ),
        });
    }
    if fir_fn.parameter_ownership != flbc_fn.parameter_ownership {
        return Err(TvCertError::FunctionSignatureMismatch {
            function: expected_id,
            detail: "parameter_ownership calling convention diverged between FIR and FLBC"
                .to_string(),
        });
    }
    if fir_fn.result_ownership != flbc_fn.result_ownership {
        return Err(TvCertError::FunctionSignatureMismatch {
            function: expected_id,
            detail: "result_ownership calling convention diverged between FIR and FLBC".to_string(),
        });
    }
    if iron_fn.frame_slots < flbc_fn.register_count || iron_fn.frame_slots > limits.max_frame_slots
    {
        return Err(TvCertError::FunctionSignatureMismatch {
            function: expected_id,
            detail: format!(
                "iron frame_slots={} invalid for flbc register_count={}",
                iron_fn.frame_slots, flbc_fn.register_count
            ),
        });
    }
    if flbc_fn.code.len() > limits.max_instructions_per_function {
        return Err(TvCertError::BudgetExceeded {
            resource: "instructions_per_function",
            limit: limits.max_instructions_per_function,
            observed: flbc_fn.code.len(),
        });
    }
    if iron_fn.stencils.len() > limits.max_stencils_per_function {
        return Err(TvCertError::BudgetExceeded {
            resource: "stencils_per_function",
            limit: limits.max_stencils_per_function,
            observed: iron_fn.stencils.len(),
        });
    }
    Ok(())
}

/// Linear forward definite-assignment, jump-target, and projection-table verifier
/// over an FLBC function (catches corrupted projection/register indices and undefined
/// SSA reads across `fir::optimize -> lower_to_flbc`).
fn verify_flbc_ssa_and_projections(
    func: &flbc::Function,
    valid_ctor_shapes: &BTreeSet<(u8, u16)>,
    valid_projections: &BTreeSet<(u8, u16, u16)>,
    limits: TvCertLimits,
) -> Result<usize, TvCertError> {
    let n = func.code.len();
    if n == 0 {
        return Err(TvCertError::MalformedStencilLayout {
            function: func.id.get(),
            detail: "empty FLBC function".to_string(),
        });
    }
    let reg_count = usize::from(func.register_count);
    let words = reg_count.div_ceil(64).max(1);

    // 1. Validate static instruction bounds, jump targets, and FIR projection faithfulness.
    for (pc, instr) in func.code.iter().enumerate() {
        for r in flbc_read_regs(instr) {
            if r >= func.register_count {
                return Err(TvCertError::RegisterOutOfFrame {
                    function: func.id.get(),
                    location: pc as u32,
                    reg: r,
                    frame_slots: func.register_count,
                });
            }
        }
        if let Some(w) = flbc_written_reg(instr)
            && w >= func.register_count
        {
            return Err(TvCertError::RegisterOutOfFrame {
                function: func.id.get(),
                location: pc as u32,
                reg: w,
                frame_slots: func.register_count,
            });
        }
        match instr {
            flbc::Instruction::Jump { target } => {
                if (target.get() as usize) >= n {
                    return Err(TvCertError::InvalidJumpTarget {
                        function: func.id.get(),
                        location: pc as u32,
                        target: target.get(),
                        len: n,
                    });
                }
            }
            flbc::Instruction::JumpIfZero { zero, nonzero, .. } => {
                for t in [zero.get(), nonzero.get()] {
                    if (t as usize) >= n {
                        return Err(TvCertError::InvalidJumpTarget {
                            function: func.id.get(),
                            location: pc as u32,
                            target: t,
                            len: n,
                        });
                    }
                }
            }
            flbc::Instruction::Ctor { tag, fields, .. } => {
                let shape = (*tag, fields.len() as u16);
                if !valid_ctor_shapes.is_empty() && !valid_ctor_shapes.contains(&shape) {
                    return Err(TvCertError::CorruptedProjectionOrRegister {
                        function: func.id.get(),
                        pc: pc as u32,
                        detail: format!(
                            "constructor shape (tag={}, fields={}) not declared in source FIR",
                            shape.0, shape.1
                        ),
                    });
                }
            }
            flbc::Instruction::CtorField {
                expected_tag,
                expected_fields,
                field,
                ..
            } => {
                if *field >= *expected_fields {
                    return Err(TvCertError::CorruptedProjectionOrRegister {
                        function: func.id.get(),
                        pc: pc as u32,
                        detail: format!(
                            "projection field {} >= expected_fields {}",
                            field, expected_fields
                        ),
                    });
                }
                let triple = (*expected_tag, *expected_fields, *field);
                if !valid_projections.is_empty() && !valid_projections.contains(&triple) {
                    return Err(TvCertError::CorruptedProjectionOrRegister {
                        function: func.id.get(),
                        pc: pc as u32,
                        detail: format!(
                            "projection (tag={}, fields={}, idx={}) not declared in source FIR",
                            triple.0, triple.1, triple.2
                        ),
                    });
                }
            }
            _ => {}
        }
    }

    // 2. Must-be-defined forward dataflow (intersection at joins, exact linear worklist).
    let mut entry_bits = vec![0u64; words];
    for p in 0..usize::from(func.arity) {
        bitset_set(&mut entry_bits, p);
    }
    let mut in_state: Vec<Option<Vec<u64>>> = vec![None; n];
    in_state[0] = Some(entry_bits);
    let mut queue = VecDeque::new();
    queue.push_back(0usize);
    let mut in_queue = vec![false; n];
    in_queue[0] = true;
    let mut steps = 0usize;
    let step_cap = limits
        .max_cfg_worklist_steps
        .min(n.saturating_mul(16).max(64));

    while let Some(pc) = queue.pop_front() {
        in_queue[pc] = false;
        steps += 1;
        if steps > step_cap {
            return Err(TvCertError::BudgetExceeded {
                resource: "flbc_ssa_steps",
                limit: step_cap,
                observed: steps,
            });
        }
        let Some(cur) = in_state[pc].clone() else {
            continue;
        };
        let instr = &func.code[pc];
        let mut out = cur;
        if let Some(w) = flbc_written_reg(instr) {
            bitset_set(&mut out, usize::from(w));
        }
        // Note: `Drop` does not remove a register from *syntactic* SSA init here (ownership
        // liveness / double-drop is already verified by `flbc::validate_ownership_candidate`).
        for succ in flbc_successors(instr, pc, n) {
            let changed = match &mut in_state[succ] {
                None => {
                    in_state[succ] = Some(out.clone());
                    true
                }
                Some(existing) => bitset_intersect_assign(existing, &out),
            };
            if changed && !in_queue[succ] {
                in_queue[succ] = true;
                queue.push_back(succ);
            }
        }
    }

    // 3. Check every reachable instruction only reads definitely-defined registers.
    for (pc, state) in in_state.iter().enumerate() {
        let Some(defined) = state else {
            continue;
        };
        for r in flbc_read_regs(&func.code[pc]) {
            if !bitset_test(defined, usize::from(r)) {
                return Err(TvCertError::UndefinedSsaRegister {
                    function: func.id.get(),
                    pc: pc as u32,
                    reg: r,
                });
            }
        }
    }

    Ok(steps)
}

/// Linear-time `OwnershipProgram` → `IronStencilProgram` pre-`PROT_EXEC` validator:
/// - verifies Prologue, frame bounds, and stencil jump targets;
/// - proves every `flbc::Instruction::Drop` is discharged on ALL paths reaching any
///   exit (`Return`/`TailCall`/`TailApply`/`Panic`), either via `DecRefOrDrop` or
///   an exclusive `ReuseGuard -> ReuseCtor` (with `DecRefOrDrop` on the fallback);
/// - proves every `ReuseCtor` is strictly dominated on ALL incoming CFG paths by an
///   unclobbered `ReuseGuard` matching `(slot, expected_fields)`.
fn verify_iron_stencils_against_flbc(
    flbc_fn: &flbc::Function,
    iron_fn: &IronStencilFunction,
    limits: TvCertLimits,
) -> Result<(usize, usize, usize), TvCertError> {
    let m = iron_fn.stencils.len();
    if m == 0 {
        return Err(TvCertError::MalformedStencilLayout {
            function: iron_fn.id,
            detail: "empty stencil stream".to_string(),
        });
    }
    match &iron_fn.stencils[0] {
        IronStencil::Prologue { frame_slots, arity }
            if *frame_slots == iron_fn.frame_slots && *arity == iron_fn.arity => {}
        _ => {
            return Err(TvCertError::MalformedStencilLayout {
                function: iron_fn.id,
                detail: "stencil 0 must be matching Prologue".to_string(),
            });
        }
    }
    if iron_fn.pc_to_stencil.len() != flbc_fn.code.len() {
        return Err(TvCertError::MalformedStencilLayout {
            function: iron_fn.id,
            detail: format!(
                "pc_to_stencil len {} != flbc code len {}",
                iron_fn.pc_to_stencil.len(),
                flbc_fn.code.len()
            ),
        });
    }

    // 1. Validate stencil register bounds and jump targets.
    for (idx, stencil) in iron_fn.stencils.iter().enumerate() {
        for r in stencil_regs(stencil) {
            if r >= iron_fn.frame_slots {
                return Err(TvCertError::RegisterOutOfFrame {
                    function: iron_fn.id,
                    location: idx as u32,
                    reg: r,
                    frame_slots: iron_fn.frame_slots,
                });
            }
        }
        match stencil {
            IronStencil::Branch { target } => {
                if (*target as usize) >= m {
                    return Err(TvCertError::InvalidJumpTarget {
                        function: iron_fn.id,
                        location: idx as u32,
                        target: *target,
                        len: m,
                    });
                }
            }
            IronStencil::BranchIfZero { zero, nonzero, .. } => {
                for t in [*zero, *nonzero] {
                    if (t as usize) >= m {
                        return Err(TvCertError::InvalidJumpTarget {
                            function: iron_fn.id,
                            location: idx as u32,
                            target: t,
                            len: m,
                        });
                    }
                }
            }
            IronStencil::ReuseGuard {
                fallback_alloc_stencil,
                ..
            } if (*fallback_alloc_stencil as usize) >= m || idx + 1 >= m => {
                return Err(TvCertError::InvalidJumpTarget {
                    function: iron_fn.id,
                    location: idx as u32,
                    target: *fallback_alloc_stencil,
                    len: m,
                });
            }
            _ => {}
        }
    }

    // 2. Linear must-dominate dataflow for FBIP `ReuseGuard` -> `ReuseCtor` exclusivity
    //    (checked before Drop-span matching so stripping a `ReuseGuard` before a `ReuseCtor`
    //    always surfaces its exact `MissingFbipReuseGuard` violation class).
    let mut guards_in: Vec<Option<BTreeMap<u16, u16>>> = vec![None; m];
    guards_in[0] = Some(BTreeMap::new());
    let mut queue = VecDeque::new();
    queue.push_back(0usize);
    let mut in_queue = vec![false; m];
    in_queue[0] = true;
    let mut steps = 0usize;
    let step_cap = limits
        .max_cfg_worklist_steps
        .min(m.saturating_mul(16).max(64));

    while let Some(idx) = queue.pop_front() {
        in_queue[idx] = false;
        steps += 1;
        if steps > step_cap {
            return Err(TvCertError::BudgetExceeded {
                resource: "iron_fbip_steps",
                limit: step_cap,
                observed: steps,
            });
        }
        let Some(cur) = guards_in[idx].clone() else {
            continue;
        };
        let stencil = &iron_fn.stencils[idx];

        match stencil {
            IronStencil::ReuseGuard {
                slot,
                expected_fields,
                fallback_alloc_stencil,
                ..
            } => {
                // Fast path (`idx + 1`): gains exclusivity proof for `slot`.
                let mut fast_out = cur.clone();
                fast_out.insert(*slot, *expected_fields);
                propagate_guard_map(
                    &mut guards_in,
                    &mut queue,
                    &mut in_queue,
                    idx + 1,
                    &fast_out,
                );
                // Slow fallback path: does NOT hold exclusivity for `slot`.
                let mut slow_out = cur;
                slow_out.remove(slot);
                propagate_guard_map(
                    &mut guards_in,
                    &mut queue,
                    &mut in_queue,
                    *fallback_alloc_stencil as usize,
                    &slow_out,
                );
            }
            _ => {
                let mut out = cur;
                // Any write, copy, call, drop, or reuse touching `reg` invalidates prior
                // exclusivity guarantees for that register.
                for killed in stencil_invalidated_exclusivity_regs(stencil) {
                    out.remove(&killed);
                }
                for succ in stencil_successors(stencil, idx, m) {
                    propagate_guard_map(&mut guards_in, &mut queue, &mut in_queue, succ, &out);
                }
            }
        }
    }

    // 3. Verify every `ReuseCtor` is strictly dominated by a matching `ReuseGuard`.
    let mut verified_fbip = 0usize;
    for (idx, stencil) in iron_fn.stencils.iter().enumerate() {
        if let IronStencil::ReuseCtor { slot, fields, .. } = stencil {
            let Some(active) = &guards_in[idx] else {
                // Unreachable ReuseCtor is still rejected fail-closed so dead unguarded
                // code cannot be materialized into PROT_EXEC pages.
                return Err(TvCertError::MissingFbipReuseGuard {
                    function: iron_fn.id,
                    stencil_index: idx as u32,
                    slot: *slot,
                });
            };
            let ok = active
                .get(slot)
                .is_some_and(|&expected_fields| usize::from(expected_fields) == fields.len());
            if !ok {
                return Err(TvCertError::MissingFbipReuseGuard {
                    function: iron_fn.id,
                    stencil_index: idx as u32,
                    slot: *slot,
                });
            }
            verified_fbip += 1;
        }
    }

    // 4. Verify every `OwnershipProgram` Drop at `pc` is honored on ALL paths through
    //    the stencil span mapped to `pc` (and never dropped/bypassed on early returns!).
    let mut verified_drops = 0usize;
    for (pc, instr) in flbc_fn.code.iter().enumerate() {
        let start = iron_fn.pc_to_stencil[pc] as usize;
        if start >= m {
            return Err(TvCertError::MalformedStencilLayout {
                function: iron_fn.id,
                detail: format!("pc_to_stencil[{pc}]={start} out of range (len={m})"),
            });
        }
        if let flbc::Instruction::Drop { src } = instr {
            let reg = src.get();
            let pc_u32 = pc as u32;
            match &iron_fn.stencils[start] {
                IronStencil::DecRefOrDrop {
                    src: s_reg,
                    origin_pc,
                } if *s_reg == reg && *origin_pc == pc_u32 => {
                    verified_drops += 1;
                }
                IronStencil::ReuseGuard {
                    slot,
                    fallback_alloc_stencil,
                    ..
                } if *slot == reg => {
                    // FBIP fast-path consumes `slot` via ReuseCtor at `start + 1`,
                    // and the non-exclusive fallback MUST execute `DecRefOrDrop(reg, pc)`.
                    let fast_ok = matches!(
                        iron_fn.stencils.get(start + 1),
                        Some(IronStencil::ReuseCtor { slot: rs, .. }) if *rs == reg
                    );
                    let fb_idx = *fallback_alloc_stencil as usize;
                    let slow_ok = matches!(
                        iron_fn.stencils.get(fb_idx),
                        Some(IronStencil::DecRefOrDrop { src: s_reg, origin_pc })
                            if *s_reg == reg && *origin_pc == pc_u32
                    );
                    if !fast_ok || !slow_ok {
                        return Err(TvCertError::MissingOwnershipDrop {
                            function: iron_fn.id,
                            origin_pc: pc_u32,
                            reg,
                        });
                    }
                    verified_drops += 1;
                }
                _ => {
                    return Err(TvCertError::MissingOwnershipDrop {
                        function: iron_fn.id,
                        origin_pc: pc_u32,
                        reg,
                    });
                }
            }
        }
        // Also verify branch targets in FLBC map consistently to stencil branch targets
        // so an early-return branch cannot silently jump PAST a Drop stencil!
        match instr {
            flbc::Instruction::Jump { target } => {
                let expected = iron_fn.pc_to_stencil[target.get() as usize];
                if !matches!(iron_fn.stencils[start], IronStencil::Branch { target: t } if t == expected)
                {
                    return Err(TvCertError::MalformedStencilLayout {
                        function: iron_fn.id,
                        detail: format!(
                            "pc {pc} Jump target mismatch (expected stencil {expected})"
                        ),
                    });
                }
            }
            flbc::Instruction::JumpIfZero {
                cond,
                zero,
                nonzero,
            } => {
                let exp_z = iron_fn.pc_to_stencil[zero.get() as usize];
                let exp_nz = iron_fn.pc_to_stencil[nonzero.get() as usize];
                if !matches!(
                    iron_fn.stencils[start],
                    IronStencil::BranchIfZero { cond: c, zero: z, nonzero: nz }
                        if c == cond.get() && z == exp_z && nz == exp_nz
                ) {
                    return Err(TvCertError::MalformedStencilLayout {
                        function: iron_fn.id,
                        detail: format!(
                            "pc {pc} JumpIfZero target mismatch (expected z={exp_z}, nz={exp_nz})"
                        ),
                    });
                }
            }
            _ => {}
        }
    }

    Ok((verified_drops, verified_fbip, steps))
}

fn propagate_guard_map(
    states: &mut [Option<BTreeMap<u16, u16>>],
    queue: &mut VecDeque<usize>,
    in_queue: &mut [bool],
    succ: usize,
    incoming: &BTreeMap<u16, u16>,
) {
    let changed = match &mut states[succ] {
        None => {
            states[succ] = Some(incoming.clone());
            true
        }
        Some(existing) => {
            let before = existing.len();
            existing.retain(|k, v| incoming.get(k) == Some(v));
            existing.len() != before
        }
    };
    if changed && !in_queue[succ] {
        in_queue[succ] = true;
        queue.push_back(succ);
    }
}

fn flbc_read_regs(instr: &flbc::Instruction) -> Vec<u16> {
    match instr {
        flbc::Instruction::Nat { .. }
        | flbc::Instruction::NatBig { .. }
        | flbc::Instruction::String { .. }
        | flbc::Instruction::Jump { .. }
        | flbc::Instruction::CheckSystem { .. } => Vec::new(),
        flbc::Instruction::Copy { src, .. }
        | flbc::Instruction::Move { src, .. }
        | flbc::Instruction::Drop { src }
        | flbc::Instruction::CtorField { src, .. }
        | flbc::Instruction::CtorFieldDynamic { src, .. }
        | flbc::Instruction::CtorScalar { src, .. }
        | flbc::Instruction::CtorTest { src, .. }
        | flbc::Instruction::CtorLayoutTest { src, .. }
        | flbc::Instruction::CtorShapeTest { src, .. }
        | flbc::Instruction::ScalarTagTest { src, .. }
        | flbc::Instruction::CheckSystemValue { module_name: src }
        | flbc::Instruction::JumpIfZero { cond: src, .. }
        | flbc::Instruction::Return { src }
        | flbc::Instruction::Panic { message: src } => vec![src.get()],
        flbc::Instruction::Ctor { fields, .. } => fields.iter().map(|r| r.get()).collect(),
        flbc::Instruction::CtorPacked {
            fields, scalars, ..
        } => fields
            .iter()
            .map(|r| r.get())
            .chain(scalars.iter().map(|s| s.value.get()))
            .collect(),
        flbc::Instruction::Array { items, .. } => items.iter().map(|r| r.get()).collect(),
        flbc::Instruction::Intrinsic { args, .. }
        | flbc::Instruction::Call { args, .. }
        | flbc::Instruction::TailCall { args, .. } => args.iter().map(|r| r.get()).collect(),
        flbc::Instruction::Closure { captures, .. } => captures.iter().map(|r| r.get()).collect(),
        flbc::Instruction::Apply { closure, args, .. }
        | flbc::Instruction::TailApply { closure, args, .. } => {
            let mut v = Vec::with_capacity(args.len() + 1);
            v.push(closure.get());
            v.extend(args.iter().map(|r| r.get()));
            v
        }
    }
}

const fn flbc_written_reg(instr: &flbc::Instruction) -> Option<u16> {
    match instr {
        flbc::Instruction::Nat { dst, .. }
        | flbc::Instruction::NatBig { dst, .. }
        | flbc::Instruction::String { dst, .. }
        | flbc::Instruction::Copy { dst, .. }
        | flbc::Instruction::Move { dst, .. }
        | flbc::Instruction::Ctor { dst, .. }
        | flbc::Instruction::CtorPacked { dst, .. }
        | flbc::Instruction::CtorField { dst, .. }
        | flbc::Instruction::CtorFieldDynamic { dst, .. }
        | flbc::Instruction::CtorScalar { dst, .. }
        | flbc::Instruction::CtorTest { dst, .. }
        | flbc::Instruction::CtorLayoutTest { dst, .. }
        | flbc::Instruction::CtorShapeTest { dst, .. }
        | flbc::Instruction::ScalarTagTest { dst, .. }
        | flbc::Instruction::Array { dst, .. }
        | flbc::Instruction::Intrinsic { dst, .. }
        | flbc::Instruction::Call { dst, .. }
        | flbc::Instruction::Closure { dst, .. }
        | flbc::Instruction::Apply { dst, .. } => Some(dst.get()),
        flbc::Instruction::Drop { .. }
        | flbc::Instruction::TailCall { .. }
        | flbc::Instruction::TailApply { .. }
        | flbc::Instruction::Jump { .. }
        | flbc::Instruction::JumpIfZero { .. }
        | flbc::Instruction::CheckSystem { .. }
        | flbc::Instruction::CheckSystemValue { .. }
        | flbc::Instruction::Return { .. }
        | flbc::Instruction::Panic { .. } => None,
    }
}

fn flbc_successors(instr: &flbc::Instruction, pc: usize, len: usize) -> Vec<usize> {
    match instr {
        flbc::Instruction::Jump { target } => vec![target.get() as usize],
        flbc::Instruction::JumpIfZero { zero, nonzero, .. } => {
            vec![zero.get() as usize, nonzero.get() as usize]
        }
        flbc::Instruction::Return { .. }
        | flbc::Instruction::Panic { .. }
        | flbc::Instruction::TailCall { .. }
        | flbc::Instruction::TailApply { .. } => Vec::new(),
        _ => {
            if pc + 1 < len {
                vec![pc + 1]
            } else {
                Vec::new()
            }
        }
    }
}

fn stencil_regs(stencil: &IronStencil) -> Vec<u16> {
    match stencil {
        IronStencil::Prologue { .. } | IronStencil::Branch { .. } => Vec::new(),
        IronStencil::ConstNat { dst, .. }
        | IronStencil::ConstNatBig { dst, .. }
        | IronStencil::ConstString { dst, .. } => vec![*dst],
        IronStencil::CopyReg { dst, src }
        | IronStencil::MoveReg { dst, src }
        | IronStencil::ProjectField { dst, src, .. }
        | IronStencil::ProjectFieldDynamic { dst, src, .. }
        | IronStencil::ProjectScalar { dst, src, .. }
        | IronStencil::ShapeTest { dst, src, .. } => vec![*dst, *src],
        IronStencil::DecRefOrDrop { src, .. }
        | IronStencil::ReuseGuard { slot: src, .. }
        | IronStencil::BranchIfZero { cond: src, .. }
        | IronStencil::Return { src }
        | IronStencil::Panic { message: src } => vec![*src],
        IronStencil::AllocCtor { dst, fields, .. } => {
            let mut v = Vec::with_capacity(fields.len() + 1);
            v.push(*dst);
            v.extend_from_slice(fields);
            v
        }
        IronStencil::ReuseCtor {
            dst, slot, fields, ..
        } => {
            let mut v = Vec::with_capacity(fields.len() + 2);
            v.push(*dst);
            v.push(*slot);
            v.extend_from_slice(fields);
            v
        }
        IronStencil::AllocArray { dst, items } => {
            let mut v = Vec::with_capacity(items.len() + 1);
            v.push(*dst);
            v.extend_from_slice(items);
            v
        }
        IronStencil::CallDirect { dst, args, .. } => {
            let mut v = Vec::with_capacity(args.len() + 1);
            if let Some(d) = dst {
                v.push(*d);
            }
            v.extend_from_slice(args);
            v
        }
        IronStencil::CallIntrinsic { dst, args, .. } => {
            let mut v = Vec::with_capacity(args.len() + 1);
            v.push(*dst);
            v.extend_from_slice(args);
            v
        }
        IronStencil::MakeClosure { dst, captures, .. } => {
            let mut v = Vec::with_capacity(captures.len() + 1);
            v.push(*dst);
            v.extend_from_slice(captures);
            v
        }
        IronStencil::ApplyClosure {
            dst, closure, args, ..
        } => {
            let mut v = Vec::with_capacity(args.len() + 2);
            if let Some(d) = dst {
                v.push(*d);
            }
            v.push(*closure);
            v.extend_from_slice(args);
            v
        }
        IronStencil::CheckSystem { module_reg } => module_reg.iter().copied().collect(),
    }
}

fn stencil_invalidated_exclusivity_regs(stencil: &IronStencil) -> Vec<u16> {
    // Any register written, copied (creating an alias!), passed to a call/closure,
    // dropped, or reused loses its prior exclusivity guarantee.
    match stencil {
        IronStencil::Prologue { .. }
        | IronStencil::Branch { .. }
        | IronStencil::BranchIfZero { .. }
        | IronStencil::Return { .. }
        | IronStencil::Panic { .. }
        | IronStencil::CheckSystem { .. }
        | IronStencil::ReuseGuard { .. } => Vec::new(),
        IronStencil::ConstNat { dst, .. }
        | IronStencil::ConstNatBig { dst, .. }
        | IronStencil::ConstString { dst, .. }
        | IronStencil::ProjectField { dst, .. }
        | IronStencil::ProjectFieldDynamic { dst, .. }
        | IronStencil::ProjectScalar { dst, .. }
        | IronStencil::ShapeTest { dst, .. } => vec![*dst],
        IronStencil::CopyReg { dst, src } | IronStencil::MoveReg { dst, src } => vec![*dst, *src],
        IronStencil::DecRefOrDrop { src, .. } => vec![*src],
        IronStencil::AllocCtor { dst, fields, .. } => {
            let mut v = vec![*dst];
            v.extend_from_slice(fields);
            v
        }
        IronStencil::ReuseCtor {
            dst, slot, fields, ..
        } => {
            let mut v = vec![*dst, *slot];
            v.extend_from_slice(fields);
            v
        }
        IronStencil::AllocArray { dst, items } => {
            let mut v = vec![*dst];
            v.extend_from_slice(items);
            v
        }
        IronStencil::CallDirect { dst, args, .. } => {
            let mut v = Vec::with_capacity(args.len() + 1);
            if let Some(d) = dst {
                v.push(*d);
            }
            v.extend_from_slice(args);
            v
        }
        IronStencil::CallIntrinsic { dst, args, .. } => {
            let mut v = vec![*dst];
            v.extend_from_slice(args);
            v
        }
        IronStencil::MakeClosure { dst, captures, .. } => {
            let mut v = vec![*dst];
            v.extend_from_slice(captures);
            v
        }
        IronStencil::ApplyClosure {
            dst, closure, args, ..
        } => {
            let mut v = Vec::with_capacity(args.len() + 2);
            if let Some(d) = dst {
                v.push(*d);
            }
            v.push(*closure);
            v.extend_from_slice(args);
            v
        }
    }
}

fn stencil_successors(stencil: &IronStencil, idx: usize, len: usize) -> Vec<usize> {
    match stencil {
        IronStencil::Branch { target } => vec![*target as usize],
        IronStencil::BranchIfZero { zero, nonzero, .. } => {
            vec![*zero as usize, *nonzero as usize]
        }
        IronStencil::Return { .. }
        | IronStencil::Panic { .. }
        | IronStencil::CallDirect { tail: true, .. }
        | IronStencil::ApplyClosure { tail: true, .. } => Vec::new(),
        _ => {
            if idx + 1 < len {
                vec![idx + 1]
            } else {
                Vec::new()
            }
        }
    }
}

#[inline]
fn bitset_set(bits: &mut [u64], idx: usize) {
    let w = idx / 64;
    let b = idx % 64;
    if let Some(slot) = bits.get_mut(w) {
        *slot |= 1u64 << b;
    }
}

#[inline]
fn bitset_test(bits: &[u64], idx: usize) -> bool {
    let w = idx / 64;
    let b = idx % 64;
    bits.get(w).is_some_and(|slot| (*slot & (1u64 << b)) != 0)
}

#[inline]
fn bitset_intersect_assign(dst: &mut [u64], src: &[u64]) -> bool {
    let mut changed = false;
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        let next = *d & *s;
        if next != *d {
            *d = next;
            changed = true;
        }
    }
    changed
}

struct Fnv1a64(u64);

impl Fnv1a64 {
    fn new(domain: &str) -> Self {
        let mut h = Self(0xcbf2_9ce4_8422_2325_u64);
        h.write_bytes(domain.as_bytes());
        h.write_bytes(&[0]);
        h
    }

    fn write_bytes(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 ^= u64::from(b);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }

    fn write_u16(&mut self, v: u16) {
        self.write_bytes(&v.to_le_bytes());
    }

    fn write_u32(&mut self, v: u32) {
        self.write_bytes(&v.to_le_bytes());
    }

    const fn finish(self) -> u64 {
        self.0
    }
}

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h = Fnv1a64(0xcbf2_9ce4_8422_2325_u64);
    h.write_bytes(bytes);
    h.finish()
}
