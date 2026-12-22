//! Real Lean `Expr` -> Verdict `BoolExpr` / `BvExpr` reification and
//! kernel-checkable proof-term synthesis for `by bv_decide` (plan §12.5,
//! beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! # FL-INV-06 Authority Discipline
//!
//! 1. Reification translates a Lean `Expr` goal over `Bool` and `BitVec w`
//!    (covering all 41 `BitblastConstruct` operations) into Verdict's
//!    `BoolExpr` IR.
//! 2. Verdict bitblasts `¬proposition`, solves with Verdict's owned CDCL
//!    solver (zero external CaDiCaL binary), and independently replays the
//!    canonical CNF + UNSAT proof stream through [`crate::check_unsat_streams`].
//! 3. If the formula is **SAT**, Verdict returns an independently verified
//!    [`crate::BvDecideCounterexample`] naming every input binding.
//! 4. If the proof stream is tampered or fails independent checking, this
//!    module fails closed (`Refused`) and emits **zero** proof term.
//! 5. Only after independent proof verification succeeds does this module
//!    synthesize a genuine, zero-axiom Lean kernel proof term (e.g.
//!    `Bool.casesOn` case trees + `@Eq.refl`, constructive propositional
//!    terms) checked by Crucible K1 through [`crate::check_reflected_theorem`].
//!    Goals requiring `Decidable` instance synthesis (e.g., `BitVec`
//!    inequalities or bounded quantified `BitVec` goals) return the verified
//!    UNSAT receipt so `fln-elab` can discharge them via `@of_decide_eq_true`
//!    under Crucible K1 — never bypassing the kernel.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal as CoreLiteral};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_env::environment::Environment;

use crate::{
    BitblastLimits, BitblastOutcome, BitblastRefusal, BitblastSymbol, BoolBinaryOp, BoolExpr,
    BvBinaryOp, BvComparison, BvDecideCounterexample, BvDecideLimits, BvDecideTelemetry, BvExpr,
    BvShiftOp, BvUnaryOp, ProofCheckLimits, ProofCheckOutcome, ProofCheckReceipt, ProofRefusal,
    ReflectedTheoremArtifact, ReflectedTheoremCandidate, ReflectedTheoremOutcome,
    ReflectedTheoremProvenance, SchemaLimits, SolverOutcome, bitblast, check_reflected_theorem,
    check_unsat_streams, solve,
};
use fln_core::mode::{Mode, ReproducibilityProfile};

/// Maximum boolean input binders directly expanded into an explicit
/// `Bool.casesOn` kernel proof tree (`2^10 = 1024` leaves).
pub const MAX_DIRECT_BOOL_CASE_VARS: usize = 10;

/// Maximum concrete bitvector width accepted by reification.
pub const MAX_REIFIED_BV_WIDTH: u32 = 1024;

/// Typed refusal when a Lean `Expr` falls outside the `bv_decide` fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReifyError {
    UnsupportedGoal(String),
    UnsupportedWidth(String),
    UnknownVariable(String),
    WidthMismatch { expected: u32, actual: u32 },
    UnsupportedConstant(String),
}

impl std::fmt::Display for ReifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedGoal(msg) => write!(f, "unsupported bv_decide goal: {msg}"),
            Self::UnsupportedWidth(msg) => write!(f, "unsupported BitVec width: {msg}"),
            Self::UnknownVariable(name) => write!(f, "untyped or unknown variable `{name}`"),
            Self::WidthMismatch { expected, actual } => {
                write!(
                    f,
                    "BitVec width mismatch: expected {expected}, got {actual}"
                )
            }
            Self::UnsupportedConstant(name) => {
                write!(f, "unsupported constant in bv_decide: `{name}`")
            }
        }
    }
}

/// Kind of a reified input variable (`Bool` or fixed-width `BitVec w`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReifiedInputKind {
    Bool,
    BitVec(u32),
}

/// A binder peeled from the leading `∀` prefix or bound in local context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReifiedInput {
    pub symbol: BitblastSymbol,
    pub name: Name,
    pub binder_info: BinderInfo,
    pub fvar: FVarId,
    pub kind: ReifiedInputKind,
    /// True if peeled from a leading `ForallE` in `target` (must be re-wrapped in `Expr::lam`).
    pub from_forall: bool,
}

/// Reified Lean proposition ready for Verdict bitblasting + CDCL + LRAT replay.
#[derive(Debug, Clone)]
pub struct ReifiedGoal {
    pub original_target: Expr,
    pub body_expr: Expr,
    pub proposition: BoolExpr,
    pub inputs: Vec<ReifiedInput>,
    pub total_input_bits: u32,
}

impl ReifiedGoal {
    /// True if every input is a `Bool` and count is within [`MAX_DIRECT_BOOL_CASE_VARS`].
    pub fn supports_direct_bool_cases_proof(&self) -> bool {
        let bool_binders = self
            .inputs
            .iter()
            .filter(|inp| inp.from_forall && inp.kind == ReifiedInputKind::Bool)
            .count();
        let all_bool = self
            .inputs
            .iter()
            .all(|inp| inp.kind == ReifiedInputKind::Bool);
        all_bool && bool_binders <= MAX_DIRECT_BOOL_CASE_VARS
    }

    /// Format a counterexample cleanly using the original source variable names.
    pub fn format_counterexample(&self, cex: &BvDecideCounterexample) -> String {
        let mut parts = Vec::with_capacity(self.inputs.len());
        for inp in &self.inputs {
            let label = inp.name.to_display_string();
            match cex.input(inp.symbol) {
                Some(crate::BvDecideInputValue::Boolean(b)) => {
                    parts.push(format!("{label} = {b}"));
                }
                Some(crate::BvDecideInputValue::Bitvector(bits)) => {
                    let mut val: u128 = 0;
                    for (idx, &bit) in bits.iter().enumerate() {
                        if bit && idx < 128 {
                            val |= 1u128 << idx;
                        }
                    }
                    parts.push(format!("{label} = {val}#{}", bits.len()));
                }
                None => {}
            }
        }
        if parts.is_empty() {
            "counterexample found (ground proposition evaluates to false)".to_owned()
        } else {
            format!("counterexample found: {}", parts.join(", "))
        }
    }
}

/// Outcome of end-to-end `bv_decide` on a Lean `Expr` goal.
#[derive(Debug)]
pub enum BvDecideExprOutcome {
    /// Verdict proved UNSAT, independent checker replayed the LRAT/RUP/Resolution
    /// proof stream, and (when `direct_kernel_candidate` is `Some`) Crucible K1
    /// already checked the synthesized zero-axiom proof term!
    Proved {
        receipt: ProofCheckReceipt,
        proof_bytes: Vec<u8>,
        cnf_bytes: Vec<u8>,
        telemetry: BvDecideTelemetry,
        /// Direct zero-axiom Lean proof term when directly synthesized by Verdict
        /// (e.g. `Bool.casesOn` / `Eq.refl` / constructive Prop term).
        direct_proof: Option<Expr>,
        /// Crucible K1-checked reflection candidate when `direct_proof` was checked.
        direct_kernel_candidate: Option<Box<ReflectedTheoremCandidate>>,
    },
    /// Goal is falsifiable: Verdict found and independently verified a SAT model.
    Counterexample {
        counterexample: BvDecideCounterexample,
        formatted: String,
    },
    /// Goal is outside the supported fragment, or proof verification failed
    /// (including tampered-certificate refusals under FL-INV-06!).
    Refused(String),
    /// Budget exhausted or cancelled (FL-INV-07: never promoted to acceptance or rejection).
    Inconclusive(String),
}

// ---------------------------------------------------------------------------
// Expr structural helpers
// ---------------------------------------------------------------------------

fn decompose_app(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut cur = expr;
    loop {
        match cur.node() {
            ExprNode::App { f, a } => {
                args.push(a);
                cur = f;
            }
            ExprNode::MData { expr: inner, .. } => {
                cur = inner;
            }
            _ => break,
        }
    }
    args.reverse();
    (cur, args)
}

fn const_name(expr: &Expr) -> Option<String> {
    let mut cur = expr;
    while let ExprNode::MData { expr: inner, .. } = cur.node() {
        cur = inner;
    }
    match cur.node() {
        ExprNode::Const { name, .. } => Some(name.to_display_string()),
        _ => None,
    }
}

fn eval_nat_expr(expr: &Expr) -> Option<u128> {
    let mut cur = expr;
    while let ExprNode::MData { expr: inner, .. } = cur.node() {
        cur = inner;
    }
    match cur.node() {
        ExprNode::Lit {
            literal: CoreLiteral::Nat(n),
        } => {
            let limbs = n.limbs_le();
            match limbs {
                [] => Some(0),
                [lo] => Some(u128::from(*lo)),
                [lo, hi] => Some(u128::from(*lo) | (u128::from(*hi) << 64)),
                _ => None,
            }
        }
        _ => {
            let (head, args) = decompose_app(cur);
            let hname = const_name(head)?;
            match hname.as_str() {
                "Nat.zero" => Some(0),
                "Nat.succ" if args.len() == 1 => eval_nat_expr(args[0])?.checked_add(1),
                "OfNat.ofNat" if args.len() >= 2 => eval_nat_expr(args[1]),
                "Nat.add" if args.len() == 2 => {
                    eval_nat_expr(args[0])?.checked_add(eval_nat_expr(args[1])?)
                }
                "Nat.sub" if args.len() == 2 => {
                    Some(eval_nat_expr(args[0])?.saturating_sub(eval_nat_expr(args[1])?))
                }
                "Nat.mul" if args.len() == 2 => {
                    eval_nat_expr(args[0])?.checked_mul(eval_nat_expr(args[1])?)
                }
                _ => None,
            }
        }
    }
}

fn eval_int_expr(expr: &Expr) -> Option<i128> {
    let (head, args) = decompose_app(expr);
    let hname = const_name(head)?;
    match hname.as_str() {
        "Int.ofNat" if args.len() == 1 => i128::try_from(eval_nat_expr(args[0])?).ok(),
        "Int.negSucc" if args.len() == 1 => {
            let n = i128::try_from(eval_nat_expr(args[0])?).ok()?;
            Some(-1 - n)
        }
        "OfNat.ofNat" if args.len() >= 2 => i128::try_from(eval_nat_expr(args[1])?).ok(),
        "Neg.neg" if args.len() >= 3 => eval_int_expr(args[2])?.checked_neg(),
        _ => None,
    }
}

fn u128_to_lsb_bits(value: u128, width: u32) -> Vec<bool> {
    let mut bits = Vec::with_capacity(width as usize);
    for i in 0..width {
        if i < 128 {
            bits.push(((value >> i) & 1) != 0);
        } else {
            bits.push(false);
        }
    }
    bits
}

fn i128_to_lsb_bits(value: i128, width: u32) -> Vec<bool> {
    let raw = value as u128;
    let sign = value < 0;
    let mut bits = Vec::with_capacity(width as usize);
    for i in 0..width {
        if i < 128 {
            bits.push(((raw >> i) & 1) != 0);
        } else {
            bits.push(sign);
        }
    }
    bits
}

fn parse_input_type(ty: &Expr) -> Option<ReifiedInputKind> {
    let (head, args) = decompose_app(ty);
    let hname = const_name(head)?;
    match hname.as_str() {
        "Bool" if args.is_empty() => Some(ReifiedInputKind::Bool),
        "BitVec" if args.len() == 1 => {
            let w = u32::try_from(eval_nat_expr(args[0])?).ok()?;
            if w <= MAX_REIFIED_BV_WIDTH {
                Some(ReifiedInputKind::BitVec(w))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Replace `BVar(depth)` with `replacement` throughout `expr`.
fn instantiate_bvar_at(expr: &Expr, depth: u32, replacement: &Expr) -> Expr {
    match expr.node() {
        ExprNode::BVar { idx } => {
            if *idx == depth {
                replacement.clone()
            } else if *idx > depth {
                Expr::bvar(idx - 1).ok().unwrap_or_else(|| expr.clone())
            } else {
                expr.clone()
            }
        }
        ExprNode::App { f, a } => Expr::app(
            instantiate_bvar_at(f, depth, replacement),
            instantiate_bvar_at(a, depth, replacement),
        ),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            instantiate_bvar_at(binder_type, depth, replacement),
            instantiate_bvar_at(body, depth + 1, replacement),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            instantiate_bvar_at(binder_type, depth, replacement),
            instantiate_bvar_at(body, depth + 1, replacement),
            *binder_info,
        ),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Expr::let_e(
            decl_name.clone(),
            instantiate_bvar_at(type_, depth, replacement),
            instantiate_bvar_at(value, depth, replacement),
            instantiate_bvar_at(body, depth + 1, replacement),
            *non_dep,
        ),
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => Expr::proj(
            struct_name.clone(),
            *idx,
            instantiate_bvar_at(inner, depth, replacement),
        ),
        ExprNode::MData { data, expr: inner } => {
            Expr::mdata(data.clone(), instantiate_bvar_at(inner, depth, replacement))
        }
        _ => expr.clone(),
    }
}

/// Replace every occurrence of `FVar(target_fvar)` with `replacement`.
fn replace_fvar(expr: &Expr, target_fvar: &FVarId, replacement: &Expr) -> Expr {
    match expr.node() {
        ExprNode::FVar { id } if id == target_fvar => replacement.clone(),
        ExprNode::App { f, a } => Expr::app(
            replace_fvar(f, target_fvar, replacement),
            replace_fvar(a, target_fvar, replacement),
        ),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            replace_fvar(binder_type, target_fvar, replacement),
            replace_fvar(body, target_fvar, replacement),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            replace_fvar(binder_type, target_fvar, replacement),
            replace_fvar(body, target_fvar, replacement),
            *binder_info,
        ),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Expr::let_e(
            decl_name.clone(),
            replace_fvar(type_, target_fvar, replacement),
            replace_fvar(value, target_fvar, replacement),
            replace_fvar(body, target_fvar, replacement),
            *non_dep,
        ),
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => Expr::proj(
            struct_name.clone(),
            *idx,
            replace_fvar(inner, target_fvar, replacement),
        ),
        ExprNode::MData { data, expr: inner } => {
            Expr::mdata(data.clone(), replace_fvar(inner, target_fvar, replacement))
        }
        _ => expr.clone(),
    }
}

/// Abstract `FVar(target_fvar)` into `BVar(depth)`.
fn abstract_fvar(expr: &Expr, target_fvar: &FVarId, depth: u32) -> Expr {
    match expr.node() {
        ExprNode::FVar { id } if id == target_fvar => {
            Expr::bvar(depth).ok().unwrap_or_else(|| expr.clone())
        }
        ExprNode::App { f, a } => Expr::app(
            abstract_fvar(f, target_fvar, depth),
            abstract_fvar(a, target_fvar, depth),
        ),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            abstract_fvar(binder_type, target_fvar, depth),
            abstract_fvar(body, target_fvar, depth + 1),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            abstract_fvar(binder_type, target_fvar, depth),
            abstract_fvar(body, target_fvar, depth + 1),
            *binder_info,
        ),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Expr::let_e(
            decl_name.clone(),
            abstract_fvar(type_, target_fvar, depth),
            abstract_fvar(value, target_fvar, depth),
            abstract_fvar(body, target_fvar, depth + 1),
            *non_dep,
        ),
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => Expr::proj(
            struct_name.clone(),
            *idx,
            abstract_fvar(inner, target_fvar, depth),
        ),
        ExprNode::MData { data, expr: inner } => {
            Expr::mdata(data.clone(), abstract_fvar(inner, target_fvar, depth))
        }
        _ => expr.clone(),
    }
}

struct Reifier {
    next_sym: u32,
    fvar_types: BTreeMap<Name, (Name, ReifiedInputKind)>,
    fvar_to_sym: BTreeMap<Name, BitblastSymbol>,
    inputs: Vec<ReifiedInput>,
    total_input_bits: u32,
}

impl Reifier {
    fn new(lctx: &[(FVarId, Name, Expr)]) -> Self {
        let mut fvar_types = BTreeMap::new();
        for (id, name, ty) in lctx {
            if let Some(kind) = parse_input_type(ty) {
                fvar_types.insert(id.0.clone(), (name.clone(), kind));
            }
        }
        Self {
            next_sym: 1,
            fvar_types,
            fvar_to_sym: BTreeMap::new(),
            inputs: Vec::new(),
            total_input_bits: 0,
        }
    }

    fn alloc_input(
        &mut self,
        fvar: FVarId,
        name: Name,
        binder_info: BinderInfo,
        kind: ReifiedInputKind,
        from_forall: bool,
    ) -> Result<BitblastSymbol, ReifyError> {
        if let Some(&sym) = self.fvar_to_sym.get(&fvar.0) {
            return Ok(sym);
        }
        let raw = self.next_sym;
        self.next_sym = self
            .next_sym
            .checked_add(1)
            .ok_or_else(|| ReifyError::UnsupportedGoal("symbol space exhausted".to_owned()))?;
        let sym = BitblastSymbol::new(raw)
            .ok_or_else(|| ReifyError::UnsupportedGoal("zero symbol".to_owned()))?;
        let bits = match kind {
            ReifiedInputKind::Bool => 1,
            ReifiedInputKind::BitVec(w) => w,
        };
        self.total_input_bits = self.total_input_bits.saturating_add(bits);
        self.fvar_types.insert(fvar.0.clone(), (name.clone(), kind));
        self.fvar_to_sym.insert(fvar.0.clone(), sym);
        self.inputs.push(ReifiedInput {
            symbol: sym,
            name,
            binder_info,
            fvar,
            kind,
            from_forall,
        });
        Ok(sym)
    }

    fn reify_prop(&mut self, expr: &Expr) -> Result<BoolExpr, ReifyError> {
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        if let ExprNode::ForallE {
            binder_type, body, ..
        } = cur.node()
        {
            // Non-dependent implication `P -> Q` inside body.
            if !body.has_loose_bvars() {
                let lhs = self.reify_prop(binder_type)?;
                let rhs = self.reify_prop(body)?;
                return Ok(BoolExpr::binary(BoolBinaryOp::Implication, lhs, rhs));
            }
        }
        let (head, args) = decompose_app(cur);
        let Some(hname) = const_name(head) else {
            return Err(ReifyError::UnsupportedGoal(format!(
                "non-constant proposition head: {head:?}"
            )));
        };
        match hname.as_str() {
            "True" if args.is_empty() => Ok(BoolExpr::Constant(true)),
            "False" if args.is_empty() => Ok(BoolExpr::Constant(false)),
            "Not" if args.len() == 1 => Ok(BoolExpr::logical_not(self.reify_prop(args[0])?)),
            "And" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::And,
                self.reify_prop(args[0])?,
                self.reify_prop(args[1])?,
            )),
            "Or" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::Or,
                self.reify_prop(args[0])?,
                self.reify_prop(args[1])?,
            )),
            "Iff" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::Iff,
                self.reify_prop(args[0])?,
                self.reify_prop(args[1])?,
            )),
            "Eq" if args.len() == 3 => {
                let ty = args[0];
                match parse_input_type(ty) {
                    Some(ReifiedInputKind::Bool) => {
                        let l = self.reify_bool(args[1])?;
                        let r = self.reify_bool(args[2])?;
                        Ok(BoolExpr::binary(BoolBinaryOp::Iff, l, r))
                    }
                    Some(ReifiedInputKind::BitVec(w)) => {
                        let l = self.reify_bv(args[1], Some(w))?.0;
                        let r = self.reify_bv(args[2], Some(w))?.0;
                        Ok(BoolExpr::compare(BvComparison::Equal, l, r))
                    }
                    None => Err(ReifyError::UnsupportedGoal(format!(
                        "Eq on non-Bool/BitVec type: {ty:?}"
                    ))),
                }
            }
            "Ne" if args.len() == 3 => {
                let ty = args[0];
                match parse_input_type(ty) {
                    Some(ReifiedInputKind::Bool) => {
                        let l = self.reify_bool(args[1])?;
                        let r = self.reify_bool(args[2])?;
                        Ok(BoolExpr::binary(BoolBinaryOp::Xor, l, r))
                    }
                    Some(ReifiedInputKind::BitVec(w)) => {
                        let l = self.reify_bv(args[1], Some(w))?.0;
                        let r = self.reify_bv(args[2], Some(w))?.0;
                        Ok(BoolExpr::compare(BvComparison::NotEqual, l, r))
                    }
                    None => Err(ReifyError::UnsupportedGoal(format!(
                        "Ne on non-Bool/BitVec type: {ty:?}"
                    ))),
                }
            }
            "LE.le" | "LT.lt" | "GE.ge" | "GT.gt" if args.len() == 4 => {
                let Some(ReifiedInputKind::BitVec(w)) = parse_input_type(args[0]) else {
                    return Err(ReifyError::UnsupportedGoal(format!(
                        "{hname} on non-BitVec type"
                    )));
                };
                let cmp = match hname.as_str() {
                    "LE.le" => BvComparison::UnsignedLessOrEqual,
                    "LT.lt" => BvComparison::UnsignedLessThan,
                    "GE.ge" => BvComparison::UnsignedGreaterOrEqual,
                    _ => BvComparison::UnsignedGreaterThan,
                };
                let l = self.reify_bv(args[2], Some(w))?.0;
                let r = self.reify_bv(args[3], Some(w))?.0;
                Ok(BoolExpr::compare(cmp, l, r))
            }
            "BitVec.le" | "BitVec.lt" if args.len() == 3 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width > u32::MAX".to_owned()))?;
                let cmp = if hname == "BitVec.le" {
                    BvComparison::UnsignedLessOrEqual
                } else {
                    BvComparison::UnsignedLessThan
                };
                let l = self.reify_bv(args[1], Some(w))?.0;
                let r = self.reify_bv(args[2], Some(w))?.0;
                Ok(BoolExpr::compare(cmp, l, r))
            }
            _ => Err(ReifyError::UnsupportedConstant(hname)),
        }
    }

    fn reify_bool(&mut self, expr: &Expr) -> Result<BoolExpr, ReifyError> {
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        if let ExprNode::FVar { id } = cur.node() {
            let (name, kind) = self
                .fvar_types
                .get(&id.0)
                .cloned()
                .ok_or_else(|| ReifyError::UnknownVariable(id.0.to_display_string()))?;
            if kind != ReifiedInputKind::Bool {
                return Err(ReifyError::UnsupportedGoal(format!(
                    "expected Bool variable `{}`",
                    name.to_display_string()
                )));
            }
            let sym = self.alloc_input(id.clone(), name, BinderInfo::Default, kind, false)?;
            return Ok(BoolExpr::Input(sym));
        }

        let (head, args) = decompose_app(cur);
        let Some(hname) = const_name(head) else {
            return Err(ReifyError::UnsupportedGoal(format!(
                "non-constant Bool expression: {head:?}"
            )));
        };
        match hname.as_str() {
            "Bool.true" if args.is_empty() => Ok(BoolExpr::Constant(true)),
            "Bool.false" if args.is_empty() => Ok(BoolExpr::Constant(false)),
            "Bool.not" | "not" if args.len() == 1 => {
                Ok(BoolExpr::logical_not(self.reify_bool(args[0])?))
            }
            "Bool.and" | "and" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::And,
                self.reify_bool(args[0])?,
                self.reify_bool(args[1])?,
            )),
            "Bool.or" | "or" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::Or,
                self.reify_bool(args[0])?,
                self.reify_bool(args[1])?,
            )),
            "Bool.xor" | "xor" if args.len() == 2 => Ok(BoolExpr::binary(
                BoolBinaryOp::Xor,
                self.reify_bool(args[0])?,
                self.reify_bool(args[1])?,
            )),
            "BEq.beq" if args.len() == 4 => match parse_input_type(args[0]) {
                Some(ReifiedInputKind::Bool) => Ok(BoolExpr::binary(
                    BoolBinaryOp::Iff,
                    self.reify_bool(args[2])?,
                    self.reify_bool(args[3])?,
                )),
                Some(ReifiedInputKind::BitVec(w)) => {
                    let l = self.reify_bv(args[2], Some(w))?.0;
                    let r = self.reify_bv(args[3], Some(w))?.0;
                    Ok(BoolExpr::compare(BvComparison::Equal, l, r))
                }
                None => Err(ReifyError::UnsupportedGoal(
                    "BEq.beq on non-Bool/BitVec type".to_owned(),
                )),
            },
            "BitVec.ult" | "BitVec.ule" | "BitVec.slt" | "BitVec.sle" if args.len() == 3 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width > u32::MAX".to_owned()))?;
                let cmp = match hname.as_str() {
                    "BitVec.ult" => BvComparison::UnsignedLessThan,
                    "BitVec.ule" => BvComparison::UnsignedLessOrEqual,
                    "BitVec.slt" => BvComparison::SignedLessThan,
                    _ => BvComparison::SignedLessOrEqual,
                };
                let l = self.reify_bv(args[1], Some(w))?.0;
                let r = self.reify_bv(args[2], Some(w))?.0;
                Ok(BoolExpr::compare(cmp, l, r))
            }
            "decide" | "Decidable.decide" if args.len() == 2 => self.reify_prop(args[0]),
            _ => Err(ReifyError::UnsupportedConstant(hname)),
        }
    }

    fn reify_bv(
        &mut self,
        expr: &Expr,
        expected_width: Option<u32>,
    ) -> Result<(BvExpr, u32), ReifyError> {
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        if let ExprNode::FVar { id } = cur.node() {
            let (name, kind) = self
                .fvar_types
                .get(&id.0)
                .cloned()
                .ok_or_else(|| ReifyError::UnknownVariable(id.0.to_display_string()))?;
            let ReifiedInputKind::BitVec(w) = kind else {
                return Err(ReifyError::UnsupportedGoal(format!(
                    "expected BitVec variable `{}`",
                    name.to_display_string()
                )));
            };
            if let Some(exp) = expected_width
                && exp != w
            {
                return Err(ReifyError::WidthMismatch {
                    expected: exp,
                    actual: w,
                });
            }
            let sym = self.alloc_input(id.clone(), name, BinderInfo::Default, kind, false)?;
            return Ok((BvExpr::input(sym, w), w));
        }

        let (head, args) = decompose_app(cur);
        let Some(hname) = const_name(head) else {
            return Err(ReifyError::UnsupportedGoal(format!(
                "non-constant BitVec expression: {head:?}"
            )));
        };

        let check_w = |actual: u32| -> Result<u32, ReifyError> {
            if let Some(exp) = expected_width
                && exp != actual
            {
                return Err(ReifyError::WidthMismatch {
                    expected: exp,
                    actual,
                });
            }
            Ok(actual)
        };

        match hname.as_str() {
            "OfNat.ofNat" if args.len() == 3 => {
                let Some(ReifiedInputKind::BitVec(w)) = parse_input_type(args[0]) else {
                    return Err(ReifyError::UnsupportedGoal(
                        "OfNat.ofNat on non-BitVec type".to_owned(),
                    ));
                };
                check_w(w)?;
                let val = eval_nat_expr(args[1]).ok_or_else(|| {
                    ReifyError::UnsupportedGoal("non-literal BitVec OfNat".to_owned())
                })?;
                Ok((BvExpr::constant(u128_to_lsb_bits(val, w)), w))
            }
            "BitVec.ofNat" if args.len() == 2 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                check_w(w)?;
                let val = eval_nat_expr(args[1]).ok_or_else(|| {
                    ReifyError::UnsupportedGoal("non-literal BitVec.ofNat".to_owned())
                })?;
                Ok((BvExpr::constant(u128_to_lsb_bits(val, w)), w))
            }
            "BitVec.ofInt" if args.len() == 2 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                check_w(w)?;
                let val = eval_int_expr(args[1]).ok_or_else(|| {
                    ReifyError::UnsupportedGoal("non-literal BitVec.ofInt".to_owned())
                })?;
                Ok((BvExpr::constant(i128_to_lsb_bits(val, w)), w))
            }
            "Complement.complement" | "Neg.neg" if args.len() == 3 => {
                let Some(ReifiedInputKind::BitVec(w)) = parse_input_type(args[0]) else {
                    return Err(ReifyError::UnsupportedGoal(format!(
                        "{hname} on non-BitVec type"
                    )));
                };
                check_w(w)?;
                let (inner, _) = self.reify_bv(args[2], Some(w))?;
                let op = if hname == "Complement.complement" {
                    BvUnaryOp::Not
                } else {
                    BvUnaryOp::Negate
                };
                Ok((BvExpr::unary(op, inner), w))
            }
            "BitVec.not" | "BitVec.neg" if args.len() == 2 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                check_w(w)?;
                let (inner, _) = self.reify_bv(args[1], Some(w))?;
                let op = if hname == "BitVec.not" {
                    BvUnaryOp::Not
                } else {
                    BvUnaryOp::Negate
                };
                Ok((BvExpr::unary(op, inner), w))
            }
            "HAdd.hAdd" | "HSub.hSub" | "HMul.hMul" | "HAnd.hAnd" | "HOr.hOr" | "HXor.hXor"
            | "HDiv.hDiv" | "HMod.hMod"
                if args.len() == 6 =>
            {
                let Some(ReifiedInputKind::BitVec(w)) = parse_input_type(args[2]) else {
                    return Err(ReifyError::UnsupportedGoal(format!(
                        "{hname} on non-BitVec type"
                    )));
                };
                check_w(w)?;
                let (l, _) = self.reify_bv(args[4], Some(w))?;
                let (r, _) = self.reify_bv(args[5], Some(w))?;
                let op = match hname.as_str() {
                    "HAdd.hAdd" => BvBinaryOp::Add,
                    "HSub.hSub" => BvBinaryOp::Subtract,
                    "HMul.hMul" => BvBinaryOp::Multiply,
                    "HAnd.hAnd" => BvBinaryOp::And,
                    "HOr.hOr" => BvBinaryOp::Or,
                    "HXor.hXor" => BvBinaryOp::Xor,
                    "HDiv.hDiv" => BvBinaryOp::UnsignedDivision,
                    _ => BvBinaryOp::UnsignedRemainder,
                };
                Ok((BvExpr::binary(op, l, r), w))
            }
            "BitVec.add" | "BitVec.sub" | "BitVec.mul" | "BitVec.and" | "BitVec.or"
            | "BitVec.xor" | "BitVec.udiv" | "BitVec.umod" | "BitVec.sdiv" | "BitVec.srem"
                if args.len() == 3 =>
            {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                check_w(w)?;
                let (l, _) = self.reify_bv(args[1], Some(w))?;
                let (r, _) = self.reify_bv(args[2], Some(w))?;
                let op = match hname.as_str() {
                    "BitVec.add" => BvBinaryOp::Add,
                    "BitVec.sub" => BvBinaryOp::Subtract,
                    "BitVec.mul" => BvBinaryOp::Multiply,
                    "BitVec.and" => BvBinaryOp::And,
                    "BitVec.or" => BvBinaryOp::Or,
                    "BitVec.xor" => BvBinaryOp::Xor,
                    "BitVec.udiv" => BvBinaryOp::UnsignedDivision,
                    "BitVec.umod" => BvBinaryOp::UnsignedRemainder,
                    "BitVec.sdiv" => BvBinaryOp::SignedDivision,
                    _ => BvBinaryOp::SignedRemainder,
                };
                Ok((BvExpr::binary(op, l, r), w))
            }
            "HShiftLeft.hShiftLeft" | "HShiftRight.hShiftRight" if args.len() == 6 => {
                let Some(ReifiedInputKind::BitVec(w)) = parse_input_type(args[2]) else {
                    return Err(ReifyError::UnsupportedGoal(format!(
                        "{hname} on non-BitVec type"
                    )));
                };
                check_w(w)?;
                let (val, _) = self.reify_bv(args[4], Some(w))?;
                let amt = if let Some(ReifiedInputKind::BitVec(aw)) = parse_input_type(args[1]) {
                    self.reify_bv(args[5], Some(aw))?.0
                } else if let Some(n) = eval_nat_expr(args[5]) {
                    let amt_w = w.max(8);
                    BvExpr::constant(u128_to_lsb_bits(n, amt_w))
                } else {
                    return Err(ReifyError::UnsupportedGoal(
                        "non-constant Nat shift amount".to_owned(),
                    ));
                };
                let op = if hname == "HShiftLeft.hShiftLeft" {
                    BvShiftOp::Left
                } else {
                    BvShiftOp::LogicalRight
                };
                Ok((BvExpr::shift(op, val, amt), w))
            }
            "BitVec.shiftLeft" | "BitVec.ushiftRight" | "BitVec.sshiftRight"
            | "BitVec.rotateLeft" | "BitVec.rotateRight"
                if args.len() == 3 =>
            {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                check_w(w)?;
                let (val, _) = self.reify_bv(args[1], Some(w))?;
                let amt = if let Some(n) = eval_nat_expr(args[2]) {
                    let amt_w = w.max(8);
                    BvExpr::constant(u128_to_lsb_bits(n, amt_w))
                } else {
                    self.reify_bv(args[2], None)?.0
                };
                let op = match hname.as_str() {
                    "BitVec.shiftLeft" => BvShiftOp::Left,
                    "BitVec.ushiftRight" => BvShiftOp::LogicalRight,
                    "BitVec.sshiftRight" => BvShiftOp::ArithmeticRight,
                    "BitVec.rotateLeft" => BvShiftOp::RotateLeft,
                    _ => BvShiftOp::RotateRight,
                };
                Ok((BvExpr::shift(op, val, amt), w))
            }
            "HAppend.hAppend" if args.len() == 6 => {
                let Some(ReifiedInputKind::BitVec(w_hi)) = parse_input_type(args[0]) else {
                    return Err(ReifyError::UnsupportedGoal(
                        "HAppend left not BitVec".to_owned(),
                    ));
                };
                let Some(ReifiedInputKind::BitVec(w_lo)) = parse_input_type(args[1]) else {
                    return Err(ReifyError::UnsupportedGoal(
                        "HAppend right not BitVec".to_owned(),
                    ));
                };
                let total = w_hi
                    .checked_add(w_lo)
                    .ok_or_else(|| ReifyError::UnsupportedWidth("concat overflow".to_owned()))?;
                check_w(total)?;
                let (hi, _) = self.reify_bv(args[4], Some(w_hi))?;
                let (lo, _) = self.reify_bv(args[5], Some(w_lo))?;
                Ok((BvExpr::concat(hi, lo), total))
            }
            "BitVec.append" if args.len() == 4 => {
                let w_hi = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                let w_lo = u32::try_from(
                    eval_nat_expr(args[1])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[1])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                let total = w_hi
                    .checked_add(w_lo)
                    .ok_or_else(|| ReifyError::UnsupportedWidth("concat overflow".to_owned()))?;
                check_w(total)?;
                let (hi, _) = self.reify_bv(args[2], Some(w_hi))?;
                let (lo, _) = self.reify_bv(args[3], Some(w_lo))?;
                Ok((BvExpr::concat(hi, lo), total))
            }
            "BitVec.extractLsb'" if args.len() == 4 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                let start = u32::try_from(
                    eval_nat_expr(args[1])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[1])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("start overflow".to_owned()))?;
                let len = u32::try_from(
                    eval_nat_expr(args[2])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[2])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("len overflow".to_owned()))?;
                check_w(len)?;
                let (inner, _) = self.reify_bv(args[3], Some(w))?;
                Ok((BvExpr::extract(inner, start, len), len))
            }
            "BitVec.setWidth" | "BitVec.zeroExtend" | "BitVec.signExtend" if args.len() == 3 => {
                let w = u32::try_from(
                    eval_nat_expr(args[0])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[0])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("width overflow".to_owned()))?;
                let new_w = u32::try_from(
                    eval_nat_expr(args[1])
                        .ok_or_else(|| ReifyError::UnsupportedWidth(format!("{:?}", args[1])))?,
                )
                .map_err(|_| ReifyError::UnsupportedWidth("new_width overflow".to_owned()))?;
                check_w(new_w)?;
                let (inner, _) = self.reify_bv(args[2], Some(w))?;
                if hname == "BitVec.signExtend" {
                    Ok((BvExpr::sign_extend(inner, new_w), new_w))
                } else {
                    Ok((BvExpr::zero_extend(inner, new_w), new_w))
                }
            }
            _ => Err(ReifyError::UnsupportedConstant(hname)),
        }
    }
}

/// Reify a Lean `Expr` goal (plus optional local context bindings) into a
/// Verdict [`ReifiedGoal`].
pub fn reify_lean_goal(
    lctx: &[(FVarId, Name, Expr)],
    target: &Expr,
) -> Result<ReifiedGoal, ReifyError> {
    let mut reifier = Reifier::new(lctx);
    let mut cur = target.clone();
    let mut synthetic_idx = 0u64;

    // Peel leading universal quantifiers over `Bool` and fixed-width `BitVec w`.
    while let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = cur.node()
    {
        let Some(kind) = parse_input_type(binder_type) else {
            break;
        };
        let bname = binder_name.clone();
        let binfo = *binder_info;
        let next_body = body.clone();
        synthetic_idx += 1;
        let fvar_id = FVarId(Name::from_components([
            "_bv_reify",
            &format!("v{synthetic_idx}"),
        ]));
        reifier.alloc_input(fvar_id.clone(), bname, binfo, kind, true)?;
        let fvar_expr = Expr::fvar(fvar_id);
        cur = instantiate_bvar_at(&next_body, 0, &fvar_expr);
    }

    let proposition = reifier.reify_prop(&cur)?;
    Ok(ReifiedGoal {
        original_target: target.clone(),
        body_expr: cur,
        proposition,
        inputs: reifier.inputs,
        total_input_bits: reifier.total_input_bits,
    })
}

// ---------------------------------------------------------------------------
// Pure zero-axiom kernel proof-term synthesis (after independent LRAT replay!)
// ---------------------------------------------------------------------------

fn const_expr(path: &str, levels: Vec<Level>) -> Expr {
    Expr::const_(Name::from_components(path.split('.')), levels)
}

fn eval_bool_ground(expr: &Expr) -> Option<bool> {
    let (head, args) = decompose_app(expr);
    let hname = const_name(head)?;
    match hname.as_str() {
        "Bool.true" if args.is_empty() => Some(true),
        "Bool.false" if args.is_empty() => Some(false),
        "Bool.not" | "not" if args.len() == 1 => Some(!eval_bool_ground(args[0])?),
        "Bool.and" | "and" if args.len() == 2 => {
            Some(eval_bool_ground(args[0])? && eval_bool_ground(args[1])?)
        }
        "Bool.or" | "or" if args.len() == 2 => {
            Some(eval_bool_ground(args[0])? || eval_bool_ground(args[1])?)
        }
        "Bool.xor" | "xor" if args.len() == 2 => {
            Some(eval_bool_ground(args[0])? ^ eval_bool_ground(args[1])?)
        }
        "BEq.beq"
            if args.len() == 4 && parse_input_type(args[0]) == Some(ReifiedInputKind::Bool) =>
        {
            Some(eval_bool_ground(args[2])? == eval_bool_ground(args[3])?)
        }
        _ => None,
    }
}

fn build_ground_prop_proof(env: &Environment, prop: &Expr) -> Option<Expr> {
    let (head, args) = decompose_app(prop);
    let hname = const_name(head)?;
    match hname.as_str() {
        "True" if args.is_empty() && env.contains(&Name::from_components(["True", "intro"])) => {
            Some(const_expr("True.intro", vec![]))
        }
        "And" if args.len() == 2 && env.contains(&Name::from_components(["And", "intro"])) => {
            let p1 = build_ground_prop_proof(env, args[0])?;
            let p2 = build_ground_prop_proof(env, args[1])?;
            Some(Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::app(const_expr("And.intro", vec![]), args[0].clone()),
                        args[1].clone(),
                    ),
                    p1,
                ),
                p2,
            ))
        }
        "Or" if args.len() == 2 => {
            if let Some(p1) = build_ground_prop_proof(env, args[0])
                && env.contains(&Name::from_components(["Or", "inl"]))
            {
                return Some(Expr::app(
                    Expr::app(
                        Expr::app(const_expr("Or.inl", vec![]), args[0].clone()),
                        args[1].clone(),
                    ),
                    p1,
                ));
            }
            if let Some(p2) = build_ground_prop_proof(env, args[1])
                && env.contains(&Name::from_components(["Or", "inr"]))
            {
                return Some(Expr::app(
                    Expr::app(
                        Expr::app(const_expr("Or.inr", vec![]), args[0].clone()),
                        args[1].clone(),
                    ),
                    p2,
                ));
            }
            None
        }
        "Eq" if args.len() == 3 && env.contains(&Name::from_components(["Eq", "refl"])) => {
            let ty = args[0];
            if parse_input_type(ty) == Some(ReifiedInputKind::Bool) {
                let lv = eval_bool_ground(args[1])?;
                let rv = eval_bool_ground(args[2])?;
                if lv == rv {
                    let val_expr = if lv {
                        const_expr("Bool.true", vec![])
                    } else {
                        const_expr("Bool.false", vec![])
                    };
                    let u1 = Level::one();
                    return Some(Expr::app(
                        Expr::app(const_expr("Eq.refl", vec![u1]), ty.clone()),
                        val_expr,
                    ));
                }
            }
            None
        }
        _ => None,
    }
}

/// Recursively build an explicit `@Bool.casesOn` case-split kernel proof tree
/// over `remaining_binders`. Every leaf is a concrete ground proof term
/// (`@Eq.refl.{1} Bool ...` / `True.intro` / `And.intro` / `Or.inl` / `Or.inr`)
/// checked directly by Crucible K1 with zero extra axioms!
fn build_bool_cases_tree(
    env: &Environment,
    remaining: &[&ReifiedInput],
    current_body: &Expr,
) -> Option<Expr> {
    if remaining.is_empty() {
        return build_ground_prop_proof(env, current_body);
    }
    if !env.contains(&Name::from_components(["Bool", "casesOn"])) {
        return None;
    }
    let first = remaining[0];
    let rest = &remaining[1..];

    let false_expr = const_expr("Bool.false", vec![]);
    let true_expr = const_expr("Bool.true", vec![]);

    let body_false = replace_fvar(current_body, &first.fvar, &false_expr);
    let body_true = replace_fvar(current_body, &first.fvar, &true_expr);

    let proof_false = build_bool_cases_tree(env, rest, &body_false)?;
    let proof_true = build_bool_cases_tree(env, rest, &body_true)?;

    // Build `motive : Bool -> Prop := fun (x : Bool) => <remaining ∀s>, current_body[first := x]`
    let mut motive_inner = current_body.clone();
    for inp in rest.iter().rev() {
        let abs = abstract_fvar(&motive_inner, &inp.fvar, 0);
        motive_inner = Expr::forall_e(
            inp.name.clone(),
            const_expr("Bool", vec![]),
            abs,
            inp.binder_info,
        );
    }
    let motive = Expr::lam(
        first.name.clone(),
        const_expr("Bool", vec![]),
        abstract_fvar(&motive_inner, &first.fvar, 0),
        BinderInfo::Default,
    );

    // `@Bool.casesOn.{0} motive (FVar first) proof_false proof_true`
    let cases = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(const_expr("Bool.casesOn", vec![Level::zero()]), motive),
                Expr::fvar(first.fvar.clone()),
            ),
            proof_false,
        ),
        proof_true,
    );

    // Wrap in `fun (first : Bool) => ...`
    Some(Expr::lam(
        first.name.clone(),
        const_expr("Bool", vec![]),
        abstract_fvar(&cases, &first.fvar, 0),
        first.binder_info,
    ))
}

/// Synthesize a direct zero-axiom kernel proof term for `goal` strictly AFTER
/// Verdict's independent streaming checker verified `receipt`.
pub fn synthesize_kernel_proof(
    env: &Environment,
    goal: &ReifiedGoal,
    _verified_receipt: &ProofCheckReceipt,
) -> Option<Expr> {
    if !goal.supports_direct_bool_cases_proof() {
        return None;
    }
    let forall_binders: Vec<&ReifiedInput> =
        goal.inputs.iter().filter(|inp| inp.from_forall).collect();
    // If there are free non-forall Bool variables in `lctx`, we can still case-split them
    // directly with `Bool.casesOn` without wrapping in `lam`!
    if goal.inputs.iter().all(|inp| inp.from_forall) {
        return build_bool_cases_tree(env, &forall_binders, &goal.body_expr);
    }
    None
}

/// Mutable callback over the raw canonical proof bytes, run before they are checked.
pub type ProofBytesHook<'a> = &'a mut dyn FnMut(&mut Vec<u8>);

/// Execute the full FL-INV-06 `bv_decide` pipeline on a Lean `Expr` goal:
///
/// 1. Reify `target` (`Expr` -> `BoolExpr` / `BvExpr` covering all 41 ops).
/// 2. Bitblast `¬proposition` under `limits.bitblast`.
/// 3. Solve with Verdict's owned CDCL solver (zero CaDiCaL binary!).
/// 4. On SAT -> return independently verified [`BvDecideCounterexample`].
/// 5. On UNSAT -> pass the raw canonical proof bytes through optional
///    `proof_bytes_hook` (for FL-INV-06 tamper drills!), then independently
///    verify via [`check_unsat_streams`]. Any refusal halts with ZERO proof!
/// 6. If direct zero-axiom kernel proof synthesis applies, run Crucible K1
///    via [`check_reflected_theorem`] and return the K1-checked candidate!
// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: reified-goal-bv-decide
#[allow(clippy::too_many_arguments)]
pub fn bv_decide_expr_with_hook(
    env: &Environment,
    lctx: &[(FVarId, Name, Expr)],
    theorem_name: Name,
    level_params: Vec<Name>,
    target: &Expr,
    mode: Mode,
    reproducibility: ReproducibilityProfile,
    limits: BvDecideLimits,
    proof_bytes_hook: Option<ProofBytesHook<'_>>,
) -> BvDecideExprOutcome {
    let reified = match reify_lean_goal(lctx, target) {
        Ok(r) => r,
        Err(err) => return BvDecideExprOutcome::Refused(err.to_string()),
    };

    let negated = BoolExpr::logical_not(reified.proposition.clone());
    let artifact = match bitblast(&negated, limits.bitblast) {
        BitblastOutcome::Complete(art) => art,
        BitblastOutcome::Refused(BitblastRefusal::UnsupportedConstruct {
            construct,
            reason_code,
        }) => {
            return BvDecideExprOutcome::Refused(format!(
                "unsupported bitblast construct {construct:?} ({reason_code})"
            ));
        }
        BitblastOutcome::Refused(refusal) => {
            return BvDecideExprOutcome::Refused(format!("bitblast refused: {refusal:?}"));
        }
        BitblastOutcome::Inconclusive(inc) => {
            return BvDecideExprOutcome::Inconclusive(format!("bitblast inconclusive: {inc:?}"));
        }
        BitblastOutcome::InternalFault(fault) => {
            return BvDecideExprOutcome::Inconclusive(format!("bitblast fault: {fault:?}"));
        }
    };

    let cnf_bytes = artifact.cnf().to_canonical_bytes();
    let solved = solve(artifact.cnf(), limits.solver);
    match solved {
        SolverOutcome::Sat {
            artifact: checked_sat,
            statistics: stats,
        } => {
            let model_bytes = checked_sat.model_bytes().to_vec();
            let decoded_model = match crate::SatModel::from_canonical_bytes(
                &model_bytes,
                SchemaLimits::default(),
            ) {
                Ok(m) => m,
                Err(e) => {
                    return BvDecideExprOutcome::Inconclusive(format!(
                        "counterexample model decode error: {e}"
                    ));
                }
            };
            let mut assignments = Vec::with_capacity(artifact.inputs().len());
            for binding in artifact.inputs() {
                let value = match binding.kind() {
                    crate::BitblastInputKind::Boolean => {
                        let var = binding.variables_lsb_first()[0];
                        let bit = decoded_model
                            .assignments()
                            .binary_search_by_key(&var, |a| a.variable())
                            .ok()
                            .map(|idx| decoded_model.assignments()[idx].value())
                            .unwrap_or(false);
                        crate::BvDecideInputValue::Boolean(bit)
                    }
                    crate::BitblastInputKind::Bitvector { .. } => {
                        let bits: Vec<bool> = binding
                            .variables_lsb_first()
                            .iter()
                            .map(|var| {
                                decoded_model
                                    .assignments()
                                    .binary_search_by_key(var, |a| a.variable())
                                    .ok()
                                    .map(|idx| decoded_model.assignments()[idx].value())
                                    .unwrap_or(false)
                            })
                            .collect();
                        crate::BvDecideInputValue::Bitvector(bits.into_boxed_slice())
                    }
                };
                assignments.push(crate::bv_decide::make_input_assignment(
                    binding.symbol(),
                    value,
                ));
            }
            let cex = crate::bv_decide::make_counterexample(
                cnf_bytes.into_boxed_slice(),
                model_bytes.into_boxed_slice(),
                assignments.into_boxed_slice(),
                BvDecideTelemetry {
                    bitblast: artifact.facts(),
                    solver: stats,
                    proof_checker_work_units: None,
                },
            );
            let formatted = reified.format_counterexample(&cex);
            BvDecideExprOutcome::Counterexample {
                counterexample: cex,
                formatted,
            }
        }
        SolverOutcome::Unsat {
            artifact: checked_unsat,
            statistics: stats,
        } => {
            let mut proof_bytes = checked_unsat.proof_bytes().to_vec();
            if let Some(hook) = proof_bytes_hook {
                hook(&mut proof_bytes);
            }

            // FL-INV-06 MANDATORY INDEPENDENT CHECKER REPLAY BEFORE ANY PROOF TERM!
            let receipt = match check_unsat_streams(
                &cnf_bytes[..],
                &proof_bytes[..],
                limits.reflection.proof,
            ) {
                ProofCheckOutcome::Verified(r) => r,
                ProofCheckOutcome::Refused(refusal) => {
                    return BvDecideExprOutcome::Refused(format!(
                        "independent LRAT/RUP/Resolution proof checker refused certificate: {refusal:?}"
                    ));
                }
                ProofCheckOutcome::Inconclusive(inc) => {
                    return BvDecideExprOutcome::Inconclusive(format!(
                        "proof checker inconclusive: {inc:?}"
                    ));
                }
                ProofCheckOutcome::InternalFault(fault) => {
                    return BvDecideExprOutcome::Inconclusive(format!(
                        "proof checker fault: {fault:?}"
                    ));
                }
            };

            let telemetry = BvDecideTelemetry {
                bitblast: artifact.facts(),
                solver: stats,
                proof_checker_work_units: Some(receipt.work_units),
            };

            let direct_proof = synthesize_kernel_proof(env, &reified, &receipt);
            let direct_kernel_candidate = if let Some(ref proof_term) = direct_proof {
                let provenance = ReflectedTheoremProvenance::new(mode, reproducibility);
                let reflected_art = match ReflectedTheoremArtifact::from_bitblast_unsat(
                    artifact,
                    checked_unsat,
                    theorem_name,
                    level_params,
                    target.clone(),
                    proof_term.clone(),
                    provenance,
                ) {
                    Ok(a) => a,
                    Err(e) => {
                        return BvDecideExprOutcome::Refused(format!(
                            "reflection artifact error: {e:?}"
                        ));
                    }
                };
                match check_reflected_theorem(env, reflected_art, limits.reflection, None) {
                    ReflectedTheoremOutcome::Checked(cand) => Some(cand),
                    ReflectedTheoremOutcome::Refused(refusal) => {
                        return BvDecideExprOutcome::Refused(format!(
                            "Crucible K1 refused synthesized bv_decide proof: {refusal:?}"
                        ));
                    }
                    ReflectedTheoremOutcome::Inconclusive(inc) => {
                        return BvDecideExprOutcome::Inconclusive(format!(
                            "Crucible K1 inconclusive: {inc:?}"
                        ));
                    }
                    ReflectedTheoremOutcome::InternalFault(fault) => {
                        return BvDecideExprOutcome::Inconclusive(format!(
                            "Crucible K1 fault: {fault:?}"
                        ));
                    }
                }
            } else {
                None
            };

            BvDecideExprOutcome::Proved {
                receipt,
                proof_bytes,
                cnf_bytes,
                telemetry,
                direct_proof,
                direct_kernel_candidate,
            }
        }
        SolverOutcome::Inconclusive { cause: inc, .. } => {
            BvDecideExprOutcome::Inconclusive(format!("CDCL solver inconclusive: {inc:?}"))
        }
        SolverOutcome::InternalFault { fault, .. } => {
            BvDecideExprOutcome::Inconclusive(format!("CDCL solver fault: {fault:?}"))
        }
    }
}

/// Convenience entry point for production callers (no tamper hook).
#[expect(
    clippy::too_many_arguments,
    reason = "same positional inputs as `bv_decide_expr_with_hook`, without the hook"
)]
pub fn bv_decide_expr(
    env: &Environment,
    lctx: &[(FVarId, Name, Expr)],
    theorem_name: Name,
    level_params: Vec<Name>,
    target: &Expr,
    mode: Mode,
    reproducibility: ReproducibilityProfile,
    limits: BvDecideLimits,
) -> BvDecideExprOutcome {
    bv_decide_expr_with_hook(
        env,
        lctx,
        theorem_name,
        level_params,
        target,
        mode,
        reproducibility,
        limits,
        None,
    )
}

/// Silence unused import warning when only `ProofCheckLimits`/`ProofRefusal`/`BitblastLimits` are referenced by callers.
const _: Option<(BitblastLimits, ProofCheckLimits, ProofRefusal)> = None;
