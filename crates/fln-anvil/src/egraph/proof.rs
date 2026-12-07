//! Pure `Init.Prelude` Lean `Expr` proof-term synthesis from verified
//! [`EGraphCertificate`]s (FL-INV-06, §12.3).
//!
//! Synthesized terms use ONLY `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`,
//! `congr`, and the caller-supplied rule `proof_head` expressions. They carry
//! zero kernel admission authority and must pass Crucible K1 and `fln-checker`
//! via ordinary declaration checking (`fln::Engine::admit_declaration`).

use std::collections::BTreeMap;
use std::fmt;

use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::name::Name;

use super::certificate::{EGraphCertificate, EGraphCertificateError, EGraphStep, replay_internal};
use super::{EGraphLimits, EGraphMeter, EGraphRule, GroundTerm};

/// A closed Lean type together with the universe level `u` such that `ty : Sort u`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedExpr {
    pub ty: Expr,
    pub level: Level,
}

impl TypedExpr {
    pub fn new(ty: Expr, level: Level) -> Self {
        Self { ty, level }
    }
}

/// Non-dependent curried signature for one symbol head in an e-graph ground term:
/// `head : arg_types[0] → arg_types[1] → ... → arg_types[n-1] → return_type`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolSignature {
    pub head: Expr,
    pub arg_types: Vec<TypedExpr>,
    pub return_type: TypedExpr,
}

impl SymbolSignature {
    /// Zero-argument constant or local variable `head : ty` (`ty : Sort level`).
    pub fn atom(head: Expr, ty: Expr, level: Level) -> Self {
        Self {
            head,
            arg_types: Vec::new(),
            return_type: TypedExpr::new(ty, level),
        }
    }

    /// Function symbol `head : arg_types... → return_type`.
    pub fn function(head: Expr, arg_types: Vec<TypedExpr>, return_type: TypedExpr) -> Self {
        Self {
            head,
            arg_types,
            return_type,
        }
    }
}

/// Synthesized untrusted Lean equality proof candidate (`proof : Eq.{level} ty lhs rhs`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynthesizedEGraphProof {
    pub lhs: Expr,
    pub rhs: Expr,
    pub ty: Expr,
    pub level: Level,
    pub eq_prop: Expr,
    pub proof: Expr,
}

/// Typed failure during proof-term synthesis from an [`EGraphCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EGraphProofError {
    Certificate(EGraphCertificateError),
    UnknownSymbol(Name),
    ArityMismatch {
        symbol: Name,
        expected: usize,
        actual: usize,
    },
    TypeMismatch {
        context: &'static str,
    },
    OpenSignatureType(Name),
    MissingRuleProof {
        rule_index: u32,
        rule_name: Name,
    },
    LevelTooDeep,
}

impl fmt::Display for EGraphProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Certificate(err) => write!(f, "e-graph certificate error: {err}"),
            Self::UnknownSymbol(name) => write!(f, "missing symbol signature for {name:?}"),
            Self::ArityMismatch {
                symbol,
                expected,
                actual,
            } => write!(
                f,
                "symbol {symbol:?} arity mismatch: expected {expected}, got {actual}"
            ),
            Self::TypeMismatch { context } => {
                write!(f, "e-graph proof synthesis type mismatch ({context})")
            }
            Self::OpenSignatureType(name) => {
                write!(
                    f,
                    "symbol {name:?} signature contains loose bound variables"
                )
            }
            Self::MissingRuleProof {
                rule_index,
                rule_name,
            } => write!(
                f,
                "e-graph rule #{rule_index} ({rule_name:?}) has no Lean proof_head"
            ),
            Self::LevelTooDeep => write!(f, "universe level depth limit exceeded"),
        }
    }
}

pub(crate) fn eq_prop_expr(level: &Level, ty: &Expr, lhs: &Expr, rhs: &Expr) -> Expr {
    let eq = Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]);
    Expr::app(
        Expr::app(Expr::app(eq, ty.clone()), lhs.clone()),
        rhs.clone(),
    )
}

pub(crate) fn eq_refl_expr(level: &Level, ty: &Expr, term: &Expr) -> Expr {
    let refl = Expr::const_(Name::from_components(["Eq", "refl"]), vec![level.clone()]);
    Expr::app(Expr::app(refl, ty.clone()), term.clone())
}

pub(crate) fn eq_symm_expr(level: &Level, ty: &Expr, a: &Expr, b: &Expr, proof: Expr) -> Expr {
    let symm = Expr::const_(Name::from_components(["Eq", "symm"]), vec![level.clone()]);
    Expr::app(
        Expr::app(Expr::app(Expr::app(symm, ty.clone()), a.clone()), b.clone()),
        proof,
    )
}

pub(crate) fn eq_trans_expr(
    level: &Level,
    ty: &Expr,
    a: &Expr,
    b: &Expr,
    c: &Expr,
    left: Expr,
    right: Expr,
) -> Expr {
    let trans = Expr::const_(Name::from_components(["Eq", "trans"]), vec![level.clone()]);
    Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(Expr::app(trans, ty.clone()), a.clone()),
                    b.clone(),
                ),
                c.clone(),
            ),
            left,
        ),
        right,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn congr_arg_expr(
    u: &Level,
    v: &Level,
    alpha: &Expr,
    beta: &Expr,
    a1: &Expr,
    a2: &Expr,
    f: &Expr,
    h: Expr,
) -> Expr {
    let ca = Expr::const_(
        Name::from_components(["congrArg"]),
        vec![u.clone(), v.clone()],
    );
    Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(Expr::app(ca, alpha.clone()), beta.clone()),
                    a1.clone(),
                ),
                a2.clone(),
            ),
            f.clone(),
        ),
        h,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn congr_expr(
    u: &Level,
    v: &Level,
    alpha: &Expr,
    beta: &Expr,
    f1: &Expr,
    f2: &Expr,
    a1: &Expr,
    a2: &Expr,
    hf: Expr,
    ha: Expr,
) -> Expr {
    let cg = Expr::const_(Name::from_components(["congr"]), vec![u.clone(), v.clone()]);
    Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::app(Expr::app(cg, alpha.clone()), beta.clone()),
                            f1.clone(),
                        ),
                        f2.clone(),
                    ),
                    a1.clone(),
                ),
                a2.clone(),
            ),
            hf,
        ),
        ha,
    )
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: egraph-certificate-proof-synthesize
/// Verify `certificate` against `(rules, expected_lhs, expected_rhs)` and
/// synthesize an untrusted pure-`Init.Prelude` Lean `Expr` proof term for
/// `expected_lhs = expected_rhs`.
pub fn synthesize_proof(
    rules: &[EGraphRule],
    signatures: &BTreeMap<Name, SymbolSignature>,
    expected_lhs: &GroundTerm,
    expected_rhs: &GroundTerm,
    certificate: &EGraphCertificate,
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<SynthesizedEGraphProof, EGraphProofError> {
    let mut meter = EGraphMeter::new(limits, cancel);
    let replayed = replay_internal(rules, expected_lhs, expected_rhs, certificate, &mut meter)
        .map_err(EGraphProofError::Certificate)?;

    // Validate signatures have no loose bound variables (required for non-dependent arrows).
    for (name, sig) in signatures {
        meter
            .tick(1)
            .map_err(|e| EGraphProofError::Certificate(e.into()))?;
        if sig.return_type.ty.has_loose_bvars()
            || sig.arg_types.iter().any(|arg| arg.ty.has_loose_bvars())
        {
            return Err(EGraphProofError::OpenSignatureType(name.clone()));
        }
    }

    // Lift every canonical term in `replayed.pool` bottom-up into `(Expr, TypedExpr)`.
    let mut lifted: Vec<(Expr, TypedExpr)> = Vec::with_capacity(replayed.pool.nodes.len());
    for node in &replayed.pool.nodes {
        meter
            .tick(1)
            .map_err(|e| EGraphProofError::Certificate(e.into()))?;
        let Some(sig) = signatures.get(&node.head) else {
            return Err(EGraphProofError::UnknownSymbol(node.head.clone()));
        };
        if node.args.len() != sig.arg_types.len() {
            return Err(EGraphProofError::ArityMismatch {
                symbol: node.head.clone(),
                expected: sig.arg_types.len(),
                actual: node.args.len(),
            });
        }
        let mut expr = sig.head.clone();
        for (&arg_id, param_ty) in node.args.iter().zip(sig.arg_types.iter()) {
            let (arg_expr, arg_ty) = &lifted[arg_id as usize];
            if arg_ty != param_ty {
                return Err(EGraphProofError::TypeMismatch {
                    context: "argument type",
                });
            }
            expr = Expr::app(expr, arg_expr.clone());
        }
        lifted.push((expr, sig.return_type.clone()));
    }

    // Replay proof steps bottom-up into Lean proof terms.
    let mut step_proofs: Vec<Expr> = Vec::with_capacity(certificate.steps.len());
    for (idx, step) in certificate.steps.iter().enumerate() {
        meter
            .tick(1)
            .map_err(|e| EGraphProofError::Certificate(e.into()))?;
        let (lhs_id, rhs_id) = replayed.step_endpoints[idx];
        let (lhs_expr, lhs_ty) = &lifted[lhs_id as usize];
        let (_, rhs_ty) = &lifted[rhs_id as usize];
        if lhs_ty != rhs_ty {
            return Err(EGraphProofError::TypeMismatch {
                context: "step endpoints",
            });
        }

        let proof = match step {
            EGraphStep::Refl { .. } => eq_refl_expr(&lhs_ty.level, &lhs_ty.ty, lhs_expr),
            EGraphStep::Rule {
                rule_index,
                substitution,
            } => {
                let rule = &rules[*rule_index as usize];
                let Some(head) = rule.proof_head.as_ref() else {
                    return Err(EGraphProofError::MissingRuleProof {
                        rule_index: *rule_index,
                        rule_name: rule.name.clone(),
                    });
                };
                let mut acc = head.clone();
                for &cert_tid in substitution {
                    let canon_id = replayed.cert_to_canon[cert_tid as usize];
                    acc = Expr::app(acc, lifted[canon_id as usize].0.clone());
                }
                acc
            }
            EGraphStep::Symm { step: parent } => {
                let (pl_id, pr_id) = replayed.step_endpoints[*parent as usize];
                let (pl_expr, pl_ty) = &lifted[pl_id as usize];
                let (pr_expr, _) = &lifted[pr_id as usize];
                eq_symm_expr(
                    &pl_ty.level,
                    &pl_ty.ty,
                    pl_expr,
                    pr_expr,
                    step_proofs[*parent as usize].clone(),
                )
            }
            EGraphStep::Trans { left, right } => {
                let (a_id, b_id) = replayed.step_endpoints[*left as usize];
                let (_, c_id) = replayed.step_endpoints[*right as usize];
                let (a_expr, ty) = &lifted[a_id as usize];
                let (b_expr, _) = &lifted[b_id as usize];
                let (c_expr, _) = &lifted[c_id as usize];
                eq_trans_expr(
                    &ty.level,
                    &ty.ty,
                    a_expr,
                    b_expr,
                    c_expr,
                    step_proofs[*left as usize].clone(),
                    step_proofs[*right as usize].clone(),
                )
            }
            EGraphStep::Congr { head, args } => {
                let Some(sig) = signatures.get(head) else {
                    return Err(EGraphProofError::UnknownSymbol(head.clone()));
                };
                if args.len() != sig.arg_types.len() {
                    return Err(EGraphProofError::ArityMismatch {
                        symbol: head.clone(),
                        expected: sig.arg_types.len(),
                        actual: args.len(),
                    });
                }
                if args.is_empty() {
                    eq_refl_expr(&sig.return_type.level, &sig.return_type.ty, &sig.head)
                } else {
                    // Precompute suffix return types `R_{i+1} : Sort v_{i+1}` for i = 0..n.
                    let n = args.len();
                    let mut suffix_types: Vec<TypedExpr> = vec![sig.return_type.clone(); n + 1];
                    for i in (0..n).rev() {
                        let arg_ty = &sig.arg_types[i];
                        let next = &suffix_types[i + 1];
                        let arrow_ty = Expr::forall_e(
                            Name::anonymous(),
                            arg_ty.ty.clone(),
                            next.ty.clone(),
                            BinderInfo::Default,
                        );
                        let arrow_level = Level::imax(arg_ty.level.clone(), next.level.clone())
                            .map_err(|_| EGraphProofError::LevelTooDeep)?;
                        suffix_types[i] = TypedExpr::new(arrow_ty, arrow_level);
                    }

                    let mut cur_lhs = sig.head.clone();
                    let mut cur_rhs = sig.head.clone();
                    let mut cur_proof: Option<Expr> = None;

                    for (i, &arg_step) in args.iter().enumerate() {
                        let (al_id, ar_id) = replayed.step_endpoints[arg_step as usize];
                        let (al_expr, al_ty) = &lifted[al_id as usize];
                        let (ar_expr, ar_ty) = &lifted[ar_id as usize];
                        let param_ty = &sig.arg_types[i];
                        if al_ty != param_ty || ar_ty != param_ty {
                            return Err(EGraphProofError::TypeMismatch {
                                context: "congruence argument",
                            });
                        }
                        let rest_ty = &suffix_types[i + 1];
                        let arg_is_refl = al_id == ar_id;
                        cur_proof = match (cur_proof, arg_is_refl) {
                            (None, true) => None,
                            (None, false) => Some(congr_arg_expr(
                                &param_ty.level,
                                &rest_ty.level,
                                &param_ty.ty,
                                &rest_ty.ty,
                                al_expr,
                                ar_expr,
                                &cur_lhs,
                                step_proofs[arg_step as usize].clone(),
                            )),
                            (Some(hf), true) => {
                                let ha = eq_refl_expr(&param_ty.level, &param_ty.ty, al_expr);
                                Some(congr_expr(
                                    &param_ty.level,
                                    &rest_ty.level,
                                    &param_ty.ty,
                                    &rest_ty.ty,
                                    &cur_lhs,
                                    &cur_rhs,
                                    al_expr,
                                    ar_expr,
                                    hf,
                                    ha,
                                ))
                            }
                            (Some(hf), false) => Some(congr_expr(
                                &param_ty.level,
                                &rest_ty.level,
                                &param_ty.ty,
                                &rest_ty.ty,
                                &cur_lhs,
                                &cur_rhs,
                                al_expr,
                                ar_expr,
                                hf,
                                step_proofs[arg_step as usize].clone(),
                            )),
                        };
                        cur_lhs = Expr::app(cur_lhs, al_expr.clone());
                        cur_rhs = Expr::app(cur_rhs, ar_expr.clone());
                    }

                    cur_proof.unwrap_or_else(|| {
                        eq_refl_expr(&sig.return_type.level, &sig.return_type.ty, &cur_lhs)
                    })
                }
            }
        };

        step_proofs.push(proof);
    }

    let (lhs_expr, ty) = &lifted[replayed.conclusion_lhs as usize];
    let (rhs_expr, rhs_ty) = &lifted[replayed.conclusion_rhs as usize];
    if ty != rhs_ty {
        return Err(EGraphProofError::TypeMismatch {
            context: "conclusion endpoints",
        });
    }
    let proof = step_proofs[certificate.conclusion as usize].clone();
    let eq_prop = eq_prop_expr(&ty.level, &ty.ty, lhs_expr, rhs_expr);

    Ok(SynthesizedEGraphProof {
        lhs: lhs_expr.clone(),
        rhs: rhs_expr.clone(),
        ty: ty.ty.clone(),
        level: ty.level.clone(),
        eq_prop,
        proof,
    })
}
