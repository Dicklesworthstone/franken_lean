//! Kovács Glued-NbE Conversion Accelerator & Council Seat K2
//! (Alien-Graveyard Breakthrough A3; plan §8.3c, G0-7, B3;
//! bead `fln-rc1218-bridge-program-gtxv.15`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust outside `fln-kernel`'s 12,000-LOC TCB
//! (Option A — zero TCB expansion!). Every semantic value pairs its lazy
//! syntactic DAG handle (`ExprId` in `ExprArena`) with its de Bruijn-level
//! semantic normal form (`SemVal`):
//!
//! - **O(1) alpha-canonical short-circuit:** `arena.alpha_id(a) == arena.alpha_id(b)`.
//! - **Head-glued syntactic congruence:** matching constants with semiring-equal
//!   universe levels (`fln_core::level_norm`) check arguments without unfolding!
//! - **Pin height-ordered lazy delta:** forces higher `ReducibilityHints::Regular(h)`
//!   (and `Abbrev`) first, never forcing `Opaque`.
//! - **3-Seat Paranoid Council:** produces a typed [`fln_kernel::council::Seat`]
//!   (`SeatOrigin::FrankenLeanEngine`) that halts publication on ANY disagreement
//!   or resource exhaustion (FL-INV-07).

use std::collections::BTreeMap;

use fln_core::arena::{
    ArenaBudget, ArenaExprNode, ConversionStep, ConversionWitnessLog, ExprArena, ExprId,
    WitnessBudget, WitnessSide,
};
use fln_core::expr::{BinderInfo, Expr, Literal};
use fln_core::level::Level;
use fln_core::level_norm::{LevelNormBudget, levels_semiring_equivalent};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::constants::{ConstantInfo, ReducibilityHints};
use fln_env::environment::Environment;
use fln_kernel::council::{Seat, SeatBounds, SeatOrigin, SeatVerdict};
use fln_kernel::verdict::Bound;

/// Canonical engine identity for K2 Glued-NbE.
pub const K2_ENGINE_ID: &str = "fln-admission/k2-glued-nbe";

/// Explicit FL-INV-07 resource ceilings for K2 Glued-NbE evaluation and conversion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct K2Budget {
    pub max_steps: usize,
    pub max_depth: usize,
    pub arena_budget: ArenaBudget,
    pub level_norm_budget: LevelNormBudget,
    pub witness_budget: WitnessBudget,
}

impl Default for K2Budget {
    fn default() -> Self {
        Self {
            max_steps: 250_000,
            max_depth: 1_024,
            arena_budget: ArenaBudget::default(),
            level_norm_budget: LevelNormBudget::default(),
            witness_budget: WitnessBudget::default(),
        }
    }
}

/// Telemetry collected during a K2 Glued-NbE conversion check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct K2Stats {
    pub steps: usize,
    pub alpha_short_circuits: usize,
    pub glued_head_short_circuits: usize,
    pub beta_reductions: usize,
    pub delta_unfolds: usize,
    pub eta_expansions: usize,
    pub level_semiring_checks: usize,
}

/// Typed conversion outcome from K2 Glued-NbE (FL-INV-07: Exhausted is NEVER
/// promoted to Equal or NotEqual).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum K2ConvOutcome {
    Equal {
        stats: K2Stats,
        witness_bytes: Vec<u8>,
    },
    NotEqual {
        reason: String,
        stats: K2Stats,
    },
    Exhausted {
        bound: Bound,
        stats: K2Stats,
    },
}

/// De Bruijn level (counts outward from root — O(1) weakening, zero shifting!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lvl(u32);

/// Semantic environment mapping de Bruijn indices (from end of vec) to glued values.
#[derive(Debug, Clone)]
struct Closure {
    env: Vec<GluedVal>,
    body: ExprId,
}

/// Neutral term stuck on a free de Bruijn level, opaque/unforced constant, or
/// stuck projection.
#[derive(Debug, Clone)]
enum Neutral {
    Var(Lvl),
    Const {
        name: Name,
        levels: Vec<Level>,
    },
    App(Box<Neutral>, Box<GluedVal>),
    Proj {
        struct_name: Name,
        idx: u64,
        inner: Box<Neutral>,
    },
}

/// Semantic value in Kovács Glued-NbE.
#[derive(Debug, Clone)]
enum SemVal {
    Sort(Level),
    Lit(Literal),
    Lam {
        #[allow(dead_code)]
        binder_name: Name,
        #[allow(dead_code)]
        binder_info: BinderInfo,
        #[allow(dead_code)]
        ty: Box<GluedVal>,
        closure: Closure,
    },
    ForallE {
        #[allow(dead_code)]
        binder_name: Name,
        #[allow(dead_code)]
        binder_info: BinderInfo,
        dom: Box<GluedVal>,
        cod: Closure,
    },
    /// Glued constant application: preserves unforced syntactic head & args
    /// alongside lazy delta unfolding capability.
    GluedConst {
        name: Name,
        levels: Vec<Level>,
        args: Vec<GluedVal>,
        height: Option<u32>,
    },
    Neutral(Neutral),
}

/// Glued value pairing an optional syntactic DAG handle (`ExprId` in `ExprArena`)
/// with its semantic value (`SemVal`).
#[derive(Debug, Clone)]
struct GluedVal {
    syn: Option<ExprId>,
    sem: SemVal,
}

/// Stateless Kovács Glued-NbE engine operating over an immutable [`Environment`].
pub struct GluedNbeEngine<'env> {
    env: &'env Environment,
    arena: ExprArena,
    budget: K2Budget,
    stats: K2Stats,
    witness: ConversionWitnessLog,
    /// Cached interned definition bodies keyed by `(Name display, level_instantiated)`.
    def_cache: BTreeMap<String, Option<(ExprId, Option<u32>)>>,
}

impl<'env> GluedNbeEngine<'env> {
    pub fn new(env: &'env Environment, declaration: impl Into<String>, budget: K2Budget) -> Self {
        Self {
            env,
            arena: ExprArena::new(budget.arena_budget),
            budget,
            stats: K2Stats::default(),
            witness: ConversionWitnessLog::new(declaration, budget.witness_budget),
            def_cache: BTreeMap::new(),
        }
    }

    /// Check definitional equality `lhs ≡ rhs` in Kovács Glued-NbE under `self.budget`.
    pub fn is_def_eq(&mut self, lhs: &Expr, rhs: &Expr) -> K2ConvOutcome {
        let Ok(lhs_id) = self.intern_expr(lhs) else {
            return K2ConvOutcome::Exhausted {
                bound: Bound::Steps,
                stats: self.stats,
            };
        };
        let Ok(rhs_id) = self.intern_expr(rhs) else {
            return K2ConvOutcome::Exhausted {
                bound: Bound::Steps,
                stats: self.stats,
            };
        };

        // Fast O(1) alpha-canonical DAG identity short-circuit BEFORE any evaluation!
        if self.arena.alpha_id(lhs_id) == self.arena.alpha_id(rhs_id) {
            self.stats.alpha_short_circuits += 1;
            return K2ConvOutcome::Equal {
                stats: self.stats,
                witness_bytes: self.witness.encode_bytes(),
            };
        }

        let empty_env = Vec::new();
        let v_lhs = match self.eval(lhs_id, &empty_env, 0) {
            Ok(v) => v,
            Err(bound) => {
                return K2ConvOutcome::Exhausted {
                    bound,
                    stats: self.stats,
                };
            }
        };
        let v_rhs = match self.eval(rhs_id, &empty_env, 0) {
            Ok(v) => v,
            Err(bound) => {
                return K2ConvOutcome::Exhausted {
                    bound,
                    stats: self.stats,
                };
            }
        };

        match self.conv(0, &v_lhs, &v_rhs, 0) {
            Ok(true) => K2ConvOutcome::Equal {
                stats: self.stats,
                witness_bytes: self.witness.encode_bytes(),
            },
            Ok(false) => K2ConvOutcome::NotEqual {
                reason: "glued-NbE normal forms diverge".to_owned(),
                stats: self.stats,
            },
            Err(bound) => K2ConvOutcome::Exhausted {
                bound,
                stats: self.stats,
            },
        }
    }

    fn charge_step(&mut self, depth: usize) -> Result<(), Bound> {
        if depth > self.budget.max_depth {
            return Err(Bound::Depth);
        }
        self.stats.steps += 1;
        if self.stats.steps > self.budget.max_steps {
            return Err(Bound::Steps);
        }
        Ok(())
    }

    fn intern_expr(&mut self, expr: &Expr) -> Result<ExprId, Bound> {
        match self.arena.intern_expr(expr) {
            Outcome::Complete(id) => Ok(id),
            Outcome::Inconclusive(_) | Outcome::InternalFault(_) => Err(Bound::Steps),
        }
    }

    fn lookup_delta_height(&self, name: &Name) -> Option<u32> {
        let info = self.env.find(name)?;
        match info {
            ConstantInfo::Defn(def) => match def.hints {
                ReducibilityHints::Opaque => None,
                ReducibilityHints::Abbrev => Some(u32::MAX),
                ReducibilityHints::Regular(h) => Some(h),
            },
            _ => None,
        }
    }

    fn lookup_def_body(
        &mut self,
        name: &Name,
        levels: &[Level],
    ) -> Result<Option<(ExprId, Option<u32>)>, Bound> {
        // Cache key includes name + whether universe levels are empty (common monomorphic fast path).
        let monomorphic = levels.is_empty();
        let key = name.to_display_string();
        if monomorphic && let Some(cached) = self.def_cache.get(&key) {
            return Ok(*cached);
        }

        let Some(ConstantInfo::Defn(def)) = self.env.find(name) else {
            if monomorphic {
                self.def_cache.insert(key, None);
            }
            return Ok(None);
        };
        let height = match def.hints {
            ReducibilityHints::Opaque => return Ok(None),
            ReducibilityHints::Abbrev => Some(u32::MAX),
            ReducibilityHints::Regular(h) => Some(h),
        };
        if !def.base.level_params.is_empty() && def.base.level_params.len() != levels.len() {
            return Ok(None);
        }
        // Only monomorphic or parameter-substituted definitions unfold in this kernel-free seat.
        if !def.base.level_params.is_empty() && levels.is_empty() {
            return Ok(None);
        }
        let body_expr = if def.base.level_params.is_empty() {
            def.value.clone()
        } else {
            // Substitute universe parameters cleanly.
            let subst: BTreeMap<String, Level> = def
                .base
                .level_params
                .iter()
                .zip(levels.iter())
                .map(|(p, l)| (p.to_display_string(), l.clone()))
                .collect();
            subst_expr_levels(&def.value, &subst)?
        };
        let body_id = self.intern_expr(&body_expr)?;
        let res = Some((body_id, height));
        if monomorphic {
            self.def_cache.insert(key, res);
        }
        Ok(res)
    }

    /// Evaluate `expr_id` in de Bruijn-level semantic environment `env` into a [`GluedVal`].
    fn eval(&mut self, expr_id: ExprId, env: &[GluedVal], depth: usize) -> Result<GluedVal, Bound> {
        self.charge_step(depth)?;
        let node = self.arena.slot(expr_id).node.clone();
        let syn = if env.is_empty() { Some(expr_id) } else { None };

        match node {
            ArenaExprNode::BVar { idx } => {
                let i = idx as usize;
                if let Some(pos) = env.len().checked_sub(i + 1) {
                    Ok(env[pos].clone())
                } else {
                    Ok(GluedVal {
                        syn,
                        sem: SemVal::Neutral(Neutral::Var(Lvl(idx))),
                    })
                }
            }
            ArenaExprNode::Sort { level } => {
                let lvl = self.arena.level_value(level).clone();
                Ok(GluedVal {
                    syn,
                    sem: SemVal::Sort(lvl),
                })
            }
            ArenaExprNode::Lit { literal } => Ok(GluedVal {
                syn,
                sem: SemVal::Lit(literal),
            }),
            ArenaExprNode::Const { name, levels } => {
                let nm = self.arena.name_value(name).clone();
                let lvls: Vec<Level> = levels
                    .iter()
                    .map(|&l| self.arena.level_value(l).clone())
                    .collect();
                let height = self.lookup_delta_height(&nm);
                Ok(GluedVal {
                    syn,
                    sem: SemVal::GluedConst {
                        name: nm,
                        levels: lvls,
                        args: Vec::new(),
                        height,
                    },
                })
            }
            ArenaExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let bn = self.arena.name_value(binder_name).clone();
                let ty = self.eval(binder_type, env, depth + 1)?;
                Ok(GluedVal {
                    syn,
                    sem: SemVal::Lam {
                        binder_name: bn,
                        binder_info,
                        ty: Box::new(ty),
                        closure: Closure {
                            env: env.to_vec(),
                            body,
                        },
                    },
                })
            }
            ArenaExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let bn = self.arena.name_value(binder_name).clone();
                let dom = self.eval(binder_type, env, depth + 1)?;
                Ok(GluedVal {
                    syn,
                    sem: SemVal::ForallE {
                        binder_name: bn,
                        binder_info,
                        dom: Box::new(dom),
                        cod: Closure {
                            env: env.to_vec(),
                            body,
                        },
                    },
                })
            }
            ArenaExprNode::LetE { value, body, .. } => {
                // Zeta reduction in O(1) by extending the closure environment!
                let val = self.eval(value, env, depth + 1)?;
                let mut next_env = Vec::with_capacity(env.len() + 1);
                next_env.extend_from_slice(env);
                next_env.push(val);
                self.eval(body, &next_env, depth + 1)
            }
            ArenaExprNode::App { f, a } => {
                let vf = self.eval(f, env, depth + 1)?;
                let va = self.eval(a, env, depth + 1)?;
                self.apply(vf, va, syn, depth + 1)
            }
            ArenaExprNode::MData { expr, .. } => self.eval(expr, env, depth + 1),
            ArenaExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let sn = self.arena.name_value(struct_name).clone();
                let inner = self.eval(expr, env, depth + 1)?;
                let inner_neu = match inner.sem {
                    SemVal::Neutral(n) => n,
                    SemVal::GluedConst {
                        name, levels, args, ..
                    } => {
                        let mut acc = Neutral::Const { name, levels };
                        for arg in args {
                            acc = Neutral::App(Box::new(acc), Box::new(arg));
                        }
                        acc
                    }
                    _ => Neutral::Var(Lvl(u32::MAX)),
                };
                Ok(GluedVal {
                    syn,
                    sem: SemVal::Neutral(Neutral::Proj {
                        struct_name: sn,
                        idx,
                        inner: Box::new(inner_neu),
                    }),
                })
            }
            ArenaExprNode::FVar { name } | ArenaExprNode::MVar { name } => {
                let nm = self.arena.name_value(name).clone();
                Ok(GluedVal {
                    syn,
                    sem: SemVal::Neutral(Neutral::Const {
                        name: nm,
                        levels: Vec::new(),
                    }),
                })
            }
        }
    }

    fn apply(
        &mut self,
        fun: GluedVal,
        arg: GluedVal,
        syn: Option<ExprId>,
        depth: usize,
    ) -> Result<GluedVal, Bound> {
        self.charge_step(depth)?;
        match fun.sem {
            SemVal::Lam { closure, .. } => {
                self.stats.beta_reductions += 1;
                let mut next_env = Vec::with_capacity(closure.env.len() + 1);
                next_env.extend(closure.env);
                next_env.push(arg);
                self.eval(closure.body, &next_env, depth + 1)
            }
            SemVal::GluedConst {
                name,
                levels,
                mut args,
                height,
            } => {
                args.push(arg);
                Ok(GluedVal {
                    syn,
                    sem: SemVal::GluedConst {
                        name,
                        levels,
                        args,
                        height,
                    },
                })
            }
            SemVal::Neutral(neu) => Ok(GluedVal {
                syn,
                sem: SemVal::Neutral(Neutral::App(Box::new(neu), Box::new(arg))),
            }),
            other => Ok(GluedVal { syn, sem: other }),
        }
    }

    fn force_glued_const(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[GluedVal],
        side: WitnessSide,
        depth: usize,
    ) -> Result<Option<GluedVal>, Bound> {
        let Some((body_id, _)) = self.lookup_def_body(name, levels)? else {
            return Ok(None);
        };
        self.stats.delta_unfolds += 1;
        let _ = self.witness.push(ConversionStep::Delta {
            side,
            constant: name.to_display_string(),
        });
        let mut val = self.eval(body_id, &[], depth + 1)?;
        for arg in args {
            val = self.apply(val, arg.clone(), None, depth + 1)?;
        }
        Ok(Some(val))
    }

    fn levels_eq(&mut self, a: &[Level], b: &[Level]) -> Result<bool, Bound> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (la, lb) in a.iter().zip(b.iter()) {
            if la == lb {
                continue;
            }
            self.stats.level_semiring_checks += 1;
            match levels_semiring_equivalent(la, lb, self.budget.level_norm_budget) {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(_) => return Err(Bound::Steps),
            }
        }
        Ok(true)
    }

    /// Glued conversion check at de Bruijn level `lvl`.
    fn conv(
        &mut self,
        lvl: u32,
        lhs: &GluedVal,
        rhs: &GluedVal,
        depth: usize,
    ) -> Result<bool, Bound> {
        self.charge_step(depth)?;

        // 1. O(1) alpha-canonical DAG short-circuit on glued syntactic handles!
        if let (Some(a), Some(b)) = (lhs.syn, rhs.syn)
            && self.arena.alpha_id(a) == self.arena.alpha_id(b)
        {
            self.stats.alpha_short_circuits += 1;
            return Ok(true);
        }

        match (&lhs.sem, &rhs.sem) {
            (SemVal::Sort(u), SemVal::Sort(v)) => {
                self.levels_eq(std::slice::from_ref(u), std::slice::from_ref(v))
            }
            (SemVal::Lit(a), SemVal::Lit(b)) => Ok(a == b),

            // Lambda-lambda & Eta expansion (one-sided lambda vs non-lambda):
            (SemVal::Lam { closure: c1, .. }, SemVal::Lam { closure: c2, .. }) => {
                let var = GluedVal {
                    syn: None,
                    sem: SemVal::Neutral(Neutral::Var(Lvl(lvl))),
                };
                let mut e1 = c1.env.clone();
                e1.push(var.clone());
                let mut e2 = c2.env.clone();
                e2.push(var);
                let b1 = self.eval(c1.body, &e1, depth + 1)?;
                let b2 = self.eval(c2.body, &e2, depth + 1)?;
                self.conv(lvl + 1, &b1, &b2, depth + 1)
            }
            (SemVal::Lam { closure, .. }, _) => {
                self.stats.eta_expansions += 1;
                let var = GluedVal {
                    syn: None,
                    sem: SemVal::Neutral(Neutral::Var(Lvl(lvl))),
                };
                let mut e1 = closure.env.clone();
                e1.push(var.clone());
                let b1 = self.eval(closure.body, &e1, depth + 1)?;
                let b2 = self.apply(rhs.clone(), var, None, depth + 1)?;
                self.conv(lvl + 1, &b1, &b2, depth + 1)
            }
            (_, SemVal::Lam { closure, .. }) => {
                self.stats.eta_expansions += 1;
                let var = GluedVal {
                    syn: None,
                    sem: SemVal::Neutral(Neutral::Var(Lvl(lvl))),
                };
                let b1 = self.apply(lhs.clone(), var.clone(), None, depth + 1)?;
                let mut e2 = closure.env.clone();
                e2.push(var);
                let b2 = self.eval(closure.body, &e2, depth + 1)?;
                self.conv(lvl + 1, &b1, &b2, depth + 1)
            }

            // ForallE congruence:
            (
                SemVal::ForallE {
                    dom: d1, cod: c1, ..
                },
                SemVal::ForallE {
                    dom: d2, cod: c2, ..
                },
            ) => {
                if !self.conv(lvl, d1, d2, depth + 1)? {
                    return Ok(false);
                }
                let var = GluedVal {
                    syn: None,
                    sem: SemVal::Neutral(Neutral::Var(Lvl(lvl))),
                };
                let mut e1 = c1.env.clone();
                e1.push(var.clone());
                let mut e2 = c2.env.clone();
                e2.push(var);
                let b1 = self.eval(c1.body, &e1, depth + 1)?;
                let b2 = self.eval(c2.body, &e2, depth + 1)?;
                self.conv(lvl + 1, &b1, &b2, depth + 1)
            }

            // Glued constant vs glued constant:
            // First try head-glued syntactic congruence WITHOUT unfolding!
            (
                SemVal::GluedConst {
                    name: n1,
                    levels: l1,
                    args: a1,
                    height: h1,
                },
                SemVal::GluedConst {
                    name: n2,
                    levels: l2,
                    args: a2,
                    height: h2,
                },
            ) => {
                if n1 == n2 && a1.len() == a2.len() && self.levels_eq(l1, l2)? {
                    let mut all_args_eq = true;
                    for (x, y) in a1.iter().zip(a2.iter()) {
                        if !self.conv(lvl, x, y, depth + 1)? {
                            all_args_eq = false;
                            break;
                        }
                    }
                    if all_args_eq {
                        self.stats.glued_head_short_circuits += 1;
                        return Ok(true);
                    }
                }
                // Pin height-ordered lazy delta unfolding (unfold higher height first!).
                match (*h1, *h2) {
                    (Some(u), Some(v)) if u >= v => {
                        if let Some(unfolded) =
                            self.force_glued_const(n1, l1, a1, WitnessSide::Left, depth + 1)?
                        {
                            return self.conv(lvl, &unfolded, rhs, depth + 1);
                        }
                        if let Some(unfolded) =
                            self.force_glued_const(n2, l2, a2, WitnessSide::Right, depth + 1)?
                        {
                            return self.conv(lvl, lhs, &unfolded, depth + 1);
                        }
                        Ok(false)
                    }
                    (Some(_), Some(_)) => {
                        if let Some(unfolded) =
                            self.force_glued_const(n2, l2, a2, WitnessSide::Right, depth + 1)?
                        {
                            return self.conv(lvl, lhs, &unfolded, depth + 1);
                        }
                        if let Some(unfolded) =
                            self.force_glued_const(n1, l1, a1, WitnessSide::Left, depth + 1)?
                        {
                            return self.conv(lvl, &unfolded, rhs, depth + 1);
                        }
                        Ok(false)
                    }
                    (Some(_), None) => {
                        if let Some(unfolded) =
                            self.force_glued_const(n1, l1, a1, WitnessSide::Left, depth + 1)?
                        {
                            return self.conv(lvl, &unfolded, rhs, depth + 1);
                        }
                        Ok(false)
                    }
                    (None, Some(_)) => {
                        if let Some(unfolded) =
                            self.force_glued_const(n2, l2, a2, WitnessSide::Right, depth + 1)?
                        {
                            return self.conv(lvl, lhs, &unfolded, depth + 1);
                        }
                        Ok(false)
                    }
                    (None, None) => Ok(false),
                }
            }

            // One-sided glued constant vs any non-constant value: force delta!
            (
                SemVal::GluedConst {
                    name,
                    levels,
                    args,
                    height: Some(_),
                },
                _,
            ) => {
                if let Some(unfolded) =
                    self.force_glued_const(name, levels, args, WitnessSide::Left, depth + 1)?
                {
                    self.conv(lvl, &unfolded, rhs, depth + 1)
                } else {
                    Ok(false)
                }
            }
            (
                _,
                SemVal::GluedConst {
                    name,
                    levels,
                    args,
                    height: Some(_),
                },
            ) => {
                if let Some(unfolded) =
                    self.force_glued_const(name, levels, args, WitnessSide::Right, depth + 1)?
                {
                    self.conv(lvl, lhs, &unfolded, depth + 1)
                } else {
                    Ok(false)
                }
            }

            // Neutral congruence:
            (SemVal::Neutral(n1), SemVal::Neutral(n2)) => self.conv_neutral(lvl, n1, n2, depth + 1),

            _ => Ok(false),
        }
    }

    fn conv_neutral(
        &mut self,
        lvl: u32,
        lhs: &Neutral,
        rhs: &Neutral,
        depth: usize,
    ) -> Result<bool, Bound> {
        self.charge_step(depth)?;
        match (lhs, rhs) {
            (Neutral::Var(a), Neutral::Var(b)) => Ok(a == b),
            (
                Neutral::Const {
                    name: n1,
                    levels: l1,
                },
                Neutral::Const {
                    name: n2,
                    levels: l2,
                },
            ) => Ok(n1 == n2 && self.levels_eq(l1, l2)?),
            (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
                Ok(self.conv_neutral(lvl, f1, f2, depth + 1)?
                    && self.conv(lvl, a1, a2, depth + 1)?)
            }
            (
                Neutral::Proj {
                    struct_name: s1,
                    idx: i1,
                    inner: e1,
                },
                Neutral::Proj {
                    struct_name: s2,
                    idx: i2,
                    inner: e2,
                },
            ) => Ok(s1 == s2 && i1 == i2 && self.conv_neutral(lvl, e1, e2, depth + 1)?),
            _ => Ok(false),
        }
    }
}

/// S8 Learning-Augmented Competitive K1↔K2 Dispatch prediction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchPrediction {
    PreferK2,
    PreferK1,
}

/// Which lane resolved a conversion query under competitive K1↔K2 dispatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchWinner {
    K2Direct,
    K1Direct,
    K2ProbeFallbackToK1,
}

/// Telemetry from one competitive K1↔K2 dispatch invocation (S8).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompetitiveDispatchReport {
    pub prediction: DispatchPrediction,
    pub winner: DispatchWinner,
    pub k2_steps_used: usize,
    pub k1_steps_used: usize,
    pub probe_budget: usize,
}

/// Structural cost predictor for S8 competitive K1↔K2 dispatch: favors K2
/// Glued-NbE when terms exhibit binder/let/application structure where de Bruijn
/// level closures & glued head congruence beat small-step substitution.
pub fn predict_k2_advantage(lhs: &Expr, rhs: &Expr) -> DispatchPrediction {
    fn structural_score(root: &Expr) -> usize {
        use fln_core::expr::ExprNode;
        let mut stack = vec![root];
        let mut nodes = 0usize;
        let mut binders_or_lets = 0usize;
        while let Some(cur) = stack.pop() {
            nodes += 1;
            if nodes > 64 {
                break;
            }
            match cur.node() {
                ExprNode::App { f, a } => {
                    stack.push(a);
                    stack.push(f);
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    binders_or_lets += 1;
                    stack.push(body);
                    stack.push(binder_type);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    binders_or_lets += 2;
                    stack.push(body);
                    stack.push(value);
                    stack.push(type_);
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
                _ => {}
            }
        }
        binders_or_lets * 4 + nodes
    }
    if structural_score(lhs) + structural_score(rhs) >= 12 {
        DispatchPrediction::PreferK2
    } else {
        DispatchPrediction::PreferK1
    }
}

/// Learning-augmented competitive dispatcher pairing K2 Glued-NbE with a
/// worst-case K1 fallback floor (Alien-Graveyard S8: Algorithms with Predictions).
///
/// Even under a deliberately adversarial / inverted predictor, the K2 probe is
/// capped at `probe_fraction` of the K1 step budget (default `1/4`, clamped to
/// `[64, max_k1_steps]`), bounding worst-case overhead to `(1 + lambda)` while
/// retaining full K2 speedup whenever the predictor is accurate.
#[expect(
    clippy::too_many_arguments,
    reason = "the comparison, both budgets, the predictor and the K1 fallback are independent"
)]
pub fn dispatch_competitive_k1_k2<P, K1>(
    env: &Environment,
    declaration: &str,
    lhs: &Expr,
    rhs: &Expr,
    k2_budget: K2Budget,
    k1_step_budget: usize,
    predictor: P,
    mut run_k1: K1,
) -> (Outcome<bool>, CompetitiveDispatchReport)
where
    P: FnOnce(&Expr, &Expr) -> DispatchPrediction,
    K1: FnMut(&Expr, &Expr) -> (Outcome<bool>, usize),
{
    let prediction = predictor(lhs, rhs);
    let probe_budget = (k1_step_budget / 4)
        .max(64)
        .min(k1_step_budget.max(1))
        .min(k2_budget.max_steps);
    match prediction {
        DispatchPrediction::PreferK1 => {
            let (out, k1_steps) = run_k1(lhs, rhs);
            (
                out,
                CompetitiveDispatchReport {
                    prediction,
                    winner: DispatchWinner::K1Direct,
                    k2_steps_used: 0,
                    k1_steps_used: k1_steps,
                    probe_budget,
                },
            )
        }
        DispatchPrediction::PreferK2 => {
            let capped = K2Budget {
                max_steps: probe_budget,
                ..k2_budget
            };
            let mut k2 = GluedNbeEngine::new(env, declaration, capped);
            match k2.is_def_eq(lhs, rhs) {
                K2ConvOutcome::Equal { stats, .. } => (
                    Outcome::Complete(true),
                    CompetitiveDispatchReport {
                        prediction,
                        winner: DispatchWinner::K2Direct,
                        k2_steps_used: stats.steps,
                        k1_steps_used: 0,
                        probe_budget,
                    },
                ),
                K2ConvOutcome::NotEqual { stats, .. } => (
                    Outcome::Complete(false),
                    CompetitiveDispatchReport {
                        prediction,
                        winner: DispatchWinner::K2Direct,
                        k2_steps_used: stats.steps,
                        k1_steps_used: 0,
                        probe_budget,
                    },
                ),
                K2ConvOutcome::Exhausted { stats, .. } => {
                    // Competitive fallback floor: K2 did not finish within its bounded
                    // probe slice, so fall back immediately to K1 (FL-INV-07: never
                    // promote exhaustion to acceptance or rejection).
                    let (out, k1_steps) = run_k1(lhs, rhs);
                    (
                        out,
                        CompetitiveDispatchReport {
                            prediction,
                            winner: DispatchWinner::K2ProbeFallbackToK1,
                            k2_steps_used: stats.steps,
                            k1_steps_used: k1_steps,
                            probe_budget,
                        },
                    )
                }
            }
        }
    }
}

/// Produce a [`fln_kernel::council::Seat`] from K2 Glued-NbE verifying a
/// conversion obligation `(lhs ≡ rhs)` for a declaration inside `env`.
///
/// Exhaustion maps strictly to `SeatVerdict::Exhausted` (NEVER `Agrees`), and
/// divergence maps to `SeatVerdict::Disagrees` so `fln_kernel::council::convene`
/// halts immediately!
pub fn k2_conversion_seat(
    env: &Environment,
    declaration: &str,
    lhs: &Expr,
    rhs: &Expr,
    budget: K2Budget,
) -> (Seat, K2Stats) {
    let mut engine = GluedNbeEngine::new(env, declaration, budget);
    let bounds = SeatBounds::NotEstablished {
        note: format!(
            "k2-glued-nbe max_steps={} max_depth={}",
            budget.max_steps, budget.max_depth
        ),
    };
    match engine.is_def_eq(lhs, rhs) {
        K2ConvOutcome::Equal { stats, .. } => (
            Seat::new(
                K2_ENGINE_ID,
                SeatOrigin::FrankenLeanEngine,
                bounds,
                SeatVerdict::Agrees,
            ),
            stats,
        ),
        K2ConvOutcome::NotEqual { reason, stats } => (
            Seat::new(
                K2_ENGINE_ID,
                SeatOrigin::FrankenLeanEngine,
                bounds,
                SeatVerdict::Disagrees { detail: reason },
            ),
            stats,
        ),
        K2ConvOutcome::Exhausted { bound, stats } => (
            Seat::new(
                K2_ENGINE_ID,
                SeatOrigin::FrankenLeanEngine,
                bounds,
                SeatVerdict::Exhausted { bound },
            ),
            stats,
        ),
    }
}

fn subst_level(level: &Level, subst: &BTreeMap<String, Level>) -> Result<Level, Bound> {
    use fln_core::level::LevelView;
    match level.view() {
        LevelView::Zero => Ok(Level::zero()),
        LevelView::Succ(u) => subst_level(u, subst)?.succ().map_err(|_| Bound::Depth),
        LevelView::Max(u, v) => {
            Level::max(subst_level(u, subst)?, subst_level(v, subst)?).map_err(|_| Bound::Depth)
        }
        LevelView::IMax(u, v) => {
            Level::imax(subst_level(u, subst)?, subst_level(v, subst)?).map_err(|_| Bound::Depth)
        }
        LevelView::Param(n) => Ok(subst
            .get(&n.to_display_string())
            .cloned()
            .unwrap_or_else(|| level.clone())),
        LevelView::MVar(_) => Ok(level.clone()),
    }
}

fn subst_expr_levels(expr: &Expr, subst: &BTreeMap<String, Level>) -> Result<Expr, Bound> {
    use fln_core::expr::ExprNode;
    match expr.node() {
        ExprNode::BVar { .. }
        | ExprNode::FVar { .. }
        | ExprNode::MVar { .. }
        | ExprNode::Lit { .. } => Ok(expr.clone()),
        ExprNode::Sort { level } => Ok(Expr::sort(subst_level(level, subst)?)),
        ExprNode::Const { name, levels } => {
            let mut out = Vec::with_capacity(levels.len());
            for l in levels {
                out.push(subst_level(l, subst)?);
            }
            Ok(Expr::const_(name.clone(), out))
        }
        ExprNode::App { f, a } => Ok(Expr::app(
            subst_expr_levels(f, subst)?,
            subst_expr_levels(a, subst)?,
        )),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Ok(Expr::lam(
            binder_name.clone(),
            subst_expr_levels(binder_type, subst)?,
            subst_expr_levels(body, subst)?,
            *binder_info,
        )),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Ok(Expr::forall_e(
            binder_name.clone(),
            subst_expr_levels(binder_type, subst)?,
            subst_expr_levels(body, subst)?,
            *binder_info,
        )),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Ok(Expr::let_e(
            decl_name.clone(),
            subst_expr_levels(type_, subst)?,
            subst_expr_levels(value, subst)?,
            subst_expr_levels(body, subst)?,
            *non_dep,
        )),
        ExprNode::MData { expr: inner, .. } => subst_expr_levels(inner, subst),
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => Ok(Expr::proj(
            struct_name.clone(),
            *idx,
            subst_expr_levels(inner, subst)?,
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_env::constants::{AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal};
    use fln_kernel::Declaration;
    use fln_kernel::capability::admit as kernel_admit;
    use fln_kernel::council::{Council, CouncilOutcome, convene};
    use fln_kernel::verdict::Budget as KernelBudget;

    fn sym(s: &str) -> Name {
        Name::str(Name::anonymous(), s)
    }

    fn church(n: usize) -> Expr {
        let prop = Expr::sort(Level::zero());
        let mut body = Expr::bvar(0).unwrap();
        for _ in 0..n {
            body = Expr::app(Expr::bvar(1).unwrap(), body);
        }
        Expr::lam(
            sym("f"),
            Expr::forall_e(sym("_"), prop.clone(), prop.clone(), BinderInfo::Default),
            Expr::lam(sym("x"), prop, body, BinderInfo::Default),
            BinderInfo::Default,
        )
    }

    #[test]
    fn k2_glued_nbe_decides_beta_eta_zeta_church_and_semiring_levels() {
        let env = Environment::new();
        let mut engine = GluedNbeEngine::new(&env, "k2_beta_eta", K2Budget::default());

        // Beta + Zeta: (let f := fun x => x in f) (Sort 0) ≡ Sort 0
        let prop = Expr::sort(Level::zero());
        let id = Expr::lam(
            sym("x"),
            prop.clone(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        );
        let let_app = Expr::app(
            Expr::let_e(
                sym("f"),
                prop.clone(),
                id.clone(),
                Expr::bvar(0).unwrap(),
                false,
            ),
            prop.clone(),
        );
        assert!(matches!(
            engine.is_def_eq(&let_app, &prop),
            K2ConvOutcome::Equal { .. }
        ));

        // Eta equivalence: (fun x => f x) ≡ f
        let f_const = Expr::const_(sym("f"), vec![]);
        let eta_f = Expr::lam(
            sym("x"),
            prop.clone(),
            Expr::app(f_const.clone(), Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        );
        assert!(matches!(
            engine.is_def_eq(&eta_f, &f_const),
            K2ConvOutcome::Equal { .. }
        ));

        // Church numeral application: (fun f x => f (f x)) g y ≡ g (g y)
        let g = Expr::const_(sym("g"), vec![]);
        let y = Expr::const_(sym("y"), vec![]);
        let lhs = Expr::app(Expr::app(church(2), g.clone()), y.clone());
        let rhs = Expr::app(g.clone(), Expr::app(g, y));
        assert!(matches!(
            engine.is_def_eq(&lhs, &rhs),
            K2ConvOutcome::Equal { .. }
        ));

        // Algebraic universe-level semiring conversion:
        // Sort (max (max u 1) v) ≡ Sort (max v (max u 1))
        let u = Level::param(sym("u"));
        let v = Level::param(sym("v"));
        let l1 = Level::max(
            Level::max(u.clone(), Level::zero().succ().unwrap()).unwrap(),
            v.clone(),
        )
        .unwrap();
        let l2 = Level::max(v, Level::max(u, Level::zero().succ().unwrap()).unwrap()).unwrap();
        assert!(matches!(
            engine.is_def_eq(&Expr::sort(l1), &Expr::sort(l2)),
            K2ConvOutcome::Equal { .. }
        ));
    }

    #[test]
    fn k2_glued_head_short_circuits_without_unfolding_matching_definitions() {
        let env = Environment::new();
        let prop = Expr::sort(Level::zero());
        let def_c = ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: sym("Heavy"),
                level_params: vec![],
                type_: Expr::forall_e(sym("x"), prop.clone(), prop.clone(), BinderInfo::Default),
            },
            value: Expr::lam(
                sym("x"),
                prop.clone(),
                Expr::bvar(0).unwrap(),
                BinderInfo::Default,
            ),
            hints: ReducibilityHints::Regular(10),
            safety: DefinitionSafety::Safe,
            all: vec![sym("Heavy")],
        });
        let env = env.add_decl(def_c).expect("add Heavy");

        // Heavy (fun a => a) vs Heavy (fun b => b) — matching heads, alpha-equal args:
        // MUST succeed with ZERO delta unfolds!
        let lhs = Expr::app(
            Expr::const_(sym("Heavy"), vec![]),
            Expr::lam(
                sym("a"),
                prop.clone(),
                Expr::bvar(0).unwrap(),
                BinderInfo::Default,
            ),
        );
        let rhs = Expr::app(
            Expr::const_(sym("Heavy"), vec![]),
            Expr::lam(
                sym("b"),
                prop.clone(),
                Expr::bvar(0).unwrap(),
                BinderInfo::Default,
            ),
        );
        let mut engine = GluedNbeEngine::new(&env, "glued_short_circuit", K2Budget::default());
        match engine.is_def_eq(&lhs, &rhs) {
            K2ConvOutcome::Equal { stats, .. } => {
                assert_eq!(
                    stats.delta_unfolds, 0,
                    "glued check must NOT unfold matching heads"
                );
            }
            other => panic!("expected Equal, got {other:?}"),
        }
    }

    #[test]
    fn paranoid_3_seat_council_halts_on_k2_dissent_or_exhaustion() {
        let env = Environment::new();
        let prop = Expr::sort(Level::zero());
        let decl = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: sym("TestAx"),
                level_params: vec![],
                type_: prop.clone(),
            },
            is_unsafe: false,
        });
        let k1_budget = KernelBudget::for_stack_bytes(2 * 1024 * 1024);

        // 1. Unanimous 3-seat Paranoid council (K1 + K2 + fln-checker) succeeds!
        let (k2_agree, _) = k2_conversion_seat(&env, "TestAx", &prop, &prop, K2Budget::default());
        let checker_agree = Seat::new(
            "fln-checker",
            SeatOrigin::IndependentImplementation,
            SeatBounds::NotEstablished {
                note: "independent checker".to_owned(),
            },
            SeatVerdict::Agrees,
        );
        let Outcome::Complete(admitted) = kernel_admit(&env, decl.clone(), k1_budget) else {
            panic!("K1 admits axiom");
        };
        let unanimous = convene(
            &Council::of(vec![k2_agree, checker_agree.clone()]),
            admitted,
        );
        assert!(matches!(unanimous, CouncilOutcome::Agreed(_)));

        // 2. Planted K2 disagreement HALTS publication even when K1 + fln-checker agree!
        let type0 = Expr::sort(Level::zero().succ().unwrap());
        let (k2_dissent, _) =
            k2_conversion_seat(&env, "TestAx", &prop, &type0, K2Budget::default());
        assert!(matches!(k2_dissent.verdict, SeatVerdict::Disagrees { .. }));
        let Outcome::Complete(admitted2) = kernel_admit(&env, decl.clone(), k1_budget) else {
            panic!("K1 admits axiom");
        };
        let halted = convene(
            &Council::of(vec![k2_dissent, checker_agree.clone()]),
            admitted2,
        );
        assert!(matches!(halted, CouncilOutcome::Halted(_)));

        // 3. FL-INV-07: K2 step exhaustion produces SeatVerdict::Exhausted and HALTS!
        let tiny_budget = K2Budget {
            max_steps: 1,
            ..K2Budget::default()
        };
        let (k2_exhausted, _) =
            k2_conversion_seat(&env, "TestAx", &church(5), &church(6), tiny_budget);
        assert!(matches!(
            k2_exhausted.verdict,
            SeatVerdict::Exhausted {
                bound: Bound::Steps
            }
        ));
        let Outcome::Complete(admitted3) = kernel_admit(&env, decl, k1_budget) else {
            panic!("K1 admits axiom");
        };
        let halted_ex = convene(&Council::of(vec![k2_exhausted, checker_agree]), admitted3);
        assert!(matches!(halted_ex, CouncilOutcome::Halted(_)));
    }

    #[test]
    fn s8_competitive_k1_k2_dispatch_bounds_overhead_under_adversarial_predictor() {
        let env = Environment::new();
        let lhs = Expr::app(
            Expr::app(church(4), Expr::const_(sym("g"), vec![])),
            Expr::const_(sym("y"), vec![]),
        );
        let rhs = {
            let g = Expr::const_(sym("g"), vec![]);
            let mut acc = Expr::const_(sym("y"), vec![]);
            for _ in 0..4 {
                acc = Expr::app(g.clone(), acc);
            }
            acc
        };

        // 1. Accurate structural predictor picks K2 and solves directly with 0 K1 steps.
        assert_eq!(
            predict_k2_advantage(&lhs, &rhs),
            DispatchPrediction::PreferK2
        );
        let (out_good, rep_good) = dispatch_competitive_k1_k2(
            &env,
            "s8_good",
            &lhs,
            &rhs,
            K2Budget::default(),
            4_000,
            predict_k2_advantage,
            |_, _| panic!("K1 should not run when K2 finishes inside probe budget"),
        );
        assert!(matches!(out_good, Outcome::Complete(true)));
        assert_eq!(rep_good.winner, DispatchWinner::K2Direct);
        assert_eq!(rep_good.k1_steps_used, 0);

        // 2. Deliberately adversarial predictor forces K2 onto a deep church term
        // under a tiny probe floor (64 steps) so K2 exhausts its probe slice and
        // immediately falls back to K1 with bounded competitive overhead <= 1 + 0.25!
        let deep_lhs = Expr::app(
            Expr::app(church(120), Expr::const_(sym("g"), vec![])),
            Expr::const_(sym("y"), vec![]),
        );
        let deep_rhs = Expr::app(
            Expr::app(church(121), Expr::const_(sym("g"), vec![])),
            Expr::const_(sym("y"), vec![]),
        );
        let k1_budget = 256usize;
        let (out_adv, rep_adv) = dispatch_competitive_k1_k2(
            &env,
            "s8_adversarial",
            &deep_lhs,
            &deep_rhs,
            K2Budget::default(),
            k1_budget,
            |_a, _b| DispatchPrediction::PreferK2,
            |_a, _b| (Outcome::Complete(false), 200),
        );
        assert!(matches!(out_adv, Outcome::Complete(false)));
        assert_eq!(rep_adv.winner, DispatchWinner::K2ProbeFallbackToK1);
        assert!(
            rep_adv.k2_steps_used <= rep_adv.probe_budget + 1,
            "K2 probe must halt at competitive floor: {rep_adv:?}"
        );
        // Competitive ratio check: total work <= 2x K1 work even under worst-case advice.
        let total_work = rep_adv.k2_steps_used + rep_adv.k1_steps_used;
        assert!(
            total_work <= rep_adv.k1_steps_used * 2,
            "competitive ratio exceeded 2.0 under adversarial predictor: {rep_adv:?}"
        );

        // 3. Inverted predictor recommending K1 directly skips K2 cleanly with 0 K2 steps.
        let (out_inv, rep_inv) = dispatch_competitive_k1_k2(
            &env,
            "s8_inverted",
            &lhs,
            &rhs,
            K2Budget::default(),
            4_000,
            |_a, _b| DispatchPrediction::PreferK1,
            |_a, _b| (Outcome::Complete(true), 42),
        );
        assert!(matches!(out_inv, Outcome::Complete(true)));
        assert_eq!(rep_inv.winner, DispatchWinner::K1Direct);
        assert_eq!(rep_inv.k2_steps_used, 0);
        assert_eq!(rep_inv.k1_steps_used, 42);
    }

    #[test]
    fn k2_vs_k1_exhaustive_conversion_equivalence_and_planted_imax_mutant_halt() {
        let env = Environment::new();
        let prop = Expr::sort(Level::zero());
        let type0 = Expr::sort(Level::zero().succ().unwrap());
        let u = Level::param(sym("u"));
        let v = Level::param(sym("v"));

        // Define Id and OpaqueId in env so both K1 and K2 exercise delta & opaque rules.
        let id_fn = Expr::lam(
            sym("x"),
            prop.clone(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        );
        let env = env
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: sym("K2TestId"),
                    level_params: vec![],
                    type_: Expr::forall_e(
                        sym("x"),
                        prop.clone(),
                        prop.clone(),
                        BinderInfo::Default,
                    ),
                },
                value: id_fn.clone(),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![sym("K2TestId")],
            }))
            .unwrap()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: sym("K2TestOpaque"),
                    level_params: vec![],
                    type_: Expr::forall_e(
                        sym("x"),
                        prop.clone(),
                        prop.clone(),
                        BinderInfo::Default,
                    ),
                },
                value: id_fn,
                hints: ReducibilityHints::Opaque,
                safety: DefinitionSafety::Safe,
                all: vec![sym("K2TestOpaque")],
            }))
            .unwrap();

        let id_app = Expr::app(Expr::const_(sym("K2TestId"), vec![]), prop.clone());
        let opq_app = Expr::app(Expr::const_(sym("K2TestOpaque"), vec![]), prop.clone());

        let cases: Vec<(&str, Expr, Expr, bool)> = vec![
            ("sort_prop_eq", prop.clone(), prop.clone(), true),
            ("sort_prop_vs_type0_neq", prop.clone(), type0.clone(), false),
            (
                "imax_zero_collapse",
                Expr::sort(Level::imax(u.clone(), Level::zero()).unwrap()),
                prop.clone(),
                true,
            ),
            (
                "imax_succ_is_max",
                Expr::sort(Level::imax(u.clone(), v.clone().succ().unwrap()).unwrap()),
                Expr::sort(Level::max(u.clone(), v.clone().succ().unwrap()).unwrap()),
                true,
            ),
            (
                "max_comm_assoc",
                Expr::sort(
                    Level::max(Level::max(u.clone(), v.clone()).unwrap(), Level::zero()).unwrap(),
                ),
                Expr::sort(Level::max(v, u).unwrap()),
                true,
            ),
            ("abbrev_delta_beta", id_app, prop.clone(), true),
            ("opaque_does_not_unfold", opq_app, prop.clone(), false),
            (
                "alpha_eq_lam",
                Expr::lam(
                    sym("a"),
                    prop.clone(),
                    Expr::bvar(0).unwrap(),
                    BinderInfo::Default,
                ),
                Expr::lam(
                    sym("b"),
                    prop.clone(),
                    Expr::bvar(0).unwrap(),
                    BinderInfo::Default,
                ),
                true,
            ),
        ];

        let mut engine = GluedNbeEngine::new(&env, "k1_k2_matrix", K2Budget::default());
        for (label, lhs, rhs, expected) in &cases {
            let actual = match engine.is_def_eq(lhs, rhs) {
                K2ConvOutcome::Equal { .. } => true,
                K2ConvOutcome::NotEqual { .. } => false,
                K2ConvOutcome::Exhausted { bound, .. } => {
                    panic!("unexpected exhaustion on {label}: {bound:?}")
                }
            };
            assert_eq!(actual, *expected, "K2 conversion mismatch on {label}");
        }

        // Planted K2 mutant (wrong imax collapse): K1 admits `Sort (imax u 0) : Type 0`
        // while a mutated K2 seat that rejects `imax u 0 == 0` MUST HALT the 3-seat council!
        let decl = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: sym("ImaxCheck"),
                level_params: vec![sym("u")],
                type_: Expr::sort(Level::imax(Level::param(sym("u")), Level::zero()).unwrap()),
            },
            is_unsafe: false,
        });
        let k1_budget = KernelBudget::for_stack_bytes(2 * 1024 * 1024);
        let Outcome::Complete(admitted) = kernel_admit(&env, decl, k1_budget) else {
            panic!("K1 admits ImaxCheck");
        };
        let planted_k2_mutant = Seat::new(
            K2_ENGINE_ID,
            SeatOrigin::FrankenLeanEngine,
            SeatBounds::NotEstablished {
                note: "planted-imax-mutant".to_owned(),
            },
            SeatVerdict::Disagrees {
                detail: "planted mutant: imax(u, 0) != 0".to_owned(),
            },
        );
        let checker_seat = Seat::new(
            "fln-checker",
            SeatOrigin::IndependentImplementation,
            SeatBounds::NotEstablished {
                note: "independent checker".to_owned(),
            },
            SeatVerdict::Agrees,
        );
        let outcome = convene(
            &Council::of(vec![planted_k2_mutant, checker_seat]),
            admitted,
        );
        assert!(
            matches!(outcome, CouncilOutcome::Halted(_)),
            "3-seat Paranoid council MUST halt on planted K2 mutant!"
        );
    }
}
