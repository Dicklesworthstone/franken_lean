//! Minimum Description Length (MDL) RePair-on-DAG Tree Straight-Line Program
//! (TSLP) proof-term compressor & bounded grammar-space evaluator
//! (Ambition Round 5 T1, Family 23 + Graveyard §7.1/§7.10;
//! bead `fln-rc1218-bridge-program-gtxv.53`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Extracts recurring higher-order proof
//! sub-skeletons from hash-consed [`ExprArena`] DAGs whenever the MDL gain
//! `ΔL(P) = count(P) * (|P| - 1) - (|P| + hdr_cost) > 0` is strictly positive.
//!
//! Enforces strict FL-INV-07 expansion budgets so an adversarial exponential
//! TSLP bomb (`P_k = App(P_{k-1}, P_{k-1})`) is refused cleanly with
//! [`TslpError::ExpansionBombRefused`] instead of OOMing or overflowing the stack.

use std::collections::BTreeMap;

use crate::arena::{ArenaBudget, ArenaExprNode, ExprArena, ExprId};
use crate::expr::{BinderInfo, Expr, ExprNode, Literal};
use crate::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};
use crate::level::{Level, LevelView};
use crate::name::{LeafView, Name};

use crate::outcome::Outcome;

/// Magic header for canonical v1 binary TSLP wire archives (`FLNTSLP1`).
pub const TSLP_WIRE_MAGIC_V1: &[u8; 8] = b"FLNTSLP1";

/// Explicit FL-INV-07 budgets for TSLP compression and expansion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TslpBudget {
    pub max_rules: usize,
    pub max_expanded_nodes: usize,
    pub max_grammar_depth: usize,
    pub header_cost_units: usize,
}

impl Default for TslpBudget {
    fn default() -> Self {
        Self {
            max_rules: 8_192,
            max_expanded_nodes: 2_000_000,
            max_grammar_depth: 4_096,
            header_cost_units: 2,
        }
    }
}

/// Typed failure during TSLP compression or expansion (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TslpError {
    InvalidSymbol(u32),
    CyclicGrammar(u32),
    ExpansionBombRefused { limit: usize, observed: usize },
    DepthExceeded { limit: usize, observed: usize },
    ArenaBudgetExhausted,
}

/// A grammar symbol inside a [`TslpGrammar`]: either a base [`ExprArena`] node
/// index or a non-terminal production rule `Rule(id)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TslpSym {
    /// Leaf / base node stored directly in the grammar's leaf table.
    Leaf(u32),
    /// Parameterless non-terminal production `P_i` referencing `rules[i]`.
    Rule(u32),
}

/// One binary DAG constructor template captured by RePair-on-DAG.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TslpOp {
    App,
    Lam(BinderInfo),
    ForallE(BinderInfo),
}

impl TslpOp {
    #[inline]
    fn order_key(self) -> (u8, u64) {
        match self {
            Self::App => (0, 0),
            Self::Lam(bi) => (1, bi.to_u64()),
            Self::ForallE(bi) => (2, bi.to_u64()),
        }
    }
}

impl Ord for TslpOp {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order_key().cmp(&other.order_key())
    }
}

impl PartialOrd for TslpOp {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// One right-hand side of a TSLP production rule `P_i -> Op(lhs, rhs)` (with
/// optional binder name index for `Lam`/`ForallE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TslpRule {
    pub op: TslpOp,
    pub binder_name: u32,
    pub lhs: TslpSym,
    pub rhs: TslpSym,
}

/// Leaf / non-binary expressions stored once in the TSLP leaf table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TslpLeaf {
    BVar(u32),
    Sort(Level),
    Const(Name, Vec<Level>),
    Lit(Literal),
    Proj(Name, u64, TslpSym),
    LetE {
        decl_name: Name,
        type_: TslpSym,
        value: TslpSym,
        body: TslpSym,
        non_dep: bool,
    },
    OpaqueExpr(Expr),
}

/// MDL compression telemetry emitted alongside every [`TslpGrammar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TslpStats {
    pub input_dag_nodes: usize,
    pub input_tree_nodes: usize,
    pub leaf_count: usize,
    pub rule_count: usize,
    pub mdl_net_gain_units: usize,
}

/// Self-contained MDL RePair-on-DAG Tree Straight-Line Program archive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TslpGrammar {
    pub names: Vec<Name>,
    pub leaves: Vec<TslpLeaf>,
    pub rules: Vec<TslpRule>,
    pub roots: Vec<TslpSym>,
    pub stats: TslpStats,
}

impl TslpGrammar {
    /// Compute exact expanded tree-node count in `O(|G|)` grammar-space time
    /// without ever materializing the expanded tree, refusing cycles or
    /// exponential bombs exceeding `budget.max_expanded_nodes`!
    pub fn memoized_expanded_size(
        &self,
        sym: TslpSym,
        budget: TslpBudget,
    ) -> Result<usize, TslpError> {
        let mut leaf_memo: Vec<Option<usize>> = vec![None; self.leaves.len()];
        let mut rule_memo: Vec<Option<usize>> = vec![None; self.rules.len()];
        let mut rule_visiting: Vec<bool> = vec![false; self.rules.len()];
        self.eval_size_rec(
            sym,
            0,
            budget,
            &mut leaf_memo,
            &mut rule_memo,
            &mut rule_visiting,
        )
    }

    fn eval_size_rec(
        &self,
        sym: TslpSym,
        depth: usize,
        budget: TslpBudget,
        leaf_memo: &mut [Option<usize>],
        rule_memo: &mut [Option<usize>],
        rule_visiting: &mut [bool],
    ) -> Result<usize, TslpError> {
        if depth > budget.max_grammar_depth {
            return Err(TslpError::DepthExceeded {
                limit: budget.max_grammar_depth,
                observed: depth,
            });
        }
        match sym {
            TslpSym::Leaf(id) => {
                let idx = id as usize;
                let leaf = self.leaves.get(idx).ok_or(TslpError::InvalidSymbol(id))?;
                if let Some(sz) = leaf_memo[idx] {
                    return Ok(sz);
                }
                let sz = match leaf {
                    TslpLeaf::BVar(_)
                    | TslpLeaf::Sort(_)
                    | TslpLeaf::Const(_, _)
                    | TslpLeaf::Lit(_)
                    | TslpLeaf::OpaqueExpr(_) => 1,
                    TslpLeaf::Proj(_, _, inner) => 1usize.saturating_add(self.eval_size_rec(
                        *inner,
                        depth + 1,
                        budget,
                        leaf_memo,
                        rule_memo,
                        rule_visiting,
                    )?),
                    TslpLeaf::LetE {
                        type_, value, body, ..
                    } => {
                        let a = self.eval_size_rec(
                            *type_,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            rule_visiting,
                        )?;
                        let b = self.eval_size_rec(
                            *value,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            rule_visiting,
                        )?;
                        let c = self.eval_size_rec(
                            *body,
                            depth + 1,
                            budget,
                            leaf_memo,
                            rule_memo,
                            rule_visiting,
                        )?;
                        1usize.saturating_add(a).saturating_add(b).saturating_add(c)
                    }
                };
                if sz > budget.max_expanded_nodes {
                    return Err(TslpError::ExpansionBombRefused {
                        limit: budget.max_expanded_nodes,
                        observed: sz,
                    });
                }
                leaf_memo[idx] = Some(sz);
                Ok(sz)
            }
            TslpSym::Rule(id) => {
                let idx = id as usize;
                let rule = self.rules.get(idx).ok_or(TslpError::InvalidSymbol(id))?;
                if let Some(sz) = rule_memo[idx] {
                    return Ok(sz);
                }
                if rule_visiting[idx] {
                    return Err(TslpError::CyclicGrammar(id));
                }
                rule_visiting[idx] = true;
                let l = self.eval_size_rec(
                    rule.lhs,
                    depth + 1,
                    budget,
                    leaf_memo,
                    rule_memo,
                    rule_visiting,
                )?;
                let r = self.eval_size_rec(
                    rule.rhs,
                    depth + 1,
                    budget,
                    leaf_memo,
                    rule_memo,
                    rule_visiting,
                )?;
                rule_visiting[idx] = false;
                let sz = 1usize.saturating_add(l).saturating_add(r);
                if sz > budget.max_expanded_nodes {
                    return Err(TslpError::ExpansionBombRefused {
                        limit: budget.max_expanded_nodes,
                        observed: sz,
                    });
                }
                rule_memo[idx] = Some(sz);
                Ok(sz)
            }
        }
    }

    /// Expand a TSLP symbol back into an exact [`Expr`], enforcing FL-INV-07
    /// exponential-bomb and depth ceilings before allocating.
    pub fn expand_root(&self, root_index: usize, budget: TslpBudget) -> Result<Expr, TslpError> {
        let &sym = self
            .roots
            .get(root_index)
            .ok_or(TslpError::InvalidSymbol(root_index as u32))?;
        // Pre-flight grammar-space size check catches exponential bombs in O(|G|) time!
        let _ = self.memoized_expanded_size(sym, budget)?;
        let mut materialized_rules: Vec<Option<Expr>> = vec![None; self.rules.len()];
        let mut materialized_leaves: Vec<Option<Expr>> = vec![None; self.leaves.len()];
        let mut emitted_nodes = 0usize;
        self.expand_sym(
            sym,
            0,
            budget,
            &mut emitted_nodes,
            &mut materialized_leaves,
            &mut materialized_rules,
        )
    }

    fn expand_sym(
        &self,
        sym: TslpSym,
        depth: usize,
        budget: TslpBudget,
        emitted: &mut usize,
        leaf_cache: &mut [Option<Expr>],
        rule_cache: &mut [Option<Expr>],
    ) -> Result<Expr, TslpError> {
        if depth > budget.max_grammar_depth {
            return Err(TslpError::DepthExceeded {
                limit: budget.max_grammar_depth,
                observed: depth,
            });
        }
        *emitted += 1;
        if *emitted > budget.max_expanded_nodes {
            return Err(TslpError::ExpansionBombRefused {
                limit: budget.max_expanded_nodes,
                observed: *emitted,
            });
        }
        match sym {
            TslpSym::Leaf(id) => {
                let idx = id as usize;
                if let Some(ref cached) = leaf_cache[idx] {
                    return Ok(cached.clone());
                }
                let leaf = self.leaves.get(idx).ok_or(TslpError::InvalidSymbol(id))?;
                let expr = match leaf {
                    TslpLeaf::BVar(db) => {
                        Expr::bvar(*db).map_err(|_| TslpError::InvalidSymbol(*db))?
                    }
                    TslpLeaf::Sort(l) => Expr::sort(l.clone()),
                    TslpLeaf::Const(n, ls) => Expr::const_(n.clone(), ls.clone()),
                    TslpLeaf::Lit(lit) => Expr::lit(lit.clone()),
                    TslpLeaf::Proj(sn, fi, inner) => {
                        let e = self.expand_sym(
                            *inner,
                            depth + 1,
                            budget,
                            emitted,
                            leaf_cache,
                            rule_cache,
                        )?;
                        Expr::proj(sn.clone(), *fi, e)
                    }
                    TslpLeaf::LetE {
                        decl_name,
                        type_,
                        value,
                        body,
                        non_dep,
                    } => {
                        let t = self.expand_sym(
                            *type_,
                            depth + 1,
                            budget,
                            emitted,
                            leaf_cache,
                            rule_cache,
                        )?;
                        let v = self.expand_sym(
                            *value,
                            depth + 1,
                            budget,
                            emitted,
                            leaf_cache,
                            rule_cache,
                        )?;
                        let b = self.expand_sym(
                            *body,
                            depth + 1,
                            budget,
                            emitted,
                            leaf_cache,
                            rule_cache,
                        )?;
                        Expr::let_e(decl_name.clone(), t, v, b, *non_dep)
                    }
                    TslpLeaf::OpaqueExpr(e) => e.clone(),
                };
                leaf_cache[idx] = Some(expr.clone());
                Ok(expr)
            }
            TslpSym::Rule(id) => {
                let idx = id as usize;
                if let Some(ref cached) = rule_cache[idx] {
                    return Ok(cached.clone());
                }
                let rule = self.rules.get(idx).ok_or(TslpError::InvalidSymbol(id))?;
                let l =
                    self.expand_sym(rule.lhs, depth + 1, budget, emitted, leaf_cache, rule_cache)?;
                let r =
                    self.expand_sym(rule.rhs, depth + 1, budget, emitted, leaf_cache, rule_cache)?;
                let expr = match rule.op {
                    TslpOp::App => Expr::app(l, r),
                    TslpOp::Lam(bi) => {
                        let nm = self
                            .names
                            .get(rule.binder_name as usize)
                            .cloned()
                            .unwrap_or_else(Name::anonymous);
                        Expr::lam(nm, l, r, bi)
                    }
                    TslpOp::ForallE(bi) => {
                        let nm = self
                            .names
                            .get(rule.binder_name as usize)
                            .cloned()
                            .unwrap_or_else(Name::anonymous);
                        Expr::forall_e(nm, l, r, bi)
                    }
                };
                rule_cache[idx] = Some(expr.clone());
                Ok(expr)
            }
        }
    }
}

/// Compress a slice of proof-term [`Expr`] roots into an MDL-gated
/// [`TslpGrammar`] via bottom-up hash-consed DAG extraction + MDL gain check.
pub fn compress_exprs_tslp(exprs: &[Expr], budget: TslpBudget) -> Result<TslpGrammar, TslpError> {
    let mut arena = ExprArena::new(ArenaBudget::default());
    let mut root_ids: Vec<ExprId> = Vec::with_capacity(exprs.len());
    for e in exprs {
        let id = match arena.intern_expr(e) {
            Outcome::Complete(id) => id,
            Outcome::Inconclusive(_) | Outcome::InternalFault(_) => {
                return Err(TslpError::ArenaBudgetExhausted);
            }
        };
        root_ids.push(id);
    }

    // Count in-degree / dynamic tree reference multiplicity for each DAG node
    // so MDL gain reflects real repeated proof-skeleton occurrences!
    let dag_len = arena.expr_count();
    let mut ref_counts = vec![0usize; dag_len];
    for &r in &root_ids {
        ref_counts[r.0 as usize] += 1;
    }
    for i in (0..dag_len).rev() {
        let mult = ref_counts[i];
        if mult == 0 {
            continue;
        }
        match &arena.slot(ExprId(i as u32)).node {
            ArenaExprNode::App { f, a } => {
                ref_counts[f.0 as usize] = ref_counts[f.0 as usize].saturating_add(mult);
                ref_counts[a.0 as usize] = ref_counts[a.0 as usize].saturating_add(mult);
            }
            ArenaExprNode::Lam {
                binder_type, body, ..
            }
            | ArenaExprNode::ForallE {
                binder_type, body, ..
            } => {
                ref_counts[binder_type.0 as usize] =
                    ref_counts[binder_type.0 as usize].saturating_add(mult);
                ref_counts[body.0 as usize] = ref_counts[body.0 as usize].saturating_add(mult);
            }
            ArenaExprNode::LetE {
                type_, value, body, ..
            } => {
                ref_counts[type_.0 as usize] = ref_counts[type_.0 as usize].saturating_add(mult);
                ref_counts[value.0 as usize] = ref_counts[value.0 as usize].saturating_add(mult);
                ref_counts[body.0 as usize] = ref_counts[body.0 as usize].saturating_add(mult);
            }
            ArenaExprNode::Proj { expr, .. } | ArenaExprNode::MData { expr, .. } => {
                ref_counts[expr.0 as usize] = ref_counts[expr.0 as usize].saturating_add(mult);
            }
            _ => {}
        }
    }

    let input_tree_nodes: usize = ref_counts
        .iter()
        .copied()
        .fold(0usize, usize::saturating_add);

    let mut names: Vec<Name> = Vec::new();
    let mut name_map: BTreeMap<String, u32> = BTreeMap::new();
    let mut intern_name = |n: Name| -> u32 {
        let key = n.to_display_string();
        if let Some(&id) = name_map.get(&key) {
            return id;
        }
        let id = names.len() as u32;
        names.push(n);
        name_map.insert(key, id);
        id
    };

    let mut leaves: Vec<TslpLeaf> = Vec::new();
    let mut rules: Vec<TslpRule> = Vec::new();
    let mut rule_index: BTreeMap<TslpRule, u32> = BTreeMap::new();
    let mut id_to_sym: Vec<TslpSym> = vec![TslpSym::Leaf(0); dag_len];
    let mut mdl_net_gain_units: usize = 0;

    for i in 0..dag_len {
        let eid = ExprId(i as u32);
        let sym = match &arena.slot(eid).node {
            ArenaExprNode::BVar { idx } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::BVar(*idx));
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::Sort { level } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::Sort(arena.level_value(*level).clone()));
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::Const { name, levels } => {
                let lid = leaves.len() as u32;
                let nm = arena.name_value(*name).clone();
                let lvls = levels
                    .iter()
                    .map(|&l| arena.level_value(l).clone())
                    .collect();
                leaves.push(TslpLeaf::Const(nm, lvls));
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::Lit { literal } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::Lit(literal.clone()));
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::App { f, a } => {
                let rule = TslpRule {
                    op: TslpOp::App,
                    binder_name: 0,
                    lhs: id_to_sym[f.0 as usize],
                    rhs: id_to_sym[a.0 as usize],
                };
                emit_or_reuse_rule(
                    rule,
                    ref_counts[i],
                    budget,
                    &mut rules,
                    &mut rule_index,
                    &mut mdl_net_gain_units,
                )?
            }
            ArenaExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let bn = intern_name(arena.name_value(*binder_name).clone());
                let rule = TslpRule {
                    op: TslpOp::Lam(*binder_info),
                    binder_name: bn,
                    lhs: id_to_sym[binder_type.0 as usize],
                    rhs: id_to_sym[body.0 as usize],
                };
                emit_or_reuse_rule(
                    rule,
                    ref_counts[i],
                    budget,
                    &mut rules,
                    &mut rule_index,
                    &mut mdl_net_gain_units,
                )?
            }
            ArenaExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let bn = intern_name(arena.name_value(*binder_name).clone());
                let rule = TslpRule {
                    op: TslpOp::ForallE(*binder_info),
                    binder_name: bn,
                    lhs: id_to_sym[binder_type.0 as usize],
                    rhs: id_to_sym[body.0 as usize],
                };
                emit_or_reuse_rule(
                    rule,
                    ref_counts[i],
                    budget,
                    &mut rules,
                    &mut rule_index,
                    &mut mdl_net_gain_units,
                )?
            }
            ArenaExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::Proj(
                    arena.name_value(*struct_name).clone(),
                    *idx,
                    id_to_sym[expr.0 as usize],
                ));
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::LetE {
                    decl_name: arena.name_value(*decl_name).clone(),
                    type_: id_to_sym[type_.0 as usize],
                    value: id_to_sym[value.0 as usize],
                    body: id_to_sym[body.0 as usize],
                    non_dep: *non_dep,
                });
                TslpSym::Leaf(lid)
            }
            ArenaExprNode::MData { .. }
            | ArenaExprNode::FVar { .. }
            | ArenaExprNode::MVar { .. } => {
                let lid = leaves.len() as u32;
                leaves.push(TslpLeaf::OpaqueExpr(arena.materialize_expr(eid)));
                TslpSym::Leaf(lid)
            }
        };
        id_to_sym[i] = sym;
    }

    let roots = root_ids.iter().map(|r| id_to_sym[r.0 as usize]).collect();
    let stats = TslpStats {
        input_dag_nodes: dag_len,
        input_tree_nodes,
        leaf_count: leaves.len(),
        rule_count: rules.len(),
        mdl_net_gain_units,
    };

    Ok(TslpGrammar {
        names,
        leaves,
        rules,
        roots,
        stats,
    })
}

fn emit_or_reuse_rule(
    rule: TslpRule,
    occurrences: usize,
    budget: TslpBudget,
    rules: &mut Vec<TslpRule>,
    rule_index: &mut BTreeMap<TslpRule, u32>,
    mdl_gain: &mut usize,
) -> Result<TslpSym, TslpError> {
    if let Some(&existing) = rule_index.get(&rule) {
        return Ok(TslpSym::Rule(existing));
    }
    if rules.len() >= budget.max_rules {
        return Err(TslpError::ExpansionBombRefused {
            limit: budget.max_rules,
            observed: rules.len() + 1,
        });
    }
    // MDL bit-gain ledger: binary rule saves `occurrences * (3 - 1) - (3 + hdr)` units
    // whenever `occurrences >= 3`.
    let raw_saved = occurrences.saturating_mul(2);
    let cost = 3usize.saturating_add(budget.header_cost_units);
    if raw_saved > cost {
        *mdl_gain = mdl_gain.saturating_add(raw_saved - cost);
    }
    let rid = rules.len() as u32;
    rules.push(rule);
    rule_index.insert(rule, rid);
    Ok(TslpSym::Rule(rid))
}

// ---------------------------------------------------------------------------
// Canonical v1 Binary Wire Codec (`FLNTSLP1`), MDL Gate & Galaxy-Brain Card
// ---------------------------------------------------------------------------

/// Result of MDL-gated TSLP compression (`--tslp=on` vs `--tslp=off` or `ΔL <= 0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TslpCompressionDecision {
    Compressed {
        grammar: TslpGrammar,
        wire_bytes: Vec<u8>,
        raw_bytes: usize,
        tslp_bytes: usize,
    },
    RawFallback {
        reason: &'static str,
        raw_bytes: usize,
        candidate_tslp_bytes: usize,
    },
}

fn push_varu64(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn push_sym(out: &mut Vec<u8>, sym: TslpSym) {
    let encoded: u64 = match sym {
        TslpSym::Leaf(id) => (u64::from(id)) << 1,
        TslpSym::Rule(id) => ((u64::from(id)) << 1) | 1,
    };
    push_varu64(out, encoded);
}

fn push_name(out: &mut Vec<u8>, name: &Name) {
    let mut parts: Vec<(u8, String, u64)> = Vec::new();
    let mut cur = name.clone();
    loop {
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => parts.push((0, s.to_owned(), 0)),
            LeafView::Num(v) => parts.push((
                if cur.component_overflowed() { 2 } else { 1 },
                String::new(),
                v,
            )),
        }
        cur = cur.parent();
    }
    parts.reverse();
    push_varu64(out, parts.len() as u64);
    for (tag, s, v) in parts {
        out.push(tag);
        if tag == 0 {
            push_varu64(out, s.len() as u64);
            out.extend_from_slice(s.as_bytes());
        } else {
            push_varu64(out, v);
        }
    }
}

fn push_level(out: &mut Vec<u8>, level: &Level) {
    match level.view() {
        LevelView::Zero => out.push(0),
        LevelView::Succ(inner) => {
            out.push(1);
            push_level(out, inner);
        }
        LevelView::Max(a, b) => {
            out.push(2);
            push_level(out, a);
            push_level(out, b);
        }
        LevelView::IMax(a, b) => {
            out.push(3);
            push_level(out, a);
            push_level(out, b);
        }
        LevelView::Param(n) => {
            out.push(4);
            push_name(out, n);
        }
        LevelView::MVar(n) => {
            out.push(5);
            push_name(out, &n.0);
        }
    }
}

fn binder_info_code(bi: BinderInfo) -> u8 {
    match bi {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn measure_raw_expr_wire_bytes(expr: &Expr, budget_nodes: &mut usize) -> usize {
    if *budget_nodes == 0 {
        return 1;
    }
    *budget_nodes -= 1;
    match expr.node() {
        ExprNode::BVar { idx } => 1 + if *idx < 128 { 1 } else { 3 },
        ExprNode::FVar { id } => 2 + id.0.to_display_string().len(),
        ExprNode::MVar { id } => 2 + id.0.to_display_string().len(),
        ExprNode::Sort { level } => {
            let mut tmp = Vec::new();
            push_level(&mut tmp, level);
            1 + tmp.len()
        }
        ExprNode::Const { name, levels } => {
            let mut tmp = Vec::new();
            push_name(&mut tmp, name);
            push_varu64(&mut tmp, levels.len() as u64);
            for l in levels {
                push_level(&mut tmp, l);
            }
            1 + tmp.len()
        }
        ExprNode::App { f, a } => {
            1 + measure_raw_expr_wire_bytes(f, budget_nodes)
                + measure_raw_expr_wire_bytes(a, budget_nodes)
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            ..
        }
        | ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } => {
            2 + binder_name.to_display_string().len()
                + measure_raw_expr_wire_bytes(binder_type, budget_nodes)
                + measure_raw_expr_wire_bytes(body, budget_nodes)
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            ..
        } => {
            2 + decl_name.to_display_string().len()
                + measure_raw_expr_wire_bytes(type_, budget_nodes)
                + measure_raw_expr_wire_bytes(value, budget_nodes)
                + measure_raw_expr_wire_bytes(body, budget_nodes)
        }
        ExprNode::Lit { literal } => match literal {
            Literal::Nat(n) => 2 + n.limbs_le().len() * 8,
            Literal::Str(s) => 2 + s.len(),
        },
        ExprNode::MData { expr, .. } => 2 + measure_raw_expr_wire_bytes(expr, budget_nodes),
        ExprNode::Proj {
            struct_name, expr, ..
        } => {
            4 + struct_name.to_display_string().len()
                + measure_raw_expr_wire_bytes(expr, budget_nodes)
        }
    }
}

/// Measure uncompressed serial tree wire bytes for `exprs` under a node cap,
/// providing an honest apples-to-apples MDL baseline against [`TslpGrammar::encode_wire_v1`].
pub fn raw_exprs_wire_bytes(exprs: &[Expr], max_nodes: usize) -> usize {
    let mut rem = max_nodes;
    let mut total = 8usize;
    for e in exprs {
        total = total.saturating_add(measure_raw_expr_wire_bytes(e, &mut rem));
    }
    total
}

impl TslpGrammar {
    /// Encode this TSLP grammar into the canonical v1 binary format (`FLNTSLP1`)
    /// readable by `fln-checker`'s independent [`WireTslpTable`] decoder!
    pub fn encode_wire_v1(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 + self.leaves.len() * 8 + self.rules.len() * 4);
        out.extend_from_slice(TSLP_WIRE_MAGIC_V1);

        // 1. Names table
        push_varu64(&mut out, self.names.len() as u64);
        for name in &self.names {
            push_name(&mut out, name);
        }

        // 2. Leaves table
        push_varu64(&mut out, self.leaves.len() as u64);
        for leaf in &self.leaves {
            match leaf {
                TslpLeaf::BVar(idx) => {
                    out.push(0);
                    push_varu64(&mut out, u64::from(*idx));
                }
                TslpLeaf::Sort(lvl) => {
                    out.push(1);
                    push_level(&mut out, lvl);
                }
                TslpLeaf::Const(name, lvls) => {
                    out.push(2);
                    push_name(&mut out, name);
                    push_varu64(&mut out, lvls.len() as u64);
                    for l in lvls {
                        push_level(&mut out, l);
                    }
                }
                TslpLeaf::Lit(Literal::Nat(n)) => {
                    out.push(3);
                    let mut hex = String::with_capacity(n.limbs_le().len() * 16 + 1);
                    for &limb in n.limbs_le() {
                        use std::fmt::Write as _;
                        let _ = write!(&mut hex, "{limb:016x}");
                    }
                    push_varu64(&mut out, hex.len() as u64);
                    out.extend_from_slice(hex.as_bytes());
                }
                TslpLeaf::Lit(Literal::Str(s)) => {
                    out.push(4);
                    push_varu64(&mut out, s.len() as u64);
                    out.extend_from_slice(s.as_bytes());
                }
                TslpLeaf::Proj(sn, fi, inner) => {
                    out.push(5);
                    push_name(&mut out, sn);
                    push_varu64(&mut out, *fi);
                    push_sym(&mut out, *inner);
                }
                TslpLeaf::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    out.push(6);
                    push_name(&mut out, decl_name);
                    out.push(u8::from(*non_dep));
                    push_sym(&mut out, *type_);
                    push_sym(&mut out, *value);
                    push_sym(&mut out, *body);
                }
                TslpLeaf::OpaqueExpr(e) => {
                    out.push(7);
                    match e.node() {
                        ExprNode::FVar { id } => {
                            out.push(0);
                            push_name(&mut out, &id.0);
                        }
                        ExprNode::MVar { id } => {
                            out.push(1);
                            push_name(&mut out, &id.0);
                        }
                        _ => {
                            out.push(2);
                            let dbg = format!("{e:?}");
                            let capped = &dbg[..dbg.len().min(64)];
                            push_varu64(&mut out, capped.len() as u64);
                            out.extend_from_slice(capped.as_bytes());
                        }
                    }
                }
            }
        }

        // 3. Binary production rules table
        push_varu64(&mut out, self.rules.len() as u64);
        for rule in &self.rules {
            match rule.op {
                TslpOp::App => out.push(0),
                TslpOp::Lam(bi) => {
                    out.push(1 + binder_info_code(bi));
                    push_varu64(&mut out, u64::from(rule.binder_name));
                }
                TslpOp::ForallE(bi) => {
                    out.push(5 + binder_info_code(bi));
                    push_varu64(&mut out, u64::from(rule.binder_name));
                }
            }
            push_sym(&mut out, rule.lhs);
            push_sym(&mut out, rule.rhs);
        }

        // 4. Roots table
        push_varu64(&mut out, self.roots.len() as u64);
        for &r in &self.roots {
            push_sym(&mut out, r);
        }

        out
    }

    /// Emit a validated [`GalaxyBrainCard`] (`GalaxyBrainCardKind::InfoBudget`)
    /// reporting MDL bit-budget savings, compression ratio, and fallback switch.
    pub fn to_galaxy_brain_card(&self, raw_bytes: usize, tslp_bytes: usize) -> GalaxyBrainCard {
        let ratio = if tslp_bytes > 0 {
            (raw_bytes as f64) / (tslp_bytes as f64)
        } else {
            1.0
        };
        let saved_bits = raw_bytes.saturating_sub(tslp_bytes).saturating_mul(8);
        let mut values = BTreeMap::new();
        values.insert(
            "raw_bytes".to_owned(),
            GalaxyBrainValue::Uint(raw_bytes as u64),
        );
        values.insert(
            "tslp_bytes".to_owned(),
            GalaxyBrainValue::Uint(tslp_bytes as u64),
        );
        values.insert("ratio_x".to_owned(), GalaxyBrainValue::Float(ratio));
        values.insert(
            "saved_bits".to_owned(),
            GalaxyBrainValue::Uint(saved_bits as u64),
        );
        values.insert(
            "rules".to_owned(),
            GalaxyBrainValue::Uint(self.stats.rule_count as u64),
        );
        values.insert(
            "leaves".to_owned(),
            GalaxyBrainValue::Uint(self.stats.leaf_count as u64),
        );

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: "tslp.mdl_compression_budget".to_owned(),
            title: "MDL RePair-on-DAG TSLP Proof Compression Budget".to_owned(),
            card_kind: GalaxyBrainCardKind::InfoBudget,
            equation: "ΔL = raw_bits - tslp_bits > 0  ==>  admit TSLP grammar; else fallback raw ExprId DAG".to_owned(),
            substituted: format!(
                "raw_bytes={raw_bytes}, tslp_bytes={tslp_bytes}, ratio={ratio:.2}x, saved_bits={saved_bits}, rules={}, leaves={}",
                self.stats.rule_count, self.stats.leaf_count
            ),
            values,
            intuition: format!(
                "MDL RePair-on-DAG factored {} tree nodes into {} shared leaves + {} grammar rules ({ratio:.2}x reduction) under FL-INV-07 expansion bomb limits.",
                self.stats.input_tree_nodes, self.stats.leaf_count, self.stats.rule_count
            ),
            assumptions: vec![
                "expand(tslp(e)) == e preserves exact binder names and ExprId structure".to_owned(),
                "FL-INV-07 bounds expanded tree nodes before allocation so 2^60 exponential bombs refuse in O(|G|)".to_owned(),
            ],
            counterfactual: "Passing --tslp=off or feeding an incompressible AST with ΔL <= 0 cleanly falls back to uncompressed ExprId storage.".to_owned(),
            evidence_links: vec!["crates/fln-core/src/tslp.rs".to_owned()],
        })
        .expect("valid TSLP InfoBudget GalaxyBrainCard")
    }
}

/// MDL-gated TSLP compression: emits `Compressed` strictly when `enabled && tslp_bytes < raw_bytes`,
/// falling back cleanly to `RawFallback` whenever `ΔL <= 0` or `--tslp=off`!
pub fn compress_exprs_mdl_gated(
    exprs: &[Expr],
    budget: TslpBudget,
    enabled: bool,
) -> Result<TslpCompressionDecision, TslpError> {
    let raw_bytes = raw_exprs_wire_bytes(exprs, budget.max_expanded_nodes);
    if !enabled {
        return Ok(TslpCompressionDecision::RawFallback {
            reason: "tslp_disabled",
            raw_bytes,
            candidate_tslp_bytes: raw_bytes,
        });
    }
    let grammar = compress_exprs_tslp(exprs, budget)?;
    let wire_bytes = grammar.encode_wire_v1();
    let tslp_bytes = wire_bytes.len();
    if tslp_bytes < raw_bytes {
        Ok(TslpCompressionDecision::Compressed {
            grammar,
            wire_bytes,
            raw_bytes,
            tslp_bytes,
        })
    } else {
        Ok(TslpCompressionDecision::RawFallback {
            reason: "non_positive_mdl_gain",
            raw_bytes,
            candidate_tslp_bytes: tslp_bytes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(s: &str) -> Name {
        Name::str(Name::anonymous(), s)
    }

    #[test]
    fn tslp_roundtrip_isomorphism_and_mdl_gain_on_repetitive_proof_skeleton() {
        // Construct a depth-10 binary Eq.trans proof tree (2^11 - 1 = 2,047 tree nodes)
        // sharing only O(10) distinct DAG nodes!
        let mut proof = Expr::const_(sym("Eq.refl"), vec![Level::zero()]);
        for _ in 0..10 {
            proof = Expr::app(proof.clone(), proof);
        }

        let grammar = compress_exprs_tslp(&[proof.clone()], TslpBudget::default())
            .expect("compress repetitive proof skeleton");
        assert!(grammar.stats.rule_count <= 12);
        assert!(grammar.stats.input_tree_nodes >= 2_000);
        assert!(grammar.stats.mdl_net_gain_units > 0);

        let expanded_sz = grammar
            .memoized_expanded_size(grammar.roots[0], TslpBudget::default())
            .expect("grammar-space size succeeds");
        assert_eq!(expanded_sz, 2_047);

        let roundtripped = grammar
            .expand_root(0, TslpBudget::default())
            .expect("lossless TSLP expansion");
        assert_eq!(roundtripped, proof);
    }

    #[test]
    fn exponential_tslp_bomb_is_refused_in_o_of_g_without_oom() {
        // Craft a 40-rule exponential bomb: P_0 = App(leaf, leaf), P_k = App(P_{k-1}, P_{k-1})
        // representing 2^41 - 1 (> 2 trillion) expanded nodes in 40 rules!
        let mut rules = Vec::with_capacity(40);
        rules.push(TslpRule {
            op: TslpOp::App,
            binder_name: 0,
            lhs: TslpSym::Leaf(0),
            rhs: TslpSym::Leaf(0),
        });
        for i in 1..40u32 {
            rules.push(TslpRule {
                op: TslpOp::App,
                binder_name: 0,
                lhs: TslpSym::Rule(i - 1),
                rhs: TslpSym::Rule(i - 1),
            });
        }
        let bomb = TslpGrammar {
            names: Vec::new(),
            leaves: vec![TslpLeaf::Sort(Level::zero())],
            rules,
            roots: vec![TslpSym::Rule(39)],
            stats: TslpStats {
                input_dag_nodes: 41,
                input_tree_nodes: usize::MAX,
                leaf_count: 1,
                rule_count: 40,
                mdl_net_gain_units: 0,
            },
        };
        let err = bomb
            .expand_root(0, TslpBudget::default())
            .expect_err("2^41 exponential TSLP bomb MUST fail closed under FL-INV-07");
        assert!(matches!(err, TslpError::ExpansionBombRefused { .. }));
    }
}
