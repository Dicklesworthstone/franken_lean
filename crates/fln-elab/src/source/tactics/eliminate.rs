//! Native dependent case analysis and induction through admitted recursors.
//!
//! Goals and branches remain ordinary proof obligations. The original local and
//! its dependency cone are removed before opening branches; dependent hypotheses
//! are generalized in the motive and specialized back in each branch. Only
//! induction exposes recursive hypotheses to tactics or instance search.
use super::*;
use fln_core::expr::NatLit;
use fln_env::constants::{ConstantInfo, ConstructorVal};
use std::collections::{HashMap, HashSet};

#[derive(Clone)]
enum AlternativeBody<'a> {
    Script(&'a Syntax),
    Open,
    Term(&'a Syntax),
    NestedAnonymous {
        rest_name: Name,
        nested: matching::NestedAnonymous<'a>,
        generalizing: bool,
    },
}
struct Alternative<'a> {
    names: Vec<Name>,
    body: AlternativeBody<'a>,
    explicit_fields: bool,
    exact_fields: bool,
    whole: Option<Name>,
    nat_offset: bool,
    nat_lit_zero: bool,
    int_lit_zero: bool,
    int_nat_cast: bool,
    int_neg_nat_cast: bool,
}
#[derive(Clone, Copy)]
pub(super) enum PreTacticBody<'a> {
    Script(&'a Syntax),
    Open,
}
/// The pin runs the optional `with` tactic on one introduced minor premise, then runs its
/// alternative on each remaining goal. A named alternative must still have work to do; a
/// wildcard may cover a premise that this tactic closes (`ElimApp.applyAltStx`).
#[derive(Clone, Copy)]
pub(super) struct PreTactic<'a> {
    pub(super) syntax: &'a Syntax,
    pub(super) body: Option<PreTacticBody<'a>>,
    pub(super) named: bool,
    pub(super) scoped: bool,
}
pub(super) enum EliminationSyntax<'a> {
    Tactic(&'a [Syntax]),
    Match(
        matching::MatchParts<'a>,
        Option<Box<matching::SourceMatchTyping>>,
    ),
    RecursiveMatch(matching::MatchParts<'a>),
    /// Retain each live branch as another empty-matrix obligation.
    EmptyMatrix(HashMap<Name, Vec<Name>>),
    /// Recursive tactic patterns retain the ordinary cases removal semantics.
    RCases(HashMap<Name, Vec<Name>>),
    /// A source match's splitter keeps inaccessible copies of the original dependency
    /// telescope. Its specialized locals are inaccessible too; a selected hypothesis and
    /// its forward dependencies are reverted before this elimination and introduced after it.
    SplitMatch {
        fields: HashMap<Name, Vec<Name>>,
        original: Name,
    },
}

/// One checked context transformation. The leading entries eliminate locals;
/// the remaining entries recreate their dependent declarations. Keeping these
/// steps ordered also preserves substitutions whose range is changed later.
pub(super) struct CaseSubstitution {
    pub(super) eliminated: usize,
    pub(super) replacements: Vec<(FVarId, Expr)>,
}

/// Exact identities produced by cases, before applying the recorded checked
/// substitutions. Consumers never have to recover a field by its user name.
pub(super) struct CaseBranch {
    pub(super) constructor: Name,
    pub(super) fields: Vec<Expr>,
    pub(super) substitutions: Vec<CaseSubstitution>,
}

pub(super) type CaseBranches = HashMap<MVarId, CaseBranch>;

struct EliminationContext<'a> {
    parameters: &'a [Expr],
    levels: &'a [Level],
    major: &'a LocalDecl,
    indices: &'a [LocalDecl],
    original_target: &'a Expr,
    reverted: &'a [LocalDecl],
    induction: bool,
    equations: Option<&'a index_equations::IndexEquations>,
    recursive_source: bool,
    source_match: bool,
    trace_pattern: Option<&'a (Option<FVarId>, HashSet<FVarId>)>,
    source_typing: Option<&'a matching::SourceMatchTyping>,
    empty_fields: Option<&'a [Name]>,
    track_substitutions: bool,
    normalize_nat_ctors: bool,
}

/// The pinned `elimTarget` production retains an optional equation binder and
/// the original term tree. It is not a name-lookup shortcut for expressions.
pub(super) fn targets(
    args: &[Syntax],
    induction: bool,
) -> Result<Vec<(&Syntax, Option<&Syntax>)>, NatDefinitionElabError> {
    let parts = tactic_parts(args, induction)?;
    Ok(parts.targets)
}

/// The slots of a `cases`/`induction` tactic as the pin builds them (`Init/Tactics.lean`):
/// `"cases" sepBy1(elimTarget, ", ") (" using " ident)? (inductionAlts)?`, and for `induction`
/// also `("generalizing" term:max+)?` before the alternatives.
pub(super) struct TacticParts<'a> {
    pub(super) targets: Vec<(&'a Syntax, Option<&'a Syntax>)>,
    pub(super) using: Option<&'a Syntax>,
    pub(super) generalized: &'a [Syntax],
    pub(super) scoped: bool,
    pub(super) pre_tactic: Option<&'a Syntax>,
    pub(super) rows: &'a [Syntax],
}

pub(super) fn tactic_parts(
    args: &[Syntax],
    induction: bool,
) -> Result<TacticParts<'_>, NatDefinitionElabError> {
    let malformed = || error(TacticError::MalformedScript);
    let (keyword, targets_node, using_node, generalizing, alternatives) = match (args, induction) {
        ([keyword, targets, using, alternatives], false) => {
            (keyword, targets, using, None, alternatives)
        }
        ([keyword, targets, using, generalizing, alternatives], true) => {
            (keyword, targets, using, Some(generalizing), alternatives)
        }
        _ => return Err(malformed()),
    };
    expect_atom(
        keyword,
        if induction { "induction" } else { "cases" },
        "elimination tactic",
    )?;
    let using = match expect_null_args(using_node, "eliminator")? {
        [] => None,
        [kw, ident] => {
            expect_atom(kw, "using", "using keyword")?;
            if !matches!(ident, Syntax::Ident { val, .. } if !val.is_anonymous()) {
                return Err(malformed());
            }
            Some(ident)
        }
        _ => return Err(malformed()),
    };
    let raw_targets = expect_null_args(targets_node, "elimination targets")?;
    if raw_targets.is_empty() || raw_targets.len() % 2 == 0 {
        return Err(malformed());
    }
    let mut targets = Vec::with_capacity(raw_targets.len().div_ceil(2));
    for (index, item) in raw_targets.iter().enumerate() {
        if index % 2 == 1 {
            expect_atom(item, ",", "elimination target separator")?;
            continue;
        }
        let parts = expect_node(
            item,
            &parser_kind(&["Tactic", "elimTarget"]),
            2,
            "elimination target",
        )?;
        let binder = match expect_null_args(&parts[0], "elimination equation")? {
            [] => None,
            [name, colon] => {
                let [name] = expect_node(
                    name,
                    &Name::from_components(["Lean", "binderIdent"]),
                    1,
                    "elimination equation name",
                )?
                else {
                    return Err(malformed());
                };
                let hole = matches!(name, Syntax::Node { kind, .. }
                    if kind == &parser_kind(&["Term", "hole"]));
                if !hole && !matches!(name, Syntax::Ident { val, .. } if !val.is_anonymous()) {
                    return Err(malformed());
                }
                expect_atom(colon, ":", "elimination equation colon")?;
                Some(name)
            }
            _ => return Err(malformed()),
        };
        targets.push((&parts[1], binder));
    }
    if using.is_none() && targets.len() != 1 {
        return Err(malformed());
    }
    let generalized = match generalizing {
        None => &[][..],
        Some(slot) => match expect_null_args(slot, "generalized locals")? {
            [] => &[][..],
            [keyword, names] => {
                expect_atom(keyword, "generalizing", "generalizing keyword")?;
                let names = expect_null_args(names, "generalized locals")?;
                if names.is_empty() {
                    return Err(error(TacticError::InvalidGeneralization));
                }
                names
            }
            _ => return Err(malformed()),
        },
    };
    let (scoped, pre_tactic, rows) =
        match expect_null_args(alternatives, "elimination alternatives")? {
            [] => (false, None, &[][..]),
            [alts] => {
                let parts = expect_node(
                    alts,
                    &parser_kind(&["Tactic", "inductionAlts"]),
                    3,
                    "elimination alternatives",
                )?;
                expect_atom(&parts[0], "with", "elimination alternatives")?;
                let pre_tactic = match expect_null_args(&parts[1], "elimination pre-tactic")? {
                    [] => None,
                    [tactic] => Some(tactic),
                    _ => return Err(malformed()),
                };
                (
                    true,
                    pre_tactic,
                    expect_null_args(&parts[2], "elimination alternatives")?,
                )
            }
            _ => return Err(malformed()),
        };
    Ok(TacticParts {
        targets,
        using,
        generalized,
        scoped,
        pre_tactic,
        rows,
    })
}

pub(in crate::source) fn add_local(context: &mut LocalContext, local: &LocalDecl) {
    if let Some(value) = &local.value {
        context.add_let(
            local.id.clone(),
            local.user_name.clone(),
            local.type_.clone(),
            value.clone(),
        );
    } else {
        context.add_param(
            local.id.clone(),
            local.user_name.clone(),
            local.type_.clone(),
            local.binder_info,
        );
    }
}
impl Context {
    /// The definition's own name is not a hypothesis: the pin never generalizes it
    /// (`getFVarSetToGeneralize`), and clears it where its type reads what was eliminated.
    /// `None` for every other local; otherwise whether this elimination clears it.
    pub(super) fn elimination_clears_self(
        &mut self,
        local: &LocalDecl,
        eliminated: &HashSet<FVarId>,
    ) -> Result<Option<bool>, NatDefinitionElabError> {
        if !self.is_private_self(&local.id) {
            return Ok(None);
        }
        let reads = self.elimination_reads(&local.type_)?;
        Ok(Some(!reads.is_disjoint(eliminated)))
    }

    pub(in crate::source) fn elimination_reads(
        &mut self,
        expr: &Expr,
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let owned;
        let root = if expr.has_expr_mvar() || expr.has_level_mvar() {
            owned = self.instantiate(expr)?;
            &owned
        } else {
            expr
        };
        if !root.has_fvar() {
            return Ok(HashSet::new());
        }
        let mut pending = vec![root];
        let mut visited = HashSet::new();
        let mut found = HashSet::new();
        while let Some(expr) = pending.pop() {
            if !visited.insert(expr.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match expr.node() {
                ExprNode::FVar { id } => {
                    found.insert(id.clone());
                }
                ExprNode::App { f, a } => {
                    if a.has_fvar() {
                        pending.push(a);
                    }
                    if f.has_fvar() {
                        pending.push(f);
                    }
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    if body.has_fvar() {
                        pending.push(body);
                    }
                    if binder_type.has_fvar() {
                        pending.push(binder_type);
                    }
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    if body.has_fvar() {
                        pending.push(body);
                    }
                    if value.has_fvar() {
                        pending.push(value);
                    }
                    if type_.has_fvar() {
                        pending.push(type_);
                    }
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } if expr.has_fvar() => {
                    pending.push(expr);
                }
                _ => {}
            }
        }
        Ok(found)
    }

    pub(in crate::source) fn expr_contains_fvar(
        &mut self,
        expr: &Expr,
        target: &FVarId,
    ) -> Result<bool, NatDefinitionElabError> {
        if !expr.has_fvar() {
            return Ok(false);
        }
        let mut pending = vec![expr];
        let mut visited = HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match node.node() {
                ExprNode::FVar { id } if id == target => return Ok(true),
                ExprNode::App { f, a } => {
                    if a.has_fvar() {
                        pending.push(a);
                    }
                    if f.has_fvar() {
                        pending.push(f);
                    }
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    if body.has_fvar() {
                        pending.push(body);
                    }
                    if binder_type.has_fvar() {
                        pending.push(binder_type);
                    }
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    if body.has_fvar() {
                        pending.push(body);
                    }
                    if value.has_fvar() {
                        pending.push(value);
                    }
                    if type_.has_fvar() {
                        pending.push(type_);
                    }
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } if expr.has_fvar() => {
                    pending.push(expr);
                }
                _ => {}
            }
        }
        Ok(false)
    }
    pub(in crate::source) fn specialize_locals(
        &mut self,
        expr: &Expr,
        replacements: &[(FVarId, Expr)],
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut value = self.instantiate(expr)?;
        for (id, replacement) in replacements {
            self.tick()?;
            value = value
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value = self.substitute(&value, replacement)?;
        }
        Ok(value)
    }
    /// The pin instantiates a recursor's motive and parameters with `instantiateForall`, whose
    /// `instantiateBetaRevRange` reduces the redexes that substitution exposes: an induction
    /// hypothesis reads `tail.append [] = tail`, never `(fun a => a.append [] = a) tail`, and
    /// `rw [ih]` takes the former's `Eq` head without reducing. A recursor's own type puts no
    /// lambda in head position, so a substitution-made redex can stand only at the result of a
    /// binder's telescope (`motive tail`, `∀ a, motive (f a)`).
    pub(super) fn beta_telescope_result(
        &mut self,
        type_: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        // The motive may still be an assigned metavariable here (`?motive tail`).
        let type_ = &self.instantiate(type_)?;
        let mut binders = Vec::new();
        let mut body = type_.clone();
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body: next,
            binder_info,
        } = body.node()
        {
            self.tick()?;
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            body = next.clone();
        }
        let mut reduced = false;
        loop {
            self.tick()?;
            let mut args = Vec::new();
            let mut head = body.clone();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                args.push(a.clone());
                head = f.clone();
            }
            let (ExprNode::Lam { body: inner, .. }, Some(first)) = (head.node(), args.pop()) else {
                break;
            };
            body = self.substitute(inner, &first)?;
            while let Some(arg) = args.pop() {
                body = Expr::app(body, arg);
            }
            reduced = true;
        }
        if !reduced {
            return Ok(type_.clone());
        }
        for (name, domain, info) in binders.into_iter().rev() {
            self.tick()?;
            body = Expr::forall_e(name, domain, body, info);
        }
        Ok(body)
    }

    pub(super) fn elimination_binder(
        &mut self,
        goal: &mut ProofGoal,
        name: Name,
        visible: bool,
    ) -> Result<LocalDecl, NatDefinitionElabError> {
        let target = self.whnf(&goal.target)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = target.node()
        else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let id = FVarId(self.fresh_name()?);
        if name.is_anonymous() || matches!(name.leaf_view(), fln_core::name::LeafView::Num(_)) {
            self.unnamed_fields.insert(id.clone());
            self.trace_hygienic_name(&id, binder_name);
        }
        let type_ = self.beta_telescope_result(binder_type)?;
        let local = LocalDecl {
            id: id.clone(),
            user_name: name,
            type_,
            value: None,
            binder_info: *binder_info,
            index: self.txn.lctx.len(),
        };
        goal.target = self.substitute(body, &Expr::fvar(id))?;
        if visible {
            add_local(&mut self.txn.lctx, &local);
        }
        goal.introduced.push(local.clone());
        Ok(local)
    }
    /// Build `m + 1` (`@HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) m
    /// (@OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))`) for a `Nat.succ m` constructor value
    /// when the written match pattern was an offset pattern `m + 1`.
    pub(in crate::source) fn nat_add_one_expr(&self, ctor: &Expr) -> Option<Expr> {
        let ExprNode::App { f, a: pred } = ctor.node() else {
            return None;
        };
        if !matches!(
            f.node(),
            ExprNode::Const { name, levels }
                if *name == Name::from_components(["Nat", "succ"]) && levels.is_empty()
        ) {
            return None;
        }
        let nat_name = Name::from_components(["Nat"]);
        let hadd_name = Name::from_components(["HAdd", "hAdd"]);
        let inst_hadd_name = Name::from_components(["instHAdd"]);
        let inst_add_nat_name = Name::from_components(["instAddNat"]);
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let inst_of_nat_nat_name = Name::from_components(["instOfNatNat"]);
        if !matches!(self.txn.env.find(&nat_name), Some(ConstantInfo::Induct(_)))
            || self
                .txn
                .env
                .find(&hadd_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 3)
            || self
                .txn
                .env
                .find(&inst_hadd_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_add_nat_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
            || self
                .txn
                .env
                .find(&of_nat_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_of_nat_nat_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let nat = Expr::const_(nat_name, Vec::new());
        let one_lit = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![1])));
        let one = [
            nat.clone(),
            one_lit.clone(),
            Expr::app(Expr::const_(inst_of_nat_nat_name, Vec::new()), one_lit),
        ]
        .into_iter()
        .fold(Expr::const_(of_nat_name, vec![Level::zero()]), Expr::app);
        let hadd_inst = [nat.clone(), Expr::const_(inst_add_nat_name, Vec::new())]
            .into_iter()
            .fold(Expr::const_(inst_hadd_name, vec![Level::zero()]), Expr::app);
        Some(
            [nat.clone(), nat.clone(), nat, hadd_inst, pred.clone(), one]
                .into_iter()
                .fold(
                    Expr::const_(hadd_name, vec![Level::zero(), Level::zero(), Level::zero()]),
                    Expr::app,
                ),
        )
    }

    /// Build `@HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) lhs (@OfNat.ofNat.{0} Nat k (instOfNatNat k))`.
    pub(in crate::source) fn nat_add_lit_expr(&self, lhs: &Expr, k: u64) -> Option<Expr> {
        let nat_name = Name::from_components(["Nat"]);
        let hadd_name = Name::from_components(["HAdd", "hAdd"]);
        let inst_hadd_name = Name::from_components(["instHAdd"]);
        let inst_add_nat_name = Name::from_components(["instAddNat"]);
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let inst_of_nat_nat_name = Name::from_components(["instOfNatNat"]);
        if !matches!(self.txn.env.find(&nat_name), Some(ConstantInfo::Induct(_)))
            || self
                .txn
                .env
                .find(&hadd_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 3)
            || self
                .txn
                .env
                .find(&inst_hadd_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_add_nat_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
            || self
                .txn
                .env
                .find(&of_nat_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_of_nat_nat_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let nat = Expr::const_(nat_name, Vec::new());
        let k_lit = Expr::lit(Literal::Nat(NatLit::from_u64(k)));
        let k_of_nat = [
            nat.clone(),
            k_lit.clone(),
            Expr::app(Expr::const_(inst_of_nat_nat_name, Vec::new()), k_lit),
        ]
        .into_iter()
        .fold(Expr::const_(of_nat_name, vec![Level::zero()]), Expr::app);
        let hadd_inst = [nat.clone(), Expr::const_(inst_add_nat_name, Vec::new())]
            .into_iter()
            .fold(Expr::const_(inst_hadd_name, vec![Level::zero()]), Expr::app);
        Some(
            [
                nat.clone(),
                nat.clone(),
                nat,
                hadd_inst,
                lhs.clone(),
                k_of_nat,
            ]
            .into_iter()
            .fold(
                Expr::const_(hadd_name, vec![Level::zero(), Level::zero(), Level::zero()]),
                Expr::app,
            ),
        )
    }

    /// Build `0` (`@OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)`) for a `Nat.zero`
    /// constructor value when tactic elimination (`cases`/`induction`/`rcases`)
    /// normalizes `Nat` constructors to arithmetic form, matching Lean 4.
    pub(in crate::source) fn nat_zero_expr(&self) -> Option<Expr> {
        let nat_name = Name::from_components(["Nat"]);
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let inst_of_nat_nat_name = Name::from_components(["instOfNatNat"]);
        if !matches!(self.txn.env.find(&nat_name), Some(ConstantInfo::Induct(_)))
            || self
                .txn
                .env
                .find(&of_nat_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_of_nat_nat_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let nat = Expr::const_(nat_name, Vec::new());
        let zero_lit = Expr::lit(Literal::Nat(NatLit::from_limbs_le(Vec::new())));
        Some(
            [
                nat,
                zero_lit.clone(),
                Expr::app(Expr::const_(inst_of_nat_nat_name, Vec::new()), zero_lit),
            ]
            .into_iter()
            .fold(Expr::const_(of_nat_name, vec![Level::zero()]), Expr::app),
        )
    }

    /// Build `@Nat.cast.{0} Int instNatCastInt n` for an `Int.ofNat n` constructor
    /// value when the written match pattern was `(n : Nat)` or `Nat.cast n`.
    pub(in crate::source) fn int_nat_cast_expr(&self, ctor: &Expr) -> Option<Expr> {
        let ExprNode::App { f, a: field } = ctor.node() else {
            return None;
        };
        if !matches!(
            f.node(),
            ExprNode::Const { name, levels }
                if *name == Name::from_components(["Int", "ofNat"]) && levels.is_empty()
        ) {
            return None;
        }
        let int_name = Name::from_components(["Int"]);
        let nat_cast_name = Name::from_components(["Nat", "cast"]);
        let inst_nat_cast_int_name = Name::from_components(["instNatCastInt"]);
        if !matches!(self.txn.env.find(&int_name), Some(ConstantInfo::Induct(_)))
            || self
                .txn
                .env
                .find(&nat_cast_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_nat_cast_int_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let int = Expr::const_(int_name, Vec::new());
        let inst = Expr::const_(inst_nat_cast_int_name, Vec::new());
        Some(
            [int, inst, field.clone()]
                .into_iter()
                .fold(Expr::const_(nat_cast_name, vec![Level::zero()]), Expr::app),
        )
    }

    /// Build `@Neg.neg.{0} Int Int.instNegInt (@Nat.cast.{0} Int instNatCastInt (x + 1))`
    /// for an `Int.negSucc x` constructor value when the written match pattern was
    /// `-(x + 1 : Nat)`.
    pub(in crate::source) fn int_neg_nat_cast_expr(&self, ctor: &Expr) -> Option<Expr> {
        let ExprNode::App { f, a: field } = ctor.node() else {
            return None;
        };
        if !matches!(
            f.node(),
            ExprNode::Const { name, levels }
                if *name == Name::from_components(["Int", "negSucc"]) && levels.is_empty()
        ) {
            return None;
        }
        let succ_expr = Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
            field.clone(),
        );
        let add_one = self.nat_add_one_expr(&succ_expr)?;
        let of_nat = Expr::app(
            Expr::const_(Name::from_components(["Int", "ofNat"]), Vec::new()),
            add_one,
        );
        let cast_expr = self.int_nat_cast_expr(&of_nat)?;
        let int_name = Name::from_components(["Int"]);
        let neg_name = Name::from_components(["Neg", "neg"]);
        let inst_neg_int_name = Name::from_components(["Int", "instNegInt"]);
        if self
            .txn
            .env
            .find(&neg_name)
            .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_neg_int_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let int = Expr::const_(int_name, Vec::new());
        let inst = Expr::const_(inst_neg_int_name, Vec::new());
        Some(
            [int, inst, cast_expr]
                .into_iter()
                .fold(Expr::const_(neg_name, vec![Level::zero()]), Expr::app),
        )
    }

    pub(in crate::source) fn int_zero_expr(&self) -> Option<Expr> {
        let int_name = Name::from_components(["Int"]);
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let inst_name = Name::from_components(["instOfNat"]);
        if !matches!(self.txn.env.find(&int_name), Some(ConstantInfo::Induct(_)))
            || self
                .txn
                .env
                .find(&of_nat_name)
                .is_none_or(|c| c.constant_val().level_params.len() != 1)
            || self
                .txn
                .env
                .find(&inst_name)
                .is_none_or(|c| !c.constant_val().level_params.is_empty())
        {
            return None;
        }
        let int = Expr::const_(int_name, Vec::new());
        let zero = Expr::lit(Literal::Nat(NatLit::from_limbs_le(Vec::new())));
        let inst = Expr::app(Expr::const_(inst_name, Vec::new()), zero.clone());
        Some(
            [int, zero, inst]
                .into_iter()
                .fold(Expr::const_(of_nat_name, vec![Level::zero()]), Expr::app),
        )
    }

    fn elimination_branch(
        &mut self,
        mut branch: ProofGoal,
        constructor: &ConstructorVal,
        context: &EliminationContext<'_>,
        alternative: Option<&Alternative<'_>>,
        hypotheses: &mut Vec<(Name, Name)>,
        induction_hypotheses: &mut HashSet<FVarId>,
    ) -> Result<
        (
            ProofGoal,
            Option<CaseBranch>,
            Option<matching::SourceBranchTyping>,
        ),
        NatDefinitionElabError,
    > {
        let &EliminationContext {
            parameters,
            levels,
            major,
            indices,
            original_target,
            reverted,
            induction,
            equations,
            recursive_source,
            source_match,
            trace_pattern,
            source_typing,
            empty_fields,
            track_substitutions,
            normalize_nat_ctors,
        } = context;
        let names = alternative.map_or(empty_fields.unwrap_or(&[]), |alt| alt.names.as_slice());
        let explicit_fields = alternative.is_some_and(|alt| alt.explicit_fields);
        let exact_fields = alternative.is_some_and(|alt| alt.exact_fields);
        let mut ctor = Expr::const_(constructor.base.name.clone(), levels.to_vec());
        for param in parameters {
            self.tick()?;
            ctor = Expr::app(ctor, param.clone());
        }
        let mut used = 0;
        let mut recursive_fields = Vec::new();
        let mut fields = Vec::new();
        let mut source_fields = Vec::new();
        for recursive_field in self.constructor_recursive_fields(constructor)? {
            self.tick()?;
            let consumes_name = !explicit_fields
                || matches!(
                    self.whnf(&branch.target)?.node(),
                    ExprNode::ForallE {
                        binder_info: BinderInfo::Default,
                        ..
                    }
                );
            let name = if consumes_name {
                if exact_fields && used >= names.len() {
                    return Err(error(TacticError::EliminationArity));
                }
                let name = names.get(used).cloned().unwrap_or_else(Name::anonymous);
                used += 1;
                name
            } else {
                Name::anonymous()
            };
            let local = self.elimination_binder(&mut branch, name, true)?;
            if source_typing.is_some() {
                source_fields.push(local.clone());
            }
            if recursive_field {
                recursive_fields.push(local.clone());
            }
            let value = Expr::fvar(local.id);
            if track_substitutions {
                fields.push(value.clone());
            }
            ctor = Expr::app(ctor, value);
        }
        for child in recursive_fields {
            self.tick()?;
            let mut name = if induction {
                let name = names.get(used).cloned().unwrap_or_else(Name::anonymous);
                used += 1;
                name
            } else {
                Name::anonymous()
            };
            if induction && equations.is_some() {
                let public = if recursive_source {
                    self.recursive_child_alias(&mut branch, &child)?
                } else {
                    name
                };
                name = self.fresh_name()?;
                hypotheses.push((name.clone(), public));
            }
            let ih = self.elimination_binder(&mut branch, name, induction)?;
            induction_hypotheses.insert(ih.id);
        }
        if names.len() > used {
            return Err(error(TacticError::EliminationArity));
        }
        // Reintroduce the exact dependent telescope, including let definitions.
        // Rebuilding from original declarations avoids whnf erasing those lets.
        let ctor_type = self
            .known_type(&ctor)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let result_indices = self.elimination_result_indices(
            &ctor_type,
            &constructor.induct,
            parameters.len(),
            indices.len(),
        )?;
        let branch_ctor = if (normalize_nat_ctors || alternative.is_some_and(|alt| alt.nat_offset))
            && constructor.base.name == Name::from_components(["Nat", "succ"])
        {
            self.nat_add_one_expr(&ctor).unwrap_or_else(|| ctor.clone())
        } else if (normalize_nat_ctors || alternative.is_some_and(|alt| alt.nat_lit_zero))
            && constructor.base.name == Name::from_components(["Nat", "zero"])
        {
            self.nat_zero_expr().unwrap_or_else(|| ctor.clone())
        } else if alternative.is_some_and(|alt| alt.int_nat_cast)
            && constructor.base.name == Name::from_components(["Int", "ofNat"])
        {
            self.int_nat_cast_expr(&ctor)
                .unwrap_or_else(|| ctor.clone())
        } else if alternative.is_some_and(|alt| alt.int_neg_nat_cast)
            && constructor.base.name == Name::from_components(["Int", "negSucc"])
        {
            self.int_neg_nat_cast_expr(&ctor)
                .unwrap_or_else(|| ctor.clone())
        } else {
            ctor.clone()
        };
        let mut int_of_nat_zero_pairs = Vec::new();
        if alternative.is_some_and(|alt| alt.int_lit_zero)
            && constructor.base.name == Name::from_components(["Nat", "zero"])
            && let Some(int_zero) = self.int_zero_expr()
        {
            let int_of_nat_major = Expr::app(
                Expr::const_(Name::from_components(["Int", "ofNat"]), Vec::new()),
                Expr::fvar(major.id.clone()),
            );
            if let Some(nat_cast_major) = self.int_nat_cast_expr(&int_of_nat_major) {
                int_of_nat_zero_pairs.push((nat_cast_major, int_zero.clone()));
            }
            int_of_nat_zero_pairs.push((int_of_nat_major, int_zero));
        }
        let synthetic_major = major.user_name.parent().is_anonymous()
            && matches!(major.user_name.leaf_view(), LeafView::Num(_))
            && !self.is_matrix_input_column(&major.user_name);
        let fold_nat_offset_succ = synthetic_major
            && alternative.is_some_and(|alt| alt.nat_offset)
            && constructor.base.name == Name::from_components(["Nat", "succ"]);
        let fold_nat_offset_zero = synthetic_major
            && alternative.is_some_and(|alt| alt.nat_lit_zero)
            && constructor.base.name == Name::from_components(["Nat", "zero"]);
        let nat_offset_pred = if fold_nat_offset_succ {
            match ctor.node() {
                ExprNode::App { f, a: pred }
                    if matches!(
                        f.node(),
                        ExprNode::Const { name, levels }
                            if *name == Name::from_components(["Nat", "succ"])
                                && levels.is_empty()
                    ) =>
                {
                    Some(pred.clone())
                }
                _ => None,
            }
        } else {
            None
        };
        let fold_nat_offset = fold_nat_offset_succ || fold_nat_offset_zero;
        let major_fvar = Expr::fvar(major.id.clone());
        let mut replacements: Vec<_> = indices
            .iter()
            .zip(result_indices)
            .map(|(local, value)| (local.id.clone(), value))
            .collect();
        replacements.push((major.id.clone(), branch_ctor.clone()));
        let first_introduced_field = branch.introduced.first().map(|local| local.id.clone());
        let mut trace_inputs = HashSet::new();
        let mut trace_reintroduced = Vec::new();
        for old in reverted {
            self.tick()?;
            let mut old_type = old.type_.clone();
            if fold_nat_offset {
                old_type =
                    self.fold_nat_offset_expr(&old_type, &major_fvar, nat_offset_pred.as_ref())?;
            }
            for (from, to) in &int_of_nat_zero_pairs {
                old_type = self.replace_exact_expr(&old_type, from, to)?;
            }
            let type_ = self.specialize_locals(&old_type, &replacements)?;
            let value = old
                .value
                .as_ref()
                .map(|value| {
                    let mut replaced = value.clone();
                    if fold_nat_offset {
                        replaced = self.fold_nat_offset_expr(
                            &replaced,
                            &major_fvar,
                            nat_offset_pred.as_ref(),
                        )?;
                    }
                    for (from, to) in &int_of_nat_zero_pairs {
                        replaced = self.replace_exact_expr(&replaced, from, to)?;
                    }
                    self.specialize_locals(&replaced, &replacements)
                })
                .transpose()?;
            let id = FVarId(self.fresh_name()?);
            if trace_pattern.is_some_and(|(_, inputs)| inputs.contains(&old.id)) {
                trace_inputs.insert(id.clone());
            } else if trace_pattern.is_some() {
                trace_reintroduced.push((old.id.clone(), id.clone()));
            }
            let eliminated_matrix_alias = !source_match
                && self.matrix_aliases.get(&old.id).is_some_and(
                    |target| matches!(target.node(), ExprNode::FVar { id } if *id == major.id),
                )
                && matches!(
                    old.value.as_ref().map(Expr::node),
                    Some(ExprNode::FVar { id }) if *id == major.id
                );
            let name = if names.contains(&old.user_name) || eliminated_matrix_alias {
                Name::anonymous()
            } else {
                old.user_name.clone()
            };
            // A generated input bound to the eliminated family's index now
            // denotes the constructor's actual result index. Carry that fact
            // through later reversion, including a split on another column.
            if source_match
                && old.user_name.parent().is_anonymous()
                && matches!(old.user_name.leaf_view(), LeafView::Num(_))
                && (self.matrix_refined_indices.contains(&old.id)
                    || matches!(old.value.as_ref().map(Expr::node), Some(ExprNode::FVar { id }) if indices.iter().any(|index| index.id == *id)))
            {
                self.matrix_refined_indices.insert(id.clone());
            }
            if self.excluded_local_instances.contains(&old.id) {
                self.excluded_local_instances.insert(id.clone());
            }
            if self.match_reintroduced_discriminants.contains(&old.id) {
                self.match_reintroduced_discriminants.insert(id.clone());
                if let Some(existing) = self.reverted_match_discriminants.get(&old.id).cloned()
                    && self.txn.lctx.find(&existing).is_some()
                {
                    self.reverted_match_discriminants
                        .insert(id.clone(), existing);
                } else if !source_match && let Some(anchor) = &first_introduced_field {
                    self.reverted_match_discriminants
                        .insert(id.clone(), anchor.clone());
                }
            }
            if self.matrix_aliases.contains_key(&old.id)
                && let Some(alias) = &value
                && matches!(alias.node(), ExprNode::FVar { .. })
            {
                self.matrix_aliases.insert(id.clone(), alias.clone());
            }
            let local = LocalDecl {
                id: id.clone(),
                user_name: name,
                type_,
                value,
                binder_info: old.binder_info,
                index: self.txn.lctx.len(),
            };
            add_local(&mut self.txn.lctx, &local);
            branch.introduced.push(local);
            replacements.push((old.id.clone(), Expr::fvar(id)));
        }
        let mut specialized_target = original_target.clone();
        if fold_nat_offset {
            specialized_target = self.fold_nat_offset_expr(
                &specialized_target,
                &major_fvar,
                nat_offset_pred.as_ref(),
            )?;
        }
        for (from, to) in &int_of_nat_zero_pairs {
            specialized_target = self.replace_exact_expr(&specialized_target, from, to)?;
        }
        branch.target = self.specialize_locals(&specialized_target, &replacements)?;
        // A source expression can refer to its original discriminant in every
        // branch, unlike a tactic which deliberately removes the selected local.
        // Reintroduce that name as the actual constructor, never the outer input.
        // Source field binders take precedence when they shadow the old name.
        if source_match && !major.user_name.is_anonymous() && !names.contains(&major.user_name) {
            let local = LocalDecl {
                id: FVarId(self.fresh_name()?),
                user_name: major.user_name.clone(),
                type_: ctor_type.clone(),
                value: Some(branch_ctor.clone()),
                binder_info: BinderInfo::Default,
                index: self.txn.lctx.len(),
            };
            if let Some((after, _)) = trace_pattern {
                self.trace_pattern_cases.insert(
                    local.id.clone(),
                    crate::source::trace::PatternCase {
                        after: after.clone(),
                        original: major.id.clone(),
                        user_name: self
                            .trace_local_names
                            .get(&major.id)
                            .unwrap_or(&major.user_name)
                            .clone(),
                        type_: major.type_.clone(),
                        binder_info: major.binder_info,
                        inputs: trace_inputs,
                        reintroduced: trace_reintroduced,
                        display: None,
                    },
                );
            }
            if self.matrix_column_owner_of(&major.user_name).is_some() {
                self.excluded_local_instances.insert(local.id.clone());
            }
            self.match_reintroduced_discriminants
                .insert(local.id.clone());
            add_local(&mut self.txn.lctx, &local);
            branch.introduced.push(local);
        }
        let mut whole_local = None;
        if let Some(whole) = alternative.and_then(|alt| alt.whole.as_ref()) {
            let local = LocalDecl {
                id: FVarId(self.fresh_name()?),
                user_name: whole.clone(),
                type_: ctor_type,
                value: Some(branch_ctor),
                binder_info: BinderInfo::Default,
                index: self.txn.lctx.len(),
            };
            add_local(&mut self.txn.lctx, &local);
            whole_local = Some(local.clone());
            branch.introduced.push(local);
        }
        if source_match {
            self.bind_record_matrix_projections(&mut branch.introduced)?;
        }
        branch.lctx = self.txn.lctx.clone();
        let mut source = source_typing
            .map(|source| {
                self.source_match_branch_typing(source, &ctor, &source_fields, whole_local.as_ref())
            })
            .transpose()?;
        if let Some(source) = &mut source {
            source.replacements.extend(replacements.iter().cloned());
        }
        let tracked = track_substitutions.then(|| CaseBranch {
            constructor: constructor.base.name.clone(),
            fields,
            substitutions: vec![CaseSubstitution {
                eliminated: indices.len() + 1,
                replacements,
            }],
        });
        Ok((branch, tracked, source))
    }

    pub(in crate::source) fn eliminate_proof_terms<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        mut goal: ProofGoal,
        args: &'a [Syntax],
        induction: bool,
        targets: Vec<(Option<Name>, Typed)>,
    ) -> Result<(), NatDefinitionElabError> {
        let mut selected = Vec::with_capacity(targets.len());
        for (equation, term) in targets {
            self.tick()?;
            // A plain local retains the original dependency-aware behavior. In
            // particular, dependent hypotheses are specialized with the branches.
            if equation.is_none()
                && let ExprNode::FVar { id } = term.value.node()
            {
                selected.push(id.clone());
            } else {
                // Generalize a computed term (or a named equation) before elimination.
                // The equation is a dependent local: the ordinary motive reverts and
                // reintroduces it as `e = constructor ...` in each branch. The parent
                // specializes the universal proof with the actual term and Eq.refl.
                let name = self.fresh_name()?;
                let (next_goal, discriminant) =
                    self.generalized_proof_goal(proof, goal, name, equation, term)?;
                goal = next_goal;
                selected.push(discriminant);
            }
        }
        let parts = tactic_parts(args, induction)?;
        if let Some(using_syntax) = parts.using {
            self.txn.lctx = goal.lctx.clone();
            self.resolve_instances(false)?;
            self.flush(false)?;
            let Syntax::Ident { val, .. } = using_syntax else {
                return Err(error(TacticError::MalformedScript));
            };
            let (Some(elim_name), _) = self.resolve_unambiguous_identifier_name(using_syntax)?
            else {
                return Err(failure(SourceInferenceError::UnknownConstant(val.clone())));
            };
            let mut majors = Vec::with_capacity(selected.len());
            for id in &selected {
                self.tick()?;
                let mut major = self
                    .txn
                    .lctx
                    .find(id)
                    .cloned()
                    .ok_or_else(|| error(TacticError::EliminationLocal))?;
                if induction {
                    let mut aliases = HashSet::new();
                    while let Some(value) = &major.value {
                        self.tick()?;
                        let ExprNode::FVar { id } = value.node() else {
                            break;
                        };
                        if !aliases.insert(major.id.clone()) {
                            return Err(error(TacticError::EliminationLocal));
                        }
                        let Some(local) = self.txn.lctx.find(id) else {
                            break;
                        };
                        major = local.clone();
                    }
                }
                majors.push(major);
            }
            return self
                .eliminate_with_custom_eliminator(
                    proof,
                    goal,
                    &elim_name,
                    &majors,
                    parts.generalized,
                    parts.scoped,
                    parts.pre_tactic,
                    parts.rows,
                    induction,
                )
                .map(|_| ());
        }
        let [discriminant] = selected.as_slice() else {
            return Err(error(TacticError::MalformedScript));
        };
        self.eliminate_proof_goal_with_indices(
            proof,
            goal,
            &EliminationSyntax::Tactic(args),
            induction,
            Some(discriminant),
            None,
        )
    }

    /// Source matches use the same checked branch-equation backend as `cases`,
    /// but return their original term syntax to the outer iterative elaborator.
    /// Bind every discriminant, even an ignored expression, in the final term.
    /// Replace every closed subterm of `expr` definitionally equal to `pattern`
    /// with `replacement`, using the pin's `kabstract` matching rule.
    fn replace_defeq_with(
        &mut self,
        expr: &Expr,
        pattern: &Expr,
        replacement: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let abstracted = self.kabstract_defeq(expr, pattern)?;
        if !abstracted.has_loose_bvars() {
            return Ok((expr.clone(), false));
        }
        Ok((self.substitute(&abstracted, replacement)?, true))
    }

    /// Whether `decl` belongs to the current non-generalizing match rather than
    /// an outer user context or an enclosing pattern matrix.
    fn owned_by_non_generalizing_match(
        &self,
        decl: &LocalDecl,
        major_id: &FVarId,
        matrix_owner: Option<u64>,
        after_major: bool,
    ) -> bool {
        if &decl.id == major_id {
            return true;
        }
        if let Some(owner) = matrix_owner {
            self.matrix_column_owner_of(&decl.user_name) == Some(owner)
        } else {
            after_major
        }
    }

    /// Before running `eliminate_constrained_indices` for `(generalizing := false)`,
    /// ensure index-equation substitution cannot rewrite an outer user local that
    /// another outer user local depends on.
    fn ensure_non_generalizing_constrained_indices_safe(
        &mut self,
        goal: &ProofGoal,
        major_id: &FVarId,
        matrix_owner: Option<u64>,
        index_values: &[Expr],
    ) -> Result<(), NatDefinitionElabError> {
        let mut index_unowned = HashSet::new();
        let mut seen_major = false;
        let mut owned_ids = HashSet::from([major_id.clone()]);
        for decl in goal.lctx.decls() {
            if &decl.id == major_id {
                seen_major = true;
                continue;
            }
            if self.owned_by_non_generalizing_match(decl, major_id, matrix_owner, seen_major) {
                owned_ids.insert(decl.id.clone());
            }
        }
        for value in index_values {
            for id in self.elimination_reads(value)? {
                if !owned_ids.contains(&id) {
                    index_unowned.insert(id);
                }
            }
        }
        if index_unowned.is_empty() {
            return Ok(());
        }
        for decl in goal.lctx.decls() {
            if owned_ids.contains(&decl.id) {
                continue;
            }
            let mut reads = self.elimination_reads(&decl.type_)?;
            if let Some(value) = &decl.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if !reads.is_disjoint(&index_unowned) {
                return Err(failure(SourceInferenceError::Match(
                    matching::MatchError::UnsupportedGeneralization,
                )));
            }
        }
        Ok(())
    }

    pub(in crate::source) fn start_refined_match<'a>(
        &mut self,
        parts: matching::MatchParts<'a>,
        major: Typed,
        expected: Option<Expr>,
        recursive: bool,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let target = match expected {
            Some(expected) => self.instantiate(&expected)?,
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        let source_match = if recursive {
            None
        } else {
            self.source_match_typing(parts, &major, &target)?
        };
        let (root, mut goal) = self.proof_goal(target.clone())?;
        let mut proof = ProofState {
            extent: None,
            saved,
            target,
            root,
            instructions: Vec::new(),
            cursor: 0,
            work: Vec::new(),
            controls: Vec::new(),
            owned_frame: None,
        };
        let refined = if parts.equation.is_none()
            && (recursive
                || (parts.generated || parts.generalizing)
                    && !parts.is_conditional()
                    && matches!(major.value.node(), ExprNode::FVar { .. }))
        {
            self.refined_discriminant(&parts, &major, &proof.target, recursive)?
        } else {
            None
        };
        let local = if let Some(equation) = parts.equation {
            // Generalize with an actual Eq obligation. Each minor receives
            // `original = constructor ...`; the parent supplies Eq.refl for
            // the original discriminant. The source binder has no authority.
            if recursive {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            let equality = match matching::conditional_binding(equation)? {
                Some(name) => name.clone(),
                None => self.fresh_name()?,
            };
            // When matching with an equality binder (`match h : s with ...`) inside
            // course-of-values (`brecOn`) structural recursion, revert any active
            // `below` dictionary whose type depends on the discriminant `s` into the
            // goal before generalizing `s`, then re-introduce the generalized `below`
            // after `name` and `h`. The enclosing `below` stays in scope too so both
            // `s'` and deeper subterms can be lowered in `lower_course_call`.
            let mut reverted_belows: Vec<Name> = Vec::new();
            if let ExprNode::FVar { id: major_id } = major.value.node() {
                let course_names: Vec<Name> = self
                    .recursion
                    .iter()
                    .chain(&self.enclosing_recursions)
                    .filter_map(|r| r.course_name().cloned())
                    .collect();
                let mut to_revert: Vec<LocalDecl> = Vec::new();
                for course_name in course_names {
                    if let Some(below) = goal
                        .lctx
                        .decls()
                        .iter()
                        .rev()
                        .find(|decl| decl.user_name == course_name)
                        .cloned()
                        && self.elimination_reads(&below.type_)?.contains(major_id)
                        && !to_revert.iter().any(|existing| existing.id == below.id)
                    {
                        to_revert.push(below);
                    }
                }
                for below in to_revert.into_iter().rev() {
                    let current_target = self.instantiate(&goal.target)?;
                    let abstracted = current_target
                        .abstract_fvar(&below.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    let reverted_target = Expr::forall_e(
                        below.user_name.clone(),
                        below.type_.clone(),
                        abstracted,
                        BinderInfo::Default,
                    );
                    let (rev_root, rev_goal) = self.proof_goal(reverted_target)?;
                    self.inherit_goal_tag(&goal, &rev_goal);
                    proof
                        .work
                        .push(Work::Close(goal, Expr::app(rev_root, Expr::fvar(below.id))));
                    reverted_belows.push(below.user_name);
                    goal = rev_goal;
                }
            }
            let name = self.fresh_name()?;
            let (mut child, id) =
                self.generalized_proof_goal(&mut proof, goal, name, Some(equality), major)?;
            for below_name in reverted_belows.into_iter().rev() {
                self.introduce_proof_binder(&mut child, below_name)?;
                child.lctx = self.txn.lctx.clone();
            }
            goal = child;
            self.txn
                .lctx
                .find(&id)
                .cloned()
                .ok_or_else(|| error(TacticError::EliminationLocal))?
        } else if let Some(local) = refined {
            if recursive {
                self.recursive_match(&major.value);
            }
            local
        } else if !parts.generalizing
            && !parts.generated
            && !parts.is_conditional()
            && !self.instantiate(&proof.target)?.has_expr_mvar()
            && !self.instantiate(&major.value)?.has_expr_mvar()
            && !self.instantiate(&major.type_)?.has_expr_mvar()
            && self
                .kabstract_defeq(&proof.target, &major.value)?
                .has_loose_bvars()
        {
            let name = self.fresh_name()?;
            let (child, id) = self.generalized_proof_goal_with(
                &mut proof,
                goal,
                name,
                None,
                major,
                |context, target, expression, marker| {
                    let abstracted = context.kabstract_defeq(target, expression)?;
                    context.substitute(&abstracted, marker)
                },
            )?;
            goal = child;
            self.txn
                .lctx
                .find(&id)
                .cloned()
                .ok_or_else(|| error(TacticError::EliminationLocal))?
        } else {
            let local = LocalDecl {
                id: FVarId(self.fresh_name()?),
                user_name: Name::anonymous(),
                type_: major.type_,
                value: Some(major.value),
                binder_info: BinderInfo::Default,
                index: self.txn.lctx.len(),
            };
            add_local(&mut self.txn.lctx, &local);
            goal.lctx = self.txn.lctx.clone();
            goal.introduced.push(local.clone());
            local
        };
        self.eliminate_proof_goal_with_indices(
            &mut proof,
            goal,
            &if recursive {
                EliminationSyntax::RecursiveMatch(parts)
            } else {
                EliminationSyntax::Match(parts, source_match.map(Box::new))
            },
            recursive,
            Some(&local.id),
            None,
        )?;
        Ok(proof)
    }

    /// The local a match on a free variable refines, or `None` when the pin would not refine it.
    ///
    /// The pin's match elaborator (vendored Lean/Elab/Match.lean, `generalize`, and
    /// `mkMotive`) keeps the discriminant in scope. It refines it only where the motive
    /// mentions it, abstracting it in the expected type, or where a later local depends on it
    /// (`getFVarsToGeneralize … (ignoreLetDecls := true)`, which skips `let`s and
    /// instance-implicit locals). When nothing does, every branch sees the outer context
    /// unchanged. Refining anyway would replace the local in each branch's context, so a hole
    /// made outside the match (`Id ?α`'s `?α`) could not be solved from inside a branch. A
    /// recursive match always refines: its recursive calls are lowered on that local.
    fn refined_discriminant(
        &mut self,
        parts: &matching::MatchParts<'_>,
        major: &Typed,
        target: &Expr,
        recursive: bool,
    ) -> Result<Option<LocalDecl>, NatDefinitionElabError> {
        let ExprNode::FVar { id } = major.value.node() else {
            return Err(error(TacticError::EliminationLocal));
        };
        let mut local = self
            .txn
            .lctx
            .find(id)
            .cloned()
            .ok_or_else(|| error(TacticError::EliminationLocal))?;
        if parts.generated && !recursive && !parts.generalizing {
            // Preserve outer user locals and enclosing matrices untouched:
            // eliminate this matrix's own generated column directly instead of
            // following its alias back to an outer user FVar.
            return Ok(Some(local));
        }
        // A named pattern proof needs the constructor even when the target
        // ignores the discriminant. Keep the private receiver before following
        // aliases. Refining its source variable would also refine the outer
        // context, allowing the pattern proof to stand for an unrelated term.
        let receiver = (parts.generated && self.matrix_equality_columns.contains(&local.user_name))
            .then(|| local.clone());
        if !recursive && (parts.generated || parts.generalizing) {
            // Matrix columns (and pattern-bound source aliases from `fun ⟨a, h⟩ => …`
            // recorded in `self.matrix_aliases`) are checked single-evaluation lets.
            // Follow exact aliases — never user-written `let` bindings on a non-generated
            // match — so abstraction also refines sibling pattern fields and later inputs
            // whose types mention the original local.
            let course = self
                .recursion
                .iter()
                .chain(&self.enclosing_recursions)
                .any(recursion::Recursion::uses_course_of_values);
            let mut visited = HashSet::new();
            while let Some(value) = &local.value {
                self.tick()?;
                if !parts.generated && !self.matrix_aliases.contains_key(&local.id) {
                    break;
                }
                // A source `let saved := n` is not the structural input `n`.
                // Following it would generalize `below n` over `saved` and
                // manufacture a recursive dictionary the pin cannot obtain.
                // Only the matrix compiler's unspellable aliases may cross
                // this boundary, as in `well_founded_match_input`.
                if course
                    && (!local.user_name.parent().is_anonymous()
                        || !matches!(
                            local.user_name.leaf_view(),
                            fln_core::name::LeafView::Num(_)
                        ))
                {
                    break;
                }
                let ExprNode::FVar { id } = value.node() else {
                    break;
                };
                if !visited.insert(local.id.clone()) {
                    return Err(error(TacticError::EliminationLocal));
                }
                let Some(original) = self.txn.lctx.find(id) else {
                    break;
                };
                local = original.clone();
            }
        }
        if recursive {
            return Ok(Some(local));
        }
        // The locals that depend on the discriminant, through non-`let` locals only.
        let mut dependents = HashSet::from([local.id.clone()]);
        let mut generalized = false;
        let decls = self.txn.lctx.decls().to_vec();
        for decl in decls.iter().skip_while(|decl| decl.id != local.id).skip(1) {
            self.tick()?;
            if decl.value.is_some() || decl.binder_info == BinderInfo::InstImplicit {
                continue;
            }
            if self
                .elimination_reads(&decl.type_)?
                .iter()
                .any(|id| dependents.contains(id))
            {
                dependents.insert(decl.id.clone());
                generalized = true;
            }
        }
        let motive = self
            .elimination_reads(target)?
            .iter()
            .any(|id| dependents.contains(id));
        // A compound discriminant bound as a matrix input (`let #k := f a`) may
        // occur in the expected type or in a later matrix column's type even
        // though `#k` itself does not.
        let mut compound_motive = false;
        if parts.generated
            && self.is_matrix_input_column(&local.user_name)
            && let Some(value) = &local.value
        {
            let value = self.instantiate(value)?;
            if self.kabstract_defeq(target, &value)?.has_loose_bvars() {
                compound_motive = true;
            } else if let Some(owner) = self.matrix_column_owner_of(&local.user_name) {
                for decl in decls.iter().skip_while(|decl| decl.id != local.id).skip(1) {
                    self.tick()?;
                    if self.matrix_column_owner_of(&decl.user_name) == Some(owner)
                        && self.kabstract_defeq(&decl.type_, &value)?.has_loose_bvars()
                    {
                        compound_motive = true;
                        break;
                    }
                }
            }
        }
        // A private field column reused by another named/positional layout needs this
        // constructor fact in later generated splits. These names are made by the matrix
        // compiler; ordinary source locals still follow the pin's motive/dependency rule.
        let shared = parts.generated && self.matrix_shared_columns.contains(&local.user_name);
        Ok((generalized || motive || shared || compound_motive)
            .then_some(local)
            .or(receiver))
    }

    /// Whether `target` certainly lives outside `Prop`: its sort is a successor level.
    /// An unknown type or an unresolved level is not judged, so this never refuses
    /// a goal that might still be a proposition.
    fn goal_outside_prop(&mut self, target: &Expr) -> Result<bool, NatDefinitionElabError> {
        let target = self.instantiate(target)?;
        let Some(sort) = self.known_type(&target)? else {
            return Ok(false);
        };
        let sort = self.whnf(&sort)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level }
            if matches!(level.view(), fln_core::level::LevelView::Succ(_))))
    }

    pub(super) fn eliminate_proof_goal_with_indices<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        input: &EliminationSyntax<'a>,
        induction: bool,
        selected: Option<&FVarId>,
        equations: Option<&index_equations::IndexEquations>,
    ) -> Result<(), NatDefinitionElabError> {
        self.eliminate_proof_goal_with_substitutions(
            proof, goal, input, induction, selected, equations,
        )
        .map(|_| ())
    }

    pub(super) fn eliminate_proof_goal_with_substitutions<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        input: &EliminationSyntax<'a>,
        induction: bool,
        selected: Option<&FVarId>,
        equations: Option<&index_equations::IndexEquations>,
    ) -> Result<CaseBranches, NatDefinitionElabError> {
        let (target_name, explicit, scoped, pre_tactic, rows) = match input {
            EliminationSyntax::Tactic(args) => {
                let parts = tactic_parts(args, induction)?;
                let name = match parts.targets.first().map(|(target, _)| *target) {
                    Some(Syntax::Ident { val, .. }) => val.clone(),
                    _ if selected.is_some() => Name::anonymous(),
                    _ => return Err(error(TacticError::EliminationLocal)),
                };
                (
                    name,
                    parts.generalized,
                    parts.scoped,
                    parts.pre_tactic,
                    parts.rows,
                )
            }
            EliminationSyntax::Match(..) | EliminationSyntax::RecursiveMatch(_) => {
                (Name::anonymous(), &[][..], true, None, &[][..])
            }
            EliminationSyntax::EmptyMatrix(_)
            | EliminationSyntax::RCases(_)
            | EliminationSyntax::SplitMatch { .. } => {
                (Name::anonymous(), &[][..], false, None, &[][..])
            }
        };
        self.resolve_instances(false)?;
        self.flush(false)?;
        let mut major = selected
            .and_then(|id| self.txn.lctx.find(id))
            .or_else(|| self.txn.lctx.find_by_user_name(&target_name))
            .cloned()
            .ok_or_else(|| error(TacticError::EliminationLocal))?;
        // A transparent local alias names the same induction input. Keep its
        // checked let in the dependency cone, but generalize the underlying
        // local so occurrences of either name follow the constructor branch.
        // Do not reduce arbitrary let values or discard their annotations.
        if induction && equations.is_none() {
            let mut aliases = HashSet::new();
            while let Some(value) = &major.value {
                self.tick()?;
                let ExprNode::FVar { id } = value.node() else {
                    break;
                };
                if !aliases.insert(major.id.clone()) {
                    return Err(error(TacticError::EliminationLocal));
                }
                let Some(local) = self.txn.lctx.find(id) else {
                    break;
                };
                major = local.clone();
            }
        }
        if matches!(input, EliminationSyntax::Tactic(_))
            && equations.is_none()
            && self.source_scope.options.get_bool(
                &Name::from_components(["tactic", "customEliminators"]),
                true,
            )
        {
            let target_type = self.instantiate(&major.type_)?;
            let target_type = self.head_beta(target_type)?;
            let mut key_head = &target_type;
            loop {
                self.tick()?;
                match key_head.node() {
                    ExprNode::App { f, .. } => key_head = f,
                    ExprNode::MData { expr, .. } => key_head = expr,
                    _ => break,
                }
            }
            if let ExprNode::Const {
                name: target_type_name,
                ..
            } = key_head.node()
                && let Some(elim_name) = crate::custom_eliminators::lookup(
                    &self.txn.env,
                    &self.source_scope.custom_eliminator_scopes,
                    induction,
                    std::slice::from_ref(target_type_name),
                )
                .map_err(super::scope::eliminators::custom_error)?
            {
                return self.eliminate_with_custom_eliminator(
                    proof,
                    goal,
                    &elim_name,
                    std::slice::from_ref(&major),
                    explicit,
                    scoped,
                    pre_tactic,
                    rows,
                    induction,
                );
            }
        }
        let family_type = self.whnf(&major.type_)?;
        let mut head = &family_type;
        let mut parameters = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            parameters.push(a.clone());
            head = f;
        }
        parameters.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let rec_name = Name::str(name.clone(), "rec");
        let Some(ConstantInfo::Rec(rec)) = self.txn.env.find(&rec_name).cloned() else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        // The pin's `induction` tactic applies the recursor itself; `cases` and `match`
        // use `casesOn`, which its code generator compiles (`codegen.rs`).
        if induction && matches!(input, EliminationSyntax::Tactic(_)) {
            self.note_source_recursor(&rec_name);
        }
        // `cases` on a nested family takes the mutual specialization, its auxiliaries' motives
        // included. The pin's `induction` refuses one: its recursor has several motives.
        if family.is_unsafe
            || family.all.is_empty()
            || family.all.len() > 8
            || !family.all.contains(name)
            || (induction && (family.all.len() > 1 || family.num_nested != 0))
            || parameters.len() != family.num_params as usize + family.num_indices as usize
            || levels.len() != family.base.level_params.len()
            || rec.is_unsafe
            || rec.num_params != family.num_params
            || rec.num_indices != family.num_indices
            || rec.num_motives as usize != family.all.len() + family.num_nested as usize
            || (rec.num_motives == 1 && rec.num_minors as usize != family.ctors.len())
            || rec.rules.len() != family.ctors.len()
            || rec.all != family.all
        {
            return Err(error(TacticError::UnsupportedEliminator));
        }
        if family.ctors.len() > 256 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let index_values = parameters.split_off(family.num_params as usize);
        // The pin's `induction` adds the major's indices as implicit targets and
        // requires each to be a distinct local (`checkInductionTargets`). Only
        // `cases` and `match` refine non-variable or repeated indices.
        if induction && equations.is_none() && matches!(input, EliminationSyntax::Tactic(_)) {
            let mut seen = HashSet::new();
            for value in &index_values {
                self.tick()?;
                let value = self.instantiate(value)?;
                let ExprNode::FVar { id } = value.node() else {
                    return Err(error(TacticError::InductionIndexNotVariable));
                };
                if !seen.insert(id.clone()) {
                    return Err(error(TacticError::InductionIndexRepeated));
                }
            }
            for parameter in &parameters {
                if !self.elimination_reads(parameter)?.is_disjoint(&seen) {
                    return Err(error(TacticError::InductionMotiveMismatch));
                }
            }
            // A recursor with no universe of its own eliminates only into `Prop`: the
            // pin's `induction` refuses a goal that is certainly not a proposition while
            // assigning the motive ("Type mismatch when assigning motive").
            if rec.base.level_params.len() == family.base.level_params.len()
                && self.goal_outside_prop(&goal.target)?
            {
                return Err(error(TacticError::InductionMotiveMismatch));
            }
        }
        let non_generalizing_match = matches!(
            input,
            EliminationSyntax::Match(parts, _) if !parts.generalizing
        );
        let matrix_owner = match input {
            EliminationSyntax::Match(parts, _) if parts.generated => {
                self.matrix_column_owner_of(&major.user_name)
            }
            _ => None,
        };
        let evidence_matrix_owner = match input {
            EliminationSyntax::Match(parts, _) if parts.generated => {
                if let Syntax::Ident { val, .. } = parts.discriminant
                    && let Some(owner) = self.matrix_column_owner_of(val)
                {
                    Some(owner)
                } else {
                    matrix_owner
                }
            }
            EliminationSyntax::RecursiveMatch(parts) => {
                if let Syntax::Ident { val, .. } = parts.discriminant
                    && let Some(owner) = self.matrix_column_owner_of(val)
                {
                    Some(owner)
                } else {
                    self.matrix_column_owner_of(&major.user_name)
                }
            }
            _ => None,
        };
        let is_matrix_input_let = match input {
            EliminationSyntax::Match(parts, _) if parts.generated => {
                equations.is_none()
                    && major.value.is_some()
                    && self.is_matrix_input_column(&major.user_name)
            }
            _ => false,
        };
        let recursive_source = matches!(input, EliminationSyntax::RecursiveMatch(_));
        if recursive_source && equations.is_none() {
            return self.eliminate_constrained_indices(
                proof,
                goal,
                input,
                true,
                &major,
                &family,
                levels,
                &parameters,
                &index_values,
            );
        }
        let indices = match self.elimination_index_locals(&index_values) {
            Ok(indices) => indices,
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                matching::MatchError::UnrefinedIndices,
            ))) if equations.is_none() => {
                if non_generalizing_match {
                    self.ensure_non_generalizing_constrained_indices_safe(
                        &goal,
                        &major.id,
                        matrix_owner,
                        &index_values,
                    )?;
                }
                return self.eliminate_constrained_indices(
                    proof,
                    goal,
                    input,
                    induction,
                    &major,
                    &family,
                    levels,
                    &parameters,
                    &index_values,
                );
            }
            Err(error) => return Err(error),
        };
        let index_ids: HashSet<_> = indices.iter().map(|local| local.id.clone()).collect();
        if equations.is_none() {
            if matches!(
                input,
                EliminationSyntax::Match(..) | EliminationSyntax::EmptyMatrix(_)
            ) && self.match_has_field_indices(&family)?
            {
                if non_generalizing_match {
                    self.ensure_non_generalizing_constrained_indices_safe(
                        &goal,
                        &major.id,
                        matrix_owner,
                        &index_values,
                    )?;
                }
                return self.eliminate_constrained_indices(
                    proof,
                    goal,
                    input,
                    induction,
                    &major,
                    &family,
                    levels,
                    &parameters,
                    &index_values,
                );
            }
            for parameter in &parameters {
                if !self.elimination_reads(parameter)?.is_disjoint(&index_ids) {
                    if non_generalizing_match {
                        self.ensure_non_generalizing_constrained_indices_safe(
                            &goal,
                            &major.id,
                            matrix_owner,
                            &index_values,
                        )?;
                    }
                    return self.eliminate_constrained_indices(
                        proof,
                        goal,
                        input,
                        induction,
                        &major,
                        &family,
                        levels,
                        &parameters,
                        &index_values,
                    );
                }
            }
        }
        let mut removed = HashSet::from([major.id.clone()]);
        if recursive_source {
            removed.extend(self.constrained_recursive_parameters(&parameters)?);
        }
        if non_generalizing_match {
            // Keep unowned outer index locals in `retained` so outer hypotheses
            // depending on them remain untouched, while still abstracting those
            // indices in the motive and generalizing intra-matrix columns that
            // depend on them.
            for index in &indices {
                if self.owned_by_non_generalizing_match(index, &major.id, matrix_owner, false) {
                    removed.insert(index.id.clone());
                }
            }
        } else {
            removed.extend(index_ids.iter().cloned());
        }
        let generalized_major = equations.and_then(|equations| equations.induction_major.as_ref());
        if let Some(original) = generalized_major {
            removed.insert(original.clone());
        }
        if !explicit.is_empty() {
            if !induction {
                return Err(error(TacticError::InvalidGeneralization));
            }
            // The names alone: `tactic_parts` read the `generalizing` keyword.
            for name in explicit {
                self.tick()?;
                let Syntax::Ident { val, .. } = name else {
                    return Err(error(TacticError::InvalidGeneralization));
                };
                let local = goal
                    .lctx
                    .find_by_user_name(val)
                    .ok_or_else(|| error(TacticError::InvalidGeneralization))?;
                if !removed.insert(local.id.clone()) {
                    return Err(error(TacticError::InvalidGeneralization));
                }
            }
        }
        let mut dependency_seeds = removed.clone();
        dependency_seeds.extend(index_ids.iter().cloned());
        let mut abstracted_exprs: Vec<(Expr, FVarId)> = Vec::new();
        if is_matrix_input_let && let Some(value) = &major.value {
            abstracted_exprs.push((self.instantiate(value)?, major.id.clone()));
        }
        let mut rewritten_types: HashMap<FVarId, Expr> = HashMap::new();
        let mut promoted_to_param: HashSet<FVarId> = HashSet::new();
        // Local contexts are ordered telescopes: one forward pass computes the
        // transitive dependency cone once explicitly generalized locals are known.
        let mut seen_major = false;
        let mut cleared_self: HashSet<FVarId> = HashSet::new();
        for local in goal.lctx.decls() {
            if local.id == major.id {
                seen_major = true;
                continue;
            }
            if let Some(cleared) = self.elimination_clears_self(local, &dependency_seeds)? {
                if cleared {
                    cleared_self.insert(local.id.clone());
                }
                continue;
            }
            if non_generalizing_match
                && !self.owned_by_non_generalizing_match(local, &major.id, matrix_owner, seen_major)
            {
                continue;
            }
            let owned_matrix_column = matrix_owner
                .is_some_and(|owner| self.matrix_column_owner_of(&local.user_name) == Some(owner));
            let mut effective_type = self.instantiate(&local.type_)?;
            let mut type_rewritten = false;
            if !abstracted_exprs.is_empty() && owned_matrix_column {
                for (expr, replacement_id) in abstracted_exprs.iter().rev() {
                    let (rewritten, changed) = self.replace_defeq_with(
                        &effective_type,
                        expr,
                        &Expr::fvar(replacement_id.clone()),
                    )?;
                    if changed {
                        effective_type = rewritten;
                        type_rewritten = true;
                    }
                }
            }
            let mut reads = self.elimination_reads(&effective_type)?;
            let type_reads_seed = reads.iter().any(|id| dependency_seeds.contains(id));
            // When a dependent match column aliases a local already being reverted
            // in the same elimination (e.g. `_c1 := P` in `match n, P, H`), keep the
            // `let` alias intact instead of promoting it to a fresh opaque parameter
            // disconnected from `P` and from later hypotheses such as `H : Decidable (P ...)`.
            let value_is_reverted_fvar = matches!(
                local.value.as_ref().map(Expr::node),
                Some(ExprNode::FVar { id }) if removed.contains(id)
            );
            let promoted = local.value.is_some()
                && (type_rewritten
                    || (!value_is_reverted_fvar
                        && ((type_reads_seed && self.is_matrix_input_column(&local.user_name))
                            || (non_generalizing_match
                                && reads
                                    .iter()
                                    .any(|id| index_ids.contains(id) && !removed.contains(id))))));
            if !promoted && let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if type_rewritten || reads.iter().any(|id| dependency_seeds.contains(id)) {
                removed.insert(local.id.clone());
                dependency_seeds.insert(local.id.clone());
                if type_rewritten {
                    rewritten_types.insert(local.id.clone(), effective_type);
                }
                if promoted {
                    promoted_to_param.insert(local.id.clone());
                    if let Some(value) = &local.value {
                        abstracted_exprs.push((self.instantiate(value)?, local.id.clone()));
                    }
                }
            }
        }
        let mut effective_target = self.instantiate(&goal.target)?;
        for (expr, replacement_id) in abstracted_exprs.iter().rev() {
            let (rewritten, _) = self.replace_defeq_with(
                &effective_target,
                expr,
                &Expr::fvar(replacement_id.clone()),
            )?;
            effective_target = rewritten;
        }
        if self
            .elimination_reads(&major.type_)?
            .iter()
            .any(|id| removed.contains(id) && !index_ids.contains(id))
        {
            return Err(error(TacticError::InvalidGeneralization));
        }
        for parameter in &parameters {
            if self
                .elimination_reads(parameter)?
                .iter()
                .any(|id| dependency_seeds.contains(id))
            {
                return Err(error(TacticError::InvalidGeneralization));
            }
        }
        let mut preceding_indices = HashSet::new();
        for index in &indices {
            if self
                .elimination_reads(&index.type_)?
                .iter()
                .any(|id| dependency_seeds.contains(id) && !preceding_indices.contains(id))
            {
                return Err(error(TacticError::InvalidGeneralization));
            }
            preceding_indices.insert(index.id.clone());
        }
        let mut reverted: Vec<_> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| {
                local.id != major.id
                    && !index_ids.contains(&local.id)
                    && removed.contains(&local.id)
            })
            .map(|local| {
                let mut local = local.clone();
                if let Some(type_) = rewritten_types.get(&local.id) {
                    local.type_ = type_.clone();
                }
                if Some(&local.id) == generalized_major || promoted_to_param.contains(&local.id) {
                    // The selected input (or a matrix column whose type was
                    // abstracted over an earlier discriminant) may itself be a
                    // let. The motive quantifies a new value, not that fixed
                    // definition.
                    local.value = None;
                }
                local
            })
            .collect();
        if matches!(input, EliminationSyntax::SplitMatch { .. }) {
            for local in &mut reverted {
                local.user_name = self.fresh_inaccessible(&local.user_name)?;
            }
        }
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            if cleared_self.contains(&local.id) {
                continue;
            }
            if !removed.contains(&local.id) {
                add_local(&mut retained, local);
            } else if let EliminationSyntax::SplitMatch { original, .. } = input {
                // The original input keeps its original type and dependency telescope.
                // A selected hypothesis's entire forward cone has already been reverted,
                // so retaining this whole telescope cannot leave a dangling dependency.
                let mut hidden = local.clone();
                hidden.user_name = if local.id == major.id {
                    original.clone()
                } else {
                    self.fresh_inaccessible(&local.user_name)?
                };
                add_local(&mut retained, &hidden);
            } else if rec.num_motives > 1 && (local.id == major.id || index_ids.contains(&local.id))
            {
                // Sibling motives may mention the original input in R -> R.
                // Keep those outer identities available for typing hidden IHs,
                // but not as source-visible locals after the case split. The
                // selected family's target and dependent hypotheses still use
                // the actual constructor and its indices in each branch.
                let mut hidden = local.clone();
                hidden.user_name = Name::anonymous();
                add_local(&mut retained, &hidden);
            }
        }
        let mut generalized = effective_target.clone();
        for local in reverted.iter().rev() {
            self.tick()?;
            generalized = generalized
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let domain = self.instantiate(&local.type_)?;
            generalized = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    self.instantiate(value)?,
                    generalized,
                    false,
                )
            } else {
                Expr::forall_e(
                    local.user_name.clone(),
                    domain,
                    generalized,
                    local.binder_info,
                )
            };
        }
        let target_type = self
            .known_type(&generalized)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let universe = self.sort_level(&Typed {
            value: generalized.clone(),
            type_: target_type,
        })?;
        let mut motive = Expr::lam(
            Name::anonymous(),
            family_type.clone(),
            generalized
                .abstract_fvar(&major.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        for index in indices.iter().rev() {
            self.tick()?;
            let body = motive
                .abstract_fvar(&index.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            motive = Expr::lam(
                index.user_name.clone(),
                self.instantiate(&index.type_)?,
                body,
                index.binder_info,
            );
        }
        let motive_type = self
            .known_type(&motive)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let rec_levels = if rec.base.level_params == family.base.level_params {
            levels.clone()
        } else if rec.base.level_params.len() == levels.len() + 1
            && rec.base.level_params[1..] == family.base.level_params
        {
            let mut result = vec![universe.clone()];
            result.extend(levels.iter().cloned());
            result
        } else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let mut recursor = Typed {
            value: Expr::const_(rec_name, rec_levels.clone()),
            type_: self.instantiate_params(&rec.base.type_, &rec.base.level_params, &rec_levels)?,
        };
        for parameter in &parameters {
            let type_ = self
                .known_type(parameter)?
                .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
            recursor = self.match_apply(
                recursor,
                Typed {
                    value: parameter.clone(),
                    type_,
                },
            )?;
        }
        let motive = Typed {
            value: motive,
            type_: motive_type,
        };
        recursor = if rec.num_motives == 1 {
            self.match_apply(recursor, motive)?
        } else {
            self.specialize_mutual_match(recursor, &family, &rec, motive, &generalized, universe)?
        };

        let mut scripts = HashMap::new();
        let mut fallback = None;
        let mut match_positions: Option<(HashMap<Name, usize>, usize)> = None;
        let mut match_split_info: Option<KVMap> = None;
        if let EliminationSyntax::Match(parts, _) | EliminationSyntax::RecursiveMatch(parts) = input
        {
            let patterns = self.match_patterns(*parts, name, &family.ctors, &family_type)?;
            match_split_info = patterns
                .split_info
                .filter(|_| !recursive_source && rec.num_motives == 1);
            let fallback_position = patterns.order.len();
            let positions = patterns
                .order
                .into_iter()
                .enumerate()
                .map(|(index, ctor)| (ctor, index))
                .collect();
            match_positions = Some((positions, fallback_position));
            let nat_succ_name = Name::from_components(["Nat", "succ"]);
            let nat_zero_name = Name::from_components(["Nat", "zero"]);
            let int_of_nat_name = Name::from_components(["Int", "ofNat"]);
            let int_neg_succ_name = Name::from_components(["Int", "negSucc"]);
            for (ctor, (fields, body)) in patterns.constructors {
                let nat_offset = patterns.nat_offset_succ && ctor == nat_succ_name;
                let nat_lit_zero = patterns.nat_lit_zero && ctor == nat_zero_name;
                let int_lit_zero = patterns.int_lit_zero && ctor == nat_zero_name;
                let int_nat_cast = patterns.int_nat_cast && ctor == int_of_nat_name;
                let int_neg_nat_cast = patterns.int_neg_nat_cast && ctor == int_neg_succ_name;
                scripts.insert(
                    ctor,
                    Alternative {
                        names: fields
                            .into_iter()
                            .map(|name| name.unwrap_or_else(Name::anonymous))
                            .collect(),
                        body: match body {
                            matching::BranchBody::Syntax(syntax) => AlternativeBody::Term(syntax),
                            matching::BranchBody::NestedAnonymous {
                                rest_name,
                                nested,
                                generalizing,
                            } => AlternativeBody::NestedAnonymous {
                                rest_name,
                                nested,
                                generalizing,
                            },
                        },
                        explicit_fields: false,
                        exact_fields: true,
                        whole: None,
                        nat_offset,
                        nat_lit_zero,
                        int_lit_zero,
                        int_nat_cast,
                        int_neg_nat_cast,
                    },
                );
            }
            fallback = patterns.fallback.map(|(whole, syntax)| Alternative {
                names: Vec::new(),
                body: AlternativeBody::Term(syntax),
                explicit_fields: true,
                exact_fields: false,
                whole,
                nat_offset: false,
                nat_lit_zero: false,
                int_lit_zero: false,
                int_nat_cast: false,
                int_neg_nat_cast: false,
            });
        }
        for row in rows {
            self.tick()?;
            // `inductionAlt := inductionAltLHS+ " => " body`: each left-hand side is one
            // constructor's alternative and they share the body (`| zero | succ m => t` runs `t`
            // on both goals); `inductionAltLHS := "| " (("@"? ident) <|> hole) binderIdent*`.
            let alternative = expect_node(
                row,
                &parser_kind(&["Tactic", "inductionAlt"]),
                2,
                "elimination alternative",
            )?;
            let sides = expect_null_args(&alternative[0], "alternative left-hand side")?;
            if sides.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            let alt_body = match expect_null_args(&alternative[1], "alternative body")? {
                // `| intro k p` without `=> body` expands to `| intro k p => _` in Lean 4
                // (`Lean/Elab/Tactic/Induction.lean` `expandAlt?`), naming the fields and
                // leaving the branch goal open for subsequent tactics.
                [] => AlternativeBody::Open,
                [arrow, body] => {
                    if !matches!(arrow, Syntax::Atom { val, .. } if val == "=>" || val == "↦") {
                        return Err(error(TacticError::MalformedScript));
                    }
                    if body.kind() == Some(&parser_kind(&["Term", "hole"])) {
                        AlternativeBody::Open
                    } else {
                        AlternativeBody::Script(body)
                    }
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            for lhs in sides {
                self.tick()?;
                // `checkAltNames` checks the expanded left-hand sides: a wildcard is the
                // final alternative, including when it shares a body with named cases.
                if fallback.is_some() {
                    return Err(error(TacticError::EliminationCoverage));
                }
                let lhs = expect_node(
                    lhs,
                    &parser_kind(&["Tactic", "inductionAltLHS"]),
                    3,
                    "alternative left-hand side",
                )?;
                expect_atom(&lhs[0], "|", "elimination alternative")?;
                if lhs[1].kind() == Some(&parser_kind(&["Term", "hole"])) {
                    let mut names = Vec::new();
                    for field in expect_null_args(&lhs[2], "elimination binders")? {
                        self.tick()?;
                        let name = match field {
                            Syntax::Ident { val, .. } => val.clone(),
                            Syntax::Node { kind, .. }
                                if kind == &parser_kind(&["Term", "hole"]) =>
                            {
                                Name::anonymous()
                            }
                            _ => return Err(error(TacticError::MalformedScript)),
                        };
                        names.push(name);
                    }
                    fallback = Some(Alternative {
                        names,
                        body: alt_body.clone(),
                        explicit_fields: true,
                        exact_fields: false,
                        whole: None,
                        nat_offset: false,
                        nat_lit_zero: false,
                        int_lit_zero: false,
                        int_nat_cast: false,
                        int_neg_nat_cast: false,
                    });
                    continue;
                }
                let constructor = expect_node(
                    &lhs[1],
                    &Name::from_components(["group"]),
                    2,
                    "alternative constructor",
                )?;
                let has_explicit_at =
                    match expect_null_args(&constructor[0], "constructor `@` modifier")? {
                        [] => false,
                        [Syntax::Atom { val, .. }] if val == "@" => true,
                        _ => return Err(error(TacticError::MalformedScript)),
                    };
                let Syntax::Ident { val, .. } = &constructor[1] else {
                    return Err(error(TacticError::MalformedScript));
                };
                let ctor = if family.ctors.contains(val) {
                    val.clone()
                } else {
                    name.append_core(val)
                };
                if !family.ctors.contains(&ctor) {
                    return Err(error(TacticError::EliminationCoverage));
                }
                let mut names = Vec::new();
                for field in expect_null_args(&lhs[2], "elimination binders")? {
                    self.tick()?;
                    // `binderIdent := ident <|> hole`: `_` is a `Term.hole`.
                    let name = match field {
                        Syntax::Ident { val, .. } => val.clone(),
                        Syntax::Node { kind, .. } if kind == &parser_kind(&["Term", "hole"]) => {
                            Name::anonymous()
                        }
                        _ => return Err(error(TacticError::MalformedScript)),
                    };
                    names.push(name);
                }
                if scripts
                    .insert(
                        ctor,
                        Alternative {
                            names,
                            body: alt_body.clone(),
                            explicit_fields: !has_explicit_at,
                            exact_fields: false,
                            whole: None,
                            nat_offset: false,
                            nat_lit_zero: false,
                            int_lit_zero: false,
                            int_nat_cast: false,
                            int_neg_nat_cast: false,
                        },
                    )
                    .is_some()
                {
                    return Err(error(TacticError::EliminationCoverage));
                }
            }
        }
        let is_source_match = matches!(
            input,
            EliminationSyntax::Match(..) | EliminationSyntax::RecursiveMatch(_)
        );
        let mut trace_pattern = None;
        if self.traces.enabled()
            && matches!(input, EliminationSyntax::Match(..))
            && indices.is_empty()
            && major.is_param()
            && matches!(
                major.user_name.leaf_view(),
                fln_core::name::LeafView::Str(_)
            )
        {
            // `generalize` keeps the written discriminant, then specializes the target and
            // dependent hypotheses. Our recursor instead reconstructs the major as a let.
            // Remember that source row when the only changed lets are exact matrix aliases.
            let mut inputs = HashSet::new();
            for old in &reverted {
                if old.is_param() {
                    continue;
                }
                if self.trace_pattern_inputs.contains(&old.user_name)
                    && matches!(old.value.as_ref().map(Expr::node), Some(ExprNode::FVar { id }) if id == &major.id || inputs.contains(id))
                {
                    inputs.insert(old.id.clone());
                } else {
                    inputs.clear();
                    break;
                }
            }
            if !inputs.is_empty() {
                let after = goal
                    .lctx
                    .decls()
                    .iter()
                    .take_while(|local| local.id != major.id)
                    .filter(|local| retained.contains(&local.id))
                    .last()
                    .map(|local| local.id.clone());
                trace_pattern = Some((after, inputs));
            }
        }
        if scoped
            && !is_source_match
            && pre_tactic.is_none()
            && equations.is_none()
            && fallback.is_none()
            && scripts.len() != family.ctors.len()
        {
            return Err(error(TacticError::EliminationCoverage));
        }
        let mut branches = Vec::new();
        let source_typing = if let EliminationSyntax::Match(_, source) = input {
            source.as_deref()
        } else {
            None
        };
        let mut tracked_branches = CaseBranches::new();
        let mut fallback_used = false;
        let mut seen = HashSet::new();
        // The pin's `cases`/`induction` tag each branch `appendTag tag minor` with the minor
        // premise's binder name (`ElimApp.mkElimApp`, vendored
        // src/Lean/Elab/Tactic/Induction.lean). `rcases` goes through `MVarId.cases`, which
        // appends only when there is more than one minor (vendored
        // src/Lean/Meta/Tactic/Induction.lean). A source `match` tags nothing.
        let parent_tag = match input {
            EliminationSyntax::Tactic(_) => true,
            EliminationSyntax::RCases(_) => rec.num_minors > 1,
            _ => false,
        }
        .then(|| {
            self.goal_tags
                .get(&goal.id)
                .cloned()
                .unwrap_or_else(Name::anonymous)
        });
        for rule in &rec.rules {
            self.tick()?;
            if !family.ctors.contains(&rule.ctor) || !seen.insert(rule.ctor.clone()) {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&rule.ctor).cloned()
            else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            if constructor.induct != *name
                || constructor.is_unsafe
                || constructor.num_params != family.num_params
                || constructor.base.level_params != family.base.level_params
                || constructor.num_fields != rule.nfields
            {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            let rec_type = self.whnf(&recursor.type_)?;
            let ExprNode::ForallE {
                binder_name: minor_name,
                binder_type: minor,
                ..
            } = rec_type.node()
            else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            self.txn.lctx = retained.clone();
            let (hole, branch) = self.proof_goal(minor.clone())?;
            let script = scripts.remove(&rule.ctor);
            let alternative = script.as_ref().or(fallback.as_ref());
            if matches!(input, EliminationSyntax::Tactic(_))
                && script.is_none()
                && fallback.is_some()
            {
                // A tactic wildcard covers every remaining minor, even if index
                // refinement or the pre-tactic subsequently closes that minor.
                fallback_used = true;
            }
            let mut hypotheses = Vec::new();
            let mut induction_hypotheses = HashSet::new();
            let (branch, mut tracked, mut source) = self.elimination_branch(
                branch,
                &constructor,
                &EliminationContext {
                    parameters: &parameters,
                    levels,
                    major: &major,
                    indices: &indices,
                    original_target: &effective_target,
                    reverted: &reverted,
                    induction,
                    equations,
                    recursive_source,
                    trace_pattern: trace_pattern.as_ref(),
                    source_match: !matches!(
                        input,
                        EliminationSyntax::Tactic(_)
                            | EliminationSyntax::RCases(_)
                            | EliminationSyntax::SplitMatch { .. }
                    ),
                    source_typing,
                    empty_fields: match input {
                        EliminationSyntax::EmptyMatrix(fields)
                        | EliminationSyntax::RCases(fields)
                        | EliminationSyntax::SplitMatch { fields, .. } => {
                            fields.get(&rule.ctor).map(Vec::as_slice)
                        }
                        _ => None,
                    },
                    track_substitutions: matches!(input, EliminationSyntax::RCases(_)),
                    normalize_nat_ctors: matches!(
                        input,
                        EliminationSyntax::Tactic(_) | EliminationSyntax::RCases(_)
                    ),
                },
                alternative,
                &mut hypotheses,
                &mut induction_hypotheses,
            )?;
            let work_start = proof.work.len();
            let (branch, substitutions) = if let Some(equations) = equations {
                self.refine_index_branch(proof, branch, equations)?
            } else {
                (Some(branch), Vec::new())
            };
            if let Some(mut branch) = branch {
                if let Some(source) = &mut source {
                    for step in &substitutions {
                        self.tick()?;
                        source
                            .replacements
                            .extend(step.replacements.iter().cloned());
                    }
                }
                for step in &substitutions {
                    for (old, new) in &step.replacements {
                        if induction_hypotheses.contains(old)
                            && let ExprNode::FVar { id } = new.node()
                        {
                            induction_hypotheses.insert(id.clone());
                        }
                        if let Some(owner) = evidence_matrix_owner
                            && self.is_matrix_specialized_evidence(owner, old)
                            && let ExprNode::FVar { id } = new.node()
                        {
                            self.record_matrix_specialized_evidence(owner, id.clone());
                        }
                    }
                }
                if let Some(mut tracked) = tracked.take() {
                    tracked.substitutions.extend(substitutions);
                    tracked_branches.insert(branch.id.clone(), tracked);
                }
                if recursive_source {
                    self.register_constrained_recursive_branch(
                        &mut branch,
                        &hypotheses,
                        &reverted,
                        &equations
                            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?
                            .names,
                    )?;
                } else if let Some(equations) = equations {
                    for (internal, public) in &hypotheses {
                        self.specialize_index_hypothesis(
                            &mut branch,
                            internal,
                            public.clone(),
                            &reverted,
                            equations,
                        )?;
                    }
                }
                let excluded_names: HashSet<Name> = hypotheses
                    .iter()
                    .flat_map(|(internal, public)| [internal.clone(), public.clone()])
                    .collect();
                if let Some(owner) = evidence_matrix_owner {
                    // Carry hypotheses introduced or specialized by this split
                    // into deeper splits of the same compiled pattern matrix,
                    // matching Lean 4's single-context `Match.processLeaf`
                    // without leaking ambient hypotheses across separate matches.
                    for local in branch.lctx.decls() {
                        if local.value.is_none()
                            && !self.is_matrix_hypothesis(local)
                            && !induction_hypotheses.contains(&local.id)
                            && (local.user_name.is_anonymous()
                                || !excluded_names.contains(&local.user_name))
                            && retained
                                .find(&local.id)
                                .is_none_or(|outer| outer.type_ != local.type_)
                        {
                            self.record_matrix_specialized_evidence(owner, local.id.clone());
                        }
                    }
                }
                if scoped && pre_tactic.is_none() && alternative.is_none() {
                    if is_source_match
                        && self.try_close_impossible_match_branch(
                            branch,
                            &retained,
                            &induction_hypotheses,
                            &excluded_names,
                            evidence_matrix_owner,
                        )?
                    {
                        let position = match_positions
                            .as_ref()
                            .map(|(positions, fallback_position)| {
                                positions
                                    .get(&rule.ctor)
                                    .copied()
                                    .unwrap_or(*fallback_position)
                            })
                            .unwrap_or(branches.len());
                        branches.push((position, proof.work.split_off(work_start)));
                        self.txn.lctx = retained.clone();
                        recursor = self.match_apply(
                            recursor,
                            Typed {
                                value: hole,
                                type_: minor.clone(),
                            },
                        )?;
                        continue;
                    }
                    return Err(error(TacticError::EliminationCoverage));
                }
                if script.is_none() && fallback.is_some() {
                    fallback_used = true;
                }
                if let Some(parent) = &parent_tag {
                    self.goal_tags.insert(
                        branch.id.clone(),
                        super::super::trace::append_tag(parent, minor_name),
                    );
                }
                let body = alternative.map(|alt| alt.body.clone());
                proof.work.push(if let Some(syntax) = pre_tactic {
                    let body = match body {
                        Some(AlternativeBody::Script(body)) => Some(PreTacticBody::Script(body)),
                        Some(AlternativeBody::Open) => Some(PreTacticBody::Open),
                        None => None,
                        Some(
                            AlternativeBody::Term(_) | AlternativeBody::NestedAnonymous { .. },
                        ) => {
                            return Err(error(TacticError::MalformedScript));
                        }
                    };
                    Work::EliminationPreTactic(
                        branch,
                        PreTactic {
                            syntax,
                            body,
                            named: script.is_some(),
                            scoped,
                        },
                    )
                } else {
                    match body {
                        Some(AlternativeBody::Script(syntax)) => {
                            Work::Script(branch, self.proof_instructions(syntax)?)
                        }
                        Some(AlternativeBody::Term(syntax)) => Work::Term(branch, syntax, source),
                        Some(AlternativeBody::NestedAnonymous {
                            rest_name,
                            nested,
                            generalizing,
                        }) => {
                            let rest_id = branch
                                .lctx
                                .decls()
                                .iter()
                                .rev()
                                .find(|local| local.user_name == rest_name)
                                .ok_or_else(|| error(TacticError::EliminationLocal))?
                                .id
                                .clone();
                            Work::NestedAnonymous(branch, rest_id, nested, generalizing)
                        }
                        Some(AlternativeBody::Open) | None => Work::Goal(branch),
                    }
                });
            } else if script.is_some() {
                // Do not silently erase an unreachable source body, including
                // its otherwise unobserved annotations or invalid references.
                return Err(error(TacticError::EliminationCoverage));
            }
            let position = match_positions
                .as_ref()
                .map(|(positions, fallback_position)| {
                    positions
                        .get(&rule.ctor)
                        .copied()
                        .unwrap_or(*fallback_position)
                })
                .unwrap_or(branches.len());
            branches.push((position, proof.work.split_off(work_start)));
            self.txn.lctx = retained.clone();
            recursor = self.match_apply(
                recursor,
                Typed {
                    value: hole,
                    type_: minor.clone(),
                },
            )?;
        }
        if fallback.is_some() && !fallback_used {
            if matches!(input, EliminationSyntax::Tactic(_)) {
                return Err(error(TacticError::EliminationCoverage));
            }
            return Err(failure(SourceInferenceError::Match(
                matching::MatchError::DuplicateConstructor,
            )));
        }
        self.txn.lctx = goal.lctx.clone();
        for index in &indices {
            let type_ = self.instantiate(&index.type_)?;
            recursor = self.match_apply(
                recursor,
                Typed {
                    value: Expr::fvar(index.id.clone()),
                    type_,
                },
            )?;
        }
        recursor = self.match_apply(
            recursor,
            Typed {
                value: Expr::fvar(major.id),
                type_: major.type_,
            },
        )?;
        for local in &reverted {
            if local.value.is_none() {
                let original_type = goal
                    .lctx
                    .find(&local.id)
                    .map_or(&local.type_, |orig| &orig.type_);
                let type_ = self.instantiate(original_type)?;
                recursor = self.match_apply(
                    recursor,
                    Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_,
                    },
                )?;
            }
        }
        if is_source_match {
            if let Some(info) = match_split_info {
                recursor.value = Expr::mdata(info, recursor.value);
            } else {
                let mut data = KVMap::new();
                data.insert(
                    matching::split_info::compiled_match_key(),
                    fln_core::options::DataValue::OfBool(true),
                );
                recursor.value = Expr::mdata(data, recursor.value);
            }
        }
        proof.work.push(Work::Close(goal, recursor.value));
        if match_positions.is_some() {
            // Elaborate match branches (including conditionals, where `order` is
            // `[yes, no]`, and pattern-function matrices) in written source order,
            // matching `start_regular_match` and the pin's `Lean/Elab/Match.lean`.
            // Holes above already occupy the recursor's correct minor positions.
            branches.sort_by_key(|(position, _)| *position);
        }
        for (_, branch) in branches.into_iter().rev() {
            proof.work.extend(branch);
        }
        Ok(tracked_branches)
    }

    /// Resume after the focused pre-tactic, retaining its checked close actions and applying
    /// the alternative independently to each goal it leaves (`evalTacticAt` / `evalAlt`).
    /// The existing control frame isolates siblings and participates in tactic rollback.
    pub(super) fn finish_elimination_pre_tactic<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        finish: PreTactic<'a>,
        pending: Vec<Work<'a>>,
    ) -> Result<(), NatDefinitionElabError> {
        let has_goals = pending
            .iter()
            .any(|work| matches!(work, Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id)));
        if (!has_goals && finish.named) || (has_goals && finish.scoped && finish.body.is_none()) {
            return Err(error(TacticError::EliminationCoverage));
        }
        for work in pending {
            self.tick()?;
            proof.work.push(match work {
                Work::Goal(goal) => {
                    if self.txn.mvars.is_assigned(&goal.id) {
                        continue;
                    }
                    match finish.body {
                        Some(PreTacticBody::Script(body)) => {
                            Work::Script(goal, self.proof_instructions(body)?)
                        }
                        Some(PreTacticBody::Open) | None => Work::Goal(goal),
                    }
                }
                other => other,
            });
        }
        Ok(())
    }
}
