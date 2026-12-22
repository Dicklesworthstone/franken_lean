//! Equation theorems `f.eq_<n>`, `f.eq_def` and `f.eq_unfold`, generated on demand.
//!
//! The pin reserves these names for every safe definition and builds the theorems when a name
//! is first resolved (vendored `Lean/Meta/Eqns.lean`: `declFromEqLikeName`, the reserved-name
//! action, `getEqnsFor?` and `getUnfoldEqnFor?`; `Lean/Elab/PreDefinition/EqUnfold.lean`:
//! `getConstUnfoldEqnFor?`). The engine generates them before the command that names them (see
//! `fln`'s source command stream), so the elaborator only ever reads them from the environment.
//!
//! Generated here, with the pin's statements, for a definition whose value applies no recursor:
//! - `f.eq_1 : ∀ xs, f xs = rhs`, where `rhs` is the value's body with its head `let`s
//!   substituted (`Lean.Elab.Eqns.mkEqns` with no `match` to split: `expandRHS?` then
//!   `saveEqn`, Elab/PreDefinition/Eqns.lean:155-222, 293-310, 351-394);
//! - `f.eq_def : ∀ xs, f xs = body` with each nondependent `let` made a `have`
//!   (`mkSimpleEqThm`, Meta/Eqns.lean:183-203);
//! - `f.eq_unfold : f = fun xs => body` (`getConstUnfoldEqnFor?`).
//!
//! Each is proved by `Eq.refl`, which the kernel checks by unfolding `f`; nothing is trusted.
//!
//! Recorded matches supply per-alternative equations. For structural recursion, a checked
//! smart-unfolding companion can supply the matcher for the statement, but the proof must
//! establish equality with the original compiled definition. Well-founded recursion and
//! unsupported match shapes still yield typed refusals.
use super::*;
use fln_env::constants::{ConstantInfo, ConstantVal, DefinitionVal, TheoremVal};
pub(in crate::source) mod capture;
pub mod journal;
pub(in crate::source) mod macro_replay;
pub(in crate::source) mod matched;

/// Which equation-like name was asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Suffix {
    /// `eq_<n>`: one of the equations `getEqnsFor?` generates together.
    Equation,
    /// `eq_def`, the unfolding theorem.
    Def,
    /// `eq_unfold`, the constant's unfolding theorem.
    Unfold,
}

/// Why this engine does not generate a definition's equation theorems.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unsupported {
    /// The definition is recursive: its unfolding theorem splits the compiled recursion.
    Recursive,
    /// The value applies a recursor, a compiled `match`; the pin's statements split its
    /// matcher, which this engine does not declare.
    CompiledMatch,
    /// The value applies a matcher or another auxiliary eliminator of an imported declaration.
    Auxiliary(Name),
    /// The value keeps a lifted local function inline; the pin's statement names the helper.
    LocalFunction(Name),
    /// Nothing generated the equations before this reference was elaborated.
    NotRequested,
    /// The definition is by pattern matching and its `match` was not recorded.
    UnrecordedMatch,
    /// The statement would contain a `match`, which the pin prints through its matcher.
    MatchInStatement,
    /// The equation's proof was not found here.
    Unproved,
    /// The definition is by well-founded recursion: the pin's unfolding theorem rewrites with
    /// `WellFounded.fix_eq` (vendored Lean/Elab/PreDefinition/WF/Unfold.lean:32-48, 211).
    WellFounded,
}

/// A name the pin generates on demand that this engine did not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotGenerated {
    pub name: Name,
    pub declaration: Name,
    pub reason: Unsupported,
}

impl std::fmt::Display for NotGenerated {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let reason = match &self.reason {
            Unsupported::Recursive => "it is recursive".to_string(),
            Unsupported::CompiledMatch => {
                "its value is a `match` this engine compiles to recursor applications, and \
                 the pin's equations split its matcher"
                    .to_string()
            }
            Unsupported::Auxiliary(name) => {
                format!(
                    "its value applies the auxiliary `{}`",
                    name.to_display_string()
                )
            }
            Unsupported::LocalFunction(name) => format!(
                "its value keeps the local function `{}` inline",
                name.to_display_string()
            ),
            Unsupported::NotRequested => {
                "no equation theorems were generated for this reference".to_string()
            }
            Unsupported::UnrecordedMatch => {
                "its `match` is not one whose alternatives this engine records".to_string()
            }
            Unsupported::MatchInStatement => {
                "the statement contains a `match`, which the pin states with its matcher"
                    .to_string()
            }
            Unsupported::Unproved => "its proof was not found here".to_string(),
            Unsupported::WellFounded => {
                "it is defined by well-founded recursion, whose equations the pin proves \
                 from `WellFounded.fix_eq`"
                    .to_string()
            }
        };
        write!(
            f,
            "the equation theorem `{}` of `{}` is not generated here: {reason}",
            self.name.to_display_string(),
            self.declaration.to_display_string()
        )
    }
}

/// `String.isNat`: ASCII digits, an `_` only between two digits.
fn is_nat(text: &str) -> bool {
    let mut last_was_digit = false;
    for character in text.chars() {
        if character == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if character.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

fn safe_definition<'e>(env: &'e Environment, name: &Name) -> Option<&'e DefinitionVal> {
    match env.find(name) {
        Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe => {
            Some(definition)
        }
        _ => None,
    }
}

/// The pin's matchers and splitters are `f.match_<n>` and `f.match_<n>.splitter`.
pub(super) fn is_matcher_name(name: &Name) -> bool {
    match name.leaf_view() {
        LeafView::Str(leaf) => leaf
            .strip_prefix("match_")
            .is_some_and(|index| !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit())),
        _ => false,
    }
}

/// `declFromEqLikeName`: the definition and suffix an equation-like name belongs to. A
/// matcher's own equations (`f.match_1.eq_1`) belong to `Lean.Meta.Match.MatchEqs`.
pub fn target(env: &Environment, name: &Name) -> Option<(Name, Suffix)> {
    let LeafView::Str(leaf) = name.leaf_view() else {
        return None;
    };
    let suffix = match leaf {
        "eq_def" => Suffix::Def,
        "eq_unfold" => Suffix::Unfold,
        _ if leaf.strip_prefix("eq_").is_some_and(is_nat) => Suffix::Equation,
        _ => return None,
    };
    let declaration = name.parent();
    (safe_definition(env, &declaration).is_some() && !is_matcher_name(&declaration))
        .then_some((declaration, suffix))
}

fn equation_name(declaration: &Name, index: usize) -> Name {
    Name::str(declaration.clone(), format!("eq_{index}"))
}

/// Whether the definition's equations (`eq_1`, …) have been generated.
pub fn equations_generated(env: &Environment, declaration: &Name) -> bool {
    env.contains(&equation_name(declaration, 1))
}

/// The generated equations `eq_1`, `eq_2`, … in order (`alreadyGenerated?`).
pub fn generated_equations(env: &Environment, declaration: &Name) -> Vec<Name> {
    (1..)
        .map(|index| equation_name(declaration, index))
        .take_while(|name| env.contains(name))
        .collect()
}

/// Whether `name` is a matcher this engine declared, with its information recorded.
fn local_matcher(env: &Environment, name: &Name) -> bool {
    matches!(super::matcher::journal::find(env, name), Ok(Some(_)))
}

/// Whether `value` applies a matcher whose discriminants include a top-level
/// definition parameter, matching Lean 4's `findMatchToSplit?`
/// (`Lean/Elab/PreDefinition/Eqns.lean:250-259`). A definition whose `match`
/// scrutinizes only a computed expression (e.g. `Int.subNatNat` matching on
/// `n - m`) is not split by `mkEqns`; its sole equation is `f.eq_1 = eq_def`.
fn applies_splittable_matcher(env: &Environment, value: &Expr) -> bool {
    let mut body = value;
    let mut param_depth = 0u32;
    loop {
        match body.node() {
            ExprNode::Lam { body: inner, .. } => {
                param_depth = param_depth.saturating_add(1);
                body = inner;
            }
            ExprNode::MData { expr: inner, .. } => body = inner,
            _ => break,
        }
    }
    let mut pending: Vec<(&Expr, u32)> = vec![(body, 0)];
    let mut seen = std::collections::HashSet::new();
    while let Some((expr, depth)) = pending.pop() {
        if !seen.insert((expr.allocation_identity(), depth)) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } if is_matcher_name(name) && local_matcher(env, name) => {
                // Unapplied local matcher: stay conservative and require split metadata.
                return true;
            }
            ExprNode::App { .. } => {
                let mut head = expr;
                let mut args = Vec::new();
                while let ExprNode::App { f, a } = head.node() {
                    args.push(a);
                    head = f;
                }
                args.reverse();
                let mut peeled_head = head;
                while let ExprNode::MData { expr: inner, .. } = peeled_head.node() {
                    peeled_head = inner;
                }
                if let ExprNode::Const { name, .. } = peeled_head.node()
                    && is_matcher_name(name)
                    && local_matcher(env, name)
                {
                    let splittable = match super::matcher::journal::find(env, name) {
                        Ok(Some(row)) => {
                            let first_discr = row.num_params + 1;
                            let end_discr = first_discr.saturating_add(row.num_discrs);
                            if args.len() < end_discr {
                                true
                            } else {
                                args[first_discr..end_discr].iter().any(|discr| {
                                    let mut d = *discr;
                                    while let ExprNode::MData { expr: inner, .. } = d.node() {
                                        d = inner;
                                    }
                                    matches!(d.node(), ExprNode::BVar { idx }
                                        if *idx >= depth && *idx < depth.saturating_add(param_depth))
                                })
                            }
                        }
                        _ => true,
                    };
                    if splittable {
                        return true;
                    }
                    // Even when this matcher's discriminants are non-parameters, still
                    // inspect its arguments in case an inner matcher splits a parameter.
                    for arg in args {
                        pending.push((arg, depth));
                    }
                } else {
                    pending.push((head, depth));
                    for arg in args {
                        pending.push((arg, depth));
                    }
                }
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending.push((binder_type, depth));
                pending.push((body, depth.saturating_add(1)));
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                pending.push((type_, depth));
                pending.push((value, depth));
                pending.push((body, depth.saturating_add(1)));
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                pending.push((expr, depth));
            }
            _ => {}
        }
    }
    false
}

/// Whether `value` applies a matcher this engine declared.
fn applies_local_matcher(env: &Environment, value: &Expr) -> bool {
    let mut pending = vec![value];
    while let Some(expr) = pending.pop() {
        match expr.node() {
            ExprNode::Const { name, .. } if is_matcher_name(name) && local_matcher(env, name) => {
                return true;
            }
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam { body, .. } | ExprNode::ForallE { body, .. } => pending.push(body),
            ExprNode::LetE { value, body, .. } => pending.extend([value, body]),
            ExprNode::MData { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

/// Only a saturated, recorded matcher can supply the source-level statement.
/// A raw recursor in the companion would expose the compiler's lowering.
fn structural_matcher(
    env: &Environment,
    definition: &DefinitionVal,
) -> Result<Option<Expr>, NatDefinitionElabError> {
    let name = Name::str(definition.base.name.clone(), "_sunfold");
    let Some(companion) = safe_definition(env, &name) else {
        return Ok(None);
    };
    if companion.base.type_ != definition.base.type_
        || companion.base.level_params != definition.base.level_params
    {
        return Ok(None);
    }
    let mut body = &companion.value;
    while let ExprNode::Lam { body: inner, .. } | ExprNode::MData { expr: inner, .. } = body.node()
    {
        body = inner;
    }
    let (head, args) = spine_args(body);
    let ExprNode::Const { name, .. } = head.node() else {
        return Ok(None);
    };
    let Some(row) = super::matcher::journal::find(env, name)? else {
        return Ok(None);
    };
    Ok((args.len() >= row.arity()).then(|| companion.value.clone()))
}

/// Companion `<f>._sunfold` for a structurally recursive definition without a
/// top-level `match` (for example `if hi : ... then ... else match j with ...`
/// in `Fin.reverseInduction.go`). Exposes only clean user-level bodies without
/// compiler lowering auxiliaries (`_fln*`, `WellFounded.*`, `brecOn`, etc.).
pub(super) fn structural_unfold_companion(
    env: &Environment,
    definition: &DefinitionVal,
) -> Option<Expr> {
    let name = Name::str(definition.base.name.clone(), "_sunfold");
    let companion = safe_definition(env, &name)?;
    if companion.base.type_ != definition.base.type_
        || companion.base.level_params != definition.base.level_params
    {
        return None;
    }
    let mut pending = vec![&companion.value];
    let mut seen = std::collections::HashSet::new();
    while let Some(expr) = pending.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } => {
                let text = name.to_display_string();
                if text.starts_with("_fln")
                    || text.starts_with("WellFounded.")
                    || (is_matcher_name(name) && !local_matcher(env, name))
                    || matches!(
                        name.leaf_view(),
                        LeafView::Str(
                            "brecOn"
                                | "binductionOn"
                                | "below"
                                | "ibelow"
                                | "_unary"
                                | "_binary"
                                | "_mutual"
                                | "splitter"
                        )
                    )
                {
                    return None;
                }
            }
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending.extend([binder_type, body]);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                ..
            } => {
                if super::recursion::structural_obligation_parameters(decl_name).is_some() {
                    return None;
                }
                pending.extend([type_, value, body]);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Some(companion.value.clone())
}

/// If `expr` is an `Eq.rec` equality transport (`h ▸ e`, `subst.rs:691`) rather than a
/// compiled `match` on `Eq`, return its application arguments so callers can traverse the
/// arguments without treating the `Eq.rec` head as a compiled `match`.
///
/// `subst.rs::build_substitution_motive` constructs `fun (x : α) (h : Eq α a x) => P x`
/// where the equality-proof binder `h` is non-anonymous and unused in `P`.
/// `matching.rs::indexed_match_motive` always binds the major premise anonymously.
pub(in crate::source) fn subst_eq_rec_args(expr: &Expr) -> Option<Vec<&Expr>> {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprNode::App { f, a } = head.node() {
        args.push(a);
        head = f;
    }
    args.reverse();
    if !matches!(
        head.node(),
        ExprNode::Const { name, .. } if *name == Name::from_components(["Eq", "rec"])
    ) || args.len() < 6
    {
        return None;
    }
    let is_transport_motive = matches!(
        args[2].node(),
        ExprNode::Lam { body: inner, .. }
            if matches!(
                inner.node(),
                ExprNode::Lam { binder_name, body, .. }
                    if *binder_name == Name::from_components(["h"]) && !body.has_loose_bvar(0)
            )
    );
    is_transport_motive.then_some(args)
}

/// A constant the value applies that makes it unsupported here.
fn unsupported_reason(env: &Environment, declaration: &Name, value: &Expr) -> Option<Unsupported> {
    if super::scope::structurally_recursive(env, declaration) {
        return Some(Unsupported::Recursive);
    }
    let mut pending = vec![value];
    let mut seen = std::collections::HashSet::new();
    while let Some(expr) = pending.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } => {
                let text = name.to_display_string();
                if text.starts_with("_fln") {
                    return Some(Unsupported::CompiledMatch);
                }
                if name == declaration {
                    return Some(Unsupported::Recursive);
                }
                if text.starts_with("WellFounded.") {
                    return Some(Unsupported::Recursive);
                }
                // A matcher this engine declared is the pin's: its statements cite it.
                let auxiliary = is_matcher_name(name) && !local_matcher(env, name)
                    || matches!(
                        name.leaf_view(),
                        LeafView::Str(
                            "casesOn"
                                | "recOn"
                                | "brecOn"
                                | "binductionOn"
                                | "below"
                                | "ibelow"
                                | "_unary"
                                | "_binary"
                                | "_mutual"
                                | "splitter"
                        )
                    );
                if auxiliary {
                    return Some(Unsupported::Auxiliary(name.clone()));
                }
            }
            ExprNode::App { f, a } => {
                if let Some(args) = subst_eq_rec_args(expr) {
                    pending.extend(args);
                } else {
                    pending.extend([f, a]);
                }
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
                if binder_name.to_display_string().starts_with("_fln") {
                    return Some(Unsupported::CompiledMatch);
                }
                pending.extend([binder_type, body]);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                ..
            } => {
                if decl_name.to_display_string().starts_with("_fln") {
                    return Some(Unsupported::CompiledMatch);
                }
                // A `let rec`/`where` helper is lifted to `declaration.helper` and also kept
                // inline in the owner, whose pin value names the helper instead.
                let helper = declaration.append_core(decl_name);
                if !decl_name.is_anonymous() && env.contains(&helper) {
                    return Some(Unsupported::LocalFunction(helper));
                }
                pending.extend([type_, value, body]);
            }
            ExprNode::MData { data, expr } => {
                if data.contains(&matching::split_info::key())
                    || data.contains(&matching::split_info::compiled_match_key())
                {
                    return Some(Unsupported::CompiledMatch);
                }
                pending.push(expr);
            }
            ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    None
}

/// Whether `expr` keeps a compiled `match` or recursion: a recursor, an auxiliary eliminator
/// or one of this engine's internal names.
pub(super) fn compiled_match(env: &Environment, expr: &Expr) -> bool {
    let mut pending = vec![expr];
    let mut seen = std::collections::HashSet::new();
    while let Some(expr) = pending.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        let internal = |name: &Name| name.to_display_string().starts_with("_fln");
        match expr.node() {
            ExprNode::Const { name, .. } => {
                if internal(name)
                    || (is_matcher_name(name) && !local_matcher(env, name))
                    || matches!(
                        name.leaf_view(),
                        LeafView::Str("casesOn" | "recOn" | "brecOn" | "binductionOn")
                    )
                {
                    return true;
                }
            }
            ExprNode::App { f, a } => {
                if let Some(args) = subst_eq_rec_args(expr) {
                    pending.extend(args);
                } else {
                    pending.extend([f, a]);
                }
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
                if internal(binder_name) {
                    return true;
                }
                pending.extend([binder_type, body]);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                ..
            } => {
                if internal(decl_name) {
                    return true;
                }
                pending.extend([type_, value, body]);
            }
            ExprNode::MData { data, expr } => {
                if data.contains(&matching::split_info::key())
                    || data.contains(&matching::split_info::compiled_match_key())
                {
                    return true;
                }
                pending.push(expr);
            }
            ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

pub(super) fn mentions_well_founded(expr: &Expr) -> bool {
    let mut pending = vec![expr];
    let mut seen = std::collections::HashSet::new();
    while let Some(expr) = pending.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } => {
                if name.to_display_string().starts_with("WellFounded.") {
                    return true;
                }
            }
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

/// Why `declaration`'s equation theorems would not be generated here, if they would not.
pub fn refusal(env: &Environment, declaration: &Name) -> Option<Unsupported> {
    let definition = safe_definition(env, declaration)?;
    unsupported_reason(env, declaration, &definition.value)
}

/// `Expr.cleanupAnnotations`: metadata and `optParam`/`autoParam`/`outParam`/`semiOutParam`.
fn cleanup_annotations(mut expr: Expr) -> Expr {
    loop {
        if let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner.clone();
            continue;
        }
        let (head, args) = spine_args(&expr);
        let annotation = match head.node() {
            ExprNode::Const { name, .. } => name.to_display_string(),
            _ => return expr,
        };
        let next = match (annotation.as_str(), args.as_slice()) {
            ("optParam" | "autoParam", [inner, _]) => inner.clone(),
            ("outParam" | "semiOutParam", [inner]) => inner.clone(),
            _ => return expr,
        };
        expr = next;
    }
}

fn spine_args(expr: &Expr) -> (&Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        head = f;
    }
    args.reverse();
    (head, args)
}

fn app_n(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

/// The head `let`s and metadata of an equation's right-hand side, substituted (`expand`).
fn expand_head(mut rhs: Expr) -> Result<Expr, NatDefinitionElabError> {
    loop {
        rhs = match rhs.node() {
            ExprNode::LetE { value, body, .. } => body
                .subst_loose(0, std::slice::from_ref(value))
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            ExprNode::MData { data, expr }
                if !data.contains(&matching::split_info::key())
                    && !data.contains(&matching::split_info::compiled_match_key()) =>
            {
                expr.clone()
            }
            _ => return Ok(rhs),
        };
    }
}

/// A definition's value opened as locals: `lambdaTelescope (cleanupAnnotations := true)`.
struct Telescope {
    locals: Vec<FVarId>,
    body: Expr,
    result: Expr,
    result_level: Level,
    lhs: Expr,
}

impl Context {
    fn equation_telescope(
        &mut self,
        definition: &DefinitionVal,
        mut value: Expr,
    ) -> Result<Telescope, NatDefinitionElabError> {
        let levels: Vec<Level> = definition
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let mut type_ = definition.base.type_.clone();
        let mut locals = Vec::new();
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = value.node()
        {
            self.tick()?;
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                cleanup_annotations(binder_type.clone()),
                *binder_info,
            );
            let local = Expr::fvar(id.clone());
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE { body: codomain, .. } = type_.node() else {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            };
            type_ = self.substitute(codomain, &local)?;
            value = self.substitute(body, &local)?;
            locals.push(id);
        }
        let Some(sort) = self.known_type(&type_)? else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let sort = self.whnf(&sort)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let lhs = app_n(
            Expr::const_(definition.base.name.clone(), levels.clone()),
            locals.iter().cloned().map(Expr::fvar),
        );
        Ok(Telescope {
            locals,
            body: value,
            result: type_,
            result_level: level.clone(),
            lhs,
        })
    }

    /// `mkForallFVars`/`mkLambdaFVars` over `locals`, with their names and binder kinds.
    fn close_locals(
        &mut self,
        locals: &[FVarId],
        mut body: Expr,
        forall: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        for id in locals.iter().rev() {
            self.tick()?;
            let local = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let abstracted = body
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            body = if forall {
                Expr::forall_e(local.user_name, local.type_, abstracted, local.binder_info)
            } else {
                Expr::lam(local.user_name, local.type_, abstracted, local.binder_info)
            };
        }
        Ok(body)
    }

    /// `letToHave`: a `let` whose body type-checks with its variable opaque becomes a `have`
    /// (vendored `Lean/Meta/LetToHave.lean`). The pin decides it by tracking whether checking
    /// the body unfolds the variable; here the kernel checks the body with the variable a
    /// plain local, against the type this elaborator reconstructs. An unknown type keeps
    /// the `let` dependent; a stopped kernel query remains a typed nonanswer.
    pub(super) fn let_to_have(
        &mut self,
        expr: &Expr,
        level_params: &[Name],
    ) -> Result<Expr, NatDefinitionElabError> {
        if !contains_dependent_let(expr) {
            return Ok(expr.clone());
        }
        // Declaration types are arbitrary source input. Keep traversal and scope
        // restoration on the heap rather than adding a Rust frame per binder.
        enum Task {
            Visit(Expr),
            App,
            MData(KVMap),
            Proj(Name, u64),
            OpenBinder(Name, Expr, BinderInfo, bool),
            CloseBinder(FVarId, usize, Name, Expr, BinderInfo, bool),
            OpenLet(Name, Expr, bool),
            CloseLet(FVarId, usize, Name, Expr, Expr, bool),
        }
        let saved = self.txn.lctx.len();
        let result = (|| {
            let mut tasks = vec![Task::Visit(expr.clone())];
            let mut values = Vec::new();
            let pop = |values: &mut Vec<Expr>| {
                values
                    .pop()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))
            };
            while let Some(task) = tasks.pop() {
                self.tick()?;
                match task {
                    Task::Visit(expr) => match expr.node() {
                        ExprNode::App { f, a } => {
                            tasks.push(Task::App);
                            tasks.push(Task::Visit(a.clone()));
                            tasks.push(Task::Visit(f.clone()));
                        }
                        ExprNode::MData { data, expr } => {
                            tasks.push(Task::MData(data.clone()));
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            tasks.push(Task::Proj(struct_name.clone(), *idx));
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        }
                        | ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            tasks.push(Task::OpenBinder(
                                binder_name.clone(),
                                body.clone(),
                                *binder_info,
                                matches!(expr.node(), ExprNode::Lam { .. }),
                            ));
                            tasks.push(Task::Visit(binder_type.clone()));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            tasks.push(Task::OpenLet(decl_name.clone(), body.clone(), *non_dep));
                            tasks.push(Task::Visit(value.clone()));
                            tasks.push(Task::Visit(type_.clone()));
                        }
                        _ => values.push(expr),
                    },
                    Task::App => {
                        let a = pop(&mut values)?;
                        let f = pop(&mut values)?;
                        values.push(Expr::app(f, a));
                    }
                    Task::MData(data) => {
                        let expr = pop(&mut values)?;
                        values.push(Expr::mdata(data, expr));
                    }
                    Task::Proj(name, idx) => {
                        let expr = pop(&mut values)?;
                        values.push(Expr::proj(name, idx, expr));
                    }
                    Task::OpenBinder(name, body, info, lambda) => {
                        let type_ = pop(&mut values)?;
                        let id = FVarId(self.fresh_name()?);
                        let saved = self.txn.lctx.len();
                        self.txn
                            .lctx
                            .add_param(id.clone(), name.clone(), type_.clone(), info);
                        let opened = self.substitute(&body, &Expr::fvar(id.clone()))?;
                        tasks.push(Task::CloseBinder(id, saved, name, type_, info, lambda));
                        tasks.push(Task::Visit(opened));
                    }
                    Task::CloseBinder(id, saved, name, type_, info, lambda) => {
                        let body = pop(&mut values)?;
                        self.txn.lctx.truncate(saved);
                        let body = body
                            .abstract_fvar(&id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        values.push(if lambda {
                            Expr::lam(name, type_, body, info)
                        } else {
                            Expr::forall_e(name, type_, body, info)
                        });
                    }
                    Task::OpenLet(name, body, non_dep) => {
                        let value = pop(&mut values)?;
                        let type_ = pop(&mut values)?;
                        let id = FVarId(self.fresh_name()?);
                        let saved = self.txn.lctx.len();
                        let opened = self.substitute(&body, &Expr::fvar(id.clone()))?;
                        let non_dep = non_dep || {
                            self.txn.lctx.add_param(
                                id.clone(),
                                name.clone(),
                                type_.clone(),
                                BinderInfo::Default,
                            );
                            let answer = self.body_checks_opaque(&opened, level_params);
                            self.txn.lctx.truncate(saved);
                            answer?
                        };
                        if non_dep {
                            self.txn.lctx.add_param(
                                id.clone(),
                                name.clone(),
                                type_.clone(),
                                BinderInfo::Default,
                            );
                        } else {
                            self.txn.lctx.add_let(
                                id.clone(),
                                name.clone(),
                                type_.clone(),
                                value.clone(),
                            );
                        }
                        tasks.push(Task::CloseLet(id, saved, name, type_, value, non_dep));
                        tasks.push(Task::Visit(opened));
                    }
                    Task::CloseLet(id, saved, name, type_, value, non_dep) => {
                        let body = pop(&mut values)?;
                        self.txn.lctx.truncate(saved);
                        let body = body
                            .abstract_fvar(&id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        values.push(Expr::let_e(name, type_, value, body, non_dep));
                    }
                }
            }
            let result = pop(&mut values)?;
            if !values.is_empty() {
                return Err(failure(SourceInferenceError::Scope));
            }
            Ok(result)
        })();
        self.txn.lctx.truncate(saved);
        result
    }

    /// Whether `body` type-checks in the current local context, every local opaque but the
    /// dependent `let`s: the kernel checks it closed over that context.
    fn body_checks_opaque(
        &mut self,
        body: &Expr,
        level_params: &[Name],
    ) -> Result<bool, NatDefinitionElabError> {
        let Some(type_) = self.known_type(body)? else {
            return Ok(false);
        };
        let locals = self.txn.lctx.decls().to_vec();
        let mut value = body.clone();
        let mut expected = type_;
        for local in locals.iter().rev() {
            self.tick()?;
            let close = |expr: &Expr| {
                expr.abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))
            };
            match &local.value {
                Some(definition) => {
                    value = Expr::let_e(
                        local.user_name.clone(),
                        local.type_.clone(),
                        definition.clone(),
                        close(&value)?,
                        false,
                    );
                    expected = Expr::let_e(
                        local.user_name.clone(),
                        local.type_.clone(),
                        definition.clone(),
                        close(&expected)?,
                        false,
                    );
                }
                None => {
                    value = Expr::lam(
                        local.user_name.clone(),
                        local.type_.clone(),
                        close(&value)?,
                        local.binder_info,
                    );
                    expected = Expr::forall_e(
                        local.user_name.clone(),
                        local.type_.clone(),
                        close(&expected)?,
                        local.binder_info,
                    );
                }
            }
        }
        if value.has_fvar() || expected.has_fvar() || value.has_expr_mvar() {
            return Ok(false);
        }
        let opaque = std::collections::BTreeSet::new();
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let outcome = fln_kernel::check_type_with_unfolding(
            &self.txn.env,
            level_params,
            &value,
            &expected,
            self.kernel
                .narrowed(self.kernel.steps.min(remaining), self.kernel.depth),
            fln_kernel::DefEqUnfolding {
                opaque_definitions: &opaque,
                unfold_theorems: false,
                allow_unsafe: false,
            },
        );
        let consumed = match &outcome {
            Outcome::Complete(Verdict::Accepted { consumption })
            | Outcome::Complete(Verdict::Rejected { consumption, .. }) => consumption.steps_used,
            Outcome::Inconclusive(problem) => match &problem.cause {
                fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                    if matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps) =>
                {
                    usage.observed
                }
                _ => 0,
            },
            _ => 0,
        };
        self.txn.budget.heartbeats_consumed =
            self.txn.budget.heartbeats_consumed.saturating_add(consumed);
        match outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => Ok(true),
            Outcome::Complete(Verdict::Rejected { .. }) => Ok(false),
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    fn theorem(
        &self,
        name: Name,
        definition: &DefinitionVal,
        type_: Expr,
        value: Expr,
    ) -> Declaration {
        Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: definition.base.level_params.clone(),
                type_,
            },
            value,
            all: vec![name],
        })
    }

    /// Replace leading inline `let rec`/`where` helper bindings whose lifted global
    /// helper `definition.name.<helper>` is already in `env` and definitionally equal
    /// to the inline binding under K1. Matches the pin's body shape so equation
    /// theorems (`eq_1`, `eq_def`, `eq_unfold`) name the lifted helper instead of
    /// refusing on the inline recursor/matcher.
    pub(in crate::source) fn replace_lifted_local_functions(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        // Fast zero-allocation pre-check: 99.9% of definitions do not begin with a
        // named local helper binding whose lifted `owner.helper` exists in `env`.
        let mut probe = &definition.value;
        while let ExprNode::Lam { body, .. } = probe.node() {
            probe = body;
        }
        let candidate_name = match probe.node() {
            ExprNode::App { f, .. } => match f.node() {
                ExprNode::Lam { binder_name, .. } => Some(binder_name),
                _ => None,
            },
            ExprNode::LetE { decl_name, .. } => Some(decl_name),
            _ => None,
        };
        let Some(binder_name) = candidate_name.filter(|name| !name.is_anonymous()) else {
            return Ok(None);
        };
        let public_probe = definition.base.name.append_core(binder_name);
        if safe_definition(&self.txn.env, &public_probe).is_none() {
            let private_probe = self.source_scope.private_name(&public_probe);
            if private_probe == public_probe
                || safe_definition(&self.txn.env, &private_probe).is_none()
            {
                return Ok(None);
            }
        }
        let saved = std::mem::take(&mut self.txn.lctx);
        let result = (|| {
            let mut value = definition.value.clone();
            let mut locals = Vec::new();
            while let ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = value.node()
            {
                self.tick()?;
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                let local = Expr::fvar(id.clone());
                value = self.substitute(body, &local)?;
                locals.push(id);
            }
            let mut changed = false;
            loop {
                self.tick()?;
                let (binder_name, let_ty, let_val, inner) = match value.node() {
                    ExprNode::App { f, a } => match f.node() {
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            ..
                        } => (
                            binder_name.clone(),
                            binder_type.clone(),
                            a.clone(),
                            body.clone(),
                        ),
                        _ => break,
                    },
                    ExprNode::LetE {
                        decl_name,
                        type_,
                        value: let_val,
                        body,
                        ..
                    } => (
                        decl_name.clone(),
                        type_.clone(),
                        let_val.clone(),
                        body.clone(),
                    ),
                    _ => break,
                };
                if binder_name.is_anonymous() {
                    break;
                }
                let public_helper_name = definition.base.name.append_core(&binder_name);
                let (helper_name, helper_def) = if let Some(def) =
                    safe_definition(&self.txn.env, &public_helper_name).cloned()
                {
                    (public_helper_name, def)
                } else {
                    let private_helper_name = self.source_scope.private_name(&public_helper_name);
                    if private_helper_name != public_helper_name
                        && let Some(def) =
                            safe_definition(&self.txn.env, &private_helper_name).cloned()
                    {
                        (private_helper_name, def)
                    } else {
                        break;
                    }
                };
                if !helper_def
                    .base
                    .level_params
                    .iter()
                    .all(|lp| definition.base.level_params.contains(lp))
                {
                    break;
                }
                let mut reads = self.elimination_reads(&let_val)?;
                reads.extend(self.elimination_reads(&let_ty)?);
                let mut captures = Vec::new();
                let decls = self.txn.lctx.decls().to_vec();
                for local in decls.iter().rev() {
                    self.tick()?;
                    if reads.contains(&local.id) {
                        reads.extend(self.elimination_reads(&local.type_)?);
                        if let Some(val) = &local.value {
                            reads.extend(self.elimination_reads(val)?);
                        }
                        captures.push(local.id.clone());
                    }
                }
                captures.reverse();
                let helper_levels: Vec<Level> = helper_def
                    .base
                    .level_params
                    .iter()
                    .cloned()
                    .map(Level::param)
                    .collect();
                let helper_call = app_n(
                    Expr::const_(helper_name, helper_levels),
                    captures.into_iter().map(Expr::fvar),
                );
                let closed_helper = self.close_locals(&locals, helper_call.clone(), false)?;
                let closed_inline = self.close_locals(&locals, let_val, false)?;
                if closed_helper.has_fvar()
                    || closed_inline.has_fvar()
                    || closed_helper.has_expr_mvar()
                    || closed_inline.has_expr_mvar()
                {
                    break;
                }
                let remaining = if self.txn.budget.max_heartbeats == 0 {
                    u64::MAX
                } else {
                    self.txn
                        .budget
                        .max_heartbeats
                        .saturating_sub(self.txn.budget.heartbeats_consumed)
                };
                let outcome = fln_kernel::check_def_eq(
                    &self.txn.env,
                    &definition.base.level_params,
                    &closed_helper,
                    &closed_inline,
                    self.kernel
                        .narrowed(self.kernel.steps.min(remaining), self.kernel.depth),
                );
                let consumed = match &outcome {
                    Outcome::Complete(Verdict::Accepted { consumption })
                    | Outcome::Complete(Verdict::Rejected { consumption, .. }) => {
                        consumption.steps_used
                    }
                    Outcome::Inconclusive(problem) => match &problem.cause {
                        fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                            if matches!(
                                usage.reason,
                                fln_core::diag::ResourceReason::ExecutionSteps
                            ) =>
                        {
                            usage.observed
                        }
                        _ => 0,
                    },
                    _ => 0,
                };
                self.txn.budget.heartbeats_consumed =
                    self.txn.budget.heartbeats_consumed.saturating_add(consumed);
                match outcome {
                    Outcome::Complete(Verdict::Accepted { .. }) => {
                        value = self.substitute(&inner, &helper_call)?;
                        changed = true;
                    }
                    Outcome::Complete(Verdict::Rejected { .. }) => break,
                    outcome => {
                        return Err(failure(SourceInferenceError::TypeObligation(Box::new(
                            outcome,
                        ))));
                    }
                }
            }
            if !changed {
                return Ok(None);
            }
            let rewritten = self.close_locals(&locals, value, false)?;
            Ok(Some(rewritten))
        })();
        self.txn.lctx = saved;
        result
    }

    /// `f.eq_1` of a definition with no `match` to split (`mkEqns declName #[]`).
    fn simple_equation(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Declaration, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let telescope = self.equation_telescope(definition, definition.value.clone())?;
            let rhs = expand_head(telescope.body.clone())?;
            let statement = self.equality(&telescope, rhs);
            let type_ = self.close_locals(&telescope.locals, statement, true)?;
            let proof = self.reflexivity(&telescope);
            let value = self.close_locals(&telescope.locals, proof, false)?;
            Ok(self.theorem(
                equation_name(&definition.base.name, 1),
                definition,
                type_,
                value,
            ))
        })();
        self.txn.lctx = saved;
        result
    }

    /// `f.eq_def` of a nonrecursive definition (`mkSimpleEqThm`).
    fn simple_unfold(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Declaration, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let telescope = self.equation_telescope(definition, definition.value.clone())?;
            let statement = self.equality(&telescope, telescope.body.clone());
            let type_ = self.close_locals(&telescope.locals, statement, true)?;
            let type_ = self.let_to_have(&type_, &definition.base.level_params)?;
            let proof = self.reflexivity(&telescope);
            let value = self.close_locals(&telescope.locals, proof, false)?;
            Ok(self.theorem(
                Name::str(definition.base.name.clone(), "eq_def"),
                definition,
                type_,
                value,
            ))
        })();
        self.txn.lctx = saved;
        result
    }

    /// Well-founded recursion equations (`f.eq_1`, `f.eq_def`, `f.eq_unfold`)
    /// proved directly from `WellFounded.Nat.fix_eq` / `WellFounded.fix_eq`.
    /// Returns `Ok(None)` (falling back to `Unsupported::WellFounded`) for any
    /// shape outside single-definition packed-`PSigma` fixpoints without a
    /// compiled match in the unfolded body, or if K1 does not accept the proof.
    fn well_founded_equation_theorems(
        &mut self,
        definition: &DefinitionVal,
        suffix: Suffix,
    ) -> Result<Option<Vec<Declaration>>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = self.well_founded_equation_theorems_inner(definition, suffix);
        self.txn.lctx = saved;
        result
    }

    fn well_founded_equation_theorems_inner(
        &mut self,
        definition: &DefinitionVal,
        suffix: Suffix,
    ) -> Result<Option<Vec<Declaration>>, NatDefinitionElabError> {
        let telescope = self.equation_telescope(definition, definition.value.clone())?;
        let (head, fix_args) = spine_args(&telescope.body);
        let ExprNode::Const {
            name: fix_name,
            levels: fix_levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let fix_eq_name = if *fix_name == Name::from_components(["WellFounded", "Nat", "fix"])
            && fix_args.len() == 5
        {
            Name::from_components(["WellFounded", "Nat", "fix_eq"])
        } else if *fix_name == Name::from_components(["WellFounded", "fix"]) && fix_args.len() == 6
        {
            Name::from_components(["WellFounded", "fix_eq"])
        } else {
            return Ok(None);
        };
        if !self.txn.env.contains(&fix_eq_name) {
            return Ok(None);
        }
        let functional = &fix_args[fix_args.len() - 2];
        let current = &fix_args[fix_args.len() - 1];
        let packed_vars = unpack_psigma_all(current);
        let mut varying_indices = Vec::with_capacity(packed_vars.len());
        for var in &packed_vars {
            let ExprNode::FVar { id } = var.node() else {
                return Ok(None);
            };
            let Some(index) = telescope.locals.iter().position(|local| local == id) else {
                return Ok(None);
            };
            if varying_indices.contains(&index) {
                return Ok(None);
            }
            varying_indices.push(index);
        }
        if varying_indices.is_empty() {
            return Ok(None);
        }
        let pack_depth = varying_indices.len() - 1;
        let Some((cont_id, body)) =
            self.unwrap_wf_functional(functional, &telescope.locals, &varying_indices)?
        else {
            return Ok(None);
        };
        let levels: Vec<Level> = definition
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let def_const = Expr::const_(definition.base.name.clone(), levels);
        let has_ite = self.txn.env.contains(&Name::from_components(["ite"]));
        let Some(rhs) = self.rewrite_wf_equation_rhs(
            &body,
            &cont_id,
            &def_const,
            &telescope.locals,
            &varying_indices,
            pack_depth,
            has_ite,
        )?
        else {
            return Ok(None);
        };
        let rhs = self.head_beta_preserving_match_mdata(rhs)?;
        if mentions_well_founded(&rhs)
            || !self.wf_equation_rhs_admissible(&rhs, &telescope.locals, suffix)
        {
            return Ok(None);
        }
        let fix_eq_proof = app_n(
            Expr::const_(fix_eq_name, fix_levels.clone()),
            fix_args.iter().cloned(),
        );
        let value = self.close_locals(&telescope.locals, fix_eq_proof, false)?;
        let verify_thm =
            |this: &mut Self, decl: &Declaration| -> Result<bool, NatDefinitionElabError> {
                let remaining = if this.txn.budget.max_heartbeats == 0 {
                    u64::MAX
                } else {
                    this.txn
                        .budget
                        .max_heartbeats
                        .saturating_sub(this.txn.budget.heartbeats_consumed)
                };
                let outcome = fln_kernel::check(
                    &this.txn.env,
                    decl,
                    this.kernel
                        .narrowed(this.kernel.steps.min(remaining), this.kernel.depth),
                );
                let consumed = match &outcome {
                    Outcome::Complete(Verdict::Accepted { consumption })
                    | Outcome::Complete(Verdict::Rejected { consumption, .. }) => {
                        consumption.steps_used
                    }
                    Outcome::Inconclusive(problem) => match &problem.cause {
                        fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                            if matches!(
                                usage.reason,
                                fln_core::diag::ResourceReason::ExecutionSteps
                            ) =>
                        {
                            usage.observed
                        }
                        _ => 0,
                    },
                    _ => 0,
                };
                this.txn.budget.heartbeats_consumed =
                    this.txn.budget.heartbeats_consumed.saturating_add(consumed);
                match outcome {
                    Outcome::Complete(Verdict::Accepted { .. }) => Ok(true),
                    Outcome::Complete(Verdict::Rejected { .. }) => Ok(false),
                    outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                        outcome,
                    )))),
                }
            };
        match suffix {
            Suffix::Equation => {
                let rhs_eq = expand_head(rhs)?;
                let statement = self.equality(&telescope, rhs_eq);
                let type_ = self.close_locals(&telescope.locals, statement, true)?;
                let thm = self.theorem(
                    equation_name(&definition.base.name, 1),
                    definition,
                    type_,
                    value,
                );
                Ok(verify_thm(self, &thm)?.then(|| vec![thm]))
            }
            Suffix::Def => {
                let statement = self.equality(&telescope, rhs);
                let type_ = self.close_locals(&telescope.locals, statement, true)?;
                let type_ = self.let_to_have(&type_, &definition.base.level_params)?;
                let thm = self.theorem(
                    Name::str(definition.base.name.clone(), "eq_def"),
                    definition,
                    type_,
                    value,
                );
                Ok(verify_thm(self, &thm)?.then(|| vec![thm]))
            }
            Suffix::Unfold => {
                let eq_def_name = Name::str(definition.base.name.clone(), "eq_def");
                let mut declarations = Vec::new();
                let eq_def_type = match self.txn.env.find(&eq_def_name) {
                    Some(info) => info.constant_val().type_.clone(),
                    None => {
                        let statement = self.equality(&telescope, rhs);
                        let type_ = self.close_locals(&telescope.locals, statement, true)?;
                        let type_ = self.let_to_have(&type_, &definition.base.level_params)?;
                        let thm =
                            self.theorem(eq_def_name.clone(), definition, type_.clone(), value);
                        if !verify_thm(self, &thm)? {
                            return Ok(None);
                        }
                        declarations.push(thm);
                        type_
                    }
                };
                declarations.push(self.const_unfold(
                    definition,
                    &eq_def_type,
                    Some(eq_def_name),
                )?);
                Ok(Some(declarations))
            }
        }
    }

    /// Unwrap `uncurry_well_founded_value`'s `PSigma.casesOn` layers and outer
    /// continuation lambda, substituting the original telescope locals for the
    /// unpacked varying parameters.
    fn unwrap_wf_functional(
        &mut self,
        functional: &Expr,
        locals: &[FVarId],
        varying_indices: &[usize],
    ) -> Result<Option<(FVarId, Expr)>, NatDefinitionElabError> {
        let mut cursor = functional.clone();
        if varying_indices.len() == 1 {
            let ExprNode::Lam { body, .. } = cursor.node() else {
                return Ok(None);
            };
            cursor = self.substitute(body, &Expr::fvar(locals[varying_indices[0]].clone()))?;
        } else {
            let psigma_cases = Name::from_components(["PSigma", "casesOn"]);
            for step in 0..(varying_indices.len() - 1) {
                self.tick()?;
                let ExprNode::Lam { body: outer, .. } = cursor.node() else {
                    return Ok(None);
                };
                let tail_id = FVarId(self.fresh_name()?);
                let opened = self.substitute(outer, &Expr::fvar(tail_id.clone()))?;
                let (head, args) = spine_args(&opened);
                if !matches!(head.node(), ExprNode::Const { name, .. } if *name == psigma_cases)
                    || args.len() != 5
                {
                    return Ok(None);
                }
                if !matches!(args[3].node(), ExprNode::FVar { id } if *id == tail_id) {
                    return Ok(None);
                }
                let minor = &args[4];
                if minor
                    .abstract_fvar(&tail_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?
                    .has_loose_bvar(0)
                {
                    return Ok(None);
                }
                let ExprNode::Lam {
                    body: after_fst, ..
                } = minor.node()
                else {
                    return Ok(None);
                };
                let after_fst = self.substitute(
                    after_fst,
                    &Expr::fvar(locals[varying_indices[step]].clone()),
                )?;
                if step + 2 == varying_indices.len() {
                    let ExprNode::Lam {
                        body: after_snd, ..
                    } = after_fst.node()
                    else {
                        return Ok(None);
                    };
                    cursor = self.substitute(
                        after_snd,
                        &Expr::fvar(locals[varying_indices[step + 1]].clone()),
                    )?;
                } else {
                    cursor = after_fst;
                }
            }
        }
        let ExprNode::Lam { body, .. } = cursor.node() else {
            return Ok(None);
        };
        let cont_id = FVarId(self.fresh_name()?);
        let body = self.substitute(body, &Expr::fvar(cont_id.clone()))?;
        Ok(Some((cont_id, body)))
    }

    /// Rewrite well-founded continuation calls `cont packed proof` back into
    /// recursive calls `f args...`, strip WF conditional `MData`, and collapse
    /// non-dependent `dite` wrappers back to `ite`.
    #[allow(clippy::too_many_arguments)]
    fn rewrite_wf_equation_rhs(
        &mut self,
        root: &Expr,
        cont_id: &FVarId,
        def_const: &Expr,
        locals: &[FVarId],
        varying_indices: &[usize],
        pack_depth: usize,
        has_ite: bool,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        enum Task {
            Visit(Expr),
            BuildApp,
            BuildRecCall(usize),
            BuildLam(Name, BinderInfo),
            BuildForall(Name, BinderInfo),
            BuildLet(Name, bool),
            BuildMData(KVMap),
            BuildProj(Name, u64),
        }
        let mut tasks = vec![Task::Visit(root.clone())];
        let mut built: Vec<Expr> = Vec::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Visit(mut expr) => {
                    let mut preserved_mdata = Vec::new();
                    while let ExprNode::MData { data, expr: inner } = expr.node() {
                        if data.contains(&matching::split_info::key())
                            || data.contains(&matching::split_info::compiled_match_key())
                        {
                            preserved_mdata.push(data.clone());
                        }
                        expr = inner.clone();
                    }
                    for data in preserved_mdata {
                        tasks.push(Task::BuildMData(data));
                    }
                    match expr.node() {
                        ExprNode::FVar { id } if id == cont_id => return Ok(None),
                        ExprNode::App { f, a } => {
                            if let ExprNode::App {
                                f: cont_head,
                                a: packed_arg,
                            } = f.node()
                                && matches!(cont_head.node(), ExprNode::FVar { id } if id == cont_id)
                            {
                                let Some(unpacked) = unpack_psigma_depth(packed_arg, pack_depth)
                                else {
                                    return Ok(None);
                                };
                                let count = unpacked.len();
                                tasks.push(Task::BuildRecCall(count));
                                for arg in unpacked.into_iter().rev() {
                                    tasks.push(Task::Visit(arg));
                                }
                                continue;
                            }
                            tasks.push(Task::BuildApp);
                            tasks.push(Task::Visit(a.clone()));
                            tasks.push(Task::Visit(f.clone()));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            tasks.push(Task::BuildLam(binder_name.clone(), *binder_info));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(binder_type.clone()));
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            tasks.push(Task::BuildForall(binder_name.clone(), *binder_info));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(binder_type.clone()));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            tasks.push(Task::BuildLet(decl_name.clone(), *non_dep));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(value.clone()));
                            tasks.push(Task::Visit(type_.clone()));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            tasks.push(Task::BuildProj(struct_name.clone(), *idx));
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        _ => built.push(expr),
                    }
                }
                Task::BuildRecCall(count) => {
                    let start = built
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let varying_args = built.split_off(start);
                    let mut all_args: Vec<Expr> = locals.iter().cloned().map(Expr::fvar).collect();
                    for (slot, arg) in varying_indices.iter().zip(varying_args) {
                        all_args[*slot] = arg;
                    }
                    built.push(app_n(def_const.clone(), all_args));
                }
                Task::BuildApp => {
                    let a = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let f = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let mut rebuilt = Expr::app(f, a);
                    if has_ite {
                        let (head, args) = spine_args(&rebuilt);
                        if let ExprNode::Const { name, levels } = head.node()
                            && *name == Name::from_components(["dite"])
                            && args.len() == 5
                            && let ExprNode::Lam {
                                body: then_body, ..
                            } = args[3].node()
                            && let ExprNode::Lam {
                                body: else_body, ..
                            } = args[4].node()
                            && !then_body.has_loose_bvar(0)
                            && !else_body.has_loose_bvar(0)
                        {
                            let dummy = Expr::sort(Level::zero());
                            let then_val = then_body
                                .subst_loose(0, std::slice::from_ref(&dummy))
                                .map_err(|_| failure(SourceInferenceError::Scope))?;
                            let else_val = else_body
                                .subst_loose(0, std::slice::from_ref(&dummy))
                                .map_err(|_| failure(SourceInferenceError::Scope))?;
                            rebuilt = app_n(
                                Expr::const_(Name::from_components(["ite"]), levels.clone()),
                                [
                                    args[0].clone(),
                                    args[1].clone(),
                                    args[2].clone(),
                                    then_val,
                                    else_val,
                                ],
                            );
                        }
                    }
                    built.push(rebuilt);
                }
                Task::BuildLam(name, info) => {
                    let body = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    built.push(Expr::lam(name, ty, body, info));
                }
                Task::BuildForall(name, info) => {
                    let body = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    built.push(Expr::forall_e(name, ty, body, info));
                }
                Task::BuildLet(name, non_dep) => {
                    let body = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let val = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    built.push(Expr::let_e(name, ty, val, body, non_dep));
                }
                Task::BuildMData(data) => {
                    let inner = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    built.push(Expr::mdata(data, inner));
                }
                Task::BuildProj(struct_name, idx) => {
                    let inner = built
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    built.push(Expr::proj(struct_name, idx, inner));
                }
            }
        }
        Ok(built.pop())
    }

    /// Beta-reduce head lambda applications (and zeta-unfold internal `_fln`
    /// generalization `let` wrappers from `generalized_proof_goal`) on `expr`
    /// without stripping match `MData` wrappers (exposing generalized
    /// `match h : e with ...` directly in `f.eq_1` / `f.eq_def`).
    fn head_beta_preserving_match_mdata(
        &mut self,
        mut expr: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        loop {
            if let ExprNode::LetE {
                decl_name,
                value,
                body,
                ..
            } = expr.node()
                && decl_name.to_display_string().starts_with("_fln")
            {
                self.tick()?;
                expr = self.substitute(body, value)?;
                continue;
            }
            if !matches!(expr.node(), ExprNode::App { .. }) {
                return Ok(expr);
            }
            let (head, args) = spine_args(&expr);
            if !matches!(head.node(), ExprNode::Lam { .. }) {
                return Ok(expr);
            }
            let mut cur = head.clone();
            let mut idx = 0usize;
            while idx < args.len() {
                let ExprNode::Lam { body, .. } = cur.node() else {
                    break;
                };
                self.tick()?;
                cur = self.substitute(body, &args[idx])?;
                idx += 1;
            }
            for rest in &args[idx..] {
                cur = Expr::app(cur, rest.clone());
            }
            expr = cur;
        }
    }

    /// Whether a well-founded equation RHS is admissible for a single unsplit
    /// equation theorem (`f.eq_1` / `f.eq_def` / `f.eq_unfold`). Rejects internal
    /// helper constants, `brecOn`/`binductionOn`, unrecorded `match_*`, and — for
    /// `f.eq_1` — matches whose major premise is a bare definition parameter
    /// (which the pin splits into `f.eq_1`, `f.eq_2`, ... rather than keeping unsplit).
    /// Computed-discriminant matches (e.g. `match hwi : w - k with ...`) are
    /// kept unsplit by the pin (`mkEqns`), so `f.eq_1 = f.eq_def`.
    fn wf_equation_rhs_admissible(&self, rhs: &Expr, locals: &[FVarId], suffix: Suffix) -> bool {
        let mut pending = vec![rhs];
        let mut seen = std::collections::HashSet::new();
        while let Some(expr) = pending.pop() {
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            let internal = |name: &Name| name.to_display_string().starts_with("_fln");
            match expr.node() {
                ExprNode::Const { name, .. } => {
                    if internal(name)
                        || (is_matcher_name(name) && !local_matcher(&self.txn.env, name))
                        || matches!(name.leaf_view(), LeafView::Str("brecOn" | "binductionOn"))
                    {
                        return false;
                    }
                }
                ExprNode::App { f, a } => {
                    if let Some(args) = subst_eq_rec_args(expr) {
                        pending.extend(args);
                        continue;
                    }
                    if suffix == Suffix::Equation {
                        let (head, args) = spine_args(expr);
                        if let ExprNode::Const { name, .. } = head.node() {
                            let major_pos = match self.txn.env.find(name) {
                                Some(ConstantInfo::Rec(rec)) if rec.rules.len() > 1 => Some(
                                    rec.num_params as usize
                                        + rec.num_motives as usize
                                        + rec.num_minors as usize
                                        + rec.num_indices as usize,
                                ),
                                _ if matches!(
                                    name.leaf_view(),
                                    LeafView::Str("casesOn" | "recOn")
                                ) =>
                                {
                                    if let Some(ConstantInfo::Induct(ind)) =
                                        self.txn.env.find(&name.parent())
                                        && ind.ctors.len() > 1
                                    {
                                        Some(ind.num_params as usize + 1 + ind.num_indices as usize)
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            if let Some(pos) = major_pos
                                && let Some(major) = args.get(pos)
                            {
                                let mut major_ref = major;
                                while let ExprNode::MData { expr: inner, .. } = major_ref.node() {
                                    major_ref = inner;
                                }
                                if matches!(major_ref.node(), ExprNode::FVar { id } if locals.contains(id))
                                {
                                    return false;
                                }
                            }
                        }
                    }
                    pending.extend([f, a]);
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        true
    }

    /// The source matcher supplies only the right-hand side. Split the
    /// compiled left-hand side until the kernel can check each branch.
    fn structural_unfold(
        &mut self,
        definition: &DefinitionVal,
        companion: Expr,
        suffix: Suffix,
    ) -> Result<Vec<Declaration>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let telescope = self.equation_telescope(definition, companion)?;
            let name = if suffix == Suffix::Equation {
                equation_name(&definition.base.name, 1)
            } else {
                Name::str(definition.base.name.clone(), "eq_def")
            };
            let rhs = cleanup_annotations(telescope.body.clone());
            let statement = self.equality(&telescope, rhs.clone());
            let type_ = self.close_locals(&telescope.locals, statement, true)?;
            let type_ = self.let_to_have(&type_, &definition.base.level_params)?;
            let unproved = || {
                failure(SourceInferenceError::EquationTheorem(Box::new(
                    NotGenerated {
                        name: name.clone(),
                        declaration: definition.base.name.clone(),
                        reason: Unsupported::Unproved,
                    },
                )))
            };
            let mut declarations = Vec::new();
            match self.txn.env.find(&name) {
                Some(ConstantInfo::Thm(previous))
                    if previous.base.level_params == definition.base.level_params
                        && previous.base.type_ == type_ => {}
                Some(_) => return Err(unproved()),
                None => {
                    let proof = self
                        .prove_match_equation(
                            &telescope.lhs,
                            &rhs,
                            &[],
                            &definition.base.level_params,
                        )?
                        .ok_or_else(unproved)?;
                    let value = self.close_locals(&telescope.locals, proof, false)?;
                    declarations.push(self.theorem(name.clone(), definition, type_.clone(), value));
                }
            }
            if suffix == Suffix::Unfold {
                declarations.push(self.const_unfold(definition, &type_, Some(name))?);
            }
            Ok(declarations)
        })();
        self.txn.lctx = saved;
        result
    }

    /// `f.eq_unfold : f = fun xs => rhs`, from the unfolding theorem's statement
    /// (`getConstUnfoldEqnFor?`). Simple definitions need only reflexivity.
    fn const_unfold(
        &mut self,
        definition: &DefinitionVal,
        unfold: &Expr,
        pointwise: Option<Name>,
    ) -> Result<Declaration, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let mut statement = unfold.clone();
            let mut locals = Vec::new();
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = statement.node()
            {
                self.tick()?;
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                statement = self.substitute(body, &Expr::fvar(id.clone()))?;
                locals.push(id);
            }
            let (head, args) = spine_args(&statement);
            let (ExprNode::Const { name, .. }, [carrier, lhs, rhs]) =
                (head.node(), args.as_slice())
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            if name != &Name::from_components(["Eq"]) {
                return Err(failure(SourceInferenceError::Scope));
            }
            let function = self.close_locals(&locals, rhs.clone(), false)?;
            let levels: Vec<Level> = definition
                .base
                .level_params
                .iter()
                .cloned()
                .map(Level::param)
                .collect();
            let constant = Expr::const_(definition.base.name.clone(), levels.clone());
            let arguments = || locals.iter().cloned().map(Expr::fvar);
            if lhs != &app_n(constant.clone(), arguments()) {
                return Err(failure(SourceInferenceError::Scope));
            }
            let level = self.sort_level_of(&definition.base.type_)?;
            let eq = Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]);
            let type_ = app_n(
                eq,
                [definition.base.type_.clone(), constant.clone(), function],
            );
            let value = if let Some(name) = pointwise {
                let witness = app_n(Expr::const_(name, levels), arguments());
                self.abstract_pointwise_equality(
                    &locals,
                    carrier.clone(),
                    lhs.clone(),
                    rhs.clone(),
                    witness,
                )?
            } else {
                let refl = Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]);
                app_n(refl, [definition.base.type_.clone(), constant])
            };
            Ok(self.theorem(
                Name::str(definition.base.name.clone(), "eq_unfold"),
                definition,
                type_,
                value,
            ))
        })();
        self.txn.lctx = saved;
        result
    }

    fn equality(&self, telescope: &Telescope, rhs: Expr) -> Expr {
        let eq = Expr::const_(
            Name::from_components(["Eq"]),
            vec![telescope.result_level.clone()],
        );
        app_n(eq, [telescope.result.clone(), telescope.lhs.clone(), rhs])
    }

    fn reflexivity(&self, telescope: &Telescope) -> Expr {
        let refl = Expr::const_(
            Name::from_components(["Eq", "refl"]),
            vec![telescope.result_level.clone()],
        );
        app_n(refl, [telescope.result.clone(), telescope.lhs.clone()])
    }

    /// `shouldGenerateEqnThms`: a definition whose type is not a proposition.
    fn proposition_typed(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<bool, NatDefinitionElabError> {
        let Some(sort) = self.known_type(&definition.base.type_)? else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let sort = self.whnf(&sort)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level } if level == &Level::zero()))
    }
}

fn unpack_psigma_all(mut expr: &Expr) -> Vec<Expr> {
    let psigma_mk = Name::from_components(["PSigma", "mk"]);
    let mut parts = Vec::new();
    loop {
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner;
        }
        let (head, args) = spine_args(expr);
        if matches!(head.node(), ExprNode::Const { name, .. } if *name == psigma_mk)
            && args.len() == 4
        {
            parts.push(args[2].clone());
            if let ExprNode::App { a, .. } = expr.node() {
                expr = a;
                continue;
            }
        }
        parts.push(expr.clone());
        return parts;
    }
}

fn unpack_psigma_depth(mut expr: &Expr, depth: usize) -> Option<Vec<Expr>> {
    let psigma_mk = Name::from_components(["PSigma", "mk"]);
    let mut parts = Vec::with_capacity(depth + 1);
    for _ in 0..depth {
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner;
        }
        let (head, args) = spine_args(expr);
        if !matches!(head.node(), ExprNode::Const { name, .. } if *name == psigma_mk)
            || args.len() != 4
        {
            return None;
        }
        parts.push(args[2].clone());
        let ExprNode::App { a, .. } = expr.node() else {
            return None;
        };
        expr = a;
    }
    parts.push(expr.clone());
    Some(parts)
}

fn contains_dependent_let(expr: &Expr) -> bool {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr.node() {
            ExprNode::LetE { non_dep: false, .. } => return true,
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

impl Context {
    /// A reference to an equation-like name that is not declared: the pin's "Unknown
    /// identifier" once its family was generated (`f.eq_4` of a definition with three
    /// equations) or when none is (a proposition), otherwise this engine's refusal.
    pub(super) fn missing_equation_theorem(
        &mut self,
        name: &Name,
    ) -> Result<NatDefinitionElabError, NatDefinitionElabError> {
        let unknown = failure(SourceInferenceError::UnknownConstant(name.clone()));
        let Some((declaration, suffix)) = target(&self.txn.env, name) else {
            return Ok(unknown);
        };
        if suffix == Suffix::Equation && equations_generated(&self.txn.env, &declaration) {
            return Ok(unknown);
        }
        let Some(definition) = safe_definition(&self.txn.env, &declaration).cloned() else {
            return Ok(unknown);
        };
        if self.proposition_typed(&definition)? {
            return Ok(unknown);
        }
        // The reason realizing it here gives, when it fails; otherwise nothing generated it.
        match realize(&self.txn.env, &Request::Name(name.clone()), self.kernel) {
            Err(
                refusal @ NatDefinitionElabError::Inference(SourceInferenceError::EquationTheorem(
                    _,
                )),
            ) => Ok(refusal),
            Err(other) => Err(other),
            Ok(_) => Ok(failure(SourceInferenceError::EquationTheorem(Box::new(
                NotGenerated {
                    name: name.clone(),
                    declaration,
                    reason: Unsupported::NotRequested,
                },
            )))),
        }
    }

    /// The equation theorems `rw [f]` rewrites with, when `syntax` names a global definition
    /// that has them (`withRWRulesSeq`'s `processId`, vendored Lean/Elab/Tactic/Rewrite.lean:
    /// 86-103): a local is never one, and `@f` is read as `f`.
    pub(super) fn rewrite_rule_equations(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<(Name, Vec<Name>)>, NatDefinitionElabError> {
        let ident = match syntax {
            Syntax::Ident { .. } => syntax,
            Syntax::Node { kind, args, .. }
                if kind == &parser_kind(&["Term", "explicit"]) && args.len() == 2 =>
            {
                &args[1]
            }
            _ => return Ok(None),
        };
        let Syntax::Ident { val, .. } = ident else {
            return Ok(None);
        };
        if self.txn.lctx.find_by_user_name(val).is_some() {
            return Ok(None);
        }
        let (resolved, explicit_target) = self.resolve_unambiguous_identifier_name(ident)?;
        let Some(resolved) = resolved else {
            return Ok(None);
        };
        if (!explicit_target && self.txn.lctx.find_by_user_name(&resolved).is_some())
            || self.defining.as_ref() == Some(&resolved)
            || self.recursion.as_ref().is_some_and(|r| r.name == resolved)
        {
            return Ok(None);
        }
        let Some(definition) = safe_definition(&self.txn.env, &resolved).cloned() else {
            return Ok(None);
        };
        if is_matcher_name(&resolved) || self.proposition_typed(&definition)? {
            return Ok(None);
        }
        let equations = generated_equations(&self.txn.env, &resolved);
        if equations.is_empty() {
            return Err(self.missing_equation_theorem(&equation_name(&resolved, 1))?);
        }
        Ok(Some((resolved, equations)))
    }
}

/// What a source reference to an equation-like name needs before it resolves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    /// `f.eq_<n>`, `f.eq_def` or `f.eq_unfold`, by its full name.
    Name(Name),
    /// All of `f`'s equations, as `rw [f]` and `grind [f]` ask (`getEqnsFor?`).
    Equations(Name),
}

fn equation_like_leaf(name: &Name) -> bool {
    matches!(name.leaf_view(), LeafView::Str(leaf)
        if leaf == "eq_def"
            || leaf == "eq_unfold"
            || leaf.strip_prefix("eq_").is_some_and(is_nat))
}

/// The equation theorems `syntax` refers to that are not generated yet, in source order: each
/// identifier that resolves in `scope` to an equation-like name of a definition, and each
/// `rw [f]`/`rewrite [f]` rule, `grind [f]` parameter, or non-`dsimp` forward `simp [f]`
/// lemma naming a definition (skipping `Simp.ignoreEquations` targets for `simp`).
/// The pin generates them when it resolves
/// the name (its reserved-name action); a reference later elaborated as a local still asks
/// here, so this may ask for more than the pin generates, never less.
pub fn requests(
    syntaxes: &[&Syntax],
    env: &Environment,
    scope: &SourceScope,
    kernel: Budget,
) -> Result<Vec<Request>, NatDefinitionElabError> {
    let mut context = Context::scoped(env, kernel, scope)?;
    let declaration_id = parser_kind(&["Command", "declId"]);
    let rewrite_rule = parser_kind(&["Tactic", "rwRule"]);
    let grind_lemma = parser_kind(&["Tactic", "grindLemma"]);
    let simp_lemma = parser_kind(&["Tactic", "simpLemma"]);
    let dsimp_kinds = [
        parser_kind(&["Tactic", "dsimp"]),
        parser_kind(&["Tactic", "dsimpAutoUnfold"]),
        parser_kind(&["Tactic", "dsimpTrace"]),
        parser_kind(&["Tactic", "Conv", "dsimp"]),
    ];
    let explicit = parser_kind(&["Term", "explicit"]);
    let mut found: Vec<Request> = Vec::new();
    let mut pending: Vec<(&Syntax, bool)> = syntaxes.iter().rev().map(|s| (*s, false)).collect();
    while let Some((syntax, in_dsimp)) = pending.pop() {
        context.tick()?;
        match syntax {
            Syntax::Ident { val, preresolved, .. }
                if equation_like_leaf(val)
                    || preresolved.iter().any(|entry| matches!(entry,
                        fln_syntax::tree::Preresolved::Decl { name, .. } if equation_like_leaf(name))) =>
            {
                if let (Some(resolved), _) = context.resolve_unambiguous_identifier_name(syntax)?
                    && !env.contains(&resolved)
                    && target(env, &resolved).is_some()
                {
                    found.push(Request::Name(resolved));
                }
            }
            Syntax::Node { kind, .. } if kind == &declaration_id => {}
            Syntax::Node { kind, args, .. } => {
                if (kind == &rewrite_rule || kind == &grind_lemma)
                    && let [_, term] = args.as_slice()
                {
                    let ident = match term {
                        Syntax::Node { kind: term_kind, args, .. }
                            if kind == &rewrite_rule && term_kind == &explicit && args.len() == 2 => {
                            &args[1]
                        }
                        _ => term,
                    };
                    if let Syntax::Ident { .. } = ident
                        && let (Some(resolved), _) = context.resolve_unambiguous_identifier_name(ident)?
                        && safe_definition(env, &resolved).is_some()
                        && !is_matcher_name(&resolved)
                        // Rechecking a selected definition's existing family
                        // also validates its recorded equation provenance;
                        // an arbitrary declaration called `f.eq_1` is not an
                        // equation producer.
                        && (kind == &grind_lemma || !equations_generated(env, &resolved))
                    {
                        found.push(Request::Equations(resolved));
                    }
                } else if !in_dsimp
                    && kind == &simp_lemma
                    && let [_, arrow, term] = args.as_slice()
                    && matches!(arrow, Syntax::Node { args, .. } if args.is_empty())
                    && let Syntax::Ident { .. } = term
                    && let (Some(resolved), _) = context.resolve_unambiguous_identifier_name(term)?
                    && safe_definition(env, &resolved).is_some()
                    && !is_matcher_name(&resolved)
                    && !equations_generated(env, &resolved)
                    && !super::scope::simp::equations::ignores_equations(env, &resolved)?
                {
                    found.push(Request::Equations(resolved));
                }
                let child_in_dsimp = in_dsimp || dsimp_kinds.iter().any(|dsimp| dsimp == kind);
                pending.extend(args.iter().rev().map(|arg| (arg, child_in_dsimp)));
            }
            _ => {}
        }
    }
    let mut unique = Vec::new();
    for request in found {
        if !unique.contains(&request) {
            unique.push(request);
        }
    }
    Ok(unique)
}

/// The declarations to admit, in order, so that what `request` asks for exists: the pin's
/// realization of the reserved name. Nothing for a name already generated, a definition whose
/// type is a proposition (the pin generates no equations for it) or a name no definition
/// reserves; a refusal for a definition this engine does not generate equations for.
pub fn realize(
    env: &Environment,
    request: &Request,
    kernel: Budget,
) -> Result<Vec<Declaration>, NatDefinitionElabError> {
    let (declaration, suffix, name) = match request {
        Request::Name(name) => match target(env, name) {
            Some((declaration, suffix)) => (declaration, suffix, name.clone()),
            None => return Ok(Vec::new()),
        },
        Request::Equations(declaration) => (
            declaration.clone(),
            Suffix::Equation,
            equation_name(declaration, 1),
        ),
    };
    let Some(definition) = safe_definition(env, &declaration).cloned() else {
        return Ok(Vec::new());
    };
    if is_matcher_name(&declaration) {
        return Ok(Vec::new());
    }
    let unfold_name = Name::str(declaration.clone(), "eq_def");
    let const_unfold_name = Name::str(declaration.clone(), "eq_unfold");
    let done = match suffix {
        Suffix::Equation => equations_generated(env, &declaration),
        Suffix::Def => env.contains(&unfold_name),
        Suffix::Unfold => env.contains(&const_unfold_name),
    };
    if done {
        return Ok(Vec::new());
    }
    let mut context = Context::new(env, kernel);
    if context.proposition_typed(&definition)? {
        return Ok(Vec::new());
    }
    let definition = match context.replace_lifted_local_functions(&definition)? {
        Some(rewritten) => DefinitionVal {
            value: rewritten,
            ..definition
        },
        None => definition,
    };
    if let Some(mut reason) = unsupported_reason(env, &declaration, &definition.value) {
        // A definition by pattern matching, non-recursive or structural: its equations from
        // its recorded `match`.
        let well_founded = mentions_well_founded(&definition.value);
        if matches!(reason, Unsupported::CompiledMatch | Unsupported::Recursive) && well_founded {
            if let Some(declarations) =
                context.well_founded_equation_theorems(&definition, suffix)?
            {
                return Ok(declarations);
            }
            reason = Unsupported::WellFounded;
        }
        if matches!(reason, Unsupported::CompiledMatch | Unsupported::Recursive) {
            match journal::find(env, &declaration)? {
                Some(record) if suffix == Suffix::Equation => {
                    return context.matched_equations(&definition, &record);
                }
                Some(_) if super::scope::structurally_recursive(env, &declaration) => {
                    if let Some(companion) = structural_matcher(env, &definition)?
                        .or_else(|| structural_unfold_companion(env, &definition))
                    {
                        return context.structural_unfold(&definition, companion, suffix);
                    }
                    reason = Unsupported::MatchInStatement;
                }
                Some(_) => reason = Unsupported::MatchInStatement,
                None if super::scope::structurally_recursive(env, &declaration) => {
                    if let Some(companion) = structural_unfold_companion(env, &definition) {
                        return context.structural_unfold(&definition, companion, suffix);
                    }
                }
                None if reason == Unsupported::CompiledMatch => {
                    reason = Unsupported::UnrecordedMatch;
                }
                None => {}
            }
        }
        return Err(failure(SourceInferenceError::EquationTheorem(Box::new(
            NotGenerated {
                name,
                declaration,
                reason,
            },
        ))));
    }
    // A definition applying its matcher on a parameter discriminant: its equations split
    // the recorded `match`, while `eq_def`, `eq_unfold`, and non-parameter matches (e.g.
    // `Int.subNatNat`) state the unsplit value, matcher and all, as the pin's `mkEqns` does.
    if suffix == Suffix::Equation
        && (applies_splittable_matcher(env, &definition.value)
            || journal::find(env, &declaration)?.is_some())
    {
        let record = match journal::find(env, &declaration)? {
            Some(record) => Some(record),
            None => context.reconstruct_imported_matcher_record(&definition)?,
        };
        return match record {
            Some(record) => context.matched_equations(&definition, &record),
            None => Err(failure(SourceInferenceError::EquationTheorem(Box::new(
                NotGenerated {
                    name,
                    declaration,
                    reason: Unsupported::UnrecordedMatch,
                },
            )))),
        };
    }
    Ok(match suffix {
        Suffix::Equation => vec![context.simple_equation(&definition)?],
        Suffix::Def => vec![context.simple_unfold(&definition)?],
        Suffix::Unfold => {
            let mut declarations = Vec::new();
            let unfold = match env.find(&unfold_name) {
                Some(info) => info.constant_val().type_.clone(),
                None => {
                    let declaration = context.simple_unfold(&definition)?;
                    let Declaration::Thm(theorem) = &declaration else {
                        unreachable!("an unfolding theorem")
                    };
                    let type_ = theorem.base.type_.clone();
                    declarations.push(declaration);
                    type_
                }
            };
            declarations.push(context.const_unfold(&definition, &unfold, None)?);
            declarations
        }
    })
}

/// Reconstruct nonrecursive pattern equations even when their names already
/// exist. A consumer must check or compare the candidates before reusing them;
/// an existing `eq_1` name alone is not realization provenance.
pub fn pattern_equation_candidates(
    env: &Environment,
    declaration: &Name,
    kernel: Budget,
) -> Result<Option<Vec<Declaration>>, NatDefinitionElabError> {
    let Some(definition) = safe_definition(env, declaration) else {
        return Ok(None);
    };
    let reason = unsupported_reason(env, declaration, &definition.value);
    if is_matcher_name(declaration)
        || !(reason == Some(Unsupported::CompiledMatch)
            || (reason.is_none()
                && (applies_local_matcher(env, &definition.value)
                    || journal::find(env, declaration)?.is_some())))
    {
        return Ok(None);
    }
    let mut context = Context::new(env, kernel);
    if context.proposition_typed(definition)? {
        return Ok(None);
    }
    let record = match journal::find(env, declaration)? {
        Some(record) => Some(record),
        None if applies_splittable_matcher(env, &definition.value) => {
            context.reconstruct_imported_matcher_record(definition)?
        }
        None => None,
    };
    let Some(record) = record else {
        return Ok(None);
    };
    context.matched_equations(definition, &record).map(Some)
}

impl Context {
    /// Reconstruct a [`journal::Record`] for an imported `.olean` definition
    /// whose body applies an imported matcher recorded in `matcher::journal`
    /// (e.g. `Int.emod` applying `Int.emod.match_1`), reading the exact branch
    /// patterns directly from the matcher's checked type signature.
    fn reconstruct_imported_matcher_record(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Option<journal::Record>, NatDefinitionElabError> {
        let saved_lctx = self.txn.lctx.clone();
        let built = self.reconstruct_imported_matcher_record_inner(definition);
        self.txn.lctx = saved_lctx;
        built
    }

    fn reconstruct_imported_matcher_record_inner(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Option<journal::Record>, NatDefinitionElabError> {
        let mut param_decls: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::new();
        let mut body = definition.value.clone();
        loop {
            self.tick()?;
            match body.node() {
                ExprNode::MData { expr, .. } => body = expr.clone(),
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body: inner,
                    binder_info,
                } => {
                    let id = FVarId(self.fresh_name()?);
                    let ty = cleanup_annotations(binder_type.clone());
                    let binfo = *binder_info;
                    let bname = binder_name.clone();
                    self.txn
                        .lctx
                        .add_param(id.clone(), bname.clone(), ty.clone(), binfo);
                    body = self.substitute(inner, &Expr::fvar(id.clone()))?;
                    param_decls.push((id, bname, ty, binfo));
                }
                _ => break,
            }
        }
        let mut head = &body;
        let mut args = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            args.push(a.clone());
            head = f;
        }
        args.reverse();
        while let ExprNode::MData { expr, .. } = head.node() {
            head = expr;
        }
        let ExprNode::Const {
            name: matcher_name,
            levels: matcher_levels,
        } = head.node()
        else {
            return Ok(None);
        };
        if !is_matcher_name(matcher_name) {
            return Ok(None);
        }
        let Some(row) = super::matcher::journal::find(&self.txn.env, matcher_name)? else {
            return Ok(None);
        };
        if row.key != super::matcher::journal::imported_key() {
            return Ok(None);
        }
        if args.len() != row.arity() || row.num_discrs == 0 || row.alt_fields.is_empty() {
            return Ok(None);
        }
        let Some(matcher_info) = self.txn.env.find(matcher_name).cloned() else {
            return Ok(None);
        };
        let matcher_val = matcher_info.constant_val();
        if matcher_val.level_params.len() != matcher_levels.len() {
            return Ok(None);
        }
        let mut discriminants = Vec::with_capacity(row.num_discrs);
        let mut seen_discrs = std::collections::HashSet::new();
        for discr in &args[row.num_params + 1..row.prefix()] {
            let mut d = discr;
            while let ExprNode::MData { expr, .. } = d.node() {
                d = expr;
            }
            let ExprNode::FVar { id } = d.node() else {
                return Ok(None);
            };
            let Some(pos) = param_decls.iter().position(|(pid, _, _, _)| pid == id) else {
                return Ok(None);
            };
            if !seen_discrs.insert(pos) {
                return Ok(None);
            }
            discriminants.push(pos);
        }
        let mut motive_names = Vec::with_capacity(row.num_discrs);
        let mut motive_cursor = &args[row.num_params];
        for _ in 0..row.num_discrs {
            while let ExprNode::MData { expr, .. } = motive_cursor.node() {
                motive_cursor = expr;
            }
            if let ExprNode::Lam {
                binder_name, body, ..
            } = motive_cursor.node()
            {
                motive_names.push(binder_name.clone());
                motive_cursor = body;
            } else {
                motive_names.push(Name::from_components(["x"]));
            }
        }
        let mut m_ty = self.instantiate_params(
            &matcher_val.type_,
            &matcher_val.level_params,
            matcher_levels,
        )?;
        for param_arg in &args[..row.num_params] {
            self.tick()?;
            let ExprNode::ForallE { body: inner, .. } = m_ty.node() else {
                return Ok(None);
            };
            m_ty = self.substitute(inner, param_arg)?;
        }
        let ExprNode::ForallE {
            binder_type: motive_ty,
            body: after_motive,
            ..
        } = m_ty.node()
        else {
            return Ok(None);
        };
        let motive_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            motive_id.clone(),
            Name::from_components(["_fln_motive"]),
            motive_ty.clone(),
            BinderInfo::Default,
        );
        m_ty = self.substitute(after_motive, &Expr::fvar(motive_id.clone()))?;
        for discr_arg in &args[row.num_params + 1..row.prefix()] {
            self.tick()?;
            let ExprNode::ForallE { body: inner, .. } = m_ty.node() else {
                return Ok(None);
            };
            m_ty = self.substitute(inner, discr_arg)?;
        }
        let alt_args = &args[row.prefix()..];
        let mut alternatives = Vec::with_capacity(row.alt_fields.len());
        let unit_name = Name::from_components(["Unit"]);
        let punit_name = Name::from_components(["PUnit"]);
        for (alt_expr, &num_fields) in alt_args.iter().zip(&row.alt_fields) {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type: alt_ty,
                body: next_m_ty,
                ..
            } = m_ty.node()
            else {
                return Ok(None);
            };
            let mut h_ty = alt_ty.clone();
            m_ty = self.substitute(next_m_ty, alt_expr)?;
            let alt_saved = self.txn.lctx.clone();
            let mut field_decls: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::new();
            let mut rhs = alt_expr.clone();
            if num_fields == 0 {
                let mut peeled = &h_ty;
                while let ExprNode::MData { expr, .. } = peeled.node() {
                    peeled = expr;
                }
                if let ExprNode::ForallE {
                    binder_type, body, ..
                } = peeled.node()
                {
                    let domain = self.whnf(binder_type)?;
                    let unit_val = match domain.node() {
                        ExprNode::Const { name, levels }
                            if *name == unit_name && levels.is_empty() =>
                        {
                            Some(Expr::const_(
                                Name::from_components(["Unit", "unit"]),
                                Vec::new(),
                            ))
                        }
                        ExprNode::Const { name, levels } if *name == punit_name => Some(
                            Expr::const_(Name::from_components(["PUnit", "unit"]), levels.clone()),
                        ),
                        _ => None,
                    };
                    if let Some(unit_val) = unit_val {
                        h_ty = self.substitute(body, &unit_val)?;
                        rhs = match rhs.node() {
                            ExprNode::Lam { body: rhs_body, .. } => {
                                self.substitute(rhs_body, &unit_val)?
                            }
                            _ => Expr::app(rhs, unit_val),
                        };
                    }
                }
            } else {
                for _ in 0..num_fields {
                    self.tick()?;
                    while let ExprNode::MData { expr, .. } = h_ty.node() {
                        h_ty = expr.clone();
                    }
                    let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body: inner,
                        binder_info,
                    } = h_ty.node()
                    else {
                        self.txn.lctx = alt_saved;
                        return Ok(None);
                    };
                    let fid = FVarId(self.fresh_name()?);
                    let fname = binder_name.clone();
                    let fty = cleanup_annotations(binder_type.clone());
                    let fbinfo = *binder_info;
                    self.txn
                        .lctx
                        .add_param(fid.clone(), fname.clone(), fty.clone(), fbinfo);
                    let fexpr = Expr::fvar(fid.clone());
                    h_ty = self.substitute(inner, &fexpr)?;
                    rhs = match rhs.node() {
                        ExprNode::Lam { body: rhs_body, .. } => {
                            self.substitute(rhs_body, &fexpr)?
                        }
                        _ => Expr::app(rhs, fexpr),
                    };
                    field_decls.push((fid, fname, fty, fbinfo));
                }
            }
            self.txn.lctx = alt_saved;
            let (h_head, pats) = spine_args(&h_ty);
            let mut h_head = h_head;
            while let ExprNode::MData { expr, .. } = h_head.node() {
                h_head = expr;
            }
            if !matches!(h_head.node(), ExprNode::FVar { id } if *id == motive_id)
                || pats.len() != row.num_discrs
            {
                return Ok(None);
            }
            let mut packed = journal::pack(pats.into_iter().chain(std::iter::once(rhs)));
            for (fid, fname, fty, fbinfo) in field_decls.into_iter().rev() {
                packed = Expr::lam(
                    fname,
                    fty,
                    packed
                        .abstract_fvar(&fid, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    fbinfo,
                );
            }
            for (pid, pname, pty, pbinfo) in param_decls.iter().rev() {
                packed = Expr::lam(
                    pname.clone(),
                    pty.clone(),
                    packed
                        .abstract_fvar(pid, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    *pbinfo,
                );
            }
            alternatives.push(packed);
        }
        Ok(Some(journal::Record {
            declaration: definition.base.name.clone(),
            arity: param_decls.len(),
            discriminants,
            motive_names,
            key: Expr::const_(Name::anonymous(), Vec::new()),
            alternatives,
        }))
    }
}

/// The shared simple-equation producer, without the already-generated-name
/// shortcut used by lazy realization. Simp registration uses this same proof
/// construction, then checks/adopts it through ordinary engine admission.
/// Pattern equations retain their separate recorded-matcher realization path.
pub fn simple_equation_candidate(
    env: &Environment,
    declaration: &Name,
    kernel: Budget,
) -> Result<Option<Declaration>, NatDefinitionElabError> {
    let Some(definition) = safe_definition(env, declaration).cloned() else {
        return Ok(None);
    };
    if is_matcher_name(declaration) {
        return Ok(None);
    }
    let mut context = Context::new(env, kernel);
    if context.proposition_typed(&definition)? {
        return Ok(None);
    }
    let definition = match context.replace_lifted_local_functions(&definition)? {
        Some(rewritten) => DefinitionVal {
            value: rewritten,
            ..definition
        },
        None => definition,
    };
    if unsupported_reason(env, declaration, &definition.value).is_some()
        || applies_local_matcher(env, &definition.value)
    {
        return Ok(None);
    }
    context.simple_equation(&definition).map(Some)
}

/// Whether `rw [f]` asks for `f`'s equations: a safe definition whose type is not a
/// proposition (`getEqnsFor?`'s `shouldGenerateEqnThms`).
pub fn has_equations(
    env: &Environment,
    declaration: &Name,
    kernel: Budget,
) -> Result<bool, NatDefinitionElabError> {
    let Some(definition) = safe_definition(env, declaration).cloned() else {
        return Ok(false);
    };
    if is_matcher_name(declaration) {
        return Ok(false);
    }
    let mut context = Context::new(env, kernel);
    Ok(!context.proposition_typed(&definition)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equation_like_suffixes_follow_the_pins_reserved_names() {
        for (text, expected) in [
            ("eq_1", true),
            ("eq_12", true),
            ("eq_1_0", true),
            ("eq_def", true),
            ("eq_unfold", true),
            ("eq_", false),
            ("eq_x", false),
            ("eq", false),
            ("eq_1_", false),
        ] {
            let suffix = match text {
                "eq_def" | "eq_unfold" => true,
                _ => text.strip_prefix("eq_").is_some_and(is_nat),
            };
            assert_eq!(suffix, expected, "{text}");
        }
        assert!(is_matcher_name(&Name::from_components(["f", "match_1"])));
        assert!(!is_matcher_name(&Name::from_components(["f", "match_"])));
        assert!(!is_matcher_name(&Name::from_components(["f", "matcher"])));
    }
}
