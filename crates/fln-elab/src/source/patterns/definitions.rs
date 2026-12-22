//! Definition patterns are normalized only from admitted `[match_pattern]`
//! targets. Fresh symbolic arguments retain source patterns through beta,
//! delta, let, projection and recursor reduction. The resulting constructor
//! tree is compiled by the ordinary checked matrix backend; original rows
//! separately retain their type obligations.
use super::*;
use fln_env::constants::DefinitionVal;
use std::collections::BTreeSet;

/// The inductive family and, when closed, the exact field type.
type PatternFieldSpec = (Option<Name>, Option<Expr>);

pub(in crate::source) fn unsupported(reason: &'static str) -> NatDefinitionElabError {
    failure(SourceInferenceError::Match(
        matching::MatchError::UnsupportedDefinitionPattern(reason),
    ))
}

pub(in crate::source) fn hole(syntax: &Syntax) -> bool {
    matches!(syntax.kind(), Some(kind)
        if kind == &parser_kind(&["Term", "hole"])
            || kind == &parser_kind(&["Term", "syntheticHole"]))
}

/// Syntax labels, type annotations and application heads are not pattern
/// variables. Only their value positions are traversed or rewritten.
pub(super) fn child_is_pattern(kind: &Name, index: usize) -> bool {
    if kind == &parser_kind(&["Term", "app"]) {
        index == 1
    } else if kind == &parser_kind(&["Term", "namedArgument"])
        || kind == &parser_kind(&["Term", "namedPattern"])
    {
        index == 3
    } else if kind == &parser_kind(&["Term", "paren"])
        || kind == &parser_kind(&["Term", "typeAscription"])
        || kind == &parser_kind(&["Term", "structInstField"])
        || kind == &parser_kind(&["Term", "matchAlt"])
    {
        index == 1
    } else if kind == &parser_kind(&["Term", "structInst"])
        || kind == &parser_kind(&["Term", "structInstFieldDef"])
    {
        index == 2
    } else {
        !["dotIdent", "explicitUniv", "inaccessible", "structInstLVal"]
            .iter()
            .any(|label| kind == &parser_kind(&["Term", label]))
    }
}

pub(in crate::source) fn application_parts(
    syntax: &Syntax,
) -> Result<(&Syntax, Vec<&Syntax>, bool), NatDefinitionElabError> {
    let (mut head, arguments) = if syntax.kind() == Some(&parser_kind(&["Term", "app"])) {
        let [head, arguments] = expect_node(
            syntax,
            &parser_kind(&["Term", "app"]),
            2,
            "definition pattern application",
        )?
        else {
            return Err(invalid());
        };
        (
            head,
            expect_null_args(arguments, "definition pattern arguments")?
                .iter()
                .collect(),
        )
    } else {
        (syntax, Vec::new())
    };
    while let Some(inner) = parenthesized_inner(head)? {
        head = inner;
    }
    let explicit = head.kind() == Some(&parser_kind(&["Term", "explicit"]));
    if explicit {
        let [at, inner] = expect_node(
            head,
            &parser_kind(&["Term", "explicit"]),
            2,
            "explicit definition pattern",
        )?
        else {
            return Err(invalid());
        };
        expect_atom(at, "@", "explicit definition pattern")?;
        head = inner;
    }
    Ok((head, arguments, explicit))
}

struct Symbol {
    source: Option<Syntax>,
    accessible: bool,
    used: bool,
}

fn dot_ident_matches_any_tag(head: &Syntax, tags: &BTreeSet<Name>) -> bool {
    let Syntax::Node { kind, args, .. } = head else {
        return false;
    };
    if kind != &parser_kind(&["Term", "dotIdent"]) {
        return false;
    }
    let [
        Syntax::Atom { val: dot, .. },
        Syntax::Ident { val: leaf, .. },
    ] = args.as_slice()
    else {
        return false;
    };
    dot == "."
        && tags
            .iter()
            .any(|tag| match (tag.leaf_view(), leaf.leaf_view()) {
                (fln_core::name::LeafView::Str(a), fln_core::name::LeafView::Str(b)) => a == b,
                _ => false,
            })
}

fn column_has_candidate_dot_tag(alts: &[Syntax], column: usize, tags: &BTreeSet<Name>) -> bool {
    let mut pending = Vec::new();
    for alt in alts {
        if alt.kind() == Some(&parser_kind(&["Term", "matchAlt"]))
            && let Syntax::Node { args, .. } = alt
            && let Some(row_group) = args.get(1)
            && let Ok([group]) = expect_null_args(row_group, "one pattern row")
            && let Ok(cols) = sequence(group)
            && let Some(col) = cols.get(column)
        {
            pending.push(*col);
        }
    }
    while let Some(node) = pending.pop() {
        if dot_ident_matches_any_tag(node, tags) {
            return true;
        }
        if let Syntax::Node { kind, args, .. } = node {
            if kind == &parser_kind(&["Term", "app"])
                && let [head, rest] = args.as_slice()
            {
                pending.push(head);
                if let Ok(items) = expect_null_args(rest, "args") {
                    pending.extend(items);
                }
            } else {
                for (i, arg) in args.iter().enumerate() {
                    if child_is_pattern(kind, i) {
                        pending.push(arg);
                    }
                }
            }
        }
    }
    false
}

fn column_has_candidate_coercion_pattern(alts: &[Syntax], column: usize) -> bool {
    let ascription = parser_kind(&["Term", "typeAscription"]);
    let neg = Name::from_components(["term-_"]);
    let mut pending = Vec::new();
    for alt in alts {
        if alt.kind() == Some(&parser_kind(&["Term", "matchAlt"]))
            && let Syntax::Node { args, .. } = alt
            && let Some(row_group) = args.get(1)
            && let Ok([group]) = expect_null_args(row_group, "one pattern row")
            && let Ok(cols) = sequence(group)
            && let Some(col) = cols.get(column)
        {
            pending.push(*col);
        }
    }
    while let Some(node) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = node {
            if kind == &ascription || kind == &neg {
                return true;
            }
            if kind == &parser_kind(&["Term", "app"])
                && let [head, rest] = args.as_slice()
            {
                pending.push(head);
                if let Ok(items) = expect_null_args(rest, "args") {
                    pending.extend(items);
                }
            } else {
                for (i, arg) in args.iter().enumerate() {
                    if child_is_pattern(kind, i) {
                        pending.push(arg);
                    }
                }
            }
        }
    }
    false
}

fn column_has_nested_int_literal_pattern(alts: &[Syntax], column: usize) -> bool {
    let mut pending = Vec::new();
    for alt in alts {
        if alt.kind() == Some(&parser_kind(&["Term", "matchAlt"]))
            && let Syntax::Node { args, .. } = alt
            && let Some(row_group) = args.get(1)
            && let Ok([group]) = expect_null_args(row_group, "one pattern row")
            && let Ok(cols) = sequence(group)
            && let Some(col) = cols.get(column)
        {
            pending.push((*col, false));
        }
    }
    while let Some((node, inside_ctor)) = pending.pop() {
        if inside_ctor
            && (node.kind() == Some(&Name::from_components(["num"]))
                || node.kind() == Some(&Name::from_components(["term-_"])))
        {
            return true;
        }
        if let Syntax::Node { kind, args, .. } = node {
            if kind == &parser_kind(&["Term", "app"])
                && let [_, rest] = args.as_slice()
            {
                if let Ok(items) = expect_null_args(rest, "args") {
                    for item in items {
                        pending.push((item, true));
                    }
                }
            } else {
                for (i, arg) in args.iter().enumerate() {
                    if child_is_pattern(kind, i) {
                        pending.push((arg, inside_ctor));
                    }
                }
            }
        }
    }
    false
}

impl Context {
    pub(in crate::source) fn pattern_definition(
        &mut self,
        name: &Name,
    ) -> Result<Option<DefinitionVal>, NatDefinitionElabError> {
        let tags = crate::match_pattern::read(&self.txn.env)
            .map_err(scope::executable::match_pattern_error)?;
        self.pattern_definition_in(name, &tags)
    }

    fn pattern_definition_in(
        &mut self,
        name: &Name,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<DefinitionVal>, NatDefinitionElabError> {
        if !tags.contains(name) {
            return Ok(None);
        }
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name) else {
            return Err(unsupported(
                "a match_pattern body is not exposed in this environment",
            ));
        };
        if definition.safety != DefinitionSafety::Safe {
            return Err(unsupported(
                "unsafe or partial definitions cannot be unfolded as patterns",
            ));
        }
        let reducibility = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        if reducibility.status(name) == crate::reducibility::Reducibility::Irreducible {
            return Err(unsupported(
                "an irreducible definition remains inaccessible in source patterns",
            ));
        }
        Ok(Some(definition.clone()))
    }

    // Reserve the cloned context only when a column actually needs a trial.
    // Ordinary identifier lookup runs inside do/match lowering on small stacks.
    // Keep the work charge even when the speculative result is discarded.
    pub(in crate::source) fn pattern_column_trial(
        &mut self,
        probe: impl FnOnce(&mut Self) -> Result<Expr, NatDefinitionElabError>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut trial = self.clone();
        let result = probe(&mut trial);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(value) => Ok(Some(value)),
            Err(problem) if tactics::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    fn pattern_column_whnf(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.pattern_column_trial(|trial| {
            trial.whnf_with_transparency(type_, UnificationTransparency::Default, false)
        })
    }

    /// Reduce `type_` speculatively (without mutating caller metavariables) and
    /// return its inductive head family name when it names an admitted inductive.
    pub(in crate::source) fn inductive_family_of_type(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let Some(reduced) = self.pattern_column_whnf(type_)? else {
            return Ok(None);
        };
        let (head, _) = operators::spine(&reduced);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        Ok(matches!(self.txn.env.find(name), Some(ConstantInfo::Induct(_))).then(|| name.clone()))
    }

    /// Best-effort, side-effect-free inductive family lookup for each match
    /// discriminant (local identifiers, constants, and simple applications),
    /// used only to resolve dotted `@[match_pattern]` heads such as `.isFalse` /
    /// `.isTrue` under Lean v4.36.0's 1-constructor `class Decidable`.
    pub(in crate::source) fn pattern_column_families(
        &mut self,
        discriminants: &[&Syntax],
    ) -> Result<Vec<Option<Name>>, NatDefinitionElabError> {
        self.pattern_column_families_opt(discriminants, None, false)
    }

    pub(in crate::source) fn pattern_column_families_for_elab(
        &mut self,
        discriminants: &[&Syntax],
        alts: &[Syntax],
    ) -> Result<Vec<Option<Name>>, NatDefinitionElabError> {
        self.pattern_column_families_opt(discriminants, Some(alts), true)
    }

    fn pattern_column_families_opt(
        &mut self,
        discriminants: &[&Syntax],
        alts: Option<&[Syntax]>,
        allow_speculative: bool,
    ) -> Result<Vec<Option<Name>>, NatDefinitionElabError> {
        let mut families = Vec::with_capacity(discriminants.len());
        let tags = if allow_speculative {
            crate::match_pattern::read(&self.txn.env)
                .map_err(scope::executable::match_pattern_error)?
        } else {
            BTreeSet::new()
        };
        let try_coercions = allow_speculative && self.has_coercion_class("CoeT")?;
        let has_int = allow_speculative && self.txn.env.contains(&Name::from_components(["Int"]));
        for (col_idx, discriminant) in discriminants.iter().enumerate() {
            self.tick()?;
            let parts = expect_node(
                discriminant,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "discriminant",
            )?;
            let mut syntax = &parts[1];
            while let Some(inner) = parenthesized_inner(syntax)? {
                syntax = inner;
            }
            let (head, arguments, explicit) = application_parts(syntax)?;
            let head_type = match head {
                Syntax::Ident {
                    val, preresolved, ..
                } if preresolved.is_empty() => {
                    if let Some(local) = self.txn.lctx.find_by_user_name(val) {
                        Some(local.type_.clone())
                    } else if let Some(recursion) = self
                        .recursion
                        .iter()
                        .chain(self.enclosing_recursions.iter().rev())
                        .find(|r| {
                            &r.name == val
                                || (val.parent().is_anonymous()
                                    && r.name.leaf_view() == val.leaf_view())
                        })
                    {
                        Some(recursion.reference.type_.clone())
                    } else {
                        match self.resolve_source_name(val) {
                            Ok(Some(resolved)) => self
                                .txn
                                .env
                                .find(&resolved)
                                .map(|info| info.constant_val().type_.clone()),
                            // Generated numeric binders have no source spelling.
                            // Overloaded names also need later type information.
                            Ok(None)
                            | Err(NatDefinitionElabError::Inference(
                                SourceInferenceError::NameScope(
                                    scope::ScopeError::InvalidName
                                    | scope::ScopeError::Ambiguous(..),
                                ),
                            )) => None,
                            Err(problem) => return Err(problem),
                        }
                    }
                }
                _ => None,
            };
            let mut family = if let Some(mut ty) = head_type {
                if !arguments.is_empty() {
                    let mut remaining = arguments.len();
                    while remaining > 0 {
                        self.tick()?;
                        let Some(reduced) = self.pattern_column_whnf(&ty)? else {
                            break;
                        };
                        let ExprNode::ForallE {
                            binder_info, body, ..
                        } = reduced.node()
                        else {
                            break;
                        };
                        if explicit || *binder_info == BinderInfo::Default {
                            remaining -= 1;
                        }
                        ty = body.clone();
                    }
                }
                self.inductive_family_of_type(&ty)?
            } else {
                None
            };
            if family.is_none()
                && allow_speculative
                && alts.is_some_and(|alts| {
                    (!tags.is_empty() && column_has_candidate_dot_tag(alts, col_idx, &tags))
                        || (try_coercions && column_has_candidate_coercion_pattern(alts, col_idx))
                        || (has_int && column_has_nested_int_literal_pattern(alts, col_idx))
                })
                && let Some(type_) = self.pattern_column_trial(|trial| {
                    let typed = trial.term(&parts[1], None)?;
                    trial.resolve_instances(false)?;
                    trial.flush(false)?;
                    trial.instantiate(&typed.type_)
                })?
            {
                family = self.inductive_family_of_type(&type_)?;
            }
            families.push(family);
        }
        Ok(families)
    }

    /// Returns `true` when `syntax` is a `Term.match` whose patterns contain a
    /// type-ascribed pattern `(p : S)` in a column whose inductive family is not
    /// yet known (e.g., a discriminant bound by an enclosing `let`, `fun`, or
    /// outer `match`) while `CoeT` coercions exist in the environment.
    pub(in crate::source) fn has_unresolved_coercion_pattern(
        &mut self,
        syntax: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        if syntax.kind() != Some(&parser_kind(&["Term", "match"]))
            || !self.has_coercion_class("CoeT")?
        {
            return Ok(false);
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "coercion pattern match",
        )?;
        let discriminants = sequence(&parts[3])?;
        let families = self.pattern_column_families(&discriminants)?;
        if families.iter().all(Option::is_some) {
            return Ok(false);
        }
        let alts = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "coercion pattern alternatives",
        )?;
        let alts = expect_null_args(&alts[0], "coercion pattern alternatives")?;
        for alt in alts {
            self.tick()?;
            let alt = expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")?;
            let [row] = expect_null_args(&alt[1], "pattern row")? else {
                continue;
            };
            let columns = sequence(row)?;
            for (col_idx, pattern) in columns.iter().enumerate() {
                if families.get(col_idx).and_then(Option::as_ref).is_none()
                    && syntax_has_coercion_candidate(pattern)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Returns `true` when `syntax` is a `Term.match` whose patterns contain a
    /// dotted pattern (`.c`) matching the leaf of some `@[match_pattern]` tag
    /// in a position whose expected inductive family is not yet known (e.g., a
    /// discriminant bound by an enclosing `let`, `fun`, or outer `match`).
    pub(in crate::source) fn has_unresolved_dot_definition_pattern(
        &mut self,
        syntax: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        if syntax.kind() != Some(&parser_kind(&["Term", "match"])) {
            return Ok(false);
        }
        let tags = crate::match_pattern::read(&self.txn.env)
            .map_err(scope::executable::match_pattern_error)?;
        if tags.is_empty() {
            return Ok(false);
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "pattern matrix",
        )?;
        let discriminants = sequence(&parts[3])?;
        let column_families = self.pattern_column_families(&discriminants)?;
        let alts = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "alternatives",
        )?;
        let alts = expect_null_args(&alts[0], "alternatives")?;
        let mut pending: Vec<(&Syntax, Option<Name>)> = Vec::new();
        for alt in alts {
            if alt.kind() == Some(&parser_kind(&["Term", "matchAlt"]))
                && let Syntax::Node { args, .. } = alt
                && let Some(row_group) = args.get(1)
                && let Ok([group]) = expect_null_args(row_group, "one pattern row")
                && let Ok(cols) = sequence(group)
            {
                for (i, col) in cols.into_iter().enumerate() {
                    pending.push((col, column_families.get(i).and_then(Clone::clone)));
                }
            }
        }
        while let Some((node, family)) = pending.pop() {
            self.tick()?;
            let (head, arguments, _) = application_parts(node)?;
            if family.is_none() && dot_ident_matches_any_tag(head, &tags) {
                return Ok(true);
            }
            if !arguments.is_empty() {
                let field_families = self.pattern_ctor_field_families(head, family.as_ref())?;
                for (i, arg) in arguments.into_iter().enumerate() {
                    pending.push((arg, field_families.get(i).and_then(Clone::clone)));
                }
                continue;
            }
            if let Syntax::Node { kind, args, .. } = node {
                let propagate = kind == &parser_kind(&["Term", "paren"])
                    || kind == &parser_kind(&["Term", "typeAscription"])
                    || kind == &parser_kind(&["Term", "namedPattern"]);
                pending.extend(
                    args.iter()
                        .enumerate()
                        .filter(|&(i, _)| child_is_pattern(kind, i))
                        .map(|(_, arg)| (arg, propagate.then(|| family.clone()).flatten())),
                );
            }
        }
        Ok(false)
    }

    /// Resolve a dotted pattern head (`.c`) against `family` when `family.c` is
    /// NOT a constructor of `family` and IS an admitted `@[match_pattern]`
    /// definition (e.g. `Decidable.isFalse` / `Decidable.isTrue` in Lean v4.36.0).
    fn pattern_dot_constant(
        &self,
        head: &Syntax,
        family: Option<&Name>,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let Some(family) = family else {
            return Ok(None);
        };
        let Syntax::Node { kind, args, .. } = head else {
            return Ok(None);
        };
        if kind != &parser_kind(&["Term", "dotIdent"]) {
            return Ok(None);
        }
        let [dot, Syntax::Ident { val, .. }] = args.as_slice() else {
            return Ok(None);
        };
        if !matches!(dot, Syntax::Atom { val, .. } if val == ".") {
            return Ok(None);
        }
        let Some(ConstantInfo::Induct(induct)) = self.txn.env.find(family) else {
            return Ok(None);
        };
        let written = self.source_scope.user_name(family).append_core(val);
        let direct = family.append_core(val);
        for candidate in [written, direct] {
            if !induct.ctors.contains(&candidate) && tags.contains(&candidate) {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    /// For a constructor pattern head (`C` or `.c`), return the inductive family
    /// name and (when closed) exact expected type of each explicit field in order.
    pub(super) fn pattern_ctor_field_specs(
        &mut self,
        head: &Syntax,
        family: Option<&Name>,
    ) -> Result<Vec<PatternFieldSpec>, NatDefinitionElabError> {
        let ctor_name = match head {
            Syntax::Ident { val, .. } => self
                .resolve_source_name(val)?
                .unwrap_or_else(|| val.clone()),
            Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "dotIdent"]) => {
                let Some(family) = family else {
                    return Ok(Vec::new());
                };
                let [_, Syntax::Ident { val, .. }] = args.as_slice() else {
                    return Ok(Vec::new());
                };
                let written = self.source_scope.user_name(family).append_core(val);
                let Some(ConstantInfo::Induct(induct)) = self.txn.env.find(family) else {
                    return Ok(Vec::new());
                };
                induct
                    .ctors
                    .iter()
                    .find(|c| self.source_scope.user_name(c) == written)
                    .cloned()
                    .unwrap_or(written)
            }
            _ => return Ok(Vec::new()),
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&ctor_name).cloned() else {
            return Ok(Vec::new());
        };
        let mut ty = ctor.base.type_.clone();
        let mut fields = Vec::new();
        let mut index = 0usize;
        while let ExprNode::ForallE {
            binder_info,
            binder_type,
            body,
            ..
        } = ty.node()
        {
            let binder_info = *binder_info;
            let binder_type = binder_type.clone();
            let next = body.clone();
            self.tick()?;
            if index >= ctor.num_params as usize && binder_info == BinderInfo::Default {
                let fam = self.inductive_family_of_type(&binder_type)?;
                let closed_ty = (!binder_type.has_loose_bvars()).then_some(binder_type);
                fields.push((fam, closed_ty));
            }
            index += 1;
            ty = next;
        }
        Ok(fields)
    }

    /// For a constructor pattern head (`C` or `.c`), return the inductive family
    /// name of each explicit field in order so nested dotted `@[match_pattern]`
    /// abbreviations (e.g. `some (.isFalse h)`) resolve their expected family.
    fn pattern_ctor_field_families(
        &mut self,
        head: &Syntax,
        family: Option<&Name>,
    ) -> Result<Vec<Option<Name>>, NatDefinitionElabError> {
        Ok(self
            .pattern_ctor_field_specs(head, family)?
            .into_iter()
            .map(|(fam, _)| fam)
            .collect())
    }

    /// The constant a pattern's head identifier names, for the `@[match_pattern]` check. A
    /// name that resolves to nothing is a pattern variable at the pin (`processId`, vendored
    /// `Lean/Elab/PatternVar.lean:338`), and so is an internal name this elaborator's own
    /// lowerings bind (a returning loop's numbered result binder): never a reference, and
    /// never sent to source resolution, which refuses non-source names outright.
    fn pattern_head_constant(
        &mut self,
        head: &Syntax,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let Syntax::Ident { val, .. } = head else {
            return Ok(None);
        };
        if scope::components(&val.erase_macro_scopes()).is_err() {
            return Ok(None);
        }
        Ok(self.resolve_unambiguous_identifier_name(head)?.0)
    }

    pub(in crate::source) fn has_definition_patterns(
        &mut self,
        syntax: &[Syntax],
    ) -> Result<bool, NatDefinitionElabError> {
        self.has_definition_patterns_with_families(syntax, &[])
    }

    pub(in crate::source) fn has_definition_patterns_with_families(
        &mut self,
        syntax: &[Syntax],
        column_families: &[Option<Name>],
    ) -> Result<bool, NatDefinitionElabError> {
        let tags = crate::match_pattern::read(&self.txn.env)
            .map_err(scope::executable::match_pattern_error)?;
        if tags.is_empty() {
            return Ok(false);
        }
        let mut pending: Vec<(&Syntax, Option<Name>)> = Vec::new();
        for item in syntax {
            if item.kind() == Some(&parser_kind(&["Term", "matchAlt"]))
                && let Syntax::Node { args, .. } = item
                && let Some(row_group) = args.get(1)
                && let Ok([group]) = expect_null_args(row_group, "one pattern row")
                && let Ok(cols) = sequence(group)
                && !column_families.is_empty()
            {
                for (i, col) in cols.into_iter().enumerate() {
                    pending.push((col, column_families.get(i).and_then(Clone::clone)));
                }
            } else {
                pending.push((item, None));
            }
        }
        while let Some((syntax, family)) = pending.pop() {
            self.tick()?;
            let (head, arguments, _) = application_parts(syntax)?;
            if self
                .pattern_head_constant(head)?
                .is_some_and(|name| tags.contains(&name))
                || self
                    .pattern_dot_constant(head, family.as_ref(), &tags)?
                    .is_some()
            {
                return Ok(true);
            }
            if !arguments.is_empty() {
                let field_families = self.pattern_ctor_field_families(head, family.as_ref())?;
                for (i, arg) in arguments.into_iter().enumerate() {
                    pending.push((arg, field_families.get(i).and_then(Clone::clone)));
                }
                continue;
            }
            if let Syntax::Node { kind, args, .. } = syntax {
                if (kind == &parser_kind(&["Term", "flnIntNatCast"])
                    || kind == &parser_kind(&["Term", "flnIntNegNatCast"]))
                    && let [inner] = args.as_slice()
                {
                    pending.push((inner, Some(Name::from_components(["Nat"]))));
                    continue;
                }
                let propagate = kind == &parser_kind(&["Term", "paren"])
                    || kind == &parser_kind(&["Term", "typeAscription"])
                    || kind == &parser_kind(&["Term", "namedPattern"]);
                pending.extend(
                    args.iter()
                        .enumerate()
                        .filter(|&(i, _)| child_is_pattern(kind, i))
                        .map(|(_, arg)| (arg, propagate.then(|| family.clone()).flatten())),
                );
            }
        }
        Ok(false)
    }

    pub(super) fn expand_definition_pattern_row(
        &mut self,
        syntax: &Syntax,
        column_families: &[Option<Name>],
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let tags = crate::match_pattern::read(&self.txn.env)
            .map_err(scope::executable::match_pattern_error)?;
        let try_coercions = self.has_coercion_class("CoeT")?;
        if tags.is_empty() && !try_coercions {
            return Ok(None);
        }
        enum Task {
            Visit(Syntax, bool, Option<Name>),
            Build(SourceInfo, Name, usize),
        }
        let mut copied = self.copy_pattern_syntax(syntax)?;
        let mut pending = Vec::new();
        let mut unpacked = false;
        if !column_families.is_empty()
            && let Syntax::Node {
                info: outer_info,
                kind: outer_kind,
                args: outer_args,
            } = &mut copied
            && *outer_kind == Name::from_components(["null"])
            && outer_args.len() == 1
            && matches!(
                outer_args.first(),
                Some(Syntax::Node { kind, .. }) if *kind == Name::from_components(["null"])
            )
        {
            let outer_info = *outer_info;
            let outer_kind = outer_kind.clone();
            let mut inner = outer_args.pop().expect("len 1");
            if let Syntax::Node {
                info: inner_info,
                kind: inner_kind,
                args: inner_args,
            } = &mut inner
            {
                pending.push(Task::Build(outer_info, outer_kind, 0));
                pending.push(Task::Build(*inner_info, inner_kind.clone(), 0));
                let mut col_idx = 0usize;
                let mut children = Vec::with_capacity(inner_args.len());
                for arg in std::mem::take(inner_args) {
                    if matches!(&arg, Syntax::Atom { val, .. } if val == ",") {
                        children.push(Task::Visit(arg, false, None));
                    } else {
                        let fam = column_families.get(col_idx).and_then(Clone::clone);
                        col_idx += 1;
                        children.push(Task::Visit(arg, true, fam));
                    }
                }
                pending.extend(children.into_iter().rev());
                unpacked = true;
            }
        }
        if !unpacked {
            pending.push(Task::Visit(copied, true, None));
        }
        let mut values = Vec::new();
        let mut changed = false;
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Visit(syntax, false, _) => values.push(syntax),
                Task::Visit(mut syntax, true, family) => {
                    let (head, arguments, explicit) = application_parts(&syntax)?;
                    let resolved = match self.pattern_head_constant(head)? {
                        Some(name) => Some(name),
                        None => self.pattern_dot_constant(head, family.as_ref(), &tags)?,
                    };
                    if let Some(name) = resolved.as_ref()
                        && let Some(definition) = self.pattern_definition_in(name, &tags)?
                    {
                        let expanded = self.expand_definition_pattern(
                            &definition,
                            &arguments,
                            explicit,
                            family.as_ref(),
                            &tags,
                        )?;
                        changed = true;
                        pending.push(Task::Visit(expanded, true, family));
                        continue;
                    }
                    if family.as_ref() == Some(&Name::from_components(["Int"]))
                        && literals::is_int_literal_pattern(&syntax)?
                    {
                        self.check_int_pattern_constructors()?;
                        let int_ty = Expr::const_(Name::from_components(["Int"]), Vec::new());
                        let expanded = self.expand_int_literal_pattern(&syntax, &int_ty)?;
                        changed = true;
                        values.push(expanded);
                        continue;
                    }
                    if try_coercions
                        && let Some(target_family) = family.as_ref()
                        && let Some(ConstantInfo::Induct(induct)) =
                            self.txn.env.find(target_family).cloned()
                        && induct.num_params == 0
                        && induct.num_indices == 0
                        && induct.base.level_params.is_empty()
                    {
                        let target_ty = Expr::const_(target_family.clone(), Vec::new());
                        let expanded = if syntax.kind()
                            == Some(&parser_kind(&["Term", "typeAscription"]))
                        {
                            self.expand_coercion_pattern(&syntax, &target_ty, target_family, &tags)?
                        } else if syntax.kind() == Some(&Name::from_components(["term-_"])) {
                            self.expand_neg_coercion_pattern(
                                &syntax,
                                &target_ty,
                                target_family,
                                &tags,
                            )?
                        } else if let Some(name) = resolved.as_ref()
                            && let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(name).cloned()
                            && ctor.induct != *target_family
                            && let Some(ConstantInfo::Induct(src_induct)) =
                                self.txn.env.find(&ctor.induct)
                            && src_induct.num_params == 0
                            && src_induct.num_indices == 0
                            && src_induct.base.level_params.is_empty()
                        {
                            let source_ty = Expr::const_(ctor.induct, Vec::new());
                            self.expand_coercion_pattern_of_type(
                                &syntax,
                                &source_ty,
                                &target_ty,
                                target_family,
                                &tags,
                            )?
                        } else {
                            None
                        };
                        if let Some(expanded) = expanded {
                            changed = true;
                            pending.push(Task::Visit(expanded, true, Some(target_family.clone())));
                            continue;
                        }
                    }
                    let child_families = if !arguments.is_empty()
                        && !arguments
                            .iter()
                            .any(|arg| arg.kind() == Some(&parser_kind(&["Term", "namedArgument"])))
                    {
                        self.pattern_ctor_field_families(head, family.as_ref())?
                    } else {
                        Vec::new()
                    };
                    if let Syntax::Node { info, kind, args } = &mut syntax {
                        let (info, kind, args) = (*info, kind.clone(), std::mem::take(args));
                        if kind == parser_kind(&["Term", "app"])
                            && args.len() == 2
                            && !child_families.is_empty()
                            && let [head_node, args_node] = args.as_slice()
                            && let Syntax::Node {
                                info: ainfo,
                                kind: akind,
                                args: aargs,
                            } = args_node
                            && akind == &Name::from_components(["null"])
                        {
                            let head_owned = head_node.clone();
                            let ainfo = *ainfo;
                            let akind = akind.clone();
                            let aargs = aargs.clone();
                            pending.push(Task::Build(info, kind, values.len()));
                            pending.push(Task::Build(ainfo, akind, values.len() + 1));
                            let mut arg_tasks = Vec::with_capacity(aargs.len());
                            for (i, arg) in aargs.into_iter().enumerate() {
                                let fam = child_families.get(i).and_then(Clone::clone);
                                arg_tasks.push(Task::Visit(arg, true, fam));
                            }
                            pending.extend(arg_tasks.into_iter().rev());
                            pending.push(Task::Visit(head_owned, false, None));
                            continue;
                        }
                        let int_nat_cast_kind = parser_kind(&["Term", "flnIntNatCast"]);
                        let int_neg_nat_cast_kind = parser_kind(&["Term", "flnIntNegNatCast"]);
                        let propagate = kind == parser_kind(&["Term", "paren"])
                            || kind == parser_kind(&["Term", "typeAscription"])
                            || kind == parser_kind(&["Term", "namedPattern"]);
                        pending.push(Task::Build(info, kind.clone(), values.len()));
                        pending.extend(args.into_iter().enumerate().rev().map(|(i, arg)| {
                            let visit = child_is_pattern(&kind, i);
                            let fam = if visit
                                && (kind == int_nat_cast_kind || kind == int_neg_nat_cast_kind)
                            {
                                Some(Name::from_components(["Nat"]))
                            } else if visit && propagate {
                                family.clone()
                            } else {
                                None
                            };
                            Task::Visit(arg, visit, fam)
                        }));
                    } else {
                        values.push(syntax);
                    }
                }
                Task::Build(info, kind, start) => {
                    let args = values.split_off(start);
                    values.push(Syntax::Node { info, kind, args });
                }
            }
        }
        let value = values.pop().ok_or_else(invalid)?;
        Ok(changed.then_some(value))
    }

    fn definition_pattern_whnf(
        &mut self,
        expression: &Expr,
        tags: &BTreeSet<Name>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut expression = expression.clone();
        loop {
            self.tick()?;
            // Reduction is speculative and cannot assign caller metavariables.
            // Synthetic arguments are neutral, just as in pattern_typing.
            let mut trial = self.clone();
            let reduced =
                trial.whnf_with_transparency(&expression, UnificationTransparency::Default, false);
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            expression = reduced?;
            let (head, arguments) = operators::spine(&expression);
            let ExprNode::Const { name, levels } = head.node() else {
                return Ok(expression);
            };
            let Some(definition) = self.pattern_definition_in(name, tags)? else {
                return Ok(expression);
            };
            if levels.len() != definition.base.level_params.len() {
                return Err(invalid());
            }
            let mut value =
                self.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
            for argument in arguments {
                self.tick()?;
                value = Expr::app(value, argument.clone());
            }
            if value == expression {
                return Err(unsupported(
                    "a tagged definition does not expose a constructor pattern",
                ));
            }
            expression = value;
        }
    }

    fn expand_definition_pattern(
        &mut self,
        definition: &DefinitionVal,
        arguments: &[&Syntax],
        explicit: bool,
        family: Option<&Name>,
        tags: &BTreeSet<Name>,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let arguments =
            arguments::normalize_telescope(self, arguments, &definition.base.type_, explicit)?;
        let has_inst_implicit = {
            let mut cursor = &definition.base.type_;
            let mut found = false;
            for _ in 0..arguments.len() {
                let ExprNode::ForallE {
                    binder_info, body, ..
                } = cursor.node()
                else {
                    break;
                };
                if *binder_info == BinderInfo::InstImplicit {
                    found = true;
                    break;
                }
                cursor = body;
            }
            found
        };
        if has_inst_implicit
            && let Some(target_family) = family
            && let Some(ConstantInfo::Induct(induct)) = self.txn.env.find(target_family).cloned()
            && induct.num_params == 0
            && induct.num_indices == 0
            && induct.base.level_params.is_empty()
            && let Some(rebuilt) = self.expand_polymorphic_definition_pattern(
                definition,
                &arguments,
                target_family,
                tags,
            )?
        {
            return Ok(rebuilt);
        }
        let mut symbols = HashMap::new();
        let mut type_ = definition.base.type_.clone();
        let mut value = definition.value.clone();
        for argument in arguments {
            self.tick()?;
            let ExprNode::ForallE {
                binder_info,
                binder_type,
                body,
                ..
            } = type_.node()
            else {
                return Err(invalid());
            };
            let accessible = *binder_info == BinderInfo::Default;
            // A closed Nat argument may drive a recursor (Nat.add n 1). Only
            // the admitted binder type permits literal evaluation; other
            // overloaded numerals remain source patterns with their types.
            let natural = argument.and_then(|syntax| {
                if syntax.kind() != Some(&Name::from_components(["num"])) {
                    return None;
                }
                let Syntax::Node { args, .. } = syntax else {
                    return None;
                };
                let [Syntax::Atom { val, .. }] = args.as_slice() else {
                    return None;
                };
                decode_natural(val).ok()
            });
            let natural = if natural.is_some()
                && self.definition_pattern_whnf(binder_type, tags)? == nat_const()
            {
                natural
            } else {
                None
            };
            let expression = if let Some(natural) = natural {
                Expr::lit(natural)
            } else {
                let id = FVarId(self.fresh_name()?);
                symbols.insert(
                    id.clone(),
                    Symbol {
                        source: argument
                            .map(|syntax| self.copy_pattern_syntax(syntax))
                            .transpose()?,
                        accessible,
                        used: false,
                    },
                );
                Expr::fvar(id)
            };
            type_ = self.substitute(&body.clone(), &expression)?;
            value = Expr::app(value, expression);
        }
        self.rebuild_constructor_pattern(value, &mut symbols, tags)
    }

    /// Expand a typeclass-polymorphic `@[match_pattern]` definition (e.g.
    /// `Nat.cast m` against `Int`) by unifying its result type with the target
    /// inductive family and synthesizing its `[...]` instance arguments before
    /// reducing to a constructor pattern tree.
    fn expand_polymorphic_definition_pattern(
        &mut self,
        definition: &DefinitionVal,
        arguments: &[Option<&Syntax>],
        target_family: &Name,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let target_ty = Expr::const_(target_family.clone(), Vec::new());
        let mut symbols = HashMap::new();
        let mut trial = self.clone();
        let resolved = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let mut levels = Vec::with_capacity(definition.base.level_params.len());
            for _ in &definition.base.level_params {
                levels.push(trial.level()?);
            }
            let mut type_ = trial.instantiate_params(
                &definition.base.type_,
                &definition.base.level_params,
                &levels,
            )?;
            let mut value = trial.instantiate_params(
                &definition.value,
                &definition.base.level_params,
                &levels,
            )?;
            for argument in arguments {
                trial.tick()?;
                let ExprNode::ForallE {
                    binder_info,
                    binder_type,
                    body,
                    ..
                } = type_.node()
                else {
                    return Ok(None);
                };
                let (binder_info, binder_type, body) =
                    (*binder_info, binder_type.clone(), body.clone());
                let expression = if argument.is_none() && binder_info == BinderInfo::InstImplicit {
                    trial.instance_hole(binder_type)?
                } else if argument.is_none() && binder_info != BinderInfo::Default {
                    trial.hole(binder_type)?
                } else {
                    let natural = argument.and_then(|syntax| {
                        if syntax.kind() != Some(&Name::from_components(["num"])) {
                            return None;
                        }
                        let Syntax::Node { args, .. } = syntax else {
                            return None;
                        };
                        let [Syntax::Atom { val, .. }] = args.as_slice() else {
                            return None;
                        };
                        decode_natural(val).ok()
                    });
                    let natural = if natural.is_some()
                        && trial.definition_pattern_whnf(&binder_type, tags)? == nat_const()
                    {
                        natural
                    } else {
                        None
                    };
                    if let Some(natural) = natural {
                        Expr::lit(natural)
                    } else {
                        let id = FVarId(trial.fresh_name()?);
                        trial.txn.lctx.add_param(
                            id.clone(),
                            Name::from_components(["_fln_def_pat"]),
                            binder_type,
                            binder_info,
                        );
                        symbols.insert(
                            id.clone(),
                            Symbol {
                                source: argument
                                    .map(|syntax| trial.copy_pattern_syntax(syntax))
                                    .transpose()?,
                                accessible: binder_info == BinderInfo::Default,
                                used: false,
                            },
                        );
                        Expr::fvar(id)
                    }
                };
                type_ = trial.substitute(&body, &expression)?;
                value = Expr::app(value, expression);
            }
            trial.constrain_type(&type_, &target_ty)?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            let value = trial.instantiate(&value)?;
            if value.has_expr_mvar() || value.has_level_mvar() {
                return Ok(None);
            }
            Ok(Some(value))
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        let value = match resolved {
            Ok(Some(value)) => value,
            Ok(None) => return Ok(None),
            Err(problem) if tactics::backtrack::recoverable(&problem) => return Ok(None),
            Err(problem) => return Err(problem),
        };
        let rebuilt = self.rebuild_constructor_pattern(value, &mut symbols, tags)?;
        let rebuilt = if definition.base.name == Name::from_components(["Nat", "cast"])
            && target_family == &Name::from_components(["Int"])
            && self
                .txn
                .env
                .find(&Name::from_components(["instNatCastInt"]))
                .is_some()
        {
            wrap_int_nat_cast_pattern(rebuilt)
        } else {
            rebuilt
        };
        Ok(Some(rebuilt))
    }

    /// Expand a type-ascribed pattern `(p : S)` against an expected target type
    /// `target_ty` (with inductive family `target_family`) when `S` differs from
    /// `target_family` and a registered `CoeT` coercion `S → target_ty` reduces
    /// to a constructor pattern tree (e.g. `(n : Nat)` on `Int` via
    /// `NatCast.natCast` → `Int.ofNat (n : Nat)`).
    pub(in crate::source) fn expand_coercion_pattern(
        &mut self,
        syntax: &Syntax,
        target_ty: &Expr,
        target_family: &Name,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let Some((_, Some(ty_stx))) = named::typed_pattern_parts(syntax)? else {
            return Ok(None);
        };
        if !self.has_coercion_class("CoeT")? {
            return Ok(None);
        }
        let Some(ascribed_ty) = self.pattern_column_trial(|trial| trial.type_term(ty_stx))? else {
            return Ok(None);
        };
        self.expand_coercion_pattern_of_type(syntax, &ascribed_ty, target_ty, target_family, tags)
    }

    pub(in crate::source) fn expand_coercion_pattern_of_type(
        &mut self,
        syntax: &Syntax,
        source_ty: &Expr,
        target_ty: &Expr,
        target_family: &Name,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        if self.inductive_family_of_type(source_ty)? == Some(target_family.clone()) {
            return Ok(None);
        }
        let id = FVarId(self.fresh_name()?);
        let coerced = self.pattern_column_trial(|trial| {
            trial.txn.lctx.add_param(
                id.clone(),
                Name::from_components(["_fln_coe_pat"]),
                source_ty.clone(),
                BinderInfo::Default,
            );
            let var = Expr::fvar(id.clone());
            let typed = trial.coerce_expected(
                Typed {
                    value: var,
                    type_: source_ty.clone(),
                },
                target_ty,
            )?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            trial.instantiate(&typed.value)
        })?;
        let Some(value) = coerced else {
            return Ok(None);
        };
        if matches!(value.node(), ExprNode::FVar { id: same } if *same == id)
            || value.has_expr_mvar()
            || value.has_level_mvar()
        {
            return Ok(None);
        }
        let wrap_int_nat_cast = target_family == &Name::from_components(["Int"])
            && is_nat_cast_to_int(&value)
            && self
                .txn
                .env
                .find(&Name::from_components(["instNatCastInt"]))
                .is_some();
        let mut symbols = HashMap::new();
        symbols.insert(
            id.clone(),
            Symbol {
                source: Some(self.copy_pattern_syntax(syntax)?),
                accessible: true,
                used: false,
            },
        );
        match self.rebuild_constructor_pattern(value, &mut symbols, tags) {
            Ok(rebuilt) if symbols.get(&id).is_some_and(|s| s.used) => {
                Ok(Some(if wrap_int_nat_cast {
                    wrap_int_nat_cast_pattern(rebuilt)
                } else {
                    rebuilt
                }))
            }
            Ok(_) => Ok(None),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                matching::MatchError::UnsupportedDefinitionPattern(_)
                | matching::MatchError::InaccessiblePatternVariable,
            ))) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Expand a negated coerced `Nat` successor pattern (e.g. `-(n + 1 : Nat)`
    /// or `-(Nat.succ n)` on `Int`) when `CoeT` followed by `Neg.neg` reduces
    /// to a constructor pattern tree (such as `Int.negSucc n`).
    pub(in crate::source) fn expand_neg_coercion_pattern(
        &mut self,
        syntax: &Syntax,
        target_ty: &Expr,
        target_family: &Name,
        tags: &BTreeSet<Name>,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        if syntax.kind() != Some(&Name::from_components(["term-_"])) {
            return Ok(None);
        }
        let Syntax::Node { args, .. } = syntax else {
            return Ok(None);
        };
        let [Syntax::Atom { val, .. }, operand] = args.as_slice() else {
            return Ok(None);
        };
        if val != "-" {
            return Ok(None);
        }
        let mut operand = operand;
        while let Some(inner) = parenthesized_inner(operand)? {
            operand = inner;
        }
        let nat_name = Name::from_components(["Nat"]);
        let nat_succ_name = Name::from_components(["Nat", "succ"]);
        let offset_succ_kind = parser_kind(&["Term", "flnOffsetSucc"]);
        let (source_ty, mut body) = if let Some((inner, Some(ty_stx))) =
            named::typed_pattern_parts(operand)?
        {
            let Some(ascribed_ty) = self.pattern_column_trial(|trial| trial.type_term(ty_stx))?
            else {
                return Ok(None);
            };
            if self.inductive_family_of_type(&ascribed_ty)? != Some(nat_name.clone()) {
                return Ok(None);
            }
            (ascribed_ty, inner)
        } else {
            (Expr::const_(nat_name.clone(), Vec::new()), operand)
        };
        if self.inductive_family_of_type(&source_ty)? == Some(target_family.clone()) {
            return Ok(None);
        }
        let mut succ_count = 0usize;
        let mut used_offset_succ = false;
        loop {
            self.tick()?;
            while let Some(inner) = parenthesized_inner(body)? {
                body = inner;
            }
            if body.kind() == Some(&offset_succ_kind)
                && let Syntax::Node { args, .. } = body
                && let [inner] = args.as_slice()
            {
                succ_count += 1;
                used_offset_succ = true;
                body = inner;
                continue;
            }
            let (head, arguments, _) = application_parts(body)?;
            if arguments.len() == 1
                && self.pattern_head_constant(head)? == Some(nat_succ_name.clone())
            {
                succ_count += 1;
                body = arguments[0];
                continue;
            }
            break;
        }
        if succ_count == 0
            || !self.has_coercion_class("CoeT")?
            || !self
                .txn
                .env
                .contains(&Name::from_components(["Neg", "neg"]))
        {
            return Ok(None);
        }
        let id = FVarId(self.fresh_name()?);
        let negated = self.pattern_column_trial(|trial| {
            let Some(sort) = trial.known_type(target_ty)? else {
                return Err(invalid());
            };
            let sort = trial.whnf(&sort)?;
            let ExprNode::Sort { level } = sort.node() else {
                return Err(invalid());
            };
            let fln_core::level::LevelView::Succ(target_u) = level.view() else {
                return Err(invalid());
            };
            let target_u = target_u.clone();
            trial.txn.lctx.add_param(
                id.clone(),
                Name::from_components(["_fln_coe_pat"]),
                source_ty.clone(),
                BinderInfo::Default,
            );
            let mut nat_expr = Expr::fvar(id.clone());
            let succ_const = Expr::const_(nat_succ_name.clone(), Vec::new());
            for _ in 0..succ_count {
                trial.tick()?;
                nat_expr = Expr::app(succ_const.clone(), nat_expr);
            }
            let coerced = trial.coerce_expected(
                Typed {
                    value: nat_expr,
                    type_: source_ty.clone(),
                },
                target_ty,
            )?;
            let neg_class = Expr::app(
                Expr::const_(Name::from_components(["Neg"]), vec![target_u.clone()]),
                target_ty.clone(),
            );
            let neg_inst = trial.instance_hole(neg_class)?;
            let neg_expr = Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(Name::from_components(["Neg", "neg"]), vec![target_u]),
                        target_ty.clone(),
                    ),
                    neg_inst,
                ),
                coerced.value,
            );
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            trial.instantiate(&neg_expr)
        })?;
        let Some(value) = negated else {
            return Ok(None);
        };
        if value.has_expr_mvar() || value.has_level_mvar() {
            return Ok(None);
        }
        let mut symbols = HashMap::new();
        symbols.insert(
            id.clone(),
            Symbol {
                source: Some(self.copy_pattern_syntax(body)?),
                accessible: true,
                used: false,
            },
        );
        let wrap_neg_nat_cast =
            target_family == &Name::from_components(["Int"]) && succ_count == 1 && used_offset_succ;
        match self.rebuild_constructor_pattern(value, &mut symbols, tags) {
            Ok(rebuilt) if symbols.get(&id).is_some_and(|s| s.used) => {
                Ok(Some(if wrap_neg_nat_cast {
                    wrap_int_neg_nat_cast_pattern(rebuilt)
                } else {
                    rebuilt
                }))
            }
            Ok(_) => Ok(None),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                matching::MatchError::UnsupportedDefinitionPattern(_)
                | matching::MatchError::InaccessiblePatternVariable,
            ))) => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn rebuild_constructor_pattern(
        &mut self,
        value: Expr,
        symbols: &mut HashMap<FVarId, Symbol>,
        tags: &BTreeSet<Name>,
    ) -> Result<Syntax, NatDefinitionElabError> {
        enum Task {
            Visit(Expr, bool),
            Constructor(Name, Vec<Option<Name>>, usize),
        }
        let mut pending = vec![Task::Visit(value, false)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Constructor(name, labels, start) => {
                    let fields = values
                        .split_off(start)
                        .into_iter()
                        .zip(labels)
                        .map(|(value, label)| arguments::argument(&label, value))
                        .collect::<Vec<_>>();
                    let head = identifier(Name::from_components(["_root_"]).append_core(&name));
                    values.push(if fields.is_empty() {
                        head
                    } else {
                        Syntax::node(parser_kind(&["Term", "app"]), vec![head, null(fields)])
                    });
                }
                Task::Visit(value, inferred) => {
                    let value = self.definition_pattern_whnf(&value, tags)?;
                    if let ExprNode::FVar { id } = value.node() {
                        let symbol = symbols.get_mut(id).ok_or_else(|| {
                            unsupported("a definition pattern contains an unrelated free variable")
                        })?;
                        if symbol.used {
                            return Err(unsupported(
                                "repeated symbolic definition-pattern arguments require a shared field constraint",
                            ));
                        }
                        symbol.used = true;
                        if !symbol.accessible {
                            if inferred {
                                if symbol.source.as_ref().is_some_and(|syntax| !hole(syntax)) {
                                    return Err(unsupported(
                                        "a supplied implicit definition-pattern value must retain its index constraint",
                                    ));
                                }
                                // Constructor indices determine this field
                                // (e.g. Eq.refl's value in Prelude.rfl). Keep an
                                // inference hole, never a new source binding.
                                values.push(wildcard());
                                continue;
                            }
                            return Err(unsupported(
                                "an inferred implicit argument remains in an accessible pattern field",
                            ));
                        }
                        values.push(match &symbol.source {
                            Some(source) => self.copy_pattern_syntax(source)?,
                            None => wildcard(),
                        });
                        continue;
                    }
                    if let ExprNode::Lit {
                        literal: Literal::Nat(natural),
                    } = value.node()
                    {
                        values.push(self.finite_literal_syntax(natural)?);
                        continue;
                    }
                    if let ExprNode::Lit {
                        literal: Literal::Str(text),
                    } = value.node()
                    {
                        let mut spelling = String::from("\"");
                        for character in text.chars() {
                            self.tick()?;
                            match character {
                                '\\' => spelling.push_str("\\\\"),
                                '"' => spelling.push_str("\\\""),
                                '\n' => spelling.push_str("\\n"),
                                '\r' => spelling.push_str("\\r"),
                                '\t' => spelling.push_str("\\t"),
                                c if c.is_control() => {
                                    use std::fmt::Write;
                                    write!(&mut spelling, "\\u{:04x}", u32::from(c))
                                        .expect("String write");
                                }
                                c => spelling.push(c),
                            }
                        }
                        spelling.push('"');
                        values.push(Syntax::node(
                            Name::from_components(["str"]),
                            vec![atom(&spelling)],
                        ));
                        continue;
                    }
                    let (head, arguments) = operators::spine(&value);
                    let ExprNode::Const { name, .. } = head.node() else {
                        return Err(unsupported(
                            "a tagged definition does not reduce to a constructor or literal pattern",
                        ));
                    };
                    let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(name).cloned()
                    else {
                        return Err(unsupported(
                            "a tagged definition is stuck before exposing a constructor pattern",
                        ));
                    };
                    if arguments.len()
                        != constructor.num_params as usize + constructor.num_fields as usize
                    {
                        return Err(invalid());
                    }
                    let determined =
                        self.definition_pattern_indices(&constructor.base.type_, arguments.len())?;
                    let mut type_ = constructor.base.type_.clone();
                    let mut labels = Vec::new();
                    let mut fields = Vec::new();
                    for (index, argument) in arguments.into_iter().enumerate() {
                        self.tick()?;
                        let ExprNode::ForallE {
                            binder_name,
                            binder_info,
                            body,
                            ..
                        } = type_.node()
                        else {
                            return Err(invalid());
                        };
                        if index < constructor.num_params as usize {
                            if *binder_info == BinderInfo::Default {
                                let id = FVarId(self.fresh_name()?);
                                symbols.insert(
                                    id.clone(),
                                    Symbol {
                                        source: None,
                                        accessible: true,
                                        used: false,
                                    },
                                );
                                labels.push(None);
                                fields.push((Expr::fvar(id), false));
                            }
                        } else {
                            labels.push(
                                (*binder_info != BinderInfo::Default).then(|| binder_name.clone()),
                            );
                            fields.push((argument.clone(), inferred || determined[index]));
                        }
                        type_ = body.clone();
                    }
                    pending.push(Task::Constructor(name.clone(), labels, values.len()));
                    pending.extend(
                        fields
                            .into_iter()
                            .rev()
                            .map(|(value, inferred)| Task::Visit(value, inferred)),
                    );
                }
            }
        }
        for symbol in symbols
            .values()
            .filter(|symbol| symbol.accessible && !symbol.used)
        {
            let Some(source) = symbol.source.as_ref().filter(|source| !hole(source)) else {
                continue;
            };
            // Discarding a constant or wildcard loses no source binding. Its
            // original parameter type is still replayed. A discarded variable
            // is forbidden even when the branch never references it.
            if self.has_definition_patterns(std::slice::from_ref(source))? {
                return Err(unsupported(
                    "an erased nested definition pattern requires original binder collection",
                ));
            }
            let mut arena = vec![Pattern::Bind(None)];
            self.matrix_pattern(source, &mut arena)?;
            if arena
                .iter()
                .any(|pattern| matches!(pattern, Pattern::Bind(Some(_)) | Pattern::Named { .. }))
            {
                return Err(failure(SourceInferenceError::Match(
                    matching::MatchError::InaccessiblePatternVariable,
                )));
            }
        }
        values.pop().ok_or_else(invalid)
    }
}

fn is_nat_cast_to_int(expr: &Expr) -> bool {
    let (head, args) = operators::spine(expr);
    matches!(
        head.node(),
        ExprNode::Const { name, .. } if *name == Name::from_components(["Nat", "cast"])
    ) && args.len() == 3
        && matches!(
            args[0].node(),
            ExprNode::Const { name, .. } if *name == Name::from_components(["Int"])
        )
        && matches!(
            args[1].node(),
            ExprNode::Const { name, .. } if *name == Name::from_components(["instNatCastInt"])
        )
}

fn wrap_int_nat_cast_pattern(rebuilt: Syntax) -> Syntax {
    if let Syntax::Node { kind, args, .. } = &rebuilt
        && *kind == parser_kind(&["Term", "app"])
        && let [
            Syntax::Ident { val, .. },
            Syntax::Node {
                kind: args_kind,
                args: app_args,
                ..
            },
        ] = args.as_slice()
        && *val == Name::from_components(["_root_", "Int", "ofNat"])
        && *args_kind == Name::from_components(["null"])
        && let [arg] = app_args.as_slice()
        && arg.kind() != Some(&parser_kind(&["Term", "namedArgument"]))
    {
        return Syntax::node(parser_kind(&["Term", "flnIntNatCast"]), vec![arg.clone()]);
    }
    rebuilt
}

fn wrap_int_neg_nat_cast_pattern(rebuilt: Syntax) -> Syntax {
    if let Syntax::Node { kind, args, .. } = &rebuilt
        && *kind == parser_kind(&["Term", "app"])
        && let [
            Syntax::Ident { val, .. },
            Syntax::Node {
                kind: args_kind,
                args: app_args,
                ..
            },
        ] = args.as_slice()
        && *val == Name::from_components(["_root_", "Int", "negSucc"])
        && *args_kind == Name::from_components(["null"])
        && let [arg] = app_args.as_slice()
        && arg.kind() != Some(&parser_kind(&["Term", "namedArgument"]))
    {
        return Syntax::node(
            parser_kind(&["Term", "flnIntNegNatCast"]),
            vec![arg.clone()],
        );
    }
    rebuilt
}

fn syntax_has_coercion_candidate(syntax: &Syntax) -> bool {
    let ascription = parser_kind(&["Term", "typeAscription"]);
    let neg = Name::from_components(["term-_"]);
    let mut stack = vec![syntax];
    while let Some(node) = stack.pop() {
        if node.kind() == Some(&ascription) || node.kind() == Some(&neg) {
            return true;
        }
        if let Syntax::Node { args, .. } = node {
            stack.extend(args);
        }
    }
    false
}

impl Context {
    /// Fields occurring in the constructor's result are determined by its
    /// indices. Only these may retain an inferred implicit alias argument.
    /// The original-pattern replay still has to solve the actual type equation.
    fn definition_pattern_indices(
        &mut self,
        type_: &Expr,
        count: usize,
    ) -> Result<Vec<bool>, NatDefinitionElabError> {
        let mut result = type_;
        for _ in 0..count {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Err(invalid());
            };
            result = body;
        }
        let mut determined = vec![false; count];
        let mut pending = vec![(result, 0usize)];
        while let Some((expr, depth)) = pending.pop() {
            self.tick()?;
            match expr.node() {
                ExprNode::BVar { idx } => {
                    if let Some(index) = (*idx as usize).checked_sub(depth)
                        && index < count
                    {
                        determined[count - index - 1] = true;
                    }
                }
                ExprNode::App { f, a } => pending.extend([(f, depth), (a, depth)]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push((binder_type, depth));
                    pending.push((
                        body,
                        depth
                            .checked_add(1)
                            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?,
                    ));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.extend([(type_, depth), (value, depth)]);
                    pending.push((
                        body,
                        depth
                            .checked_add(1)
                            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?,
                    ));
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push((expr, depth))
                }
                _ => {}
            }
        }
        Ok(determined)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_discriminant_lookup_stop_is_not_an_unknown_family() {
        let column = Syntax::node(
            parser_kind(&["Term", "matchDiscr"]),
            vec![null(vec![]), identifier(Name::from_components(["missing"]))],
        );
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let mut fresh = Context::new(&Environment::new(), budget);
        assert_eq!(fresh.pattern_column_families(&[&column]).unwrap(), [None]);

        // The column visit fits. The namespace lookup itself runs out of work.
        let mut limited = Context::new(&Environment::new(), budget);
        limited.txn.budget.max_heartbeats = 1;
        assert!(matches!(
            limited.pattern_column_families(&[&column]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(limited.txn.budget.heartbeats_consumed, 2);
    }
}
