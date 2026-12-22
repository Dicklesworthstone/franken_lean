//! The pin's other default-on warnings that need no elaboration state beyond a command's
//! syntax and its admitted declaration: `linter.deprecated`'s note on `structure … :=`,
//! `class … :=` and `inductive … :=` (`Lean/Elab/Structure.lean:341`,
//! `Lean/Elab/Inductive.lean:88`), `linter.defProp` (`Lean/Linter/DefProp.lean`), and the two
//! reducibility warnings a declaration's elaboration logs for an `instance` attribute and a
//! class-typed `def` (`Lean/Meta/Instances.lean:281-289`, `Lean/Elab/MutualDef.lean:1246-1256`).
//! The opt-in missing-documentation linter reads the same source syntax and lexical scopes.
//! The unused-variables linter has its own module.
use crate::unused_variables::{linter_value, parser_kind};
use fln_core::expr::{Expr, ExprNode};
use fln_core::level::{Level, LevelView};
use fln_core::name::{LeafView, Name};
use fln_core::options::KVMap;
use fln_elab::reducibility::Reducibility;
use fln_env::constants::ConstantInfo;
use fln_env::environment::Environment;
use fln_syntax::source::SourceInfo;
use fln_syntax::tree::Syntax;
use std::collections::BTreeSet;

mod hint;
pub(crate) mod unused_simp_args;

/// One warning: its byte offset in the command and its text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Lint {
    pub at: usize,
    pub message: String,
}

fn args(syntax: &Syntax) -> &[Syntax] {
    match syntax {
        Syntax::Node { args, .. } => args,
        _ => &[],
    }
}

fn original_pos(syntax: &Syntax) -> Option<usize> {
    match syntax.info() {
        SourceInfo::Original { pos, .. } => Some(pos.0),
        _ => None,
    }
}

fn is_kind(syntax: &Syntax, kind: &[&str]) -> bool {
    syntax.kind() == Some(&parser_kind(kind))
}

fn syntax_at<'a>(syntax: &'a Syntax, path: &[usize]) -> Option<&'a Syntax> {
    path.iter()
        .try_fold(syntax, |syntax, index| args(syntax).get(*index))
}

/// Unlike the default-on linters, missing documentation is disabled unless an explicit
/// option (or `linter.all`) enables it. Explicit settings override the aggregate setting.
pub(crate) fn missing_docs_enabled(options: &KVMap) -> bool {
    options.get_bool(
        &Name::from_components(["linter", "missingDocs"]),
        options.get_bool(&Name::from_components(["linter", "all"]), false),
    )
}

/// `None` is a nonempty comment; `Some(false)` is absent, `Some(true)` is empty.
/// The plain comment atom includes its closing `-/`. Verso's parsed document is already
/// nonempty syntax, exactly the distinction made by `MissingDocs.isEmptyDocString`.
fn doc_status(slot: Option<&Syntax>) -> Option<bool> {
    let Some(comment) = slot.and_then(|slot| args(slot).first()) else {
        return Some(false);
    };
    let body = args(comment).get(1)?;
    let text = match body {
        Syntax::Atom { val, .. } => val.strip_suffix("-/").unwrap_or(val),
        _ if is_kind(body, &["Command", "commentBody"]) => {
            let Syntax::Atom { val, .. } = args(body).first()? else {
                return None;
            };
            val.as_str()
        }
        _ if is_kind(body, &["Command", "versoCommentBody"]) => {
            let Syntax::Atom { val, .. } = args(body).first()? else {
                return None;
            };
            val.as_str()
        }
        _ => return None,
    };
    text.trim_ascii().is_empty().then_some(true)
}

fn inherited_docs(attrs: Option<&Syntax>, tactic_alt: bool) -> bool {
    attrs
        .and_then(|attrs| syntax_at(attrs, &[0, 1]))
        .map_or(&[][..], args)
        .iter()
        .step_by(2)
        .filter_map(|attribute| args(attribute).get(1))
        .any(|attribute| {
            (tactic_alt && is_kind(attribute, &["Attr", "tactic_alt"]))
                || (is_kind(attribute, &["Attr", "simple"])
                    && matches!(args(attribute).first(), Some(Syntax::Ident { val, .. })
                        if val.erase_macro_scopes() == Name::from_components(["inherit_doc"])))
        })
}

fn modifiers_doc_status(
    modifiers: &Syntax,
    scope: &fln_elab::source::scope::SourceScope,
) -> Option<bool> {
    let visibility = syntax_at(modifiers, &[2, 0]);
    let public = if scope.private_module.is_some() && !scope.public_declarations {
        visibility.is_some_and(|syntax| is_kind(syntax, &["Command", "public"]))
    } else {
        !visibility.is_some_and(|syntax| is_kind(syntax, &["Command", "private"]))
    };
    if !public || inherited_docs(args(modifiers).get(1), false) {
        return None;
    }
    doc_status(args(modifiers).first())
}

fn documentation_name(syntax: &Syntax) -> String {
    match syntax {
        Syntax::Ident { val, .. } if !val.is_anonymous() => crate::pretty::message_name(val),
        _ => Name::anonymous().to_display_string(),
    }
}

fn documentation_warning(
    output: &mut Vec<Lint>,
    syntax: &Syntax,
    empty: bool,
    description: String,
) {
    if let Some(at) = first_position(syntax) {
        let status = if empty { "empty" } else { "missing" };
        output.push(Lint {
            at,
            message: format!(
                "{status} doc string for {description}\n\nNote: This linter can be disabled with \
                 `set_option linter.missingDocs false`"
            ),
        });
    }
}

/// The handlers of the pin's `Lean/Linter/MissingDocs.lean`. A command's `in` wrappers and
/// mutual members are visited by the executor under their own lexical scopes.
pub(crate) fn has_missing_docs_handler(syntax: &Syntax) -> bool {
    [
        "declaration",
        "initialize",
        "notation",
        "mixfix",
        "syntax",
        "syntaxAbbrev",
        "syntaxCat",
        "macro",
        "elab",
        "classAbbrev",
        "registerSimpAttr",
    ]
    .iter()
    .any(|kind| is_kind(syntax, &["Command", kind]))
        || is_kind(syntax, &["Tactic", "declareSimpLikeTactic"])
        || is_kind(syntax, &["Option", "registerBuiltinOption"])
        || is_kind(syntax, &["Option", "registerOption"])
}

/// Missing-documentation warnings need the authored structure metadata only for fields
/// that redeclare inherited fields. Cache that validated journal once for the source batch.
pub(crate) struct MissingDocs<'a> {
    environment: &'a fln_env::environment::Environment,
    structures: Option<fln_elab::records::imported::ImportedStructures>,
}

impl<'a> MissingDocs<'a> {
    pub(crate) fn new(environment: &'a fln_env::environment::Environment) -> Self {
        Self {
            environment,
            structures: None,
        }
    }

    fn inherited_fields(
        &mut self,
        command: &Syntax,
        scope: &fln_elab::source::scope::SourceScope,
        name: &Syntax,
    ) -> Result<std::collections::BTreeSet<Name>, &'static str> {
        let Syntax::Ident { val, .. } = name else {
            return Err("a structure name for missing-documentation warnings");
        };
        let name = scope
            .for_declaration(command)
            .ok()
            .and_then(|scope| scope.declaration_name(val).ok())
            .ok_or("a structure scope for missing-documentation warnings")?;
        if self.structures.is_none() {
            self.structures = Some(
                fln_elab::records::imported::ImportedStructures::read(self.environment).map_err(
                    |_| "readable structure metadata for missing-documentation warnings",
                )?,
            );
        }
        let structures = self.structures.as_ref().expect("initialized above");
        let order = structures
            .resolution_order(&name, fln_elab::records::RecordBudget::default())
            .map_err(|_| "readable structure inheritance for missing-documentation warnings")?;
        Ok(order
            .iter()
            .skip(1)
            .filter_map(|name| structures.get(name))
            .flat_map(|structure| structure.fields.iter().map(|field| field.name.clone()))
            .collect())
    }

    pub(crate) fn lint(
        &mut self,
        command: &Syntax,
        options: &KVMap,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Vec<Lint>, &'static str> {
        let mut output = Vec::new();
        if !missing_docs_enabled(options) {
            return Ok(output);
        }
        if is_kind(command, &["Command", "declaration"]) {
            let [modifiers, declaration] = args(command) else {
                return Ok(output);
            };
            if syntax_at(modifiers, &[2, 0])
                .is_some_and(|syntax| is_kind(syntax, &["Command", "private"]))
            {
                return Ok(output);
            }
            let Some(name) = syntax_at(declaration, &[1, 0]) else {
                return Ok(output);
            };
            if let Some(empty) = modifiers_doc_status(modifiers, scope) {
                let label = [
                    ("abbrev", "abbrev"),
                    ("definition", "def"),
                    ("opaque", "opaque"),
                    ("axiom", "axiom"),
                    ("inductive", "inductive"),
                    ("classInductive", "inductive"),
                    ("structure", "structure"),
                ]
                .into_iter()
                .find_map(|(kind, label)| {
                    is_kind(declaration, &["Command", kind]).then_some(label)
                });
                if let Some(label) = label {
                    documentation_warning(
                        &mut output,
                        name,
                        empty,
                        format!("public {label} {}", documentation_name(name)),
                    );
                }
            }
            let field_warning = |output: &mut Vec<Lint>, field: &Syntax, empty, label| {
                documentation_warning(
                    output,
                    field,
                    empty,
                    format!(
                        "{label} {}.{}",
                        documentation_name(name),
                        documentation_name(field)
                    ),
                );
            };
            if is_kind(declaration, &["Command", "inductive"])
                || is_kind(declaration, &["Command", "classInductive"])
            {
                for constructor in args(declaration).get(4).map_or(&[][..], args) {
                    if let Some(leading_empty) = doc_status(args(constructor).first())
                        && let Some(modifiers) = args(constructor).get(2)
                        && let Some(empty) = modifiers_doc_status(modifiers, scope)
                        && let Some(field) = args(constructor).get(3)
                    {
                        field_warning(
                            &mut output,
                            field,
                            leading_empty || empty,
                            "public constructor",
                        );
                    }
                }
                if let Some(fields) = syntax_at(declaration, &[5, 0])
                    && is_kind(fields, &["Command", "computedFields"])
                {
                    for field in args(fields).get(1).map_or(&[][..], args) {
                        if let Some(modifiers) = args(field).first()
                            && let Some(empty) = modifiers_doc_status(modifiers, scope)
                            && let Some(field) = args(field).get(1)
                        {
                            field_warning(&mut output, field, empty, "computed field");
                        }
                    }
                }
            } else if is_kind(declaration, &["Command", "structure"]) {
                let inherited = if args(declaration)
                    .get(3)
                    .is_some_and(|slot| !args(slot).is_empty())
                {
                    self.inherited_fields(command, scope, name)?
                } else {
                    std::collections::BTreeSet::new()
                };
                for field in syntax_at(declaration, &[4, 2, 0]).map_or(&[][..], args) {
                    let Some(empty) = args(field)
                        .first()
                        .and_then(|mods| modifiers_doc_status(mods, scope))
                    else {
                        continue;
                    };
                    for field in field_names(field) {
                        if !matches!(field, Syntax::Ident { val, .. } if inherited.contains(val)) {
                            field_warning(&mut output, field, empty, "public field");
                        }
                    }
                }
            }
        } else if ["notation", "mixfix", "syntax", "macro", "elab"]
            .iter()
            .any(|kind| is_kind(command, &["Command", kind]))
        {
            // `attrKind` uses Parser.Term.local for syntax declarations too.
            let local = syntax_at(command, &[2, 0, 0])
                .is_some_and(|syntax| is_kind(syntax, &["Term", "local"]));
            let tactic_alt = ["syntax", "macro", "elab"]
                .iter()
                .any(|kind| is_kind(command, &["Command", kind]));
            if !local
                && !inherited_docs(args(command).get(1), tactic_alt)
                && let Some(empty) = doc_status(args(command).first())
                && let Some(keyword) = args(command).get(3)
            {
                let label = if is_kind(command, &["Command", "mixfix"]) {
                    match args(keyword).first() {
                        Some(Syntax::Atom { val, .. }) => val.as_str(),
                        _ => return Ok(output),
                    }
                } else {
                    match keyword {
                        Syntax::Atom { val, .. } => val.as_str(),
                        _ => return Ok(output),
                    }
                };
                let (site, description) = match syntax_at(command, &[5, 0, 3]) {
                    Some(name) => (name, format!("{label} {}", documentation_name(name))),
                    None => (keyword, label.to_owned()),
                };
                documentation_warning(&mut output, site, empty, description);
            }
        } else {
            let handler = [
                (&["Command", "syntaxAbbrev"][..], "syntax", 2, false),
                (&["Command", "syntaxCat"][..], "syntax category", 2, false),
                (&["Command", "classAbbrev"][..], "class abbrev", 3, true),
                (&["Command", "registerSimpAttr"][..], "simp attr", 2, false),
                (
                    &["Tactic", "declareSimpLikeTactic"][..],
                    "simp-like tactic",
                    2,
                    false,
                ),
                (&["Option", "registerBuiltinOption"][..], "option", 3, false),
                (&["Option", "registerOption"][..], "option", 2, true),
            ]
            .into_iter()
            .find(|(kind, _, _, _)| is_kind(command, kind));
            let selected = if is_kind(command, &["Command", "initialize"]) {
                syntax_at(command, &[2, 0]).map(|name| (name, "initializer", true))
            } else {
                handler.and_then(|(_, label, index, modifiers)| {
                    args(command)
                        .get(index)
                        .map(|name| (name, label, modifiers))
                })
            };
            if let Some((name, label, modifiers)) = selected {
                let status = if modifiers {
                    args(command)
                        .first()
                        .and_then(|mods| modifiers_doc_status(mods, scope))
                } else {
                    doc_status(args(command).first())
                };
                if let Some(empty) = status {
                    documentation_warning(
                        &mut output,
                        name,
                        empty,
                        format!("{label} {}", documentation_name(name)),
                    );
                }
            }
        }
        Ok(output)
    }
}

/// The pin's note on the old `:=` form of a `structure`, `class` or `inductive`, at the
/// `:=` token. It is logged while the command elaborates, so `sorry` does not suppress it.
pub(crate) fn deprecated_assignment_syntax(command: &Syntax, options: &KVMap) -> Option<Lint> {
    if !linter_value(options, &["linter", "deprecated"]) {
        return None;
    }
    let [_, declaration] = args(command) else {
        return None;
    };
    let (keyword, message) = if is_kind(declaration, &["Command", "structure"]) {
        let command = if is_kind(args(declaration).first()?, &["Command", "classTk"]) {
            "class"
        } else {
            "structure"
        };
        (
            args(args(declaration).get(4)?).first()?,
            format!("`{command} ... :=` has been deprecated in favor of `{command} ... where`."),
        )
    } else if is_kind(declaration, &["Command", "inductive"]) {
        (
            args(args(declaration).get(3)?).first()?,
            "`inductive ... :=` has been deprecated in favor of `inductive ... where`".to_owned(),
        )
    } else {
        return None;
    };
    let Syntax::Atom { val, .. } = keyword else {
        return None;
    };
    (val == ":=").then_some(Lint {
        at: original_pos(keyword)?,
        message: format!(
            "{message}\n\nNote: This linter can be disabled with `set_option linter.deprecated false`"
        ),
    })
}

/// Whether `type_` is a proposition: under its binders, an application of a constant whose
/// type ends in `Prop`, or a bound variable ranging over `Prop`. Anything undecided is not.
fn is_proposition(type_: &Expr) -> bool {
    let mut binders: Vec<&Expr> = Vec::new();
    let mut body = type_;
    loop {
        match body.node() {
            ExprNode::ForallE {
                binder_type,
                body: next,
                ..
            } => {
                binders.push(binder_type);
                body = next;
            }
            ExprNode::MData { expr, .. } => body = expr,
            _ => break,
        }
    }
    let mut head = body;
    while let ExprNode::App { f, .. } = head.node() {
        head = f;
    }
    match head.node() {
        ExprNode::BVar { idx } => usize::try_from(*idx)
            .ok()
            .and_then(|idx| binders.len().checked_sub(idx + 1))
            .is_some_and(|binder| {
                matches!(binders[binder].node(), ExprNode::Sort { level } if level.is_zero())
            }),
        _ => false,
    }
}

/// `linter.defProp`: a `def` (not an `abbrev`) whose type is a proposition, at the command's
/// first token. `env` resolves the constants the type's head names.
/// Whether `type_` lives in `Prop` (i.e. a proof-typed declaration, matching Lean's `isProp`),
/// distinguishing `def proof (n : Nat) : n = n` (`true`) from `def pred (n : Nat) : Prop` (`false`).
pub(crate) fn type_is_proposition(type_: &Expr, env: &fln_env::environment::Environment) -> bool {
    let mut head = type_;
    loop {
        match head.node() {
            ExprNode::ForallE { body, .. } => head = body,
            ExprNode::MData { expr, .. } => head = expr,
            _ => break,
        }
    }
    while let ExprNode::App { f, .. } = head.node() {
        head = f;
    }
    match head.node() {
        ExprNode::Const { name, .. } => env
            .find(name)
            .is_some_and(|info| ends_in_prop_type(&info.constant_val().type_)),
        _ => is_proposition(type_),
    }
}

pub(crate) fn definition_is_proposition(
    command: &Syntax,
    name: &Name,
    type_: &Expr,
    abbreviation: bool,
    env: &fln_env::environment::Environment,
    options: &KVMap,
) -> Option<Lint> {
    if abbreviation || !linter_value(options, &["linter", "defProp"]) {
        return None;
    }
    let [_, declaration] = args(command) else {
        return None;
    };
    if !is_kind(declaration, &["Command", "definition"]) {
        return None;
    }
    if !type_is_proposition(type_, env) {
        return None;
    }
    Some(Lint {
        at: first_position(command)?,
        message: format!(
            "Definition `{}` is a proposition; use `theorem` instead of `def`\n\nNote: This linter \
             can be disabled with `set_option linter.defProp false`",
            name.to_display_string()
        ),
    })
}

/// The parameters of `level`, in the order `CollectLevelParams.visitLevel` first meets them
/// (vendored `Lean/Util/CollectLevelParams.lean`): left to right, each once.
fn level_params(level: &Level, params: &mut Vec<Name>) {
    match level.view() {
        LevelView::Succ(inner) => level_params(inner, params),
        LevelView::Max(left, right) | LevelView::IMax(left, right) => {
            level_params(left, params);
            level_params(right, params);
        }
        LevelView::Param(name) => {
            if !params.contains(name) {
                params.push(name.clone());
            }
        }
        LevelView::Zero | LevelView::MVar(_) => {}
    }
}

/// `univParamsGrouped` (vendored `Lean/Linter/CheckUnivs.lean:43-55`): the parameters of every
/// level in the types, skipping self-references and their `proof_*` auxiliaries.
fn level_groups(mut pending: Vec<&Expr>, self_names: &BTreeSet<&Name>) -> Vec<Vec<Name>> {
    let mut groups: Vec<Vec<Name>> = Vec::new();
    let mut insert = |level: &Level| {
        let mut params = Vec::new();
        level_params(level, &mut params);
        if !groups.contains(&params) {
            groups.push(params);
        }
    };
    let mut visited = std::collections::HashSet::new();
    while let Some(expr) = pending.pop() {
        if !visited.insert(expr) {
            continue;
        }
        match expr.node() {
            ExprNode::Sort { level } => insert(level),
            ExprNode::Const {
                name: constant,
                levels,
            } => {
                let auxiliary = self_names.contains(&constant.parent())
                    && matches!(constant.leaf_view(), LeafView::Str(leaf) if leaf.starts_with("proof_"));
                if !self_names.contains(constant) && !auxiliary {
                    levels.iter().for_each(&mut insert);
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
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    groups
}

/// `badParams` (vendored `Lean/Linter/CheckUnivs.lean:57-69`): a parameter is good where a group
/// holds it alone, or (recursively) only beside good ones; the rest of the groups' parameters are
/// bad, flattened in group order. The pin keeps the groups in a hash set, so their order is the
/// set's: `None` where two orders of the groups would print the bad parameters differently.
fn bad_params(mut groups: Vec<Vec<Name>>) -> Option<Vec<Name>> {
    loop {
        let good: Vec<Name> = groups
            .iter()
            .filter_map(|group| match group.as_slice() {
                [only] => Some(only.clone()),
                _ => None,
            })
            .collect();
        if good.is_empty() {
            break;
        }
        for group in &mut groups {
            group.retain(|param| !good.contains(param));
        }
    }
    let flatten = |groups: &[&Vec<Name>]| {
        let mut bad: Vec<Name> = Vec::new();
        for param in groups.iter().flat_map(|group| group.iter()) {
            if !bad.contains(param) {
                bad.push(param.clone());
            }
        }
        bad
    };
    let remaining: Vec<&Vec<Name>> = groups.iter().filter(|group| !group.is_empty()).collect();
    let bad = flatten(&remaining);
    // Every order of the remaining groups must flatten alike. Two groups are compared in both
    // orders; more than two that are not all one order of the same parameters are refused.
    let unordered = match remaining.as_slice() {
        [] | [_] => false,
        [first, second] => flatten(&[second, first]) != bad,
        _ => remaining.iter().any(|group| **group != bad),
    };
    (!unordered).then_some(bad)
}

fn field_names(field: &Syntax) -> &[Syntax] {
    if is_kind(field, &["Command", "structSimpleBinder"]) {
        args(field).get(1).map_or(&[][..], std::slice::from_ref)
    } else {
        args(field).get(2).map_or(&[][..], args)
    }
}

/// `getNewDecls` visits a structure's authored projections before the family.
/// Only a named constructor has a binder in the source.
fn structure_rows<'a>(
    syntax: &Syntax,
    rows: &[(&'a Name, &'a Expr)],
    env: &'a Environment,
) -> Option<Vec<(&'a Name, &'a Expr)>> {
    let structure = args(syntax).get(1)?;
    if !is_kind(structure, &["Command", "structure"]) {
        return None;
    }
    let family = rows
        .iter()
        .copied()
        .find(|(name, _)| matches!(env.find(name), Some(ConstantInfo::Induct(_))))?;
    let mut output = Vec::new();
    for field in syntax_at(structure, &[4, 2, 0]).map_or(&[][..], args) {
        for field in field_names(field) {
            if let Syntax::Ident { val, .. } = field
                && let Some(info) = env.find(&family.0.append_core(val))
            {
                let base = info.constant_val();
                output.push((&base.name, &base.type_));
            }
        }
    }
    output.push(family);
    if syntax_at(structure, &[4, 1, 0]).is_some() {
        output.extend(rows.iter().copied().filter(|(name, _)| {
            matches!(env.find(name), Some(ConstantInfo::Ctor(ctor)) if &ctor.induct == family.0)
        }));
    }
    Some(output)
}

/// `checkUnivsLinter` (Lean/Linter/CheckUnivs.lean). Check the family and all
/// of its constructor types together. The universe arguments in a constructor's
/// result `T.{u,v}` are self-references, not independent uses of `u` and `v`.
pub(crate) fn universes_only_together<'a>(
    command: &Syntax,
    rows: impl Iterator<Item = (&'a Name, &'a Expr)>,
    env: &'a Environment,
    options: &KVMap,
) -> Result<Vec<Lint>, &'static str> {
    if !linter_value(options, &["linter", "checkUnivs"]) {
        return Ok(Vec::new());
    }
    let mut rows: Vec<_> = rows.collect();
    if let Some(fields) = structure_rows(command, &rows, env) {
        rows = fields;
    } else if rows
        .iter()
        .any(|(name, _)| matches!(env.find(name), Some(ConstantInfo::Induct(_))))
    {
        // Admission also creates helpers such as casesOn, noConfusion and
        // sizeOf instances. They have no source binder in getNewDecls.
        rows.retain(|(name, _)| {
            matches!(
                env.find(name),
                Some(ConstantInfo::Induct(_) | ConstantInfo::Ctor(_))
            )
        });
    }
    let self_names: BTreeSet<_> = rows.iter().map(|&(name, _)| name).collect();
    let mut warnings = Vec::new();
    let mut seen = BTreeSet::new();
    for (name, type_) in rows {
        if !seen.insert(name) {
            continue;
        }
        let mut types = vec![type_];
        if let Some(ConstantInfo::Induct(family)) = env.find(name) {
            for ctor in &family.ctors {
                if let Some(info) = env.find(ctor) {
                    types.push(&info.constant_val().type_);
                }
            }
        }
        warnings.extend(universe_warning(
            command,
            name,
            level_groups(types, &self_names),
        )?);
    }
    Ok(warnings)
}

fn universe_warning(
    command: &Syntax,
    name: &Name,
    groups: Vec<Vec<Name>>,
) -> Result<Option<Lint>, &'static str> {
    let Some(bad) = bad_params(groups) else {
        return Err("`linter.checkUnivs` over levels the pin orders by its hash set");
    };
    if bad.is_empty() {
        return Ok(None);
    }
    if crate::pretty::is_private(name) {
        return Err("`linter.checkUnivs` for a private declaration");
    }
    let universes = bad
        .iter()
        .map(|param| format!("`{}`", param.to_display_string()))
        .collect::<Vec<_>>()
        .join(", ");
    let Some(at) = first_position(command) else {
        return Ok(None);
    };
    Ok(Some(Lint {
        at,
        message: format!(
            "`{}`: universes {universes} only occur together. This usually means there is a \
             `max` expression in the type where none of these universes appear on their own.\n\n\
             Note: This linter can be disabled with `set_option linter.checkUnivs false`",
            name.to_display_string()
        ),
    }))
}

/// Whether a constant's type ends in `Prop`, i.e. its full application is a proposition.
fn ends_in_prop_type(type_: &Expr) -> bool {
    let mut type_ = type_;
    loop {
        match type_.node() {
            ExprNode::ForallE { body, .. } => type_ = body,
            ExprNode::MData { expr, .. } => type_ = expr,
            ExprNode::Sort { level } => return level.is_zero(),
            _ => return false,
        }
    }
}

/// The offset of `syntax`'s first token, where the pin positions a message about it.
pub(crate) fn first_position(syntax: &Syntax) -> Option<usize> {
    let mut first = None;
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        if let Some(at) = original_pos(node) {
            first = Some(first.map_or(at, |first: usize| first.min(at)));
        }
        pending.extend(args(node).iter());
    }
    first
}

/// Whether `command` carries an explicit well-founded termination clause (`decreasing_by` or a
/// non-`structural` `termination_by`), matching Lean's `shouldUseWF`
/// (`Lean/Elab/PreDefinition/Main.lean:331-332`). When true, `wfRecursion` runs at the command's
/// own ref rather than under `withRef (preDefs[0]!.ref)`, so its eager `WF.mkUnfoldEq`
/// (`eq_def`) logs `declaration uses \`sorry\`` at the start of the command.
pub(crate) fn has_explicit_wf_clause(command: &Syntax) -> bool {
    let mut pending = vec![command];
    while let Some(node) = pending.pop() {
        if is_kind(node, &["Termination", "decreasingBy"]) {
            return true;
        }
        if is_kind(node, &["Termination", "terminationBy"])
            && args(node)
                .get(1)
                .is_some_and(|structural| args(structural).is_empty())
        {
            return true;
        }
        pending.extend(args(node).iter());
    }
    false
}

/// Whether `command` carries an explicit `noncomputable` modifier (`Command.declModifiers`
/// slot 4), matching Lean's `PreDefinition.modifiers.isNoncomputable` (`shouldGenCodeFor` in
/// `Lean/Elab/PreDefinition/Basic.lean:134-135`).
pub(crate) fn has_noncomputable_modifier(command: &Syntax) -> bool {
    let [modifiers, _] = args(command) else {
        return false;
    };
    args(modifiers)
        .get(4)
        .is_some_and(|slot| !args(slot).is_empty())
}

/// The declared identifier name and command-local byte offset from a declaration's `Command.declId`,
/// used to place per-declaration `sorry` warnings on individual members of a `mutual` block.
pub(crate) fn declaration_id_name_and_offset(command: &Syntax) -> Option<(Name, usize)> {
    let parts = args(args(command).get(1)?);
    parts.iter().find_map(|part| {
        if is_kind(part, &["Command", "declId"])
            && let Some(ident @ Syntax::Ident { val, .. }) = args(part).first()
            && !val.is_anonymous()
        {
            return Some((val.clone(), original_pos(ident)?));
        }
        None
    })
}

/// The attribute instances of a declaration's own `@[…]` list, in order.
fn attribute_instances(command: &Syntax) -> Vec<&Syntax> {
    let [modifiers, _] = args(command) else {
        return Vec::new();
    };
    match args(modifiers).get(1).and_then(|slot| args(slot).first()) {
        Some(list) if is_kind(list, &["Term", "attributes"]) => args(list)
            .get(1)
            .map_or(&[][..], args)
            .iter()
            .step_by(2)
            .collect(),
        _ => Vec::new(),
    }
}

/// The status a reducibility attribute instance sets, as `fln_elab`'s source scope reads it.
fn reducibility_attribute(attribute: &Syntax) -> Option<Reducibility> {
    let [_, attribute] = args(attribute) else {
        return None;
    };
    if !is_kind(attribute, &["Attr", "simple"]) {
        return None;
    }
    let Some(Syntax::Ident { val, .. }) = args(attribute).first() else {
        return None;
    };
    Some(match val.to_display_string().as_str() {
        "reducible" => Reducibility::Reducible,
        "irreducible" => Reducibility::Irreducible,
        "semireducible" => Reducibility::Semireducible,
        "implicit_reducible" => Reducibility::ImplicitReducible,
        "instance_reducible" => Reducibility::InstanceReducible,
        _ => return None,
    })
}

/// The offset of an `instance` attribute instance (`instance`, `scoped instance`,
/// `local instance`, with or without a priority), at its `instance` keyword.
fn instance_attribute(attribute: &Syntax) -> Option<usize> {
    let [_, attribute] = args(attribute) else {
        return None;
    };
    is_kind(attribute, &["Attr", "instance"])
        .then(|| first_position(attribute))
        .flatten()
}

/// The pin's `warn.classDefReducibility` text (`Lean/Elab/MutualDef.lean:1255-1258`,
/// `Lean/Meta/Instances.lean:297-300`), used both for a semireducible class-typed `def` and
/// when `addInstance` adds a semireducible definition.
pub(crate) fn unmarked_instance_message(name: &Name) -> String {
    format!(
        "Definition `{}` of class type is semireducible. Most type class instances should be \
         instance-reducible, so consider marking this\ndefinition with `@[instance_reducible]`. \
         If it is intentionally semireducible, this warning can be disabled with \
         `set_option warn.classDefReducibility false`.",
        crate::pretty::message_name(name)
    )
}

/// The offsets of the `instance` attributes in a `def`'s or an `abbrev`'s own attribute list
/// that the pin's `addInstance` warns about (`Lean/Meta/Instances.lean:292-300`): attributes
/// apply in list order, so an `instance` before any reducibility attribute finds the
/// declaration `semireducible`, and `warn.classDefReducibility` gates the warning. An
/// `abbrev`'s own `reducible` is added after its list (`mkDefViewOfAbbrev`), so it marks
/// nothing in time. The caller decides that the declaration is a definition. An `instance`
/// command marks its declaration `instanceReducible` before its attributes apply, and a
/// `theorem` or an `opaque` is no definition: none of them is read.
pub(crate) fn unmarked_instance_attributes(command: &Syntax, options: &KVMap) -> Vec<usize> {
    if !options.get_bool(
        &Name::from_components(["warn", "classDefReducibility"]),
        true,
    ) {
        return Vec::new();
    }
    let [_, declaration] = args(command) else {
        return Vec::new();
    };
    if !is_kind(declaration, &["Command", "definition"])
        && !is_kind(declaration, &["Command", "abbrev"])
    {
        return Vec::new();
    }
    let mut status = Reducibility::Semireducible;
    let mut sites = Vec::new();
    for attribute in attribute_instances(command) {
        if let Some(next) = reducibility_attribute(attribute) {
            status = next;
        } else if let Some(at) = instance_attribute(attribute)
            && status == Reducibility::Semireducible
        {
            sites.push(at);
        }
    }
    sites
}

/// `warn.classDefReducibility` (`Lean/Elab/MutualDef.lean:1246-1256`, the option at `:1180`):
/// a `def` (not an `abbrev`, `instance`, `theorem`, `example` or `opaque`) whose type, under its
/// binders and through abbreviations (`isClass?`), is a class, unless the type's own head is
/// `Decidable`, `DecidableEq` or `Setoid`, and whose attributes leave it neither `reducible`,
/// `implicitReducible` nor `irreducible`. It is logged once the command's declarations are
/// elaborated, before its linters run, at the command's first token. `is_class` answers for the
/// class registry.
pub(crate) fn class_definition_reducibility(
    command: &Syntax,
    name: &Name,
    type_: &Expr,
    env: &fln_env::environment::Environment,
    is_class: impl FnOnce(&Name) -> bool,
    options: &KVMap,
) -> Option<Lint> {
    if !options.get_bool(
        &Name::from_components(["warn", "classDefReducibility"]),
        true,
    ) {
        return None;
    }
    let [_, declaration] = args(command) else {
        return None;
    };
    if !is_kind(declaration, &["Command", "definition"]) {
        return None;
    }
    let status = attribute_instances(command)
        .into_iter()
        .filter_map(reducibility_attribute)
        .next_back()
        .unwrap_or(Reducibility::Semireducible);
    if status != Reducibility::Semireducible {
        return None;
    }
    let excluded = fln_elab::instances::result_head(type_).is_some_and(|head| {
        ["Decidable", "DecidableEq", "Setoid"]
            .iter()
            .any(|excluded| head == Name::from_components([*excluded]))
    });
    if excluded {
        return None;
    }
    let (_, class) = fln_elab::instances::instance_telescope(env, type_)?;
    if !is_class(&class) {
        return None;
    }
    Some(Lint {
        at: first_position(command)?,
        message: unmarked_instance_message(name),
    })
}

/// The pin's warning for an `@[attribute]` of the deprecation family without `(since := …)`,
/// with its hint (vendored `Lean/Linter/Deprecated.lean:157-159`,
/// `Lean/Elab/DeprecatedArg.lean:90-93`).
pub(crate) fn missing_since(attribute: &str) -> String {
    format!(
        "`[{attribute}]` attribute should specify the date or library version at which the \
         deprecation was introduced, using `(since := \"...\")`{}",
        hint::since()
    )
}

/// The warnings `deprecatedAttr`'s `getParam` logs for a declaration's own `@[deprecated]`, in
/// its order (vendored `Lean/Linter/Deprecated.lean:93-159`): a replacement that is itself
/// deprecated, a replacement of a different type, no replacement or text, and no `since`.
/// `written` is the replacement as the attribute spells it. Names print as the declaration's
/// namespace has them, where the attribute applies. A journal or a type this engine cannot read
/// or print is a refusal.
pub(crate) fn deprecated_attribute_warnings(
    environment: &fln_env::environment::Environment,
    scope: &fln_elab::source::scope::SourceScope,
    declaration: &Name,
    attribute: &fln_elab::source::DeprecatedAttribute,
    written: Option<&str>,
    options: &KVMap,
    kernel: crate::Budget,
) -> Result<Vec<String>, &'static str> {
    let mut warnings = Vec::new();
    if attribute.replacement.is_some() && linter_value(options, &["linter", "deprecated"]) {
        let deprecations = fln_elab::deprecations::Deprecations::read(environment)
            .map_err(|_| "a readable deprecation journal")?;
        let new_name = deprecations
            .get(declaration)
            .and_then(|entry| entry.new_name.as_ref())
            .ok_or("the recorded replacement of a deprecated declaration")?;
        let mut declared_in = scope.clone();
        declared_in.namespace = scope.user_name(declaration).parent();
        let mut printer = crate::pretty::Printer::in_scope(environment, &declared_in);
        let (new, old) = (printer.full_name(new_name), printer.full_name(declaration));
        let target = Name::from_components(["linter", "deprecated", "deprecatedTarget"]);
        if options.get_bool(&target, true)
            && let Some(entry) = deprecations.get(new_name)
        {
            const NOTE: &str = "\n\nNote: This warning can be disabled with `set_option \
                                linter.deprecated.deprecatedTarget false`";
            match &entry.new_name {
                None => warnings.push(format!(
                    "`{new}` is itself deprecated, but without an explicit replacement; `{old}` \
                     is being deprecated in favor of a deprecated declaration{NOTE}"
                )),
                Some(next) if next != new_name => {
                    let shown = printer.full_name(next);
                    let edit = match (written, printer.reference_name(next)) {
                        (Some(written), Some(replacement)) => hint::replacement(
                            &format!("Deprecate in favor of `{shown}` instead:"),
                            written,
                            &replacement,
                        )
                        .ok_or("a deprecation hint over so long a name")?,
                        _ => String::new(),
                    };
                    warnings.push(format!(
                        "`{new}` is itself deprecated in favor of `{shown}`; consider deprecating \
                         `{old}` in favor of `{shown}` instead{NOTE}{edit}"
                    ));
                }
                Some(_) => {}
            }
        }
        if let (Some(before), Some(after)) =
            (environment.find(declaration), environment.find(new_name))
        {
            let same = fln_elab::source::reducibly_same_type(environment, before, after, kernel);
            if same && attribute.type_changed {
                warnings.push(
                    "The `+typeChanged` marker is not needed because the updated constant has the \
                     same type."
                        .to_owned(),
                );
            } else if !same && !attribute.type_changed {
                let updated = printer
                    .indented(&after.constant_val().type_)
                    .map_err(|crate::pretty::Unsupported(reason)| reason)?;
                let original = printer
                    .indented(&before.constant_val().type_)
                    .map_err(|crate::pretty::Unsupported(reason)| reason)?;
                warnings.push(format!(
                    "The updated constant has a different type:{updated}\ninstead of{original}\n\n\
                     This suggests that addressing the deprecation might be more involved than \
                     simply replacing the old name with the new name. This is often expected, but \
                     sometimes it indicates that the deprecation is in favor of the wrong \
                     declaration, or that there is a mistake in one of the statements.\n\nIf the \
                     type difference is intentional, use `+typeChanged` to silence this warning.{}",
                    hint::insertion("Add `+typeChanged`:", "+typeChanged")
                ));
            }
        }
    }
    if attribute.replacement.is_none() && attribute.text.is_none() {
        warnings.push(
            "`[deprecated]` attribute should specify either a new name or a deprecation message"
                .to_owned(),
        );
    }
    if attribute.since.is_none() {
        warnings.push(missing_since("deprecated"));
    }
    Ok(warnings)
}

/// The pin's `Linter.checkDeprecated` warning for a use of `constant` (vendored
/// `Lean/Linter/Deprecated.lean:182-222`), named as the use's `scope` names constants: the
/// entry's text, or its replacement with the notes on a different type, a different namespace
/// or a protected replacement, and for a replacement of the same type the hint of `edit`, the
/// name as written and the replacement as it would be. `None` when `constant` is not deprecated
/// in `environment`. A journal that cannot be read, or a type this printer cannot print, is a
/// refusal, never a shorter message.
pub(crate) fn deprecation_message(
    environment: &fln_env::environment::Environment,
    scope: &fln_elab::source::scope::SourceScope,
    constant: &Name,
    edit: Option<(&str, &str)>,
    kernel: crate::Budget,
) -> Result<Option<String>, &'static str> {
    let deprecations = fln_elab::deprecations::Deprecations::read(environment)
        .map_err(|_| "a readable deprecation journal")?;
    let Some(entry) = deprecations.get(constant) else {
        return Ok(None);
    };
    let mut printer = crate::pretty::Printer::in_scope(environment, scope);
    let mut message = format!("`{}` has been deprecated", printer.full_name(constant));
    let new_name = match (&entry.text, &entry.new_name) {
        (Some(text), _) => {
            message.push_str(": ");
            message.push_str(text);
            return Ok(Some(message));
        }
        (None, None) => return Ok(Some(message)),
        (None, Some(new_name)) => new_name,
    };
    message.push_str(&format!(": Use `{}` instead", printer.full_name(new_name)));
    let (Some(old), Some(new)) = (environment.find(constant), environment.find(new_name)) else {
        return Ok(Some(message));
    };
    let same_type = fln_elab::source::reducibly_same_type(environment, old, new, kernel);
    let hint = match edit {
        Some((written, replacement)) if same_type => {
            hint::replacement("Replace the deprecated name:", written, replacement)
                .ok_or("a deprecation hint over so long a name")?
        }
        _ => String::new(),
    };
    if !same_type {
        let updated = printer
            .indented(&new.constant_val().type_)
            .map_err(|crate::pretty::Unsupported(reason)| reason)?;
        let original = printer
            .indented(&old.constant_val().type_)
            .map_err(|crate::pretty::Unsupported(reason)| reason)?;
        message.push_str(&format!(
            "\n\nNote: The updated constant has a different type:{updated}\ninstead of{original}"
        ));
    }
    let (old_prefix, new_prefix) = (constant.parent(), new_name.parent());
    if old_prefix.is_anonymous() {
        message.push_str(&hint);
        return Ok(Some(message));
    }
    // The namespace, then visibility, exclusively and in this order.
    if old_prefix != new_prefix {
        let example = match constant.leaf_view() {
            fln_core::name::LeafView::Str(root) => format!(
                " (e.g., from `x.{root}` to `{} x`)",
                printer.display_name(new_name)
            ),
            _ => String::new(),
        };
        message.push_str(&format!(
            "\n\nNote: The updated constant is in a different namespace. Dot notation may need to be changed{example}."
        ));
    } else {
        let protected = fln_elab::protected_names::ProtectedNames::read(environment)
            .map_err(|_| "a readable protected-declaration journal")?;
        if !protected.contains(constant) && protected.contains(new_name) {
            // `componentsRev`: the prefix's last component first.
            let last = match new_prefix.leaf_view() {
                fln_core::name::LeafView::Str(text) => Name::from_components([text]),
                fln_core::name::LeafView::Num(value) => Name::num(Name::anonymous(), value),
                fln_core::name::LeafView::Anonymous => Name::anonymous(),
            };
            let qualifier = if new_prefix.parent().is_anonymous() {
                String::new()
            } else {
                format!(
                    "at least the last component `{}` of ",
                    crate::pretty::message_name(&last)
                )
            };
            message.push_str(&format!(
                "\n\nNote: `{}` is protected. References to this constant must include {qualifier}its prefix `{}` even when inside its namespace.",
                printer.full_name(new_name),
                crate::pretty::message_name(&new_prefix)
            ));
        }
    }
    message.push_str(&hint);
    Ok(Some(message))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn missing_doc_messages(source: &str, module: bool, public: bool) -> Vec<(usize, String)> {
        let parsed = fln_parse::parse_source_command(source.as_bytes())
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let environment = fln_env::environment::Environment::new();
        let scope = fln_elab::source::scope::SourceScope {
            private_module: module.then(|| Name::from_components(["Docs"])),
            public_declarations: public,
            ..Default::default()
        };
        let mut options = KVMap::new();
        options.insert(
            Name::from_components(["linter", "missingDocs"]),
            fln_core::options::DataValue::OfBool(true),
        );
        MissingDocs::new(&environment)
            .lint(parsed.syntax(), &options, &scope)
            .unwrap()
            .into_iter()
            .map(|lint| (lint.at, lint.message.lines().next().unwrap().to_owned()))
            .collect()
    }

    #[test]
    fn missing_docs_distinguishes_empty_comments_and_inherited_documentation() {
        for (source, expected) in [
            (
                "def value := 1",
                Some("missing doc string for public def value"),
            ),
            (
                "/-- -/ def value := 1",
                Some("empty doc string for public def value"),
            ),
            (
                "/-- \n   -/ def value := 1",
                Some("empty doc string for public def value"),
            ),
            ("/-- documented -/ def value := 1", None),
            ("/-- \u{a0} -/ def value := 1", None),
            ("@[inherit_doc Nat.zero] def value := 1", None),
            ("theorem value : 1 = 1 := rfl", None),
            ("example : Nat := 1", None),
            ("instance : Inhabited Nat := ⟨0⟩", None),
            ("private def value := 1", None),
        ] {
            let actual = missing_doc_messages(source, false, false);
            let expected = expected
                .into_iter()
                .map(|message| (source.find("value").unwrap(), message.to_owned()))
                .collect::<Vec<_>>();
            assert_eq!(actual, expected, "{source}");
        }
        assert_eq!(
            missing_doc_messages("def «hello world» : Nat := 1", false, false),
            vec![(
                4,
                "missing doc string for public def «hello world»".to_owned()
            )]
        );
    }

    #[test]
    fn missing_docs_reads_both_constructor_comment_positions() {
        let source = "inductive Choice where\n\
          | first\n\
          /-- -/ | second\n\
          | /-- -/ third\n\
          /-- documented -/ | /-- -/ fourth\n\
          /-- -/ | /-- documented -/ fifth\n";
        let messages = missing_doc_messages(source, false, false);
        let expected = [
            ("Choice", "missing doc string for public inductive Choice"),
            (
                "first",
                "missing doc string for public constructor Choice.first",
            ),
            (
                "second",
                "empty doc string for public constructor Choice.second",
            ),
            (
                "third",
                "empty doc string for public constructor Choice.third",
            ),
        ]
        .into_iter()
        .map(|(name, message)| (source.find(name).unwrap(), message.to_owned()))
        .collect::<Vec<_>>();
        assert_eq!(messages, expected);
    }

    #[test]
    fn missing_docs_uses_lexical_module_visibility_for_nested_declarations() {
        let fields = "structure Box where\n  value : Nat\n  /-- -/ (left right : Nat)\n";
        assert!(missing_doc_messages(fields, true, false).is_empty());
        let explicit = format!("public {fields}");
        assert_eq!(
            missing_doc_messages(&explicit, true, false),
            vec![(
                explicit.find("Box").unwrap(),
                "missing doc string for public structure Box".into()
            )]
        );
        assert_eq!(missing_doc_messages(fields, true, true).len(), 4);
        assert!(missing_doc_messages(&format!("private {fields}"), true, true).is_empty());
    }

    #[test]
    fn missing_docs_reads_named_local_and_inherited_syntax_declarations() {
        for (source, expected) in [
            (
                "syntax (name := named) \"fancy\" : term",
                Some("missing doc string for syntax named"),
            ),
            (
                "/-- -/ syntax \"fancy\" : term",
                Some("empty doc string for syntax"),
            ),
            (
                "syntax piece := ident",
                Some("missing doc string for syntax [anonymous]"),
            ),
            (
                "declare_syntax_cat piece",
                Some("missing doc string for syntax category piece"),
            ),
            (
                "infix:65 \" +++ \" => Nat.add",
                Some("missing doc string for infix"),
            ),
            (
                "macro (name := named) \"answer\" : term => `(42)",
                Some("missing doc string for macro named"),
            ),
            (
                "notation \"answer\" => 42",
                Some("missing doc string for notation"),
            ),
            (
                "scoped notation \"answer\" => 42",
                Some("missing doc string for notation"),
            ),
            ("local notation \"answer\" => 42", None),
            ("local infix:65 \" +++ \" => Nat.add", None),
            ("local syntax \"fancy\" : term", None),
            ("local macro \"answer\" : term => `(42)", None),
            (
                "local elab \"answer\" : term => pure (Lean.mkNatLit 42)",
                None,
            ),
            ("/-- documented -/ notation \"answer\" => 42", None),
            ("@[inherit_doc Nat.zero] syntax \"fancy\" : term", None),
        ] {
            let actual = missing_doc_messages(source, false, false)
                .into_iter()
                .map(|(_, message)| message)
                .collect::<Vec<_>>();
            assert_eq!(
                actual,
                expected.into_iter().map(str::to_owned).collect::<Vec<_>>(),
                "{source}"
            );
        }
    }

    #[test]
    fn missing_docs_options_default_off_and_explicit_settings_override_all() {
        let mut options = KVMap::new();
        assert!(!missing_docs_enabled(&options));
        options.insert(
            Name::from_components(["linter", "all"]),
            fln_core::options::DataValue::OfBool(true),
        );
        assert!(missing_docs_enabled(&options));
        options.insert(
            Name::from_components(["linter", "missingDocs"]),
            fln_core::options::DataValue::OfBool(false),
        );
        assert!(!missing_docs_enabled(&options));
        options.insert(
            Name::from_components(["linter", "all"]),
            fln_core::options::DataValue::OfBool(false),
        );
        options.insert(
            Name::from_components(["linter", "missingDocs"]),
            fln_core::options::DataValue::OfBool(true),
        );
        assert!(missing_docs_enabled(&options));
    }

    fn names(params: &[&str]) -> Vec<Name> {
        params
            .iter()
            .map(|param| Name::from_components([*param]))
            .collect()
    }

    #[test]
    fn bad_params_are_the_pins_bad_params() {
        // `max u v` alone: both bad, in the level's order.
        assert_eq!(
            bad_params(vec![names(&["u", "v"])]),
            Some(names(&["u", "v"]))
        );
        // `u` alone somewhere, so `max u v` is fine (`goodUnivsDominated`).
        assert_eq!(
            bad_params(vec![names(&["u"]), names(&["u", "v"])]),
            Some(Vec::new())
        );
        // Each alone somewhere.
        assert_eq!(
            bad_params(vec![names(&["u"]), names(&["v"]), names(&["u", "v"])]),
            Some(Vec::new())
        );
        // A good parameter is removed, then the rest are judged again.
        assert_eq!(
            bad_params(vec![names(&["u"]), names(&["u", "v", "w"])]),
            Some(names(&["v", "w"]))
        );
        // Levels without parameters (`Sort 0`) contribute nothing.
        assert_eq!(bad_params(vec![Vec::new()]), Some(Vec::new()));
        // Two levels naming the bad parameters in different orders: the pin's hash set decides.
        assert_eq!(
            bad_params(vec![names(&["u", "v"]), names(&["v", "u"])]),
            None
        );
    }

    #[test]
    fn level_groups_read_sorts_and_constant_levels_but_not_proof_auxiliaries() {
        let max = Level::max(
            Level::param(Name::from_components(["u"])),
            Level::param(Name::from_components(["v"])),
        )
        .unwrap();
        let sort = Expr::sort(max.clone());
        let name = Name::from_components(["f"]);
        let ignored = BTreeSet::from([&name]);
        assert_eq!(
            level_groups(vec![&sort], &ignored),
            vec![names(&["u", "v"])]
        );
        let own = Expr::const_(name.clone(), vec![max.clone()]);
        let auxiliary = Expr::const_(Name::str(name.clone(), "proof_1"), vec![max.clone()]);
        assert!(level_groups(vec![&own, &auxiliary], &ignored).is_empty());
        let other = Expr::const_(Name::from_components(["g"]), vec![max]);
        assert_eq!(
            level_groups(vec![&other], &ignored),
            vec![names(&["u", "v"])]
        );
    }
}
