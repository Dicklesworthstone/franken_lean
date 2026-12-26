//! Heap-planned pattern matrices lowered to the ordinary checked match backend.
//!
//! This layer never learns constructors by evaluating a discriminant. It splits
//! source rows in order, retains all discriminants in checked local bindings,
//! and leaves constructor typing, coverage and index equations to the existing
//! elaborator. Every original row has an elaboration witness: a redundant row
//! cannot hide an ill-typed body when a generated fallback is unnecessary.
use super::*;
pub(super) mod arguments;
mod coverage;
pub(super) mod definitions;
mod functions;
mod literals;
pub(in crate::source) use literals::is_numeral_pattern_test;
pub(super) mod named;
pub(super) mod records;
use fln_env::constants::ConstantInfo;
use fln_syntax::source::{ByteSpan, SourceInfo};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

#[derive(Clone, PartialEq, Eq, Hash)]
struct Head {
    relative: bool,
    name: Name,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum PatternForm {
    Plain,
    /// Lowered from a `Nat` offset pattern `p + k` or literal `0`.
    NatOffset,
    /// Expanded from `(p : Nat)` coercion or `Nat.cast p` on `Int`.
    IntNatCast,
    /// Expanded from `-(p + 1 : Nat)` negated coercion on `Int`.
    IntNegNatCast,
    /// Inner `Nat.zero` lowered from an `Int` literal `0` pattern.
    IntLitZero,
}
struct Constructor<'a> {
    head: Head,
    syntax: Cow<'a, Syntax>,
    fields: Vec<usize>,
    /// Labels stay attached to their written fields until the typed backend resolves the head.
    labels: Vec<Option<Name>>,
    /// Written with a trailing `..`: `fields` is a prefix, the rest are `_`.
    ellipsis: bool,
    record: bool,
    form: PatternForm,
}
enum Pattern<'a> {
    Bind(Option<Name>),
    Named {
        name: Name,
        eq_name: Option<Name>,
        pattern: usize,
        pattern_syntax: &'a Syntax,
    },
    Typed {
        type_: &'a Syntax,
        pattern: usize,
    },
    Constructor(Constructor<'a>),
    Literal(literals::LiteralPattern<'a>),
}
#[derive(Clone)]
struct Row<'a> {
    patterns: Vec<usize>,
    bindings: Vec<(Name, Name)>,
    type_checks: Vec<(Name, &'a Syntax)>,
    named_pattern_columns: HashSet<Name>,
    named_equalities: Vec<(Name, Name, &'a Syntax)>,
    /// The columns that are no pattern variable of this row: those its constructors and
    /// literals matched, and the fields another row's split introduced below its variables.
    matched: Vec<Name>,
    body: &'a Syntax,
    witness: Name,
}
struct Matrix<'a> {
    recursive_root: bool,
    subjects: Vec<Name>,
    rows: Vec<Row<'a>>,
}
struct Alternative {
    pattern: Syntax,
}

fn null(args: Vec<Syntax>) -> Syntax {
    Syntax::node(Name::from_components(["null"]), args)
}
fn atom(text: &str) -> Syntax {
    Syntax::atom(SourceInfo::None, text)
}
pub(super) fn identifier(name: Name) -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::default().into(),
        val: name,
        preresolved: Vec::new(),
    }
}

/// Generated empty matrix obligations are compiler input. Neither their proof
/// operation nor their already-bound columns may be replaced by a source macro.
pub(super) fn prepared_empty_matrix(
    syntax: &Syntax,
) -> Result<Option<&[Syntax]>, NatDefinitionElabError> {
    if syntax.kind() != Some(&parser_kind(&["Term", "flnPreparedEmptyMatrix"])) {
        return Ok(None);
    }
    let [columns] = expect_node(
        syntax,
        &parser_kind(&["Term", "flnPreparedEmptyMatrix"]),
        1,
        "prepared empty matrix",
    )?
    else {
        return Err(invalid());
    };
    let columns = expect_null_args(columns, "prepared empty matrix columns")?;
    if columns.is_empty()
        || columns.iter().any(
            |column| !matches!(column, Syntax::Ident { preresolved, .. } if preresolved.is_empty()),
        )
    {
        return Err(invalid());
    }
    Ok(Some(columns))
}
/// `..` as a generated pattern's last argument (`Term.ellipsis`).
fn ellipsis() -> Syntax {
    Syntax::node(parser_kind(&["Term", "ellipsis"]), vec![atom("..")])
}
fn wildcard() -> Syntax {
    Syntax::node(parser_kind(&["Term", "hole"]), vec![atom("_")])
}
fn bind(name: Name, value: Syntax, body: Syntax) -> Syntax {
    let declaration = Syntax::node(
        parser_kind(&["Term", "letIdDecl"]),
        vec![
            Syntax::node(parser_kind(&["Term", "letId"]), vec![identifier(name)]),
            null(vec![]),
            null(vec![]),
            atom(":="),
            value,
        ],
    );
    Syntax::node(
        parser_kind(&["Term", "let"]),
        vec![
            atom("let"),
            Syntax::node(parser_kind(&["Term", "letConfig"]), vec![null(vec![])]),
            Syntax::node(parser_kind(&["Term", "letDecl"]), vec![declaration]),
            atom(";"),
            body,
        ],
    )
}
fn bind_have(name: Name, type_spec: Syntax, value: Syntax, body: Syntax) -> Syntax {
    let declaration = Syntax::node(
        parser_kind(&["Term", "letIdDecl"]),
        vec![
            Syntax::node(parser_kind(&["Term", "letId"]), vec![identifier(name)]),
            null(vec![]),
            type_spec,
            atom(":="),
            value,
        ],
    );
    Syntax::node(
        parser_kind(&["Term", "have"]),
        vec![
            atom("have"),
            Syntax::node(parser_kind(&["Term", "letConfig"]), vec![null(vec![])]),
            Syntax::node(parser_kind(&["Term", "letDecl"]), vec![declaration]),
            atom(";"),
            body,
        ],
    )
}
fn invalid() -> NatDefinitionElabError {
    failure(SourceInferenceError::Match(
        matching::MatchError::InvalidPattern,
    ))
}
fn sequence(syntax: &Syntax) -> Result<Vec<&Syntax>, NatDefinitionElabError> {
    let elements = expect_null_args(syntax, "pattern matrix columns")?;
    if elements.is_empty() || elements.len() % 2 == 0 {
        return Err(invalid());
    }
    let mut columns = Vec::new();
    for (index, element) in elements.iter().enumerate() {
        if index % 2 == 0 {
            columns.push(element);
        } else {
            expect_atom(element, ",", "pattern column separator")?;
        }
    }
    Ok(columns)
}
fn flat(pattern: &Syntax) -> bool {
    let variable = |s: &Syntax| {
        matches!(s, Syntax::Ident { .. }) || s.kind() == Some(&parser_kind(&["Term", "hole"]))
    };
    if let Syntax::Node { kind, args, .. } = pattern
        && kind == &parser_kind(&["Term", "app"])
    {
        return matches!(args.as_slice(), [_, Syntax::Node { args, .. }] if args.iter().all(variable));
    }
    variable(pattern) || pattern.kind() == Some(&parser_kind(&["Term", "dotIdent"]))
}
fn complex(syntax: &Syntax, environment: &Environment) -> bool {
    let Syntax::Node { kind, args, .. } = syntax else {
        return false;
    };
    if kind != &parser_kind(&["Term", "match"]) || args.len() != 6 {
        return false;
    }
    if super::syntax_quot::has_quotation_patterns(syntax) {
        return false;
    }
    let Ok(discriminants) = expect_null_args(&args[3], "discriminants") else {
        return false;
    };
    if discriminants.len() != 1 {
        return true;
    }
    let Ok(alts) = expect_node(
        &args[5],
        &parser_kind(&["Term", "matchAlts"]),
        1,
        "alternatives",
    ) else {
        return false;
    };
    let Ok(alts) = expect_null_args(&alts[0], "alternatives") else {
        return false;
    };
    alts.iter().any(|alt| {
        let Ok(alt) = expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")
        else {
            return false;
        };
        let Ok([row]) = expect_null_args(&alt[1], "pattern row") else {
            return false;
        };
        let Ok([pattern]) = expect_null_args(row, "pattern") else {
            return true;
        };
        if !flat(pattern) {
            return true;
        }
        // A catch-all can bind a value of an abstract type without any
        // inductive-family lookup. Let the matrix compiler retain its checked
        // input binding and detect redundant rows instead of demanding a
        // constructor recursor for an otherwise ordinary function argument.
        match pattern {
            Syntax::Ident { val, .. } => {
                // Collection syntax expands [] to _root_.List.nil. The root
                // qualifier is absent from environment keys. Treating this
                // constructor as a catch-all forces an unnecessary matrix
                // split before the branch's universe arguments are known.
                let rooted = scope::strip_root_prefix(val);
                !matches!(
                    environment.find(rooted.as_ref().unwrap_or(val)),
                    Some(ConstantInfo::Ctor(_))
                ) && val != &Name::from_components(["true"])
                    && val != &Name::from_components(["false"])
            }
            Syntax::Node { kind, .. } => kind == &parser_kind(&["Term", "hole"]),
            _ => false,
        }
    })
}

/// The element patterns of `⟨p, …⟩`, if `syntax` is one.
pub(super) fn anonymous_elements(
    syntax: &Syntax,
) -> Result<Option<Vec<&Syntax>>, NatDefinitionElabError> {
    let kind = parser_kind(&["Term", "anonymousCtor"]);
    if syntax.kind() != Some(&kind) {
        return Ok(None);
    }
    let parts = expect_node(syntax, &kind, 3, "anonymous constructor pattern")?;
    expect_atom(&parts[0], "⟨", "anonymous constructor opener")?;
    expect_atom(&parts[2], "⟩", "anonymous constructor closer")?;
    let items = expect_null_args(&parts[1], "anonymous constructor fields")?;
    let mut elements = Vec::with_capacity(items.len().div_ceil(2));
    for (index, item) in items.iter().enumerate() {
        if index % 2 == 0 {
            elements.push(item);
        } else {
            expect_atom(item, ",", "anonymous constructor separator")?;
        }
    }
    if items.len() % 2 == 0 && !items.is_empty() {
        return Err(invalid());
    }
    Ok(Some(elements))
}

/// The head standing for "the only constructor" in a generated match.
pub(super) fn anonymous_head() -> Syntax {
    Syntax::node(
        parser_kind(&["Term", "anonymousCtor"]),
        vec![atom("⟨"), null(Vec::new()), atom("⟩")],
    )
}

/// `if let p := e then a else b` is `match e with | p => a | _ => b` (`termIfLet`'s macro,
/// `Init/Notation.lean`).
fn expand_if_let(mut syntax: Syntax, pattern: bool) -> Syntax {
    let rewrite = !pattern
        && matches!(&syntax, Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["termIfLet"]) && args.len() == 9);
    if !rewrite {
        return syntax;
    }
    let Syntax::Node { args, .. } = &mut syntax else {
        unreachable!("checked notation");
    };
    let mut take = |index: usize| std::mem::replace(&mut args[index], null(vec![]));
    let (case, value, yes, no) = (take(2), take(4), take(6), take(8));
    let alternative = |pattern: Syntax, body: Syntax| {
        Syntax::node(
            parser_kind(&["Term", "matchAlt"]),
            vec![atom("|"), null(vec![null(vec![pattern])]), atom("=>"), body],
        )
    };
    Syntax::node(
        parser_kind(&["Term", "match"]),
        vec![
            atom("match"),
            null(vec![]),
            null(vec![]),
            null(vec![Syntax::node(
                parser_kind(&["Term", "matchDiscr"]),
                vec![null(vec![]), value],
            )]),
            atom("with"),
            Syntax::node(
                parser_kind(&["Term", "matchAlts"]),
                vec![null(vec![
                    alternative(case, yes),
                    alternative(
                        Syntax::node(parser_kind(&["Term", "hole"]), vec![atom("_")]),
                        no,
                    ),
                ])],
            ),
        ],
    )
}

/// `e matches p | q` is `match e with | p => true | q => true | _ => false` (the macro of
/// `Lean.«term_Matches_|»`, `Init/Notation.lean`, which shares one `true` between the
/// alternatives; one alternative per pattern means the same).
fn expand_matches(mut syntax: Syntax, pattern: bool) -> Syntax {
    let rewrite = !pattern
        && matches!(&syntax, Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["Lean", "term_Matches_|"]) && args.len() == 3);
    if !rewrite {
        return syntax;
    }
    let Syntax::Node { args, .. } = &mut syntax else {
        unreachable!("checked notation");
    };
    let value = std::mem::replace(&mut args[0], null(vec![]));
    let Syntax::Node { args: listed, .. } = &mut args[2] else {
        return syntax;
    };
    let alternative = |pattern: Syntax, body: Syntax| {
        Syntax::node(
            parser_kind(&["Term", "matchAlt"]),
            vec![atom("|"), null(vec![null(vec![pattern])]), atom("=>"), body],
        )
    };
    let mut alternatives: Vec<Syntax> = listed
        .iter()
        .step_by(2)
        .map(|pattern| {
            alternative(
                pattern.clone(),
                identifier(Name::from_components(["Bool", "true"])),
            )
        })
        .collect();
    alternatives.push(alternative(
        wildcard(),
        identifier(Name::from_components(["Bool", "false"])),
    ));
    Syntax::node(
        parser_kind(&["Term", "match"]),
        vec![
            atom("match"),
            null(vec![]),
            null(vec![]),
            null(vec![Syntax::node(
                parser_kind(&["Term", "matchDiscr"]),
                vec![null(vec![]), value],
            )]),
            atom("with"),
            Syntax::node(
                parser_kind(&["Term", "matchAlts"]),
                vec![null(alternatives)],
            ),
        ],
    )
}

/// Whether `syntax` is a term `let` or `have` whose declaration is a pattern (`letPatDecl`,
/// `let ⟨a, b⟩ := p` / `have ⟨a, b⟩ := p`) with no `letConfig` option, which
/// [`expand_let_pattern`] rewrites (`elabLetDeclCore`, `Lean/Elab/Binders.lean:919`).
fn let_pattern(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if (kind == &parser_kind(&["Term", "let"]) || kind == &parser_kind(&["Term", "have"]))
            && args.len() == 5
            && matches!(&args[1], Syntax::Node { kind, args: config, .. }
                if kind == &parser_kind(&["Term", "letConfig"])
                    && matches!(config.as_slice(), [Syntax::Node { args: options, .. }]
                        if options.is_empty()))
            && matches!(&args[2], Syntax::Node { kind, args: declaration, .. }
                if kind == &parser_kind(&["Term", "letDecl"])
                    && matches!(declaration.as_slice(), [Syntax::Node { kind, args: parts, .. }]
                        if kind == &parser_kind(&["Term", "letPatDecl"])
                            && parts.len() == 5
                            && parts[0].kind() != Some(&parser_kind(&["Term", "hole"]))
                            && matches!(&parts[1], Syntax::Node { args, .. } if args.is_empty()))))
}

/// A `let`, `let rec` or `where` declaration by equations, `go : T | p => e …` (`letEqnsDecl`).
fn let_equations(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &parser_kind(&["Term", "letEqnsDecl"]) && args.len() == 4)
}

/// Hidden discriminant name, type annotation and value for the enclosing `have`.
type HavePatternBinding = (Name, Syntax, Syntax);

/// `let p := v; b` with a pattern is `match v with | p => b`, and `let p : T := v; b` is
/// `match (v : T) with | p => b` (`elabLetDeclCore`'s `letPatDecl` case, `Lean/Elab/Binders.lean`).
fn expand_let_pattern(
    context: &mut Context,
    mut syntax: Syntax,
    pattern: bool,
) -> Result<(Syntax, Option<HavePatternBinding>), NatDefinitionElabError> {
    if pattern || !let_pattern(&syntax) {
        return Ok((syntax, None));
    }
    let is_have = syntax.kind() == Some(&parser_kind(&["Term", "have"]));
    let Syntax::Node { args, .. } = &mut syntax else {
        unreachable!("checked let");
    };
    let body = std::mem::replace(&mut args[4], null(vec![]));
    let Syntax::Node {
        args: declaration, ..
    } = &mut args[2]
    else {
        unreachable!("checked declaration");
    };
    let Syntax::Node { args: parts, .. } = &mut declaration[0] else {
        unreachable!("checked pattern declaration");
    };
    let case = std::mem::replace(&mut parts[0], null(vec![]));
    let value = std::mem::replace(&mut parts[4], null(vec![]));
    let (discr, have_wrapper) = if is_have && !matches!(&value, Syntax::Ident { .. }) {
        let type_spec = std::mem::replace(&mut parts[2], null(vec![]));
        let disc_name = context.matrix_name()?;
        context.hidden_generated_locals.insert(disc_name.clone());
        (
            identifier(disc_name.clone()),
            Some((disc_name, type_spec, value)),
        )
    } else {
        let annotation = match &mut parts[2] {
            Syntax::Node { args: spec, .. } => match spec.as_mut_slice() {
                [Syntax::Node { args: typed, .. }] if typed.len() == 2 => {
                    Some(std::mem::replace(&mut typed[1], null(vec![])))
                }
                _ => None,
            },
            _ => None,
        };
        let discr = match annotation {
            Some(type_) => Syntax::node(
                parser_kind(&["Term", "typeAscription"]),
                vec![atom("("), value, atom(":"), null(vec![type_]), atom(")")],
            ),
            None => value,
        };
        (discr, None)
    };
    let match_node = Syntax::node(
        parser_kind(&["Term", "match"]),
        vec![
            atom("match"),
            null(vec![]),
            null(vec![]),
            null(vec![Syntax::node(
                parser_kind(&["Term", "matchDiscr"]),
                vec![null(vec![]), discr],
            )]),
            atom("with"),
            Syntax::node(
                parser_kind(&["Term", "matchAlts"]),
                vec![null(vec![Syntax::node(
                    parser_kind(&["Term", "matchAlt"]),
                    vec![atom("|"), null(vec![null(vec![case])]), atom("=>"), body],
                )])],
            ),
        ],
    );
    Ok((match_node, have_wrapper))
}

/// `‹T›` is `(by assumption : T)` (`macro "‹" type:term "›" : term`, `Init/Tactics.lean`).
/// The pin's `<|`, `$` and `|>` macros (vendored `Init/Notation.lean:522-570`) flatten an
/// application function: `f x <| a` and `f x $ a` are `f x a`, and `a |> f x` is `f x a`, not
/// `(f x) a`. A pipeline whose function is no application is read by the term driver itself.
fn pipeline_parts(syntax: &Syntax) -> Option<(usize, usize)> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    let (function, argument) =
        if crate::is_spelled(kind, &["term_<|_"]) || crate::is_spelled(kind, &["term_$__"]) {
            (0, 2)
        } else if crate::is_spelled(kind, &["term_|>_"]) {
            (2, 0)
        } else {
            return None;
        };
    (args.len() == 3 && args[function].kind() == Some(&parser_kind(&["Term", "app"])))
        .then_some((function, argument))
}

fn expand_pipeline(mut syntax: Syntax, pattern: bool) -> Syntax {
    let Some((function, argument)) = pipeline_parts(&syntax).filter(|_| !pattern) else {
        return syntax;
    };
    let Syntax::Node { info, args, .. } = &mut syntax else {
        unreachable!("checked notation");
    };
    let value = std::mem::replace(&mut args[argument], null(vec![]));
    let Syntax::Node {
        args: application, ..
    } = &mut args[function]
    else {
        unreachable!("checked application");
    };
    let head = std::mem::replace(&mut application[0], null(vec![]));
    let Syntax::Node {
        args: arguments, ..
    } = &mut application[1]
    else {
        return syntax;
    };
    let mut arguments = std::mem::take(arguments);
    arguments.push(value);
    Syntax::Node {
        info: *info,
        kind: parser_kind(&["Term", "app"]),
        args: vec![head, null(arguments)],
    }
}

/// The applicative sequencing notations (`Init/Notation.lean:432-440`): `x <*> y` is
/// `Seq.seq x fun _ : Unit => y`, and `x <* y` and `x *> y` are `SeqLeft.seqLeft` and
/// `SeqRight.seqRight` alike. The macro names its constants where `Init` declares them, so they
/// are root-qualified here.
fn sequence_parts(syntax: &Syntax) -> Option<[&'static str; 2]> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    let (_, spelling, function) = [
        ("term_<*>_", "<*>", ["Seq", "seq"]),
        ("term_<*_", "<*", ["SeqLeft", "seqLeft"]),
        ("term_*>_", "*>", ["SeqRight", "seqRight"]),
    ]
    .into_iter()
    .find(|(notation, ..)| crate::is_spelled(kind, &[*notation]))?;
    (args.len() == 3 && matches!(&args[1], Syntax::Atom { val, .. } if val == spelling))
        .then_some(function)
}

fn expand_sequence(mut syntax: Syntax, pattern: bool) -> Syntax {
    let Some(function) = sequence_parts(&syntax).filter(|_| !pattern) else {
        return syntax;
    };
    let Syntax::Node { info, args, .. } = &mut syntax else {
        unreachable!("checked notation");
    };
    let root = |components: &[&str]| {
        identifier(Name::from_components(
            std::iter::once("_root_").chain(components.iter().copied()),
        ))
    };
    let right = std::mem::replace(&mut args[2], null(vec![]));
    let left = std::mem::replace(&mut args[0], null(vec![]));
    let thunk = Syntax::node(
        parser_kind(&["Term", "fun"]),
        vec![
            atom("fun"),
            Syntax::node(
                parser_kind(&["Term", "basicFun"]),
                vec![
                    null(vec![wildcard()]),
                    null(vec![Syntax::node(
                        parser_kind(&["Term", "typeSpec"]),
                        vec![atom(":"), root(&["Unit"])],
                    )]),
                    atom("=>"),
                    right,
                ],
            ),
        ],
    );
    Syntax::Node {
        info: *info,
        kind: parser_kind(&["Term", "app"]),
        args: vec![root(&function), null(vec![left, thunk])],
    }
}

fn expand_bitvec_literal(mut syntax: Syntax) -> Syntax {
    let rewrite = matches!(
        &syntax,
        Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["BitVec", "term__#__"])
                && args.len() == 3
                && args[0].kind() == Some(&Name::from_components(["num"]))
                && matches!(&args[1], Syntax::Atom { val, .. } if val == "#")
    );
    if !rewrite {
        return syntax;
    }
    let Syntax::Node { info, args, .. } = &mut syntax else {
        unreachable!("checked BitVec literal");
    };
    let numeral = std::mem::replace(&mut args[0], null(vec![]));
    let width = std::mem::replace(&mut args[2], null(vec![]));
    Syntax::Node {
        info: *info,
        kind: parser_kind(&["Term", "app"]),
        args: vec![
            identifier(Name::from_components(["_root_", "BitVec", "ofNat"])),
            null(vec![width, numeral]),
        ],
    }
}

fn expand_assumption(mut syntax: Syntax, pattern: bool) -> Syntax {
    let rewrite = !pattern
        && matches!(&syntax, Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["term‹_›"]) && args.len() == 3);
    if !rewrite {
        return syntax;
    }
    let Syntax::Node { args, .. } = &mut syntax else {
        unreachable!("checked notation");
    };
    let type_ = std::mem::replace(&mut args[1], null(vec![]));
    let proof = Syntax::node(
        parser_kind(&["Term", "byTactic"]),
        vec![
            atom("by"),
            Syntax::node(
                parser_kind(&["Tactic", "tacticSeq"]),
                vec![Syntax::node(
                    parser_kind(&["Tactic", "tacticSeq1Indented"]),
                    vec![null(vec![Syntax::node(
                        parser_kind(&["Tactic", "assumption"]),
                        vec![atom("assumption")],
                    )])],
                )],
            ),
        ],
    );
    Syntax::node(
        parser_kind(&["Term", "typeAscription"]),
        vec![atom("("), proof, atom(":"), null(vec![type_]), atom(")")],
    )
}

/// A field defined by equations, `toString | true => "t" | false => "f"`, is the field
/// `toString := fun | true => "t" | false => "f"`. The equations become the pattern lambda when
/// their own node is rebuilt (and are compiled there, as any `fun | …`); the field holding a bare
/// lambda in its definition slot, which only this produces, then gets its `:=` definition.
fn expand_field_equations(mut syntax: Syntax, pattern: bool) -> Syntax {
    if pattern {
        return syntax;
    }
    let equations = parser_kind(&["Term", "structInstFieldEqns"]);
    let field = parser_kind(&["Term", "structInstField"]);
    let lambda = parser_kind(&["Term", "fun"]);
    match &mut syntax {
        Syntax::Node { kind, args, .. }
            if *kind == equations
                && args.len() == 2
                && matches!(&args[0], Syntax::Node { args, .. } if args.is_empty()) =>
        {
            let alternatives = std::mem::replace(&mut args[1], null(vec![]));
            Syntax::node(lambda, vec![atom("fun"), alternatives])
        }
        Syntax::Node { kind, args, .. } if *kind == field && args.len() == 2 => {
            if let Syntax::Node { args: payload, .. } = &mut args[1]
                && payload.len() == 3
                && payload[2].kind() == Some(&lambda)
            {
                let value = std::mem::replace(&mut payload[2], null(vec![]));
                payload[2] = Syntax::node(
                    parser_kind(&["Term", "structInstFieldDef"]),
                    vec![atom(":="), null(vec![]), value],
                );
            }
            syntax
        }
        _ => syntax,
    }
}

fn pattern_lambda(keyword: Syntax, names: Vec<Syntax>, body: Syntax) -> Syntax {
    Syntax::node(
        parser_kind(&["Term", "fun"]),
        vec![
            keyword,
            Syntax::node(
                parser_kind(&["Term", "basicFun"]),
                vec![null(names), null(vec![]), atom("=>"), body],
            ),
        ],
    )
}

fn pattern_function(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node {kind,args,..}
        if kind == &parser_kind(&["Term","fun"])
        && matches!(args.get(1), Some(Syntax::Node {kind,..})
            if kind == &parser_kind(&["Term","matchAlts"])))
}

impl Context {
    fn complex_pattern_match(&mut self, syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
        self.complex_pattern_match_opt(syntax, false)
    }

    pub(super) fn complex_pattern_match_for_elab(
        &mut self,
        syntax: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        self.complex_pattern_match_opt(syntax, true)
    }

    fn complex_pattern_match_opt(
        &mut self,
        syntax: &Syntax,
        allow_speculative: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        if super::syntax_quot::has_quotation_patterns(syntax) {
            return Ok(false);
        }
        if complex(syntax, &self.txn.env) {
            return Ok(true);
        }
        if syntax.kind() != Some(&parser_kind(&["Term", "match"])) {
            return Ok(false);
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "pattern matrix",
        )?;
        let alts = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "alternatives",
        )?;
        let alts = expect_null_args(&alts[0], "alternatives")?;
        if self.has_constructor_fields(alts)? {
            return Ok(true);
        }
        // Only an actual scoped tag overrides the ordinary flat constructor
        // lane. Relative constructors retain their existing indexed behavior.
        let discriminants = sequence(&parts[3])?;
        let column_families = if allow_speculative {
            self.pattern_column_families_for_elab(&discriminants, alts)?
        } else {
            self.pattern_column_families(&discriminants)?
        };
        self.has_definition_patterns_with_families(alts, &column_families)
    }

    /// Whether a field of a constructor pattern is a constructor itself, as in `(_, false)`.
    /// [`flat`] takes every identifier there for a variable; the pin asks what it names
    /// (`processId`, vendored `Lean/Elab/PatternVar.lean`).
    fn has_constructor_fields(
        &mut self,
        alternatives: &[Syntax],
    ) -> Result<bool, NatDefinitionElabError> {
        for alternative in alternatives {
            let Syntax::Node { args, .. } = alternative else {
                continue;
            };
            let Some(Syntax::Node { args: rows, .. }) = args.get(1) else {
                continue;
            };
            for row in rows {
                let Syntax::Node { args: row, .. } = row else {
                    continue;
                };
                for pattern in row {
                    let Syntax::Node { kind, args, .. } = pattern else {
                        continue;
                    };
                    let [_, Syntax::Node { args: fields, .. }] = args.as_slice() else {
                        continue;
                    };
                    if kind != &parser_kind(&["Term", "app"]) {
                        continue;
                    }
                    for field in fields {
                        self.tick()?;
                        let Syntax::Ident { val, .. } = field else {
                            continue;
                        };
                        let resolved = match self.resolve_source_name(val) {
                            Ok(resolved) => resolved,
                            // A generated binder has no source spelling. It is a variable.
                            Err(NatDefinitionElabError::Inference(
                                SourceInferenceError::NameScope(scope::ScopeError::InvalidName),
                            )) => continue,
                            Err(problem) => return Err(problem),
                        };
                        let name = resolved.as_ref().unwrap_or(val);
                        if matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_)))
                            || name == &Name::from_components(["true"])
                            || name == &Name::from_components(["false"])
                        {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// Compile a `Term.match` deferred past `rewrite_syntax` (once enclosing
    /// `let`/`fun`/`match` locals are in `self.txn.lctx`) and wrap its
    /// required-row scope identically to `rewrite_syntax`.
    pub(super) fn compile_deferred_pattern_matrix(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let mut required = Vec::new();
        let compiled =
            self.compile_pattern_matrix_inner(syntax, &mut required, None, None, true)?;
        Ok(if required.is_empty() {
            compiled
        } else {
            Syntax::node(
                parser_kind(&["Term", "matrixScope"]),
                vec![
                    null(required.into_iter().map(identifier).collect()),
                    compiled,
                ],
            )
        })
    }

    /// The pin's `expandLetEqnsDecl` (`Lean/Elab/Binders.lean:885-889`): the declaration
    /// `go : T | p₁, p₂ => e …` is `go : T := fun x₁ x₂ => match x₁, x₂ with | p₁, p₂ => e …`,
    /// one fresh argument per pattern of the first alternative (`expandMatchAltsIntoMatch`,
    /// `:487-558`). The arguments are names no source can write, and the `match` is left to the
    /// ordinary lowering, which reads a recursive local's root `match` as its recursion.
    ///
    /// The pin writes `@fun`, so an argument also takes a declared type's leading implicit
    /// binder (`f : {n : Nat} → Nat | _ => 0` matches on `n`). Explicit discriminants likewise
    /// preserve an argument that is itself an implicitly quantified function.
    fn let_equations_as_value(
        &mut self,
        mut syntax: Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let Syntax::Node { info, args, .. } = &mut syntax else {
            unreachable!("checked declaration by equations");
        };
        let info = *info;
        let mut take = |index: usize| std::mem::replace(&mut args[index], null(vec![]));
        let (name, binders, annotation, alternatives) = (take(0), take(1), take(2), take(3));
        let arity = self.equation_arity(&alternatives)?;
        let mut names = Vec::new();
        let mut discriminants = Vec::new();
        for index in 0..arity {
            self.tick()?;
            let serial = self.next;
            let _ = self.fresh_name()?;
            let fresh = Name::num(Name::anonymous(), serial);
            names.push(identifier(fresh.clone()));
            if index != 0 {
                discriminants.push(atom(","));
            }
            discriminants.push(Syntax::node(
                parser_kind(&["Term", "matchDiscr"]),
                vec![
                    null(vec![]),
                    Syntax::node(
                        parser_kind(&["Term", "explicit"]),
                        vec![atom("@"), identifier(fresh)],
                    ),
                ],
            ));
        }
        let body = Syntax::node(
            parser_kind(&["Term", "match"]),
            vec![
                atom("match"),
                null(vec![]),
                null(vec![]),
                null(discriminants),
                atom("with"),
                alternatives,
            ],
        );
        let value = Syntax::node(
            parser_kind(&["Term", "fun"]),
            vec![
                atom("fun"),
                Syntax::node(
                    parser_kind(&["Term", "basicFun"]),
                    vec![null(names), null(vec![]), atom("=>"), body],
                ),
            ],
        );
        let value = Syntax::node(parser_kind(&["Term", "explicit"]), vec![atom("@"), value]);
        Ok(Syntax::Node {
            info,
            kind: parser_kind(&["Term", "letIdDecl"]),
            args: vec![name, binders, annotation, atom(":="), value],
        })
    }

    /// `syntax` with every declaration by equations replaced by its `letIdDecl`
    /// ([`Self::let_equations_as_value`]), or `None` when it has none. The tree is rebuilt with
    /// an explicit stack, children before their node.
    fn expand_let_equations(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let mut scan = vec![syntax];
        let mut found = false;
        while let Some(node) = scan.pop() {
            self.tick()?;
            if overload::syntax_alternatives(node).is_some()
                || node.kind() == Some(&parser_kind(&["Term", "binderTactic"]))
            {
                continue;
            }
            if let_equations(node) {
                found = true;
                break;
            }
            if let Syntax::Node { args, .. } = node {
                scan.extend(args);
            }
        }
        if !found {
            return Ok(None);
        }
        enum Task<'a> {
            Visit(&'a Syntax),
            Build(&'a Syntax, usize),
        }
        let mut tasks = vec![Task::Visit(syntax)];
        let mut built = Vec::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Visit(node)
                    if overload::syntax_alternatives(node).is_some()
                        || node.kind() == Some(&parser_kind(&["Term", "binderTactic"])) =>
                {
                    built.push(self.copy_pattern_syntax(node)?);
                }
                Task::Visit(node @ Syntax::Node { args, .. }) => {
                    tasks.push(Task::Build(node, built.len()));
                    tasks.extend(args.iter().rev().map(Task::Visit));
                }
                Task::Visit(leaf) => built.push(leaf.clone()),
                Task::Build(Syntax::Node { info, kind, .. }, start) => {
                    let node = Syntax::Node {
                        info: *info,
                        kind: kind.clone(),
                        args: built.split_off(start),
                    };
                    built.push(if let_equations(&node) {
                        self.let_equations_as_value(node)?
                    } else {
                        node
                    });
                }
                Task::Build(..) => unreachable!("only nodes are built"),
            }
        }
        Ok(built.pop())
    }

    /// `fun | p => e` as the value of a definition that names itself: `fun x => match x with
    /// | p => e` (the pin's `expandMatchAlts`). The match stays in the source form, so recursion
    /// reads it as the definition's root match, as it reads `def f : T | p => e`.
    pub(super) fn open_recursive_pattern_function(
        &mut self,
        body: &Syntax,
        name: &Name,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let mut function = body;
        while let Some(inner) = parenthesized_inner(function)? {
            self.tick()?;
            function = inner;
        }
        if !pattern_function(function) || !recursion::syntax_mentions_leaf(function, name) {
            return Ok(None);
        }
        let mut copy = self.copy_pattern_syntax(function)?;
        let Syntax::Node { args, .. } = &mut copy else {
            return Err(invalid());
        };
        let alternatives = args.pop().ok_or_else(invalid)?;
        let keyword = args.pop().ok_or_else(invalid)?;
        let (names, body) = self.pattern_function_match(alternatives)?;
        Ok(Some(pattern_lambda(keyword, names, body)))
    }

    /// Pattern lambdas are ordinary lambdas over fresh private names. Domain
    /// inference/checking stays in the existing lambda elaborator. The body's
    /// original alternatives go through the same matrix compiler as match.
    fn compile_pattern_function(
        &mut self,
        mut syntax: Syntax,
        original: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let Syntax::Node { args, .. } = &mut syntax else {
            return Err(invalid());
        };
        if args.len() != 2 {
            return Err(invalid());
        }
        let alternatives = args.pop().expect("validated pattern function");
        let keyword = args.pop().expect("validated function keyword");
        if !matches!(&keyword, Syntax::Atom {val,..} if val == "fun" || val == "λ") {
            return Err(invalid());
        }
        let (names, body) = self.pattern_function_match(alternatives)?;
        let body = if self.should_defer_for_inline_matcher(&body, original) {
            body
        } else {
            let mut required = Vec::new();
            let body = self.compile_pattern_matrix(&body, &mut required, None)?;
            // Coverage belongs to the match body. Keeping this scope inside the
            // lambda also preserves an enclosing `@fun` telescope marker.
            if required.is_empty() {
                body
            } else {
                Syntax::node(
                    parser_kind(&["Term", "matrixScope"]),
                    vec![null(required.into_iter().map(identifier).collect()), body],
                )
            }
        };
        Ok(pattern_lambda(keyword, names, body))
    }

    /// One fresh binder per pattern column, and the match over them.
    fn pattern_function_match(
        &mut self,
        alternatives: Syntax,
    ) -> Result<(Vec<Syntax>, Syntax), NatDefinitionElabError> {
        let arity = self.equation_arity(&alternatives)?;
        let mut names = Vec::new();
        let mut discriminants = Vec::new();
        for index in 0..arity {
            self.tick()?;
            let name = self.fresh_inaccessible(&Name::from_components(["x"]))?;
            names.push(identifier(name.clone()));
            if index != 0 {
                discriminants.push(atom(","));
            }
            discriminants.push(Syntax::node(
                parser_kind(&["Term", "matchDiscr"]),
                vec![
                    null(vec![]),
                    Syntax::node(
                        parser_kind(&["Term", "explicit"]),
                        vec![atom("@"), identifier(name)],
                    ),
                ],
            ));
        }
        let body = Syntax::node(
            parser_kind(&["Term", "match"]),
            vec![
                atom("match"),
                null(vec![]),
                null(vec![]),
                null(discriminants),
                atom("with"),
                alternatives,
            ],
        );
        Ok((names, body))
    }

    pub(super) fn matrix_name(&mut self) -> Result<Name, NatDefinitionElabError> {
        let id = self.next;
        self.fresh_name()?;
        // Numeric components below anonymous are not spellable source binders.
        // They also satisfy the ordinary backend's unqualified-name invariant.
        Ok(Name::num(Name::anonymous(), id))
    }
    pub(super) fn copy_pattern_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let mut pending = vec![syntax];
        while let Some(syntax) = pending.pop() {
            self.tick()?;
            if let Syntax::Node { args, .. } = syntax {
                pending.extend(args);
            }
        }
        Ok(syntax.clone())
    }

    /// Copy the inner pattern of `x@h:p` as an ordinary term syntax for the RHS of
    /// `h : x = p`, rewriting any nested `y@hy:q` to its alias identifier `y` and
    /// restoring internal pattern-form nodes (`flnOffsetSucc`, `flnLitZero`, etc.)
    /// back into ordinary term syntax.
    fn named_equality_rhs_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        enum Task<'a> {
            Visit(&'a Syntax),
            Build(fln_syntax::source::SourceInfo, Name, usize),
            BuildOffset(u32),
            BuildApp(Name),
        }
        let offset_succ_kind = parser_kind(&["Term", "flnOffsetSucc"]);
        let lit_zero_kind = parser_kind(&["Term", "flnLitZero"]);
        let int_lit_zero_kind = parser_kind(&["Term", "flnIntLitZero"]);
        let int_nat_cast_kind = parser_kind(&["Term", "flnIntNatCast"]);
        let int_neg_nat_cast_kind = parser_kind(&["Term", "flnIntNegNatCast"]);
        let has_hadd = self
            .txn
            .env
            .contains(&Name::from_components(["HAdd", "hAdd"]));
        let has_of_nat = self
            .txn
            .env
            .contains(&Name::from_components(["OfNat", "ofNat"]));
        let mut pending = vec![Task::Visit(syntax)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Visit(node) => {
                    if let Some((alias, _, _)) = named::parts(node)? {
                        values.push(identifier(alias));
                    } else if let Syntax::Node { kind, args, .. } = node
                        && kind == &offset_succ_kind
                        && args.len() == 1
                    {
                        let mut count = 0u32;
                        let mut cur = node;
                        while let Syntax::Node {
                            kind: k, args: a, ..
                        } = cur
                            && k == &offset_succ_kind
                            && let [inner] = a.as_slice()
                        {
                            self.tick()?;
                            count = count.saturating_add(1);
                            cur = inner;
                        }
                        pending.push(Task::BuildOffset(count));
                        pending.push(Task::Visit(cur));
                    } else if let Syntax::Node { kind, args, .. } = node
                        && (kind == &lit_zero_kind || kind == &int_lit_zero_kind)
                        && args.is_empty()
                    {
                        values.push(if has_of_nat {
                            Syntax::node(Name::from_components(["num"]), vec![atom("0")])
                        } else {
                            identifier(Name::from_components(["_root_", "Nat", "zero"]))
                        });
                    } else if let Syntax::Node { kind, args, .. } = node
                        && kind == &int_nat_cast_kind
                        && let [inner] = args.as_slice()
                    {
                        pending.push(Task::BuildApp(Name::from_components([
                            "_root_", "Int", "ofNat",
                        ])));
                        pending.push(Task::Visit(inner));
                    } else if let Syntax::Node { kind, args, .. } = node
                        && kind == &int_neg_nat_cast_kind
                        && let [inner] = args.as_slice()
                    {
                        pending.push(Task::BuildApp(Name::from_components([
                            "_root_", "Int", "negSucc",
                        ])));
                        pending.push(Task::Visit(inner));
                    } else if let Syntax::Node { info, kind, args } = node {
                        pending.push(Task::Build(*info, kind.clone(), values.len()));
                        pending.extend(args.iter().rev().map(Task::Visit));
                    } else {
                        values.push(node.clone());
                    }
                }
                Task::Build(info, kind, start) => {
                    let args = values.split_off(start);
                    values.push(Syntax::Node { info, kind, args });
                }
                Task::BuildOffset(count) => {
                    let mut expr = values.pop().ok_or_else(invalid)?;
                    if has_hadd {
                        expr = Syntax::node(
                            Name::from_components(["term_+_"]),
                            vec![
                                expr,
                                atom("+"),
                                Syntax::node(
                                    Name::from_components(["num"]),
                                    vec![atom(&count.to_string())],
                                ),
                            ],
                        );
                    } else {
                        for _ in 0..count {
                            self.tick()?;
                            expr = Syntax::node(
                                parser_kind(&["Term", "app"]),
                                vec![
                                    identifier(Name::from_components(["_root_", "Nat", "succ"])),
                                    null(vec![expr]),
                                ],
                            );
                        }
                    }
                    values.push(expr);
                }
                Task::BuildApp(head) => {
                    let arg = values.pop().ok_or_else(invalid)?;
                    values.push(Syntax::node(
                        parser_kind(&["Term", "app"]),
                        vec![identifier(head), null(vec![arg])],
                    ));
                }
            }
        }
        values.pop().ok_or_else(invalid)
    }

    /// Parse constructor structure without recursive calls or source reparsing.
    /// Unknown qualified names are not downgraded to binders. Relative heads are
    /// deliberately not merged with a guessed family: the typed backend decides.
    fn matrix_pattern<'a>(
        &mut self,
        syntax: &'a Syntax,
        arena: &mut Vec<Pattern<'a>>,
    ) -> Result<usize, NatDefinitionElabError> {
        enum Task<'a> {
            Visit(&'a Syntax),
            Constructor(
                Head,
                Cow<'a, Syntax>,
                usize,
                Vec<Option<Name>>,
                bool,
                bool,
                PatternForm,
            ),
            Named(Name, Option<Name>, &'a Syntax),
            Typed(&'a Syntax),
        }
        let mut pending = vec![Task::Visit(syntax)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Named(name, eq_name, pattern_syntax) => {
                    let pattern = values.pop().ok_or_else(invalid)?;
                    values.push(arena.len());
                    arena.push(Pattern::Named {
                        name,
                        eq_name,
                        pattern,
                        pattern_syntax,
                    });
                }
                Task::Typed(type_) => {
                    let pattern = values.pop().ok_or_else(invalid)?;
                    values.push(arena.len());
                    arena.push(Pattern::Typed { type_, pattern });
                }
                Task::Constructor(head, syntax, start, labels, ellipsis, record, form) => {
                    let fields = values.split_off(start);
                    values.push(arena.len());
                    arena.push(Pattern::Constructor(Constructor {
                        head,
                        syntax,
                        fields,
                        labels,
                        ellipsis,
                        record,
                        form,
                    }));
                }
                Task::Visit(syntax) => {
                    if let Some(inner) = parenthesized_inner(syntax)? {
                        pending.push(Task::Visit(inner));
                        continue;
                    }
                    if let Some((pattern, type_)) = named::typed_pattern_parts(syntax)? {
                        if let Some(type_) = type_ {
                            pending.push(Task::Typed(type_));
                        }
                        pending.push(Task::Visit(pattern));
                        continue;
                    }
                    if let Some((name, eq_name, pattern)) = named::parts(syntax)? {
                        pending.push(Task::Named(name, eq_name, pattern));
                        pending.push(Task::Visit(pattern));
                        continue;
                    }
                    if let Some(record) = records::parts(syntax)? {
                        pending.push(Task::Constructor(
                            Head {
                                relative: true,
                                name: Name::anonymous(),
                            },
                            Cow::Borrowed(syntax),
                            values.len(),
                            record
                                .fields
                                .iter()
                                .map(|(label, _)| Some(label.clone()))
                                .collect(),
                            record.ellipsis,
                            true,
                            PatternForm::Plain,
                        ));
                        pending.extend(
                            record
                                .fields
                                .into_iter()
                                .rev()
                                .map(|(_, value)| Task::Visit(value)),
                        );
                        continue;
                    }
                    // `⟨p, …⟩`: a constructor pattern whose head is the column type's only
                    // constructor. The head is the empty `⟨⟩`, which the ordinary match
                    // backend resolves against the discriminant's family.
                    if let Some(elements) = anonymous_elements(syntax)? {
                        pending.push(Task::Constructor(
                            Head {
                                relative: true,
                                name: Name::anonymous(),
                            },
                            Cow::Owned(anonymous_head()),
                            values.len(),
                            vec![None; elements.len()],
                            false,
                            false,
                            PatternForm::Plain,
                        ));
                        pending.extend(elements.into_iter().rev().map(Task::Visit));
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "flnLitZero"])
                        && args.is_empty()
                    {
                        let zero_name = Name::from_components(["Nat", "zero"]);
                        values.push(arena.len());
                        arena.push(Pattern::Constructor(Constructor {
                            head: Head {
                                relative: false,
                                name: zero_name,
                            },
                            syntax: Cow::Owned(identifier(Name::from_components([
                                "_root_", "Nat", "zero",
                            ]))),
                            labels: Vec::new(),
                            fields: Vec::new(),
                            ellipsis: false,
                            record: false,
                            form: PatternForm::NatOffset,
                        }));
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "flnIntLitZero"])
                        && args.is_empty()
                    {
                        let zero_name = Name::from_components(["Nat", "zero"]);
                        values.push(arena.len());
                        arena.push(Pattern::Constructor(Constructor {
                            head: Head {
                                relative: false,
                                name: zero_name,
                            },
                            syntax: Cow::Owned(identifier(Name::from_components([
                                "_root_", "Nat", "zero",
                            ]))),
                            labels: Vec::new(),
                            fields: Vec::new(),
                            ellipsis: false,
                            record: false,
                            form: PatternForm::IntLitZero,
                        }));
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "flnOffsetSucc"])
                        && let [inner] = args.as_slice()
                    {
                        let succ_name = Name::from_components(["Nat", "succ"]);
                        pending.push(Task::Constructor(
                            Head {
                                relative: false,
                                name: succ_name,
                            },
                            Cow::Owned(identifier(Name::from_components([
                                "_root_", "Nat", "succ",
                            ]))),
                            values.len(),
                            vec![None],
                            false,
                            false,
                            PatternForm::NatOffset,
                        ));
                        pending.push(Task::Visit(inner));
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "flnIntNatCast"])
                        && let [inner] = args.as_slice()
                    {
                        let of_nat_name = Name::from_components(["Int", "ofNat"]);
                        pending.push(Task::Constructor(
                            Head {
                                relative: false,
                                name: of_nat_name,
                            },
                            Cow::Owned(identifier(Name::from_components([
                                "_root_", "Int", "ofNat",
                            ]))),
                            values.len(),
                            vec![None],
                            false,
                            false,
                            PatternForm::IntNatCast,
                        ));
                        pending.push(Task::Visit(inner));
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "flnIntNegNatCast"])
                        && let [inner] = args.as_slice()
                    {
                        let neg_succ_name = Name::from_components(["Int", "negSucc"]);
                        pending.push(Task::Constructor(
                            Head {
                                relative: false,
                                name: neg_succ_name,
                            },
                            Cow::Owned(identifier(Name::from_components([
                                "_root_", "Int", "negSucc",
                            ]))),
                            values.len(),
                            vec![None],
                            false,
                            false,
                            PatternForm::IntNegNatCast,
                        ));
                        pending.push(Task::Visit(inner));
                        continue;
                    }
                    let (head, arguments) = if let Syntax::Node { kind, args, .. } = syntax
                        && kind == &parser_kind(&["Term", "app"])
                    {
                        let [head, arguments] = args.as_slice() else {
                            return Err(invalid());
                        };
                        (head, expect_null_args(arguments, "constructor fields")?)
                    } else {
                        (syntax, &[][..])
                    };
                    // `c a ..` (`Term.ellipsis`, only ever last): the remaining arguments are
                    // `_`, however many the constructor turns out to have (vendored
                    // `Lean/Elab/PatternVar.lean:360-366`).
                    let (arguments, ellipsis) = application::split_ellipsis(arguments)?;
                    if let Some(literal) = self.decode_pattern_literal(head)? {
                        if !arguments.is_empty() || ellipsis {
                            return Err(invalid());
                        }
                        values.push(arena.len());
                        arena.push(Pattern::Literal(literal));
                        continue;
                    }
                    let constructor = match head {
                        Syntax::Node { kind, args, .. }
                            if kind == &parser_kind(&["Term", "dotIdent"]) =>
                        {
                            let [dot, Syntax::Ident { val, .. }] = args.as_slice() else {
                                return Err(invalid());
                            };
                            expect_atom(dot, ".", "relative constructor")?;
                            Some(Head {
                                relative: true,
                                name: val.clone(),
                            })
                        }
                        Syntax::Ident { val, .. } => {
                            let resolved = self
                                .resolve_source_name(val)?
                                .unwrap_or_else(|| val.clone());
                            let val = &resolved;
                            if matches!(self.txn.env.find(val), Some(ConstantInfo::Ctor(_))) {
                                Some(Head {
                                    relative: false,
                                    name: val.clone(),
                                })
                            } else if val == &Name::from_components(["true"])
                                || val == &Name::from_components(["false"])
                            {
                                Some(Head {
                                    relative: false,
                                    name: Name::from_components(["Bool"]).append_core(val),
                                })
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(head_key) = constructor {
                        let mut labels = Vec::new();
                        let mut fields = Vec::new();
                        let mut names = HashSet::new();
                        for argument in arguments {
                            self.tick()?;
                            match arguments::named_argument(argument)? {
                                Some((name, value)) => {
                                    if !names.insert(name.clone()) {
                                        return Err(failure(
                                            SourceInferenceError::DuplicateNamedArgument(name),
                                        ));
                                    }
                                    labels.push(Some(name));
                                    fields.push(value);
                                }
                                None => {
                                    labels.push(None);
                                    fields.push(argument);
                                }
                            }
                        }
                        pending.push(Task::Constructor(
                            head_key,
                            Cow::Borrowed(head),
                            values.len(),
                            labels,
                            ellipsis,
                            false,
                            PatternForm::Plain,
                        ));
                        pending.extend(fields.into_iter().rev().map(Task::Visit));
                    } else {
                        if !arguments.is_empty() || ellipsis {
                            return Err(invalid());
                        }
                        let name = matching::pattern_name(head)?;
                        values.push(arena.len());
                        arena.push(Pattern::Bind(name));
                    }
                }
            }
        }
        values.pop().ok_or_else(invalid)
    }

    pub(super) fn compile_pattern_matrix(
        &mut self,
        syntax: &Syntax,
        required: &mut Vec<Name>,
        recursive_column: Option<usize>,
    ) -> Result<Syntax, NatDefinitionElabError> {
        self.compile_pattern_matrix_recording(syntax, required, recursive_column, None)
    }

    // Lean.Meta.Match.firstRefutablePattern picks a column from the first
    // surviving row. Moving the entire column keeps row priority and all
    // other columns' relative order. This matters even for nondependent
    // matches: splitting an unknown variable can block definitional reduction.
    fn select_row_major_column(
        &mut self,
        matrix: &mut Matrix<'_>,
        arena: &[Pattern<'_>],
    ) -> Result<(), NatDefinitionElabError> {
        for (index, &root) in matrix.rows[0].patterns.iter().enumerate() {
            self.tick()?;
            let mut pattern = root;
            while let Pattern::Named { pattern: inner, .. }
            | Pattern::Typed { pattern: inner, .. } = &arena[pattern]
            {
                self.tick()?;
                pattern = *inner;
            }
            if matches!(&arena[pattern], Pattern::Bind(_)) {
                continue;
            }
            if index != 0 {
                matrix.subjects[..=index].rotate_right(1);
                for row in &mut matrix.rows {
                    self.tick()?;
                    row.patterns[..=index].rotate_right(1);
                }
            }
            return Ok(());
        }
        // No refutable pattern is left in the winning row. Remaining rows
        // cannot win this branch; their independent source witnesses remain
        // required by matrixScope across the whole decision tree.
        matrix.rows.truncate(1);
        Ok(())
    }

    fn compile_pattern_matrix_recording(
        &mut self,
        syntax: &Syntax,
        required: &mut Vec<Name>,
        recursive_column: Option<usize>,
        original: Option<&Syntax>,
    ) -> Result<Syntax, NatDefinitionElabError> {
        self.compile_pattern_matrix_inner(syntax, required, recursive_column, original, false)
    }

    fn compile_pattern_matrix_inner(
        &mut self,
        syntax: &Syntax,
        required: &mut Vec<Name>,
        recursive_column: Option<usize>,
        original: Option<&Syntax>,
        allow_speculative: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let recursive_root = recursive_column.is_some();
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "pattern matrix",
        )?;
        let generalizing = matching::generalizing_annotation(&parts[1])?;
        if !generalizing && recursive_root {
            return Err(failure(SourceInferenceError::Match(
                matching::MatchError::UnsupportedGeneralization,
            )));
        }
        let matrix_id = self.alloc_matrix_id()?;
        expect_empty_null(&parts[2], "explicit motive")?;
        let discriminants = sequence(&parts[3])?;
        let alts = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "alternatives",
        )?;
        let alts = expect_null_args(&alts[0], "alternatives")?;
        if alts.is_empty() || alts.len() > 256 || discriminants.len() > 64 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        // Keep each expansion alive for the whole compilation. Both the
        // decision matrix and its independent pattern-typing witness borrow
        // these exact trees; neither re-executes a stateful macro or continues
        // reasoning about the literal that the macro replaced.
        let mut expanded_patterns = Vec::with_capacity(alts.len());
        for alt in alts {
            self.tick()?;
            let alt = expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")?;
            let expanded = self.expand_pattern_macros(&alt[1])?;
            if matches!(expanded, Cow::Owned(_)) {
                self.check_preresolved_pattern_syntax(&expanded)?;
            }
            expanded_patterns.push(expanded);
        }
        let mut arena = vec![Pattern::Bind(None)];
        let mut rows = Vec::new();
        let column_families = if allow_speculative {
            self.pattern_column_families_for_elab(&discriminants, alts)?
        } else {
            self.pattern_column_families(&discriminants)?
        };
        let finite_types =
            self.finite_pattern_columns(&discriminants, &expanded_patterns, allow_speculative)?;
        let mut finite_patterns = false;
        let mut nested_int_patterns = false;
        // Keep normalized patterns alive alongside their original typing
        // witnesses. Normalization never replaces the source-side obligation.
        let mut finite_rows = Vec::with_capacity(expanded_patterns.len());
        for expanded in &expanded_patterns {
            let (finite, expanded_fin) = self.expand_finite_pattern_row(expanded, &finite_types)?;
            finite_patterns |= expanded_fin;
            let nested = self.expand_nested_int_literal_row(
                finite.as_ref().unwrap_or(expanded),
                &column_families,
            )?;
            nested_int_patterns |= nested.is_some();
            finite_rows.push(nested.or(finite));
        }
        if original.is_some_and(|original| {
            self.equation_pattern_source == Some(std::ptr::from_ref(original).addr())
        }) || self.equation_root_rows(alts)
        {
            // When `Int` literal patterns (without `Fin` columns) were expanded
            // to `Int.ofNat`/`Int.negSucc`, expose those constructor patterns to
            // matcher/equation capture so definitions like `Int.fdiv` and
            // `Poly.isUnsatDiseq` record their matchers and equation theorems cleanly.
            let patterns = expanded_patterns
                .iter()
                .zip(&finite_rows)
                .map(|(pattern, finite)| {
                    let source = if !finite_patterns {
                        finite.as_ref().unwrap_or(pattern.as_ref())
                    } else {
                        pattern.as_ref()
                    };
                    self.copy_pattern_syntax(source)
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.equation_patterns = Some(std::sync::Arc::new(patterns));
        }
        let mut definition_rows = Vec::with_capacity(expanded_patterns.len());
        for (expanded, finite) in expanded_patterns.iter().zip(&finite_rows) {
            definition_rows.push(self.expand_definition_pattern_row(
                finite.as_ref().unwrap_or(expanded),
                &column_families,
            )?);
        }
        let definition_patterns =
            nested_int_patterns || definition_rows.iter().any(Option::is_some);
        for (((alt, expanded), finite), definition) in alts
            .iter()
            .zip(&expanded_patterns)
            .zip(&finite_rows)
            .zip(&definition_rows)
        {
            self.tick()?;
            let alt = expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")?;
            let expanded = definition.as_ref().or(finite.as_ref()).unwrap_or(expanded);
            let [row] = expect_null_args(expanded, "one pattern row")? else {
                return Err(invalid());
            };
            let columns = sequence(row)?;
            if columns.len() != discriminants.len() {
                return Err(invalid());
            }
            let start = arena.len();
            let patterns = columns
                .into_iter()
                .map(|column| self.matrix_pattern(column, &mut arena))
                .collect::<Result<Vec<_>, _>>()?;
            let mut bound = HashSet::new();
            for pattern in &arena[start..] {
                match pattern {
                    Pattern::Bind(Some(name)) => {
                        if !bound.insert(name.clone()) {
                            return Err(failure(SourceInferenceError::Match(
                                matching::MatchError::DuplicateVariable,
                            )));
                        }
                    }
                    Pattern::Named { name, eq_name, .. } => {
                        if !bound.insert(name.clone()) {
                            return Err(failure(SourceInferenceError::Match(
                                matching::MatchError::DuplicateVariable,
                            )));
                        }
                        if let Some(eq_name) = eq_name
                            && !bound.insert(eq_name.clone())
                        {
                            return Err(failure(SourceInferenceError::Match(
                                matching::MatchError::DuplicateVariable,
                            )));
                        }
                    }
                    _ => {}
                }
            }
            let witness = self.fresh_name()?;
            self.register_local_function_row(&witness)?;
            required.push(witness.clone());
            rows.push(Row {
                patterns,
                body: &alt[3],
                bindings: Vec::new(),
                type_checks: Vec::new(),
                named_pattern_columns: HashSet::new(),
                named_equalities: Vec::new(),
                matched: Vec::new(),
                witness,
            });
        }
        let mut inputs = Vec::new();
        let mut subjects = Vec::new();
        let mut eq_binders: HashMap<Name, Syntax> = HashMap::new();
        let mut consumed_eq_binders: HashSet<Name> = HashSet::new();
        // The pin elaborates the atomic discriminants of a match as written once more, before
        // its inputs (`deprecated.rs`): when one of them names a deprecated constant, the first
        // input carries them all, so that each is reported in the pin's order.
        let mut rechecked: Vec<Syntax> = if !recursive_root
            && matches!(&parts[0], Syntax::Atom { info, .. } if matches!(info, SourceInfo::Original { .. }))
            && !(discriminants.len() == 1 && self.simple_match(alts))
        {
            discriminants
                .iter()
                .filter_map(|discriminant| match discriminant {
                    Syntax::Node { args, .. } => args.get(1),
                    _ => None,
                })
                .filter(|term| super::deprecated::atomic_discriminant(term).is_some())
                .cloned()
                .collect()
        } else {
            Vec::new()
        };
        let mut deprecated = false;
        for term in &rechecked {
            deprecated |= self.names_deprecated_constant(term);
        }
        if !deprecated {
            rechecked.clear();
        }
        for discriminant in discriminants {
            let parts = expect_node(
                discriminant,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "discriminant",
            )?;
            let eq_ann = match expect_null_args(&parts[0], "discriminant equality annotation")? {
                [] => None,
                [name, colon] => {
                    matching::conditional_binding(name)?;
                    expect_atom(colon, ":", "discriminant equality colon")?;
                    if recursive_root {
                        return Err(failure(SourceInferenceError::Match(
                            matching::MatchError::UnrefinedIndices,
                        )));
                    }
                    Some(self.copy_pattern_syntax(&parts[0])?)
                }
                _ => {
                    return Err(failure(SourceInferenceError::Match(
                        matching::MatchError::InvalidPattern,
                    )));
                }
            };
            let fresh = self.matrix_name()?;
            self.record_matrix_column_owner(fresh.clone(), matrix_id, true);
            if self.traces.enabled() {
                self.trace_pattern_inputs.insert(fresh.clone());
            }
            if let Some(eq_ann) = eq_ann {
                eq_binders.insert(fresh.clone(), eq_ann);
            }
            // Retain every original expression, even a wildcard-only column.
            // Every column has a private identity, including global constants.
            // Elimination follows exact local aliases when abstracting motives;
            // the original expression still occurs in precisely this binding.
            subjects.push(fresh.clone());
            inputs.push((fresh, self.copy_pattern_syntax(&parts[1])?));
        }
        if !rechecked.is_empty()
            && let Some((_, first)) = inputs.first_mut()
        {
            let value = std::mem::replace(first, Syntax::Missing);
            *first = Syntax::node(
                parser_kind(&["Term", super::deprecated::RECHECK]),
                vec![null(rechecked), value],
            );
        }
        // A match as written is typed as the pin types its patterns once every input is bound
        // (`pattern_typing`); the bodies play no part, so only the pattern rows are kept.
        if !recursive_root
            && eq_binders.is_empty()
            && (definition_patterns
                || matches!(&parts[0], Syntax::Atom { info, .. } if matches!(info, SourceInfo::Original { .. })))
            && let Some((last, _)) = inputs.last()
        {
            let mut patterns = Vec::new();
            for (alt, expanded) in alts.iter().zip(&expanded_patterns) {
                self.tick()?;
                let parts =
                    expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")?;
                let pattern = self.copy_pattern_syntax(expanded)?;
                patterns.push(Syntax::node(
                    parser_kind(&["Term", "matchAlt"]),
                    vec![parts[0].clone(), pattern, parts[2].clone(), wildcard()],
                ));
            }
            self.pattern_typing_checks.insert(
                last.clone(),
                (
                    inputs.iter().map(|(name, _)| name.clone()).collect(),
                    patterns,
                ),
            );
        }
        // Structural selection changes the decision-tree split, not argument
        // order or row priority. Original inputs retain their checked bindings.
        let root_column = recursive_column.unwrap_or(0);
        if root_column != 0 {
            if root_column >= subjects.len() {
                return Err(invalid());
            }
            subjects.swap(0, root_column);
            for row in &mut rows {
                self.tick()?;
                row.patterns.swap(0, root_column);
            }
        }
        let row_major = self.txn.options.get_bool(
            &Name::from_components(["backward", "match", "rowMajor"]),
            true,
        );
        enum Task<'a> {
            Build(Matrix<'a>),
            Finish(Name, Vec<Alternative>, usize, bool),
            Literal(Syntax, usize),
            TypeHint(Name, &'a Syntax),
        }
        let mut pending = vec![Task::Build(Matrix {
            subjects,
            rows,
            recursive_root,
        })];
        let mut built = Vec::new();
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::TypeHint(subject, hint_type) => {
                    let body = built.pop().ok_or_else(invalid)?;
                    built.push(Syntax::node(
                        parser_kind(&["Term", "matrixTypeHint"]),
                        vec![
                            identifier(subject),
                            self.copy_pattern_syntax(hint_type)?,
                            body,
                        ],
                    ));
                }
                Task::Literal(test, start) => {
                    let bodies = built.split_off(start);
                    if bodies.len() != 2 {
                        return Err(invalid());
                    }
                    let alternatives = ["true", "false"]
                        .into_iter()
                        .zip(bodies)
                        .map(|(name, body)| {
                            Syntax::node(
                                parser_kind(&["Term", "matchAlt"]),
                                vec![
                                    atom("|"),
                                    null(vec![null(vec![identifier(Name::from_components([
                                        "Bool", name,
                                    ]))])]),
                                    atom("=>"),
                                    body,
                                ],
                            )
                        })
                        .collect();
                    let generalizing_arg = if generalizing {
                        null(vec![])
                    } else {
                        self.copy_pattern_syntax(&parts[1])?
                    };
                    built.push(Syntax::node(
                        parser_kind(&["Term", "matchMatrix"]),
                        vec![
                            atom("match"),
                            generalizing_arg,
                            null(vec![]),
                            null(vec![Syntax::node(
                                parser_kind(&["Term", "matchDiscr"]),
                                vec![null(vec![]), test],
                            )]),
                            atom("with"),
                            Syntax::node(
                                parser_kind(&["Term", "matchAlts"]),
                                vec![null(alternatives)],
                            ),
                        ],
                    ));
                }
                Task::Finish(subject, alternatives, start, root) => {
                    let bodies = built.split_off(start);
                    let alternatives = alternatives
                        .into_iter()
                        .zip(bodies)
                        .map(|(alt, mut body)| {
                            self.tick()?;
                            if root {
                                // Re-evaluate other columns in the generalized
                                // recursive branch, not in the captured caller.
                                for (name, value) in inputs.iter().rev() {
                                    body =
                                        bind(name.clone(), self.copy_pattern_syntax(value)?, body);
                                }
                            }
                            Ok(Syntax::node(
                                parser_kind(&["Term", "matchAlt"]),
                                vec![
                                    atom("|"),
                                    null(vec![null(vec![alt.pattern])]),
                                    atom("=>"),
                                    body,
                                ],
                            ))
                        })
                        .collect::<Result<_, NatDefinitionElabError>>()?;
                    let (eq_annotation, discriminant) = if root {
                        (null(vec![]), inputs[root_column].1.clone())
                    } else if let Some(eq_ann) = eq_binders.get(&subject)
                        && let Some((_, orig)) = inputs.iter().find(|(n, _)| n == &subject)
                    {
                        consumed_eq_binders.insert(subject.clone());
                        (
                            self.copy_pattern_syntax(eq_ann)?,
                            self.copy_pattern_syntax(orig)?,
                        )
                    } else {
                        (null(vec![]), identifier(subject))
                    };
                    let generalizing_arg = if generalizing {
                        null(vec![])
                    } else {
                        self.copy_pattern_syntax(&parts[1])?
                    };
                    built.push(Syntax::node(
                        parser_kind(&["Term", "matchMatrix"]),
                        vec![
                            atom("match"),
                            generalizing_arg,
                            null(vec![]),
                            null(vec![Syntax::node(
                                parser_kind(&["Term", "matchDiscr"]),
                                vec![eq_annotation, discriminant],
                            )]),
                            atom("with"),
                            Syntax::node(
                                parser_kind(&["Term", "matchAlts"]),
                                vec![null(alternatives)],
                            ),
                        ],
                    ));
                }
                Task::Build(mut matrix) => {
                    if matrix.rows.is_empty() {
                        let subject = matrix.subjects.first().ok_or_else(invalid)?;
                        built.push(if finite_patterns {
                            coverage::empty_case(&matrix.subjects)
                        } else {
                            coverage::missing_case(subject.clone())
                        });
                        continue;
                    }
                    if matrix.subjects.is_empty() {
                        let row = matrix.rows.remove(0);
                        self.remember_matched_columns(&row.witness, &row.matched, row.body);
                        let mut body = self.copy_pattern_syntax(row.body)?;
                        body = Syntax::node(
                            parser_kind(&["Term", "matrixBranch"]),
                            vec![identifier(row.witness), body],
                        );
                        for (eq_name, alias_name, pattern_syntax) in
                            row.named_equalities.into_iter().rev()
                        {
                            self.tick()?;
                            let rhs = self.named_equality_rhs_syntax(pattern_syntax)?;
                            body = Syntax::node(
                                parser_kind(&["Term", "matrixNamedEq"]),
                                vec![identifier(eq_name), identifier(alias_name), rhs, body],
                            );
                        }
                        for (subject, type_) in row.type_checks.into_iter().rev() {
                            self.tick()?;
                            body = Syntax::node(
                                parser_kind(&["Term", "matrixTypeCheck"]),
                                vec![identifier(subject), self.copy_pattern_syntax(type_)?, body],
                            );
                        }
                        // Subjects are private numeric names, so introducing
                        // source aliases is simultaneous even for swapped names.
                        for (name, subject) in row.bindings.into_iter().rev() {
                            self.tick()?;
                            let kind = if row.named_pattern_columns.contains(&subject) {
                                "matrixAliasWithEquality"
                            } else {
                                "matrixAlias"
                            };
                            body = Syntax::node(
                                parser_kind(&["Term", kind]),
                                vec![identifier(name), identifier(subject), body],
                            );
                        }
                        built.push(body);
                        continue;
                    }
                    if row_major && !matrix.recursive_root {
                        self.select_row_major_column(&mut matrix, &arena)?;
                    }
                    let subject = matrix.subjects.remove(0);
                    let type_hint = self.bind_named_matrix_column(&mut matrix, &subject, &arena)?;
                    if let Some(hint_type) = type_hint
                        && !matrix.recursive_root
                    {
                        pending.push(Task::TypeHint(subject.clone(), hint_type));
                    }
                    if let Some((test, hit, miss)) =
                        self.literal_matrix_split(&mut matrix, &subject, &mut arena)?
                    {
                        pending.push(Task::Literal(test, built.len()));
                        pending.push(Task::Build(miss));
                        pending.push(Task::Build(hit));
                        continue;
                    }
                    // Relative and qualified spellings may denote one head.
                    // Resolve only against explicit admitted constructors in
                    // this column; use the qualified spelling in the generated
                    // match so a foreign family's pattern is never erased.
                    let explicit: Vec<_> = matrix
                        .rows
                        .iter()
                        .filter_map(|row| {
                            let Pattern::Constructor(c) = &arena[row.patterns[0]] else {
                                return None;
                            };
                            if c.head.relative {
                                return None;
                            }
                            match self.txn.env.find(&c.head.name) {
                                Some(ConstantInfo::Ctor(ctor)) => {
                                    Some((c.head.clone(), ctor.induct.clone()))
                                }
                                _ => None,
                            }
                        })
                        .collect();
                    let mut canonical = HashMap::new();
                    for row in &matrix.rows {
                        self.tick()?;
                        let Pattern::Constructor(c) = &arena[row.patterns[0]] else {
                            continue;
                        };
                        let mut head = c.head.clone();
                        if head.relative {
                            for (candidate, family) in &explicit {
                                self.tick()?;
                                if family.append_core(&c.head.name) == candidate.name
                                    || c.head.name.is_anonymous()
                                        && matches!(self.txn.env.find(family), Some(ConstantInfo::Induct(info)) if info.ctors.len() == 1)
                                {
                                    if !head.relative && head != *candidate {
                                        return Err(invalid());
                                    }
                                    head = candidate.clone();
                                }
                            }
                        }
                        canonical.insert(c.head.clone(), head);
                    }
                    let mut heads = Vec::new();
                    let mut has_fallback = false;
                    for row in &matrix.rows {
                        self.tick()?;
                        has_fallback |= matches!(&arena[row.patterns[0]], Pattern::Bind(_));
                        if let Pattern::Constructor(constructor) = &arena[row.patterns[0]]
                            && !heads.iter().any(|h: &usize| matches!(&arena[*h], Pattern::Constructor(c) if canonical[&c.head] == canonical[&constructor.head]))
                        { heads.push(row.patterns[0]); }
                    }
                    if heads.is_empty() {
                        if matrix.recursive_root {
                            return Err(failure(SourceInferenceError::Recursion(
                                recursion::RecursionError::RootMatchRequired,
                            )));
                        }
                        for row in &mut matrix.rows {
                            if let Pattern::Bind(Some(name)) = &arena[row.patterns.remove(0)] {
                                row.bindings.push((name.clone(), subject.clone()));
                            }
                        }
                        pending.push(Task::Build(matrix));
                        continue;
                    }
                    let needs_fallback = (has_fallback || finite_patterns)
                        && !self.matrix_constructors_exhaustive(&heads, &arena, &canonical)?;
                    let mut branches = Vec::new();
                    let mut alternatives = Vec::new();
                    for pattern in heads {
                        let Pattern::Constructor(constructor) = &arena[pattern] else {
                            unreachable!()
                        };
                        let named = matrix.rows.iter().any(|row| {
                            matches!(&arena[row.patterns[0]], Pattern::Constructor(other)
                                if canonical[&other.head] == canonical[&constructor.head]
                                    && (other.record || other.labels.iter().any(Option::is_some)))
                        });
                        // A pattern without `..` fixes the head's arity in this column, and one
                        // with `..` may write a prefix of it. When every pattern of the head
                        // ends in `..`, the longest prefix is split here and the generated
                        // pattern keeps `..`, so the typed backend supplies the rest.
                        let mut exact = None;
                        let mut slots = Vec::new();
                        let mut layouts = HashMap::new();
                        for row in &matrix.rows {
                            self.tick()?;
                            if let Pattern::Constructor(other) = &arena[row.patterns[0]]
                                && canonical[&other.head] == canonical[&constructor.head]
                            {
                                let mut layout = Vec::new();
                                for slot in arguments::slots(&other.labels) {
                                    self.tick()?;
                                    let index = match slots.iter().position(|known| *known == slot)
                                    {
                                        Some(index) => index,
                                        None => {
                                            let index = slots.len();
                                            slots.push(slot);
                                            index
                                        }
                                    };
                                    layout.push(index);
                                }
                                layouts.insert(row.patterns[0], layout);
                                if !named && !other.ellipsis {
                                    if exact.is_some_and(|arity| arity != other.fields.len()) {
                                        return Err(invalid());
                                    }
                                    exact = Some(other.fields.len());
                                }
                            }
                        }
                        if exact.is_some_and(|arity| arity < slots.len()) {
                            return Err(invalid());
                        }
                        if slots.len() > 256 {
                            return Err(failure(SourceInferenceError::ResourceLimit));
                        }
                        let mut fields = Vec::with_capacity(slots.len());
                        for _ in 0..slots.len() {
                            let field = self.matrix_name()?;
                            self.record_matrix_column_owner(field.clone(), matrix_id, false);
                            fields.push(field);
                        }
                        let mut rows = Vec::new();
                        for row in &matrix.rows {
                            self.tick()?;
                            let mut copy = row.clone();
                            match &arena[copy.patterns.remove(0)] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    let mut columns = vec![0; fields.len()];
                                    for (field, column) in
                                        other.fields.iter().zip(&layouts[&row.patterns[0]])
                                    {
                                        columns[*column] = *field;
                                    }
                                    copy.patterns.splice(..0, columns);
                                    copy.matched.push(subject.clone());
                                }
                                Pattern::Constructor(_) => continue,
                                Pattern::Literal(_)
                                | Pattern::Named { .. }
                                | Pattern::Typed { .. } => {
                                    return Err(invalid());
                                }
                                Pattern::Bind(name) => {
                                    if let Some(name) = name {
                                        copy.bindings.push((name.clone(), subject.clone()));
                                    }
                                    copy.patterns
                                        .splice(..0, std::iter::repeat_n(0, fields.len()));
                                    copy.matched.extend(fields.iter().cloned());
                                }
                            }
                            if copy.named_pattern_columns.contains(&subject) {
                                for field in &fields {
                                    self.tick()?;
                                    copy.named_pattern_columns.insert(field.clone());
                                }
                            }
                            rows.push(copy);
                        }
                        let mut subjects = fields.clone();
                        subjects.extend(matrix.subjects.iter().cloned());
                        let resolved = &canonical[&constructor.head];
                        let head = if constructor.record {
                            anonymous_head()
                        } else if resolved.relative {
                            self.copy_pattern_syntax(&constructor.syntax)?
                        } else {
                            // This name was resolved against the admitted
                            // environment already. Preserve that identity on
                            // re-entry: an enclosing namespace may contain a
                            // different declaration with the same suffix.
                            let name =
                                if self.source_scope.user_name(&resolved.name) != resolved.name {
                                    // A current-module private core name is
                                    // already exact. `_root_` is a source prefix;
                                    // putting it before an internal numeric name
                                    // would make that identity unrecognizable.
                                    resolved.name.clone()
                                } else {
                                    Name::from_components(["_root_"]).append_core(&resolved.name)
                                };
                            identifier(name)
                        };
                        let all_offset = !named
                            && exact == Some(1)
                            && fields.len() == 1
                            && resolved.name == Name::from_components(["Nat", "succ"])
                            && matrix.rows.iter().any(|row| {
                                matches!(&arena[row.patterns[0]], Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head])
                            })
                            && matrix.rows.iter().all(|row| match &arena[row.patterns[0]] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    other.form == PatternForm::NatOffset
                                }
                                _ => true,
                            });
                        let all_offset_zero = !named
                            && exact == Some(0)
                            && fields.is_empty()
                            && resolved.name == Name::from_components(["Nat", "zero"])
                            && matrix.rows.iter().any(|row| {
                                matches!(&arena[row.patterns[0]], Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head])
                            })
                            && matrix.rows.iter().all(|row| match &arena[row.patterns[0]] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    other.form == PatternForm::NatOffset
                                }
                                _ => true,
                            });
                        let all_int_lit_zero = !named
                            && exact == Some(0)
                            && fields.is_empty()
                            && resolved.name == Name::from_components(["Nat", "zero"])
                            && matrix.rows.iter().any(|row| {
                                matches!(&arena[row.patterns[0]], Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head])
                            })
                            && matrix.rows.iter().all(|row| match &arena[row.patterns[0]] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    other.form == PatternForm::IntLitZero
                                }
                                _ => true,
                            });
                        let is_int_lit_zero_ctor = |other: &Constructor<'_>| {
                            matches!(
                                other.fields.as_slice(),
                                &[field] if matches!(
                                    &arena[field],
                                    Pattern::Constructor(inner)
                                        if inner.form == PatternForm::IntLitZero
                                )
                            )
                        };
                        let all_int_nat_cast = !named
                            && exact == Some(1)
                            && fields.len() == 1
                            && resolved.name == Name::from_components(["Int", "ofNat"])
                            && matrix.rows.iter().any(|row| {
                                matches!(&arena[row.patterns[0]], Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head]
                                        && other.form == PatternForm::IntNatCast)
                            })
                            && matrix.rows.iter().all(|row| match &arena[row.patterns[0]] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    other.form == PatternForm::IntNatCast
                                        || is_int_lit_zero_ctor(other)
                                }
                                _ => true,
                            });
                        let all_int_neg_nat_cast = !named
                            && exact == Some(1)
                            && fields.len() == 1
                            && resolved.name == Name::from_components(["Int", "negSucc"])
                            && matrix.rows.iter().all(|row| match &arena[row.patterns[0]] {
                                Pattern::Constructor(other)
                                    if canonical[&other.head] == canonical[&constructor.head] =>
                                {
                                    other.form == PatternForm::IntNegNatCast
                                }
                                _ => true,
                            });
                        let pattern = if all_offset {
                            Syntax::node(
                                parser_kind(&["Term", "flnOffsetSucc"]),
                                vec![identifier(fields[0].clone())],
                            )
                        } else if all_offset_zero {
                            Syntax::node(parser_kind(&["Term", "flnLitZero"]), Vec::new())
                        } else if all_int_lit_zero {
                            Syntax::node(parser_kind(&["Term", "flnIntLitZero"]), Vec::new())
                        } else if all_int_nat_cast {
                            Syntax::node(
                                parser_kind(&["Term", "flnIntNatCast"]),
                                vec![identifier(fields[0].clone())],
                            )
                        } else if all_int_neg_nat_cast {
                            Syntax::node(
                                parser_kind(&["Term", "flnIntNegNatCast"]),
                                vec![identifier(fields[0].clone())],
                            )
                        } else if named {
                            // Each row retains its argument layout. Only the ordinary typed
                            // matcher can resolve `.mk`, validate labels, and identify columns
                            // that select one field through different named/positional layouts.
                            let mut rows = Vec::new();
                            for row in &matrix.rows {
                                self.tick()?;
                                let Pattern::Constructor(other) = &arena[row.patterns[0]] else {
                                    continue;
                                };
                                if canonical[&other.head] != canonical[&constructor.head] {
                                    continue;
                                }
                                let mut args: Vec<_> = other
                                    .labels
                                    .iter()
                                    .zip(&layouts[&row.patterns[0]])
                                    .map(|(label, column)| {
                                        arguments::argument(
                                            label,
                                            identifier(fields[*column].clone()),
                                        )
                                    })
                                    .collect();
                                if other.ellipsis {
                                    args.push(ellipsis());
                                }
                                rows.push(if other.record {
                                    let record =
                                        records::parts(&other.syntax)?.ok_or_else(invalid)?;
                                    let mut annotation = record
                                        .annotation
                                        .map(|syntax| self.copy_pattern_syntax(syntax))
                                        .transpose()?;
                                    if let Some(mut type_) = annotation.take() {
                                        // Pattern columns are private until the row's body. An
                                        // annotation still sees their written aliases, including
                                        // those of the columns a row-major split leaves pending.
                                        let waiting = row.patterns[1..]
                                            .iter()
                                            .zip(&matrix.subjects)
                                            .filter_map(|(pattern, subject)| {
                                                match &arena[*pattern] {
                                                    Pattern::Bind(Some(name)) => {
                                                        Some((name, subject))
                                                    }
                                                    _ => None,
                                                }
                                            });
                                        let bound = row
                                            .bindings
                                            .iter()
                                            .map(|(name, subject)| (name, subject));
                                        for (name, subject) in bound.chain(waiting) {
                                            self.tick()?;
                                            type_ = Syntax::node(
                                                parser_kind(&["Term", "matrixAlias"]),
                                                vec![
                                                    identifier(name.clone()),
                                                    identifier(subject.clone()),
                                                    type_,
                                                ],
                                            );
                                        }
                                        annotation = Some(type_);
                                    }
                                    Syntax::node(
                                        parser_kind(&["Term", "matrixRecordLayout"]),
                                        vec![null(args), null(annotation.into_iter().collect())],
                                    )
                                } else {
                                    null(args)
                                });
                            }
                            Syntax::node(
                                parser_kind(&["Term", "matrixCtorPattern"]),
                                vec![head, null(rows)],
                            )
                        } else {
                            let mut arguments: Vec<_> =
                                fields.into_iter().map(identifier).collect();
                            if exact.is_none() {
                                arguments.push(ellipsis());
                            }
                            if arguments.is_empty() {
                                head
                            } else {
                                Syntax::node(
                                    parser_kind(&["Term", "app"]),
                                    vec![head, null(arguments)],
                                )
                            }
                        };
                        alternatives.push(Alternative { pattern });
                        branches.push(Matrix {
                            subjects,
                            rows,
                            recursive_root: false,
                        });
                    }
                    // Catchall rows already participate, in source order, in
                    // every explicit constructor branch. When those branches
                    // cover the family there is no additional input on which
                    // to run the catchall-only submatrix. Compiling it anyway
                    // can invent a coverage failure in a later literal column
                    // (notably when structural recursion reorders columns).
                    // Keep every row's required elaboration witness: dropping
                    // an unreachable fallback must not hide an invalid body.
                    let mut fallback = Vec::new();
                    if needs_fallback {
                        for row in matrix.rows {
                            self.tick()?;
                            if let Pattern::Bind(name) = &arena[row.patterns[0]] {
                                let mut copy = row.clone();
                                copy.patterns.remove(0);
                                if let Some(name) = name {
                                    copy.bindings.push((name.clone(), subject.clone()));
                                }
                                fallback.push(copy);
                            }
                        }
                    }
                    if !fallback.is_empty() || (finite_patterns && needs_fallback) {
                        alternatives.push(Alternative {
                            pattern: wildcard(),
                        });
                        let subjects = if fallback.is_empty() {
                            std::iter::once(subject.clone())
                                .chain(matrix.subjects)
                                .collect()
                        } else {
                            matrix.subjects
                        };
                        branches.push(Matrix {
                            recursive_root: false,
                            subjects,
                            rows: fallback,
                        });
                    }
                    pending.push(Task::Finish(
                        subject,
                        alternatives,
                        built.len(),
                        matrix.recursive_root,
                    ));
                    pending.extend(branches.into_iter().rev().map(Task::Build));
                }
            }
        }
        for subject in eq_binders.keys() {
            if !consumed_eq_binders.contains(subject) {
                return Err(invalid());
            }
        }
        let mut result = built.pop().ok_or_else(invalid)?;
        if !recursive_root {
            for (name, value) in inputs.into_iter().rev() {
                if consumed_eq_binders.contains(&name)
                    && !self.syntax_mentions_ident(&result, &name)?
                {
                    continue;
                }
                result = bind(name, value, result);
            }
        }
        Ok(result)
    }

    fn syntax_mentions_ident(
        &mut self,
        syntax: &Syntax,
        target: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut stack = vec![syntax];
        while let Some(node) = stack.pop() {
            self.tick()?;
            match node {
                Syntax::Ident { val, .. } if val == target => return Ok(true),
                Syntax::Node { args, .. } => stack.extend(args.iter()),
                _ => {}
            }
        }
        Ok(false)
    }

    /// Lower a generated pattern conditional at its construction site. Its
    /// branch bodies have already been processed by the do worklist, so do not
    /// walk or expand them again. The ordinary matrix compiler and coverage
    /// witnesses remain authoritative for the new match.
    pub(super) fn lower_do_pattern_match(
        &mut self,
        mut syntax: Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        self.tick()?;
        if let Syntax::Node { args, .. } = &mut syntax
            && let Some(slot) = args.get_mut(1)
            && matches!(slot, Syntax::Node { args, .. } if args.is_empty())
        {
            *slot = matching::do_match_mark();
        }
        // The ordinary flat-match checker already owns exhaustive constructor
        // arms and discriminant equality binders. Use the identical selection
        // as the surrounding pattern walk, rather than forcing those matches
        // through a matrix pass that cannot preserve named equalities yet.
        if !self.complex_pattern_match(&syntax)? {
            return Ok(syntax);
        }
        let mut required = Vec::new();
        let body = self.compile_pattern_matrix(&syntax, &mut required, None)?;
        Ok(if required.is_empty() {
            body
        } else {
            Syntax::node(
                parser_kind(&["Term", "matrixScope"]),
                vec![null(required.into_iter().map(identifier).collect()), body],
            )
        })
    }

    /// Rebuild once, inside out. Ordinary flat matches are not cloned or changed.
    /// `| p₁ | p₂ => rhs` as `| p₁ => rhs` and `| p₂ => rhs`: the pin's `expandMatchAlt`
    /// (vendored Lean/Elab/BindersUtil.lean), which its term and do `match` apply to their
    /// alternatives before elaborating them, as its equations do through `expandEqnsIntoMatch`.
    /// Each copy keeps the same right-hand side. A name one group binds and another does not is
    /// then simply unbound in that copy, as at the pin.
    pub(super) fn expand_match_alternatives<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Cow<'a, Syntax>, NatDefinitionElabError> {
        let mut scan = vec![syntax];
        let mut needed = false;
        while let Some(node) = scan.pop() {
            self.tick()?;
            if overload::syntax_alternatives(node).is_some()
                || node.kind() == Some(&parser_kind(&["Term", "binderTactic"]))
            {
                continue;
            }
            if alternative_groups(node) > 1 {
                needed = true;
                break;
            }
            if let Syntax::Node { args, .. } = node {
                scan.extend(args);
            }
        }
        if !needed {
            return Ok(Cow::Borrowed(syntax));
        }
        enum Task<'a> {
            Visit(&'a Syntax),
            Build(&'a Syntax, usize),
        }
        let null = Name::from_components(["null"]);
        let mut tasks = vec![Task::Visit(syntax)];
        let mut built: Vec<Syntax> = Vec::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Visit(node)
                    if overload::syntax_alternatives(node).is_some()
                        || node.kind() == Some(&parser_kind(&["Term", "binderTactic"])) =>
                {
                    built.push(self.copy_pattern_syntax(node)?);
                }
                Task::Visit(node @ Syntax::Node { args, .. }) => {
                    tasks.push(Task::Build(node, built.len()));
                    tasks.extend(args.iter().rev().map(Task::Visit));
                }
                Task::Visit(leaf) => built.push(leaf.clone()),
                Task::Build(Syntax::Node { info, kind, .. }, start) => {
                    let mut args = built.split_off(start);
                    // Alternatives live in the `null` node of their `matchAlts`.
                    if *kind == null && args.iter().any(|arg| alternative_groups(arg) > 1) {
                        args = args.into_iter().flat_map(split_alternative).collect();
                    }
                    built.push(Syntax::Node {
                        info: *info,
                        kind: kind.clone(),
                        args,
                    });
                }
                Task::Build(..) => unreachable!("only nodes are built"),
            }
        }
        built
            .pop()
            .map(Cow::Owned)
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    pub(super) fn lower_pattern_matrices<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Cow<'a, Syntax>, NatDefinitionElabError> {
        // Preparation can execute pattern macros and emit diagnostics. Each
        // parser alternative gets this pass inside its own speculative Context,
        // including choices returned by an imported macro expansion.
        if overload::syntax_alternatives(syntax).is_some() {
            return Ok(Cow::Borrowed(syntax));
        }
        if let Some(marked) = self.mark_equation_source(syntax)? {
            return Ok(Cow::Owned(
                self.lower_pattern_matrices(&marked)?.into_owned(),
            ));
        }
        // A declaration by equations is its `letIdDecl` first, as the pin expands it before its
        // `let` elaborates; the scan below reads every `let rec` declaration as one.
        if let Some(expanded) = self.expand_let_equations(syntax)? {
            return Ok(Cow::Owned(
                self.lower_pattern_matrices(&expanded)?.into_owned(),
            ));
        }
        let mut scan = vec![syntax];
        let mut needed = false;
        let mut mutation = false;
        let mut nested = false;
        let mut loops = false;
        let mut local_roots = HashSet::new();
        while let Some(node) = scan.pop() {
            self.tick()?;
            // Everything that is looked for is a node.
            if !matches!(node, Syntax::Node { .. }) {
                continue;
            }
            if node.kind() == Some(&parser_kind(&["Term", "localRecValue"]))
                || node.kind() == Some(&parser_kind(&["Term", "binderTactic"]))
                || super::syntax_quot::is_quotation_syntax(node)
                || overload::syntax_alternatives(node).is_some()
            {
                continue;
            }
            mutation |= do_notation::is_mutation(node);
            nested |= node.kind() == Some(&parser_kind(&["Term", "nestedAction"]));
            loops |= do_notation::is_while_loop(node) || do_notation::is_compound_loop(node);
            needed |= self.complex_pattern_match(node)?
                || pattern_function(node)
                || diagnostics::is_diagnostic(node)
                || collections::is_notation(node)
                || cdot::is_cdot(node)
                || binders::is_exists(node)
                || binders::is_binder_predicate(node)
                || node.kind() == Some(&parser_kind(&["Term", "binderDefault"]))
                || record_terms::is_field_notation(node)
                || self.fun_patterns(node)?
                || node
                    .kind()
                    .is_some_and(|kind| crate::is_spelled(kind, &["term‹_›"]))
                || node
                    .kind()
                    .is_some_and(|kind| crate::is_spelled(kind, &["BitVec", "term__#__"]))
                || node
                    .kind()
                    .is_some_and(|kind| crate::is_spelled(kind, &["termIfLet"]))
                || let_pattern(node)
                || node
                    .kind()
                    .is_some_and(|kind| crate::is_spelled(kind, &["Lean", "term_Matches_|"]))
                || node.kind() == Some(&parser_kind(&["Term", "structInstFieldEqns"]))
                || node.kind() == Some(&parser_kind(&["Term", "do"]))
                || do_notation::is_term_block(node)
                || pipeline_parts(node).is_some()
                || sequence_parts(node).is_some();
            if let Syntax::Node { kind, args, .. } = node {
                if kind == &parser_kind(&["Term", "letrec"]) {
                    let binding = self.let_parts(kind, args)?;
                    let root = self.recursive_lambda_body(binding.value)?;
                    local_roots.insert(std::ptr::from_ref(root));
                }
                scan.extend(args);
            }
        }
        // `while`, and a `for` over a pattern or several collections, are their plain `for` loop
        // first: the pin's macros expand before the element elaborates.
        if loops {
            let expanded = self.expand_loop_macros(syntax)?;
            return Ok(Cow::Owned(
                self.lower_pattern_matrices(&expanded)?.into_owned(),
            ));
        }
        // `(← e)` becomes `let x ← e` before its element first, as the pin expands an element's
        // nested actions before elaborating it; a reassignment's action is then the mutation's.
        if nested && let Some(lifted) = self.lift_nested_actions(syntax)? {
            return Ok(Cow::Owned(
                self.lower_pattern_matrices(&lifted)?.into_owned(),
            ));
        }
        if mutation {
            // `let mut` and reassignment become immutable `do` first; the result has none left.
            let rewritten = self.eliminate_do_mutation(syntax)?;
            return Ok(Cow::Owned(
                self.lower_pattern_matrices(&rewritten)?.into_owned(),
            ));
        }
        if !needed {
            return Ok(Cow::Borrowed(syntax));
        }
        let mut root = syntax;
        while let Some(inner) = parenthesized_inner(root)? {
            self.tick()?;
            root = inner;
        }
        enum Task<'a> {
            Visit(&'a Syntax, bool),
            Node(&'a Syntax, usize, bool),
        }
        let alternative_kind = parser_kind(&["Term", "matchAlt"]);
        let mut tasks = vec![Task::Visit(syntax, false)];
        let mut built = Vec::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Visit(node, _)
                    if node.kind() == Some(&parser_kind(&["Term", "localRecValue"]))
                        || node.kind() == Some(&parser_kind(&["Term", "binderTactic"]))
                        || super::syntax_quot::is_quotation_syntax(node)
                        || overload::syntax_alternatives(node).is_some() =>
                {
                    built.push(self.copy_pattern_syntax(node)?);
                }
                Task::Visit(node @ Syntax::Node { kind, args, .. }, pattern) => {
                    tasks.push(Task::Node(node, built.len(), pattern));
                    for (index, argument) in args.iter().enumerate().rev() {
                        self.tick()?;
                        let pattern = if kind == &alternative_kind
                            || kind == &parser_kind(&["Term", "doIfLet"])
                        {
                            index == 1
                        } else if kind == &Name::from_components(["termIfLet"])
                            || kind == &Name::from_components(["Lean", "term_Matches_|"])
                        {
                            index == 2
                        } else if kind == &parser_kind(&["Term", "doPatDecl"])
                            || kind == &parser_kind(&["Term", "letPatDecl"])
                        {
                            pattern || index == 0
                        } else if kind == &parser_kind(&["Term", "doLetElse"]) {
                            index == 3
                        } else if kind == &parser_kind(&["Term", "typeAscription"]) {
                            pattern && index == 1
                        } else {
                            pattern
                        };
                        tasks.push(Task::Visit(argument, pattern));
                    }
                }
                Task::Visit(leaf, _) => built.push(leaf.clone()),
                Task::Node(original @ Syntax::Node { info, kind, .. }, start, pattern) => {
                    let node = Syntax::Node {
                        info: *info,
                        kind: kind.clone(),
                        args: built.split_off(start),
                    };
                    // `·` first: collection notation would turn a tuple into `Prod.mk`.
                    let node = self.expand_cdot_node(node, pattern)?;
                    let node = self.expand_diagnostic_node(node, original, pattern)?;
                    let node = self.expand_collection_node(node, pattern)?;
                    let node = self.expand_do_node(node, pattern)?;
                    let node = self.expand_binder_predicate_node(node, pattern)?;
                    let node = self.expand_optional_binder_node(node, pattern, false)?;
                    let node = self.expand_exists_node(node, pattern)?;
                    let node = self.expand_record_field_node(node, pattern)?;
                    let node = self.expand_offset_pattern(node, pattern)?;
                    let node = self.expand_fun_patterns(node, original, pattern)?;
                    let node = expand_field_equations(node, pattern);
                    let node = expand_assumption(node, pattern);
                    let node = expand_bitvec_literal(node);
                    let node = expand_if_let(node, pattern);
                    let (node, have_pat_wrapper) = expand_let_pattern(self, node, pattern)?;
                    let node = expand_matches(node, pattern);
                    let node = expand_pipeline(node, pattern);
                    let node = expand_sequence(node, pattern);
                    let mut required = Vec::new();
                    let node = if local_roots.contains(&std::ptr::from_ref(original))
                        && self.complex_pattern_match(&node)?
                        && !self.has_unresolved_dot_definition_pattern(&node)?
                        && !self.has_unresolved_coercion_pattern(&node)?
                        && !self.has_unresolved_literal_pattern(&node)?
                    {
                        // Keep all bodies inside this owned syntax tree. The
                        // term driver can borrow and retry them on its heap
                        // worklist, without recursive host calls or leaking an
                        // arena. Header identities and typing are resolved only
                        // when the local definition is actually elaborated.
                        self.local_recursive_matrices(node)?
                    } else if pattern_function(&node) {
                        self.compile_pattern_function(node, original)?
                    } else if self.complex_pattern_match(&node)?
                        && !self.should_defer_for_inline_matcher(&node, original)
                        && (std::ptr::eq(original, root)
                            || (!self.has_unresolved_dot_definition_pattern(&node)?
                                && !self.has_unresolved_coercion_pattern(&node)?
                                && !self.has_unresolved_literal_pattern(&node)?))
                    {
                        let column = if std::ptr::eq(original, root) {
                            self.recursion.as_mut().filter(|r| r.pending).map(|r| {
                                r.matrix = true;
                                r.column
                            })
                        } else {
                            None
                        };
                        self.compile_pattern_matrix_inner(
                            &node,
                            &mut required,
                            column,
                            Some(original),
                            std::ptr::eq(original, root),
                        )?
                    } else {
                        node
                    };
                    // Coverage belongs to this match's actual elaboration, not
                    // to an unchosen tactic alternative elsewhere in the term.
                    let node = if required.is_empty() {
                        node
                    } else {
                        Syntax::node(
                            parser_kind(&["Term", "matrixScope"]),
                            vec![null(required.into_iter().map(identifier).collect()), node],
                        )
                    };
                    let node = match have_pat_wrapper {
                        Some((disc_name, type_spec, value)) => {
                            bind_have(disc_name, type_spec, value, node)
                        }
                        None => node,
                    };
                    built.push(node);
                }
                _ => unreachable!(),
            }
        }
        Ok(Cow::Owned(built.pop().expect("rewritten root")))
    }

    /// The original matrix, ordinary decision tree, then one tree per possible
    /// root column. Trees are only candidate syntax: each selected body still
    /// passes the ordinary coverage, termination, type, and kernel checks.
    /// An impossible structural split is retained as a missing candidate, not
    /// turned into a failure in an unchosen tactic branch.
    fn local_recursive_matrices(&mut self, node: Syntax) -> Result<Syntax, NatDefinitionElabError> {
        let parts = expect_node(
            &node,
            &parser_kind(&["Term", "match"]),
            6,
            "local recursive matrix",
        )?;
        let discriminants = expect_null_args(&parts[3], "local recursive discriminants")?;
        let columns = discriminants.len().div_ceil(2);
        let mut bodies = vec![self.copy_pattern_syntax(&node)?];
        for column in std::iter::once(None).chain((0..columns).map(Some)) {
            self.tick()?;
            let mut required = Vec::new();
            let body = match self.compile_pattern_matrix(&node, &mut required, column) {
                Ok(body) => body,
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
                    recursion::RecursionError::RootMatchRequired,
                ))) if column.is_some() => {
                    bodies.push(Syntax::Missing);
                    continue;
                }
                Err(problem) => return Err(problem),
            };
            bodies.push(if required.is_empty() {
                body
            } else {
                Syntax::node(
                    parser_kind(&["Term", "matrixScope"]),
                    vec![null(required.into_iter().map(identifier).collect()), body],
                )
            });
        }
        Ok(Syntax::node(
            parser_kind(&["Term", "localRecValue"]),
            bodies,
        ))
    }
}

/// The number of pattern groups of a `matchAlt` (`| p₁ | p₂ => rhs` has two), else 0.
fn alternative_groups(syntax: &Syntax) -> usize {
    match syntax {
        Syntax::Node { kind, args, .. }
            if *kind == parser_kind(&["Term", "matchAlt"]) && args.len() == 4 =>
        {
            match &args[1] {
                Syntax::Node { args: groups, .. } => groups.len().div_ceil(2),
                _ => 0,
            }
        }
        _ => 0,
    }
}

/// One `matchAlt` per pattern group, each with the alternative's own `|`, `=>` and right-hand side.
fn split_alternative(alternative: Syntax) -> Vec<Syntax> {
    if alternative_groups(&alternative) <= 1 {
        return vec![alternative];
    }
    let Syntax::Node { info, kind, args } = &alternative else {
        unreachable!("an alternative with groups is a node");
    };
    let Syntax::Node { args: groups, .. } = &args[1] else {
        unreachable!("an alternative's groups are a node");
    };
    groups
        .iter()
        .step_by(2)
        .map(|group| Syntax::Node {
            info: *info,
            kind: kind.clone(),
            args: vec![
                args[0].clone(),
                Syntax::node(Name::from_components(["null"]), vec![group.clone()]),
                args[2].clone(),
                args[3].clone(),
            ],
        })
        .collect()
}
