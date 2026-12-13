//! The frankenlean.com in-browser engine.
//!
//! One WASI command built from the real FrankenLean crates. It parses each command with Vellum,
//! elaborates it through the source door, has Crucible judge the result, and publishes every
//! accepted declaration so the next command can use it. The page runs it in Web Workers, one
//! request per invocation. (Capsule verification in the browser runs the product's own
//! `fln-wasm-judge` binary, unmodified; this engine adds nothing there.)
//!
//! ```text
//! fln-site-engine lean < source.lean
//! ```
//!
//! Every response is one JSON object on stdout. The exit code is 0 whenever a response was
//! written, including a rejection: the verdict lives in the JSON, not the status.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::{self, Read, Write};
use std::process::ExitCode;
use std::time::Instant;

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal};
use fln_core::level::{Level, LevelView};
use fln_core::name::{LeafView, Name};
use fln_core::outcome::Outcome;
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::Declaration;
use fln_kernel::capability::{Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::{Budget, Verdict};
use fln_syntax::source::SourceInfo;
use fln_syntax::tree::Syntax;

/// Largest source the engine reads.
const MAX_INPUT: u64 = 1 << 20;
/// Rendered-term cap, so a large elaborated proof cannot flood the page.
const MAX_TERM_CHARS: usize = 2_400;
/// Syntax-tree cap per command.
const MAX_TREE_NODES: usize = 600;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut input = Vec::new();
    if io::stdin()
        .take(MAX_INPUT + 1)
        .read_to_end(&mut input)
        .is_err()
    {
        return respond(&error_json("cannot read the request"));
    }
    if input.len() as u64 > MAX_INPUT {
        return respond(&error_json("the request is larger than the engine accepts"));
    }
    let body = match args.first().map(String::as_str) {
        Some("lean") => lean(&input),
        _ => error_json("usage: fln-site-engine lean < source.lean"),
    };
    respond(&body)
}

fn respond(body: &str) -> ExitCode {
    let mut out = io::stdout().lock();
    if out.write_all(body.as_bytes()).is_err() || out.write_all(b"\n").is_err() {
        return ExitCode::from(2);
    }
    ExitCode::SUCCESS
}

// ------------------------------------------------------------------------------------------
// JSON
// ------------------------------------------------------------------------------------------

fn push_str(out: &mut String, value: &str) {
    out.push('"');
    for c in value.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn error_json(message: &str) -> String {
    let mut out = String::from("{\"ok\":false,\"error\":");
    push_str(&mut out, message);
    out.push('}');
    out
}

fn micros(start: Instant) -> u128 {
    start.elapsed().as_micros()
}

// ------------------------------------------------------------------------------------------
// lean: Vellum parse, source-door elaboration, Crucible verdict, publication
// ------------------------------------------------------------------------------------------

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

/// Admit, convene and publish one declaration, returning the grown environment.
fn publish(environment: &Environment, declaration: Declaration) -> Result<Environment, String> {
    let admitted = match admit(environment, declaration, budget()) {
        Outcome::Complete(admitted) => admitted,
        Outcome::Inconclusive(why) => return Err(format!("admission was inconclusive: {why:?}")),
        Outcome::InternalFault(why) => return Err(format!("admission faulted: {why:?}")),
    };
    let checked = match convene(&Council::nobody_was_asked(), admitted) {
        CouncilOutcome::Agreed(checked) => checked,
        _ => return Err("the council did not agree".to_owned()),
    };
    match checked.publish(
        DeclarationBudget::default(),
        CollisionBudget::default(),
        None,
    ) {
        Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) => {
            Ok(result.environment)
        }
        Outcome::Complete(Published::BlockCommitted(result)) => Ok(result.environment),
        other => Err(format!("publication did not complete: {other:?}")),
    }
}

fn lean(input: &[u8]) -> String {
    let started = Instant::now();
    let Ok(source) = std::str::from_utf8(input) else {
        return error_json("the source is not UTF-8");
    };
    let mut environment = Environment::new();
    let mut seeded = 0usize;
    for declaration in fln_elab::seed::source_seed_declarations() {
        match publish(&environment, declaration) {
            Ok(next) => {
                environment = next;
                seeded += 1;
            }
            Err(e) => return error_json(&format!("seed environment: {e}")),
        }
    }
    let seed_us = micros(started);

    let mut out = String::from("{\"ok\":true");
    let _ = write!(
        out,
        ",\"seedDeclarations\":{seeded},\"seedMicros\":{seed_us}"
    );
    let commands = match fln_parse::partition_definition_commands(source.as_bytes()) {
        Ok(commands) => commands,
        Err(e) => {
            out.push_str(",\"commands\":[],\"partitionError\":");
            push_str(&mut out, &format!("{e:?}"));
            out.push('}');
            return out;
        }
    };
    out.push_str(",\"commands\":[");
    for (i, (offset, bytes)) in commands.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('{');
        let _ = write!(out, "\"offset\":{},\"length\":{}", offset.0, bytes.len());
        out.push_str(",\"text\":");
        push_str(&mut out, &String::from_utf8_lossy(bytes));

        let parse_started = Instant::now();
        let parsed = fln_parse::parse_definition(bytes);
        let parse_us = micros(parse_started);
        let _ = write!(out, ",\"parseMicros\":{parse_us}");
        match &parsed {
            Ok(parsed) => {
                let mut budget = MAX_TREE_NODES;
                out.push_str(",\"tree\":");
                render_syntax(parsed.syntax(), offset.0, &mut budget, &mut out);
            }
            Err(e) => {
                out.push_str(",\"parseError\":");
                push_str(&mut out, &format!("{e:?}"));
            }
        }

        let check_started = Instant::now();
        let checked = fln_elab::check_definition_source(bytes, &environment, budget());
        let check_us = micros(check_started);
        let _ = write!(out, ",\"checkMicros\":{check_us}");
        match checked {
            Err(e) => {
                out.push_str(",\"status\":\"refused\",\"error\":");
                push_str(&mut out, &format!("{e:?}"));
            }
            Ok(result) => {
                render_declaration(&result.declaration, &mut out);
                match &result.outcome {
                    Outcome::Complete(Verdict::Accepted { consumption }) => {
                        let _ = write!(
                            out,
                            ",\"status\":\"accepted\",\"steps\":{},\"depth\":{}",
                            consumption.steps_used, consumption.max_depth
                        );
                        match publish(&environment, result.declaration) {
                            Ok(next) => {
                                environment = next;
                                out.push_str(",\"published\":true");
                            }
                            Err(e) => {
                                out.push_str(",\"published\":false,\"publishError\":");
                                push_str(&mut out, &e);
                            }
                        }
                    }
                    Outcome::Complete(Verdict::Rejected {
                        class,
                        message,
                        consumption,
                    }) => {
                        let _ = write!(
                            out,
                            ",\"status\":\"rejected\",\"steps\":{},\"depth\":{}",
                            consumption.steps_used, consumption.max_depth
                        );
                        out.push_str(",\"rejectClass\":");
                        push_str(&mut out, &format!("{class:?}"));
                        out.push_str(",\"message\":");
                        push_str(&mut out, message);
                    }
                    Outcome::Inconclusive(why) => {
                        out.push_str(",\"status\":\"inconclusive\",\"message\":");
                        push_str(&mut out, &format!("{why:?}"));
                    }
                    Outcome::InternalFault(why) => {
                        out.push_str(",\"status\":\"fault\",\"message\":");
                        push_str(&mut out, &format!("{why:?}"));
                    }
                }
            }
        }
        out.push('}');
    }
    let _ = write!(out, "],\"totalMicros\":{}}}", micros(started));
    out
}

/// The parse tree as nested JSON: `{"k":kind,"c":[..]}`, `{"a":atom,"s":start,"e":end}`,
/// `{"i":ident,..}`, `{"m":1}` for a missing piece. Offsets are bytes into the request.
fn render_syntax(syntax: &Syntax, base: usize, budget: &mut usize, out: &mut String) {
    if *budget == 0 {
        out.push_str("{\"cut\":1}");
        return;
    }
    *budget -= 1;
    let span = |info: SourceInfo, out: &mut String| {
        if let SourceInfo::Original { pos, end_pos, .. } = info {
            let _ = write!(out, ",\"s\":{},\"e\":{}", base + pos.0, base + end_pos.0);
        }
    };
    match syntax {
        Syntax::Missing => out.push_str("{\"m\":1}"),
        Syntax::Node { kind, args, .. } => {
            out.push_str("{\"k\":");
            let kind = kind.to_display_string();
            let kind = kind.strip_prefix("Lean.Parser.").unwrap_or(&kind);
            push_str(out, kind);
            out.push_str(",\"c\":[");
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                render_syntax(arg, base, budget, out);
            }
            out.push_str("]}");
        }
        Syntax::Atom { info, val } => {
            out.push_str("{\"a\":");
            push_str(out, val);
            span(*info, out);
            out.push('}');
        }
        Syntax::Ident { info, val, .. } => {
            out.push_str("{\"i\":");
            push_str(out, &val.to_display_string());
            span(*info, out);
            out.push('}');
        }
    }
}

fn render_declaration(declaration: &Declaration, out: &mut String) {
    let (kind, base, value) = match declaration {
        Declaration::Defn(v) => ("def", &v.base, Some(&v.value)),
        Declaration::Thm(v) => ("theorem", &v.base, Some(&v.value)),
        Declaration::Opaque(v) => ("opaque", &v.base, Some(&v.value)),
        Declaration::Axiom(v) => ("axiom", &v.base, None),
        Declaration::Mutual(_) => {
            out.push_str(",\"kind\":\"mutual\"");
            return;
        }
        Declaration::Inductive(_) => {
            out.push_str(",\"kind\":\"inductive\"");
            return;
        }
        Declaration::Quotient(_) => {
            out.push_str(",\"kind\":\"quotient\"");
            return;
        }
    };
    out.push_str(",\"kind\":");
    push_str(out, kind);
    out.push_str(",\"name\":");
    push_str(out, &base.name.to_display_string());
    out.push_str(",\"type\":");
    push_str(out, &term(&base.type_));
    if let Some(value) = value {
        out.push_str(",\"value\":");
        push_str(out, &term(value));
    }
    let mut constants = BTreeSet::new();
    collect_constants(&base.type_, &mut constants);
    if let Some(value) = value {
        collect_constants(value, &mut constants);
    }
    out.push_str(",\"uses\":[");
    for (i, name) in constants.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_str(out, name);
    }
    out.push(']');
}

fn collect_constants(expr: &Expr, into: &mut BTreeSet<String>) {
    let mut stack = vec![expr.clone()];
    let mut seen = 0usize;
    while let Some(e) = stack.pop() {
        seen += 1;
        if seen > 100_000 {
            return;
        }
        match e.node() {
            ExprNode::Const { name, .. } => {
                into.insert(name.to_display_string());
            }
            ExprNode::App { f, a } => {
                stack.push(f.clone());
                stack.push(a.clone());
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr.clone()),
            _ => {}
        }
    }
}

/// The elaborated kernel term, fully explicit: every implicit argument and instance the
/// elaborator filled in is printed, because that term is what Crucible checked.
fn term(expr: &Expr) -> String {
    let mut out = String::new();
    let mut names = Vec::new();
    print_expr(expr, &mut names, 0, &mut out);
    if out.chars().count() > MAX_TERM_CHARS {
        let cut: String = out.chars().take(MAX_TERM_CHARS).collect();
        return cut + " …";
    }
    out
}

/// The brackets Lean writes around a binder of this kind.
fn brackets(info: BinderInfo) -> (&'static str, &'static str) {
    match info {
        BinderInfo::Default => ("(", ")"),
        BinderInfo::Implicit => ("{", "}"),
        BinderInfo::StrictImplicit => ("⦃", "⦄"),
        BinderInfo::InstImplicit => ("[", "]"),
    }
}

/// The name a new binder is printed with: its own name when that is one plain identifier, else `x`.
/// The elaborator also names binders it generates with a number, the anonymous name or a hygienic
/// macro scope, none of which reads as a variable (`fun (4 : Nat)`). A name already in scope gets a
/// `_1`, `_2`, … suffix, so a variable never reads as a different, shadowed one.
fn binder(name: &Name, names: &[String]) -> String {
    let base = match name.leaf_view() {
        LeafView::Str(s)
            if name.parent().is_anonymous()
                && !name.has_macro_scopes()
                && s.chars()
                    .next()
                    .is_some_and(|c| c.is_alphabetic() || c == '_') =>
        {
            s.to_owned()
        }
        _ => String::from("x"),
    };
    if !names.contains(&base) {
        return base;
    }
    (1..)
        .map(|k| format!("{base}_{k}"))
        .find(|candidate| !names.contains(candidate))
        .unwrap_or(base)
}

/// Precedence: 0 = top (binders allowed), 1 = function position, 2 = argument.
fn print_expr(expr: &Expr, names: &mut Vec<String>, prec: u8, out: &mut String) {
    if out.len() > MAX_TERM_CHARS * 4 {
        return;
    }
    match expr.node() {
        ExprNode::BVar { idx } => {
            let i = *idx as usize;
            match names.len().checked_sub(i + 1).and_then(|j| names.get(j)) {
                Some(n) => out.push_str(n),
                None => {
                    let _ = write!(out, "#{idx}");
                }
            }
        }
        ExprNode::FVar { .. } | ExprNode::MVar { .. } => out.push('?'),
        ExprNode::Sort { level } => print_sort(level, prec >= 2, out),
        ExprNode::Const { name, .. } => out.push_str(&name.to_display_string()),
        ExprNode::App { .. } => {
            let mut args = Vec::new();
            let mut head = expr.clone();
            while let ExprNode::App { f, a } = head.node() {
                args.push(a.clone());
                let next = f.clone();
                head = next;
            }
            args.reverse();
            if prec >= 2 {
                out.push('(');
            }
            print_expr(&head, names, 1, out);
            for a in &args {
                out.push(' ');
                print_expr(a, names, 2, out);
            }
            if prec >= 2 {
                out.push(')');
            }
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if prec > 0 {
                out.push('(');
            }
            let n = binder(binder_name, names);
            let (open, close) = brackets(*binder_info);
            out.push_str("fun ");
            out.push_str(open);
            out.push_str(&n);
            out.push_str(" : ");
            print_expr(binder_type, names, 0, out);
            out.push_str(close);
            out.push_str(" => ");
            names.push(n);
            print_expr(body, names, 0, out);
            names.pop();
            if prec > 0 {
                out.push(')');
            }
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if prec > 0 {
                out.push('(');
            }
            let n = binder(binder_name, names);
            // An explicit binder the body never mentions is an arrow; any other binder is named.
            let named = body.has_loose_bvar(0) || *binder_info != BinderInfo::Default;
            if named {
                let (open, close) = brackets(*binder_info);
                out.push_str("∀ ");
                out.push_str(open);
                out.push_str(&n);
                out.push_str(" : ");
                print_expr(binder_type, names, 0, out);
                out.push_str(close);
                out.push_str(", ");
            } else {
                print_expr(binder_type, names, 1, out);
                out.push_str(" → ");
            }
            // An arrow's binder is never printed, so it reserves no name: the empty placeholder
            // can't collide with one, as binder() never returns an empty name.
            names.push(if named { n } else { String::new() });
            print_expr(body, names, 0, out);
            names.pop();
            if prec > 0 {
                out.push(')');
            }
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            ..
        } => {
            if prec > 0 {
                out.push('(');
            }
            let n = binder(decl_name, names);
            out.push_str("let ");
            out.push_str(&n);
            out.push_str(" : ");
            print_expr(type_, names, 0, out);
            out.push_str(" := ");
            print_expr(value, names, 0, out);
            out.push_str("; ");
            names.push(n);
            print_expr(body, names, 0, out);
            names.pop();
            if prec > 0 {
                out.push(')');
            }
        }
        ExprNode::Lit { literal } => match literal {
            Literal::Nat(n) => out.push_str(&decimal(n.limbs_le())),
            Literal::Str(s) => {
                let _ = write!(out, "{s:?}");
            }
        },
        ExprNode::MData { expr, .. } => print_expr(expr, names, prec, out),
        ExprNode::Proj { idx, expr, .. } => {
            print_expr(expr, names, 2, out);
            let _ = write!(out, ".{}", idx + 1);
        }
    }
}

/// `Prop`, `Type`, `Type 1`, `Type u`, `Sort (max u v)`: the sort as Lean writes it. As an argument,
/// a sort with a level is parenthesized: `List (Type u)`.
fn print_sort(level: &Level, argument: bool, out: &mut String) {
    match level.view() {
        LevelView::Zero => out.push_str("Prop"),
        LevelView::Succ(inner) if matches!(inner.view(), LevelView::Zero) => out.push_str("Type"),
        view => {
            if argument {
                out.push('(');
            }
            if let LevelView::Succ(inner) = view {
                out.push_str("Type ");
                print_level(inner, true, out);
            } else {
                out.push_str("Sort ");
                print_level(level, true, out);
            }
            if argument {
                out.push(')');
            }
        }
    }
}

/// A universe level: successors of zero as a numeral, of anything else as `u + n`, and
/// parenthesized where it is an argument.
fn print_level(level: &Level, argument: bool, out: &mut String) {
    let open = |out: &mut String| {
        if argument {
            out.push('(');
        }
    };
    let close = |out: &mut String| {
        if argument {
            out.push(')');
        }
    };
    match level.view() {
        LevelView::Zero => out.push('0'),
        LevelView::Succ(_) => {
            let mut base = level;
            let mut succs = 0u32;
            while let LevelView::Succ(inner) = base.view() {
                succs += 1;
                base = inner;
            }
            if matches!(base.view(), LevelView::Zero) {
                let _ = write!(out, "{succs}");
            } else {
                open(out);
                print_level(base, true, out);
                let _ = write!(out, " + {succs}");
                close(out);
            }
        }
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            open(out);
            out.push_str(if matches!(level.view(), LevelView::Max(..)) {
                "max "
            } else {
                "imax "
            });
            print_level(a, true, out);
            out.push(' ');
            print_level(b, true, out);
            close(out);
        }
        LevelView::Param(name) => out.push_str(&name.to_display_string()),
        LevelView::MVar(_) => out.push('?'),
    }
}

/// A natural number's little-endian 64-bit limbs in decimal, by repeated division by 10^19.
fn decimal(limbs: &[u64]) -> String {
    const CHUNK: u128 = 10_000_000_000_000_000_000;
    let mut digits = limbs.to_vec();
    while digits.last() == Some(&0) {
        digits.pop();
    }
    if digits.is_empty() {
        return "0".to_owned();
    }
    let mut groups = Vec::new();
    while !digits.is_empty() {
        let mut rest: u128 = 0;
        for limb in digits.iter_mut().rev() {
            let acc = (rest << 64) | u128::from(*limb);
            *limb = (acc / CHUNK) as u64;
            rest = acc % CHUNK;
        }
        groups.push(rest as u64);
        while digits.last() == Some(&0) {
            digits.pop();
        }
    }
    let mut out = groups.pop().map(|g| g.to_string()).unwrap_or_default();
    for g in groups.iter().rev() {
        let _ = write!(out, "{g:019}");
    }
    out
}
