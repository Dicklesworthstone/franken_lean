//! Notations `Init` prints: the `@[app_unexpander]`s its `infix`, `prefix`, `postfix` and
//! `notation` commands generate (vendored `Init/Notation.lean`, `Init/Core.lean`,
//! `Init/Control/Basic.lean`), the ones it writes by hand (`Init/NotationExtra.lean`,
//! `Init/Data/BitVec/Basic.lean`, `Init/Data/Vector/Basic.lean`), and the builtin delaborators
//! for `do`, the lazy operators, `bif`, ranges and name literals (vendored
//! `PrettyPrinter/Delaborator/Builtins.lean:1318-1513`).
//!
//! A rule applies to the leading arguments its pattern takes. Arguments beyond them are applied
//! to the printed notation, `(f ∘ g) a`; with fewer, or with an argument the pattern does not
//! match, the unexpander throws and the application prints as one.
use super::*;

/// `left symbol right`, each operand an index into the function's arguments.
struct Infix {
    function: &'static str,
    /// Arguments the notation consumes, implicit and instance ones included.
    arity: usize,
    left: usize,
    right: usize,
    symbol: &'static str,
    /// Precedences of the term, its left operand and its right operand.
    precedence: u32,
    left_precedence: u32,
    right_precedence: u32,
}

/// `infixl:p`: the last two arguments, the left one at `p`.
const fn left(function: &'static str, arity: usize, symbol: &'static str, p: u32) -> Infix {
    operator(function, arity, symbol, p, p, p + 1)
}

/// `infixr:p`: the last two arguments, the right one at `p`.
const fn right(function: &'static str, arity: usize, symbol: &'static str, p: u32) -> Infix {
    operator(function, arity, symbol, p, p + 1, p)
}

/// `infix:p`: the last two arguments, both above `p`.
const fn plain(function: &'static str, arity: usize, symbol: &'static str, p: u32) -> Infix {
    operator(function, arity, symbol, p, p + 1, p + 1)
}

const fn operator(
    function: &'static str,
    arity: usize,
    symbol: &'static str,
    precedence: u32,
    left_precedence: u32,
    right_precedence: u32,
) -> Infix {
    Infix {
        function,
        arity,
        left: arity - 2,
        right: arity - 1,
        symbol,
        precedence,
        left_precedence,
        right_precedence,
    }
}

/// The function of `⊢ₛ`, whose unexpander has a case of its own in [`Printer::application`].
pub(super) const SPRED_ENTAILS: &str = "Std.Do.SPred.entails";

const INFIXES: &[Infix] = &[
    // `Init/Notation.lean`.
    right("Function.comp", 5, "∘", 90),
    right("Prod", 2, "×", 35),
    right("PProd", 2, "×'", 35),
    plain("Dvd.dvd", 4, "∣", 50),
    left("HOr.hOr", 6, "|||", 55),
    left("HXor.hXor", 6, "^^^", 58),
    left("HAnd.hAnd", 6, "&&&", 60),
    left("HAdd.hAdd", 6, "+", 65),
    left("HSub.hSub", 6, "-", 65),
    left("HMul.hMul", 6, "*", 70),
    left("HDiv.hDiv", 6, "/", 70),
    left("HMod.hMod", 6, "%", 70),
    left("HShiftLeft.hShiftLeft", 6, "<<<", 75),
    left("HShiftRight.hShiftRight", 6, ">>>", 75),
    right("HPow.hPow", 6, "^", 80),
    left("HAppend.hAppend", 6, "++", 65),
    right("HSMul.hSMul", 6, "•", 73),
    plain("LE.le", 4, "≤", 50),
    plain("LT.lt", 4, "<", 50),
    plain("GE.ge", 4, "≥", 50),
    plain("GT.gt", 4, ">", 50),
    plain("Eq", 3, "=", 50),
    plain("BEq.beq", 4, "==", 50),
    // `HEq {α} (a : α) {β} (b : β)`.
    Infix {
        left: 1,
        ..plain("HEq", 4, "≍", 50)
    },
    right("And", 2, "∧", 35),
    right("Or", 2, "∨", 30),
    // `and`, `or` and `xor` are `Bool`'s, through `export Bool (or and not)`.
    left("Bool.and", 2, "&&", 35),
    left("Bool.or", 2, "||", 30),
    left("Bool.xor", 2, "^^", 33),
    // `notation:50 a:50 " ∈ " b:50 => Membership.mem b a`.
    Infix {
        left: 4,
        right: 3,
        ..operator("Membership.mem", 5, "∈", 50, 50, 50)
    },
    right("List.cons", 3, "::", 67),
    right("Functor.map", 6, "<$>", 100),
    left("Bind.bind", 6, ">>=", 55),
    // `Init/Core.lean`.
    plain("Iff", 2, "↔", 20),
    right("Sum", 2, "⊕", 30),
    right("PSum", 2, "⊕'", 30),
    plain("HasEquiv.Equiv", 4, "≈", 50),
    plain("HasSubset.Subset", 4, "⊆", 50),
    plain("HasSSubset.SSubset", 4, "⊂", 50),
    plain("Superset", 4, "⊇", 50),
    plain("SSuperset", 4, "⊃", 50),
    left("Union.union", 4, "∪", 65),
    left("Inter.inter", 4, "∩", 70),
    plain("SDiff.sdiff", 4, "\\", 70),
    plain("bne", 4, "!=", 50),
    plain("Ne", 3, "≠", 50),
    // `Init/Control/Basic.lean`.
    right("Functor.mapRev", 6, "<&>", 100),
    right("orM", 6, "<||>", 30),
    right("andM", 6, "<&&>", 35),
    right("Bind.kleisliRight", 7, ">=>", 55),
    right("Bind.kleisliLeft", 7, "<=<", 55),
    right("Bind.bindLeft", 6, "=<<", 55),
    // `Init/Data/List/Basic.lean`.
    left("List.IsPrefix", 3, "<+:", 50),
    left("List.IsSuffix", 3, "<:+", 50),
    left("List.IsInfix", 3, "<:+:", 50),
    // `scoped syntax:25 term:26 " ⊢ₛ " term:25` (`Std/Do/SPred/Notation.lean:25,70-77`).
    right(SPRED_ENTAILS, 3, "⊢ₛ", 25),
];

/// The lazy operators' builtin delaborators (`delabLazyBinop`): the right operand is the last
/// argument applied to `()` (`Init/Notation.lean:430-434`).
const LAZY: &[Infix] = &[
    right("HOrElse.hOrElse", 6, "<|>", 20),
    right("HAndThen.hAndThen", 6, ">>", 60),
    left("Seq.seq", 6, "<*>", 60),
    left("SeqLeft.seqLeft", 6, "<*", 60),
    left("SeqRight.seqRight", 6, "*>", 60),
];

/// A range constructor, its arity, and the notation's `lo symbol hi`: the argument on each side, or
/// `None` for a side the range leaves open.
type Range = (
    &'static str,
    usize,
    Option<usize>,
    &'static str,
    Option<usize>,
);

/// `lo symbol hi` of the range constructors, a side a range leaves open being `*`
/// (`Init/Data/Range/Polymorphic/PRange.lean:152-194`, all at 51 over 52).
const RANGES: &[Range] = &[
    ("Std.Rcc.mk", 3, Some(1), "...=", Some(2)),
    ("Std.Rco.mk", 3, Some(1), "...", Some(2)),
    ("Std.Rci.mk", 2, Some(1), "...", None),
    ("Std.Roc.mk", 3, Some(1), "<...=", Some(2)),
    ("Std.Roo.mk", 3, Some(1), "<...", Some(2)),
    ("Std.Roi.mk", 2, Some(1), "<...", None),
    ("Std.Ric.mk", 2, None, "...=", Some(1)),
    ("Std.Rio.mk", 2, None, "...", Some(1)),
    ("Std.Rii.mk", 1, None, "...", None),
];

/// The leading arguments the notation of `function` takes, for a function whose unexpander this
/// module reproduces.
pub(super) fn arity(function: &str) -> Option<usize> {
    if let Some(infix) = INFIXES.iter().find(|infix| infix.function == function) {
        return Some(infix.arity);
    }
    Some(match function {
        "Array.empty" | "Array.mkArray0" => 1,
        "Array.mkArray1" | "EmptyCollection.emptyCollection" | "BitVec.ofNat" => 2,
        "Array.mkArray2" | "Complement.complement" | "Inv.inv" | "BitVec.ofNatLT" => 3,
        "Array.mkArray3" | "Singleton.singleton" | "Vector.mk" => 4,
        "Array.mkArray4" | "Insert.insert" => 5,
        "Array.mkArray5" | "Eq.rec" | "Eq.ndrec" => 6,
        "Array.mkArray6" | "GetElem?.getElem?" => 7,
        "Array.mkArray7" | "GetElem.getElem" | "GetElem?.getElem!" => 8,
        "Array.mkArray8" => 9,
        _ => return None,
    })
}

/// The leading arguments a builtin delaborator of this module takes from `function`.
fn builtin_arity(function: &str) -> Option<usize> {
    if let Some(infix) = LAZY.iter().find(|infix| infix.function == function) {
        return Some(infix.arity);
    }
    if let Some((_, arity, ..)) = RANGES.iter().find(|(range, ..)| *range == function) {
        return Some(*arity);
    }
    Some(match function {
        "PProd.mk" | "MProd.mk" => 4,
        "Bind.bind" => 6,
        _ => return None,
    })
}

/// The name an application of `Lean.Name`'s constructors spells, when it spells one
/// (`Expr.name?`).
fn literal_name(e: &Expr) -> Option<Name> {
    let (head, args) = spine(e);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    let string = |e: &Expr| match strip_mdata(e).node() {
        ExprNode::Lit {
            literal: Literal::Str(value),
        } => Some(value.to_string()),
        _ => None,
    };
    let text = name.to_display_string();
    match (text.as_str(), args.as_slice()) {
        ("Lean.Name.anonymous", []) => Some(Name::anonymous()),
        ("Lean.Name.str", [prefix, last]) => Some(Name::str(literal_name(prefix)?, string(last)?)),
        ("Lean.Name.num", [prefix, last]) => {
            // A raw literal, or `OfNat.ofNat Nat 3 _`.
            let last = strip_mdata(last);
            let (_, numeral) = spine(last);
            let literal = if ofnat_literal(last) {
                &numeral[1]
            } else {
                last
            };
            let ExprNode::Lit {
                literal: Literal::Nat(value),
            } = literal.node()
            else {
                return None;
            };
            Some(Name::num(literal_name(prefix)?, value.to_u64()?))
        }
        (made, parts) => {
            let count: usize = made.strip_prefix("Lean.Name.mkStr")?.parse().ok()?;
            if !(1..=8).contains(&count) || parts.len() != count {
                return None;
            }
            parts.iter().try_fold(Name::anonymous(), |name, part| {
                Some(Name::str(name, string(part)?))
            })
        }
    }
}

/// Whether every step of a chain of binds is one `do` shows (`delabDoElems`): each continuation
/// a `fun`.
fn is_do(e: &Expr) -> bool {
    let mut e = e.clone();
    loop {
        let next = match e.node() {
            ExprNode::LetE { body, .. } => body.clone(),
            _ => {
                let (head, args) = spine(&e);
                if args.len() != 6
                    || !matches!(head.node(), ExprNode::Const { name, .. }
                        if name.to_display_string() == "Bind.bind")
                {
                    return true;
                }
                let ExprNode::Lam { body, .. } = args[5].node() else {
                    return false;
                };
                body.clone()
            }
        };
        e = next;
    }
}

impl<'a> Printer<'a> {
    /// Whether `e` prints as a `fun` or a `do` block, which take everything to their right and
    /// leave their grouping to the term around them (`ppAllowUngrouped`).
    pub(super) fn open_ended(&self, e: &Expr) -> bool {
        matches!(e.node(), ExprNode::Lam { .. }) || self.prints_do(e)
    }

    fn prints_do(&self, e: &Expr) -> bool {
        self.builtin_notation()
            && {
                let (head, args) = spine(e);
                args.len() == 6
                    && matches!(head.node(), ExprNode::Const { name, .. }
                        if name.to_display_string() == "Bind.bind")
            }
            && is_do(e)
    }

    /// `function` applied to `args` as a builtin delaborator of this module prints it.
    pub(super) fn builtin_notation_doc(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
        outer: u32,
    ) -> Result<Option<Format>, Unsupported> {
        if !self.pp.notation {
            return Ok(None);
        }
        let text = name.to_display_string();
        if text.starts_with("Lean.Name.") {
            let e = args
                .iter()
                .cloned()
                .fold(Expr::const_(name.clone(), levels.to_vec()), Expr::app);
            return Ok(literal_name(&e)
                .filter(|name| !name.is_anonymous())
                .map(|name| Format::text(format!("`{}", escaped_name(&name)))));
        }
        if text == "Std.Legacy.Range.mk" && args.len() == 4 {
            return self.legacy_range(args).map(Some);
        }
        if self.pp.explicit {
            return Ok(None);
        }
        if text == "cond" && args.len() >= 4 {
            let shown = [
                args[0].clone(),
                args[1].clone(),
                args[1].clone(),
                args[2].clone(),
                args[3].clone(),
            ];
            if args.len() > 4 {
                return Err(Unsupported("an applied `bif`"));
            }
            return self.conditional("bif", &shown, false, outer).map(Some);
        }
        let Some(arity) = builtin_arity(&text) else {
            return Ok(None);
        };
        // Only the lazy operators' delaborators look under further arguments (`withOverApp`).
        let lazy = LAZY.iter().find(|infix| infix.function == text);
        if args.len() < arity || (args.len() > arity && lazy.is_none()) {
            return Ok(None);
        }
        let (taken, rest) = args.split_at(arity);
        let Some(outer) = self.context_of(rest, outer) else {
            let printed = self.with_trailing(true, |printer| {
                printer
                    .builtin_rule(&text, lazy, taken, MAX_PREC)
                    .and_then(|doc| doc.ok_or(Unsupported("an applied builtin notation")))
            })?;
            return self
                .applied_to(name, levels, args, arity, printed, outer)
                .map(Some);
        };
        self.builtin_rule(&text, lazy, taken, outer)
    }

    fn builtin_rule(
        &mut self,
        text: &str,
        lazy: Option<&Infix>,
        args: &[Expr],
        outer: u32,
    ) -> Result<Option<Format>, Unsupported> {
        if let Some(infix) = lazy {
            let unit = Expr::const_(Name::from_components(["Unit", "unit"]), Vec::new());
            let right = beta_head(&args[5], std::slice::from_ref(&unit))?;
            return self.infix(infix, &args[4], &right, outer).map(Some);
        }
        if let Some((.., low, symbol, high)) = RANGES.iter().find(|(range, ..)| *range == text) {
            let mut doc = match low {
                Some(low) => self.with_trailing(true, |printer| printer.doc(&args[*low], 52))?,
                None => Format::text("*"),
            };
            doc = doc.then(Format::text(*symbol)).then(match high {
                Some(high) => {
                    let trailing = self.trailing && 51 >= outer;
                    self.with_trailing(trailing, |printer| printer.doc(&args[*high], 52))?
                }
                None => Format::text("*"),
            });
            return Ok(Some(paren_doc(node(doc), 51, outer)));
        }
        if text == "Bind.bind" {
            let e = args.iter().cloned().fold(
                Expr::const_(Name::from_components(["Bind", "bind"]), Vec::new()),
                Expr::app,
            );
            if !is_do(&e) {
                return Ok(None);
            }
            let depth = self.names.len();
            let steps = self.do_steps(&e);
            self.unbind_to(depth);
            let doc = Format::text("do").then(steps?);
            // `do` extends as far right as it can, as a `fun` does.
            return Ok(Some(if outer >= MAX_PREC || self.trailing {
                node(Format::text("(").then(doc).then(Format::text(")")))
            } else {
                doc
            }));
        }
        // `PProd.mk` and `MProd.mk`: nested pairs of the same constructor share one `⟨…⟩`.
        let mut elements = vec![args[2].clone()];
        let mut last = args[3].clone();
        loop {
            self.tick()?;
            let (head, inner) = spine(&last);
            if inner.len() != 4
                || !matches!(head.node(), ExprNode::Const { name, .. }
                    if name.to_display_string() == text)
            {
                break;
            }
            elements.push(inner[2].clone());
            last = inner[3].clone();
        }
        elements.push(last);
        self.bracketed("⟨", &elements, "⟩").map(Some)
    }

    /// `doSeqItem`s, each on its own line; the caller unbinds their variables.
    fn do_steps(&mut self, e: &Expr) -> Doc {
        let mut e = e.clone();
        let mut steps = Format::Nil;
        loop {
            self.tick()?;
            let (step, next) = if let ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } = e.node()
            {
                if internal_name(decl_name) {
                    return Err(INTERNAL_BINDER);
                }
                let non_dep = self.nondependent(body, *non_dep)?;
                let shown = self.bound_name(decl_name, body);
                let declared = self.with_trailing(false, |printer| printer.doc(type_, 0))?;
                let value = self.with_trailing(false, |printer| printer.doc(value, 0))?;
                self.bind(shown.clone(), type_);
                let step = Format::text(if non_dep { "have" } else { "let" })
                    .then(Format::Line)
                    .then(Format::text(format!("{shown} :")))
                    .then(Format::Line)
                    .then(declared)
                    .then(Format::text(" :="))
                    .then(Format::Line)
                    .then(value);
                (node(step), Some(body.clone()))
            } else {
                let (head, args) = spine(&e);
                let bind = args.len() == 6
                    && matches!(head.node(), ExprNode::Const { name, .. }
                        if name.to_display_string() == "Bind.bind");
                if !bind {
                    let last = self.with_trailing(false, |printer| printer.doc(&e, 0))?;
                    (node(last), None)
                } else {
                    let ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        ..
                    } = args[5].node()
                    else {
                        return Err(Unsupported("a `do` step without a continuation"));
                    };
                    let action = self.with_trailing(false, |printer| printer.doc(&args[4], 0))?;
                    let used = body.has_loose_bvar(0);
                    if used && internal_name(binder_name) {
                        return Err(INTERNAL_BINDER);
                    }
                    let shown = self.bound_name(binder_name, body);
                    // `α.isConstOf ``Unit || α.isConstOf ``PUnit`.
                    let unit = matches!(args[2].node(), ExprNode::Const { name, .. }
                        if matches!(name.to_display_string().as_str(), "Unit" | "PUnit"));
                    let step = if !used && unit {
                        action
                    } else {
                        Format::text("let")
                            .then(Format::Line)
                            .then(Format::text(if used { shown.as_str() } else { "_" }))
                            .then(Format::text(if self.pp.unicode { " ←" } else { " <-" }))
                            .then(Format::Line)
                            .then(action)
                    };
                    self.bind(shown, binder_type);
                    (node(step), Some(body.clone()))
                }
            };
            steps = steps.then(Format::text("\n")).then(step);
            match next {
                Some(next) => e = next,
                None => return Ok(steps),
            }
        }
    }

    /// `[start : stop : step]`, a start of `0` and a step of `1` left out (`delabRange`).
    fn legacy_range(&mut self, args: &[Expr]) -> Doc {
        // `Expr.nat?`.
        let is = |e: &Expr, value: u64| {
            let (_, parts) = spine(e);
            ofnat_literal(e)
                && matches!(parts[1].node(), ExprNode::Lit { literal: Literal::Nat(n) }
                    if n.to_u64() == Some(value))
        };
        // `syntax:max "[" withoutPosition(term ":" term ":" term) "]"`: tokens without spaces.
        let mut doc = Format::text("[");
        if !is(&args[0], 0) {
            doc = doc.then(self.with_trailing(false, |printer| printer.doc(&args[0], 0))?);
        }
        doc = doc
            .then(Format::text(":"))
            .then(self.with_trailing(false, |printer| printer.doc(&args[1], 0))?);
        if !is(&args[2], 1) {
            doc = doc
                .then(Format::text(":"))
                .then(self.with_trailing(false, |printer| printer.doc(&args[2], 0))?);
        }
        Ok(node(doc.then(Format::text("]"))))
    }

    /// `function` applied to `args` as its unexpander prints it, when one of this module's is in
    /// force and its pattern matches.
    pub(super) fn imported_notation(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
        outer: u32,
    ) -> Result<Option<Format>, Unsupported> {
        let text = name.to_display_string();
        let Some(arity) = arity(&text) else {
            return Ok(None);
        };
        // Each is registered by the module that declares its notation: without that import the
        // pin prints the application.
        if args.len() < arity || !self.registered(&text) {
            return Ok(None);
        }
        let (taken, rest) = args.split_at(arity);
        if let Some(outer) = self.context_of(rest, outer) {
            return self.unexpander(&text, taken, outer);
        }
        let saved = std::mem::replace(&mut self.trailing, true);
        let printed = self.unexpander(&text, taken, MAX_PREC);
        self.trailing = saved;
        let Some(printed) = printed? else {
            return Ok(None);
        };
        self.applied_to(name, levels, args, arity, printed, outer)
            .map(Some)
    }

    /// The precedence a notation is printed at: its context's, or `None` where it is the head of
    /// an application to `rest`.
    fn context_of(&self, rest: &[Expr], outer: u32) -> Option<u32> {
        rest.is_empty().then_some(outer)
    }

    /// The printed notation of the first `arity` arguments applied to the others.
    fn applied_to(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
        arity: usize,
        head: Format,
        outer: u32,
    ) -> Doc {
        let kinds = self.param_kinds(name, levels, args);
        if app_explicit(args.len(), &kinds)
            || kinds[arity..args.len()]
                .iter()
                .any(|kind| kind.info != BinderInfo::Default || kind.default.is_some())
        {
            return Err(Unsupported(
                "a notation applied to an argument that is not explicit",
            ));
        }
        let mut doc = head;
        let mut open = false;
        for (index, arg) in args.iter().enumerate().skip(arity) {
            let (argument, bare) = self.argument(arg, index + 1 == args.len())?;
            doc = doc.then(Format::Line).then(argument);
            open = bare;
        }
        Ok(self.applied(node(doc), open, outer))
    }

    fn unexpander(
        &mut self,
        text: &str,
        args: &[Expr],
        outer: u32,
    ) -> Result<Option<Format>, Unsupported> {
        if let Some(infix) = INFIXES.iter().find(|infix| infix.function == text) {
            return self
                .infix(infix, &args[infix.left], &args[infix.right], outer)
                .map(Some);
        }
        Ok(Some(match text {
            // `notation "∅" => EmptyCollection.emptyCollection`.
            "EmptyCollection.emptyCollection" => Format::text("∅"),
            // `prefix:100 "~~~"`, `postfix:max "⁻¹"`.
            "Complement.complement" => {
                let trailing = self.trailing && 100 >= outer;
                let operand = self.with_trailing(trailing, |printer| printer.doc(&args[2], 100))?;
                paren_doc(node(Format::text("~~~").then(operand)), 100, outer)
            }
            "Inv.inv" => node(self.operand(&args[2])?.then(Format::text("⁻¹"))),
            // `trailing_parser:75 " ▸ " >> sepBy1 (termParser 75) " ▸ "`: a left operand that
            // ends at 75 or below would take the `▸` itself.
            "Eq.rec" | "Eq.ndrec" => {
                let proof = self.with_trailing(true, |printer| printer.doc(&args[5], 76))?;
                let trailing = self.trailing && 75 >= outer;
                let value = self.with_trailing(trailing, |printer| printer.doc(&args[3], 75))?;
                let doc = proof
                    .then(Format::text(" ▸"))
                    .then(Format::Line)
                    .then(value);
                paren_doc(node(doc), 75, outer)
            }
            "GetElem.getElem" => self.indexed(&args[5], &args[6], "]")?,
            "GetElem?.getElem?" => self.indexed(&args[5], &args[6], "]?")?,
            "GetElem?.getElem!" => self.indexed(&args[6], &args[7], "]!")?,
            // `num noWs "#" noWs term:max`; the pattern wants a numeral on the left.
            "BitVec.ofNat" => {
                let value = self.with_trailing(true, |printer| printer.doc(&args[1], 0))?;
                let digits = flat(&value);
                if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return Ok(None);
                }
                node(
                    Format::text(format!("{digits}#"))
                        .then(self.with_trailing(true, |p| p.doc(&args[0], MAX_PREC))?),
                )
            }
            "BitVec.ofNatLT" => node(
                self.operand(&args[1])?
                    .then(Format::text("#'"))
                    .then(self.operand(&args[2])?),
            ),
            // `{a, b, c}` is `insert a (insert b {c})`; a tail that is not one of these keeps
            // the `insert` printed.
            "Singleton.singleton" => self.bracketed("{", &args[3..4], "}")?,
            "Insert.insert" => {
                let mut elements = vec![args[3].clone()];
                let mut rest = args[4].clone();
                loop {
                    self.tick()?;
                    let (head, inner) = spine(&rest);
                    let ExprNode::Const { name, .. } = head.node() else {
                        return Ok(None);
                    };
                    match (name.to_display_string().as_str(), inner.as_slice()) {
                        ("Insert.insert", [_, _, _, element, tail]) => {
                            elements.push(element.clone());
                            rest = tail.clone();
                        }
                        ("Singleton.singleton", [_, _, _, element]) => {
                            elements.push(element.clone());
                            break;
                        }
                        _ => return Ok(None),
                    }
                }
                self.bracketed("{", &elements, "}")?
            }
            "Vector.mk" => {
                let (head, inner) = spine(&args[2]);
                let ExprNode::Const { name, .. } = head.node() else {
                    return Ok(None);
                };
                let elements = match (name.to_display_string().as_str(), inner.as_slice()) {
                    ("List.toArray", [_, list]) => self.list_literal_elements(list)?,
                    ("Array.empty", [_]) => Some(Vec::new()),
                    (made, [_, elements @ ..]) if made.starts_with("Array.mkArray") => {
                        Some(elements.to_vec())
                    }
                    _ => None,
                };
                let Some(elements) = elements else {
                    return Ok(None);
                };
                self.bracketed("#v[", &elements, "]")?
            }
            _ => self.bracketed("#[", &args[1..], "]")?,
        }))
    }

    fn operand(&mut self, e: &Expr) -> Doc {
        self.with_trailing(true, |printer| printer.doc(e, MAX_PREC))
    }

    /// `xs[i]`: `syntax:max term noWs "[" withoutPosition(term) "]"` (`Init/GetElem.lean:81`).
    fn indexed(&mut self, collection: &Expr, index: &Expr, close: &'static str) -> Doc {
        let collection = self.operand(collection)?;
        let index = self.with_trailing(false, |printer| printer.doc(index, 0))?;
        Ok(node(
            collection
                .then(Format::text("["))
                .then(index)
                .then(Format::text(close)),
        ))
    }

    /// Comma-separated terms between brackets.
    fn bracketed(&mut self, open: &'static str, elements: &[Expr], close: &'static str) -> Doc {
        let mut doc = Format::text(open);
        for (index, element) in elements.iter().enumerate() {
            if index > 0 {
                doc = doc.then(Format::text(",")).then(Format::Line);
            }
            doc = doc.then(self.with_trailing(false, |printer| printer.doc(element, 0))?);
        }
        Ok(node(doc.then(Format::text(close))))
    }

    fn infix(&mut self, infix: &Infix, left: &Expr, right: &Expr, outer: u32) -> Doc {
        let Infix {
            precedence,
            left_precedence,
            right_precedence,
            ..
        } = *infix;
        // `infixl:65 " + "`: the token's trailing space is a line.
        let lhs = self.with_trailing(true, |printer| printer.doc(left, left_precedence))?;
        // A right operand that is a bare `fun` would absorb a token after the operation: the
        // parenthesizer brackets the operation whole there, `(id = fun x => x) ∧ True`, as it
        // does an application ending so. A `fun` operand that nothing follows is left bare, as
        // an application's last argument is (`argument`): the pin prints
        // `(fun x => x) = fun x => x`.
        let bare_fun = self.open_ended(strip_mdata(right));
        // A second `∈` at the same precedence would bind inside the right operand.
        let membership = infix.function == "Membership.mem";
        let open = self.trailing
            && precedence >= outer
            && (bare_fun || (membership && outer == precedence));
        let trailing = self.trailing && precedence >= outer && !open;
        let rhs = if !trailing && bare_fun {
            self.with_trailing(false, |printer| printer.doc(right, 0))?
        } else {
            self.with_trailing(trailing, |printer| printer.doc(right, right_precedence))?
        };
        // Only the four infixes with paired spellings in `Init.Notation`.
        let symbol = match (self.pp.unicode, infix.symbol) {
            (false, "≤") => "<=",
            (false, "≥") => ">=",
            (false, "∧") => "/\\",
            (false, "∨") => "\\/",
            (_, symbol) => symbol,
        };
        let doc = node(
            lhs.then(Format::text(format!(" {symbol}")))
                .then(Format::Line)
                .then(rhs),
        );
        Ok(if open {
            paren_doc(doc, 0, 1)
        } else {
            paren_doc(doc, precedence, outer)
        })
    }
}
