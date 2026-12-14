//! Native expansions for imported `scoped syntax` declarations from the pinned
//! `Init`/`Std` grammar census (`fln-imported-scoped-syntax-not-activated-lr35`).
//!
//! Each entry here mirrors the pinned Reference's `macro_rules` / `scoped infixl`
//! / `scoped notation` clause verbatim, using preresolved `_root_` globals and
//! fresh macro scopes (the same hygiene discipline as `expand_interpolation` and
//! `expand_debug_trace`). Scoped syntax whose expansion is not listed here stays
//! parsed as its census node and surfaces as `UnexpectedSyntax` (exit 5
//! capability nonanswer, FL-INV-07) rather than a lexical or trailing-input
//! rejection.

use super::*;

fn name(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

/// Whether `(module, decl)` has a native expansion supported by [`Expander::expand_scoped`].
pub(super) fn is_supported(module: &Name, decl: &Name) -> bool {
    let entries: &[(&[&str], &[&str])] = &[
        (&["Init", "Data", "Array", "Perm"], &["Array", "term_~_"]),
        (&["Init", "Data", "Vector", "Perm"], &["Vector", "term_~_"]),
        (&["Init", "Data", "List", "Basic"], &["List", "term_<+_"]),
        (&["Init", "Data", "List", "Basic"], &["List", "term_~_"]),
        (&["Init", "Data", "Int", "Basic"], &["Int", "term-[_+1]"]),
        (&["Init", "Data", "Rat", "Basic"], &["Rat", "term_/._"]),
        (
            &["Init", "Data", "BitVec", "Basic"],
            &["BitVec", "term__#'__"],
        ),
        (
            &["Std", "Do", "SPred", "Notation"],
            &["Std", "Do", "term⌜_⌝"],
        ),
        (
            &["Std", "Do", "SPred", "Notation"],
            &["Std", "Do", "term_⊢ₛ_"],
        ),
        (
            &["Std", "Do", "SPred", "Notation"],
            &["Std", "Do", "term⊢ₛ_"],
        ),
        (
            &["Std", "Do", "SPred", "Notation"],
            &["Std", "Do", "term_⊣⊢ₛ_"],
        ),
        (
            &["Std", "Do", "SPred", "Notation", "Basic"],
            &["Std", "Do", "termSpred(_)"],
        ),
    ];
    entries
        .iter()
        .any(|(m, d)| *module == name(m) && *decl == name(d))
}

impl Expander {
    fn next_hygiene_scope(&self) -> Result<u64, &'static str> {
        let scope = self
            .expansions
            .get()
            .checked_add(1)
            .ok_or("macro scope limit")?;
        self.expansions.set(scope);
        Ok(scope)
    }

    fn scoped_global(&self, path: &[&str], scope: u64) -> Result<Syntax, &'static str> {
        let declaration = name(path);
        let absolute = Name::from_components(["_root_"]).append_core(&declaration);
        Ok(Syntax::Ident {
            info: SourceInfo::None,
            raw_val: ByteSpan::empty_at(BytePos(0)).into(),
            val: fln_syntax::hygiene::add_macro_scope(&self.context, &absolute, scope)
                .map_err(|_| "a scoped expansion name that cannot take a macro scope")?,
            preresolved: vec![Preresolved::Decl {
                name: declaration,
                fields: Vec::new(),
            }],
        })
    }

    fn scoped_app(function: Syntax, arguments: Vec<Syntax>) -> Syntax {
        Syntax::node(
            crate::parser_kind(&["Term", "app"]),
            vec![function, null_node(arguments)],
        )
    }

    fn wrap_spred(inner: Syntax) -> Syntax {
        Syntax::node(
            name(&["Std", "Do", "termSpred(_)"]),
            vec![
                Syntax::atom(SourceInfo::None, "spred("),
                inner,
                Syntax::atom(SourceInfo::None, ")"),
            ],
        )
    }

    fn build_single_fun(binder_name: Syntax, binder_type: Option<Syntax>, body: Syntax) -> Syntax {
        let binder = match binder_type {
            Some(ty) => Syntax::node(
                crate::parser_kind(&["Term", "typeAscription"]),
                vec![
                    crate::hygienic_lparen(Syntax::atom(SourceInfo::None, "(")),
                    binder_name,
                    Syntax::atom(SourceInfo::None, ":"),
                    null_node(vec![ty]),
                    Syntax::atom(SourceInfo::None, ")"),
                ],
            ),
            None => binder_name,
        };
        Syntax::node(
            crate::parser_kind(&["Term", "fun"]),
            vec![
                Syntax::atom(SourceInfo::None, "fun"),
                Syntax::node(
                    crate::parser_kind(&["Term", "basicFun"]),
                    vec![
                        null_node(vec![binder]),
                        null_node(Vec::new()),
                        Syntax::atom(SourceInfo::None, "=>"),
                        body,
                    ],
                ),
            ],
        )
    }

    /// Expand one active imported `scoped syntax` node.
    ///
    /// Returns `Ok(None)` when the syntax shape falls outside the supported
    /// clauses (leaving the node untouched so elaboration reports an `FL-INV-07`
    /// capability stop rather than mis-expanding or rejecting).
    pub(super) fn expand_scoped(
        &self,
        kind: &Name,
        args: &[Syntax],
    ) -> Result<Option<Syntax>, &'static str> {
        if *kind == name(&["Array", "term_~_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "~" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Array", "Perm"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["Vector", "term_~_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "~" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Vector", "Perm"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["List", "term_<+_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "<+" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["List", "Sublist"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["List", "term_~_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "~" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["List", "Perm"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["Int", "term-[_+1]"]) {
            let [
                Syntax::Atom { val: open, .. },
                operand,
                Syntax::Atom { val: close, .. },
            ] = args
            else {
                return Ok(None);
            };
            if open != "-[" || close != "+1]" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Int", "negSucc"], scope)?,
                vec![operand.clone()],
            )));
        }
        if *kind == name(&["Rat", "term_/._"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "/." {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Rat", "divInt"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["BitVec", "term__#'__"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "#'" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["BitVec", "ofNatLT"], scope)?,
                vec![lhs.clone(), rhs.clone()],
            )));
        }
        if *kind == name(&["Std", "Do", "term⌜_⌝"]) {
            let [
                Syntax::Atom { val: open, .. },
                inner,
                Syntax::Atom { val: close, .. },
            ] = args
            else {
                return Ok(None);
            };
            if open != "⌜" || close != "⌝" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Std", "Do", "SPred", "pure"], scope)?,
                vec![inner.clone()],
            )));
        }
        if *kind == name(&["Std", "Do", "term_⊢ₛ_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "⊢ₛ" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Std", "Do", "SPred", "entails"], scope)?,
                vec![Self::wrap_spred(lhs.clone()), Self::wrap_spred(rhs.clone())],
            )));
        }
        if *kind == name(&["Std", "Do", "term⊢ₛ_"]) {
            let [Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "⊢ₛ" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            let pure_true = Self::scoped_app(
                self.scoped_global(&["Std", "Do", "SPred", "pure"], scope)?,
                vec![self.scoped_global(&["True"], scope)?],
            );
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Std", "Do", "SPred", "entails"], scope)?,
                vec![pure_true, Self::wrap_spred(rhs.clone())],
            )));
        }
        if *kind == name(&["Std", "Do", "term_⊣⊢ₛ_"]) {
            let [lhs, Syntax::Atom { val, .. }, rhs] = args else {
                return Ok(None);
            };
            if val != "⊣⊢ₛ" {
                return Ok(None);
            }
            let scope = self.next_hygiene_scope()?;
            return Ok(Some(Self::scoped_app(
                self.scoped_global(&["Std", "Do", "SPred", "bientails"], scope)?,
                vec![Self::wrap_spred(lhs.clone()), Self::wrap_spred(rhs.clone())],
            )));
        }
        if *kind == name(&["Std", "Do", "termSpred(_)"]) {
            let [
                Syntax::Atom { val: open, .. },
                inner,
                Syntax::Atom { val: close, .. },
            ] = args
            else {
                return Ok(None);
            };
            if open != "spred(" || close != ")" {
                return Ok(None);
            }
            return self.expand_spred_inner(inner);
        }
        Ok(None)
    }

    /// Mirrors `Std/Do/SPred/Notation/Basic.lean` (always active when
    /// `Std.Do.SPred.Notation.Basic` is admitted) and `Std/Do/SPred/Notation.lean`
    /// (logical connectives and quantifiers, active when `Std.Do.SPred.Notation`
    /// is also admitted).
    fn expand_spred_inner(&self, inner: &Syntax) -> Result<Option<Syntax>, &'static str> {
        let has_notation = self
            .scoped_expansion_kinds
            .contains(&name(&["Std", "Do", "term_⊢ₛ_"]));

        if let Syntax::Node {
            info, kind, args, ..
        } = inner
        {
            // `spred(term($t)) => pure t` (`Std/Do/SPred/Notation/Basic.lean:37`).
            if *kind == name(&["Std", "Do", "termTerm(_)"])
                && let [
                    Syntax::Atom { val: open, .. },
                    escaped,
                    Syntax::Atom { val: close, .. },
                ] = args.as_slice()
                && open == "term("
                && close == ")"
            {
                return Ok(Some(escaped.clone()));
            }
            // `spred(($P)) => (spred($P))` (`Basic.lean:42`).
            if *kind == crate::parser_kind(&["Term", "paren"])
                && let [open, body, close] = args.as_slice()
            {
                return Ok(Some(Syntax::Node {
                    info: *info,
                    kind: kind.clone(),
                    args: vec![open.clone(), Self::wrap_spred(body.clone()), close.clone()],
                }));
            }
            // `spred(($P : $t)) => (spred($P) : $t)` (`Basic.lean:45`).
            if *kind == crate::parser_kind(&["Term", "typeAscription"])
                && let [open, body, colon, ty, close] = args.as_slice()
            {
                return Ok(Some(Syntax::Node {
                    info: *info,
                    kind: kind.clone(),
                    args: vec![
                        open.clone(),
                        Self::wrap_spred(body.clone()),
                        colon.clone(),
                        ty.clone(),
                        close.clone(),
                    ],
                }));
            }
            // `spred(fun $xs* => $b) => fun $xs* => spred($b)` (`Basic.lean:43`).
            if *kind == crate::parser_kind(&["Term", "fun"])
                && let [
                    kw,
                    Syntax::Node {
                        info: basic_info,
                        kind: basic_kind,
                        args: basic_args,
                    },
                ] = args.as_slice()
                && *basic_kind == crate::parser_kind(&["Term", "basicFun"])
                && let [binders, ty, arrow, body] = basic_args.as_slice()
            {
                return Ok(Some(Syntax::Node {
                    info: *info,
                    kind: kind.clone(),
                    args: vec![
                        kw.clone(),
                        Syntax::Node {
                            info: *basic_info,
                            kind: basic_kind.clone(),
                            args: vec![
                                binders.clone(),
                                ty.clone(),
                                arrow.clone(),
                                Self::wrap_spred(body.clone()),
                            ],
                        },
                    ],
                }));
            }
            // `spred(if $c then $t else $e) => if $c then spred($t) else spred($e)` (`Basic.lean:44`).
            if *kind == name(&["termIfThenElse"])
                && let [if_kw, cond, then_kw, yes, else_kw, no] = args.as_slice()
            {
                return Ok(Some(Syntax::Node {
                    info: *info,
                    kind: kind.clone(),
                    args: vec![
                        if_kw.clone(),
                        cond.clone(),
                        then_kw.clone(),
                        Self::wrap_spred(yes.clone()),
                        else_kw.clone(),
                        Self::wrap_spred(no.clone()),
                    ],
                }));
            }

            if has_notation {
                // `∧`, `∨`, `→`, `↔` (`Std/Do/SPred/Notation.lean:37-41`).
                let binary_head: Option<&[&str]> = if *kind == name(&["term_∧_"]) {
                    Some(&["Std", "Do", "SPred", "and"])
                } else if *kind == name(&["term_∨_"]) {
                    Some(&["Std", "Do", "SPred", "or"])
                } else if *kind == crate::parser_kind(&["Term", "arrow"]) {
                    Some(&["Std", "Do", "SPred", "imp"])
                } else if *kind == name(&["term_↔_"]) {
                    Some(&["Std", "Do", "SPred", "iff"])
                } else {
                    None
                };
                if let Some(head) = binary_head
                    && let [lhs, _, rhs] = args.as_slice()
                {
                    let scope = self.next_hygiene_scope()?;
                    return Ok(Some(Self::scoped_app(
                        self.scoped_global(head, scope)?,
                        vec![Self::wrap_spred(lhs.clone()), Self::wrap_spred(rhs.clone())],
                    )));
                }
                // `¬ $P` (`Notation.lean:39`).
                if *kind == name(&["term¬_"])
                    && let [_, body] = args.as_slice()
                {
                    let scope = self.next_hygiene_scope()?;
                    return Ok(Some(Self::scoped_app(
                        self.scoped_global(&["Std", "Do", "SPred", "not"], scope)?,
                        vec![Self::wrap_spred(body.clone())],
                    )));
                }
                // `∀ ...` (`Std/Do/SPred/Notation.lean:46-54`): peel one binder step at a
                // time so non-matching shapes (such as lone `∀ (_ : ty), P`) fall through
                // to `Basic.lean:38` (`spred($t) => pure t`), matching the pin verbatim.
                if *kind == crate::parser_kind(&["Term", "forall"])
                    && let [kw, binders_node, opt_ty, comma, body] = args.as_slice()
                    && let Some((binder_name, binder_ty, next_body)) =
                        peel_spred_forall_step(kw, binders_node, opt_ty, comma, body)
                {
                    let scope = self.next_hygiene_scope()?;
                    let lambda =
                        Self::build_single_fun(binder_name, binder_ty, Self::wrap_spred(next_body));
                    return Ok(Some(Self::scoped_app(
                        self.scoped_global(&["Std", "Do", "SPred", "forall"], scope)?,
                        vec![lambda],
                    )));
                }
                // `∃ $xs:explicitBinders, $P` (`Notation.lean:42`).
                if *kind == name(&["term∃_,_"])
                    && let [_, explicit_binders, _, body] = args.as_slice()
                {
                    let Some(bound) = extract_exists_explicit_binders(explicit_binders) else {
                        return Ok(None);
                    };
                    let scope = self.next_hygiene_scope()?;
                    let mut result = Self::wrap_spred(body.clone());
                    for (binder_name, binder_ty) in bound.into_iter().rev() {
                        let lambda = Self::build_single_fun(binder_name, binder_ty, result);
                        result = Self::scoped_app(
                            self.scoped_global(&["Std", "Do", "SPred", "exists"], scope)?,
                            vec![lambda],
                        );
                    }
                    return Ok(Some(result));
                }
            }
        }

        // Fallback: `spred($t) => pure t` (`Basic.lean:38`).
        Ok(Some(inner.clone()))
    }
}

fn is_ident(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Ident { .. })
}

fn is_hole(syntax: &Syntax) -> bool {
    syntax.kind() == Some(&crate::parser_kind(&["Term", "hole"]))
}

fn is_simple_binder_atom(syntax: &Syntax) -> bool {
    is_ident(syntax) || is_hole(syntax)
}

fn optional_type_spec(syntax: &Syntax) -> Option<Option<Syntax>> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if *kind != name(&["null"]) {
        return None;
    }
    match args.as_slice() {
        [] => Some(None),
        [
            Syntax::Node {
                kind: spec_kind,
                args: spec_args,
                ..
            },
        ] if *spec_kind == crate::parser_kind(&["Term", "typeSpec"]) => {
            let [Syntax::Atom { val, .. }, ty] = spec_args.as_slice() else {
                return None;
            };
            (val == ":").then(|| Some(ty.clone()))
        }
        [Syntax::Atom { val, .. }, ty] if val == ":" => Some(Some(ty.clone())),
        _ => None,
    }
}

fn rebuild_forall(kw: &Syntax, binders: Vec<Syntax>, comma: &Syntax, body: &Syntax) -> Syntax {
    Syntax::node(
        crate::parser_kind(&["Term", "forall"]),
        vec![
            kw.clone(),
            null_node(binders),
            null_node(Vec::new()),
            comma.clone(),
            body.clone(),
        ],
    )
}

/// Exact one-step matcher for the nine `∀` clauses in `Std/Do/SPred/Notation.lean:46-54`.
/// Returns `(binder_name, binder_type, remaining_body_to_wrap_in_spred)` when one of the
/// nine clauses matches, or `None` so `expand_spred_inner` falls through to `Basic.lean:38`.
fn peel_spred_forall_step(
    kw: &Syntax,
    binders_node: &Syntax,
    opt_ty: &Syntax,
    comma: &Syntax,
    body: &Syntax,
) -> Option<(Syntax, Option<Syntax>, Syntax)> {
    let Syntax::Node {
        kind,
        args: raw_binders,
        ..
    } = binders_node
    else {
        return None;
    };
    if *kind != name(&["null"]) || raw_binders.is_empty() {
        return None;
    }
    let shared_ty = optional_type_spec(opt_ty)?;
    // Clauses 46-47: `∀ _, $P` and `∀ _ : $ty, $P`.
    if let [single] = raw_binders.as_slice()
        && is_hole(single)
    {
        return Some((single.clone(), shared_ty, body.clone()));
    }
    // Clauses 48-54 all require no trailing shared `: $ty`.
    if shared_ty.is_some() {
        return None;
    }
    let first = &raw_binders[0];
    let rest = &raw_binders[1..];
    // Clauses 49 & 52: `∀ $x:ident, $P` and `∀ $x:ident $xs*, $P`.
    if is_ident(first) {
        let next_body = if rest.is_empty() {
            body.clone()
        } else {
            rebuild_forall(kw, rest.to_vec(), comma, body)
        };
        return Some((first.clone(), None, next_body));
    }
    // Clauses 48, 50, 51, 53, 54: leading explicit bracketed binder `($first $xs* : $ty)`.
    let Syntax::Node {
        kind: binder_kind,
        args: binder_args,
        ..
    } = first
    else {
        return None;
    };
    if *binder_kind != crate::parser_kind(&["Term", "explicitBinder"]) {
        return None;
    }
    let [open, names_node, ty_spec, default_node, close] = binder_args.as_slice() else {
        return None;
    };
    let Syntax::Node {
        kind: def_kind,
        args: def_args,
        ..
    } = default_node
    else {
        return None;
    };
    if *def_kind != name(&["null"]) || !def_args.is_empty() {
        return None;
    }
    let Syntax::Node {
        kind: names_kind,
        args: binder_names,
        ..
    } = names_node
    else {
        return None;
    };
    if *names_kind != name(&["null"])
        || binder_names.is_empty()
        || !binder_names.iter().all(is_simple_binder_atom)
    {
        return None;
    }
    let ty = optional_type_spec(ty_spec)??;
    let head = &binder_names[0];
    let tail_names = &binder_names[1..];
    if is_hole(head) {
        // Clause 48: `∀ (_ $xs* : $ty), $P` — requires `rest.is_empty()` and non-empty `$xs*`.
        if !rest.is_empty() || tail_names.is_empty() {
            return None;
        }
        let remainder_binder = Syntax::node(
            crate::parser_kind(&["Term", "explicitBinder"]),
            vec![
                open.clone(),
                null_node(tail_names.to_vec()),
                ty_spec.clone(),
                default_node.clone(),
                close.clone(),
            ],
        );
        return Some((
            head.clone(),
            Some(ty),
            rebuild_forall(kw, vec![remainder_binder], comma, body),
        ));
    }
    // Clauses 50, 51, 53, 54: leading `$x:ident`.
    if !is_ident(head) {
        return None;
    }
    let next_body = if tail_names.is_empty() && rest.is_empty() {
        body.clone()
    } else {
        let mut next_binders = Vec::new();
        if !tail_names.is_empty() {
            next_binders.push(Syntax::node(
                crate::parser_kind(&["Term", "explicitBinder"]),
                vec![
                    open.clone(),
                    null_node(tail_names.to_vec()),
                    ty_spec.clone(),
                    default_node.clone(),
                    close.clone(),
                ],
            ));
        }
        next_binders.extend(rest.iter().cloned());
        rebuild_forall(kw, next_binders, comma, body)
    };
    Some((head.clone(), Some(ty), next_body))
}

fn extract_binder_ident(syntax: &Syntax) -> Option<Syntax> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if *kind != name(&["Lean", "binderIdent"]) {
        return None;
    }
    let [inner] = args.as_slice() else {
        return None;
    };
    is_simple_binder_atom(inner).then(|| inner.clone())
}

fn extract_exists_explicit_binders(syntax: &Syntax) -> Option<Vec<(Syntax, Option<Syntax>)>> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if *kind != name(&["Lean", "explicitBinders"]) {
        return None;
    }
    let [inner] = args.as_slice() else {
        return None;
    };
    let Syntax::Node {
        kind: inner_kind,
        args: inner_args,
        ..
    } = inner
    else {
        return None;
    };
    let mut out = Vec::new();
    if *inner_kind == name(&["Lean", "unbracketedExplicitBinders"]) {
        let [names_node, domain_node] = inner_args.as_slice() else {
            return None;
        };
        let Syntax::Node {
            kind: names_kind,
            args: binder_names,
            ..
        } = names_node
        else {
            return None;
        };
        if *names_kind != name(&["null"]) || binder_names.is_empty() {
            return None;
        }
        let ty = optional_type_spec(domain_node)?;
        for b in binder_names {
            out.push((extract_binder_ident(b)?, ty.clone()));
        }
    } else if *inner_kind == name(&["null"]) {
        for group in inner_args {
            let Syntax::Node {
                kind: group_kind,
                args: group_args,
                ..
            } = group
            else {
                return None;
            };
            if *group_kind != name(&["Lean", "bracketedExplicitBinders"]) {
                return None;
            }
            let [_, names_node, _, domain, _] = group_args.as_slice() else {
                return None;
            };
            let Syntax::Node {
                kind: names_kind,
                args: binder_names,
                ..
            } = names_node
            else {
                return None;
            };
            if *names_kind != name(&["null"]) || binder_names.is_empty() {
                return None;
            }
            for b in binder_names {
                out.push((extract_binder_ident(b)?, Some(domain.clone())));
            }
        }
    } else {
        return None;
    }
    (!out.is_empty()).then_some(out)
}
