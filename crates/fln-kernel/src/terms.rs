//! Pure structural functions over `fln-core` terms that the judgments in `tc` and `admit` rely on:
//! application spines, literal unfolding, level substitution, structural equality, name surgery.
//!
//! They are here rather than in `fln-core` because a defect in any of them could change a verdict,
//! so they belong inside this crate's line-count covenant (plan section 8.1, bead
//! `franken_lean-z8j.1.17`).

use std::collections::HashMap;

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal, NatLit};
use fln_core::level::{Level, LevelView};
use fln_core::name::{LeafView, Name};

/// Split an application spine into `(head, args-left-to-right)`.
pub(crate) fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args: Vec<Expr> = Vec::new();
    let mut head = e.clone();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        let next = f.clone();
        head = next;
    }
    args.reverse();
    (head, args)
}

/// Like [`app_spine`], skipping `MData` wrappers in function position and
/// reporting whether any wrapper was skipped.
pub(crate) fn app_spine_skipping_mdata_flag(e: &Expr) -> (Expr, Vec<Expr>, bool) {
    let mut args: Vec<Expr> = Vec::new();
    let mut head = e.clone();
    let mut skipped_mdata = false;
    loop {
        match head.node() {
            ExprNode::App { f, a } => {
                args.push(a.clone());
                head = f.clone();
            }
            ExprNode::MData { expr, .. } => {
                skipped_mdata = true;
                head = expr.clone();
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args, skipped_mdata)
}

pub(crate) fn app_spine_skipping_mdata(e: &Expr) -> (Expr, Vec<Expr>) {
    let (head, args, _) = app_spine_skipping_mdata_flag(e);
    (head, args)
}

/// Left fold of applications.
pub(crate) fn fold_app(head: Expr, args: impl Iterator<Item = Expr>) -> Expr {
    let mut out = head;
    for a in args {
        out = Expr::app(out, a);
    }
    out
}

/// True when stripping `MData` wrappers leaves an application.
pub(crate) fn peels_to_app(e: &Expr) -> bool {
    let mut current = e;
    while let ExprNode::MData { expr, .. } = current.node() {
        current = expr;
    }
    matches!(current.node(), ExprNode::App { .. })
}

/// Pin `is_eager_reduce`: application with head `eagerReduce` and arity 2.
pub(crate) fn is_eager_reduce_argument(e: &Expr) -> bool {
    let mut head = e;
    let mut arity = 0u8;
    while let ExprNode::App { f, .. } = head.node() {
        arity += 1;
        if arity > 2 {
            return false;
        }
        head = f;
    }
    arity == 2
        && matches!(
            head.node(),
            ExprNode::Const { name, .. }
                if matches!(name.leaf_view(), LeafView::Str(s) if s == "eagerReduce")
                    && name.parent().is_anonymous()
        )
}

/// Predecessor of a positive [`NatLit`] via plain limb borrow walk.
pub(crate) fn nat_lit_pred(value: &NatLit) -> NatLit {
    let mut limbs = value.limbs_le().to_vec();
    for limb in limbs.iter_mut() {
        if *limb > 0 {
            *limb -= 1;
            break;
        }
        *limb = u64::MAX;
    }
    NatLit::from_limbs_le(limbs)
}

/// `nat_lit_to_constructor` (inductive.cpp:1191): `0 -> Nat.zero`,
/// `n -> Nat.succ (n-1 : lit)`.
pub(crate) fn nat_lit_to_constructor(value: &NatLit) -> Expr {
    let nat = Name::str(Name::anonymous(), "Nat");
    if value.to_u64() == Some(0) {
        return Expr::const_(Name::str(nat, "zero"), Vec::new());
    }
    Expr::app(
        Expr::const_(Name::str(nat, "succ"), Vec::new()),
        Expr::lit(Literal::Nat(nat_lit_pred(value))),
    )
}

/// `string_lit_to_constructor` (inductive.cpp:1200): expands a string literal
/// into `String.ofList (List.cons.{0} Char (Char.ofNat c) ...)`.
pub(crate) fn string_lit_to_constructor(value: &str) -> Expr {
    let char_const = Expr::const_(Name::str(Name::anonymous(), "Char"), Vec::new());
    let list = Name::str(Name::anonymous(), "List");
    let cons = Expr::app(
        Expr::const_(Name::str(list.clone(), "cons"), vec![Level::zero()]),
        char_const.clone(),
    );
    let nil = Expr::app(
        Expr::const_(Name::str(list, "nil"), vec![Level::zero()]),
        char_const.clone(),
    );
    let char_of_nat = Expr::const_(
        Name::str(Name::str(Name::anonymous(), "Char"), "ofNat"),
        Vec::new(),
    );
    let mut spine = nil;
    for c in value.chars().rev() {
        let code = Expr::lit(Literal::Nat(NatLit::from_u64(u64::from(u32::from(c)))));
        spine = Expr::app(
            Expr::app(cons.clone(), Expr::app(char_of_nat.clone(), code)),
            spine,
        );
    }
    Expr::app(
        Expr::const_(
            Name::str(Name::str(Name::anonymous(), "String"), "ofList"),
            Vec::new(),
        ),
        spine,
    )
}

/// True iff `name` is exactly `<root>.<leaf>` at the top level.
pub(crate) fn is_name2(name: &Name, root: &str, leaf: &str) -> bool {
    if !matches!(name.leaf_view(), LeafView::Str(s) if s == leaf) {
        return false;
    }
    let Some(parent) = name.parent_ref() else {
        return false;
    };
    matches!(parent.leaf_view(), LeafView::Str(s) if s == root)
        && parent.parent_ref().is_none_or(Name::is_anonymous)
}

/// Returns `Some(leaf)` iff `name` is `Nat.<leaf>`.
pub(crate) fn nat_op_leaf(name: &Name) -> Option<&str> {
    let LeafView::Str(leaf) = name.leaf_view() else {
        return None;
    };
    let parent = name.parent_ref()?;
    let is_nat = matches!(parent.leaf_view(), LeafView::Str(s) if s == "Nat")
        && parent.parent_ref().is_none_or(Name::is_anonymous);
    if is_nat { Some(leaf) } else { None }
}

/// `is_nat_zero` (pin type_checker.cpp:943): `Nat.zero` or literal `0`.
pub(crate) fn is_nat_zero_expr(e: &Expr) -> bool {
    match e.node() {
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => value.to_u64() == Some(0),
        ExprNode::Const { name, levels } => levels.is_empty() && is_name2(name, "Nat", "zero"),
        _ => false,
    }
}

/// `is_nat_succ` (pin type_checker.cpp:947): peels positive literal or `Nat.succ x`.
pub(crate) fn nat_succ_peel(e: &Expr) -> Option<Expr> {
    if let ExprNode::Lit {
        literal: Literal::Nat(value),
    } = e.node()
    {
        if value.to_u64() == Some(0) {
            return None;
        }
        return Some(Expr::lit(Literal::Nat(nat_lit_pred(value))));
    }
    if let ExprNode::App { f, a } = e.node()
        && let ExprNode::Const { name, levels } = f.node()
        && levels.is_empty()
        && is_name2(name, "Nat", "succ")
    {
        return Some(a.clone());
    }
    None
}

/// `Bool.true` / `Bool.false`.
pub(crate) fn bool_const_expr(value: bool) -> Expr {
    let bool_name = Name::str(Name::anonymous(), "Bool");
    Expr::const_(
        Name::str(bool_name, if value { "true" } else { "false" }),
        Vec::new(),
    )
}

/// Iterative post-order level-parameter substitution (stack-safe on 24-bit
/// legal succ/max/imax spines).
pub(crate) fn substitute_level(level: &Level, params: &[Name], levels: &[Level]) -> Level {
    if !level.has_param() {
        return level.clone();
    }
    if let LevelView::Param(name) = level.view() {
        return params
            .iter()
            .position(|p| p == name)
            .and_then(|i| levels.get(i))
            .cloned()
            .unwrap_or_else(|| level.clone());
    }
    let mut done: HashMap<Level, Level> = HashMap::new();
    let mut stack = vec![(level.clone(), false)];
    while let Some((current, exit)) = stack.pop() {
        if done.contains_key(&current) {
            continue;
        }
        if !current.has_param() {
            done.insert(current.clone(), current);
            continue;
        }
        if !exit {
            stack.push((current.clone(), true));
            match current.view() {
                LevelView::Succ(inner) => {
                    if inner.has_param() && !done.contains_key(inner) {
                        stack.push((inner.clone(), false));
                    }
                }
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    if b.has_param() && !done.contains_key(b) {
                        stack.push((b.clone(), false));
                    }
                    if a.has_param() && !done.contains_key(a) {
                        stack.push((a.clone(), false));
                    }
                }
                _ => {}
            }
            continue;
        }
        let substituted = match current.view() {
            LevelView::Zero => Level::zero(),
            LevelView::Param(name) => params
                .iter()
                .position(|p| p == name)
                .and_then(|i| levels.get(i))
                .cloned()
                .unwrap_or_else(|| current.clone()),
            LevelView::Succ(inner) => done
                .get(inner)
                .cloned()
                .unwrap_or_else(|| inner.clone())
                .succ()
                .unwrap_or_else(|_| current.clone()),
            LevelView::Max(a, b) => Level::try_smart_max(
                done.get(a).cloned().unwrap_or_else(|| a.clone()),
                done.get(b).cloned().unwrap_or_else(|| b.clone()),
            )
            .unwrap_or_else(|_| current.clone()),
            LevelView::IMax(a, b) => Level::try_kernel_imax(
                done.get(a).cloned().unwrap_or_else(|| a.clone()),
                done.get(b).cloned().unwrap_or_else(|| b.clone()),
            )
            .unwrap_or_else(|_| current.clone()),
            LevelView::MVar(_) => current.clone(),
        };
        done.insert(current, substituted);
    }
    done.get(level).cloned().unwrap_or_else(|| level.clone())
}

/// Iterative scan for the first universe parameter in `level` not present in `declared`.
pub(crate) fn collect_undeclared_param(level: &Level, declared: &[Name], found: &mut Option<Name>) {
    if found.is_some() || !level.has_param() {
        return;
    }
    let mut stack = vec![level.clone()];
    while let Some(current) = stack.pop() {
        if found.is_some() || !current.has_param() {
            continue;
        }
        match current.view() {
            LevelView::Param(name) => {
                if !declared.contains(name) {
                    *found = Some(name.clone());
                    return;
                }
            }
            LevelView::Succ(inner) => stack.push(inner.clone()),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                stack.push(b.clone());
                stack.push(a.clone());
            }
            _ => {}
        }
    }
}

/// `has_loose_bvars_in_domain` (pin expr.cpp:370): does `bvar vidx` occur in a
/// (transitively relevant) Π domain of `b`? Iterative for stack safety.
pub(crate) fn has_loose_bvars_in_domain(b: &Expr, vidx: u32, strict: bool) -> bool {
    let mut stack = vec![(b, vidx)];
    while let Some((start, start_index)) = stack.pop() {
        let mut current = start;
        let mut index = start_index;
        loop {
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = current.node()
            else {
                if !strict && current.has_loose_bvar(index) {
                    return true;
                }
                break;
            };
            if binder_type.has_loose_bvar(index) {
                if *binder_info == BinderInfo::Default {
                    return true;
                }
                stack.push((body, index.saturating_add(1)));
                current = body;
                index = 0;
                continue;
            }
            current = body;
            index = index.saturating_add(1);
        }
    }
    false
}

/// Does `e` mention any of `names` as a `Const` head? Iterative for stack safety.
pub(crate) fn expr_mentions_any(e: &Expr, names: &[Name]) -> bool {
    let mut stack = vec![e];
    while let Some(current) = stack.pop() {
        match current.node() {
            ExprNode::Const { name, .. } => {
                if names.contains(name) {
                    return true;
                }
            }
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
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    false
}

/// `infer_implicit` (pin expr.cpp:480, strict): mark leading Π binders implicit
/// when a later domain transitively references them.
pub(crate) fn infer_implicit_strict(t: &Expr) -> Expr {
    let mut spine = Vec::new();
    let mut current = t;
    while let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = current.node()
    {
        spine.push((binder_name.clone(), binder_type.clone(), *binder_info));
        current = body;
    }
    let mut acc = current.clone();
    for (binder_name, binder_type, binder_info) in spine.into_iter().rev() {
        let info = if binder_info != BinderInfo::Default {
            binder_info
        } else if has_loose_bvars_in_domain(&acc, 0, true) {
            BinderInfo::Implicit
        } else {
            BinderInfo::Default
        };
        acc = Expr::forall_e(binder_name, binder_type, acc, info);
    }
    acc
}

/// `consumeTypeAnnotations` (Lean/Expr.lean:1741): strip head applications of
/// `outParam`/`semiOutParam` (arity 1) and `optParam`/`autoParam` (arity 2).
pub(crate) fn consume_type_annotations(e: &Expr) -> Expr {
    fn gadget(e: &Expr) -> Option<Expr> {
        let mut args: Vec<&Expr> = Vec::new();
        let mut head = e;
        while let ExprNode::App { f, a } = head.node() {
            args.push(a);
            head = f;
        }
        args.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return None;
        };
        if !name.parent().is_anonymous() {
            return None;
        }
        match name.leaf_view() {
            LeafView::Str(s) if (s == "outParam" || s == "semiOutParam") && args.len() == 1 => {
                Some(args[0].clone())
            }
            LeafView::Str(s) if (s == "optParam" || s == "autoParam") && args.len() == 2 => {
                Some(args[0].clone())
            }
            _ => None,
        }
    }
    let mut current = e.clone();
    while let Some(inner) = gadget(&current) {
        current = inner;
    }
    current
}

/// `Name.hasMacroScopes` (Init/Meta/Defs.lean): skips trailing numeric scopes
/// and checks whether the first string component is `_hyg`.
pub(crate) fn name_has_macro_scopes(n: &Name) -> bool {
    let mut cur = n;
    loop {
        match cur.leaf_view() {
            LeafView::Num(_) => match cur.parent_ref() {
                Some(p) => cur = p,
                None => return false,
            },
            LeafView::Str(s) => return s == "_hyg",
            LeafView::Anonymous => return false,
        }
    }
}

/// `Name.appendAfter` (Init/Meta/Defs.lean:317): macro-scope aware suffix append.
pub(crate) fn name_append_after(n: &Name, suffix: &str) -> Name {
    #[derive(Clone)]
    enum Comp {
        Str(String),
        Num(u64),
    }
    fn split(n: &Name) -> Vec<Comp> {
        let mut out = Vec::new();
        let mut cur = n;
        loop {
            match cur.leaf_view() {
                LeafView::Str(s) => out.push(Comp::Str(s.to_string())),
                LeafView::Num(v) => out.push(Comp::Num(v)),
                LeafView::Anonymous => break,
            }
            match cur.parent_ref() {
                Some(p) => cur = p,
                None => break,
            }
        }
        out.reverse();
        out
    }
    fn rebuild(comps: &[Comp], onto: Name) -> Name {
        let mut cur = onto;
        for c in comps {
            cur = match c {
                Comp::Str(s) => Name::str(cur, s.clone()),
                Comp::Num(v) => Name::num(cur, *v),
            };
        }
        cur
    }
    fn append_base(n: &Name, suffix: &str) -> Name {
        match n.leaf_view() {
            LeafView::Str(s) => Name::str(n.parent(), format!("{s}{suffix}")),
            _ => Name::str(n.clone(), suffix.to_string()),
        }
    }
    if !name_has_macro_scopes(n) {
        return append_base(n, suffix);
    }
    let comps = split(n);
    let Some(marker) = comps
        .iter()
        .position(|c| matches!(c, Comp::Str(s) if s == "_@"))
    else {
        return append_base(n, suffix);
    };
    let base = rebuild(&comps[..marker], Name::anonymous());
    let appended = append_base(&base, suffix);
    rebuild(&comps[marker..], appended)
}

/// `name::replace_prefix(prefix, anonymous)` (inductive.cpp:670): strip `prefix`
/// from the front of `n` when it matches.
pub(crate) fn name_strip_prefix(n: &Name, prefix: &Name) -> Name {
    fn components(n: &Name) -> Vec<Name> {
        let mut out = Vec::new();
        let mut cur = n.clone();
        while !cur.is_anonymous() {
            out.push(cur.clone());
            cur = cur.parent();
        }
        out.reverse();
        out
    }
    let n_parts = components(n);
    let p_parts = components(prefix);
    if p_parts.is_empty() || p_parts.len() > n_parts.len() || n_parts[p_parts.len() - 1] != *prefix
    {
        return n.clone();
    }
    let mut rebuilt = Name::anonymous();
    for part in &n_parts[p_parts.len()..] {
        rebuilt = match part.leaf_view() {
            LeafView::Str(s) => Name::str(rebuilt, s.to_string()),
            LeafView::Num(v) => Name::num(rebuilt, v),
            LeafView::Anonymous => rebuilt,
        };
    }
    rebuilt
}

/// Pin `expr_eq_fn<false>` (`kernel/expr_eq_fn.cpp`): structural expression
/// equality ignoring binder names and binder infos.
pub(crate) fn pin_expr_eq(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    match (a.node(), b.node()) {
        (ExprNode::BVar { idx: i1 }, ExprNode::BVar { idx: i2 }) => i1 == i2,
        (ExprNode::FVar { id: id1 }, ExprNode::FVar { id: id2 }) => id1 == id2,
        (ExprNode::Sort { level: l1 }, ExprNode::Sort { level: l2 }) => l1 == l2,
        (
            ExprNode::Const {
                name: n1,
                levels: l1,
            },
            ExprNode::Const {
                name: n2,
                levels: l2,
            },
        ) => n1 == n2 && l1 == l2,
        (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
            pin_expr_eq(f1, f2) && pin_expr_eq(a1, a2)
        }
        (
            ExprNode::Lam {
                binder_type: t1,
                body: b1,
                ..
            },
            ExprNode::Lam {
                binder_type: t2,
                body: b2,
                ..
            },
        )
        | (
            ExprNode::ForallE {
                binder_type: t1,
                body: b1,
                ..
            },
            ExprNode::ForallE {
                binder_type: t2,
                body: b2,
                ..
            },
        ) => pin_expr_eq(t1, t2) && pin_expr_eq(b1, b2),
        (
            ExprNode::LetE {
                type_: t1,
                value: v1,
                body: b1,
                ..
            },
            ExprNode::LetE {
                type_: t2,
                value: v2,
                body: b2,
                ..
            },
        ) => pin_expr_eq(t1, t2) && pin_expr_eq(v1, v2) && pin_expr_eq(b1, b2),
        (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) => l1 == l2,
        (ExprNode::MData { expr: e1, .. }, ExprNode::MData { expr: e2, .. }) => pin_expr_eq(e1, e2),
        (
            ExprNode::Proj {
                struct_name: n1,
                idx: i1,
                expr: e1,
            },
            ExprNode::Proj {
                struct_name: n2,
                idx: i2,
                expr: e2,
            },
        ) => n1 == n2 && i1 == i2 && pin_expr_eq(e1, e2),
        _ => false,
    }
}
