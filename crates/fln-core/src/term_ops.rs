//! Bounded `Expr` and `Level` rendering for `fln-kernel`'s refusal messages (bead
//! `fln-rc1218-bridge-program-gtxv.15`).
//!
//! Only message text comes from here, never a judgment: a defect in this module can garble the
//! explanation of a refusal but cannot change a verdict. The structural functions a verdict does
//! depend on live in `fln-kernel`'s own `terms` module, inside its line-count covenant.

#![forbid(unsafe_code)]

use crate::expr::{Expr, ExprNode, Literal};
use crate::level::{Level, LevelView};

/// Bounded level rendering for diagnostic messages (never part of a judgment).
pub fn brief_level(level: &Level, fuel: usize) -> String {
    if fuel == 0 {
        return "..".to_string();
    }
    match level.view() {
        LevelView::Zero => "0".to_string(),
        LevelView::Param(name) => name.to_display_string(),
        LevelView::MVar(_) => "mvar".to_string(),
        LevelView::Succ(inner) => format!("{}+1", brief_level(inner, fuel - 1)),
        LevelView::Max(a, b) => format!(
            "max({},{})",
            brief_level(a, fuel - 1),
            brief_level(b, fuel - 1)
        ),
        LevelView::IMax(a, b) => format!(
            "imax({},{})",
            brief_level(a, fuel - 1),
            brief_level(b, fuel - 1)
        ),
    }
}

/// Human-readable kind label for one [`ExprNode`].
pub fn node_kind_name(node: &ExprNode) -> &'static str {
    match node {
        ExprNode::BVar { .. } => "bvar",
        ExprNode::FVar { .. } => "fvar",
        ExprNode::MVar { .. } => "mvar",
        ExprNode::Sort { .. } => "sort",
        ExprNode::Const { .. } => "const",
        ExprNode::App { .. } => "app",
        ExprNode::Lam { .. } => "lambda",
        ExprNode::ForallE { .. } => "forall",
        ExprNode::LetE { .. } => "let",
        ExprNode::MData { .. } => "mdata",
        ExprNode::Proj { .. } => "proj",
        ExprNode::Lit { .. } => "literal",
    }
}

/// Bounded, allocation-light term rendering for diagnostic messages only —
/// never part of a judgment. Fuel caps both depth and total size so adversarial
/// terms cannot blow up diagnostics (FL-INV-07).
pub fn brief_expr(e: &Expr, fuel: usize) -> String {
    if fuel == 0 {
        return "..".to_string();
    }
    match e.node() {
        ExprNode::BVar { idx } => format!("#{idx}"),
        ExprNode::FVar { id } => format!("fvar:{}", id.0.to_display_string()),
        ExprNode::MVar { .. } => "mvar".to_string(),
        ExprNode::Sort { level } => format!("Sort<{}>", brief_level(level, fuel)),
        ExprNode::Const { name, levels } => {
            if levels.is_empty() {
                name.to_display_string()
            } else {
                let rendered: Vec<String> = levels.iter().map(|l| brief_level(l, fuel)).collect();
                format!("{}.{{{}}}", name.to_display_string(), rendered.join(","))
            }
        }
        ExprNode::App { .. } => {
            let mut args = Vec::new();
            let mut head = e;
            while let ExprNode::App { f, a } = head.node() {
                args.push(a);
                head = f;
            }
            let mut out = format!("({}", brief_expr(head, fuel - 1));
            for arg in args.iter().rev() {
                out.push(' ');
                out.push_str(&brief_expr(arg, fuel - 1));
            }
            out.push(')');
            out
        }
        ExprNode::Lam { body, .. } => format!("(fun _ => {})", brief_expr(body, fuel - 1)),
        ExprNode::ForallE {
            binder_type, body, ..
        } => format!(
            "({} -> {})",
            brief_expr(binder_type, fuel - 1),
            brief_expr(body, fuel - 1)
        ),
        ExprNode::LetE { body, .. } => format!("(let _; {})", brief_expr(body, fuel - 1)),
        ExprNode::MData { expr, .. } => brief_expr(expr, fuel),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => format!(
            "({}.{} {})",
            struct_name.to_display_string(),
            idx,
            brief_expr(expr, fuel - 1)
        ),
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => match value.to_u64() {
            Some(v) => format!("lit:{v}"),
            None => format!("lit:<{} limbs>", value.limbs_le().len()),
        },
        ExprNode::Lit {
            literal: Literal::Str(value),
        } => {
            let mut shown: String = value.chars().take(16).collect();
            if shown.len() < value.len() {
                shown.push('…');
            }
            format!("lit:{shown:?}")
        }
    }
}

/// Structural first-divergence locator for mismatch DIAGNOSTICS only — never
/// part of a judgment. Iterative over app/let/binder spines so deep terms never
/// overflow the host stack (FL-INV-07).
pub fn first_divergence(t: &Expr, s: &Expr) -> Option<String> {
    fn level_shape(l: &Level) -> String {
        level_shape_fuel(l, 32)
    }
    fn level_shape_fuel(l: &Level, fuel: usize) -> String {
        let mut current = l;
        let mut offset = 0usize;
        while let LevelView::Succ(inner) = current.view() {
            offset = offset.saturating_add(1);
            current = inner;
        }
        if fuel == 0 {
            return if offset == 0 {
                "..".to_string()
            } else {
                format!("succ^{offset}(..)")
            };
        }
        let mut rendered = match current.view() {
            LevelView::Zero => "0".to_string(),
            LevelView::Param(p) => format!("param:{}", p.to_display_string()),
            LevelView::MVar(_) => "mvar".to_string(),
            LevelView::Max(a, b) => format!(
                "max({},{})",
                level_shape_fuel(a, fuel - 1),
                level_shape_fuel(b, fuel - 1)
            ),
            LevelView::IMax(a, b) => format!(
                "imax({},{})",
                level_shape_fuel(a, fuel - 1),
                level_shape_fuel(b, fuel - 1)
            ),
            LevelView::Succ(_) => unreachable!("succ towers are peeled above"),
        };
        for _ in 0..offset {
            rendered = format!("succ({rendered})");
        }
        rendered
    }
    fn levels_diff(path: &str, l1: &[Level], l2: &[Level]) -> Option<String> {
        if l1.len() != l2.len() {
            return Some(format!("{path}: {} vs {} levels", l1.len(), l2.len()));
        }
        for (i, (a, b)) in l1.iter().zip(l2).enumerate() {
            if a != b {
                return Some(format!(
                    "{path}.level[{i}]: {} vs {}",
                    level_shape(a),
                    level_shape(b)
                ));
            }
        }
        None
    }

    let mut current_t = t;
    let mut current_s = s;
    let mut path = String::from("root");
    loop {
        if current_t == current_s {
            return None;
        }
        match (current_t.node(), current_s.node()) {
            (ExprNode::BVar { idx: i1 }, ExprNode::BVar { idx: i2 }) => {
                return Some(format!("{path}: #{i1} vs #{i2}"));
            }
            (ExprNode::FVar { id: id1 }, ExprNode::FVar { id: id2 }) => {
                return Some(format!(
                    "{path}: fvar {} vs {}",
                    id1.0.to_display_string(),
                    id2.0.to_display_string()
                ));
            }
            (ExprNode::Sort { level: l1 }, ExprNode::Sort { level: l2 }) => {
                return Some(format!(
                    "{path}: Sort {} vs {}",
                    level_shape(l1),
                    level_shape(l2)
                ));
            }
            (
                ExprNode::Const {
                    name: n1,
                    levels: l1,
                },
                ExprNode::Const {
                    name: n2,
                    levels: l2,
                },
            ) => {
                return if n1 != n2 {
                    Some(format!(
                        "{path}: const {} vs {}",
                        n1.to_display_string(),
                        n2.to_display_string()
                    ))
                } else {
                    levels_diff(&path, l1, l2)
                        .or_else(|| Some(format!("{path}: consts differ undetectably")))
                };
            }
            (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
                if f1 != f2 {
                    current_t = f1;
                    current_s = f2;
                    path.push_str(".fn");
                    continue;
                }
                current_t = a1;
                current_s = a2;
                path.push_str(".arg");
            }
            (
                ExprNode::Lam {
                    binder_name: n1,
                    binder_type: t1,
                    body: b1,
                    binder_info: i1,
                },
                ExprNode::Lam {
                    binder_name: n2,
                    binder_type: t2,
                    body: b2,
                    binder_info: i2,
                },
            )
            | (
                ExprNode::ForallE {
                    binder_name: n1,
                    binder_type: t1,
                    body: b1,
                    binder_info: i1,
                },
                ExprNode::ForallE {
                    binder_name: n2,
                    binder_type: t2,
                    body: b2,
                    binder_info: i2,
                },
            ) => {
                if t1 != t2 {
                    current_t = t1;
                    current_s = t2;
                    path.push_str(".binder_type");
                    continue;
                }
                if b1 == b2 {
                    return if i1 != i2 {
                        Some(format!("{path}: binder info {i1:?} vs {i2:?}"))
                    } else if n1 != n2 {
                        Some(format!(
                            "{path}: binder name {} vs {}",
                            n1.to_display_string(),
                            n2.to_display_string()
                        ))
                    } else {
                        Some(format!("{path}: binders differ undetectably"))
                    };
                }
                current_t = b1;
                current_s = b2;
                path.push_str(".body");
            }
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
            ) => {
                if t1 != t2 {
                    current_t = t1;
                    current_s = t2;
                    path.push_str(".let_type");
                    continue;
                }
                if v1 != v2 {
                    current_t = v1;
                    current_s = v2;
                    path.push_str(".let_value");
                    continue;
                }
                current_t = b1;
                current_s = b2;
                path.push_str(".let_body");
            }
            (ExprNode::MData { expr: e1, .. }, ExprNode::MData { expr: e2, .. }) => {
                if e1 == e2 {
                    return Some(format!("{path}: metadata payloads differ"));
                }
                current_t = e1;
                current_s = e2;
                path.push_str(".mdata");
            }
            (ExprNode::MData { expr, .. }, _) => {
                if expr == current_s {
                    return Some(format!("{path}: metadata wrapper on the left only"));
                }
                current_t = expr;
            }
            (_, ExprNode::MData { expr, .. }) => {
                if current_t == expr {
                    return Some(format!("{path}: metadata wrapper on the right only"));
                }
                current_s = expr;
            }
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
            ) => {
                if n1 != n2 || i1 != i2 {
                    return Some(format!(
                        "{path}: proj {}.{} vs {}.{}",
                        n1.to_display_string(),
                        i1,
                        n2.to_display_string(),
                        i2
                    ));
                }
                current_t = e1;
                current_s = e2;
                path.push_str(".proj_expr");
            }
            (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) => {
                return (l1 != l2).then(|| {
                    format!(
                        "{path}: literal {} vs {}",
                        brief_expr(current_t, 1),
                        brief_expr(current_s, 1)
                    )
                });
            }
            (t_node, s_node) => {
                return Some(format!(
                    "{path}: node kind {} vs {}",
                    node_kind_name(t_node),
                    node_kind_name(s_node)
                ));
            }
        }
    }
}
