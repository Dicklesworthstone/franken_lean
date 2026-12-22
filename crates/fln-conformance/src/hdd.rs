//! Hierarchical Delta Debugger (HDD) over `fln-parse`/`fln-syntax` Lean source
//! command trees, `fln-core::expr::Expr` DAGs, and `ConstantInfo` closures
//! (Breakthrough A8: §6.15, beads `fln-rc1218-bridge-program-gtxv.11` & `.12`).
//!
//! Strictly preserves [`FailureSignature`] at every accepted reduction step:
//! a candidate that passes or fails with a *different* failure class/resource
//! is never accepted into the shrink lineage.

use std::fmt::Write as _;

use fln_core::expr::{Expr, ExprNode, Literal, NatLit};
use fln_core::level::Level;
use fln_env::constants::ConstantInfo;
use fln_hash::domain::{Domain, hash};

use crate::campaign::{FailureSignature, ShrinkVerdict};

/// Canonical schema tag for self-contained HDD reproduction bundles.
pub const HDD_REPRO_BUNDLE_SCHEMA: &str = "fln.hdd-repro/1";

/// Result of a hierarchical delta-debugging shrink run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HddShrinkResult<T> {
    pub minimized: T,
    pub signature: FailureSignature,
    pub original_measure: usize,
    pub final_measure: usize,
    pub original_lines: usize,
    pub final_lines: usize,
    pub oracle_calls: usize,
    pub accepted_steps: usize,
    pub lineage: Vec<usize>,
    pub local_minimum: bool,
    pub minimized_sha256: String,
}

impl HddShrinkResult<String> {
    /// Emit a self-contained deterministic JSON repro bundle for a shrunk Lean source.
    #[must_use]
    pub fn to_repro_bundle_json(&self, target: &str) -> String {
        let mut out = String::with_capacity(512 + self.minimized.len());
        let _ = writeln!(
            out,
            "{{\"schema\":\"{HDD_REPRO_BUNDLE_SCHEMA}\",\"target\":{},\"failure_class\":{},\
             \"resource_class\":\"{:?}\",\"original_measure\":{},\"final_measure\":{},\
             \"original_lines\":{},\"final_lines\":{},\"oracle_calls\":{},\"accepted_steps\":{},\
             \"local_minimum\":{},\"minimized_sha256\":{},\"minimized_payload\":{}}}",
            json_str(target),
            json_str(&self.signature.class),
            self.signature.resource,
            self.original_measure,
            self.final_measure,
            self.original_lines,
            self.final_lines,
            self.oracle_calls,
            self.accepted_steps,
            self.local_minimum,
            json_str(&self.minimized_sha256),
            json_str(&self.minimized),
        );
        out
    }
}

/// Count total AST nodes in a [`fln_core::expr::Expr`] (DAG walk with structural count,
/// bounded so cyclic/huge graphs never stack-overflow).
#[must_use]
pub fn expr_node_count(expr: &Expr) -> usize {
    let mut stack = vec![expr];
    let mut count = 0usize;
    while let Some(cur) = stack.pop() {
        count = count.saturating_add(1);
        if count >= 100_000 {
            return count;
        }
        match cur.node() {
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                stack.push(inner);
            }
        }
    }
    count
}

fn non_empty_line_count(s: &str) -> usize {
    let n = s.lines().count();
    if n == 0 && !s.is_empty() { 1 } else { n }
}

/// Split Lean source into hierarchical command chunks using `fln_parse::partition_source_module`,
/// falling back cleanly to declaration-header blocks when the file contains syntax errors.
fn partition_source_commands(source: &str) -> Vec<String> {
    if let Ok(module) = fln_parse::partition_source_module(source.as_bytes()) {
        let mut chunks = Vec::new();
        for imp in &module.imports {
            chunks.push(format!("import {}\n", imp.to_display_string()));
        }
        for (_, cmd_bytes) in &module.commands {
            let chunk = String::from_utf8_lossy(cmd_bytes).trim().to_owned();
            if !chunk.is_empty() {
                chunks.push(chunk);
            }
        }
        if chunks.len() >= 2 {
            return chunks;
        }
    }

    // Fallback: group top-level Lean command starters into hierarchical blocks.
    let mut blocks: Vec<String> = Vec::new();
    let mut current = String::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        let starts_cmd = !line.starts_with(' ')
            && !line.starts_with('\t')
            && (trimmed.starts_with("def ")
                || trimmed.starts_with("theorem ")
                || trimmed.starts_with("lemma ")
                || trimmed.starts_with("axiom ")
                || trimmed.starts_with("inductive ")
                || trimmed.starts_with("structure ")
                || trimmed.starts_with("example ")
                || trimmed.starts_with("import ")
                || trimmed.starts_with("namespace ")
                || trimmed.starts_with("end ")
                || trimmed.starts_with("#check ")
                || trimmed.starts_with("#eval ")
                || trimmed.starts_with("opaque ")
                || trimmed.starts_with("abbrev "));
        if starts_cmd && !current.is_empty() {
            blocks.push(std::mem::take(&mut current));
        }
        current.push_str(line);
        current.push('\n');
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    if blocks.len() >= 2 {
        blocks
    } else {
        source.lines().map(|l| format!("{l}\n")).collect()
    }
}

/// Classic Zeller ddmin over a slice of hierarchical items (`O(k log n)` oracle calls).
fn ddmin_items<T: Clone>(
    items: Vec<T>,
    max_calls: usize,
    oracle_calls: &mut usize,
    mut preserves: impl FnMut(&[T]) -> bool,
) -> (Vec<T>, bool) {
    let mut current = items;
    if current.len() <= 1 {
        return (current, true);
    }
    let mut n = 2usize;
    let mut hit_budget = false;

    while current.len() >= 2 {
        if *oracle_calls >= max_calls {
            hit_budget = true;
            break;
        }
        let len = current.len();
        let n_eff = n.min(len);
        let mut reduced = false;

        // 1. Try each subset (fast exponential collapse for isolated bug in 1 chunk!).
        for i in 0..n_eff {
            if *oracle_calls >= max_calls {
                hit_budget = true;
                break;
            }
            let start = (i * len) / n_eff;
            let end = ((i + 1) * len) / n_eff;
            if start >= end || end - start == len {
                continue;
            }
            let subset = current[start..end].to_vec();
            *oracle_calls += 1;
            if preserves(&subset) {
                current = subset;
                n = 2;
                reduced = true;
                break;
            }
        }
        if reduced || hit_budget {
            continue;
        }

        // 2. Try each complement (drops 1/n of the remaining tree).
        for i in 0..n_eff {
            if *oracle_calls >= max_calls {
                hit_budget = true;
                break;
            }
            let start = (i * len) / n_eff;
            let end = ((i + 1) * len) / n_eff;
            if start >= end {
                continue;
            }
            let mut comp = Vec::with_capacity(len - (end - start));
            comp.extend_from_slice(&current[..start]);
            comp.extend_from_slice(&current[end..]);
            if comp.is_empty() {
                continue;
            }
            *oracle_calls += 1;
            if preserves(&comp) {
                current = comp;
                n = (n_eff - 1).max(2);
                reduced = true;
                break;
            }
        }
        if reduced || hit_budget {
            continue;
        }

        if n_eff >= len {
            break;
        }
        n = (n_eff * 2).min(len);
    }

    (current, !hit_budget)
}

/// Hierarchically shrink a failing Lean source file (command level -> line level ->
/// intra-line clause/expression pruning) while strictly preserving its [`FailureSignature`].
pub fn shrink_lean_source(
    source: &str,
    max_oracle_calls: usize,
    mut oracle: impl FnMut(&str) -> ShrinkVerdict,
) -> Option<HddShrinkResult<String>> {
    let signature = match oracle(source) {
        ShrinkVerdict::NotAFailure => return None,
        ShrinkVerdict::Failure(sig) => sig,
    };

    let orig_bytes = source.len();
    let orig_lines = non_empty_line_count(source);
    let mut oracle_calls = 1usize;
    let mut accepted_steps = 0usize;
    let mut lineage = vec![orig_bytes];
    let mut current = source.to_owned();

    // Level 0: Hierarchical command-block ddmin (via fln_parse::partition_source_module).
    let commands = partition_source_commands(&current);
    if commands.len() >= 2 {
        let sig_ref = &signature;
        let (shrunk_cmds, _) = ddmin_items(commands, max_oracle_calls, &mut oracle_calls, |cand| {
            let joined = cand.join("\n");
            matches!(oracle(&joined), ShrinkVerdict::Failure(ref s) if s == sig_ref)
        });
        let joined = shrunk_cmds.join("\n");
        if joined.len() < current.len() {
            current = joined;
            accepted_steps += 1;
            lineage.push(current.len());
        }
    }

    // Level 1: Line-level ddmin over surviving commands.
    let lines: Vec<String> = current.lines().map(|l| l.to_owned()).collect();
    if lines.len() >= 2 && oracle_calls < max_oracle_calls {
        let sig_ref = &signature;
        let (shrunk_lines, _) = ddmin_items(lines, max_oracle_calls, &mut oracle_calls, |cand| {
            let mut joined = cand.join("\n");
            joined.push('\n');
            matches!(oracle(&joined), ShrinkVerdict::Failure(ref s) if s == sig_ref)
        });
        let mut joined = shrunk_lines.join("\n");
        joined.push('\n');
        if joined.len() < current.len() {
            current = joined;
            accepted_steps += 1;
            lineage.push(current.len());
        }
    }

    // Level 2: Strip blank/comment-only lines and simplify additive/whitespace tokens.
    let mut local_minimum = oracle_calls < max_oracle_calls;
    if oracle_calls < max_oracle_calls {
        let stripped: String = current
            .lines()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("--")
            })
            .map(|l| format!("{l}\n"))
            .collect();
        if stripped.len() < current.len() && !stripped.is_empty() {
            oracle_calls += 1;
            if matches!(oracle(&stripped), ShrinkVerdict::Failure(ref s) if s == &signature) {
                current = stripped;
                accepted_steps += 1;
                lineage.push(current.len());
            }
        }
    }

    // Level 3: Token-level ddmin on surviving lines if still > 1 line or compactable.
    let final_lines = non_empty_line_count(&current);
    if final_lines <= 10 && oracle_calls < max_oracle_calls {
        let mut changed = true;
        while changed && oracle_calls < max_oracle_calls {
            changed = false;
            // Try trimming trailing " + ..." clauses or parenthesized segments inside lines.
            for delim in [" + ", " * ", " ; ", " ∧ "] {
                if let Some(pos) = current.rfind(delim)
                    && let Some(nl) = current[pos..].find('\n')
                {
                    let mut cand = String::with_capacity(current.len());
                    cand.push_str(&current[..pos]);
                    cand.push_str(&current[pos + nl..]);
                    if cand.len() < current.len() {
                        oracle_calls += 1;
                        if matches!(oracle(&cand), ShrinkVerdict::Failure(ref s) if s == &signature)
                        {
                            current = cand;
                            accepted_steps += 1;
                            lineage.push(current.len());
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
        local_minimum = oracle_calls < max_oracle_calls;
    }

    let minimized_sha256 = hash(Domain::OperationalMeta, current.as_bytes()).to_string();
    Some(HddShrinkResult {
        final_measure: current.len(),
        final_lines: non_empty_line_count(&current),
        minimized: current,
        signature,
        original_measure: orig_bytes,
        original_lines: orig_lines,
        oracle_calls,
        accepted_steps,
        lineage,
        local_minimum,
        minimized_sha256,
    })
}

/// Hierarchically shrink a failing [`fln_core::expr::Expr`] DAG (child hoisting ->
/// atom substitution -> recursive subtree ddmin) while strictly preserving its
/// [`FailureSignature`].
pub fn shrink_expr_dag(
    expr: &Expr,
    max_oracle_calls: usize,
    mut oracle: impl FnMut(&Expr) -> ShrinkVerdict,
) -> Option<HddShrinkResult<Expr>> {
    let signature = match oracle(expr) {
        ShrinkVerdict::NotAFailure => return None,
        ShrinkVerdict::Failure(sig) => sig,
    };

    let orig_nodes = expr_node_count(expr);
    let mut oracle_calls = 1usize;
    let mut accepted_steps = 0usize;
    let mut lineage = vec![orig_nodes];
    let mut current = expr.clone();
    let mut cur_nodes = orig_nodes;

    let atom_prop = Expr::sort(Level::zero());
    let atom_nat = Expr::lit(Literal::Nat(NatLit::from_u64(0)));

    loop {
        if oracle_calls >= max_oracle_calls {
            break;
        }
        let mut improved = false;

        // Pass 1: Direct child hoisting (largest structural drop first!).
        let direct_children = direct_expr_children(&current);
        for child in direct_children {
            if oracle_calls >= max_oracle_calls {
                break;
            }
            let n = expr_node_count(&child);
            if n >= cur_nodes {
                continue;
            }
            oracle_calls += 1;
            if matches!(oracle(&child), ShrinkVerdict::Failure(ref s) if s == &signature) {
                current = child;
                cur_nodes = n;
                accepted_steps += 1;
                lineage.push(cur_nodes);
                improved = true;
                break;
            }
        }
        if improved {
            continue;
        }

        // Pass 2: Replace any non-trivial child with minimal atom OR hoist grandchildren.
        let rewrites = single_step_expr_rewrites(&current, &atom_prop, &atom_nat);
        for cand in rewrites {
            if oracle_calls >= max_oracle_calls {
                break;
            }
            let n = expr_node_count(&cand);
            if n >= cur_nodes {
                continue;
            }
            oracle_calls += 1;
            if matches!(oracle(&cand), ShrinkVerdict::Failure(ref s) if s == &signature) {
                current = cand;
                cur_nodes = n;
                accepted_steps += 1;
                lineage.push(cur_nodes);
                improved = true;
                break;
            }
        }
        if !improved {
            break;
        }
    }

    let local_minimum = oracle_calls < max_oracle_calls;
    let minimized_sha256 = hash(
        Domain::OperationalMeta,
        format!("expr-nodes:{cur_nodes}:{:?}", current.node()).as_bytes(),
    )
    .to_string();

    Some(HddShrinkResult {
        minimized: current,
        signature,
        original_measure: orig_nodes,
        final_measure: cur_nodes,
        original_lines: orig_nodes,
        final_lines: cur_nodes,
        oracle_calls,
        accepted_steps,
        lineage,
        local_minimum,
        minimized_sha256,
    })
}

fn direct_expr_children(expr: &Expr) -> Vec<Expr> {
    match expr.node() {
        ExprNode::App { f, a } => vec![f.clone(), a.clone()],
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => vec![body.clone(), binder_type.clone()],
        ExprNode::LetE {
            type_, value, body, ..
        } => vec![body.clone(), value.clone(), type_.clone()],
        ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
            vec![inner.clone()]
        }
        _ => Vec::new(),
    }
}

fn single_step_expr_rewrites(expr: &Expr, atom_prop: &Expr, atom_nat: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    match expr.node() {
        ExprNode::App { f, a } => {
            // Try shrinking f or a via their own children, or replacing non-atoms with atoms.
            for sub in direct_expr_children(f) {
                out.push(Expr::app(sub, a.clone()));
            }
            for sub in direct_expr_children(a) {
                out.push(Expr::app(f.clone(), sub));
            }
            if expr_node_count(a) > 1 {
                out.push(Expr::app(f.clone(), atom_prop.clone()));
                out.push(Expr::app(f.clone(), atom_nat.clone()));
            }
            if expr_node_count(f) > 1 {
                out.push(Expr::app(atom_prop.clone(), a.clone()));
            }
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            for sub in direct_expr_children(body) {
                out.push(Expr::lam(
                    binder_name.clone(),
                    binder_type.clone(),
                    sub,
                    *binder_info,
                ));
            }
            for sub in direct_expr_children(binder_type) {
                out.push(Expr::lam(
                    binder_name.clone(),
                    sub,
                    body.clone(),
                    *binder_info,
                ));
            }
            if expr_node_count(binder_type) > 1 {
                out.push(Expr::lam(
                    binder_name.clone(),
                    atom_prop.clone(),
                    body.clone(),
                    *binder_info,
                ));
            }
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            for sub in direct_expr_children(body) {
                out.push(Expr::forall_e(
                    binder_name.clone(),
                    binder_type.clone(),
                    sub,
                    *binder_info,
                ));
            }
            for sub in direct_expr_children(binder_type) {
                out.push(Expr::forall_e(
                    binder_name.clone(),
                    sub,
                    body.clone(),
                    *binder_info,
                ));
            }
            if expr_node_count(binder_type) > 1 {
                out.push(Expr::forall_e(
                    binder_name.clone(),
                    atom_prop.clone(),
                    body.clone(),
                    *binder_info,
                ));
            }
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            for sub in direct_expr_children(body) {
                out.push(Expr::let_e(
                    decl_name.clone(),
                    type_.clone(),
                    value.clone(),
                    sub,
                    *non_dep,
                ));
            }
            for sub in direct_expr_children(value) {
                out.push(Expr::let_e(
                    decl_name.clone(),
                    type_.clone(),
                    sub,
                    body.clone(),
                    *non_dep,
                ));
            }
            if expr_node_count(type_) > 1 {
                out.push(Expr::let_e(
                    decl_name.clone(),
                    atom_prop.clone(),
                    value.clone(),
                    body.clone(),
                    *non_dep,
                ));
            }
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => {
            for sub in direct_expr_children(inner) {
                out.push(Expr::proj(struct_name.clone(), *idx, sub));
            }
        }
        ExprNode::MData { data, expr: inner } => {
            for sub in direct_expr_children(inner) {
                out.push(Expr::mdata(data.clone(), sub));
            }
        }
        _ => {}
    }
    out
}

/// Hierarchically shrink a `ConstantInfo` dependency closure via ddmin.
pub fn shrink_decl_closure(
    decls: &[ConstantInfo],
    max_oracle_calls: usize,
    mut oracle: impl FnMut(&[ConstantInfo]) -> ShrinkVerdict,
) -> Option<HddShrinkResult<Vec<ConstantInfo>>> {
    let signature = match oracle(decls) {
        ShrinkVerdict::NotAFailure => return None,
        ShrinkVerdict::Failure(sig) => sig,
    };
    let orig_len = decls.len();
    let mut oracle_calls = 1usize;
    let sig_ref = &signature;
    let (minimized, local_minimum) = ddmin_items(
        decls.to_vec(),
        max_oracle_calls,
        &mut oracle_calls,
        |cand| matches!(oracle(cand), ShrinkVerdict::Failure(ref s) if s == sig_ref),
    );
    let final_len = minimized.len();
    let names_summary: String = minimized
        .iter()
        .map(|c| c.name().to_display_string())
        .collect::<Vec<_>>()
        .join(",");
    let minimized_sha256 = hash(Domain::OperationalMeta, names_summary.as_bytes()).to_string();

    Some(HddShrinkResult {
        minimized,
        signature,
        original_measure: orig_len,
        final_measure: final_len,
        original_lines: orig_len,
        final_lines: final_len,
        oracle_calls,
        accepted_steps: usize::from(final_len < orig_len),
        lineage: if final_len < orig_len {
            vec![orig_len, final_len]
        } else {
            vec![orig_len]
        },
        local_minimum,
        minimized_sha256,
    })
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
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
    out
}
