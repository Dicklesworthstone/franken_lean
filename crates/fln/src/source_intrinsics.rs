//! Recognize native execution from its complete admitted logical model.
//!
//! The Reference decorates the model with hygienic binder labels and borrowed
//! metadata. Those annotations do not change the de Bruijn term or its native
//! runtime representation. Ignore only labels and transparent metadata; every
//! constant, universe, binder kind, body and inductive rule must still match.
//! For Nat.add the source compiler also produces a direct recursor with
//! administrative lets. Its comparison model is checked separately below.
//! No declaration is installed, unfolded, evaluated or accepted by this module.

use super::*;
use std::collections::HashSet;
pub(super) mod array_fold;
pub(super) mod array_iteration;
pub(super) mod arrays;
pub(super) mod diagnostics;
pub(super) mod float;
pub(super) mod hash;
pub(super) mod io;
mod nat_div_mod;
pub(super) mod st;
mod string_append;
pub(super) mod string_bootstrap;
pub(super) mod string_bytes;
pub(super) mod string_from_list;
mod string_internal;
mod string_length;
pub(super) mod string_push;
pub(super) mod tasks;
pub(super) mod thunks;
pub(super) mod words;
pub(super) use string_append::imported_string_append_matches;
pub(super) use string_internal::imported_string_internal_matches;
pub(super) use string_length::imported_string_length_matches;

// Extracted with extract_text_equality SourcePrelude <Prelude.olean> Text.
pub(super) const SOURCE_TEXT: &str = include_str!("source_intrinsics/source_text_dependencies.txt");

/// Select exactly one complete group. A repeated header cannot replace a
/// previously selected group, even when its rows agree.
pub(super) fn inventory_section(
    models: &'static str,
    header: &str,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<&'static str, IngressError> {
    let malformed = || IngressError::UnsupportedNode {
        kind: "missing, malformed or duplicate executable contract section",
    };
    let mut inventory = None;
    for section in models.trim_end().split("\n\n") {
        charge_catalog_node(visited, limits)?;
        let (label, rows) = section.split_once('\n').ok_or_else(malformed)?;
        if !label.starts_with('@') || (label == header && inventory.replace(rows).is_some()) {
            return Err(malformed());
        }
    }
    inventory.ok_or_else(malformed)
}

/// Cache only a complete, metered journal read. Presence is useful to prevent
/// logical-body folding; it does not itself authorize any native implementation.
pub(super) fn read_extern_attributes(
    environment: &Environment,
    cache: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    use fln_elab::externs::{ExternReadError, ExternTable};
    charge_catalog_node(visited, limits)?;
    if cache.is_none() {
        let table = ExternTable::read_metered(environment, |amount| {
            let observed = visited.saturating_add(amount);
            if observed > limits.max_nodes {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    limit: limits.max_nodes,
                    observed,
                });
            }
            *visited = observed;
            Ok(())
        })
        .map_err(|error| match error {
            ExternReadError::Budget(error) => error,
            ExternReadError::Registry(fln_elab::externs::ExternError::Limit) => {
                IngressError::MetadataResourceExhausted {
                    kind: "native extern attribute journal capacity or allocation",
                }
            }
            ExternReadError::Registry(_) => IngressError::UnsupportedNode {
                kind: "invalid native extern attribute journal",
            },
        })?;
        *cache = Some(table);
    }
    Ok(())
}

/// A present extern attribute is a separate execution contract. A complete
/// logical model may justify a native optimization without one, but it must
/// never override a conflicting explicit runtime implementation.
fn extern_attribute_matches(
    environment: &Environment,
    requested: &Name,
    required: bool,
    cache: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    use fln_elab::externs::ExternEntry;
    read_extern_attributes(environment, cache, visited, limits)?;
    let table = cache
        .as_ref()
        .expect("only successful extern tables are cached");
    let Some(entries) = table.get(requested) else {
        return Ok(!required);
    };
    let label = requested.to_display_string();
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| row.name == label);
    if let (Some(row), [ExternEntry::Standard { backend, symbol }]) = (row, entries)
        && row
            .attributes
            .split(';')
            .any(|attribute| attribute == "extern")
        && row.entry_class == "standard"
        && row.entry_scope == "all"
        && backend == &Name::from_components(["all"])
        && symbol == row.symbol
    {
        return Ok(true);
    }
    Err(IngressError::UnsupportedNode {
        kind: "native extern attribute does not match the supported ABI",
    })
}

pub(super) fn check_selected_extern_attribute(
    environment: &Environment,
    requested: &Name,
    cache: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    extern_attribute_matches(environment, requested, false, cache, visited, limits).map(|_| ())
}

pub(super) fn nat_add_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let mut comparison = Comparison { visited, limits };
    let add = fln_elab::seed::nat_add_seed_declaration();
    let direct = !comparison.declaration(environment, add.clone())?;
    if direct && !comparison.structural_add(environment, add)? {
        return Ok(false);
    }
    for declaration in std::iter::once(fln_elab::seed::nat_inductive_seed_declaration())
        .chain(fln_elab::seed::nat_add_support_seed_declarations())
    {
        if direct
            && matches!(&declaration, Declaration::Defn(d) if d.base.name == Name::from_components(["Nat", "add", "_f"]))
        {
            if !comparison
                .structural_add(environment, fln_elab::seed::nat_add_recursor_functional())?
            {
                return Ok(false);
            }
            continue;
        }
        if !comparison.declaration(environment, declaration)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
pub(super) fn imported_nat_matches(
    environment: &Environment,
    name: &Name,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    imported_nat_matches_cached(environment, name, &mut None, visited, limits)
}

pub(super) fn imported_nat_matches_cached(
    environment: &Environment,
    name: &Name,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let Some(declarations) = fln_elab::seed::imported_nat_intrinsic_model_declarations(name) else {
        return nat_div_mod::matches(environment, name, externs, visited, limits);
    };
    let mut comparison = Comparison { visited, limits };
    for declaration in declarations {
        if !comparison.declaration(environment, declaration)? {
            return hash::source_scalar(environment, name, externs, visited, limits);
        }
    }
    Ok(true)
}

/// Equality transport depends on the complete admitted family, including the
/// computational recursor rule. Hygienic labels and transparent metadata do
/// not change that model; all other structure remains part of the contract.
pub(super) fn equality_family_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    Comparison { visited, limits }.declaration(environment, fln_elab::seed::eq_seed_declaration())
}

/// Type-index refinement is recognized against the complete admitted HEq
/// family, including its constructor and computational recursor rule.
pub(super) fn heterogeneous_equality_family_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    Comparison { visited, limits }.declaration(environment, fln_elab::seed::heq_seed_declaration())
}

/// Quotient erasure requires all four primitive declarations, not just a
/// constant named Quot or the signature of the operation being compiled.
pub(super) fn quotient_family_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    Comparison { visited, limits }
        .declaration(environment, fln_elab::seed::quotient_seed_declaration())
}

struct Comparison<'a> {
    visited: &'a mut usize,
    limits: IngressLimits,
}

/// Assemble only the existing checked Nat course-of-values models. This is
/// compiler-local recognition data, not an elaborator API or an admitted seed.
pub(super) fn imported_nat_recursion_model_declarations() -> Vec<Declaration> {
    std::iter::once(fln_elab::seed::nat_inductive_seed_declaration())
        .chain(
            fln_elab::seed::nat_add_support_seed_declarations()
                .into_iter()
                .take(6),
        )
        .collect()
}

pub(super) fn imported_nat_recursion_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let mut comparison = Comparison { visited, limits };
    for declaration in imported_nat_recursion_model_declarations() {
        if !comparison.declaration(environment, declaration)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn imported_list_recursion_matches(
    environment: &Environment,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let mut comparison = Comparison { visited, limits };
    for declaration in fln_elab::seed::imported_list_recursion_model_declarations() {
        if !comparison.declaration(environment, declaration)? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl Comparison<'_> {
    /// The native Prelude carries a dead structural obligation under the
    /// two arguments of Nat.add. Its functional lowers the matcher directly
    /// to Nat.rec. Check the complete declarations against that second model,
    /// never just the two names, their types, or an extern symbol.
    fn structural_add(
        &mut self,
        env: &Environment,
        expected: Declaration,
    ) -> Result<bool, IngressError> {
        let Declaration::Defn(model) = expected else {
            return Ok(false);
        };
        let Some(ConstantInfo::Defn(actual)) = env.find(&model.base.name) else {
            return Ok(false);
        };
        if actual.all != model.all || actual.base.level_params != model.base.level_params {
            return Ok(false);
        }
        let mut remaining = 1024;
        let Some(value) = self.add_body(&actual.value, &mut Vec::new(), 0, &mut remaining)? else {
            return Ok(false);
        };
        let mut normalized = actual.clone();
        normalized.value = value;
        self.info(&ConstantInfo::Defn(normalized), &ConstantInfo::Defn(model))
    }

    /// Resolve only local aliases. No beta, delta, recursor evaluation or
    /// unfolding of other constants. A retained binder stores its level. A
    /// dropped obligation cannot be referenced. Only shallow Nat aliases
    /// are allowed, bounding the cost of lifting at each reference.
    fn add_body(
        &mut self,
        e: &Expr,
        locals: &mut Vec<(u32, Option<Expr>)>,
        depth: u32,
        remaining: &mut usize,
    ) -> Result<Option<Expr>, IngressError> {
        self.tick()?;
        if *remaining == 0 || e.approx_depth() > 64 {
            return Ok(None);
        }
        *remaining -= 1;
        macro_rules! child {
            ($expr:expr, $depth:expr) => {{
                let Some(value) = self.add_body($expr, locals, $depth, remaining)? else {
                    return Ok(None);
                };
                value
            }};
        }
        Ok(Some(match e.node() {
            ExprNode::MData { expr, .. } => child!(expr, depth),
            ExprNode::Const { .. } => e.clone(),
            ExprNode::BVar { idx } => {
                let Some((level, Some(value))) = locals.iter().rev().nth(*idx as usize) else {
                    return Ok(None);
                };
                return Ok(value.lift_loose(0, depth - level).ok());
            }
            ExprNode::App { f, a } => Expr::app(child!(f, depth), child!(a, depth)),
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => Expr::proj(struct_name.clone(), *idx, child!(expr, depth)),
            ExprNode::Lam {
                binder_type,
                body,
                binder_info,
                ..
            }
            | ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let ty = child!(binder_type, depth);
                locals.push((depth + 1, Expr::bvar(0).ok()));
                let body = child!(body, depth + 1);
                locals.pop();
                if matches!(e.node(), ExprNode::Lam { .. }) {
                    Expr::lam(Name::anonymous(), ty, body, *binder_info)
                } else {
                    Expr::forall_e(Name::anonymous(), ty, body, *binder_info)
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                ..
            } => {
                let alias = if depth == 2
                    && locals.len() == 2
                    && decl_name == &Name::num(Name::from_components(["_fln_structural"]), 2)
                {
                    None
                } else {
                    if !self.expression(
                        type_,
                        &Expr::const_(Name::from_components(["Nat"]), Vec::new()),
                    )? {
                        return Ok(None);
                    }
                    let value = child!(value, depth);
                    if value.approx_depth() > 3 {
                        return Ok(None);
                    }
                    Some(value)
                };
                locals.push((depth, alias));
                let body = child!(body, depth);
                locals.pop();
                body
            }
            _ => return Ok(None),
        }))
    }

    fn tick(&mut self) -> Result<(), IngressError> {
        charge_catalog_node(self.visited, self.limits)
    }

    fn declaration(
        &mut self,
        environment: &Environment,
        expected: Declaration,
    ) -> Result<bool, IngressError> {
        match expected {
            Declaration::Defn(value) => self.constant(environment, ConstantInfo::Defn(value)),
            Declaration::Opaque(value) => self.constant(environment, ConstantInfo::Opaque(value)),
            Declaration::Quotient(values) => {
                for value in values {
                    if !self.constant(environment, ConstantInfo::Quot(value))? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Declaration::Inductive(block) => {
                for value in block.types {
                    if !self.constant(environment, ConstantInfo::Induct(value))? {
                        return Ok(false);
                    }
                }
                for value in block.ctors {
                    if !self.constant(environment, ConstantInfo::Ctor(value))? {
                        return Ok(false);
                    }
                }
                for value in block.recursors {
                    if !self.constant(environment, ConstantInfo::Rec(value))? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn constant(
        &mut self,
        environment: &Environment,
        expected: ConstantInfo,
    ) -> Result<bool, IngressError> {
        self.tick()?;
        let Some(actual) = environment.find(expected.name()) else {
            return Ok(false);
        };
        self.info(actual, &expected)
    }

    fn info(
        &mut self,
        actual: &ConstantInfo,
        expected: &ConstantInfo,
    ) -> Result<bool, IngressError> {
        let a = actual.constant_val();
        let b = expected.constant_val();
        if a.name != b.name || a.level_params != b.level_params {
            return Ok(false);
        }
        let metadata = match (actual, expected) {
            (ConstantInfo::Defn(a), ConstantInfo::Defn(b)) => {
                a.hints == b.hints && a.safety == b.safety && a.all == b.all
            }
            (ConstantInfo::Opaque(a), ConstantInfo::Opaque(b)) => {
                a.is_unsafe == b.is_unsafe && a.all == b.all
            }
            (ConstantInfo::Quot(a), ConstantInfo::Quot(b)) => a.kind == b.kind,
            (ConstantInfo::Induct(a), ConstantInfo::Induct(b)) => {
                a.num_params == b.num_params
                    && a.num_indices == b.num_indices
                    && a.all == b.all
                    && a.ctors == b.ctors
                    && a.num_nested == b.num_nested
                    && a.is_rec == b.is_rec
                    && a.is_unsafe == b.is_unsafe
                    && a.is_reflexive == b.is_reflexive
            }
            (ConstantInfo::Ctor(a), ConstantInfo::Ctor(b)) => {
                a.induct == b.induct
                    && a.cidx == b.cidx
                    && a.num_params == b.num_params
                    && a.num_fields == b.num_fields
                    && a.is_unsafe == b.is_unsafe
            }
            (ConstantInfo::Rec(a), ConstantInfo::Rec(b)) => {
                a.all == b.all
                    && a.num_params == b.num_params
                    && a.num_indices == b.num_indices
                    && a.num_motives == b.num_motives
                    && a.num_minors == b.num_minors
                    && a.rules.len() == b.rules.len()
                    && a.k == b.k
                    && a.is_unsafe == b.is_unsafe
            }
            _ => false,
        };
        if !metadata || !self.expression(&a.type_, &b.type_)? {
            return Ok(false);
        }
        match (actual, expected) {
            (ConstantInfo::Defn(a), ConstantInfo::Defn(b)) => self.expression(&a.value, &b.value),
            (ConstantInfo::Opaque(a), ConstantInfo::Opaque(b)) => {
                self.expression(&a.value, &b.value)
            }
            (ConstantInfo::Rec(a), ConstantInfo::Rec(b)) => {
                for (a, b) in a.rules.iter().zip(&b.rules) {
                    self.tick()?;
                    if a.ctor != b.ctor
                        || a.nfields != b.nfields
                        || !self.expression(&a.rhs, &b.rhs)?
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(true),
        }
    }

    fn expression(&mut self, actual: &Expr, expected: &Expr) -> Result<bool, IngressError> {
        let mut pending = vec![(actual, expected)];
        let mut compared = HashSet::new();
        while let Some((a, b)) = pending.pop() {
            self.tick()?;
            if a.allocation_identity() == b.allocation_identity() {
                continue;
            }
            compared
                .try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: compared.len().saturating_add(1),
                })?;
            if !compared.insert((a.allocation_identity(), b.allocation_identity())) {
                continue;
            }
            pending
                .try_reserve(3)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::PendingTasks,
                    requested: pending.len().saturating_add(3),
                })?;
            match (a.node(), b.node()) {
                (ExprNode::MData { expr, .. }, _) => pending.push((expr, b)),
                (_, ExprNode::MData { expr, .. }) => pending.push((a, expr)),
                (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) if a == b => {}
                (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
                (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) if a == b => {}
                (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) if a == b => {}
                (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
                (
                    ExprNode::Const {
                        name: a,
                        levels: al,
                    },
                    ExprNode::Const {
                        name: b,
                        levels: bl,
                    },
                ) if a == b && al == bl => {}
                (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                    pending.push((aa, ba));
                    pending.push((af, bf));
                }
                (
                    ExprNode::Lam {
                        binder_type: at,
                        body: ab,
                        binder_info: ai,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: bt,
                        body: bb,
                        binder_info: bi,
                        ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        binder_type: at,
                        body: ab,
                        binder_info: ai,
                        ..
                    },
                    ExprNode::ForallE {
                        binder_type: bt,
                        body: bb,
                        binder_info: bi,
                        ..
                    },
                ) if ai == bi => {
                    pending.push((ab, bb));
                    pending.push((at, bt));
                }
                (
                    ExprNode::LetE {
                        type_: at,
                        value: av,
                        body: ab,
                        non_dep: an,
                        ..
                    },
                    ExprNode::LetE {
                        type_: bt,
                        value: bv,
                        body: bb,
                        non_dep: bn,
                        ..
                    },
                ) if an == bn => {
                    pending.push((ab, bb));
                    pending.push((av, bv));
                    pending.push((at, bt));
                }
                (
                    ExprNode::Proj {
                        struct_name: an,
                        idx: ai,
                        expr: ae,
                    },
                    ExprNode::Proj {
                        struct_name: bn,
                        idx: bi,
                        expr: be,
                    },
                ) if an == bn && ai == bi => pending.push((ae, be)),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod imported_tests;
