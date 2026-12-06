//! Bind module-native parser registrations to checked logical declarations.
//!
//! A public `syntax` declaration generates a private `meta def` body and,
//! ordinarily, an opaque public signature. Explicit exposure exports that
//! exact checked definition instead. The native journal retains the description
//! in either case. This boundary validates the two checked worlds; it does not
//! authorize a phase, execute a parser, or publish a Lean artifact.
//! The source driver must independently establish public-meta provenance for
//! every name returned by `parser_dependencies` before activation or admission.

use super::{categories, declarations};
use crate::{EngineExecutionError, Environment};
use fln_core::name::{LeafView, Name};
use fln_env::constants::{ConstantInfo, ConstantVal, DefinitionSafety};
use fln_parse::builtin_table::reference_builtin_parser_table;
use fln_parse::extensions::{Descr, NativeSyntaxModule};
use std::collections::BTreeSet;

const MAX_DECLARATIONS: usize = 4096;

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

/// Extract ParserDescr constant references and custom category owners,
/// preserving structural names. Quoted combinators and syntax kinds are not
/// logical dependencies; a custom category needs its checked public-meta
/// registration even though its name appears only as data in the definition.
/// Work is bounded across the complete module, including reference-free bodies.
pub(super) fn parser_dependencies(
    module: &NativeSyntaxModule,
) -> Result<BTreeSet<Name>, EngineExecutionError> {
    scan(module, declarations::Limits::default())
}

/// Validate an exported module's own registrations before recording either
/// source world. A complete result grants no artifact or import authority.
/// Public signatures must already have passed independent admission in the
/// public predecessor; callers cannot fabricate that provenance with this API.
pub(super) fn validate_module_parsers(
    private: &Environment,
    public: Option<&Environment>,
    module: &NativeSyntaxModule,
) -> Result<(), EngineExecutionError> {
    let dependencies = parser_dependencies(module)?;
    if let Some(public) = public {
        for dependency in &dependencies {
            // The owner's public type does not mention the aliases in its
            // private implementation. Those aliases must also be available
            // through public imports; the driver's receipt proves their phase.
            if safe_base(private, dependency).is_none()
                || safe_base(private, dependency) != safe_base(public, dependency)
            {
                return Err(unsupported(
                    "a module parser dependency unavailable through public imports",
                ));
            }
        }
    }
    for category in module.categories.keys() {
        categories::validate_admitted(category, private, public)?;
        if module
            .declarations
            .iter()
            .filter(|declaration| {
                categories::quotation_category(declaration).as_ref() == Some(category)
            })
            .count()
            != 1
        {
            return Err(unsupported(
                "a module category without its exact checked quotation parser",
            ));
        }
    }
    for declaration in &module.declarations {
        declarations::validate_admitted(
            declaration,
            private,
            declarations::Limits::default(),
            &dependencies,
        )?;
        if let Some(public) = public {
            let Some(ConstantInfo::Defn(implementation)) = private.find(&declaration.decl) else {
                unreachable!("validate_admitted established the exact private definition")
            };
            let matches = match public.find(&declaration.decl) {
                Some(ConstantInfo::Axiom(signature)) => {
                    !signature.is_unsafe && signature.base == implementation.base
                }
                // Exposure is decided and independently admitted by the source
                // driver. A same-typed public definition is insufficient: its
                // body, safety and reducibility must be the exact generated
                // implementation already validated against the registration.
                Some(ConstantInfo::Defn(definition)) => definition == implementation,
                _ => false,
            };
            if !matches {
                return Err(unsupported(
                    "a module parser registration without its independently checked public interface",
                ));
            }
        }
    }
    Ok(())
}

fn safe_base<'a>(environment: &'a Environment, name: &Name) -> Option<&'a ConstantVal> {
    match environment.find(name) {
        Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Safe => {
            Some(&value.base)
        }
        Some(ConstantInfo::Axiom(value)) if !value.is_unsafe => Some(&value.base),
        _ => None,
    }
}

fn scan(
    module: &NativeSyntaxModule,
    limits: declarations::Limits,
) -> Result<BTreeSet<Name>, EngineExecutionError> {
    if !module.rules.is_empty() || !module.rule_scopes.is_empty() {
        return Err(unsupported(
            "module parser export with executable macro rules",
        ));
    }
    if module
        .declarations
        .len()
        .saturating_add(module.categories.len())
        > MAX_DECLARATIONS
    {
        return Err(limit("module parser declarations", MAX_DECLARATIONS));
    }
    let mut scanner = Scanner {
        limits,
        nodes: 0,
        bytes: 0,
        dependencies: BTreeSet::new(),
    };
    let mut names = BTreeSet::new();
    let mut owner = None;
    for category in module.categories.keys() {
        scanner.category(category)?;
        if !matches!(category.leaf_view(), LeafView::Str(_)) {
            return Err(unsupported(
                "a module syntax category without a string name",
            ));
        }
    }
    for declaration in &module.declarations {
        scanner.name(&declaration.module)?;
        scanner.name(&declaration.decl)?;
        if declaration.module.is_anonymous() || declaration.decl.is_anonymous() {
            return Err(unsupported(
                "a module parser registration without a named owner",
            ));
        }
        if owner.is_some_and(|previous| previous != &declaration.module) {
            return Err(unsupported(
                "module parser registrations from different source owners",
            ));
        }
        owner = Some(&declaration.module);
        if !names.insert(declaration.decl.clone()) {
            return Err(unsupported("duplicate module parser registration names"));
        }
        if let Some(category) = &declaration.category {
            scanner.category(category)?;
        }
        if let Some(scope) = &declaration.scope {
            scanner.name(scope)?;
            if scope.is_anonymous() {
                return Err(unsupported(
                    "a scoped module parser without a named namespace",
                ));
            }
        }
        scanner.description(&declaration.descr, 0)?;
    }
    Ok(scanner.dependencies)
}

struct Scanner {
    limits: declarations::Limits,
    nodes: usize,
    bytes: usize,
    dependencies: BTreeSet<Name>,
}

impl Scanner {
    fn work(&mut self) -> Result<(), EngineExecutionError> {
        self.nodes = self
            .nodes
            .checked_add(1)
            .filter(|nodes| *nodes <= self.limits.max_nodes)
            .ok_or_else(|| limit("module parser description nodes", self.limits.max_nodes))?;
        Ok(())
    }

    fn bytes(&mut self, bytes: usize) -> Result<(), EngineExecutionError> {
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .filter(|bytes| *bytes <= self.limits.max_bytes)
            .ok_or_else(|| limit("module parser description bytes", self.limits.max_bytes))?;
        Ok(())
    }

    fn depth(&self, depth: usize) -> Result<(), EngineExecutionError> {
        if depth >= self.limits.max_depth.min(64) {
            return Err(limit(
                "module parser description depth",
                self.limits.max_depth.min(64),
            ));
        }
        Ok(())
    }

    fn name(&mut self, name: &Name) -> Result<(), EngineExecutionError> {
        let mut current = name.clone();
        let mut depth = 0;
        while !current.is_anonymous() {
            self.work()?;
            self.depth(depth)?;
            if current.component_overflowed() {
                return Err(unsupported(
                    "a module parser name with an unrepresentable numeric component",
                ));
            }
            match current.leaf_view() {
                LeafView::Str(value) => self.bytes(value.len())?,
                LeafView::Num(_) => self.bytes(std::mem::size_of::<u64>())?,
                LeafView::Anonymous => unreachable!("only nonanonymous components are visited"),
            }
            depth += 1;
            current = current.parent();
        }
        Ok(())
    }

    fn category(&mut self, category: &Name) -> Result<(), EngineExecutionError> {
        self.name(category)?;
        // A custom category's logical marker is part of the dependency set.
        // Callers must bind it to a checked public-meta category journal, so an
        // arbitrary same-typed private declaration cannot authorize a parser.
        if !reference_builtin_parser_table()
            .categories
            .contains_key(category)
        {
            let owner = categories::owner(category);
            self.name(&owner)?;
            self.dependencies.insert(owner);
        }
        Ok(())
    }

    fn description(&mut self, value: &Descr, depth: usize) -> Result<(), EngineExecutionError> {
        self.work()?;
        self.depth(depth)?;
        let nested = depth.saturating_add(1);
        match value {
            Descr::Const(name) => self.name(name),
            Descr::Cat(category, _) => self.category(category),
            Descr::Parser(name) => {
                self.name(name)?;
                self.dependencies.insert(name.clone());
                Ok(())
            }
            Descr::Unary(name, body)
            | Descr::Node {
                kind: name, body, ..
            }
            | Descr::TrailingNode {
                kind: name, body, ..
            } => {
                self.name(name)?;
                self.description(body, nested)
            }
            Descr::Binary(name, left, right) => {
                self.name(name)?;
                self.description(left, nested)?;
                self.description(right, nested)
            }
            Descr::NodeWithAntiquot(antiquot, kind, body) => {
                self.bytes(antiquot.len())?;
                self.name(kind)?;
                self.description(body, nested)
            }
            Descr::Symbol(symbol) | Descr::NonReservedSymbol(symbol, _) => self.bytes(symbol.len()),
            Descr::UnicodeSymbol(symbol, ascii, _) => {
                self.bytes(symbol.len())?;
                self.bytes(ascii.len())
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                ..
            } => {
                self.bytes(separator.len())?;
                self.description(item, nested)?;
                self.description(parser, nested)
            }
        }
    }
}

#[cfg(test)]
mod tests;
