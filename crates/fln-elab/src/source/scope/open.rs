//! Lexical `open ... in ...` scopes inside terms (`Lean.Parser.Term.open`) and
//! tactic scripts (`Lean.Parser.Tactic.open`), matching `Lean/Elab/Open.lean`
//! and `crates/fln/src/source_check/scopes.rs::transition_open`.
//!
//! No persistent environment state or admission authority is mutated here: the
//! caller saves `self.source_scope` before entry and restores it at the scope's
//! closing barrier (after resolving ready instance goals created inside the body).
use super::*;
use std::collections::BTreeSet;

fn malformed() -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax {
        expected: "open declaration in body",
    }
}

fn scope_err(error: ScopeError) -> NatDefinitionElabError {
    failure(SourceInferenceError::NameScope(error))
}

fn unknown_namespace(name: &Name) -> NatDefinitionElabError {
    failure(SourceInferenceError::UnknownConstant(name.clone()))
}

fn ident_list(node: &Syntax) -> Result<Vec<Name>, NatDefinitionElabError> {
    let items = expect_null_args(node, "open identifier list")?;
    let mut names = Vec::with_capacity(items.len());
    for item in items {
        let Syntax::Ident { val, .. } = item else {
            return Err(malformed());
        };
        names.push(val.clone());
    }
    if names.is_empty() {
        return Err(malformed());
    }
    Ok(names)
}

fn alias_err(error: crate::aliases::AliasError) -> NatDefinitionElabError {
    match error {
        crate::aliases::AliasError::Limit => failure(SourceInferenceError::ResourceLimit),
        _ => failure(SourceInferenceError::Scope),
    }
}

fn protected_err(error: crate::protected_names::ProtectedError) -> NatDefinitionElabError {
    match error {
        crate::protected_names::ProtectedError::Limit => {
            failure(SourceInferenceError::ResourceLimit)
        }
        other => failure(SourceInferenceError::ProtectedJournal(other)),
    }
}

fn collect_namespaces(
    scope: &SourceScope,
    env: &Environment,
) -> Result<BTreeSet<Name>, NatDefinitionElabError> {
    let mut namespaces = BTreeSet::new();
    let mut insert_ancestors = |mut name: Name| {
        while !name.is_anonymous() && namespaces.insert(name.clone()) {
            name = name.parent();
        }
    };
    for ns in crate::namespaces::read(env).map_err(instances::registry_error)? {
        insert_ancestors(ns);
    }
    let registry =
        crate::instances::InstanceRegistry::read_arc(env).map_err(instances::registry_error)?;
    for ns in registry.instance_namespaces() {
        insert_ancestors(ns.clone());
    }
    for ns in crate::source::scope::simp::named::namespaces(env)
        .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?
    {
        insert_ancestors(ns);
    }
    let entries = crate::symm::read(env).map_err(|e| failure(SourceInferenceError::Symm(e)))?;
    for entry in entries.iter() {
        if let Some(ns) = &entry.namespace {
            insert_ancestors(ns.clone());
        }
    }
    for entry in crate::ext::read(env).map_err(|e| failure(SourceInferenceError::Ext(e)))? {
        if let Some(ns) = entry.namespace {
            insert_ancestors(ns);
        }
    }
    for entry in crate::congr::read(env).map_err(|e| failure(SourceInferenceError::Congr(e)))? {
        if let Some(ns) = entry.namespace {
            insert_ancestors(ns);
        }
    }
    for entry in crate::custom_eliminators::read(env)
        .map_err(|e| failure(SourceInferenceError::CustomEliminator(e)))?
    {
        if let Some(ns) = entry.namespace {
            insert_ancestors(ns);
        }
    }
    for name in env.constant_names() {
        let parent = scope.user_name(name).parent();
        if !parent.is_anonymous() {
            insert_ancestors(parent);
        }
    }
    Ok(namespaces)
}

fn resolve_open_in(
    scope: &SourceScope,
    namespaces: &BTreeSet<Name>,
    name: &Name,
) -> Result<Vec<Name>, NatDefinitionElabError> {
    let parts = components(name).map_err(scope_err)?;
    if parts.is_empty() || (parts[0] == "_root_" && parts.len() == 1) {
        return Err(scope_err(ScopeError::InvalidName));
    }
    let absolute = if parts[0] == "_root_" {
        Name::from_components(parts[1..].iter().map(String::as_str))
    } else {
        name.clone()
    };
    let mut resolved = Vec::new();
    let mut enclosing = scope.namespace.clone();
    loop {
        let candidate = if enclosing.is_anonymous() {
            absolute.clone()
        } else {
            enclosing.append_core(name)
        };
        if namespaces.contains(&candidate) {
            resolved.push(candidate);
            break;
        }
        if enclosing.is_anonymous() {
            break;
        }
        enclosing = enclosing.parent();
    }
    for (position, opened) in scope.opened.iter().enumerate().rev() {
        if scope
            .open_exclusions
            .get(&position)
            .is_some_and(|hidden| hidden.contains(name))
        {
            continue;
        }
        let candidate = opened.append_core(name);
        if namespaces.contains(&candidate) {
            resolved.push(candidate);
        }
    }
    if resolved.is_empty() {
        return Err(unknown_namespace(name));
    }
    Ok(resolved)
}

fn resolve_member(
    scope: &SourceScope,
    env: &Environment,
    namespace: &Name,
    name: &Name,
    aliases: &AliasTable,
    protected: &ProtectedNames,
) -> Result<Option<Name>, NatDefinitionElabError> {
    let qualified = namespace.append_core(name);
    if env.contains(&qualified) {
        return Ok(Some(qualified));
    }
    scope
        .resolve_with_aliases(
            &qualified,
            |candidate| env.contains(candidate),
            aliases,
            protected,
        )
        .map_err(scope_err)
}

fn activate_namespace(
    scope: &mut SourceScope,
    env: &Environment,
    namespace: &Name,
) -> Result<(), NatDefinitionElabError> {
    scope
        .instance_scopes
        .activate(env, namespace)
        .map_err(instances::registry_error)?;
    scope
        .symm_scopes
        .activate(env, namespace)
        .map_err(|e| failure(SourceInferenceError::Symm(e)))?;
    scope
        .ext_scopes
        .activate(env, namespace)
        .map_err(|e| failure(SourceInferenceError::Ext(e)))?;
    scope
        .custom_eliminator_scopes
        .activate(env, namespace)
        .map_err(|e| failure(SourceInferenceError::CustomEliminator(e)))?;
    scope
        .named_simp
        .activate(env, namespace)
        .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;
    Ok(())
}

fn add_open(
    scope: &mut SourceScope,
    namespace: Name,
    excluded: &[Name],
) -> Result<(), NatDefinitionElabError> {
    if scope.opened.len() >= 4096 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if !excluded.is_empty() {
        scope
            .open_exclusions
            .insert(scope.opened.len(), excluded.iter().cloned().collect());
    }
    scope.opened.push(namespace);
    Ok(())
}

impl crate::source::Context {
    /// Apply `open <openDecl> in <body>` (`Term.open` or `Tactic.open`) to
    /// `self.source_scope`, returning `(body, saved_scope)`. On any failure,
    /// `self.source_scope` is untouched.
    pub(in crate::source) fn enter_source_open<'a>(
        &mut self,
        args: &'a [Syntax],
    ) -> Result<(&'a Syntax, OnWrite<SourceScope>), NatDefinitionElabError> {
        let [keyword, decl, separator, body] = args else {
            return Err(malformed());
        };
        expect_atom(keyword, "open", "scoped open keyword")?;
        expect_atom(separator, "in", "scoped open separator")?;
        let Syntax::Node {
            kind,
            args: decl_args,
            ..
        } = decl
        else {
            return Err(malformed());
        };

        let env = &self.txn.env;
        let namespaces = collect_namespaces(&self.source_scope, env)?;
        let mut next = self.source_scope.clone();

        if kind == &parser_kind(&["Command", "openScoped"]) {
            let [scoped_kw, names_node] = decl_args.as_slice() else {
                return Err(malformed());
            };
            expect_atom(scoped_kw, "scoped", "open scoped keyword")?;
            for name in ident_list(names_node)? {
                for namespace in resolve_open_in(&next, &namespaces, &name)? {
                    activate_namespace(&mut next, env, &namespace)?;
                }
            }
        } else if kind == &parser_kind(&["Command", "openSimple"]) {
            let [names_node] = decl_args.as_slice() else {
                return Err(malformed());
            };
            for name in ident_list(names_node)? {
                for namespace in resolve_open_in(&next, &namespaces, &name)? {
                    activate_namespace(&mut next, env, &namespace)?;
                    add_open(&mut next, namespace, &[])?;
                }
            }
        } else if kind == &parser_kind(&["Command", "openHiding"]) {
            let [Syntax::Ident { val: ns_name, .. }, hiding_kw, names_node] = decl_args.as_slice()
            else {
                return Err(malformed());
            };
            expect_atom(hiding_kw, "hiding", "open hiding keyword")?;
            let excluded = ident_list(names_node)?;
            let resolved = resolve_open_in(&next, &namespaces, ns_name)?;
            let [namespace] = resolved.as_slice() else {
                return Err(scope_err(ScopeError::Ambiguous(ns_name.clone(), resolved)));
            };
            let aliases = AliasTable::read(env).map_err(alias_err)?;
            let protected = ProtectedNames::read(env).map_err(protected_err)?;
            for hidden in &excluded {
                if resolve_member(&next, env, namespace, hidden, &aliases, &protected)?.is_none() {
                    return Err(failure(SourceInferenceError::UnknownConstant(
                        hidden.clone(),
                    )));
                }
            }
            activate_namespace(&mut next, env, namespace)?;
            add_open(&mut next, namespace.clone(), &excluded)?;
        } else if kind == &parser_kind(&["Command", "openOnly"]) {
            let [
                Syntax::Ident { val: ns_name, .. },
                open_paren,
                names_node,
                close_paren,
            ] = decl_args.as_slice()
            else {
                return Err(malformed());
            };
            expect_atom(open_paren, "(", "open only opener")?;
            expect_atom(close_paren, ")", "open only closer")?;
            let names = ident_list(names_node)?;
            let resolved = resolve_open_in(&next, &namespaces, ns_name)?;
            let aliases = AliasTable::read(env).map_err(alias_err)?;
            let protected = ProtectedNames::read(env).map_err(protected_err)?;
            let position = next.opened.len();
            for member in names {
                let mut hits = Vec::new();
                for ns in &resolved {
                    if let Some(decl_name) =
                        resolve_member(&next, env, ns, &member, &aliases, &protected)?
                        && !hits.contains(&decl_name)
                    {
                        hits.push(decl_name);
                    }
                }
                let [declaration] = hits.as_slice() else {
                    return Err(if hits.is_empty() {
                        failure(SourceInferenceError::UnknownConstant(member))
                    } else {
                        scope_err(ScopeError::Ambiguous(member, hits))
                    });
                };
                next.explicit_opens
                    .push((position, member, declaration.clone()));
            }
        } else if kind == &parser_kind(&["Command", "openRenaming"]) {
            let [Syntax::Ident { val: ns_name, .. }, renaming_kw, items_node] =
                decl_args.as_slice()
            else {
                return Err(malformed());
            };
            expect_atom(renaming_kw, "renaming", "open renaming keyword")?;
            let resolved = resolve_open_in(&next, &namespaces, ns_name)?;
            let [namespace] = resolved.as_slice() else {
                return Err(scope_err(ScopeError::Ambiguous(ns_name.clone(), resolved)));
            };
            let aliases = AliasTable::read(env).map_err(alias_err)?;
            let protected = ProtectedNames::read(env).map_err(protected_err)?;
            let items = expect_null_args(items_node, "open renaming list")?;
            for item in items {
                if matches!(item, Syntax::Atom { val, .. } if val == ",") {
                    continue;
                }
                let [
                    Syntax::Ident { val: from, .. },
                    arrow,
                    Syntax::Ident { val: to, .. },
                ] = expect_node(
                    item,
                    &parser_kind(&["Command", "openRenamingItem"]),
                    3,
                    "open renaming item",
                )?
                else {
                    return Err(malformed());
                };
                if !matches!(arrow, Syntax::Atom { val, .. } if val == "→" || val == "->") {
                    return Err(malformed());
                }
                let Some(declaration) =
                    resolve_member(&next, env, namespace, from, &aliases, &protected)?
                else {
                    return Err(failure(SourceInferenceError::UnknownConstant(from.clone())));
                };
                let before = next.opened.len();
                next.explicit_opens.push((before, to.clone(), declaration));
            }
        } else {
            return Err(malformed());
        }

        let saved = std::mem::replace(&mut self.source_scope, next);
        Ok((body, saved))
    }
}
