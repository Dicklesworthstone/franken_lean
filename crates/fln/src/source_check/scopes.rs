//! Section lifetimes affect source resolution, not the checked environment. Ending
//! a section restores lookup/universe state but never removes its declarations.
use super::*;
use crate::imported_macros::registrations::{MacroRegistrationError, RegisteredMacros};
use fln_elab::instances::scoped::ActiveScopes;
use fln_elab::source::scope::options::OptionRefusal;
use fln_elab::source::scope::{SourceScope, components};
use fln_parse::command_scope::ScopeCommand;
use fln_syntax::tree::Syntax;
use std::collections::BTreeSet;
use std::sync::{Arc, OnceLock};

mod instance_erasure;

#[derive(Clone)]
struct Frame {
    label: Option<String>,
    saved: SourceScope,
    public_instances: ActiveScopes,
    public_symm: fln_elab::symm::ActiveScopes,
    public_ext: fln_elab::ext::ActiveScopes,
    public_custom_eliminators: fln_elab::custom_eliminators::ActiveScopes,
    public_named_simp: fln_elab::source::scope::simp::named::ActiveScopes,
    imported_macros: Option<RegisteredMacros>,
}
#[derive(Clone, Default)]
pub(crate) struct Scopes {
    pub current: SourceScope,
    // Public and private journals have different rows and insertion positions.
    // Each namespace activation must retain the boundary in its own world.
    public_instances: ActiveScopes,
    public_symm: fln_elab::symm::ActiveScopes,
    public_ext: fln_elab::ext::ActiveScopes,
    public_custom_eliminators: fln_elab::custom_eliminators::ActiveScopes,
    public_named_simp: fln_elab::source::scope::simp::named::ActiveScopes,
    // Imported macro activations have the same lexical lifetime as opened
    // namespaces. The registry retains its checked owners independently of the
    // ordinary source name-resolution state.
    imported_macros: Option<RegisteredMacros>,
    stack: Vec<Frame>,
    initial: Option<Arc<InitialNamespaces>>,
    namespaces: BTreeSet<Name>,
}

/// A file that never resolves an `open` need not scan its entire import
/// closure. Freeze the initial name view too: later private-module settings
/// must not rename an imported prefix. Local observations stay per branch.
struct InitialNamespaces {
    env: Environment,
    scope: SourceScope,
    names: OnceLock<BTreeSet<Name>>,
}

impl InitialNamespaces {
    fn contains(&self, candidate: &Name) -> bool {
        self.names
            .get_or_init(|| {
                let mut names = BTreeSet::new();
                for name in self.env.constant_names() {
                    observe_parents(&mut names, self.scope.user_name(name));
                }
                names
            })
            .contains(candidate)
    }
}

fn observe_parents(names: &mut BTreeSet<Name>, name: Name) {
    let mut parent = name.parent();
    while !parent.is_anonymous() && names.insert(parent.clone()) {
        parent = parent.parent();
    }
}

pub(crate) enum TransitionError {
    Scope(String),
    /// An option the table refuses without judging the source: no row, or a value this engine
    /// cannot honor. A value of the wrong type is a `Scope` refusal, as the pin refuses it too.
    Option(OptionRefusal),
    Registry(fln_elab::instances::InstanceRegistryError),
    Symm(fln_elab::symm::SymmRegistryError),
    Ext(fln_elab::ext::ExtRegistryError),
    Congr(fln_elab::congr::CongrRegistryError),
    CustomEliminator(fln_elab::custom_eliminators::CustomEliminatorError),
    NamedSimp(fln_elab::source::scope::simp::SimpSetError),
    Macro(MacroRegistrationError),
}

impl TransitionError {
    /// The refusal as a message, for a front door without per-file coordinates.
    pub fn message(self) -> String {
        match self {
            Self::Scope(message) => message,
            Self::Option(refusal) => refusal.to_string(),
            Self::Registry(error) => format!("{error:?}"),
            Self::Symm(error) => error.to_string(),
            Self::Ext(error) => error.to_string(),
            Self::Congr(error) => error.to_string(),
            Self::CustomEliminator(error) => error.to_string(),
            Self::NamedSimp(error) => error.to_string(),
            Self::Macro(error) => error.to_string(),
        }
    }
    /// The refusal as the error of command `index` in a command stream. An option refusal keeps
    /// its kind, as in [`Self::into_source`]; any other refusal is the scope transition's message.
    pub fn into_command(self, index: usize, at: fln_parse::BytePos) -> EngineExecutionError {
        let error = match self {
            Self::Option(refusal) => option_refusal(refusal),
            other => EngineExecutionError::ScopeTransition {
                message: other.message(),
            },
        };
        EngineExecutionError::BatchCommand {
            index,
            error: Box::new(error),
            at: Some(at),
        }
    }
    pub fn into_source(self, file: usize, command: usize, offset: usize) -> SourceCheckError {
        match self {
            Self::Scope(message) => SourceCheckError::Scope {
                file,
                command,
                offset,
                message,
            },
            Self::Registry(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::InstanceRegistry(error),
                        ),
                    ),
                )),
            },
            Self::Symm(fln_elab::symm::SymmRegistryError::Limit) => SourceCheckError::Limit {
                resource: "symmetry scope entries",
                limit: fln_elab::symm::MAX_ROWS,
            },
            Self::Symm(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::Symm(error),
                        ),
                    ),
                )),
            },
            Self::Ext(fln_elab::ext::ExtRegistryError::Limit) => SourceCheckError::Limit {
                resource: "extensionality scope entries",
                limit: fln_elab::ext::MAX_ROWS,
            },
            Self::Ext(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::Ext(error),
                        ),
                    ),
                )),
            },
            Self::Congr(fln_elab::congr::CongrRegistryError::Limit) => SourceCheckError::Limit {
                resource: "congruence scope entries",
                limit: fln_elab::congr::MAX_ROWS,
            },
            Self::Congr(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::Congr(error),
                        ),
                    ),
                )),
            },
            Self::CustomEliminator(fln_elab::custom_eliminators::CustomEliminatorError::Limit) => {
                SourceCheckError::Limit {
                    resource: "custom eliminator scope entries",
                    limit: fln_elab::custom_eliminators::MAX_ROWS,
                }
            }
            Self::CustomEliminator(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::CustomEliminator(error),
                        ),
                    ),
                )),
            },
            Self::NamedSimp(fln_elab::source::scope::simp::SimpSetError::Limit) => {
                SourceCheckError::Limit {
                    resource: "named simp scope entries",
                    limit: 4096,
                }
            }
            Self::NamedSimp(error) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::SimpSet(error),
                        ),
                    ),
                )),
            },
            Self::Option(refusal) => SourceCheckError::Command {
                file,
                command,
                offset,
                error: Box::new(option_refusal(refusal)),
            },
            Self::Macro(error) => SourceCheckError::ImportedMacro {
                file,
                command,
                offset,
                error: Box::new(crate::imported_macros::source::SourceMacroError::Binding(
                    Box::new(error),
                )),
            },
        }
    }
}

/// An option refusal as the elaborator reports one inside a term, so that a `set_option` command
/// and a `set_option … in` term are classed alike.
fn option_refusal(refusal: OptionRefusal) -> EngineExecutionError {
    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::Option(refusal),
        ),
    ))
}

impl Scopes {
    /// Only the option table admits an option; a refusal names it and keeps its kind. An honored
    /// option is kept in the scope, so `end` restores the value the enclosing scope had.
    fn set_option(
        &mut self,
        name: Name,
        value: fln_core::options::DataValue,
    ) -> Result<(), OptionRefusal> {
        match fln_elab::source::scope::options::admit(&name, &value)? {
            fln_elab::source::scope::options::Effect::Honored => {
                self.current.options.insert(name, value);
            }
            fln_elab::source::scope::options::Effect::NoChange => {}
        }
        Ok(())
    }

    /// Apply lexical effects against the exact predecessor environment. Keep
    /// activation times in each saved frame, not in the persistent registry.
    /// A failed command discards its enclosing private source-check batch.
    pub fn transition(
        &mut self,
        command: ScopeCommand,
        env: &Environment,
    ) -> Result<(), TransitionError> {
        self.transition_worlds(command, env, None)
    }

    pub fn transition_worlds(
        &mut self,
        command: ScopeCommand,
        env: &Environment,
        public_env: Option<&Environment>,
    ) -> Result<(), TransitionError> {
        match command {
            ScopeCommand::Namespace(name) => {
                let parts = components(&name).map_err(|e| TransitionError::Scope(e.to_string()))?;
                if parts.is_empty() || parts.iter().any(|part| part == "_root_") {
                    return Err(TransitionError::Scope("invalid namespace label".into()));
                }
                // `namespace A.B` is two scopes. Activate A before saving the
                // frame for B, so `end B` restores A's active instances.
                for part in parts {
                    self.apply(ScopeCommand::Namespace(Name::str(Name::anonymous(), part)))
                        .map_err(TransitionError::Scope)?;
                    self.current
                        .instance_scopes
                        .activate(env, &self.current.namespace)
                        .map_err(TransitionError::Registry)?;
                    self.current
                        .symm_scopes
                        .activate(env, &self.current.namespace)
                        .map_err(TransitionError::Symm)?;
                    self.current
                        .ext_scopes
                        .activate(env, &self.current.namespace)
                        .map_err(TransitionError::Ext)?;
                    self.current
                        .custom_eliminator_scopes
                        .activate(env, &self.current.namespace)
                        .map_err(TransitionError::CustomEliminator)?;
                    self.current
                        .named_simp
                        .activate(env, &self.current.namespace)
                        .map_err(TransitionError::NamedSimp)?;
                    if let Some(public_env) = public_env {
                        self.public_instances
                            .activate(public_env, &self.current.namespace)
                            .map_err(TransitionError::Registry)?;
                        self.public_symm
                            .activate(public_env, &self.current.namespace)
                            .map_err(TransitionError::Symm)?;
                        self.public_ext
                            .activate(public_env, &self.current.namespace)
                            .map_err(TransitionError::Ext)?;
                        self.public_custom_eliminators
                            .activate(public_env, &self.current.namespace)
                            .map_err(TransitionError::CustomEliminator)?;
                        self.public_named_simp
                            .activate(public_env, &self.current.namespace)
                            .map_err(TransitionError::NamedSimp)?;
                    }
                    if let Some(registry) = &self.imported_macros {
                        self.imported_macros = Some(
                            registry
                                .activate_scoped(&self.current.namespace)
                                .map_err(TransitionError::Macro)?,
                        );
                    }
                }
            }
            ScopeCommand::Open(names) => {
                return self.transition_open(names, false, None, env, public_env);
            }
            ScopeCommand::OpenHiding { namespace, names } => {
                return self.transition_open(vec![namespace], false, Some(names), env, public_env);
            }
            ScopeCommand::OpenExplicit { namespace, names } => {
                self.observe_namespaces(env)
                    .map_err(TransitionError::Registry)?;
                let resolved = self
                    .explicit_opens(env, &namespace, &names)
                    .map_err(TransitionError::Scope)?;
                let position = self.current.opened.len();
                for (opened_id, declaration) in resolved {
                    self.current
                        .explicit_opens
                        .push((position, opened_id, declaration));
                }
            }
            ScopeCommand::OpenRenaming { namespace, renames } => {
                self.observe_namespaces(env)
                    .map_err(TransitionError::Registry)?;
                let namespaces = self
                    .resolve_open_in(&self.current, &namespace)
                    .map_err(TransitionError::Scope)?;
                let [ns] = namespaces.as_slice() else {
                    return Err(TransitionError::Scope(format!(
                        "ambiguous namespace `{}`",
                        namespace.to_display_string()
                    )));
                };
                let aliases = fln_elab::aliases::AliasTable::read(env)
                    .map_err(|error| TransitionError::Scope(error.to_string()))?;
                let protected = fln_elab::protected_names::ProtectedNames::read(env)
                    .map_err(|error| TransitionError::Scope(error.to_string()))?;
                // Lean.Elab.OpenDecl.elabOpenDecl resolves successive pairs against
                // the preceding aliases. Publish the lexical state only on success.
                let mut next = self.current.clone();
                for (from, to) in renames {
                    let declaration =
                        Self::resolve_member(&next, env, ns, &from, &aliases, &protected)
                            .map_err(TransitionError::Scope)?
                            .ok_or_else(|| {
                                TransitionError::Scope(format!(
                                    "unknown declaration `{}`",
                                    from.to_display_string()
                                ))
                            })?;
                    next.explicit_opens
                        .push((next.opened.len(), to, declaration));
                }
                self.current = next;
            }
            ScopeCommand::OpenScoped(names) => {
                return self.transition_open(names, true, None, env, public_env);
            }
            ScopeCommand::SetOption { name, value } => {
                self.set_option(name, value)
                    .map_err(|refusal| match refusal {
                        OptionRefusal::WrongType { .. } => {
                            TransitionError::Scope(refusal.to_string())
                        }
                        refusal => TransitionError::Option(refusal),
                    })?;
            }
            other => self.apply(other).map_err(TransitionError::Scope)?,
        }
        Ok(())
    }

    fn transition_open(
        &mut self,
        names: Vec<Name>,
        scoped_only: bool,
        exclusions: Option<Vec<Name>>,
        env: &Environment,
        public_env: Option<&Environment>,
    ) -> Result<(), TransitionError> {
        let mut next = self.current.clone();
        self.observe_namespaces(env)
            .map_err(TransitionError::Registry)?;
        let mut public_instances = self.public_instances.clone();
        let mut public_symm = self.public_symm.clone();
        let mut public_ext = self.public_ext.clone();
        let mut public_custom_eliminators = self.public_custom_eliminators.clone();
        let mut public_named_simp = self.public_named_simp.clone();
        let mut imported_macros = self.imported_macros.clone();
        let registry = fln_elab::instances::InstanceRegistry::read_arc(env)
            .map_err(TransitionError::Registry)?;
        for namespace in registry.instance_namespaces() {
            self.namespaces.insert(namespace.clone());
            self.observe(namespace);
        }
        for namespace in fln_elab::source::scope::simp::named::namespaces(env)
            .map_err(TransitionError::NamedSimp)?
        {
            self.observe_namespace(&namespace);
        }
        for entry in fln_elab::symm::read(env)
            .map_err(TransitionError::Symm)?
            .iter()
        {
            if let Some(namespace) = &entry.namespace {
                self.observe_namespace(namespace);
            }
        }
        for entry in fln_elab::ext::read(env).map_err(TransitionError::Ext)? {
            if let Some(namespace) = entry.namespace {
                self.observe_namespace(&namespace);
            }
        }
        for stored in fln_elab::congr::read(env).map_err(TransitionError::Congr)? {
            if let Some(namespace) = stored.namespace {
                self.observe_namespace(&namespace);
            }
        }
        for entry in
            fln_elab::custom_eliminators::read(env).map_err(TransitionError::CustomEliminator)?
        {
            if let Some(namespace) = entry.namespace {
                self.observe_namespace(&namespace);
            }
        }
        // The pin elaborates an open declaration left-to-right in a private
        // name-resolution state: `open Lean Elab` first makes `Lean.Elab`
        // available. No prefix of a failed command may escape that state.
        for name in names {
            let resolved = self
                .resolve_open_in(&next, &name)
                .map_err(TransitionError::Scope)?;
            if let Some(excluded) = &exclusions {
                let [namespace] = resolved.as_slice() else {
                    return Err(TransitionError::Scope(format!(
                        "ambiguous namespace `{}`",
                        name.to_display_string()
                    )));
                };
                let aliases = fln_elab::aliases::AliasTable::read(env)
                    .map_err(|error| TransitionError::Scope(error.to_string()))?;
                let protected = fln_elab::protected_names::ProtectedNames::read(env)
                    .map_err(|error| TransitionError::Scope(error.to_string()))?;
                for hidden in excluded {
                    Self::resolve_member(&next, env, namespace, hidden, &aliases, &protected)
                        .map_err(TransitionError::Scope)?
                        .ok_or_else(|| {
                            TransitionError::Scope(format!(
                                "unknown declaration `{}`",
                                hidden.to_display_string()
                            ))
                        })?;
                }
            }
            for namespace in resolved {
                next.instance_scopes
                    .activate(env, &namespace)
                    .map_err(TransitionError::Registry)?;
                next.symm_scopes
                    .activate(env, &namespace)
                    .map_err(TransitionError::Symm)?;
                next.ext_scopes
                    .activate(env, &namespace)
                    .map_err(TransitionError::Ext)?;
                next.custom_eliminator_scopes
                    .activate(env, &namespace)
                    .map_err(TransitionError::CustomEliminator)?;
                next.named_simp
                    .activate(env, &namespace)
                    .map_err(TransitionError::NamedSimp)?;
                if let Some(public_env) = public_env {
                    public_instances
                        .activate(public_env, &namespace)
                        .map_err(TransitionError::Registry)?;
                    public_symm
                        .activate(public_env, &namespace)
                        .map_err(TransitionError::Symm)?;
                    public_ext
                        .activate(public_env, &namespace)
                        .map_err(TransitionError::Ext)?;
                    public_custom_eliminators
                        .activate(public_env, &namespace)
                        .map_err(TransitionError::CustomEliminator)?;
                    public_named_simp
                        .activate(public_env, &namespace)
                        .map_err(TransitionError::NamedSimp)?;
                }
                if let Some(registry) = &imported_macros {
                    imported_macros = Some(
                        registry
                            .activate_scoped(&namespace)
                            .map_err(TransitionError::Macro)?,
                    );
                }
                if !scoped_only {
                    Self::add_open(
                        &mut next,
                        namespace,
                        exclusions.as_deref().unwrap_or_default(),
                    )
                    .map_err(TransitionError::Scope)?;
                }
            }
        }
        self.current = next;
        self.public_instances = public_instances;
        self.public_symm = public_symm;
        self.public_ext = public_ext;
        self.public_custom_eliminators = public_custom_eliminators;
        self.public_named_simp = public_named_simp;
        self.imported_macros = imported_macros;
        Ok(())
    }

    /// Install the imported world's original registry at a file boundary.
    /// Scoped-only namespaces may have no ordinary declaration bearing their
    /// name, so retain those exact anchors for normal namespace resolution.
    pub(crate) fn set_imported_macros(&mut self, registry: RegisteredMacros) {
        for namespace in registry.scoped_namespaces() {
            self.observe_namespace(namespace);
        }
        self.imported_macros = Some(registry);
    }

    pub(crate) fn imported_macros(&self) -> Option<&RegisteredMacros> {
        self.imported_macros.as_ref()
    }

    /// Imported empty namespaces are lookup anchors, not checked declarations.
    pub(crate) fn observe_namespace(&mut self, namespace: &Name) {
        let mut parent = namespace.clone();
        while !parent.is_anonymous() {
            self.namespaces.insert(parent.clone());
            parent = parent.parent();
        }
    }

    /// The same lexical state with activation chronology from the public
    /// journal. Selection only clones a snapshot; it never opens a namespace.
    pub fn public_scope(&self) -> SourceScope {
        let mut scope = self.current.clone();
        scope.instance_scopes = self.public_instances.clone();
        scope.symm_scopes = self.public_symm.clone();
        scope.ext_scopes = self.public_ext.clone();
        scope.custom_eliminator_scopes = self.public_custom_eliminators.clone();
        scope.named_simp = self.public_named_simp.clone();
        scope
    }

    pub fn command_scope(
        &self,
        source: &[u8],
    ) -> Result<SourceScope, fln_elab::NatDefinitionFrontendError> {
        Ok(self.of_its_world(self.current.for_command_source(source)?))
    }

    /// [`Self::command_scope`] of a declaration that has been read.
    pub(crate) fn declaration_scope(
        &self,
        syntax: &Syntax,
    ) -> Result<SourceScope, fln_elab::NatDefinitionElabError> {
        Ok(self.of_its_world(self.current.for_declaration(syntax)?))
    }

    fn of_its_world(&self, mut scope: SourceScope) -> SourceScope {
        if scope.exports_declaration() {
            scope.instance_scopes = self.public_instances.clone();
            scope.symm_scopes = self.public_symm.clone();
            scope.ext_scopes = self.public_ext.clone();
            scope.named_simp = self.public_named_simp.clone();
        }
        scope
    }

    /// Commit the two lexical successors only after their enclosing metadata
    /// command and public projection have both succeeded.
    pub(super) fn set_named_simp_scopes(
        &mut self,
        private: fln_elab::source::scope::simp::named::ActiveScopes,
        public: fln_elab::source::scope::simp::named::ActiveScopes,
    ) {
        self.current.named_simp = private;
        self.public_named_simp = public;
    }

    pub(super) fn set_symm_scopes(
        &mut self,
        private: fln_elab::symm::ActiveScopes,
        public: fln_elab::symm::ActiveScopes,
    ) {
        self.current.symm_scopes = private;
        self.public_symm = public;
    }

    pub(super) fn set_ext_scopes(
        &mut self,
        private: fln_elab::ext::ActiveScopes,
        public: fln_elab::ext::ActiveScopes,
    ) {
        self.current.ext_scopes = private;
        self.public_ext = public;
    }

    pub(super) fn set_custom_eliminator_scopes(
        &mut self,
        private: fln_elab::custom_eliminators::ActiveScopes,
        public: fln_elab::custom_eliminators::ActiveScopes,
    ) {
        self.current.custom_eliminator_scopes = private;
        self.public_custom_eliminators = public;
    }

    /// `open Ns (a b …)`: each name with the one declaration `ns ++ name` it denotes among the
    /// namespaces `Ns` resolves to (`resolveNameUsingNamespacesCore`).
    fn explicit_opens(
        &self,
        env: &Environment,
        namespace: &Name,
        names: &[Name],
    ) -> Result<Vec<(Name, Name)>, String> {
        let namespaces = self.resolve_open_in(&self.current, namespace)?;
        if namespaces.is_empty() {
            return Err(format!(
                "unknown namespace `{}`",
                namespace.to_display_string()
            ));
        }
        self.namespace_members(env, &namespaces, names)
    }

    /// `elabExport` uses the same member resolver as an explicit open, and
    /// rejects a single namespace equal to the enclosing namespace.
    pub fn export_aliases(
        &mut self,
        env: &Environment,
        namespace: &Name,
        names: &[Name],
    ) -> Result<Vec<(Name, Name)>, TransitionError> {
        self.observe_namespaces(env)
            .map_err(TransitionError::Registry)?;
        // `export _root_ (...)` names the root namespace itself; ordinary
        // namespace labels still use the qualified/opened namespace resolver.
        let namespaces = if namespace == &Name::from_components(["_root_"]) {
            vec![Name::anonymous()]
        } else {
            self.resolve_open_in(&self.current, namespace)
                .map_err(TransitionError::Scope)?
        };
        if namespaces.is_empty() {
            return Err(TransitionError::Scope(format!(
                "unknown namespace `{}`",
                namespace.to_display_string()
            )));
        }
        if namespaces == [self.current.namespace.clone()] {
            return Err(TransitionError::Scope(
                "invalid 'export', self export".into(),
            ));
        }
        Ok(self
            .namespace_members(env, &namespaces, names)
            .map_err(TransitionError::Scope)?
            .into_iter()
            .map(|(name, declaration)| (self.current.namespace.append_core(&name), declaration))
            .collect())
    }

    fn namespace_members(
        &self,
        env: &Environment,
        namespaces: &[Name],
        names: &[Name],
    ) -> Result<Vec<(Name, Name)>, String> {
        let table = fln_elab::aliases::AliasTable::read(env).map_err(|error| error.to_string())?;
        let protected = fln_elab::protected_names::ProtectedNames::read(env)
            .map_err(|error| error.to_string())?;
        let mut aliases = Vec::with_capacity(names.len());
        for name in names {
            // The pin's `OpenDecl.resolveId` first tries the exact declaration,
            // including protected names. Only an absent exact name falls back to
            // ordinary global resolution; this is what permits re-exported aliases.
            // A failed namespace does not mask a unique success in another one.
            let mut candidates = Vec::new();
            let mut last_error = None;
            for ns in namespaces {
                match Self::resolve_member(&self.current, env, ns, name, &table, &protected) {
                    Ok(Some(declaration)) => candidates.push(declaration),
                    Ok(None) => {}
                    Err(error) => last_error = Some(error),
                }
            }
            let [declaration] = candidates.as_slice() else {
                return Err(if candidates.is_empty() {
                    last_error.unwrap_or_else(|| {
                        format!("unknown declaration `{}`", name.to_display_string())
                    })
                } else {
                    format!("ambiguous identifier `{}`", name.to_display_string())
                });
            };
            aliases.push((name.clone(), declaration.clone()));
        }
        Ok(aliases)
    }

    fn resolve_member(
        scope: &SourceScope,
        env: &Environment,
        namespace: &Name,
        name: &Name,
        aliases: &fln_elab::aliases::AliasTable,
        protected: &fln_elab::protected_names::ProtectedNames,
    ) -> Result<Option<Name>, String> {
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
            .map_err(|error| error.to_string())
    }

    /// Namespace lookup is not global-constant lookup. The Reference's
    /// `resolveNamespace` pools the first enclosing/root namespace with every
    /// opened namespace's matching child. A plain `open` opens all those
    /// namespaces; only selective/renaming forms require a unique target.
    fn resolve_open_in(&self, scope: &SourceScope, name: &Name) -> Result<Vec<Name>, String> {
        let parts = components(name).map_err(|e| e.to_string())?;
        if parts.is_empty() || (parts[0] == "_root_" && parts.len() == 1) {
            return Err("invalid namespace name".into());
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
            if self.has_namespace(&candidate) {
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
                .is_some_and(|names| names.contains(name))
            {
                continue;
            }
            let candidate = opened.append_core(name);
            if self.has_namespace(&candidate) {
                resolved.push(candidate);
            }
        }
        if resolved.is_empty() {
            return Err(format!("unknown namespace `{}`", name.to_display_string()));
        }
        Ok(resolved)
    }

    fn add_open(scope: &mut SourceScope, namespace: Name, excluded: &[Name]) -> Result<(), String> {
        // The pin retains repeated opens. A later selective open may require
        // one namespace interpretation, so equal matches still count twice.
        // One short namespace can expand to many matches; bound the result.
        if scope.opened.len() >= 4096 {
            return Err("scope items limit exceeded".into());
        }
        if !excluded.is_empty() {
            scope
                .open_exclusions
                .insert(scope.opened.len(), excluded.iter().cloned().collect());
        }
        scope.opened.push(namespace);
        Ok(())
    }

    /// A file's initial lexical scope retains the engine's native capabilities
    /// and its mode's code generation permissions.
    pub fn new(engine: &Engine, options: &KVMap) -> Self {
        let current = engine.source_scope_with_options(options);
        Self {
            initial: Some(Arc::new(InitialNamespaces {
                env: engine.environment().clone(),
                scope: current.clone(),
                names: OnceLock::new(),
            })),
            current,
            ..Self::default()
        }
    }

    fn has_namespace(&self, candidate: &Name) -> bool {
        self.namespaces.contains(candidate)
            || self
                .initial
                .as_ref()
                .is_some_and(|base| base.contains(candidate))
    }

    /// Resume an editor's completed lexical prefix. Preserve both journals'
    /// original activation points; only the pending wrappers may activate new
    /// namespaces. Namespace discovery grants no declaration authority and is
    /// bounded independently by the editor's lookup limits.
    pub(super) fn from_checked_prefix(
        current: SourceScope,
        public: Option<&SourceScope>,
        env: &Environment,
        max_names: usize,
        max_name_bytes: usize,
    ) -> Result<Self, (&'static str, usize)> {
        let mut scopes = Self {
            current,
            public_instances: public
                .map(|scope| scope.instance_scopes.clone())
                .unwrap_or_default(),
            public_symm: public
                .map(|scope| scope.symm_scopes.clone())
                .unwrap_or_default(),
            public_ext: public
                .map(|scope| scope.ext_scopes.clone())
                .unwrap_or_default(),
            public_custom_eliminators: public
                .map(|scope| scope.custom_eliminator_scopes.clone())
                .unwrap_or_default(),
            ..Self::default()
        };
        for (index, name) in env.constant_names().enumerate() {
            if index >= max_names {
                return Err(("completion scope candidates", max_names));
            }
            let mut current = name.clone();
            let mut bytes = 0usize;
            while !current.is_anonymous() {
                let component = match current.leaf_view() {
                    fln_core::name::LeafView::Str(text) => text.len(),
                    fln_core::name::LeafView::Num(value) => value.to_string().len(),
                    fln_core::name::LeafView::Anonymous => unreachable!(),
                };
                bytes = bytes
                    .checked_add(component)
                    .and_then(|bytes| bytes.checked_add(1))
                    .filter(|bytes| *bytes <= max_name_bytes)
                    .ok_or(("completion scope name bytes", max_name_bytes))?;
                current = current.parent();
            }
            let mut parent = scopes.current.user_name(name).parent();
            while !parent.is_anonymous() && !scopes.namespaces.contains(&parent) {
                if scopes.namespaces.len() >= max_names {
                    return Err(("completion scope namespaces", max_names));
                }
                scopes.namespaces.insert(parent.clone());
                parent = parent.parent();
            }
        }
        Ok(scopes)
    }

    /// Empty and re-export-only namespaces have their own registrations. A
    /// dotted alias cannot manufacture one of its own proper prefixes.
    fn observe_namespaces(
        &mut self,
        env: &Environment,
    ) -> Result<(), fln_elab::instances::InstanceRegistryError> {
        self.namespaces.extend(fln_elab::namespaces::read(env)?);
        Ok(())
    }

    fn observe(&mut self, name: &Name) {
        observe_parents(&mut self.namespaces, self.current.user_name(name));
    }
    pub(super) fn observe_syntax(&mut self, declaration: &Name) {
        self.observe(declaration);
    }

    /// Publish source-only selection after the command's declarations have
    /// passed both checkers. Public and private worlds keep distinct journal
    /// anchors, and neither view advances if either activation fails.
    pub fn admitted_batch(
        &mut self,
        batch: &DeclarationBatchAdmission,
        env: &Environment,
        public_env: Option<&Environment>,
    ) -> Result<(), TransitionError> {
        let mut instances = self.current.instance_scopes.clone();
        let mut public_instances = self.public_instances.clone();
        let mut symm = self.current.symm_scopes.clone();
        let mut public_symm = self.public_symm.clone();
        let mut ext = self.current.ext_scopes.clone();
        let mut public_ext = self.public_ext.clone();
        let mut custom_eliminators = self.current.custom_eliminator_scopes.clone();
        let mut public_custom_eliminators = self.public_custom_eliminators.clone();
        let mut named_simp = self.current.named_simp.clone();
        let mut public_named_simp = self.public_named_simp.clone();
        if let Some((name, priority)) = &batch.local_instance {
            instances
                .register_local(env, name, *priority)
                .map_err(TransitionError::Registry)?;
            if let Some(public_env) = public_env
                && public_env.contains(name)
            {
                public_instances
                    .register_local(public_env, name, *priority)
                    .map_err(TransitionError::Registry)?;
            }
        }
        for lemma in &batch.local_symm {
            symm.register_local(env, lemma.clone())
                .map_err(TransitionError::Symm)?;
            if let Some(public_env) = public_env
                && public_env.contains(&lemma.declaration)
            {
                public_symm
                    .register_local(public_env, lemma.clone())
                    .map_err(TransitionError::Symm)?;
            }
        }
        for lemma in &batch.local_ext {
            ext.register_local(env, lemma.clone())
                .map_err(TransitionError::Ext)?;
            if let Some(public_env) = public_env
                && public_env.contains(&lemma.declaration)
            {
                public_ext
                    .register_local(public_env, lemma.clone())
                    .map_err(TransitionError::Ext)?;
            }
        }
        for eliminator in &batch.local_custom_eliminators {
            custom_eliminators
                .register_local(env, eliminator.clone())
                .map_err(TransitionError::CustomEliminator)?;
            if let Some(public_env) = public_env
                && public_env.contains(&eliminator.elim_name)
            {
                public_custom_eliminators
                    .register_local(public_env, eliminator.clone())
                    .map_err(TransitionError::CustomEliminator)?;
            }
        }
        for registration in &batch.local_named_simp {
            named_simp
                .register_local(env, registration.clone())
                .map_err(TransitionError::NamedSimp)?;
            if let Some(public_env) = public_env
                && registration
                    .visible(public_env)
                    .map_err(TransitionError::NamedSimp)?
            {
                public_named_simp
                    .register_local(public_env, registration.clone())
                    .map_err(TransitionError::NamedSimp)?;
            }
        }
        self.current.instance_scopes = instances;
        self.public_instances = public_instances;
        self.set_symm_scopes(symm, public_symm);
        self.set_ext_scopes(ext, public_ext);
        self.set_custom_eliminator_scopes(custom_eliminators, public_custom_eliminators);
        self.set_named_simp_scopes(named_simp, public_named_simp);
        for entry in &batch.local_simp {
            let mut rule = entry.clone();
            rule.order = usize::MAX - self.current.local_simp.len();
            self.current.local_simp_erased.remove(&rule.declaration);
            self.current.local_simp.push(rule);
        }
        for (kind, entry) in &batch.congr_theorems {
            if !self.current.congr_theorems.contains(entry) {
                self.current.congr_theorems.push(entry.clone());
            }
            if *kind == fln_elab::source::scope::congr::Kind::Global {
                for frame in &mut self.stack {
                    if !frame.saved.congr_theorems.contains(entry) {
                        frame.saved.congr_theorems.push(entry.clone());
                    }
                }
            }
        }
        for row in &batch.admissions {
            self.admitted(&row.declaration);
        }
        Ok(())
    }

    /// `attribute [local instance] x …`: each declaration, resolved in this scope, selected as a
    /// local instance until the scope ends, in the public world too, as [`Self::admitted_batch`]
    /// selects a `local instance` declaration.
    pub fn local_instance_attribute(
        &mut self,
        env: &Environment,
        public_env: Option<&Environment>,
        requested: &[Name],
        priority: u32,
    ) -> Result<(), String> {
        let mut instances = self.current.instance_scopes.clone();
        let mut public_instances = self.public_instances.clone();
        for requested in requested {
            let name = self
                .current
                .resolve(requested, |name| env.contains(name))
                .map_err(|error| error.to_string())?
                // The pin's words for a name nothing resolves (`realizeGlobalConstNoOverload`).
                .ok_or_else(|| format!("Unknown constant `{}`", requested.to_display_string()))?;
            instances
                .register_local(env, &name, priority)
                .map_err(|error| format!("{error:?}"))?;
            if let Some(public_env) = public_env
                && public_env.contains(&name)
            {
                public_instances
                    .register_local(public_env, &name, priority)
                    .map_err(|error| format!("{error:?}"))?;
            }
        }
        self.current.instance_scopes = instances;
        self.public_instances = public_instances;
        Ok(())
    }

    pub fn admitted(&mut self, declaration: &Declaration) {
        match declaration {
            Declaration::Axiom(v) => self.observe(&v.base.name),
            Declaration::Defn(v) => self.observe(&v.base.name),
            Declaration::Thm(v) => self.observe(&v.base.name),
            Declaration::Opaque(v) => self.observe(&v.base.name),
            Declaration::Mutual(vs) => {
                for v in vs {
                    self.observe(&v.base.name);
                }
            }
            Declaration::Inductive(block) => {
                for v in &block.types {
                    self.observe(&v.base.name);
                }
                for v in &block.ctors {
                    self.observe(&v.base.name);
                }
            }
            Declaration::Quotient(vs) => {
                for v in vs {
                    self.observe(&v.base.name);
                }
            }
        }
    }

    /// Whether the scope stack is at top level (outside any `section`, `namespace`, or `... in`).
    pub(crate) fn is_top_level(&self) -> bool {
        self.stack.is_empty()
    }

    /// Whether no namespace, section, open, variable, option, computability,
    /// or module-system scope diverges from the worker's initial scope.
    pub(crate) fn is_default_scope(&self, engine: &Engine, options: &KVMap) -> bool {
        if !self.stack.is_empty() || self.imported_macros.is_some() {
            return false;
        }
        let mut normalized = self.current.clone();
        normalized.source_site = None;
        normalized == engine.source_scope_with_options(options)
    }
    pub fn check_limits(&self, command: &ScopeCommand) -> Result<(), (&'static str, usize)> {
        const MAX_DEPTH: usize = 256;
        const MAX_ITEMS: usize = 4096;
        let added_scopes = match command {
            ScopeCommand::Namespace(name)
            | ScopeCommand::Section(Some(name))
            | ScopeCommand::SectionWithModifiers {
                name: Some(name), ..
            } => components(name).map_or(MAX_DEPTH + 1, |parts| parts.len()),
            ScopeCommand::Section(None) | ScopeCommand::SectionWithModifiers { name: None, .. } => {
                1
            }
            _ => 0,
        };
        if self.stack.len().saturating_add(added_scopes) > MAX_DEPTH {
            return Err(("scope depth", MAX_DEPTH));
        }
        let (old, new) = match command {
            ScopeCommand::Open(names) => (self.current.opened.len(), names.len()),
            ScopeCommand::OpenHiding { names, .. } => (
                self.current.opened.len().saturating_add(
                    self.current
                        .open_exclusions
                        .values()
                        .map(BTreeSet::len)
                        .sum(),
                ),
                names.len().saturating_add(1),
            ),
            ScopeCommand::OpenRenaming { renames, .. } => {
                (self.current.explicit_opens.len(), renames.len())
            }
            ScopeCommand::OpenScoped(names) => (0, names.len()),
            ScopeCommand::Universe(names) => (self.current.universes.len(), names.len()),
            ScopeCommand::Include(names) | ScopeCommand::Omit(names) => (0, names.len()),
            _ => (0, 0),
        };
        if old.saturating_add(new) > MAX_ITEMS {
            return Err(("scope items", MAX_ITEMS));
        }
        Ok(())
    }
    pub fn apply(&mut self, command: ScopeCommand) -> Result<(), String> {
        let namespace = matches!(command, ScopeCommand::Namespace(_));
        match command {
            ScopeCommand::AddDeclDoc(_) => {
                return Err("declaration documentation requires checked target ownership".into());
            }
            ScopeCommand::RecommendedSpelling(_) => {
                return Err(
                    "recommended_spelling requires checked global constant resolution".into(),
                );
            }
            ScopeCommand::InitQuot => {
                return Err("quotient initialization requires checked block admission".into());
            }
            ScopeCommand::Instance(_) => {
                return Err("instance attributes require an environment transition".into());
            }
            ScopeCommand::Export { .. } => {
                return Err("export requires an environment transition".into());
            }
            ScopeCommand::OpenExplicit { .. }
            | ScopeCommand::OpenRenaming { .. }
            | ScopeCommand::OpenHiding { .. } => {
                return Err("explicit opening requires an environment transition".into());
            }
            ScopeCommand::Reducibility(_) => {
                return Err("reducibility attributes require an environment transition".into());
            }
            ScopeCommand::Executable(_) => {
                return Err("executable attributes require an environment transition".into());
            }
            ScopeCommand::Symm(_) => {
                return Err("symmetry attributes require a checked environment transition".into());
            }
            ScopeCommand::Ext(_) => {
                return Err(
                    "extensionality attributes require a checked environment transition".into(),
                );
            }
            ScopeCommand::Grind(_) => {
                return Err("grind attributes require a checked environment transition".into());
            }
            ScopeCommand::CustomEliminator(_) => {
                return Err(
                    "custom eliminator attributes require a checked environment transition".into(),
                );
            }
            ScopeCommand::GrindPattern(_) => {
                return Err("grind patterns require a checked environment transition".into());
            }
            ScopeCommand::ConstructorElims(_) => {
                return Err("constructor eliminators require checked declaration admission".into());
            }
            ScopeCommand::OpenScoped(_) => {
                return Err("scoped opening requires an environment transition".into());
            }
            ScopeCommand::Variable(_) | ScopeCommand::OmitBinders(_) => {
                return Err("section binder commands require checked telescope elaboration".into());
            }
            ScopeCommand::Include(names) => self
                .current
                .variables
                .select(&names, true)
                .map_err(|e| e.to_string())?,
            ScopeCommand::Omit(names) => self
                .current
                .variables
                .select(&names, false)
                .map_err(|e| e.to_string())?,
            ScopeCommand::Simp(_) => {
                return Err("simp attributes require an environment transition".into());
            }
            ScopeCommand::OpenIn { .. } | ScopeCommand::In { .. } => {
                return Err("`… in` is expanded by the command loop, never applied".into());
            }
            ScopeCommand::Namespace(name) | ScopeCommand::Section(Some(name)) => {
                // Each structural component is its own scope at the Reference.
                // This permits `namespace A.B; end B; ...; end A`.
                let parts = components(&name).map_err(|e| e.to_string())?;
                if parts.is_empty() || parts.iter().any(|p| p == "_root_") {
                    return Err("invalid namespace or section label".into());
                }
                for part in parts {
                    self.stack.push(Frame {
                        label: Some(part.clone()),
                        saved: self.current.clone(),
                        public_instances: self.public_instances.clone(),
                        public_symm: self.public_symm.clone(),
                        public_ext: self.public_ext.clone(),
                        public_custom_eliminators: self.public_custom_eliminators.clone(),
                        public_named_simp: self.public_named_simp.clone(),
                        imported_macros: self.imported_macros.clone(),
                    });
                    if namespace {
                        self.current.namespace = Name::str(self.current.namespace.clone(), part);
                        self.namespaces.insert(self.current.namespace.clone());
                    }
                }
            }
            ScopeCommand::Section(None) => {
                self.stack.push(Frame {
                    label: None,
                    saved: self.current.clone(),
                    public_instances: self.public_instances.clone(),
                    public_symm: self.public_symm.clone(),
                    public_ext: self.public_ext.clone(),
                    public_custom_eliminators: self.public_custom_eliminators.clone(),
                    public_named_simp: self.public_named_simp.clone(),
                    imported_macros: self.imported_macros.clone(),
                });
            }
            ScopeCommand::SectionWithModifiers {
                name,
                public,
                expose,
                noncomputable,
                meta,
            } => {
                let labels = match name {
                    Some(name) => {
                        let parts = components(&name).map_err(|e| e.to_string())?;
                        if parts.is_empty() || parts.iter().any(|part| part == "_root_") {
                            return Err("invalid section label".into());
                        }
                        parts.into_iter().map(Some).collect::<Vec<_>>()
                    }
                    None => vec![None],
                };
                // The pin pushes each dotted component separately and inherits
                // the flags before entering the next one (`BuiltinCommand`).
                for label in labels {
                    self.stack.push(Frame {
                        label,
                        saved: self.current.clone(),
                        public_instances: self.public_instances.clone(),
                        public_symm: self.public_symm.clone(),
                        public_ext: self.public_ext.clone(),
                        public_custom_eliminators: self.public_custom_eliminators.clone(),
                        public_named_simp: self.public_named_simp.clone(),
                        imported_macros: self.imported_macros.clone(),
                    });
                    self.current.public_declarations |= public;
                    self.current.expose_definitions |= expose;
                    self.current.noncomputable_section |= noncomputable;
                    self.current.meta_declarations |= meta;
                }
            }
            ScopeCommand::End(label) => {
                let labels: Vec<_> = label
                    .as_ref()
                    .map(components)
                    .transpose()
                    .map_err(|e| e.to_string())?
                    .map_or_else(|| vec![None], |parts| parts.into_iter().map(Some).collect());
                if labels.len() > self.stack.len() || labels.is_empty() {
                    return Err(end_mismatch_message(&self.stack, label.as_ref(), &labels));
                }
                if !labels
                    .iter()
                    .rev()
                    .zip(self.stack.iter().rev())
                    .all(|(label, frame)| label == &frame.label)
                {
                    return Err(end_mismatch_message(&self.stack, label.as_ref(), &labels));
                }
                for _ in labels {
                    let mut frame = self.stack.pop().expect("validated end depth");
                    frame
                        .saved
                        .variables
                        .retain_capture_supply(&self.current.variables);
                    self.current = frame.saved;
                    self.public_instances = frame.public_instances;
                    self.public_symm = frame.public_symm;
                    self.public_ext = frame.public_ext;
                    self.public_custom_eliminators = frame.public_custom_eliminators;
                    self.public_named_simp = frame.public_named_simp;
                    self.imported_macros = frame.imported_macros;
                }
            }
            ScopeCommand::Open(names) => {
                let mut next = self.current.clone();
                for name in names {
                    for namespace in self.resolve_open_in(&next, &name)? {
                        Self::add_open(&mut next, namespace, &[])?;
                    }
                }
                self.current = next;
            }
            ScopeCommand::Universe(names) => {
                let mut seen: BTreeSet<_> = self.current.universes.iter().cloned().collect();
                for name in &names {
                    if !seen.insert(name.clone()) {
                        return Err(format!("duplicate universe `{}`", name.to_display_string()));
                    }
                }
                self.current.universes.extend(names);
            }
            ScopeCommand::SetOption { name, value } => {
                self.set_option(name, value)
                    .map_err(|refusal| refusal.to_string())?;
            }
            ScopeCommand::SetOptionIn { .. } => {
                return Err(
                    "`set_option … in` is expanded by the command loop, never applied".into(),
                );
            }
            // Only an executing presentation can judge a guard's messages; a check-only pass
            // refuses it rather than accept the command unjudged.
            ScopeCommand::GuardMsgs { .. } => {
                return Err("`#guard_msgs` needs the executing `lean` front door".into());
            }
            // `#exit` changes no scope; the partition has already dropped what follows it.
            ScopeCommand::Trivia | ScopeCommand::Exit => {}
        }
        Ok(())
    }
}

/// Character-level LCS diff matching Lean's `Hint` inline diff renderer:
/// deleted characters receive U+0335 (combining short stroke overlay) and
/// inserted characters receive U+0332 (combining low line).
fn format_inline_diff(old: &str, new: &str) -> String {
    let a: Vec<char> = old.chars().collect();
    let b: Vec<char> = new.chars().collect();
    let (m, n) = (a.len(), b.len());
    // Fall back to delete-then-insert on very long identifiers to stay O(1) memory.
    if m.saturating_mul(n) > 4096 {
        let mut out = String::new();
        for ch in a {
            out.push(ch);
            out.push('\u{0335}');
        }
        for ch in b {
            out.push(ch);
            out.push('\u{0332}');
        }
        return out;
    }
    let mut dp = vec![vec![0usize; n + 1]; m + 1];
    for i in (0..m).rev() {
        for j in (0..n).rev() {
            dp[i][j] = if a[i] == b[j] {
                dp[i + 1][j + 1] + 1
            } else {
                dp[i + 1][j].max(dp[i][j + 1])
            };
        }
    }
    let mut out = String::new();
    let (mut i, mut j) = (0, 0);
    while i < m && j < n {
        if a[i] == b[j] {
            out.push(a[i]);
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            out.push(a[i]);
            out.push('\u{0335}');
            i += 1;
        } else {
            out.push(b[j]);
            out.push('\u{0332}');
            j += 1;
        }
    }
    while i < m {
        out.push(a[i]);
        out.push('\u{0335}');
        i += 1;
    }
    while j < n {
        out.push(b[j]);
        out.push('\u{0332}');
        j += 1;
    }
    out
}

/// Format an `end` scope refusal in the pin's exact diagnostic and hint wording
/// (`Lean/Elab/BuiltinCommand.lean` `elabEnd`).
fn end_mismatch_message(
    stack: &[Frame],
    label: Option<&Name>,
    labels: &[Option<String>],
) -> String {
    let Some(innermost) = stack.last() else {
        return "Invalid `end`: There is no current scope to end\n\nNote: Scopes are introduced using `namespace` and `section`".to_owned();
    };
    let Some(found_name) = label else {
        if let Some(cur) = innermost.label.as_deref() {
            let diff = format_inline_diff("", &format!(" {cur}"));
            return format!(
                "Missing name after `end`: Expected the current scope name `{cur}`\n\nHint: To end the current scope `{cur}`, specify its name:\n  end{diff}"
            );
        }
        return "Invalid `end`: There is no current scope to end\n\nNote: Scopes are introduced using `namespace` and `section`".to_owned();
    };
    let found = found_name.to_display_string();
    let Some(cur) = innermost.label.as_deref() else {
        let diff = format_inline_diff(&format!(" {found}"), "");
        return format!(
            "Unexpected name `{found}` after `end`: The current section is unnamed\n\nHint: Delete the name `{found}` to end the current unnamed scope; outer named scopes can then be closed using additional `end` command(s):\n  end{diff}"
        );
    };
    if labels.len() > stack.len() {
        let diff = format_inline_diff(&found, cur);
        return format!(
            "Invalid name after `end`: `{found}` contains too many components\n\nHint: Use current scope name `{cur}`:\n  end {diff}"
        );
    }
    let slice = &stack[stack.len() - labels.len()..];
    let expected = if slice.iter().all(|frame| frame.label.is_some()) {
        slice
            .iter()
            .filter_map(|frame| frame.label.as_deref())
            .collect::<Vec<_>>()
            .join(".")
    } else {
        cur.to_owned()
    };
    if labels.len() == 1 {
        let diff = format_inline_diff(&found, cur);
        format!(
            "Invalid name after `end`: Expected `{expected}`, but found `{found}`\n\nHint: Use current scope name `{cur}`:\n  end {diff}"
        )
    } else {
        format!("Invalid name after `end`: Expected `{expected}`, but found `{found}`")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(name: &str) -> Name {
        Name::from_components(name.split('.'))
    }

    fn scopes(namespaces: &[&str]) -> Scopes {
        Scopes {
            namespaces: namespaces.iter().map(|name| n(name)).collect(),
            ..Scopes::default()
        }
    }

    fn open(scopes: &mut Scopes, names: &[&str]) {
        scopes
            .transition(
                ScopeCommand::Open(names.iter().map(|name| n(name)).collect()),
                &Environment::new(),
            )
            .unwrap_or_else(|error| panic!("{}", error.message()));
    }

    /// Whoever reads a theorem ahead of the loop takes its scope from the syntax that he has.
    #[test]
    fn a_declaration_that_was_read_has_the_scope_of_its_source() {
        let mut scopes = scopes(&["N"]);
        scopes.current.private_module = Some(n("Main"));
        // Importers know of another opened namespace than the file itself.
        let env = Environment::new();
        scopes.public_instances.activate(&env, &n("N")).unwrap();
        let mut exported = 0;
        for public_section in [false, true] {
            scopes.current.public_declarations = public_section;
            for source in [
                "theorem t : True := trivial",
                "public theorem t : True := trivial",
                "private theorem t : True := trivial",
                "@[expose] public def d := 1",
                "/-- Text -/ protected theorem N.t : True := trivial",
            ] {
                let read = fln_parse::parse_source_command(source.as_bytes()).unwrap();
                let scope = scopes.declaration_scope(read.syntax()).unwrap();
                assert!(
                    scope == scopes.command_scope(source.as_bytes()).unwrap(),
                    "{source}"
                );
                let sees = if scope.exports_declaration() {
                    exported += 1;
                    &scopes.public_instances
                } else {
                    &scopes.current.instance_scopes
                };
                assert_eq!(&scope.instance_scopes, sees, "{source}");
            }
        }
        assert_eq!(exported, 6);
        assert_ne!(scopes.public_instances, scopes.current.instance_scopes);
    }

    #[test]
    fn imported_namespace_lookup_is_lazy_and_local_observations_do_not_leak() {
        let env = Environment::new()
            .add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: n("Imported.Inner.value"),
                        level_params: Vec::new(),
                        type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap();
        let mut scopes = Scopes::new(&Engine::from_environment(env), &KVMap::new());
        let sibling = scopes.clone();
        let initial = sibling.initial.as_ref().unwrap();
        scopes.observe_syntax(&n("Local.term"));
        open(&mut scopes, &["Local"]);
        assert!(initial.names.get().is_none());
        open(&mut scopes, &["Imported", "Inner"]);
        assert_eq!(
            scopes.current.opened,
            [n("Local"), n("Imported"), n("Imported.Inner")]
        );
        assert_eq!(
            initial.names.get().unwrap(),
            &BTreeSet::from([n("Imported"), n("Imported.Inner")])
        );
        assert!(sibling.has_namespace(&n("Imported.Inner")));
        assert!(!sibling.has_namespace(&n("Local")));
        assert!(!sibling.has_namespace(&n("Imported.Inner.value")));
    }

    #[test]
    fn dependent_namespace_names_resolve_left_to_right() {
        let mut scopes = scopes(&["Library", "Library.Parser", "Library.Parser.Term"]);
        open(&mut scopes, &["Library", "Parser", "Term"]);
        assert_eq!(
            scopes.current.opened,
            vec![n("Library"), n("Library.Parser"), n("Library.Parser.Term")]
        );
        assert_eq!(
            scopes
                .current
                .resolve(&n("value"), |name| name == &n("Library.Parser.Term.value")),
            Ok(Some(n("Library.Parser.Term.value")))
        );
    }

    #[test]
    fn namespace_open_pools_all_matching_namespaces() {
        let mut scopes = scopes(&["A", "B", "A.N", "B.N", "N"]);
        open(&mut scopes, &["A", "B", "N"]);
        assert_eq!(
            scopes.current.opened,
            vec![n("A"), n("B"), n("N"), n("B.N"), n("A.N")]
        );
    }

    #[test]
    fn an_enclosing_namespace_does_not_discard_opened_candidates() {
        let mut scopes = scopes(&["Outer.N", "N", "A", "A.N"]);
        scopes.current.namespace = n("Outer");
        open(&mut scopes, &["A", "N"]);
        assert_eq!(scopes.current.opened, vec![n("A"), n("Outer.N"), n("A.N")]);
    }

    #[test]
    fn failed_late_name_does_not_publish_earlier_opens() {
        let mut scopes = scopes(&["A", "A.B"]);
        let before = scopes.current.clone();
        let result = scopes.transition(
            ScopeCommand::Open(vec![n("A"), n("B"), n("Missing")]),
            &Environment::new(),
        );
        assert!(result.is_err());
        assert_eq!(scopes.current, before);
        assert!(
            scopes
                .apply(ScopeCommand::Open(vec![n("A"), n("Missing")]))
                .is_err()
        );
        assert_eq!(scopes.current, before);
    }

    #[test]
    fn invalid_hidden_member_does_not_publish_open_or_scoped_activation() {
        let mut scopes = scopes(&["Library"]);
        let env = Environment::new()
            .add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: n("Library.value"),
                        level_params: Vec::new(),
                        type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap();
        let before = scopes.current.clone();
        assert!(
            scopes
                .transition(
                    ScopeCommand::OpenHiding {
                        namespace: n("Library"),
                        names: vec![n("value"), n("missing")],
                    },
                    &env,
                )
                .is_err()
        );
        assert_eq!(scopes.current, before);
        scopes
            .transition(
                ScopeCommand::OpenHiding {
                    namespace: n("Library"),
                    names: vec![n("value")],
                },
                &env,
            )
            .unwrap_or_else(|error| panic!("{}", error.message()));
        assert_eq!(
            scopes
                .current
                .resolve(&n("value"), |name| env.contains(name)),
            Ok(None)
        );
        open(&mut scopes, &["Library"]);
        assert_eq!(
            scopes
                .current
                .resolve(&n("value"), |name| env.contains(name)),
            Ok(Some(n("Library.value")))
        );
    }

    #[test]
    fn scoped_open_does_not_make_names_available_to_later_items() {
        let mut scopes = scopes(&["A", "A.B"]);
        let before = scopes.current.clone();
        assert!(
            scopes
                .transition(
                    ScopeCommand::OpenScoped(vec![n("A"), n("B")]),
                    &Environment::new(),
                )
                .is_err()
        );
        assert_eq!(scopes.current, before);
    }

    #[test]
    fn root_qualification_and_escaped_components_remain_structural() {
        let escaped = Name::from_components(["A.B"]);
        let mut scopes = scopes(&["Root", "Outer.Root"]);
        scopes.current.namespace = n("Outer");
        scopes.namespaces.insert(escaped.clone());
        open(&mut scopes, &["_root_.Root"]);
        scopes
            .apply(ScopeCommand::Open(vec![escaped.clone()]))
            .unwrap();
        assert_eq!(scopes.current.opened, vec![n("Root"), escaped]);
    }

    #[test]
    fn ending_a_section_restores_all_open_effects() {
        let mut scopes = scopes(&["A", "A.B"]);
        let before = scopes.current.clone();
        scopes.apply(ScopeCommand::Section(None)).unwrap();
        open(&mut scopes, &["A", "B"]);
        scopes.apply(ScopeCommand::End(None)).unwrap();
        assert_eq!(scopes.current, before);
    }

    #[test]
    fn public_exposure_defaults_follow_each_dotted_section_frame() {
        let mut scopes = Scopes::default();
        scopes.current.private_module = Some(n("Main"));
        let original = scopes.current.clone();
        scopes
            .apply(ScopeCommand::SectionWithModifiers {
                name: Some(n("Outer.Inner")),
                public: true,
                expose: true,
                noncomputable: false,
                meta: false,
            })
            .unwrap();
        assert!(scopes.current.public_declarations);
        assert!(scopes.current.expose_definitions);
        assert!(scopes.current.namespace.is_anonymous());
        let private = scopes
            .current
            .for_command_source(b"private def identity (a : Type) (x : a) : a := x")
            .unwrap();
        assert!(!private.public_declarations);
        assert!(scopes.current.public_declarations);
        scopes.apply(ScopeCommand::End(Some(n("Inner")))).unwrap();
        assert!(scopes.current.public_declarations);
        assert!(scopes.current.expose_definitions);
        scopes.apply(ScopeCommand::Namespace(n("Local"))).unwrap();
        assert!(scopes.current.public_declarations);
        scopes.apply(ScopeCommand::End(Some(n("Local")))).unwrap();
        scopes.apply(ScopeCommand::End(Some(n("Outer")))).unwrap();
        assert_eq!(scopes.current, original);
    }

    #[test]
    fn nested_exposure_section_inherits_public_visibility_then_restores_it() {
        let mut scopes = Scopes::default();
        let original = scopes.current.clone();
        scopes
            .apply(ScopeCommand::SectionWithModifiers {
                name: None,
                public: true,
                expose: false,
                noncomputable: false,
                meta: false,
            })
            .unwrap();
        let public = scopes.current.clone();
        scopes
            .apply(ScopeCommand::SectionWithModifiers {
                name: None,
                public: false,
                expose: true,
                noncomputable: false,
                meta: false,
            })
            .unwrap();
        assert!(scopes.current.public_declarations);
        assert!(scopes.current.expose_definitions);
        scopes.apply(ScopeCommand::End(None)).unwrap();
        assert_eq!(scopes.current, public);
        scopes.apply(ScopeCommand::End(None)).unwrap();
        assert_eq!(scopes.current, original);
    }

    #[test]
    fn modified_sections_charge_the_same_depth_bound_as_plain_sections() {
        let mut scopes = Scopes::default();
        for _ in 0..255 {
            scopes.apply(ScopeCommand::Section(None)).unwrap();
        }
        let command = ScopeCommand::SectionWithModifiers {
            name: Some(n("A.B")),
            public: true,
            expose: true,
            noncomputable: false,
            meta: false,
        };
        assert_eq!(scopes.check_limits(&command), Err(("scope depth", 256)));
        assert!(!scopes.current.public_declarations);
        assert!(!scopes.current.expose_definitions);
    }

    #[test]
    fn expanded_namespace_state_is_bounded_atomically() {
        let mut scopes = Scopes::default();
        scopes.current.opened = (0..4096)
            .map(|index| Name::str(Name::anonymous(), format!("N{index}")))
            .collect();
        scopes.namespaces.insert(n("New"));
        let before = scopes.current.clone();
        assert!(scopes.apply(ScopeCommand::Open(vec![n("New")])).is_err());
        assert_eq!(scopes.current, before);
    }
}
