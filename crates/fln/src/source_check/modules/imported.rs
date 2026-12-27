//! Import the supported source-language metadata from the very artifacts whose
//! declarations passed the ordinary council. No Reference initializer executes.
//!
//! Checking order and extension replay order are distinct: equal-priority
//! instances must follow the roots' declared import order, not a sorted file
//! inventory. Companion journals are cumulative; only the final private part is
//! replayed. Unknown extensions are reported, not treated as understood.
use crate::*;
use fln_admission::reuse::{AdmittedImport, ImportCouncilError, ImportCouncilLimits, ImportHost};
use fln_elab::instances::{self, InstanceRegistryError};
use fln_olean::region::{OleanView, OpaqueExtensionBlock, SelectedExtensionBlock};
use fln_olean::source_extensions::{self as metadata, DecodeLimits};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;
#[path = "imported/computed_fields.rs"]
mod computed_fields;
#[path = "imported/congr.rs"]
mod congr;
#[path = "imported/csimp.rs"]
mod csimp;
#[path = "imported/custom_eliminators.rs"]
mod custom_eliminators;
#[path = "imported/ext.rs"]
mod ext;
#[path = "imported/grind.rs"]
mod grind;
#[path = "imported/implemented_by.rs"]
mod implemented_by;
#[path = "imported/meta.rs"]
mod meta;
#[path = "imported/reducibility.rs"]
mod reducibility;
mod simp;
#[path = "imported/structures.rs"]
mod structures;
#[path = "imported/symm.rs"]
mod symm;

/// The reflexivity tags that a module carries. An earlier module may carry some of them too, and
/// then they count for that one: these are what the module says by itself.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct ModuleTags {
    pub(super) strict: Vec<Name>,
    pub(super) backward: Vec<Name>,
}

#[derive(Default)]
struct ReflexivityTags {
    names: BTreeSet<Name>,
    declarations: Vec<Name>,
}

impl ReflexivityTags {
    /// How many of the tags in `entries` no earlier module had, and all of them.
    fn capture(
        &mut self,
        module: &Name,
        extension: &Name,
        entries: Vec<Vec<u8>>,
        decoder: &mut metadata::Decoder,
        payloads: &mut BTreeMap<Vec<u8>, Name>,
    ) -> Result<(usize, Vec<Name>)> {
        let before = self.declarations.len();
        let mut local = BTreeSet::new();
        let mut carried = Vec::with_capacity(entries.len());
        for payload in entries {
            let declaration = if let Some(declaration) = payloads.get(&payload) {
                declaration.clone()
            } else {
                let mut block = OpaqueExtensionBlock {
                    name: extension.clone(),
                    entries: vec![payload],
                };
                let decoded = decoder
                    .decode(std::slice::from_ref(&block))
                    .map_err(SourceOleanImportError::Decode)?;
                let mut names = decoded.defeq.into_iter().chain(decoded.backward_defeq);
                let declaration = names.next().ok_or(SourceOleanImportError::Internal(
                    "a reflexivity entry did not decode to a name",
                ))?;
                if names.next().is_some() {
                    return Err(SourceOleanImportError::Internal(
                        "a reflexivity entry decoded to several names",
                    ));
                }
                let payload = block.entries.pop().ok_or(SourceOleanImportError::Internal(
                    "a decoded reflexivity payload disappeared",
                ))?;
                payloads.insert(payload, declaration.clone());
                declaration
            };
            if !local.insert(declaration.clone()) {
                return Err(SourceOleanImportError::Metadata {
                    module: module.clone(),
                    declaration,
                    reason: "duplicate reflexivity tag in one module",
                });
            }
            if self.names.insert(declaration.clone()) {
                self.declarations.push(declaration.clone());
            }
            carried.push(declaration);
        }
        Ok((self.declarations.len() - before, carried))
    }
}

#[derive(Debug, Clone, Copy)]
pub struct SourceOleanImportLimits {
    pub check: OleanCheckLimits,
    /// Aggregate selected metadata bytes, objects, entries and indices.
    pub metadata: DecodeLimits,
    /// Object traversal bound for each module's extension capture.
    pub capture: OleanWalkBudget,
    /// Aggregate captured byte charge, including uninterpreted extensions whose
    /// payload bytes are validated and measured without being retained.
    pub max_capture_bytes: usize,
    pub max_roots: usize,
    /// How many closure modules the council checks at once. The import is the
    /// same at every count ([`Engine::check_olean_modules_scheduled`]); only its
    /// wall time depends on it.
    pub jobs: OleanFrontierJobs,
    /// How many threads run the import's work that is not a council: decoding
    /// the primary parts, decoding and measuring the closure when a `reuse-verified`
    /// record is re-proved, and capturing each module's extension payloads. Each piece
    /// reads only bytes the caller supplied, and the import is the same at every
    /// count, so a caller may allow more here than council workers.
    pub read_jobs: OleanFrontierJobs,
}
impl SourceOleanImportLimits {
    /// Capture may use four times the bytes the caller allows the artifacts
    /// themselves, never fewer than 64 MiB. An artifact stores a shared object
    /// once and capture charges it wherever it is reached, in the closure's
    /// private view and again in its exported one: the pinned `Lean` closure
    /// (1,603 MiB of `.olean` parts) charges 4,361 MiB. The charge is not a
    /// memory requirement, since only selected payloads are kept.
    /// Modules are checked one at a time on the calling thread unless the
    /// caller sets `jobs`.
    pub fn new(check: OleanCheckLimits) -> Self {
        Self {
            check,
            // A closure's private view and its exported view share one metadata
            // budget. Both views at the pin, measured with every ceiling lifted:
            //
            //   root (modules)  entries  objects  payload  walk nodes  walk bytes
            //   Init   (668)    284,779    2.52M    91 MB   1,503,280      7.5 MB
            //   Std   (1167)    540,917    5.18M   188 MB   2,985,594     15.3 MB
            //   Lean  (2419)    979,627   10.22M   373 MB   6,140,608     32.6 MB
            //
            // Each ceiling below holds at least twice Lean's requirement. So does
            // the default 1 << 20 for Lean's 485,011 keys, and the 1 << 17 kept
            // here for its 63,327 index cells. They stay finite and separate because
            // decoded rows can occupy more memory than their payload.
            metadata: DecodeLimits {
                max_bytes: 1 << 30,
                max_objects: 1 << 25,
                max_entries: 1 << 21,
                // Preserve the separately bounded allowance for simp index cells.
                max_indices: 1 << 17,
                max_walk_nodes: 1 << 24,
                max_walk_bytes: 1 << 26,
                ..DecodeLimits::default()
            },
            capture: OleanWalkBudget::default(),
            max_capture_bytes: check
                .max_total_bytes
                .saturating_mul(4)
                .max(64 * 1024 * 1024),
            max_roots: 256,
            jobs: OleanFrontierJobs::SERIAL,
            read_jobs: OleanFrontierJobs::SERIAL,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMetadataReport {
    pub module: Name,
    pub classes: usize,
    pub instances: usize,
    pub defaults: usize,
    pub scoped_instances: usize,
    /// `export` aliases (the pin's `aliasExtension`), activated for name resolution.
    pub aliases: usize,
    /// Explicit namespace registrations, independent of aliases.
    pub namespaces: usize,
    /// `protected` declarations (the pin's `protectedExt`), activated so that an
    /// atomic identifier does not resolve to one.
    pub protected: usize,
    /// Internal auxiliary-recursion tags (the pin's `auxRecExt`), activated
    /// only for this module's own admitted definitions.
    pub aux_recursors: usize,
    /// Original declaration kinds behind exported `Axiom` headers (`Lean.privateConstKindsExt`).
    pub original_const_kinds: usize,
    /// Expected-type elimination tags, separate from auxiliary recursion.
    pub elab_as_elim: usize,
    /// Constructor-specific and sparse cases-on helpers under the pin's private tag.
    pub sparse_cases_on: usize,
    /// Compilation restrictions owned by this module, including partial companions.
    pub noncomputable: usize,
    /// Persistent `[unbox]` tags on this module's nonrecursive inductive types.
    pub unbox: usize,
    /// Owned declarations inhibiting closed-call extraction and CSE.
    pub never_extract: usize,
    /// Owned coercion expansion tags, independent of coercion printer metadata.
    pub coe_decls: usize,
    /// Owned extern declarations with a tagged result ABI contract.
    pub tagged_returns: usize,
    /// Explicit compile-time-only marks from the exact owning module's metaExt.
    /// The broader compiled declMeta closure does not impose this restriction.
    pub meta: usize,
    /// Owned logical definitions tagged as computed fields.
    pub computed_fields: usize,
    /// Owned exposed definitions carrying the pin's `[match_pattern]` tag.
    pub match_patterns: usize,
    /// Ordered symmetry registrations, including dormant scoped rows.
    pub symms: usize,
    /// Ordered extensionality registrations, including dormant scoped rows.
    pub exts: usize,
    /// Ordered `simp` congruence registrations, including dormant scoped rows.
    pub congrs: usize,
    /// Ordered custom `cases`/`induction` eliminator registrations, including dormant scoped rows.
    pub custom_eliminators: usize,
    /// Physical rows in the pin's grind extension, in module journal order.
    pub grind_entries: usize,
    /// Global explicit multipattern registrations activated natively.
    pub grind_patterns: usize,
    /// Other grind entries retained as unsupported, without activating them.
    pub deferred_grind: usize,
    /// `@[defeq]` tags (the pin's `Lean.defeqAttr`), which select `dsimp`'s rfl lemmas.
    pub defeq: usize,
    /// Backward-definitional tags, retained independently so an imported
    /// semireducible equation lemma never becomes a strict `dsimp` rule.
    pub backward_defeq: usize,
    /// Original structure fields and direct-parent metadata, validated against
    /// this module's checked constructor and projection interfaces.
    pub structures: usize,
    /// Reducibility statuses (the pin's `reducibilityCore`), activated for the
    /// `instances` transparency instance selection runs at.
    pub reducibility: usize,
    /// Ordered global overrides from the pin's `reducibilityExtra` map.
    pub reducibility_extra: usize,
    /// Explicit native-call intentions (the pin's `Lean.externAttr`), retained
    /// only for this module's own admitted declarations.
    pub externs: usize,
    /// Compatible executable replacements, bound to this module's own checked
    /// declarations and to targets in its actual import closure.
    pub implemented_by: usize,
    /// Compiler simplification theorems (`Lean.Compiler.CSimp.ext`), validated against
    /// this module's checked import closure.
    pub csimps: usize,
    /// Inlining attributes (the pin's `inlineAttrs`). Only the `macro_inline` ones,
    /// which change what code computes, are recorded, for this module's own definitions.
    pub inline: usize,
    /// Ordered initialization entries retained for executable-body classification.
    /// No initialization action is executed by importing metadata.
    pub regular_initializers: usize,
    pub builtin_initializers: usize,
    /// Decoded default simp entries, including explicitly deferred forms.
    pub simps: usize,
    /// Supported global forward post-phase entries replayed natively.
    pub activated_simps: usize,
    /// The pin's delaborator tags on this module's own declarations
    /// (`pp_using_anonymous_constructor`, `pp_nodot`), and its `app_unexpander`
    /// registrations, which the printer reads.
    pub pp_anonymous_constructor: usize,
    pub pp_nodot: usize,
    pub app_unexpanders: usize,
    /// Global coercion notation registrations, including updates to dependencies.
    pub coercions: usize,
    /// `@[deprecated]` entries on this module's own declarations (the pin's `deprecatedAttr`),
    /// which name resolution reports from.
    pub deprecations: usize,
    /// Ordered linter metadata, independent of parser activation.
    pub syntax_deprecations: usize,
    /// Number of definition-time equation option maps supplied by this module.
    pub equation_options: usize,
    /// Number of matcher structure rows (`Lean.Meta.Match.Extension.extension`) supplied by this module.
    pub matcher_infos: usize,
    /// Unsupported scope, phase or proof forms; also named in `uninterpreted`.
    pub deferred_simps: usize,
    /// Validated named method-specification entries, retaining dormant scopes.
    pub method_specs_simps: usize,
    pub norm_cast_up_simps: usize,
    pub norm_cast_down_simps: usize,
    pub norm_cast_squash_simps: usize,
    pub push_cast_simps: usize,
    pub bitvec_to_nat_simps: usize,
    pub bool_to_prop_simps: usize,
    pub uninterpreted: Vec<Name>,
}

#[derive(Debug)]
pub struct SourceOleanImport {
    pub(super) contexts: super::contexts::ImportContexts,
    /// Macro registrations and tactic fallback policies from the same final
    /// journals used by admission, in import replay order. Keep these private:
    /// callers need not pair artifact payloads with public checking records.
    pub(super) macro_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    /// Parser rows and their attribute-builder companions from those same
    /// complete journals. They remain inert on ordinary source paths. The
    /// imported-macro adapter installs only modules explicitly enabled by
    /// `enable_imported_syntax`; it never executes an attribute builder.
    pub(super) parser_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    /// Whole journals selected by the caller, never a filtered set of rows.
    /// Empty by default so native syntax and imported macros remain usable when
    /// an unrelated imported library contains an unsupported parser closure.
    pub(super) parser_selection: BTreeSet<Name>,
    /// The metadata-enabled successor. Both checker projections and import
    /// identities are retained; metadata itself grants no declaration authority.
    pub engine: Engine,
    /// Unmodified declaration-checking records and their original roots.
    pub checked: CheckedOleanSet,
    /// Root after native metadata replay, distinct from the checking-only root.
    pub result_logical_root: LogicalRoot,
    /// Actual dependency-first metadata replay order.
    pub modules: Vec<SourceMetadataReport>,
    /// Per-module owned constant names retained lazily on sealed `fln.baseimg/1`
    /// snapshots so imported-macro owner classification needs no `DecodedOlean`.
    pub(super) base_image_module_owners: super::base_image_cache::LazyBaseImageOwners,
    /// What every module says of reflexivity, unless this import came from an image.
    pub(super) reflexivity: BTreeMap<Name, ModuleTags>,
}

impl SourceOleanImport {
    /// Construct a `SourceOleanImport` backed by a cryptographically verified
    /// `fln.baseimg/1` mmap snapshot (bead `fln-rc1218-bridge-program-gtxv.13`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_base_image_snapshot(
        contexts: super::contexts::ImportContexts,
        engine: Engine,
        checked: CheckedOleanSet,
        result_logical_root: LogicalRoot,
        modules: Vec<SourceMetadataReport>,
        macro_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
        parser_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
        base_image_module_owners: super::base_image_cache::LazyBaseImageOwners,
    ) -> Self {
        Self {
            contexts,
            macro_journals,
            parser_journals,
            parser_selection: BTreeSet::new(),
            engine,
            checked,
            result_logical_root,
            modules,
            base_image_module_owners,
            reflexivity: BTreeMap::new(),
        }
    }

    /// Borrow the checked constant names owned by imported `module` (works on
    /// both full checked sets and sealed `fln.baseimg/1` snapshots).
    pub fn owned_constant_names(&self, module: &Name) -> Option<BTreeSet<&Name>> {
        if let Some(checked) = self.checked.modules.iter().find(|m| &m.name == module) {
            return Some(
                checked
                    .decoded
                    .constants
                    .iter()
                    .map(ConstantInfo::name)
                    .collect(),
            );
        }
        self.base_image_module_owners
            .get(module)
            .map(|names| names.iter().collect())
    }

    /// Number of imported modules (handles both full checked sets and sealed
    /// `fln.baseimg/1` snapshots without allocating `DecodedOlean` buffers).
    pub fn imported_module_count(&self) -> usize {
        if !self.checked.modules.is_empty() {
            self.checked.modules.len()
        } else {
            self.modules.len()
        }
    }

    /// Number of imported declarations (handles both full checked sets and
    /// sealed `fln.baseimg/1` snapshots).
    pub fn imported_declaration_count(&self) -> usize {
        if !self.checked.modules.is_empty() {
            self.checked
                .modules
                .iter()
                .map(|module| module.declarations.len())
                .sum()
        } else if !self.base_image_module_owners.is_empty() {
            // A proof checked in multiple modules occupies just one environment
            // entry. The image retains one owner row per checked declaration.
            self.base_image_module_owners.total_decls()
        } else {
            self.engine.environment().len()
        }
    }

    /// Enable the complete parser journals and checked data aliases of named
    /// admitted artifact modules.
    ///
    /// Every selected row is decoded, reconstructed from checked declarations
    /// and validated against the native grammar, including inactive scoped
    /// rows. Unsupported rows are never omitted from a selected journal.
    /// Unselected modules retain their checked declarations and import edges,
    /// so description helpers can still come from their exact dependencies.
    ///
    /// The selection starts empty and affects only imported-macro source
    /// operations. Passing an empty slice clears it. Replacement is atomic:
    /// failure leaves the previous selection usable. The complete selection
    /// must fit the native disjoint-head grammar, even for modules not used
    /// together by a particular file. Each source module subsequently receives
    /// only the selected journals in its own checked import closure.
    pub fn enable_imported_syntax(
        &mut self,
        modules: &[Name],
        limits: crate::imported_parsers::ParserRegistryLimits,
    ) -> std::result::Result<(), crate::imported_parsers::ParserRegistrationError> {
        use crate::imported_parsers::ParserRegistrationError;
        if modules.len() > limits.max_modules {
            return Err(ParserRegistrationError::Limit("selected syntax modules"));
        }
        let mut selected = BTreeSet::new();
        for module in modules {
            if !selected.insert(module.clone()) {
                return Err(ParserRegistrationError::DuplicateModule(module.clone()));
            }
            if !self.parser_journals.iter().any(|(name, _)| name == module) {
                return Err(ParserRegistrationError::Owner {
                    module: module.clone(),
                    declaration: Name::anonymous(),
                    reason: "selected parser module is not in the admitted artifact closure",
                });
            }
        }
        if !selected.is_empty() {
            let prepared = self.prepare_parser_modules(Some(&selected), limits)?;
            let order: Vec<_> = self
                .parser_journals
                .iter()
                .map(|(name, _)| name.clone())
                .collect();
            let projection = prepared.project_source_imports(&order, &self.contexts.complete)?;
            let mut grammar =
                fln_parse::extensions::FileGrammar::new(false, &[], Some(Name::anonymous()))
                    .expect("invariant: the grammar census describes Init")
                    .own_syntax_only();
            grammar.retain_imported_expansions(|module| {
                self.contexts.complete.imported_modules().contains(module)
            });
            let aliases = fln_parse::extensions::NativeSyntaxModule {
                declarations: projection
                    .aliases()
                    .values()
                    .map(|alias| std::sync::Arc::clone(alias.declaration()))
                    .collect(),
                ..Default::default()
            };
            grammar
                .import_artifact(projection.syntax())
                .and_then(|()| grammar.import_native(&aliases))
                .map_err(|reason| {
                    if reason.ends_with("past the budget") {
                        ParserRegistrationError::Limit("artifact parser descriptions")
                    } else {
                        ParserRegistrationError::Description {
                            module: Name::anonymous(),
                            declaration: Name::anonymous(),
                            reason,
                        }
                    }
                })?;
        }
        self.parser_selection = selected;
        Ok(())
    }

    /// Reconstruct all retained parser journals from exact admitted owners.
    /// This reads closed data descriptions and never executes parser closures.
    /// Grammar capability checking occurs atomically when the projected product
    /// is installed in a source file's native grammar. This inspection API does
    /// not activate syntax; use `enable_imported_syntax` to select whole modules
    /// for the imported-macro source operations.
    pub fn prepare_imported_parsers(
        &self,
        limits: crate::imported_parsers::ParserRegistryLimits,
    ) -> std::result::Result<
        crate::imported_parsers::RegisteredParsers,
        crate::imported_parsers::ParserRegistrationError,
    > {
        self.prepare_parser_modules(None, limits)
    }

    pub(super) fn prepare_selected_imported_parsers(
        &self,
        limits: crate::imported_parsers::ParserRegistryLimits,
    ) -> std::result::Result<
        crate::imported_parsers::RegisteredParsers,
        crate::imported_parsers::ParserRegistrationError,
    > {
        self.prepare_parser_modules(Some(&self.parser_selection), limits)
    }

    fn prepare_parser_modules(
        &self,
        selected: Option<&BTreeSet<Name>>,
        limits: crate::imported_parsers::ParserRegistryLimits,
    ) -> std::result::Result<
        crate::imported_parsers::RegisteredParsers,
        crate::imported_parsers::ParserRegistrationError,
    > {
        use crate::imported_parsers::{
            ParserRegistrationError, ParserRegistrationModule, RegisteredParsers,
        };
        if self.parser_journals.len() > limits.max_modules
            || self.checked.modules.len() > limits.max_modules
        {
            return Err(ParserRegistrationError::Limit("modules"));
        }
        // Bound caller-editable report sizes before comparing declarations or
        // allocating an owner map. Private provenance is validated below.
        let mut declarations = 0usize;
        for module in &self.checked.modules {
            declarations = declarations
                .checked_add(module.decoded.constants.len())
                .filter(|count| *count <= limits.max_declarations)
                .ok_or(ParserRegistrationError::Limit("owner declarations"))?;
        }
        let mut checked = BTreeMap::new();
        for module in &self.checked.modules {
            if !self.contexts.retains_checked_module(module) {
                return Err(ParserRegistrationError::Owner {
                    module: module.name.clone(),
                    declaration: Name::anonymous(),
                    reason: "public checking report differs from retained parser ownership",
                });
            }
            if checked.insert(&module.name, module).is_some() {
                return Err(ParserRegistrationError::DuplicateModule(
                    module.name.clone(),
                ));
            }
        }
        let modules =
            self.parser_journals
                .iter()
                .map(|(name, extensions)| {
                    let checked = checked.get(name).copied().ok_or_else(|| {
                        ParserRegistrationError::Owner {
                            module: name.clone(),
                            declaration: Name::anonymous(),
                            reason: "captured parser journal lost its checked module",
                        }
                    })?;
                    Ok(ParserRegistrationModule {
                        checked,
                        extensions: if selected.is_none_or(|selected| selected.contains(name)) {
                            extensions
                        } else {
                            &[]
                        },
                    })
                })
                .collect::<std::result::Result<Vec<_>, ParserRegistrationError>>()?;
        let Some(selected) = selected.filter(|selected| !selected.is_empty()) else {
            return RegisteredParsers::prepare(
                &modules,
                self.contexts.complete.environment(),
                limits,
            );
        };
        let meta = super::imported_meta_annotations(
            self.contexts.complete.environment(),
            limits.max_steps,
            limits.max_bytes,
        )
        .map_err(|error| match error {
            EngineExecutionError::SourceScopeLimit { resource, .. } => {
                ParserRegistrationError::Limit(resource)
            }
            _ => ParserRegistrationError::Owner {
                module: Name::anonymous(),
                declaration: Name::anonymous(),
                reason: "selected parser aliases require valid imported meta annotations",
            },
        })?;
        RegisteredParsers::prepare_source(
            &modules,
            &self.contexts.complete,
            limits,
            selected,
            &meta,
            Some(&self.macro_journals),
        )
    }

    /// Compile this import closure's complete macro table from its captured
    /// journals and checked owners. The caller supplies companion IR and the
    /// verified census partition; no artifacts are reopened or decoded again.
    /// Every registered macro, including inactive scoped entries, must compile
    /// successfully. Unsupported entries are errors, never silently omitted.
    ///
    /// Preparation does not activate macros on ordinary source entry points.
    /// Use the resulting registry with the imported-macro source operations;
    /// scoped registrations still require explicit namespace activation.
    pub fn prepare_imported_macros(
        &self,
        code: &[fln_olean::ir::IrModule],
        partition: &crate::imported_ir::VerifiedPartition,
        user_declarations: &BTreeSet<Name>,
        limits: crate::imported_macros::registrations::MacroRegistryLimits,
    ) -> std::result::Result<
        crate::imported_macros::registrations::RegisteredMacros,
        crate::imported_macros::registrations::MacroRegistrationError,
    > {
        let modules = self.macro_registration_modules(limits)?;
        crate::imported_macros::registrations::RegisteredMacros::prepare(
            &modules,
            self.contexts.complete.environment(),
            code,
            partition,
            user_declarations,
            limits,
        )
    }

    /// Retain this receipt's complete checked macro table while compiling only
    /// invoked candidates. All journals and owners, including inactive scoped
    /// registrations, are validated before the registry is returned.
    pub fn prepare_imported_macros_deferred(
        &self,
        inputs: crate::imported_macros::registrations::MacroCompilationInputs,
        limits: crate::imported_macros::registrations::MacroRegistryLimits,
    ) -> std::result::Result<
        crate::imported_macros::registrations::RegisteredMacros,
        crate::imported_macros::registrations::MacroRegistrationError,
    > {
        let modules = self.macro_registration_modules(limits)?;
        crate::imported_macros::registrations::RegisteredMacros::prepare_deferred(
            &modules,
            self.contexts.complete.environment(),
            inputs,
            limits,
        )
    }

    fn macro_registration_modules(
        &self,
        limits: crate::imported_macros::registrations::MacroRegistryLimits,
    ) -> std::result::Result<
        Vec<crate::imported_macros::registrations::MacroRegistrationModule<'_>>,
        crate::imported_macros::registrations::MacroRegistrationError,
    > {
        use crate::imported_macros::registrations::{
            MacroRegistrationError, MacroRegistrationModule,
        };
        if self.macro_journals.len() > limits.max_modules {
            return Err(MacroRegistrationError::Limit("modules"));
        }
        let mut checked = BTreeMap::new();
        for module in &self.checked.modules {
            if checked.insert(&module.name, module).is_some() {
                return Err(MacroRegistrationError::DuplicateModule(module.name.clone()));
            }
        }
        self.macro_journals
            .iter()
            .map(|(name, extensions)| {
                let checked =
                    checked
                        .get(name)
                        .copied()
                        .ok_or_else(|| MacroRegistrationError::Owner {
                            module: name.clone(),
                            declaration: Name::anonymous(),
                            reason: "captured macro journal lost its checked module",
                        })?;
                Ok(MacroRegistrationModule {
                    checked,
                    extensions,
                })
            })
            .collect()
    }
}

#[derive(Debug)]
pub enum SourceOleanImportError {
    Check(Box<OleanCheckError>),
    EmptyRoots,
    MissingRoot(Name),
    UnreachableModule(Name),
    Limit(&'static str),
    Capture {
        module: Name,
        error: OleanRegionError,
    },
    Decode(metadata::DecodeError),
    Registry {
        module: Name,
        declaration: Name,
        error: InstanceRegistryError,
    },
    Metadata {
        module: Name,
        declaration: Name,
        reason: &'static str,
    },
    /// Preserve unsupported symmetry-header reductions separately from invalid
    /// registrations; neither is evidence that a checked theorem is false.
    Symm {
        module: Name,
        error: fln_elab::symm::SymmRegistryError,
    },
    /// Preserve extensionality registration validation errors separately from admission.
    Ext {
        module: Name,
        error: fln_elab::ext::ExtRegistryError,
    },
    /// Preserve congruence registration validation errors separately from admission.
    Congr {
        module: Name,
        error: fln_elab::congr::CongrRegistryError,
    },
    /// Preserve custom-eliminator validation failures separately from declaration admission.
    CustomEliminator {
        module: Name,
        error: fln_elab::custom_eliminators::CustomEliminatorError,
    },
    /// Preserve pattern-validation failures, including native coverage and
    /// resource boundaries, separately from declaration admission.
    Grind {
        module: Name,
        error: fln_elab::NatDefinitionElabError,
    },
    /// Preserve unsupported eliminator header normalization as native coverage.
    EliminatorTags {
        module: Name,
        error: fln_elab::eliminator_tags::EliminatorTagError,
    },
    /// Native generation recovery retains reduction failures separately from
    /// malformed attribute membership; a resource stop is never an absent model.
    ComputedFields {
        module: Name,
        error: fln_elab::computed_fields::ComputedFieldError,
    },
    Internal(&'static str),
}
impl std::fmt::Display for SourceOleanImportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Check(error) => error.fmt(f),
            Self::EmptyRoots => f.write_str("source import requires at least one root module"),
            Self::MissingRoot(name) => {
                write!(f, "missing source import root {}", name.to_display_string())
            }
            Self::UnreachableModule(name) => write!(
                f,
                "module {} is outside the source import closure",
                name.to_display_string()
            ),
            Self::Limit(resource) => write!(f, "source import exceeded {resource}"),
            Self::Capture { module, error } => write!(
                f,
                "module {} metadata capture: {error}",
                module.to_display_string()
            ),
            Self::Decode(error) => error.fmt(f),
            Self::Registry {
                module,
                declaration,
                error,
            } => write!(
                f,
                "module {} metadata for {}: {error}",
                module.to_display_string(),
                declaration.to_display_string()
            ),
            Self::Metadata {
                module,
                declaration,
                reason,
            } => write!(
                f,
                "module {} metadata for {}: {reason}",
                module.to_display_string(),
                declaration.to_display_string()
            ),
            Self::Symm { module, error } => write!(
                f,
                "module {} symmetry metadata: {error}",
                module.to_display_string(),
            ),
            Self::Ext { module, error } => write!(
                f,
                "module {} extensionality metadata: {error}",
                module.to_display_string(),
            ),
            Self::Congr { module, error } => write!(
                f,
                "module {} congruence metadata: {error}",
                module.to_display_string(),
            ),
            Self::CustomEliminator { module, error } => write!(
                f,
                "module {} custom-eliminator metadata: {error}",
                module.to_display_string(),
            ),
            Self::Grind { module, error } => write!(
                f,
                "module {} grind-pattern metadata: {error}",
                module.to_display_string(),
            ),
            Self::EliminatorTags { module, error } => write!(
                f,
                "module {} eliminator metadata: {error}",
                module.to_display_string(),
            ),
            Self::ComputedFields { module, error } => write!(
                f,
                "module {} computed-field metadata: {error}",
                module.to_display_string(),
            ),
            Self::Internal(reason) => write!(f, "source import invariant: {reason}"),
        }
    }
}
impl std::error::Error for SourceOleanImportError {}
impl SourceOleanImportError {
    /// Metadata resource stops are nonanswers, not evidence of malformed input.
    /// `Check` retains its own declaration-checking disposition separately.
    pub fn metadata_resource_exhausted(&self) -> bool {
        match self {
            Self::Limit(_)
            | Self::EliminatorTags {
                error: fln_elab::eliminator_tags::EliminatorTagError::Limit,
                ..
            }
            | Self::Symm {
                error: fln_elab::symm::SymmRegistryError::Limit,
                ..
            }
            | Self::Ext {
                error: fln_elab::ext::ExtRegistryError::Limit,
                ..
            }
            | Self::Congr {
                error: fln_elab::congr::CongrRegistryError::Limit,
                ..
            }
            | Self::CustomEliminator {
                error: fln_elab::custom_eliminators::CustomEliminatorError::Limit,
                ..
            }
            | Self::Registry {
                error: InstanceRegistryError::Limit,
                ..
            }
            | Self::Capture {
                error:
                    OleanRegionError::BudgetExhausted { .. }
                    | OleanRegionError::PayloadBudgetExhausted { .. },
                ..
            } => true,
            Self::Decode(error) => error.is_resource(),
            Self::Grind { error, .. } => {
                let wrapped = EngineExecutionError::Frontend(
                    fln_elab::NatDefinitionFrontendError::Elaborate(error.clone()),
                );
                crate::source_check::classify(&wrapped).2 == 3
            }
            Self::ComputedFields { error, .. } => match error {
                fln_elab::computed_fields::ComputedFieldError::ResourceLimit => true,
                fln_elab::computed_fields::ComputedFieldError::Reduction(error) => {
                    let wrapped = EngineExecutionError::Frontend(
                        fln_elab::NatDefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::Unification(error.clone()),
                            ),
                        ),
                    );
                    crate::source_check::classify(&wrapped).2 == 3
                }
                _ => false,
            },
            _ => false,
        }
    }
}

type Result<T> = std::result::Result<T, SourceOleanImportError>;

/// Declaration names from the bounded macro and parser journals, grouped
/// by module in replay order. These confer no executable or parser authority.
pub struct ExtensionCandidates(Vec<(Name, Vec<Name>)>);

impl ExtensionCandidates {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Raw registration names in replay order, before ownership classification.
    pub fn declarations(&self) -> impl Iterator<Item = &Name> {
        self.0.iter().flat_map(|(_, declarations)| declarations)
    }

    /// Only the verified census determines whether a declaration or its
    /// ancestor is native. A module path or namespace cannot decide this.
    pub fn user_modules(self, partition: &crate::imported_ir::VerifiedPartition) -> Vec<Name> {
        let outside_census = |mut current: Name| loop {
            if partition.classify(&current).is_some() {
                return false;
            }
            let parent = current.parent();
            if parent == current {
                return true;
            }
            current = parent;
        };
        self.0
            .into_iter()
            .filter_map(|(module, declarations)| {
                declarations
                    .into_iter()
                    .any(outside_census)
                    .then_some(module)
            })
            .collect()
    }
}

/// Validate the complete selected journals before deciding whether a census
/// lookup is needed. The consumer must still admit and check every registration.
pub fn discover_extension_candidates(
    modules: &[OleanModuleInput<'_>],
    roots: &[Name],
    limits: SourceOleanImportLimits,
) -> Result<ExtensionCandidates> {
    if modules.is_empty() && roots.is_empty() {
        return Ok(ExtensionCandidates(Vec::new()));
    }
    if roots.is_empty() {
        return Err(SourceOleanImportError::EmptyRoots);
    }
    if roots.len() > limits.max_roots {
        return Err(SourceOleanImportError::Limit("import roots"));
    }
    let metadata = match metadata_modules(modules, limits.check, None)? {
        Outcome::Complete(modules) => modules,
        _ => {
            return Err(SourceOleanImportError::Internal(
                "uncancelled extension discovery did not complete",
            ));
        }
    };
    let order = replay_order(
        metadata
            .iter()
            .map(|module| (&module.name, module.imports.as_slice())),
        roots,
    )?;
    let inputs = modules.iter().map(|module| (module.name, module)).collect();
    let retained = BTreeSet::from([
        Name::from_components(metadata::macros::MACRO_EXTENSION.split('.')),
        metadata::parsers::extension_name(),
    ]);
    let mut capture_left = limits.max_capture_bytes;
    let captures = order.iter().zip(capture_modules(
        &metadata, &order, &inputs, &limits, &retained, false,
    ));
    let journals = captures.map(|(&index, captured)| {
        let module = &metadata[index];
        let mut seen = BTreeSet::new();
        let mut blocks = Vec::new();
        for block in captured? {
            if !seen.insert(block.name.clone()) {
                return Err(SourceOleanImportError::Metadata {
                    module: module.name.clone(),
                    declaration: block.name,
                    reason: "duplicate extension block",
                });
            }
            capture_left = capture_left
                .checked_sub(block.payload_bytes)
                .ok_or(SourceOleanImportError::Limit("captured extension bytes"))?;
            if let Some(entries) = block.entries {
                blocks.push(OpaqueExtensionBlock {
                    name: block.name,
                    entries,
                });
            }
        }
        Ok((&module.name, blocks))
    });
    decode_candidates(limits, journals)
}

impl SourceOleanImport {
    /// Admission captures both discovery journals from the same private parts
    /// and charges all blocks, including unselected ones, in the same order.
    /// Keep only the two discovery blocks, excluding auxiliary registrations.
    pub(super) fn image_candidates(
        &self,
        limits: SourceOleanImportLimits,
    ) -> Result<ExtensionCandidates> {
        let invalid = SourceOleanImportError::Internal("incomplete discovery journals");
        if self.macro_journals.len() != self.modules.len()
            || self.parser_journals.len() != self.modules.len()
        {
            return Err(invalid);
        }
        let macro_name = Name::from_components(metadata::macros::MACRO_EXTENSION.split('.'));
        let parser_name = metadata::parsers::extension_name();
        let journals = self
            .modules
            .iter()
            .zip(&self.macro_journals)
            .zip(&self.parser_journals)
            .map(|((report, (m, macros)), (p, parsers))| {
                if m != &report.module || p != m {
                    return Err(SourceOleanImportError::Internal("discovery journal order"));
                }
                let blocks = macros
                    .iter()
                    .filter(|block| block.name == macro_name)
                    .chain(parsers.iter().filter(|block| block.name == parser_name))
                    .cloned()
                    .collect();
                Ok((m, blocks))
            });
        decode_candidates(limits, journals)
    }
}

fn decode_candidates<'a>(
    limits: SourceOleanImportLimits,
    journals: impl Iterator<Item = Result<(&'a Name, Vec<OpaqueExtensionBlock>)>>,
) -> Result<ExtensionCandidates> {
    let mut macros = metadata::macros::Decoder::new(limits.metadata);
    let mut parsers = metadata::parsers::Decoder::new(limits.metadata);
    let mut selected = Vec::new();
    for journal in journals {
        let (name, blocks) = journal?;
        let macro_entries = macros
            .decode(&blocks)
            .map_err(SourceOleanImportError::Decode)?;
        let parser_entries = parsers
            .decode(&blocks)
            .map_err(SourceOleanImportError::Decode)?;
        use metadata::parsers::ParserEntryKind;
        let mut declarations: Vec<_> = macro_entries
            .into_iter()
            .map(|entry| entry.declaration)
            .collect();
        for entry in parser_entries.entries {
            match entry.kind {
                ParserEntryKind::Category { declaration, .. }
                | ParserEntryKind::Parser { declaration, .. } => declarations.push(declaration),
                ParserEntryKind::Token(_) | ParserEntryKind::Kind(_) => {}
            }
        }
        if !declarations.is_empty() {
            selected.push((name.clone(), declarations));
        }
    }
    Ok(ExtensionCandidates(selected))
}

impl SourceOleanImportLimits {
    /// The limits `fln_admission`'s import orchestration reads; the rest are this
    /// host's own, for its metadata activation.
    pub fn council_limits(&self) -> ImportCouncilLimits {
        ImportCouncilLimits {
            check: self.check,
            max_roots: self.max_roots,
            jobs: self.jobs,
            read_jobs: self.read_jobs,
        }
    }
}

impl From<ImportCouncilError> for SourceOleanImportError {
    fn from(error: ImportCouncilError) -> Self {
        match error {
            ImportCouncilError::Check(error) => Self::Check(error),
            ImportCouncilError::EmptyRoots => Self::EmptyRoots,
            ImportCouncilError::Limit(resource) => Self::Limit(resource),
        }
    }
}

impl AdmittedImport for SourceOleanImport {
    type Engine = Engine;
    fn checked(&self) -> &CheckedOleanSet {
        &self.checked
    }
    fn result_logical_root(&self) -> LogicalRoot {
        self.result_logical_root
    }
}

/// `fln`'s host for `fln_admission`'s import orchestration: the metadata activation
/// that runs strictly after the council, under the caller's full source-import limits.
/// A checked set comes back as this engine's successor, its other fields copied from
/// `engine` exactly as the council's own successors carry them.
pub(super) struct SourceImportHost<'engine> {
    engine: &'engine Engine,
    limits: SourceOleanImportLimits,
    prepared: RefCell<Option<PreparedMetadata>>,
}

impl<'engine> SourceImportHost<'engine> {
    #[cfg(test)]
    pub(super) fn new(engine: &'engine Engine, limits: SourceOleanImportLimits) -> Self {
        Self {
            engine,
            limits,
            prepared: RefCell::new(None),
        }
    }

    /// Reject malformed or over-budget metadata before paying for a council or
    /// rebuilding a reused closure. Activation still needs the checked set.
    pub(super) fn prepare(
        engine: &'engine Engine,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        limits: SourceOleanImportLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Self>> {
        prepare_source_metadata(modules, roots, limits, cancellation).map(|outcome| {
            outcome.map_complete(|prepared| Self {
                engine,
                limits,
                prepared: RefCell::new(Some(prepared)),
            })
        })
    }

    /// A full recheck can rebuild its metadata from the same immutable parts
    /// after admission. Release both prepared views before starting the council.
    pub(super) fn release_prepared(&mut self) {
        drop(self.prepared.get_mut().take());
    }
}

impl ImportHost for SourceImportHost<'_> {
    type Import = SourceOleanImport;
    type Error = SourceOleanImportError;
    fn activate(
        &self,
        checked: fln_admission::CheckedOleanSet,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceOleanImport>> {
        if let Some(prepared) = self.prepared.borrow_mut().take() {
            return self
                .engine
                .activate_prepared_source_metadata_with::<instances::imported::ImportActivation>(
                    checked.map_engine(|engine| self.engine.with_admitted(engine)),
                    roots,
                    options,
                    self.limits,
                    cancellation,
                    prepared,
                );
        }
        // Full rechecks release the staging data before admission. A reused
        // closure whose final root fails verification can also call again.
        // Re-prepare from the same immutable inputs under the same bounds.
        let prepared = match prepare_source_metadata(modules, roots, self.limits, cancellation)? {
            Outcome::Complete(prepared) => prepared,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        self.engine
            .activate_prepared_source_metadata_with::<instances::imported::ImportActivation>(
                checked.map_engine(|engine| self.engine.with_admitted(engine)),
                roots,
                options,
                self.limits,
                cancellation,
                prepared,
            )
    }
}

impl Engine {
    /// Preflight source metadata, recheck the complete artifact closure, then activate its native class,
    /// instance and default-instance journals. Roots are in source import order.
    /// No partially checked or partially activated successor is ever returned.
    ///
    /// This is the supported metadata subset, not general Lean import parity:
    /// unrecognized nonempty extensions are named in `modules[].uninterpreted`.
    /// Scoped registrations are retained but remain inactive, as on import.
    pub fn import_olean_modules_for_source(
        &self,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
    ) -> Result<Outcome<SourceOleanImport>> {
        self.import_olean_modules_for_source_with_cancel(modules, roots, options, limits, None)
    }

    /// Checks cancellation before the council, between capture/replay steps and
    /// before publication, and, when [`Engine::check_olean_modules_scheduled`]
    /// schedules the council (`limits.jobs` above one, empty base), also as each
    /// closure module is decided. A module's council is not interrupted mid-call.
    pub fn import_olean_modules_for_source_with_cancel(
        &self,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceOleanImport>> {
        let mut host = match SourceImportHost::prepare(self, modules, roots, limits, cancellation)?
        {
            Outcome::Complete(host) => host,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        host.release_prepared();
        self.admitted().import_olean_modules_for_source_with_cancel(
            &host,
            modules,
            roots,
            options,
            limits.council_limits(),
            cancellation,
        )
    }

    /// Activate the native class, instance and default-instance journals of a
    /// checked closure, in the roots' import order. Both import postures end
    /// here: `recheck` with the set the council just admitted, `reuse-verified`
    /// ([`super::reuse`]) with the set it rebuilt and proved identical by root.
    /// Metadata grants no declaration authority either way.
    #[cfg(test)]
    pub(super) fn activate_source_metadata(
        &self,
        checked: CheckedOleanSet,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceOleanImport>> {
        self.activate_source_metadata_with::<instances::imported::ImportActivation>(
            checked,
            modules,
            roots,
            options,
            limits,
            cancellation,
        )
    }

    /// [`Self::activate_source_metadata`] with the registrations made by `R`.
    #[cfg(test)]
    fn activate_source_metadata_with<R: Registrar>(
        &self,
        checked: CheckedOleanSet,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceOleanImport>> {
        let prepared = match prepare_source_metadata(modules, roots, limits, cancellation)? {
            Outcome::Complete(prepared) => prepared,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        self.activate_prepared_source_metadata_with::<R>(
            checked,
            roots,
            options,
            limits,
            cancellation,
            prepared,
        )
    }
}

/// The independent primary-part reading and the extent used when comparing
/// rebased handles with the private chain. Never derive either from that chain.
pub(super) struct ExportedPart {
    pub(super) decoded: std::sync::Arc<DecodedOlean>,
    pub(super) artifact_len: u64,
}

struct PreparedMetadata {
    reports: Vec<SourceMetadataReport>,
    decoded: metadata::SourceExtensions,
    /// The axioms behind each of `decoded.original_const_kinds`, where its module says so.
    behind_original_const_kinds: Vec<Option<Arc<[Name]>>>,
    macro_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    parser_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    public: Option<Box<PreparedMetadata>>,
    exported: BTreeMap<Name, ExportedPart>,
    reflexivity: BTreeMap<Name, ModuleTags>,
}

struct MetadataBudget {
    capture_left: usize,
    entries_left: usize,
    decoder: metadata::Decoder,
    // Public and private views can contain the same captured Name payload.
    // Reuse only completed decoding, never a view's visibility or tag set.
    defeq_payloads: BTreeMap<Vec<u8>, Name>,
    backward_defeq_payloads: BTreeMap<Vec<u8>, Name>,
}

struct MetadataModule {
    name: Name,
    is_module: bool,
    imports: Vec<fln_olean::region::ModuleImport>,
}

fn prepare_source_metadata(
    modules: &[OleanModuleInput<'_>],
    roots: &[Name],
    limits: SourceOleanImportLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<PreparedMetadata>> {
    let mut budget = MetadataBudget {
        capture_left: limits.max_capture_bytes,
        entries_left: limits.metadata.max_entries,
        decoder: metadata::Decoder::new(limits.metadata),
        defeq_payloads: BTreeMap::new(),
        backward_defeq_payloads: BTreeMap::new(),
    };
    let mut private = match prepare_source_metadata_view(
        modules,
        roots,
        limits,
        cancellation,
        false,
        &mut budget,
    )? {
        Outcome::Complete(prepared) => prepared,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    if modules.iter().all(|input| input.server_artifact.is_none()) {
        return Ok(Outcome::Complete(private));
    }
    // Retain exactly the primary reading that passed the aggregate budget.
    // Full rechecks release the entire preparation before entering the council.
    // Activation still compares every public header with its checked body.
    let inputs: BTreeMap<_, _> = modules.iter().map(|input| (input.name, input)).collect();
    let parts = private
        .reports
        .iter()
        .map(|report| {
            inputs
                .get(&report.module)
                .map(|input| (&report.module, input.artifact))
                .ok_or(SourceOleanImportError::Internal(
                    "a replayed module lost its exported artifact",
                ))
        })
        .collect::<Result<Vec<_>>>()?;
    private.exported = match decode_exported_parts(&parts, limits, cancellation)? {
        Outcome::Complete(exported) => exported,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    if private
        .exported
        .values()
        .any(|part| part.decoded.module.is_module)
    {
        private.public = Some(Box::new(
            match prepare_source_metadata_view(
                modules,
                roots,
                limits,
                cancellation,
                true,
                &mut budget,
            )? {
                Outcome::Complete(prepared) => prepared,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            },
        ));
    }
    Ok(Outcome::Complete(private))
}

/// Read independent primary parts concurrently. A stopped consumer can have
/// at most one wave of reads in flight. Only the coordinator observes errors,
/// checks cancellation and charges declarations, always in replay order.
fn decode_exported_parts(
    parts: &[(&Name, &[u8])],
    limits: SourceOleanImportLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<BTreeMap<Name, ExportedPart>>> {
    let cancelled = || cancellation.is_some_and(CancellationProbe::is_cancelled);
    let stop = || {
        Outcome::Inconclusive(Inconclusive::cancelled(
            "source-olean/exported-declarations",
        ))
    };
    let check_error = |error| SourceOleanImportError::Check(Box::new(error));
    let mut exported = BTreeMap::new();
    let mut declarations_left = limits.check.max_declarations;
    for wave in parts.chunks(limits.read_jobs.threads.get()) {
        if cancelled() {
            return Ok(stop());
        }
        let decoded = fln_admission::decode_olean_module_inputs_using(
            wave.len(),
            limits.read_jobs,
            &|index| {
                let (module, artifact) = wave[index];
                decode_olean_artifact(artifact, limits.check.decode).map_err(|error| {
                    OleanCheckError::ModuleDecode {
                        module: module.clone(),
                        error,
                    }
                })
            },
        )
        .map_err(check_error)?;
        for (index, result) in decoded.into_iter().enumerate() {
            if index != 0 && cancelled() {
                return Ok(stop());
            }
            let (module, artifact) = wave[index];
            let decoded = result.result.map_err(check_error)?;
            declarations_left = declarations_left
                .checked_sub(decoded.constants.len())
                .ok_or_else(|| {
                    check_error(OleanCheckError::DeclarationLimit {
                        observed: (limits.check.max_declarations - declarations_left)
                            .saturating_add(decoded.constants.len()),
                        limit: limits.check.max_declarations,
                    })
                })?;
            exported.insert(
                module.clone(),
                ExportedPart {
                    decoded: std::sync::Arc::new(decoded),
                    artifact_len: u64::try_from(artifact.len()).unwrap_or(u64::MAX),
                },
            );
        }
    }
    Ok(Outcome::Complete(exported))
}

fn prepare_source_metadata_view(
    modules: &[OleanModuleInput<'_>],
    roots: &[Name],
    limits: SourceOleanImportLimits,
    cancellation: Option<&dyn CancellationProbe>,
    public: bool,
    budget: &mut MetadataBudget,
) -> Result<Outcome<PreparedMetadata>> {
    macro_rules! cancelled {
        ($at:literal) => {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled($at)));
            }
        };
    }
    if roots.is_empty() {
        return Err(SourceOleanImportError::EmptyRoots);
    }
    if roots.len() > limits.max_roots {
        return Err(SourceOleanImportError::Limit("import roots"));
    }
    cancelled!("source-olean/before-metadata-preflight");
    let metadata_modules = match metadata_modules(modules, limits.check, cancellation)? {
        Outcome::Complete(modules) => modules,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let order = replay_order(
        metadata_modules
            .iter()
            .map(|module| (&module.name, module.imports.as_slice())),
        roots,
    )?;
    let inputs: BTreeMap<_, _> = modules.iter().map(|m| (m.name, m)).collect();
    let selected = [
        metadata::CLASS_EXTENSION,
        metadata::INSTANCE_EXTENSION,
        metadata::DEFAULT_EXTENSION,
        metadata::ALIAS_EXTENSION,
        metadata::PROTECTED_EXTENSION,
        metadata::REDUCIBILITY_EXTENSION,
        metadata::EXTERN_EXTENSION,
        metadata::IMPLEMENTED_BY_EXTENSION,
        metadata::AUX_RECURSOR_EXTENSION,
        fln_olean::initializers::REGULAR_INIT_EXTENSION,
        fln_olean::initializers::BUILTIN_INIT_EXTENSION,
    ]
    .map(|name| Name::from_components(name.split('.')));
    let selected: Vec<_> = selected
        .into_iter()
        .chain([
            metadata::structure_extension_name(),
            Name::from_components(metadata::NONCOMPUTABLE_EXTENSION.split('.')),
            Name::from_components(metadata::SIMP_EXTENSION.split('.')),
            Name::from_components(metadata::DEFEQ_EXTENSION.split('.')),
            Name::from_components(metadata::PP_ANONYMOUS_CONSTRUCTOR_EXTENSION.split('.')),
            Name::from_components(metadata::PP_NODOT_EXTENSION.split('.')),
            Name::from_components(metadata::APP_UNEXPANDER_EXTENSION.split('.')),
            Name::from_components(metadata::INLINE_EXTENSION.split('.')),
            metadata::namespace_extension_name(),
            Name::from_components(metadata::DEPRECATED_EXTENSION.split('.')),
            Name::from_components(metadata::BACKWARD_DEFEQ_EXTENSION.split('.')),
            Name::from_components(metadata::REDUCIBILITY_EXTRA_EXTENSION.split('.')),
            Name::from_components(metadata::UNBOX_EXTENSION.split('.')),
            Name::from_components(metadata::MATCH_PATTERN_EXTENSION.split('.')),
            Name::from_components(metadata::SYMM_EXTENSION.split('.')),
            Name::from_components(metadata::ELAB_AS_ELIM_EXTENSION.split('.')),
            metadata::sparse_cases_on_extension_name(),
            Name::from_components(metadata::COE_EXTENSION.split('.')),
            Name::from_components(metadata::GRIND_EXTENSION.split('.')),
            Name::from_components(metadata::NEVER_EXTRACT_EXTENSION.split('.')),
            Name::from_components(metadata::COMPUTED_FIELD_EXTENSION.split('.')),
            metadata::method_specs_simp_extension_name(),
            Name::from_components(metadata::COE_DECL_EXTENSION.split('.')),
            metadata::tagged_return_extension_name(),
            metadata::meta_extension_name(),
            Name::from_components(metadata::EQUATION_OPTIONS_EXTENSION.split('.')),
            Name::from_components(metadata::MATCHER_INFO_EXTENSION.split('.')),
            Name::from_components(metadata::CUSTOM_ELIMINATOR_EXTENSION.split('.')),
            Name::from_components(metadata::EXT_EXTENSION.split('.')),
            metadata::original_const_kind_extension_name(),
            Name::from_components(metadata::CONGR_EXTENSION.split('.')),
            Name::from_components(metadata::NORM_CAST_UP_EXTENSION.split('.')),
            Name::from_components(metadata::NORM_CAST_DOWN_EXTENSION.split('.')),
            Name::from_components(metadata::NORM_CAST_SQUASH_EXTENSION.split('.')),
            Name::from_components(metadata::PUSH_CAST_EXTENSION.split('.')),
            Name::from_components(metadata::DEPRECATED_SYNTAX_EXTENSION.split('.')),
            Name::from_components(metadata::CSIMP_EXTENSION.split('.')),
            Name::from_components(metadata::BITVEC_TO_NAT_EXTENSION.split('.')),
            Name::from_components(metadata::BOOL_TO_PROP_EXTENSION.split('.')),
        ])
        // The private view has the proofs themselves.
        .chain(public.then(metadata::exported_axioms_extension_name))
        .collect();
    let mut blocks: Vec<_> = selected
        .iter()
        .map(|name| OpaqueExtensionBlock {
            name: name.clone(),
            entries: Vec::new(),
        })
        .collect();
    let mut reports = Vec::new();
    let mut macro_journals = Vec::new();
    let macro_extension = Name::from_components(metadata::macros::MACRO_EXTENSION.split('.'));
    let no_fallback_extension =
        Name::from_components(metadata::macros::NO_FALLBACK_EXTENSION.split('.'));
    let mut parser_journals = Vec::new();
    let parser_extension = metadata::parsers::extension_name();
    let parser_attribute_extension = metadata::parser_attribute_extension_name();
    let retained: BTreeSet<_> = selected
        .iter()
        .cloned()
        .chain([
            macro_extension.clone(),
            no_fallback_extension.clone(),
            parser_extension.clone(),
            parser_attribute_extension.clone(),
        ])
        .collect();
    let MetadataBudget {
        capture_left,
        entries_left,
        decoder: metadata_decoder,
        defeq_payloads,
        backward_defeq_payloads,
    } = budget;
    let mut defeq_tags = ReflexivityTags::default();
    let mut backward_defeq_tags = ReflexivityTags::default();
    let mut reflexivity = BTreeMap::new();
    let mut original_const_kinds_decoded = Vec::new();
    // Keep only one wave of captures live. Uninterpreted entries are still
    // walked and charged exactly, but their bytes need not be copied just to
    // discard them. Replay and the aggregate allowance remain in import order.
    cancelled!("source-olean/capture");
    let mut captures = capture_modules(
        &metadata_modules,
        &order,
        &inputs,
        &limits,
        &retained,
        public,
    );
    for &index in &order {
        cancelled!("source-olean/capture");
        let module = &metadata_modules[index];
        let captured = captures.next();
        // A new wave can spend time auditing before returning its first result.
        // Cancellation during that work must win over a capture diagnostic.
        cancelled!("source-olean/capture");
        let captured = captured.ok_or(SourceOleanImportError::Internal(
            "a replayed module has no capture",
        ))??;
        let mut report = SourceMetadataReport {
            module: module.name.clone(),
            classes: 0,
            instances: 0,
            defaults: 0,
            scoped_instances: 0,
            aliases: 0,
            namespaces: 0,
            protected: 0,
            aux_recursors: 0,
            original_const_kinds: 0,
            elab_as_elim: 0,
            sparse_cases_on: 0,
            noncomputable: 0,
            unbox: 0,
            never_extract: 0,
            coe_decls: 0,
            tagged_returns: 0,
            meta: 0,
            computed_fields: 0,
            match_patterns: 0,
            symms: 0,
            exts: 0,
            congrs: 0,
            custom_eliminators: 0,
            grind_entries: 0,
            grind_patterns: 0,
            deferred_grind: 0,
            defeq: 0,
            backward_defeq: 0,
            structures: 0,
            reducibility: 0,
            reducibility_extra: 0,
            externs: 0,
            implemented_by: 0,
            csimps: 0,
            inline: 0,
            regular_initializers: 0,
            builtin_initializers: 0,
            simps: 0,
            activated_simps: 0,
            deferred_simps: 0,
            method_specs_simps: 0,
            norm_cast_up_simps: 0,
            norm_cast_down_simps: 0,
            norm_cast_squash_simps: 0,
            push_cast_simps: 0,
            bitvec_to_nat_simps: 0,
            bool_to_prop_simps: 0,
            pp_anonymous_constructor: 0,
            pp_nodot: 0,
            app_unexpanders: 0,
            coercions: 0,
            deprecations: 0,
            syntax_deprecations: 0,
            equation_options: 0,
            matcher_infos: 0,
            uninterpreted: Vec::new(),
        };
        let mut seen = BTreeSet::new();
        let mut macro_blocks = Vec::new();
        let mut parser_blocks = Vec::new();
        let mut exported_axioms = Vec::new();
        let mut module_tags = ModuleTags::default();
        for block in captured {
            if !seen.insert(block.name.clone()) {
                return Err(SourceOleanImportError::Metadata {
                    module: module.name.clone(),
                    declaration: block.name,
                    reason: "duplicate extension block",
                });
            }
            *capture_left = capture_left
                .checked_sub(block.payload_bytes)
                .ok_or(SourceOleanImportError::Limit("captured extension bytes"))?;
            let Some(entries) = block.entries else {
                if block.entry_count != 0 {
                    report.uninterpreted.push(block.name);
                }
                continue;
            };
            if let Some(kind) = selected.iter().position(|name| name == &block.name) {
                if kind == 40 || kind == 50 {
                    // `Lean.privateConstKindsExt` and `Lean.exportedAxiomsExt` are
                    // sorted per module; decode each module's block individually so
                    // strict per-module order is validated without cross-module
                    // collisions.
                    let before = metadata_decoder.remaining_limits().max_entries;
                    let decoded_kinds = metadata_decoder
                        .decode(&[OpaqueExtensionBlock {
                            name: block.name,
                            entries,
                        }])
                        .map_err(SourceOleanImportError::Decode)?;
                    *entries_left = entries_left
                        .checked_sub(before - metadata_decoder.remaining_limits().max_entries)
                        .ok_or(SourceOleanImportError::Limit("metadata entries"))?;
                    report.original_const_kinds += decoded_kinds.original_const_kinds.len();
                    let rows = decoded_kinds.original_const_kinds.into_iter();
                    original_const_kinds_decoded.extend(rows.map(|row| (row, None)));
                    if kind == 50 {
                        exported_axioms = decoded_kinds.exported_axioms;
                    }
                    continue;
                }
                if kind == 14 || kind == 21 {
                    // A realized equation can carry the same tag in several
                    // modules with different compacted object layouts. Compare
                    // decoded names, retaining the first module's registration.
                    // Cached byte-identical entries keep their old zero decode
                    // cost; a same-module name repeat still refuses.
                    let (tags, payloads) = if kind == 14 {
                        (&mut defeq_tags, &mut *defeq_payloads)
                    } else {
                        (&mut backward_defeq_tags, &mut *backward_defeq_payloads)
                    };
                    let before = metadata_decoder.remaining_limits().max_entries;
                    let (count, carried) = tags.capture(
                        &module.name,
                        &block.name,
                        entries,
                        metadata_decoder,
                        payloads,
                    )?;
                    *entries_left = entries_left
                        .checked_sub(before - metadata_decoder.remaining_limits().max_entries)
                        .ok_or(SourceOleanImportError::Limit("metadata entries"))?;
                    if kind == 14 {
                        report.defeq = count;
                        module_tags.strict = carried;
                    } else {
                        report.backward_defeq = count;
                        module_tags.backward = carried;
                    }
                    continue;
                }
                *entries_left = entries_left
                    .checked_sub(entries.len())
                    .ok_or(SourceOleanImportError::Limit("metadata entries"))?;
                match kind {
                    0 => report.classes = entries.len(),
                    1 => report.instances = entries.len(),
                    2 => report.defaults = entries.len(),
                    3 => report.aliases = entries.len(),
                    4 => report.protected = entries.len(),
                    5 => report.reducibility = entries.len(),
                    6 => report.externs = entries.len(),
                    7 => report.implemented_by = entries.len(),
                    8 => report.aux_recursors = entries.len(),
                    9 => report.regular_initializers = entries.len(),
                    10 => report.builtin_initializers = entries.len(),
                    11 => report.structures = entries.len(),
                    12 => report.noncomputable = entries.len(),
                    13 => report.simps = entries.len(),
                    14 => report.defeq = entries.len(),
                    15 => report.pp_anonymous_constructor = entries.len(),
                    16 => report.pp_nodot = entries.len(),
                    17 => report.app_unexpanders = entries.len(),
                    18 => report.inline = entries.len(),
                    19 => report.namespaces = entries.len(),
                    20 => report.deprecations = entries.len(),
                    21 => report.backward_defeq = entries.len(),
                    22 => report.reducibility_extra = entries.len(),
                    23 => report.unbox = entries.len(),
                    24 => report.match_patterns = entries.len(),
                    25 => report.symms = entries.len(),
                    26 => report.elab_as_elim = entries.len(),
                    27 => report.sparse_cases_on = entries.len(),
                    28 => report.coercions = entries.len(),
                    29 => report.grind_entries = entries.len(),
                    30 => report.never_extract = entries.len(),
                    31 => report.computed_fields = entries.len(),
                    32 => report.method_specs_simps = entries.len(),
                    33 => report.coe_decls = entries.len(),
                    34 => report.tagged_returns = entries.len(),
                    35 => report.meta = entries.len(),
                    36 => report.equation_options = entries.len(),
                    37 => report.matcher_infos = entries.len(),
                    38 => report.custom_eliminators = entries.len(),
                    39 => report.exts = entries.len(),
                    41 => report.congrs = entries.len(),
                    42 => report.norm_cast_up_simps = entries.len(),
                    43 => report.norm_cast_down_simps = entries.len(),
                    44 => report.norm_cast_squash_simps = entries.len(),
                    45 => report.push_cast_simps = entries.len(),
                    46 => report.syntax_deprecations = entries.len(),
                    47 => report.csimps = entries.len(),
                    48 => report.bitvec_to_nat_simps = entries.len(),
                    49 => report.bool_to_prop_simps = entries.len(),
                    _ => {
                        return Err(SourceOleanImportError::Internal(
                            "unknown selected metadata kind",
                        ));
                    }
                }
                // Move payloads, not copies. The remaining allowances include
                // every tag already decoded across the module boundaries.
                blocks[kind].entries.extend(entries);
            } else {
                if !entries.is_empty() {
                    report.uninterpreted.push(block.name.clone());
                }
                let block = OpaqueExtensionBlock {
                    name: block.name,
                    entries,
                };
                if block.name == macro_extension || block.name == no_fallback_extension {
                    macro_blocks.push(block);
                } else if block.name == parser_extension || block.name == parser_attribute_extension
                {
                    parser_blocks.push(block);
                }
            }
        }
        let first = original_const_kinds_decoded.len() - report.original_const_kinds;
        behind_the_erased(&mut original_const_kinds_decoded[first..], exported_axioms);
        macro_journals.push((module.name.clone(), macro_blocks));
        parser_journals.push((module.name.clone(), parser_blocks));
        if !public {
            reflexivity.insert(module.name.clone(), module_tags);
        }
        reports.push(report);
    }
    cancelled!("source-olean/before-metadata-decode");
    let mut decoded = metadata_decoder
        .decode(&blocks)
        .map_err(SourceOleanImportError::Decode)?;
    decoded.defeq = defeq_tags.declarations;
    decoded.backward_defeq = backward_defeq_tags.declarations;
    let behind_original_const_kinds;
    (decoded.original_const_kinds, behind_original_const_kinds) =
        original_const_kinds_decoded.into_iter().unzip();
    // One decoded slot corresponds to each physical row, even when that row's
    // kind or scope is unsupported. Otherwise a deferred entry in one module
    // could shift a later module's registration into the wrong import closure.
    let mut grind_rows = decoded.grind_patterns.iter();
    for report in &mut reports {
        for _ in 0..report.grind_entries {
            let row = grind_rows.next().ok_or(SourceOleanImportError::Internal(
                "grind entry count changed during decode",
            ))?;
            if row.is_some() {
                report.grind_patterns += 1;
            } else {
                report.deferred_grind += 1;
            }
        }
        if report.deferred_grind != 0 {
            report
                .uninterpreted
                .push(Name::from_components(metadata::GRIND_EXTENSION.split('.')));
        }
    }
    if grind_rows.next().is_some() {
        return Err(SourceOleanImportError::Internal(
            "grind decode produced rows outside the module journals",
        ));
    }
    cancelled!("source-olean/after-metadata-preflight");
    Ok(Outcome::Complete(PreparedMetadata {
        reports,
        decoded,
        behind_original_const_kinds,
        macro_journals,
        parser_journals,
        public: None,
        exported: BTreeMap::new(),
        reflexivity,
    }))
}

impl Engine {
    /// Bind preflighted rows to the council's replay order before activating any
    /// registration. Neither decoded metadata nor a successful preflight admits
    /// declarations or publishes an environment.
    fn activate_prepared_source_metadata_with<R: Registrar>(
        &self,
        checked: CheckedOleanSet,
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        cancellation: Option<&dyn CancellationProbe>,
        prepared: PreparedMetadata,
    ) -> Result<Outcome<SourceOleanImport>> {
        macro_rules! cancelled {
            ($at:literal) => {
                if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled($at)));
                }
            };
        }
        cancelled!("source-olean/before-metadata-activation");
        let order = replay_order(
            checked
                .modules
                .iter()
                .map(|module| (&module.name, module.decoded.module.imports.as_slice())),
            roots,
        )?;
        let PreparedMetadata {
            mut reports,
            decoded,
            behind_original_const_kinds,
            macro_journals,
            parser_journals,
            public,
            exported,
            reflexivity,
        } = prepared;
        let (checked, public_contexts) = if let Some(public) = public {
            // metaExt is a TagDeclarationExtension with uniform companion
            // export. Inconsistent phase marks must not disappear when the
            // same checked implementation is projected to its public view.
            if public.decoded.meta != decoded.meta
                || public.reports.len() != reports.len()
                || public
                    .reports
                    .iter()
                    .zip(&reports)
                    .any(|(public, private)| {
                        public.module != private.module || public.meta != private.meta
                    })
            {
                return Err(SourceOleanImportError::Metadata {
                    module: roots.first().cloned().unwrap_or_default(),
                    declaration: metadata::meta_extension_name(),
                    reason: "public and private meta annotations differ",
                });
            }
            // Metadata validates against the same complete checked declarations
            // as the private journals, including compiler-only implementation
            // targets. Move the checked set through public activation and
            // recover it from the completed receipt rather than cloning all
            // decoded modules; this successor's private constants never become
            // the source public world.
            match self.activate_prepared_source_metadata_with::<R>(
                checked,
                roots,
                options,
                limits,
                cancellation,
                *public,
            )? {
                Outcome::Complete(public) => {
                    let private_macros: BTreeMap<_, _> = macro_journals
                        .iter()
                        .map(|(name, rows)| (name, rows))
                        .collect();
                    let private_parsers: BTreeMap<_, _> = parser_journals
                        .iter()
                        .map(|(name, rows)| (name, rows))
                        .collect();
                    let public_parsers: BTreeMap<_, _> = public
                        .parser_journals
                        .iter()
                        .map(|(name, rows)| (name, rows))
                        .collect();
                    let same_syntax = public
                        .macro_journals
                        .iter()
                        .filter_map(|(name, rows)| {
                            (private_macros.get(name) == Some(&rows)
                                && private_parsers.get(name) == public_parsers.get(name))
                            .then_some(name.clone())
                        })
                        .collect();
                    (public.checked, Some((public.contexts, same_syntax)))
                }
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        } else {
            (checked, None)
        };
        if reports.len() != order.len()
            || reports
                .iter()
                .zip(&order)
                .any(|(report, &index)| report.module != checked.modules[index].name)
        {
            return Err(SourceOleanImportError::Internal(
                "preflighted metadata differs from the checked replay order",
            ));
        }
        let mut implementation_scopes = implemented_by::Scopes::new(
            &checked,
            &decoded.implemented_by,
            limits.metadata.max_objects,
        )?;
        let mut csimp_scopes =
            csimp::Scopes::new(&checked, &decoded.csimps, limits.metadata.max_objects)?;
        let mut structure_scopes =
            structures::Scopes::new(&checked, &decoded.structures, limits.metadata.max_objects)?;
        let simp_rows = decoded.simps;
        let meta_rows = decoded.meta;
        let named_simp_rows = simp::NamedSimpRows {
            method_specs_simps: decoded.method_specs_simps,
            norm_cast_up_simps: decoded.norm_cast_up_simps,
            norm_cast_down_simps: decoded.norm_cast_down_simps,
            norm_cast_squash_simps: decoded.norm_cast_squash_simps,
            push_cast_simps: decoded.push_cast_simps,
            bitvec_to_nat_simps: decoded.bitvec_to_nat_simps,
            bool_to_prop_simps: decoded.bool_to_prop_simps,
        };
        let mut structure_rows = decoded.structures.into_iter();
        let mut classes = decoded.classes.into_iter();
        let mut instances = decoded.instances.into_iter();
        let mut defaults = decoded.defaults.into_iter();
        let mut aliases = decoded.aliases.into_iter();
        let mut namespaces = decoded.namespaces.into_iter();
        let mut protected = decoded.protected.into_iter();
        let mut aux_recursors = decoded.aux_recursors.into_iter();
        let mut original_const_kinds = decoded
            .original_const_kinds
            .into_iter()
            .zip(behind_original_const_kinds);
        let mut elab_as_elim = decoded.elab_as_elim.into_iter();
        let mut sparse_cases_on = decoded.sparse_cases_on.into_iter();
        let mut noncomputable = decoded.noncomputable.into_iter();
        let mut unbox = decoded.unbox.into_iter();
        let mut never_extract = decoded.never_extract.into_iter();
        let mut coe_decls = decoded.coe_decls.into_iter();
        let mut tagged_returns = decoded.tagged_returns.into_iter();
        let mut computed_work_left =
            usize::try_from(limits.metadata.max_objects).unwrap_or(usize::MAX);
        let mut computed_families_left = computed_fields::candidate_count(
            &reports,
            &decoded.computed_fields,
            &mut computed_work_left,
        )?;
        let mut computed_fields = decoded.computed_fields.into_iter();
        let mut match_patterns = decoded.match_patterns.into_iter();
        let mut symm_scopes =
            symm::Scopes::new(&checked, &decoded.symms, limits.metadata.max_objects)?;
        let mut symms = decoded.symms.into_iter();
        let mut ext_scopes =
            ext::Scopes::new(&checked, &decoded.exts, limits.metadata.max_objects)?;
        let mut exts = decoded.exts.into_iter();
        let mut congr_scopes =
            congr::Scopes::new(&checked, &decoded.congrs, limits.metadata.max_objects)?;
        let mut congrs = decoded.congrs.into_iter();
        let mut custom_eliminator_scopes = custom_eliminators::Scopes::new(
            &checked,
            &decoded.custom_eliminators,
            limits.metadata.max_objects,
        )?;
        let mut custom_eliminators = decoded.custom_eliminators.into_iter();
        let mut grind_scopes = grind::Scopes::new(
            &checked,
            &decoded.grind_patterns,
            limits.metadata.max_objects,
        )?;
        let mut grind_patterns = decoded.grind_patterns.into_iter();
        let mut defeq = decoded.defeq.into_iter();
        let mut backward_defeq = decoded.backward_defeq.into_iter();
        let mut pp_anonymous_constructor = decoded.pp_anonymous_constructor.into_iter();
        let mut pp_nodot = decoded.pp_nodot.into_iter();
        let mut app_unexpanders = decoded.app_unexpanders.into_iter();
        let mut coercion_scopes = reducibility::Scopes::coercions(
            &checked,
            &decoded.coercions,
            limits.metadata.max_objects,
        )?;
        let mut coercions = decoded.coercions.into_iter();
        let mut deprecations = decoded.deprecations.into_iter();
        let mut syntax_deprecations = decoded.syntax_deprecations.into_iter();
        let mut equation_options = decoded.equation_options.into_iter();
        let mut matcher_infos = decoded.matcher_infos.into_iter();
        let mut reducibility_scopes = reducibility::Scopes::new(
            &checked,
            &decoded.reducibility_extra,
            limits.metadata.max_objects,
        )?;
        let mut reducibility = decoded.reducibility.into_iter();
        let mut reducibility_extra = decoded.reducibility_extra.into_iter();
        let mut externs = decoded.externs.into_iter();
        let mut implementations = decoded.implemented_by.into_iter();
        let mut csimps = decoded.csimps.into_iter();
        let mut inline = decoded.inline.into_iter();
        let mut regular_initializers = decoded.initializers.regular.into_iter();
        let mut builtin_initializers = decoded.initializers.builtin.into_iter();
        let mut engine = checked.engine.clone();
        let mut executable_opaques = (*engine.executable_opaques).clone();
        let mut runtime_initializers = (*engine.runtime_initializers).clone();
        let bound = engine.imported_environment.as_ref() == Some(&engine.environment);
        let mut journals = BTreeMap::new();
        // One activation for the whole closure: the registries are read once and
        // kept current, rather than re-read and re-validated before every row.
        let mut activation = R::new(engine.environment.clone());
        use fln_elab::source::scope::simp::defeq as reflexivity;
        let tag_module = roots.first().cloned().unwrap_or_default();
        let mut tag_work = limits.metadata.max_objects;
        let mut tick_tags = || {
            tag_work =
                tag_work
                    .checked_sub(1)
                    .ok_or(fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::SimpSet(
                            fln_elab::source::scope::simp::SimpSetError::Limit,
                        ),
                    ))?;
            Ok(())
        };
        let mut strict_tags = reflexivity::read(activation.environment(), &mut tick_tags)
            .map_err(|error| defeq_error(&tag_module, &reflexivity::journal_name(), error))?;
        let mut backward_tags =
            reflexivity::read_backward(activation.environment(), &mut tick_tags)
                .map_err(|error| defeq_error(&tag_module, &reflexivity::journal_name(), error))?;
        for (&index, report) in order.iter().zip(&mut reports) {
            let before = activation.environment().clone();
            let mut module_instances = BTreeSet::new();
            if report.structures != 0 {
                cancelled!("source-olean/structure");
                let rows = match structures::module(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    report.structures,
                    &mut structure_rows,
                    &mut structure_scopes,
                    &limits,
                    cancellation,
                )? {
                    Outcome::Complete(rows) => rows,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                activation = activation.register_structures(&rows).map_err(|problem| {
                    structures::error(&report.module, &report.module, problem)
                })?;
            }
            for _ in 0..report.classes {
                cancelled!("source-olean/class");
                let row = classes.next().ok_or(SourceOleanImportError::Internal(
                    "class count changed during decode",
                ))?;
                activation = activation
                    .register_class(
                        &row.name,
                        &instances::imported::ClassParameters {
                            out_params: row.out_params,
                            out_level_params: row.out_level_params,
                        },
                    )
                    .map_err(|error| registry_error(&report.module, &row.name, error))?;
            }
            for _ in 0..report.instances {
                cancelled!("source-olean/instance");
                let row = instances.next().ok_or(SourceOleanImportError::Internal(
                    "instance count changed during decode",
                ))?;
                let info = activation
                    .environment()
                    .find(&row.declaration)
                    .ok_or_else(|| {
                        registry_error(
                            &report.module,
                            &row.declaration,
                            InstanceRegistryError::UnknownDeclaration(row.declaration.clone()),
                        )
                    })?;
                let expected = Expr::const_(
                    row.declaration.clone(),
                    info.constant_val()
                        .level_params
                        .iter()
                        .cloned()
                        .map(Level::param)
                        .collect(),
                );
                // The native registry instantiates a declaration at fresh levels.
                // It cannot faithfully replace a specialized/reordered expression.
                if row.value != expected {
                    return Err(SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: row.declaration,
                        reason: "instance value is not its generic declaration",
                    });
                }
                report.scoped_instances += usize::from(row.scope.is_some());
                activation = activation
                    .register_instance(
                        &row.declaration,
                        &instances::imported::InstanceParameters {
                            priority: row.priority,
                            synth_order: row.synth_order,
                            scope: row.scope,
                            keys: row.keys.into_iter().map(instance_key).collect(),
                        },
                    )
                    .map_err(|error| registry_error(&report.module, &row.declaration, error))?;
                module_instances.insert(row.declaration);
            }
            for _ in 0..report.defaults {
                cancelled!("source-olean/default");
                let row = defaults.next().ok_or(SourceOleanImportError::Internal(
                    "default count changed during decode",
                ))?;
                let actual = activation
                    .environment()
                    .find(&row.declaration)
                    .and_then(|info| {
                        instances::instance_telescope(
                            activation.environment(),
                            &info.constant_val().type_,
                        )
                    })
                    .map(|(_, class)| class);
                if actual.as_ref() != Some(&row.class) {
                    return Err(SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: row.declaration,
                        reason: "default instance class does not match its checked type",
                    });
                }
                activation = activation
                    .register_default(&row.declaration, row.priority)
                    .map_err(|error| registry_error(&report.module, &row.declaration, error))?;
            }
            for _ in 0..report.aliases {
                cancelled!("source-olean/alias");
                let row = aliases.next().ok_or(SourceOleanImportError::Internal(
                    "alias count changed during decode",
                ))?;
                activation = activation
                    .register_alias(&row.alias, &row.declaration)
                    .map_err(|error| SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: row.declaration.clone(),
                        reason: match error {
                            fln_elab::aliases::AliasError::UnknownDeclaration(_) => {
                                "an export alias names no admitted declaration"
                            }
                            fln_elab::aliases::AliasError::Limit => "export alias journal limit",
                            fln_elab::aliases::AliasError::Malformed => "malformed export alias",
                        },
                    })?;
            }
            cancelled!("source-olean/namespaces");
            let names: Vec<Name> = namespaces.by_ref().take(report.namespaces).collect();
            if names.len() != report.namespaces {
                return Err(SourceOleanImportError::Internal(
                    "namespace count changed during decode",
                ));
            }
            activation = activation.register_namespaces(&names).map_err(|error| {
                registry_error(&report.module, &metadata::namespace_extension_name(), error)
            })?;
            // One module's tags, recorded together inside its own journal window.
            cancelled!("source-olean/protected");
            let tagged: Vec<Name> = protected.by_ref().take(report.protected).collect();
            if tagged.len() != report.protected {
                return Err(SourceOleanImportError::Internal(
                    "protected count changed during decode",
                ));
            }
            let tagged = filter_inherited_field_protected_tags(
                &report.module,
                tagged,
                activation.environment(),
                &checked.modules[index].decoded.constants,
            )?;
            activation = activation.register_protected(&tagged).map_err(|error| {
                let (declaration, reason) = match error {
                    fln_elab::protected_names::ProtectedError::UnknownDeclaration(name) => {
                        (name, "a protected tag names no admitted declaration")
                    }
                    fln_elab::protected_names::ProtectedError::Duplicate(name) => {
                        (name, "a declaration is tagged protected twice")
                    }
                    fln_elab::protected_names::ProtectedError::Limit => {
                        (report.module.clone(), "protected-declaration journal limit")
                    }
                    fln_elab::protected_names::ProtectedError::Malformed => {
                        (report.module.clone(), "malformed protected declaration")
                    }
                };
                SourceOleanImportError::Metadata {
                    module: report.module.clone(),
                    declaration,
                    reason,
                }
            })?;
            let mut attribute_index = AttributeOwnerIndex {
                constants: &checked.modules[index].decoded.constants,
                max_declarations: limits.check.max_declarations,
                max_entries: limits.metadata.max_entries,
                sorted: None,
            };
            if report.aux_recursors != 0 {
                cancelled!("source-olean/auxiliary-recursor");
                let tagged: Vec<Name> = aux_recursors.by_ref().take(report.aux_recursors).collect();
                if tagged.len() != report.aux_recursors {
                    return Err(SourceOleanImportError::Internal(
                        "auxiliary-recursor count changed during decode",
                    ));
                }
                let mut owners = attribute_index.family(report.aux_recursors)?;
                for declaration in &tagged {
                    cancelled!("source-olean/auxiliary-recursor-owner");
                    owners.validate(activation.environment(), &report.module, declaration)?;
                }
                activation = activation
                    .register_aux_recursors(&tagged)
                    .map_err(|error| auxiliary_error(&report.module, error))?;
            }
            if report.original_const_kinds != 0 {
                cancelled!("source-olean/original-const-kinds");
                let rows: Vec<_> = original_const_kinds
                    .by_ref()
                    .take(report.original_const_kinds)
                    .collect();
                if rows.len() != report.original_const_kinds {
                    return Err(SourceOleanImportError::Internal(
                        "original-const-kind count changed during decode",
                    ));
                }
                let mut owners = attribute_index.family(report.original_const_kinds)?;
                let mut mapped = Vec::with_capacity(rows.len());
                for (row, axioms) in rows {
                    cancelled!("source-olean/original-const-kind-owner");
                    owners.validate_constant_val(
                        activation.environment(),
                        &report.module,
                        &row.declaration,
                    )?;
                    mapped.push(fln_elab::original_const_kinds::OriginalConstKindEntry {
                        declaration: row.declaration,
                        kind: map_original_const_kind(row.kind),
                        axioms,
                    });
                }
                activation = activation
                    .register_original_const_kinds(&mapped)
                    .map_err(|error| original_const_kind_error(&report.module, error))?;
            }
            if report.pp_anonymous_constructor + report.pp_nodot + report.app_unexpanders != 0 {
                cancelled!("source-olean/delaborator-tags");
                let anonymous: Vec<Name> = pp_anonymous_constructor
                    .by_ref()
                    .take(report.pp_anonymous_constructor)
                    .collect();
                let nodot: Vec<Name> = pp_nodot.by_ref().take(report.pp_nodot).collect();
                let unexpanders: Vec<_> = app_unexpanders
                    .by_ref()
                    .take(report.app_unexpanders)
                    .collect();
                if anonymous.len() != report.pp_anonymous_constructor
                    || nodot.len() != report.pp_nodot
                    || unexpanders.len() != report.app_unexpanders
                {
                    return Err(SourceOleanImportError::Internal(
                        "delaborator tag count changed during decode",
                    ));
                }
                // A tag attribute names this module's own declaration; an unexpander's key
                // may be any admitted constant.
                for tagged in [&anonymous, &nodot] {
                    let mut owners = attribute_index.family(tagged.len())?;
                    for declaration in tagged {
                        cancelled!("source-olean/delaborator-tag-owner");
                        owners.validate(activation.environment(), &report.module, declaration)?;
                    }
                }
                use fln_elab::delaborator_tags::DelaboratorTag;
                let tags: Vec<DelaboratorTag> = anonymous
                    .into_iter()
                    .map(DelaboratorTag::AnonymousConstructor)
                    .chain(nodot.into_iter().map(DelaboratorTag::NoDot))
                    .chain(
                        unexpanders
                            .into_iter()
                            .map(|entry| DelaboratorTag::Unexpander {
                                key: entry.key,
                                scope: entry.scope,
                            }),
                    )
                    .collect();
                activation =
                    activation
                        .register_delaborator_tags(&tags)
                        .map_err(|error| {
                            let declaration = match &error {
                        fln_elab::delaborator_tags::DelaboratorTagError::UnknownDeclaration(name)
                        | fln_elab::delaborator_tags::DelaboratorTagError::Duplicate(name) => {
                            name.clone()
                        }
                        _ => report.module.clone(),
                    };
                            SourceOleanImportError::Metadata {
                                module: report.module.clone(),
                                declaration,
                                reason: "a delaborator tag cannot be recorded",
                            }
                        })?;
            }
            for _ in 0..report.coercions {
                cancelled!("source-olean/coercions");
                let row = coercions.next().ok_or(SourceOleanImportError::Internal(
                    "coercion count changed during decode",
                ))?;
                coercion_scopes.validate(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row.declaration,
                )?;
                use fln_elab::delaborator_tags::{CoeFnInfo, CoeFnKind};
                let info = CoeFnInfo {
                    num_args: row.num_args,
                    coercee: row.coercee,
                    kind: match row.kind {
                        metadata::CoeFnKind::Coe => CoeFnKind::Coe,
                        metadata::CoeFnKind::CoeFun => CoeFnKind::CoeFun,
                        metadata::CoeFnKind::CoeSort => CoeFnKind::CoeSort,
                    },
                };
                activation = activation
                    .register_coercions(&[(row.declaration.clone(), info)])
                    .map_err(|error| match error {
                        fln_elab::delaborator_tags::DelaboratorTagError::Limit => {
                            SourceOleanImportError::Limit("coercion delaborator journal")
                        }
                        _ => SourceOleanImportError::Metadata {
                            module: report.module.clone(),
                            declaration: row.declaration,
                            reason: "a coercion registration cannot be recorded",
                        },
                    })?;
            }
            if report.equation_options != 0 {
                let rows: Vec<_> = equation_options
                    .by_ref()
                    .take(report.equation_options)
                    .collect();
                if rows.len() != report.equation_options {
                    return Err(SourceOleanImportError::Internal(
                        "missing equation option rows",
                    ));
                }
                if rows
                    .windows(2)
                    .any(|pair| pair[0].0.quick_cmp(&pair[1].0) != std::cmp::Ordering::Less)
                {
                    return Err(SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: report.module.clone(),
                        reason: "equation option map is not in Lean name search order",
                    });
                }
                let mut owners = attribute_index.family(rows.len())?;
                for (declaration, _) in &rows {
                    cancelled!("source-olean/equation-option-owner");
                    owners.validate(activation.environment(), &report.module, declaration)?;
                }
                activation = activation
                    .register_equation_options(&rows)
                    .map_err(|error| match error {
                        fln_elab::source::scope::simp::SimpSetError::Limit => {
                            SourceOleanImportError::Limit("saved equation options")
                        }
                        _ => SourceOleanImportError::Metadata {
                            module: report.module.clone(),
                            declaration: report.module.clone(),
                            reason: "invalid saved equation options",
                        },
                    })?;
            }
            if report.matcher_infos != 0 {
                let rows: Vec<_> = matcher_infos.by_ref().take(report.matcher_infos).collect();
                if rows.len() != report.matcher_infos {
                    return Err(SourceOleanImportError::Internal(
                        "missing matcher info rows",
                    ));
                }
                let mut owners = attribute_index.family(rows.len())?;
                let mut imported_rows = Vec::new();
                for row in rows {
                    cancelled!("source-olean/matcher-info-owner");
                    owners.validate(activation.environment(), &report.module, &row.matcher)?;
                    let is_safe_defn = matches!(
                        activation.environment().find(&row.matcher),
                        Some(fln_env::constants::ConstantInfo::Defn(defn))
                            if defn.safety == fln_env::constants::DefinitionSafety::Safe
                    );
                    let has_discr_eq = row.discr_h_names.iter().any(Option::is_some);
                    let plain_alts = !row.alt_infos.is_empty()
                        && row.num_discrs > 0
                        && row.alt_infos.iter().all(|alt| {
                            alt.num_overlaps == 0
                                && if has_discr_eq {
                                    !alt.has_unit_thunk
                                } else {
                                    (alt.num_fields == 0) == alt.has_unit_thunk
                                }
                        });
                    if is_safe_defn && plain_alts {
                        imported_rows.push(fln_elab::source::matcher::journal::ImportedRow {
                            matcher: row.matcher,
                            num_params: row.num_params as usize,
                            num_discrs: row.num_discrs as usize,
                            alt_fields: row
                                .alt_infos
                                .into_iter()
                                .map(|alt| alt.num_fields as usize)
                                .collect(),
                            u_elim_pos: row.u_elim_pos.map(|pos| pos as usize),
                        });
                    }
                }
                if !imported_rows.is_empty() {
                    activation =
                        activation
                            .register_matcher_infos(&imported_rows)
                            .map_err(|_| SourceOleanImportError::Metadata {
                                module: report.module.clone(),
                                declaration: report.module.clone(),
                                reason: "invalid imported matcher info metadata",
                            })?;
                }
            }
            if report.syntax_deprecations != 0 {
                cancelled!("source-olean/deprecated-syntax");
                let entries: Vec<_> = syntax_deprecations
                    .by_ref()
                    .take(report.syntax_deprecations)
                    .map(|entry| fln_elab::deprecations::SyntaxDeprecation {
                        kind: entry.kind,
                        text: entry.text,
                        since: entry.since,
                    })
                    .collect();
                if entries.len() != report.syntax_deprecations {
                    return Err(SourceOleanImportError::Internal(
                        "syntax deprecation count changed during decode",
                    ));
                }
                activation = activation.register_syntax_deprecations(&entries).map_err(
                    |error| match error {
                        fln_elab::deprecations::DeprecationError::Limit => {
                            SourceOleanImportError::Limit("syntax deprecation journal")
                        }
                        _ => SourceOleanImportError::Metadata {
                            module: report.module.clone(),
                            declaration: report.module.clone(),
                            reason: "invalid syntax deprecation journal",
                        },
                    },
                )?;
            }
            if report.deprecations != 0 {
                cancelled!("source-olean/deprecations");
                let entries: Vec<_> = deprecations
                    .by_ref()
                    .take(report.deprecations)
                    .map(|entry| fln_elab::deprecations::Deprecation {
                        declaration: entry.declaration,
                        new_name: entry.new_name,
                        text: entry.text,
                        since: entry.since,
                    })
                    .collect();
                if entries.len() != report.deprecations {
                    return Err(SourceOleanImportError::Internal(
                        "deprecation count changed during decode",
                    ));
                }
                // `ParametricAttribute.setParam` sets a parameter only on the module's own
                // declaration.
                let mut owners = attribute_index.family(entries.len())?;
                for entry in &entries {
                    cancelled!("source-olean/deprecation-owner");
                    owners.validate(
                        activation.environment(),
                        &report.module,
                        &entry.declaration,
                    )?;
                }
                activation = activation
                    .register_deprecations(&entries)
                    .map_err(|error| {
                        let declaration = match &error {
                            fln_elab::deprecations::DeprecationError::UnknownDeclaration(name)
                            | fln_elab::deprecations::DeprecationError::Duplicate(name) => {
                                name.clone()
                            }
                            _ => report.module.clone(),
                        };
                        SourceOleanImportError::Metadata {
                            module: report.module.clone(),
                            declaration,
                            reason: "a deprecation cannot be recorded",
                        }
                    })?;
            }
            if report.noncomputable != 0 {
                let mut owners = attribute_index.family(report.noncomputable)?;
                for _ in 0..report.noncomputable {
                    cancelled!("source-olean/noncomputable");
                    let declaration =
                        noncomputable
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "noncomputable count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_noncomputable(&declaration)
                        .map_err(|error| noncomputable_error(&report.module, error))?;
                }
            }
            if report.unbox != 0 {
                let mut owners = attribute_index.family(report.unbox)?;
                for _ in 0..report.unbox {
                    cancelled!("source-olean/unbox");
                    let declaration = unbox.next().ok_or(SourceOleanImportError::Internal(
                        "unbox count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_unbox(&declaration)
                        .map_err(|error| unbox_error(&report.module, error))?;
                }
            }
            if report.never_extract != 0 {
                let mut owners = attribute_index.family(report.never_extract)?;
                for _ in 0..report.never_extract {
                    cancelled!("source-olean/never_extract");
                    let declaration =
                        never_extract
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "never_extract count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_never_extract(&declaration)
                        .map_err(|error| never_extract_error(&report.module, error))?;
                }
            }
            if report.coe_decls != 0 {
                let mut owners = attribute_index.family(report.coe_decls)?;
                for _ in 0..report.coe_decls {
                    cancelled!("source-olean/coe_decl");
                    let declaration = coe_decls.next().ok_or(SourceOleanImportError::Internal(
                        "coe_decl count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_coe_decl(&declaration)
                        .map_err(|error| coe_decl_error(&report.module, error))?;
                }
            }
            if report.tagged_returns != 0 {
                let mut owners = attribute_index.family(report.tagged_returns)?;
                for _ in 0..report.tagged_returns {
                    cancelled!("source-olean/tagged_return");
                    let declaration =
                        tagged_returns
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "tagged_return count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_tagged_return(&declaration)
                        .map_err(|error| tagged_return_error(&report.module, error))?;
                }
            }
            let mut module_computed_fields = Vec::new();
            module_computed_fields
                .try_reserve_exact(report.computed_fields)
                .map_err(|_| {
                    SourceOleanImportError::Limit("computed-field recovery ownership allocation")
                })?;
            if report.computed_fields != 0 {
                let mut owners = attribute_index.family(report.computed_fields)?;
                for _ in 0..report.computed_fields {
                    cancelled!("source-olean/computed-field");
                    let declaration =
                        computed_fields
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "computed-field count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_computed_field(&declaration)
                        .map_err(|error| computed_field_error(&report.module, error))?;
                    module_computed_fields.push(declaration);
                }
            }
            if report.match_patterns != 0 {
                let mut owners = attribute_index.family(report.match_patterns)?;
                for _ in 0..report.match_patterns {
                    cancelled!("source-olean/match-pattern");
                    let declaration =
                        match_patterns
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "match-pattern count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    activation = activation
                        .register_match_pattern(&declaration)
                        .map_err(|error| match_pattern_error(&report.module, error))?;
                }
            }
            if report.defeq != 0 {
                let mut owners = attribute_index.family(report.defeq)?;
                for _ in 0..report.defeq {
                    cancelled!("source-olean/defeq");
                    let declaration = defeq.next().ok_or(SourceOleanImportError::Internal(
                        "defeq count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    if strict_tags.insert(declaration.clone()) {
                        activation = activation
                            .register_defeq(&declaration)
                            .map_err(|error| defeq_error(&report.module, &declaration, error))?;
                        backward_tags.insert(declaration);
                    }
                }
            }
            if report.backward_defeq != 0 {
                let mut owners = attribute_index.family(report.backward_defeq)?;
                for _ in 0..report.backward_defeq {
                    cancelled!("source-olean/backward-defeq");
                    let declaration =
                        backward_defeq
                            .next()
                            .ok_or(SourceOleanImportError::Internal(
                                "backward-defeq count changed during decode",
                            ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    if backward_tags.insert(declaration.clone()) {
                        activation = activation
                            .register_backward_defeq(&declaration)
                            .map_err(|error| defeq_error(&report.module, &declaration, error))?;
                    }
                }
            }
            for _ in 0..report.reducibility {
                cancelled!("source-olean/reducibility");
                let row = reducibility.next().ok_or(SourceOleanImportError::Internal(
                    "reducibility count changed during decode",
                ))?;
                activation = activation
                    .register_reducibility(&row.declaration, reducibility_status(row.status))
                    .map_err(|error| SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: row.declaration.clone(),
                        reason: match error {
                            fln_elab::reducibility::ReducibilityError::UnknownDeclaration(_) => {
                                "a reducibility status names no admitted declaration"
                            }
                            fln_elab::reducibility::ReducibilityError::Limit => {
                                "reducibility journal limit"
                            }
                            fln_elab::reducibility::ReducibilityError::Malformed
                            | fln_elab::reducibility::ReducibilityError::Instances(_) => {
                                "malformed reducibility status"
                            }
                        },
                    })?;
            }
            for _ in 0..report.reducibility_extra {
                cancelled!("source-olean/reducibility-extra");
                let row = reducibility_extra
                    .next()
                    .ok_or(SourceOleanImportError::Internal(
                        "reducibility extra count changed during decode",
                    ))?;
                if row.scope.is_some() {
                    return Err(SourceOleanImportError::Metadata {
                        module: report.module.clone(),
                        declaration: row.declaration,
                        reason: "scoped reducibility overrides are not supported",
                    });
                }
                reducibility_scopes.validate(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row.declaration,
                )?;
                activation = activation
                    .register_reducibility(&row.declaration, reducibility_status(row.status))
                    .map_err(|error| {
                        reducibility::error(&report.module, &row.declaration, error)
                    })?;
            }
            // Restore the same absent-attribute defaults as source admission:
            // ordinary non-partial definitions and Abbrev-hinted helpers need
            // known semireducible defaults; data instances keep their separate
            // implicit-reducibility effect. Abbrev hints alone do not imply a
            // reducible attribute. Markers cannot override explicit core or
            // extra entries already activated above.
            for constant in &checked.modules[index].decoded.constants {
                cancelled!("source-olean/reducibility-default");
                if let ConstantInfo::Defn(definition) = constant
                    && (definition.hints == fln_env::constants::ReducibilityHints::Abbrev
                        || (definition.safety != DefinitionSafety::Partial
                            && !module_instances.contains(&definition.base.name)))
                    && activation.environment().find(&definition.base.name) == Some(constant)
                {
                    activation = activation
                        .register_reducibility_default(&definition.base.name)
                        .map_err(|error| {
                            reducibility::error(&report.module, &definition.base.name, error)
                        })?;
                }
            }
            // Header validation observes the module's imported reducibility policies.
            for _ in 0..report.symms {
                cancelled!("source-olean/symm");
                let row = symms.next().ok_or(SourceOleanImportError::Internal(
                    "symmetry count changed during decode",
                ))?;
                symm_scopes.validate_row(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row,
                )?;
                activation = activation
                    .register_symm(fln_elab::symm::SymmEntry {
                        lemma: fln_elab::symm::SymmLemma {
                            declaration: row.declaration,
                            keys: row.keys.into_iter().map(instance_key).collect(),
                        },
                        namespace: row.scope,
                    })
                    .map_err(|error| symm::error(&report.module, error))?;
            }
            for _ in 0..report.exts {
                cancelled!("source-olean/ext");
                let row = exts.next().ok_or(SourceOleanImportError::Internal(
                    "extensionality count changed during decode",
                ))?;
                ext_scopes.validate_row(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row,
                )?;
                activation = activation
                    .register_ext(fln_elab::ext::ExtEntry {
                        lemma: fln_elab::ext::ExtLemma {
                            declaration: row.declaration,
                            priority: row.priority,
                            keys: row.keys.into_iter().map(instance_key).collect(),
                        },
                        namespace: row.scope,
                    })
                    .map_err(|error| ext::error(&report.module, error))?;
            }
            for _ in 0..report.congrs {
                cancelled!("source-olean/congr");
                let row = congrs.next().ok_or(SourceOleanImportError::Internal(
                    "congruence count changed during decode",
                ))?;
                congr_scopes.validate_row(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row,
                )?;
                let entry = fln_elab::source::scope::congr::infer_imported_entry(
                    activation.environment(),
                    &row.theorem_name,
                    &row.fun_name,
                    &row.hypotheses_pos,
                    row.priority,
                    limits.check.admission.kernel,
                )
                .map_err(|err| {
                    if matches!(
                        err,
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::ResourceLimit
                        )
                    ) {
                        SourceOleanImportError::Limit("congruence metadata validation")
                    } else {
                        SourceOleanImportError::Metadata {
                            module: report.module.clone(),
                            declaration: row.theorem_name.clone(),
                            reason: "congruence metadata does not match checked theorem type",
                        }
                    }
                })?;
                activation = activation
                    .register_congr(fln_elab::congr::StoredCongrEntry {
                        entry,
                        namespace: row.scope,
                    })
                    .map_err(|error| congr::error(&report.module, error))?;
            }
            for _ in 0..report.custom_eliminators {
                cancelled!("source-olean/custom-eliminator");
                let row = custom_eliminators
                    .next()
                    .ok_or(SourceOleanImportError::Internal(
                        "custom-eliminator count changed during decode",
                    ))?;
                custom_eliminator_scopes.validate_row(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row,
                )?;
                activation = activation
                    .register_custom_eliminator(
                        fln_elab::custom_eliminators::CustomEliminatorEntry {
                            eliminator: fln_elab::custom_eliminators::CustomEliminator {
                                induction: row.induction,
                                type_names: row.type_names,
                                elim_name: row.elim_name,
                            },
                            namespace: row.scope,
                        },
                    )
                    .map_err(|error| custom_eliminators::error(&report.module, error))?;
            }
            // Validate captured patterns only after this module's class,
            // structure and reducibility metadata is available. Retain the
            // stored normalized patterns and symbol order; importing is not a
            // new source registration under a later environment.
            let mut native_grind = Vec::new();
            for _ in 0..report.grind_entries {
                cancelled!("source-olean/grind-pattern");
                let row = grind_patterns
                    .next()
                    .ok_or(SourceOleanImportError::Internal(
                        "grind entry count changed during activation",
                    ))?;
                let Some(row) = row else { continue };
                grind_scopes.validate_row(
                    &checked,
                    &self.environment,
                    activation.environment(),
                    index,
                    &row,
                )?;
                let native = match fln_elab::source::grind_patterns::import_captured(
                    activation.environment(),
                    limits.check.admission.kernel,
                    &row.declaration,
                    &row.proof,
                    row.num_params,
                    &row.patterns,
                    &row.symbols,
                ) {
                    Ok(native) => native,
                    Err(fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::GrindPattern(
                            fln_elab::grind_patterns::GrindPatternError::Unsupported(_),
                        ),
                    )) => {
                        // A valid foreign user rule can exceed native matching
                        // coverage. Keep the import usable and disclose the
                        // dormant row; explicit usr selection cannot find it.
                        report.grind_patterns -= 1;
                        report.deferred_grind += 1;
                        let name = Name::from_components(metadata::GRIND_EXTENSION.split('.'));
                        if !report.uninterpreted.contains(&name) {
                            report.uninterpreted.push(name);
                        }
                        continue;
                    }
                    Err(error) => return Err(grind::error(&report.module, error)),
                };
                native_grind.try_reserve(1).map_err(|_| {
                    SourceOleanImportError::Limit("native grind-pattern activation allocation")
                })?;
                native_grind.push(native);
            }
            if !native_grind.is_empty() {
                activation =
                    activation
                        .register_grind_patterns(&native_grind)
                        .map_err(|error| {
                            grind::error(
                                &report.module,
                                fln_elab::source::grind_patterns::registry_error(error),
                            )
                        })?;
            }
            // Like symmetry headers, eliminator headers observe this module's
            // reducibility policies. The two tag identities stay independent.
            for (kind, count) in [
                (
                    fln_elab::eliminator_tags::TagKind::ElabAsElim,
                    report.elab_as_elim,
                ),
                (
                    fln_elab::eliminator_tags::TagKind::SparseCasesOn,
                    report.sparse_cases_on,
                ),
            ] {
                if count == 0 {
                    continue;
                }
                let mut owners = attribute_index.family(count)?;
                let rows = match kind {
                    fln_elab::eliminator_tags::TagKind::ElabAsElim => &mut elab_as_elim,
                    fln_elab::eliminator_tags::TagKind::SparseCasesOn => &mut sparse_cases_on,
                };
                let mut names = Vec::with_capacity(count);
                for _ in 0..count {
                    cancelled!("source-olean/eliminator-tags");
                    let declaration = rows.next().ok_or(SourceOleanImportError::Internal(
                        "eliminator tag count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &declaration)?;
                    names.push(declaration);
                }
                activation =
                    activation
                        .register_eliminator_tags(kind, &names)
                        .map_err(|error| SourceOleanImportError::EliminatorTags {
                            module: report.module.clone(),
                            error,
                        })?;
            }
            if report.externs != 0 {
                cancelled!("source-olean/extern-owner-index");
                let mut owners = attribute_index.family(report.externs)?;
                for _ in 0..report.externs {
                    cancelled!("source-olean/extern");
                    let row = externs.next().ok_or(SourceOleanImportError::Internal(
                        "extern count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &row.declaration)?;
                    activation = activation
                        .register_extern(
                            &row.declaration,
                            row.entries.into_iter().map(extern_entry).collect(),
                        )
                        .map_err(|error| extern_error(&report.module, &row.declaration, error))?;
                }
            }
            if report.implemented_by != 0 {
                cancelled!("source-olean/implemented-by-owner-index");
                let mut owners = attribute_index.family(report.implemented_by)?;
                for _ in 0..report.implemented_by {
                    cancelled!("source-olean/implemented-by");
                    let row = implementations
                        .next()
                        .ok_or(SourceOleanImportError::Internal(
                            "implemented_by count changed during decode",
                        ))?;
                    owners.validate(activation.environment(), &report.module, &row.declaration)?;
                    implementation_scopes.validate(
                        &checked,
                        &self.environment,
                        activation.environment(),
                        index,
                        &row,
                    )?;
                    activation = activation
                        .register_implemented_by(&row.declaration, &row.implementation)
                        .map_err(|error| {
                            implemented_by::error(&report.module, &row.declaration, error)
                        })?;
                }
            }
            if report.csimps != 0 {
                for _ in 0..report.csimps {
                    cancelled!("source-olean/csimp");
                    let row = csimps.next().ok_or(SourceOleanImportError::Internal(
                        "csimp count changed during decode",
                    ))?;
                    csimp_scopes.validate_row(
                        &checked,
                        &self.environment,
                        activation.environment(),
                        index,
                        &row,
                    )?;
                    if row.scope.is_none() {
                        activation = activation
                            .register_imported_csimp(&row.thm_name)
                            .map_err(|error| csimp::error(&report.module, &row.thm_name, error))?;
                    }
                }
            }
            // Enumeration attributes, like parametric ones, can be set only in the
            // declaring module (Lean/Attributes.lean, registerEnumAttributes), so each
            // `macro_inline` row must name this module's own checked declaration.
            let mut computed_inline = BTreeMap::new();
            if report.inline != 0 {
                cancelled!("source-olean/inline-owner-index");
                let mut owners = attribute_index.family(report.inline)?;
                for _ in 0..report.inline {
                    cancelled!("source-olean/inline");
                    let row = inline.next().ok_or(SourceOleanImportError::Internal(
                        "inline attribute count changed during decode",
                    ))?;
                    if !module_computed_fields.is_empty() {
                        owners.validate(
                            activation.environment(),
                            &report.module,
                            &row.declaration,
                        )?;
                        computed_inline.insert(row.declaration.clone(), row.kind);
                    } else if row.kind == metadata::InlineKind::MacroInline {
                        owners.validate(
                            activation.environment(),
                            &report.module,
                            &row.declaration,
                        )?;
                    }
                    if row.kind != metadata::InlineKind::MacroInline {
                        continue;
                    }
                    use fln_elab::macro_inline::MacroInlineError;
                    let reason = |error| match error {
                        MacroInlineError::Limit => "macro_inline journal limit",
                        MacroInlineError::NotADefinition(_) => {
                            "a macro_inline tag names no non-mutual definition"
                        }
                        _ => "a macro_inline tag cannot be recorded",
                    };
                    activation =
                        activation
                            .register_macro_inline(&row.declaration)
                            .map_err(|error| SourceOleanImportError::Metadata {
                                module: report.module.clone(),
                                declaration: row.declaration.clone(),
                                reason: reason(error),
                            })?;
                }
            }
            if !module_computed_fields.is_empty() {
                cancelled!("source-olean/computed-field-recovery");
                activation = match computed_fields::activate(
                    activation,
                    &report.module,
                    &module_computed_fields,
                    &computed_inline,
                    limits.check.admission.kernel,
                    &mut computed_work_left,
                    &mut computed_families_left,
                )? {
                    Outcome::Complete(activation) => activation,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            }
            // Parametric attributes export their complete journal in the private
            // part (Lean/Attributes.lean, registerParametricAttribute). Capture
            // required that part for a module-system artifact, so absence here
            // means no initializer, not a filtered public view. Each entry must
            // belong to this module; a sibling cannot change another global's
            // executable interpretation through forged initialization metadata.
            for (count, rows) in [
                (report.regular_initializers, &mut regular_initializers),
                (report.builtin_initializers, &mut builtin_initializers),
            ] {
                if count == 0 {
                    continue;
                }
                let mut owners = attribute_index.family(count)?;
                for _ in 0..count {
                    cancelled!("source-olean/initializer");
                    let row = rows.next().ok_or(SourceOleanImportError::Internal(
                        "initializer count changed during decode",
                    ))?;
                    owners.validate(activation.environment(), &report.module, &row.declaration)?;
                    validate_initializer(activation.environment(), &report.module, &row)?;
                    if row.initializer.is_some() {
                        runtime_initializers.insert(row.declaration);
                    }
                }
            }
            for constant in &checked.modules[index].decoded.constants {
                cancelled!("source-olean/opaque-value");
                if let ConstantInfo::Opaque(opaque) = constant
                    && !opaque.is_unsafe
                    && !runtime_initializers.contains(&opaque.base.name)
                    && activation.environment().find(&opaque.base.name) == Some(constant)
                {
                    executable_opaques.insert(opaque.base.name.clone());
                }
            }
            journals.insert(
                report.module.clone(),
                (before, activation.environment().clone()),
            );
        }
        engine.environment = activation.finish().map_err(|problem| {
            if problem == InstanceRegistryError::Limit {
                SourceOleanImportError::Limit("activated registry readback")
            } else {
                SourceOleanImportError::Internal(
                    "the activated registries disagree with their kept state",
                )
            }
        })?;
        // Validate the complete graph once. A later registration can introduce
        // a cycle through an earlier module; no partial activation escapes it.
        implemented_by::validate_journal(&engine.environment)?;
        csimp::validate_journal(&engine.environment)?;
        fln_elab::aux_recursors::AuxRecursors::read(&engine.environment)
            .map_err(|error| auxiliary_error(&roots.first().cloned().unwrap_or_default(), error))?;
        fln_elab::original_const_kinds::OriginalConstKinds::read(&engine.environment).map_err(
            |error| original_const_kind_error(&roots.first().cloned().unwrap_or_default(), error),
        )?;
        fln_elab::noncomputable::read(&engine.environment).map_err(|error| {
            noncomputable_error(&roots.first().cloned().unwrap_or_default(), error)
        })?;
        fln_elab::unbox::read(&engine.environment)
            .map_err(|error| unbox_error(&roots.first().cloned().unwrap_or_default(), error))?;
        fln_elab::never_extract::read(&engine.environment).map_err(|error| {
            never_extract_error(&roots.first().cloned().unwrap_or_default(), error)
        })?;
        fln_elab::coe_decl::read(&engine.environment)
            .map_err(|error| coe_decl_error(&roots.first().cloned().unwrap_or_default(), error))?;
        fln_elab::externs::tagged_return::read(&engine.environment).map_err(|error| {
            tagged_return_error(&roots.first().cloned().unwrap_or_default(), error)
        })?;
        fln_elab::computed_fields::tags::read_tags(&engine.environment).map_err(|error| {
            computed_field_error(&roots.first().cloned().unwrap_or_default(), error)
        })?;
        fln_elab::match_pattern::read(&engine.environment).map_err(|error| {
            match_pattern_error(&roots.first().cloned().unwrap_or_default(), error)
        })?;
        fln_elab::symm::read(&engine.environment)
            .map_err(|error| symm::error(&roots.first().cloned().unwrap_or_default(), error))?;
        fln_elab::ext::read(&engine.environment)
            .map_err(|error| ext::error(&roots.first().cloned().unwrap_or_default(), error))?;
        fln_elab::congr::read(&engine.environment)
            .map_err(|error| congr::error(&roots.first().cloned().unwrap_or_default(), error))?;
        for kind in [
            fln_elab::eliminator_tags::TagKind::ElabAsElim,
            fln_elab::eliminator_tags::TagKind::SparseCasesOn,
        ] {
            fln_elab::eliminator_tags::read(&engine.environment, kind).map_err(|error| {
                SourceOleanImportError::EliminatorTags {
                    module: roots.first().cloned().unwrap_or_default(),
                    error,
                }
            })?;
        }
        fln_elab::macro_inline::read(&engine.environment).map_err(|_| {
            SourceOleanImportError::Metadata {
                module: roots.first().cloned().unwrap_or_default(),
                declaration: roots.first().cloned().unwrap_or_default(),
                reason: "the macro_inline journal cannot be read back",
            }
        })?;
        fln_elab::delaborator_tags::DelaboratorTags::read(&engine.environment).map_err(|_| {
            SourceOleanImportError::Metadata {
                module: roots.first().cloned().unwrap_or_default(),
                declaration: roots.first().cloned().unwrap_or_default(),
                reason: "the delaborator tag journal cannot be read back",
            }
        })?;
        fln_elab::namespaces::read(&engine.environment).map_err(|error| {
            registry_error(
                &roots.first().cloned().unwrap_or_default(),
                &metadata::namespace_extension_name(),
                error,
            )
        })?;
        fln_elab::records::imported::ImportedStructures::read(&engine.environment).map_err(
            |problem| {
                structures::error(
                    &roots.first().cloned().unwrap_or_default(),
                    &roots.first().cloned().unwrap_or_default(),
                    problem,
                )
            },
        )?;
        if structure_rows.next().is_some()
            || classes.next().is_some()
            || instances.next().is_some()
            || defaults.next().is_some()
            || aliases.next().is_some()
            || namespaces.next().is_some()
            || protected.next().is_some()
            || aux_recursors.next().is_some()
            || original_const_kinds.next().is_some()
            || elab_as_elim.next().is_some()
            || sparse_cases_on.next().is_some()
            || noncomputable.next().is_some()
            || unbox.next().is_some()
            || never_extract.next().is_some()
            || coe_decls.next().is_some()
            || tagged_returns.next().is_some()
            || computed_fields.next().is_some()
            || computed_families_left != 0
            || match_patterns.next().is_some()
            || symms.next().is_some()
            || exts.next().is_some()
            || custom_eliminators.next().is_some()
            || defeq.next().is_some()
            || backward_defeq.next().is_some()
            || pp_anonymous_constructor.next().is_some()
            || pp_nodot.next().is_some()
            || app_unexpanders.next().is_some()
            || coercions.next().is_some()
            || deprecations.next().is_some()
            || syntax_deprecations.next().is_some()
            || equation_options.next().is_some()
            || matcher_infos.next().is_some()
            || reducibility.next().is_some()
            || reducibility_extra.next().is_some()
            || externs.next().is_some()
            || implementations.next().is_some()
            || csimps.next().is_some()
            || inline.next().is_some()
            || regular_initializers.next().is_some()
            || builtin_initializers.next().is_some()
        {
            return Err(SourceOleanImportError::Internal(
                "decoded metadata escaped its module inventory",
            ));
        }
        // Simp is an independent journal. Preserve the kept registrar and add
        // each module's ordered simp suffix to its retained replay snapshots.
        engine.environment = match (simp::Replay {
            checked: &checked,
            origin: &self.environment,
            order: &order,
            limits: &limits,
            cancellation,
        })
        .activate(&engine.environment, simp_rows, &mut reports, &mut journals)?
        {
            Outcome::Complete(environment) => environment,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        engine.environment = match (simp::Replay {
            checked: &checked,
            origin: &self.environment,
            order: &order,
            limits: &limits,
            cancellation,
        })
        .activate_named(
            &engine.environment,
            named_simp_rows,
            &mut reports,
            &mut journals,
        )? {
            Outcome::Complete(environment) => environment,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        engine.environment = match (meta::Replay {
            checked: &checked,
            order: &order,
            limits: &limits,
            cancellation,
        })
        .activate(&engine.environment, meta_rows, &reports, &mut journals)?
        {
            Outcome::Complete(environment) => environment,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        cancelled!("source-olean/before-publication");
        engine.executable_opaques = std::sync::Arc::new(executable_opaques);
        engine.runtime_initializers = std::sync::Arc::new(runtime_initializers);
        // Adding metadata changes the logical root, but not the declarations
        // represented by the retained independent-checker projection.
        if bound {
            engine.imported_environment = Some(engine.environment.clone());
        }
        let result_logical_root = engine.logical_root(options);
        let mut contexts =
            super::contexts::ImportContexts::capture(self, &engine, &checked, &order, journals);
        contexts.retain_public(exported, public_contexts, &checked, limits.check)?;
        cancelled!("source-olean/after-context-capture");
        Ok(Outcome::Complete(SourceOleanImport {
            macro_journals,
            parser_journals,
            parser_selection: BTreeSet::new(),
            engine,
            checked,
            result_logical_root,
            modules: reports,
            contexts,
            base_image_module_owners: Default::default(),
            reflexivity,
        }))
    }
}

/// Lean 4's `elabStructure` (`DeclModifiers.lean:applyVisibility`) calls
/// `addProtected` on an inherited-field default override (e.g.
/// `protected div := DivInvMonoid.div'`), recording `Struct.field` in
/// `protectedExt` even though only `Struct.field._default` (or `._autoParam`)
/// is admitted; `TagDeclarationExtension.isTagged` treats non-existent names
/// as untagged on import. Filter only verified inherited-field default tags
/// owned by this module; every other missing name still fails closed.
fn filter_inherited_field_protected_tags(
    module: &Name,
    tagged: Vec<Name>,
    environment: &Environment,
    module_constants: &[ConstantInfo],
) -> Result<Vec<Name>> {
    if tagged.iter().all(|name| environment.contains(name)) {
        return Ok(tagged);
    }
    let mut seen_phantom = BTreeSet::new();
    let mut kept = Vec::with_capacity(tagged.len());
    for name in tagged {
        if environment.contains(&name) {
            kept.push(name);
            continue;
        }
        let default_name = Name::str(name.clone(), "_default");
        let autoparam_name = Name::str(name.clone(), "_autoParam");
        let parent = name.parent();
        let is_inherited_field_override = !name.is_anonymous()
            && !parent.is_anonymous()
            && environment.contains(&parent)
            && (environment.contains(&default_name) || environment.contains(&autoparam_name))
            && module_constants.iter().any(|constant| {
                let cname = constant.name();
                cname == &default_name || cname == &autoparam_name
            });
        if is_inherited_field_override {
            if !seen_phantom.insert(name.clone()) {
                return Err(SourceOleanImportError::Metadata {
                    module: module.clone(),
                    declaration: name,
                    reason: "a declaration is tagged protected twice",
                });
            }
            continue;
        }
        kept.push(name);
    }
    Ok(kept)
}

/// Read only the public module headers and import graph. Whole-input and per-file
/// byte bounds apply before any payload capture; declaration decoding and every
/// council check remain on the ordinary admission path.
fn metadata_modules(
    inputs: &[OleanModuleInput<'_>],
    limits: OleanCheckLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<Vec<MetadataModule>>> {
    let check = || -> std::result::Result<Outcome<Vec<MetadataModule>>, OleanCheckError> {
        if inputs.is_empty() {
            return Err(OleanCheckError::EmptyModuleSet);
        }
        if inputs.len() > limits.max_modules {
            return Err(OleanCheckError::ModuleLimit {
                observed: inputs.len(),
                limit: limits.max_modules,
            });
        }
        let mut total_bytes = 0usize;
        let mut names = BTreeSet::new();
        for input in inputs {
            for bytes in [
                Some(input.artifact),
                input.server_artifact,
                input.private_artifact,
            ]
            .into_iter()
            .flatten()
            {
                total_bytes = total_bytes.checked_add(bytes.len()).ok_or(
                    OleanCheckError::TotalBytesLimit {
                        observed: usize::MAX,
                        limit: limits.max_total_bytes,
                    },
                )?;
            }
            if total_bytes > limits.max_total_bytes {
                return Err(OleanCheckError::TotalBytesLimit {
                    observed: total_bytes,
                    limit: limits.max_total_bytes,
                });
            }
            if !names.insert(input.name) {
                return Err(OleanCheckError::DuplicateModule {
                    module: input.name.clone(),
                });
            }
        }
        let mut modules = Vec::new();
        for input in inputs {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-olean/metadata-header",
                )));
            }
            let read = || -> std::result::Result<OleanModuleData, OleanDecodeError> {
                let bytes = [
                    Some(input.artifact),
                    input.server_artifact,
                    input.private_artifact,
                ]
                .into_iter()
                .flatten()
                .map(<[u8]>::len)
                .sum::<usize>();
                if bytes > limits.decode.max_bytes {
                    return Err(OleanDecodeError::ArtifactTooLarge {
                        bytes,
                        limit: limits.decode.max_bytes,
                    });
                }
                let view = OleanView::parse(input.artifact)?;
                fln_olean::pin::check_pinned_header(input.artifact).map_err(|mismatch| {
                    OleanDecodeError::HeaderNotPinned {
                        part: None,
                        mismatch,
                    }
                })?;
                Ok(view.module_data(limits.decode.module)?)
            };
            let module = read().map_err(|error| OleanCheckError::ModuleDecode {
                module: input.name.clone(),
                error,
            })?;
            if module.is_module {
                if input.server_artifact.is_none() || input.private_artifact.is_none() {
                    return Err(OleanCheckError::MissingCompanionParts {
                        module: Some(input.name.clone()),
                        missing_server: input.server_artifact.is_none(),
                        missing_private: input.private_artifact.is_none(),
                    });
                }
            } else if input.server_artifact.is_some() || input.private_artifact.is_some() {
                return Err(OleanCheckError::Decode(
                    OleanDecodeError::UnexpectedCompanionParts,
                ));
            }
            modules.push(MetadataModule {
                name: input.name.clone(),
                is_module: module.is_module,
                imports: module.imports,
            });
        }
        Ok(Outcome::Complete(modules))
    };
    check().map_err(|error| SourceOleanImportError::Check(Box::new(error)))
}

/// Selected payloads and exact counts for every other extension, in replay
/// order. A wave holds at most `read_jobs` modules; consuming or dropping the
/// iterator never captures a later wave speculatively. The caller can therefore
/// stop on cancellation or an aggregate limit before reading the whole closure.
fn capture_modules(
    modules: &[MetadataModule],
    order: &[usize],
    inputs: &BTreeMap<&Name, &OleanModuleInput<'_>>,
    limits: &SourceOleanImportLimits,
    retained: &BTreeSet<Name>,
    public: bool,
) -> impl Iterator<Item = Result<Vec<SelectedExtensionBlock>>> {
    let capture = move |index: usize| -> Result<Vec<SelectedExtensionBlock>> {
        let module = &modules[index];
        let input = inputs
            .get(&module.name)
            .ok_or(SourceOleanImportError::Internal(
                "preflight module lost its artifact",
            ))?;
        let view = if module.is_module && !public {
            let (Some(server), Some(private)) = (input.server_artifact, input.private_artifact)
            else {
                return Err(SourceOleanImportError::Internal(
                    "preflight module lost its companions",
                ));
            };
            OleanView::parse_with_dependencies(private, &[input.artifact, server])
        } else {
            OleanView::parse(input.artifact)
        }
        .map_err(|error| SourceOleanImportError::Capture {
            module: module.name.clone(),
            error,
        })?;
        view.selected_extension_payloads(limits.capture, limits.max_capture_bytes, |name| {
            retained.contains(name)
        })
        .map_err(|error| SourceOleanImportError::Capture {
            module: module.name.clone(),
            error,
        })
    };
    capture_batches(order, limits.read_jobs, capture)
}

/// Bound retained results as well as active workers. A whole-closure result
/// vector would retain every opaque payload even on the serial path.
fn capture_batches<T: Send>(
    order: &[usize],
    jobs: OleanFrontierJobs,
    capture: impl Fn(usize) -> T + Sync,
) -> impl Iterator<Item = T> {
    order.chunks(jobs.threads.get()).flat_map(move |batch| {
        if batch.len() <= 1 {
            return batch
                .iter()
                .map(|&index| capture(index))
                .collect::<Vec<_>>();
        }
        let mut slots: Vec<Option<T>> = batch.iter().map(|_| None).collect();
        std::thread::scope(|scope| {
            // Count the caller as one reader. A failed thread reservation
            // leaves that slot and the remaining suffix for serial capture.
            let (first, rest) = slots.split_at_mut(1);
            for (slot, &index) in rest.iter_mut().zip(&batch[1..]) {
                let capture = &capture;
                let mut worker = std::thread::Builder::new();
                if jobs.worker_stack_bytes != 0 {
                    worker = worker.stack_size(jobs.worker_stack_bytes);
                }
                if worker
                    .spawn_scoped(scope, move || *slot = Some(capture(index)))
                    .is_err()
                {
                    break;
                }
            }
            first[0] = Some(capture(batch[0]));
        });
        slots
            .into_iter()
            .zip(batch)
            .map(|(slot, &index)| slot.unwrap_or_else(|| capture(index)))
            .collect()
    })
}

/// Who makes a closure's metadata registrations. Production makes them through one
/// [`instances::imported::ImportActivation`]; the tests also make them one call at a
/// time through the per-call functions, and require the same environment.
trait Registrar: Sized {
    fn new(env: Environment) -> Self;
    fn environment(&self) -> &Environment;
    fn register_class(
        self,
        class: &Name,
        parameters: &instances::imported::ClassParameters,
    ) -> std::result::Result<Self, InstanceRegistryError>;
    fn register_instance(
        self,
        declaration: &Name,
        parameters: &instances::imported::InstanceParameters,
    ) -> std::result::Result<Self, InstanceRegistryError>;
    fn register_default(
        self,
        declaration: &Name,
        priority: u32,
    ) -> std::result::Result<Self, InstanceRegistryError>;
    fn register_alias(
        self,
        alias: &Name,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::aliases::AliasError>;
    fn register_namespaces(
        self,
        names: &[Name],
    ) -> std::result::Result<Self, InstanceRegistryError>;
    fn register_protected(
        self,
        declarations: &[Name],
    ) -> std::result::Result<Self, fln_elab::protected_names::ProtectedError>;
    fn register_aux_recursors(
        self,
        declarations: &[Name],
    ) -> std::result::Result<Self, fln_elab::aux_recursors::AuxRecursorError>;
    fn register_original_const_kinds(
        self,
        entries: &[fln_elab::original_const_kinds::OriginalConstKindEntry],
    ) -> std::result::Result<Self, fln_elab::original_const_kinds::OriginalConstKindError>;
    fn register_delaborator_tags(
        self,
        tags: &[fln_elab::delaborator_tags::DelaboratorTag],
    ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError>;
    fn register_coercions(
        self,
        rows: &[(Name, fln_elab::delaborator_tags::CoeFnInfo)],
    ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError>;
    fn register_equation_options(
        self,
        rows: &[(Name, fln_core::options::EquationOptions)],
    ) -> std::result::Result<Self, fln_elab::source::scope::simp::SimpSetError>;
    fn register_matcher_infos(
        self,
        rows: &[fln_elab::source::matcher::journal::ImportedRow],
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError>;
    fn register_deprecations(
        self,
        entries: &[fln_elab::deprecations::Deprecation],
    ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError>;
    fn register_syntax_deprecations(
        self,
        entries: &[fln_elab::deprecations::SyntaxDeprecation],
    ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError>;
    fn register_noncomputable(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::noncomputable::NoncomputableError>;
    fn register_eliminator_tags(
        self,
        kind: fln_elab::eliminator_tags::TagKind,
        names: &[Name],
    ) -> std::result::Result<Self, fln_elab::eliminator_tags::EliminatorTagError>;
    fn register_unbox(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::unbox::UnboxError>;
    fn register_never_extract(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::never_extract::NeverExtractError>;
    fn register_coe_decl(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::coe_decl::CoeDeclError>;
    fn register_tagged_return(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::externs::tagged_return::Error>;
    fn register_computed_field(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError>;
    fn register_match_pattern(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::match_pattern::MatchPatternError>;
    fn register_symm(
        self,
        entry: fln_elab::symm::SymmEntry,
    ) -> std::result::Result<Self, fln_elab::symm::SymmRegistryError>;
    fn register_ext(
        self,
        entry: fln_elab::ext::ExtEntry,
    ) -> std::result::Result<Self, fln_elab::ext::ExtRegistryError>;
    fn register_congr(
        self,
        entry: fln_elab::congr::StoredCongrEntry,
    ) -> std::result::Result<Self, fln_elab::congr::CongrRegistryError>;
    fn register_custom_eliminator(
        self,
        entry: fln_elab::custom_eliminators::CustomEliminatorEntry,
    ) -> std::result::Result<Self, fln_elab::custom_eliminators::CustomEliminatorError>;
    fn register_grind_patterns(
        self,
        rows: &[fln_elab::grind_patterns::GrindPattern],
    ) -> std::result::Result<Self, fln_elab::grind_patterns::GrindPatternError>;
    fn register_defeq(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError>;
    fn register_backward_defeq(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError>;
    fn register_reducibility(
        self,
        declaration: &Name,
        status: fln_elab::reducibility::Reducibility,
    ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError>;
    fn register_reducibility_default(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError>;
    fn register_extern(
        self,
        declaration: &Name,
        entries: Vec<fln_elab::externs::ExternEntry>,
    ) -> std::result::Result<Self, fln_elab::externs::ExternError>;
    fn register_implemented_by(
        self,
        declaration: &Name,
        implementation: &Name,
    ) -> std::result::Result<Self, fln_elab::implemented_by::ImplementedByError>;
    fn register_imported_csimp(
        self,
        proof: &Name,
    ) -> std::result::Result<Self, fln_elab::csimp::Error>;
    fn recover_computed_family(
        self,
        family: &Name,
        fields: &[Name],
        inline_fields: &[Name],
        kernel: fln_kernel::verdict::Budget,
        budget: fln_elab::records::RecordBudget,
    ) -> std::result::Result<(Self, bool), fln_elab::computed_fields::ComputedFieldError>;
    fn register_macro_inline(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::macro_inline::MacroInlineError>;
    fn register_structures(
        self,
        rows: &[fln_elab::records::imported::StructureEntry],
    ) -> std::result::Result<Self, fln_elab::records::RecordError>;
    fn finish(self) -> std::result::Result<Environment, InstanceRegistryError>;
}

impl Registrar for instances::imported::ImportActivation {
    fn new(env: Environment) -> Self {
        Self::new(env)
    }
    fn environment(&self) -> &Environment {
        self.environment()
    }
    fn register_class(
        self,
        class: &Name,
        parameters: &instances::imported::ClassParameters,
    ) -> std::result::Result<Self, InstanceRegistryError> {
        self.register_class(class, parameters)
    }
    fn register_instance(
        self,
        declaration: &Name,
        parameters: &instances::imported::InstanceParameters,
    ) -> std::result::Result<Self, InstanceRegistryError> {
        self.register_instance(declaration, parameters)
    }
    fn register_default(
        self,
        declaration: &Name,
        priority: u32,
    ) -> std::result::Result<Self, InstanceRegistryError> {
        self.register_default(declaration, priority)
    }
    fn register_alias(
        self,
        alias: &Name,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::aliases::AliasError> {
        self.register_alias(alias, declaration)
    }
    fn register_protected(
        self,
        declarations: &[Name],
    ) -> std::result::Result<Self, fln_elab::protected_names::ProtectedError> {
        self.register_protected(declarations)
    }
    fn register_namespaces(
        self,
        names: &[Name],
    ) -> std::result::Result<Self, InstanceRegistryError> {
        self.register_namespaces(names)
    }
    fn register_aux_recursors(
        self,
        declarations: &[Name],
    ) -> std::result::Result<Self, fln_elab::aux_recursors::AuxRecursorError> {
        self.register_aux_recursors(declarations)
    }
    fn register_original_const_kinds(
        self,
        entries: &[fln_elab::original_const_kinds::OriginalConstKindEntry],
    ) -> std::result::Result<Self, fln_elab::original_const_kinds::OriginalConstKindError> {
        self.register_original_const_kinds(entries)
    }
    fn register_delaborator_tags(
        self,
        tags: &[fln_elab::delaborator_tags::DelaboratorTag],
    ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError> {
        self.register_delaborator_tags(tags)
    }
    fn register_coercions(
        self,
        rows: &[(Name, fln_elab::delaborator_tags::CoeFnInfo)],
    ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError> {
        self.register_coercions(rows)
    }
    fn register_equation_options(
        self,
        rows: &[(Name, fln_core::options::EquationOptions)],
    ) -> std::result::Result<Self, fln_elab::source::scope::simp::SimpSetError> {
        self.register_equation_options(rows)
    }
    fn register_matcher_infos(
        self,
        rows: &[fln_elab::source::matcher::journal::ImportedRow],
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
        self.register_matcher_infos(rows)
    }
    fn register_deprecations(
        self,
        entries: &[fln_elab::deprecations::Deprecation],
    ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError> {
        self.register_deprecations(entries)
    }
    fn register_syntax_deprecations(
        self,
        entries: &[fln_elab::deprecations::SyntaxDeprecation],
    ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError> {
        self.register_syntax_deprecations(entries)
    }
    fn register_noncomputable(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::noncomputable::NoncomputableError> {
        self.register_noncomputable(declaration)
    }
    fn register_eliminator_tags(
        self,
        kind: fln_elab::eliminator_tags::TagKind,
        names: &[Name],
    ) -> std::result::Result<Self, fln_elab::eliminator_tags::EliminatorTagError> {
        self.register_eliminator_tags(kind, names)
    }
    fn register_unbox(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::unbox::UnboxError> {
        self.register_unbox(declaration)
    }
    fn register_never_extract(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::never_extract::NeverExtractError> {
        self.register_never_extract(declaration)
    }
    fn register_coe_decl(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::coe_decl::CoeDeclError> {
        self.register_coe_decl(declaration)
    }
    fn register_tagged_return(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::externs::tagged_return::Error> {
        self.register_tagged_return(declaration)
    }
    fn register_computed_field(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
        self.register_computed_field(declaration)
    }
    fn register_match_pattern(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::match_pattern::MatchPatternError> {
        self.register_match_pattern(declaration)
    }
    fn register_symm(
        self,
        entry: fln_elab::symm::SymmEntry,
    ) -> std::result::Result<Self, fln_elab::symm::SymmRegistryError> {
        self.register_symm(entry)
    }
    fn register_ext(
        self,
        entry: fln_elab::ext::ExtEntry,
    ) -> std::result::Result<Self, fln_elab::ext::ExtRegistryError> {
        self.register_ext(entry)
    }
    fn register_congr(
        self,
        entry: fln_elab::congr::StoredCongrEntry,
    ) -> std::result::Result<Self, fln_elab::congr::CongrRegistryError> {
        self.register_congr(entry)
    }
    fn register_custom_eliminator(
        self,
        entry: fln_elab::custom_eliminators::CustomEliminatorEntry,
    ) -> std::result::Result<Self, fln_elab::custom_eliminators::CustomEliminatorError> {
        self.register_custom_eliminator(entry)
    }
    fn register_grind_patterns(
        self,
        rows: &[fln_elab::grind_patterns::GrindPattern],
    ) -> std::result::Result<Self, fln_elab::grind_patterns::GrindPatternError> {
        self.register_grind_patterns(rows)
    }
    fn register_defeq(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
        self.register_defeq(declaration)
    }
    fn register_backward_defeq(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
        self.register_backward_defeq(declaration)
    }
    fn register_reducibility(
        self,
        declaration: &Name,
        status: fln_elab::reducibility::Reducibility,
    ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError> {
        self.register_reducibility(declaration, status)
    }
    fn register_reducibility_default(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError> {
        self.register_reducibility_default(declaration)
    }
    fn register_extern(
        self,
        declaration: &Name,
        entries: Vec<fln_elab::externs::ExternEntry>,
    ) -> std::result::Result<Self, fln_elab::externs::ExternError> {
        self.register_extern(declaration, entries)
    }
    fn register_implemented_by(
        self,
        declaration: &Name,
        implementation: &Name,
    ) -> std::result::Result<Self, fln_elab::implemented_by::ImplementedByError> {
        self.register_implemented_by(declaration, implementation)
    }
    fn register_imported_csimp(
        self,
        proof: &Name,
    ) -> std::result::Result<Self, fln_elab::csimp::Error> {
        self.register_imported_csimp(proof)
    }
    fn register_macro_inline(
        self,
        declaration: &Name,
    ) -> std::result::Result<Self, fln_elab::macro_inline::MacroInlineError> {
        self.register_macro_inline(declaration)
    }
    fn recover_computed_family(
        self,
        family: &Name,
        fields: &[Name],
        inline_fields: &[Name],
        kernel: fln_kernel::verdict::Budget,
        budget: fln_elab::records::RecordBudget,
    ) -> std::result::Result<(Self, bool), fln_elab::computed_fields::ComputedFieldError> {
        self.recover_computed_family(family, fields, inline_fields, kernel, budget)
    }
    fn register_structures(
        self,
        rows: &[fln_elab::records::imported::StructureEntry],
    ) -> std::result::Result<Self, fln_elab::records::RecordError> {
        self.register_structures(rows)
    }
    fn finish(self) -> std::result::Result<Environment, InstanceRegistryError> {
        self.finish()
    }
}

/// A decoded stored `DiscrTree.Key` as the native instance index holds it.
fn instance_key(key: metadata::DiscrTreeKey) -> instances::discr_tree::Key {
    use instances::discr_tree::Key;
    use metadata::DiscrTreeKey;
    match key {
        DiscrTreeKey::Star => Key::Star,
        DiscrTreeKey::Other => Key::Other,
        DiscrTreeKey::Lit(literal) => Key::Lit(literal),
        DiscrTreeKey::FVar(name, arity) => Key::FVar(fln_core::expr::FVarId(name), arity),
        DiscrTreeKey::Const(name, arity) => Key::Const(name, arity),
        DiscrTreeKey::Arrow => Key::Arrow,
        DiscrTreeKey::Proj(name, field, arity) => Key::Proj(name, field, arity),
    }
}

/// The decoded olean status as the elaborator's.
pub(crate) fn reducibility_status(
    status: metadata::ReducibilityStatus,
) -> fln_elab::reducibility::Reducibility {
    use fln_elab::reducibility::Reducibility;
    match status {
        metadata::ReducibilityStatus::Reducible => Reducibility::Reducible,
        metadata::ReducibilityStatus::Semireducible => Reducibility::Semireducible,
        metadata::ReducibilityStatus::Irreducible => Reducibility::Irreducible,
        metadata::ReducibilityStatus::ImplicitReducible => Reducibility::ImplicitReducible,
        metadata::ReducibilityStatus::InstanceReducible => Reducibility::InstanceReducible,
    }
}

fn defeq_error(
    module: &Name,
    declaration: &Name,
    error: fln_elab::NatDefinitionElabError,
) -> SourceOleanImportError {
    if matches!(
        error,
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::SimpSet(
                fln_elab::source::scope::simp::SimpSetError::Limit
            ) | fln_elab::source::SourceInferenceError::ResourceLimit
        )
    ) {
        return SourceOleanImportError::Limit("native reflexivity journal");
    }
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: declaration.clone(),
        reason: "reflexivity tag cannot be recorded",
    }
}

/// One replay of one module. Build the immutable index at the first family,
/// keeping each family's duplicate set and checks against the active environment local.
struct AttributeOwnerIndex<'a> {
    constants: &'a [ConstantInfo],
    max_declarations: usize,
    max_entries: usize,
    sorted: Option<Vec<&'a ConstantInfo>>,
}

impl AttributeOwnerIndex<'_> {
    fn family(&mut self, rows: usize) -> Result<AttributeOwners<'_>> {
        AttributeOwners::check_limits(
            self.constants.len(),
            rows,
            self.max_declarations,
            self.max_entries,
        )?;
        let declarations = match &mut self.sorted {
            Some(sorted) => sorted,
            slot @ None => slot.insert(AttributeOwners::index(self.constants)?),
        };
        AttributeOwners::from_index(Cow::Borrowed(declarations), rows)
    }
}

/// Parametric attributes cannot be applied to an imported declaration at the pin.
/// Retain the exact checked owner, rather than accepting any ambient name that
/// happens to have the expected spelling. Both allocations are bounded before
/// construction; the index exists only for a module with selected attribute rows.
struct AttributeOwners<'a> {
    declarations: Cow<'a, [&'a ConstantInfo]>,
    seen: HashSet<Name>,
}

impl<'a> AttributeOwners<'a> {
    fn new(
        constants: &'a [ConstantInfo],
        rows: usize,
        max_declarations: usize,
        max_entries: usize,
    ) -> Result<Self> {
        Self::check_limits(constants.len(), rows, max_declarations, max_entries)?;
        Self::from_index(Cow::Owned(Self::index(constants)?), rows)
    }

    fn check_limits(
        declarations: usize,
        rows: usize,
        max_declarations: usize,
        max_entries: usize,
    ) -> Result<()> {
        if declarations > max_declarations {
            return Err(SourceOleanImportError::Limit(
                "attribute declaration ownership index",
            ));
        }
        if rows > max_entries {
            return Err(SourceOleanImportError::Limit("attribute ownership rows"));
        }
        Ok(())
    }

    fn index(constants: &'a [ConstantInfo]) -> Result<Vec<&'a ConstantInfo>> {
        let mut declarations = Vec::new();
        declarations
            .try_reserve_exact(constants.len())
            .map_err(|_| {
                SourceOleanImportError::Limit("attribute declaration ownership allocation")
            })?;
        declarations.extend(constants.iter());
        declarations.sort_unstable_by(|left, right| {
            left.constant_val().name.cmp(&right.constant_val().name)
        });
        if declarations
            .windows(2)
            .any(|pair| pair[0].constant_val().name == pair[1].constant_val().name)
        {
            return Err(SourceOleanImportError::Internal(
                "checked module repeats an attribute owner declaration",
            ));
        }
        Ok(declarations)
    }

    fn from_index(declarations: Cow<'a, [&'a ConstantInfo]>, rows: usize) -> Result<Self> {
        let mut seen = HashSet::new();
        seen.try_reserve(rows)
            .map_err(|_| SourceOleanImportError::Limit("attribute ownership allocation"))?;
        Ok(Self { declarations, seen })
    }

    fn validate(&mut self, env: &Environment, module: &Name, declaration: &Name) -> Result<()> {
        let error = |reason| SourceOleanImportError::Metadata {
            module: module.clone(),
            declaration: declaration.clone(),
            reason,
        };
        let position = self
            .declarations
            .binary_search_by(|info| info.constant_val().name.cmp(declaration))
            .map_err(|_| {
                error("an attribute does not belong to this module's checked declarations")
            })?;
        if env.find(declaration) != Some(self.declarations[position]) {
            return Err(error(
                "an attribute owner differs from its active admitted declaration",
            ));
        }
        if !self.seen.insert(declaration.clone()) {
            return Err(error("duplicate attribute for one module declaration"));
        }
        Ok(())
    }

    /// Variant of [`Self::validate`] for metadata (such as
    /// `Lean.privateConstKindsExt`) recorded on public `Axiom` headers whose
    /// active admitted constant in `env` may be upgraded to the full private
    /// `Thm`/`Defn` (or realized in an earlier module with identical
    /// `ConstantVal`: name, level parameters, and type).
    fn validate_constant_val(
        &mut self,
        env: &Environment,
        module: &Name,
        declaration: &Name,
    ) -> Result<()> {
        let error = |reason| SourceOleanImportError::Metadata {
            module: module.clone(),
            declaration: declaration.clone(),
            reason,
        };
        let position = self
            .declarations
            .binary_search_by(|info| info.constant_val().name.cmp(declaration))
            .map_err(|_| {
                error("an attribute does not belong to this module's checked declarations")
            })?;
        let Some(active) = env.find(declaration) else {
            return Err(error(
                "an attribute owner differs from its active admitted declaration",
            ));
        };
        if active.constant_val() != self.declarations[position].constant_val() {
            return Err(error(
                "an attribute owner differs from its active admitted declaration",
            ));
        }
        if !self.seen.insert(declaration.clone()) {
            return Err(error("duplicate attribute for one module declaration"));
        }
        Ok(())
    }
}

/// Match the pin's exact `IO T` / `IO Unit` attribute contract without reducing
/// any body or running an action (Lean/Compiler/InitAttr.lean, getParam).
fn validate_initializer(
    env: &Environment,
    module: &Name,
    row: &fln_olean::initializers::InitEntry,
) -> Result<()> {
    fn io_argument(type_: &Expr) -> Option<&Expr> {
        if let ExprNode::App { f, a } = type_.node()
            && let ExprNode::Const { name, .. } = f.node()
            && *name == Name::from_components(["IO"])
        {
            Some(a)
        } else {
            None
        }
    }
    let error = |reason| SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: row.declaration.clone(),
        reason,
    };
    let owner = env
        .find(&row.declaration)
        .ok_or_else(|| error("an initialized declaration is not admitted"))?;
    if let Some(initializer) = &row.initializer {
        let action = env.find(initializer).ok_or_else(|| {
            error("an initializer names no admitted declaration")
        })?;
        if io_argument(&action.constant_val().type_) != Some(&owner.constant_val().type_) {
            return Err(error("an initializer must have type IO of its declaration's exact type"));
        }
    } else if !io_argument(&owner.constant_val().type_).is_some_and(|type_| {
        matches!(type_.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["Unit"]))
    }) {
        return Err(error("an anonymous initialization action must have type IO Unit"));
    }
    Ok(())
}

fn extern_entry(entry: metadata::ExternEntry) -> fln_elab::externs::ExternEntry {
    use fln_elab::externs::ExternEntry;
    match entry {
        metadata::ExternEntry::Adhoc { backend } => ExternEntry::Adhoc { backend },
        metadata::ExternEntry::Inline { backend, pattern } => {
            ExternEntry::Inline { backend, pattern }
        }
        metadata::ExternEntry::Standard { backend, symbol } => {
            ExternEntry::Standard { backend, symbol }
        }
        metadata::ExternEntry::Opaque => ExternEntry::Opaque,
    }
}

fn extern_error(
    module: &Name,
    declaration: &Name,
    error: fln_elab::externs::ExternError,
) -> SourceOleanImportError {
    use fln_elab::externs::ExternError;
    let reason = match error {
        ExternError::Limit => return SourceOleanImportError::Limit("extern attribute journal"),
        ExternError::UnknownDeclaration(_) => "an extern attribute names no admitted declaration",
        ExternError::Malformed => "malformed extern attribute journal",
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: declaration.clone(),
        reason,
    }
}

fn auxiliary_error(
    module: &Name,
    error: fln_elab::aux_recursors::AuxRecursorError,
) -> SourceOleanImportError {
    use fln_elab::aux_recursors::AuxRecursorError;
    let (declaration, reason) = match error {
        AuxRecursorError::Limit => {
            return SourceOleanImportError::Limit("auxiliary-recursor journal");
        }
        AuxRecursorError::UnknownDeclaration(name) => {
            (name, "an auxiliary tag names no admitted declaration")
        }
        AuxRecursorError::NotDefinition(name) => (name, "an auxiliary tag names a non-definition"),
        AuxRecursorError::Duplicate(name) => (
            name,
            "a definition is tagged as an auxiliary recursor twice",
        ),
        AuxRecursorError::Malformed => (module.clone(), "malformed auxiliary-recursor journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

/// Both tables of a module are sorted alike; the second one has every exported declaration.
fn behind_the_erased(
    erased: &mut [(metadata::OriginalConstKindEntry, Option<Arc<[Name]>>)],
    exported: Vec<metadata::ExportedAxiomsEntry>,
) {
    let mut exported = exported.into_iter().peekable();
    for (row, axioms) in erased {
        let earlier =
            |other: &metadata::ExportedAxiomsEntry| other.declaration.quick_lt(&row.declaration);
        while exported.next_if(earlier).is_some() {}
        *axioms = exported
            .next_if(|other| other.declaration == row.declaration)
            .map(|other| other.axioms.into());
    }
}

fn map_original_const_kind(
    kind: fln_olean::source_extensions::OriginalConstKind,
) -> fln_elab::original_const_kinds::OriginalConstKind {
    use fln_elab::original_const_kinds::OriginalConstKind as ElabKind;
    use fln_olean::source_extensions::OriginalConstKind as OleanKind;
    match kind {
        OleanKind::Defn => ElabKind::Defn,
        OleanKind::Thm => ElabKind::Thm,
        OleanKind::Axiom => ElabKind::Axiom,
        OleanKind::Opaque => ElabKind::Opaque,
        OleanKind::Quot => ElabKind::Quot,
        OleanKind::Induct => ElabKind::Induct,
        OleanKind::Ctor => ElabKind::Ctor,
        OleanKind::Recursor => ElabKind::Recursor,
    }
}

fn original_const_kind_error(
    module: &Name,
    error: fln_elab::original_const_kinds::OriginalConstKindError,
) -> SourceOleanImportError {
    use fln_elab::original_const_kinds::OriginalConstKindError;
    let (declaration, reason) = match error {
        OriginalConstKindError::Limit => {
            return SourceOleanImportError::Limit("original-const-kind journal");
        }
        OriginalConstKindError::UnknownDeclaration(name) => (
            name,
            "an original-const-kind entry names no admitted declaration",
        ),
        OriginalConstKindError::Duplicate(name) => (
            name,
            "a declaration has duplicate original-const-kind entries",
        ),
        OriginalConstKindError::ConflictingKind(name) => (
            name,
            "a declaration has conflicting original-const-kind entries across modules",
        ),
        OriginalConstKindError::Malformed => {
            (module.clone(), "malformed original-const-kind journal")
        }
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn match_pattern_error(
    module: &Name,
    error: fln_elab::match_pattern::MatchPatternError,
) -> SourceOleanImportError {
    use fln_elab::match_pattern::MatchPatternError;
    let (declaration, reason) = match error {
        MatchPatternError::Limit => {
            return SourceOleanImportError::Limit("match-pattern journal");
        }
        MatchPatternError::UnknownDeclaration(name) => {
            (name, "a match-pattern tag names no admitted declaration")
        }
        MatchPatternError::NotDefinition(name) => {
            (name, "a match-pattern tag names no exposed definition")
        }
        MatchPatternError::Malformed => (module.clone(), "malformed match-pattern journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn noncomputable_error(
    module: &Name,
    error: fln_elab::noncomputable::NoncomputableError,
) -> SourceOleanImportError {
    use fln_elab::noncomputable::NoncomputableError;
    let (declaration, reason) = match error {
        NoncomputableError::Limit => return SourceOleanImportError::Limit("noncomputable journal"),
        NoncomputableError::UnknownDeclaration(name) => {
            (name, "a noncomputable tag names no admitted declaration")
        }
        NoncomputableError::Duplicate(name) => {
            (name, "a declaration is tagged noncomputable twice")
        }
        NoncomputableError::Malformed => (module.clone(), "malformed noncomputable journal"),
        NoncomputableError::CompilerEquation { theorem, reason } => (theorem, reason),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn registry_error(
    module: &Name,
    declaration: &Name,
    error: InstanceRegistryError,
) -> SourceOleanImportError {
    SourceOleanImportError::Registry {
        module: module.clone(),
        declaration: declaration.clone(),
        error,
    }
}

fn never_extract_error(
    module: &Name,
    error: fln_elab::never_extract::NeverExtractError,
) -> SourceOleanImportError {
    use fln_elab::never_extract::NeverExtractError;
    let (declaration, reason) = match error {
        NeverExtractError::Limit => return SourceOleanImportError::Limit("never_extract journal"),
        NeverExtractError::UnknownDeclaration(name) => {
            (name, "a never_extract tag names no admitted declaration")
        }
        NeverExtractError::Malformed => (module.clone(), "malformed never_extract journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn coe_decl_error(
    module: &Name,
    error: fln_elab::coe_decl::CoeDeclError,
) -> SourceOleanImportError {
    use fln_elab::coe_decl::CoeDeclError;
    let (declaration, reason) = match error {
        CoeDeclError::Limit => return SourceOleanImportError::Limit("coe_decl journal"),
        CoeDeclError::UnknownDeclaration(name) => {
            (name, "a coe_decl tag names no admitted declaration")
        }
        CoeDeclError::Malformed => (module.clone(), "malformed coe_decl journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn tagged_return_error(
    module: &Name,
    error: fln_elab::externs::tagged_return::Error,
) -> SourceOleanImportError {
    use fln_elab::externs::tagged_return::Error;
    let (declaration, reason) = match error {
        Error::Limit => return SourceOleanImportError::Limit("tagged_return journal"),
        Error::UnknownDeclaration(name) => {
            (name, "a tagged_return tag names no admitted declaration")
        }
        Error::Malformed => (module.clone(), "malformed tagged_return journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

fn computed_field_error(
    module: &Name,
    error: fln_elab::NatDefinitionElabError,
) -> SourceOleanImportError {
    if matches!(
        error,
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::ResourceLimit
        )
    ) {
        return SourceOleanImportError::Limit("computed-field journal");
    }
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: module.clone(),
        reason: "a computed-field tag requires an admitted safe definition and a valid journal",
    }
}

fn unbox_error(module: &Name, error: fln_elab::unbox::UnboxError) -> SourceOleanImportError {
    use fln_elab::unbox::UnboxError;
    let (declaration, reason) = match error {
        UnboxError::Limit => return SourceOleanImportError::Limit("unbox journal"),
        UnboxError::UnknownDeclaration(name) => {
            (name, "an unbox tag names no admitted declaration")
        }
        UnboxError::NotInductive(name) => (name, "an unbox tag requires an inductive type"),
        UnboxError::RecursiveInductive(name) => {
            (name, "an unbox tag requires a nonrecursive inductive type")
        }
        UnboxError::Malformed => (module.clone(), "malformed unbox journal"),
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration,
        reason,
    }
}

/// Import-order postorder, with each shared dependency replayed once. A caller
/// cannot smuggle unrelated module metadata in through an oversized input set.
pub(super) fn replay_order<'a>(
    modules: impl Iterator<Item = (&'a Name, &'a [OleanModuleImport])>,
    roots: &[Name],
) -> Result<Vec<usize>> {
    let modules: Vec<_> = modules.collect();
    let indices: BTreeMap<_, _> = modules
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (*name, i))
        .collect();
    let mut colors = vec![0u8; modules.len()];
    let mut order = Vec::new();
    for root in roots {
        let &index = indices
            .get(root)
            .ok_or_else(|| SourceOleanImportError::MissingRoot(root.clone()))?;
        if colors[index] == 2 {
            continue;
        }
        colors[index] = 1;
        let mut stack = vec![(index, 0usize)];
        while let Some((index, next)) = stack.last_mut() {
            if let Some(import) = modules[*index].1.get(*next) {
                *next += 1;
                let &dependency = indices.get(&import.module).ok_or_else(|| {
                    SourceOleanImportError::Check(Box::new(OleanCheckError::MissingModuleImports {
                        module: modules[*index].0.clone(),
                        imports: modules[*index]
                            .1
                            .iter()
                            .filter(|import| !indices.contains_key(&import.module))
                            .map(|import| import.module.clone())
                            .collect(),
                    }))
                })?;
                match colors[dependency] {
                    0 => {
                        colors[dependency] = 1;
                        stack.push((dependency, 0));
                    }
                    1 => {
                        return Err(SourceOleanImportError::Check(Box::new(
                            OleanCheckError::ModuleImportCycle {
                                modules: stack
                                    .iter()
                                    .skip_while(|(index, _)| *index != dependency)
                                    .map(|(index, _)| modules[*index].0.clone())
                                    .collect(),
                            },
                        )));
                    }
                    _ => {}
                }
            } else {
                colors[*index] = 2;
                order.push(*index);
                stack.pop();
            }
        }
    }
    if order.len() != modules.len() {
        let index =
            colors
                .iter()
                .position(|color| *color != 2)
                .ok_or(SourceOleanImportError::Internal(
                    "module order count mismatch",
                ))?;
        return Err(SourceOleanImportError::UnreachableModule(
            modules[index].0.clone(),
        ));
    }
    Ok(order)
}

#[cfg(test)]
#[path = "imported/extern_tests.rs"]
mod extern_tests;

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use std::num::NonZeroUsize;

    /// The `.olean` kernel depth budget's stack, as `check-source` gives it.
    const STACK: usize = 64 * 1024 * 1024;

    pub(in crate::source_check::modules) fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    pub(in crate::source_check::modules) fn pinned_lib() -> Option<std::path::PathBuf> {
        let lib = std::env::var_os("FLN_REFERENCE_LIB")
            .map(std::path::PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|home| {
                    std::path::PathBuf::from(home)
                        .join(".elan/toolchains")
                        .join(format!("leanprover--lean4---{OLEAN_PIN_TAG}"))
                        .join("lib/lean")
                })
            })
            .filter(|lib| lib.join("Init/Prelude.olean").is_file());
        assert!(
            lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
        );
        lib
    }

    /// Each module of `roots`' closure with its exported, server and private
    /// parts, in discovery order, read as data from the pinned toolchain.
    pub(in crate::source_check::modules) fn closure(
        lib: &std::path::Path,
        roots: &[&str],
    ) -> Vec<(Name, [Vec<u8>; 3])> {
        let mut pending: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        let mut seen = BTreeSet::new();
        let mut loaded = Vec::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let base = lib.join(name.to_display_string().replace('.', "/"));
            let parts = ["olean", "olean.server", "olean.private"]
                .map(|extension| std::fs::read(base.with_extension(extension)).unwrap_or_default());
            assert!(!parts[0].is_empty(), "{} has no .olean", base.display());
            let imports = olean_module_imports(&parts[0], OleanDecodeLimits::new(parts[0].len()))
                .expect("a pinned module's imports decode");
            pending.extend(imports);
            loaded.push((name, parts));
        }
        loaded
    }

    pub(in crate::source_check::modules) fn inputs(
        closure: &[(Name, [Vec<u8>; 3])],
    ) -> Vec<OleanModuleInput<'_>> {
        closure
            .iter()
            .map(|(name, [exported, server, private])| OleanModuleInput {
                name,
                artifact: exported,
                server_artifact: (!server.is_empty()).then_some(server.as_slice()),
                private_artifact: (!private.is_empty()).then_some(private.as_slice()),
            })
            .collect()
    }

    pub(in crate::source_check::modules) fn limits(threads: usize) -> SourceOleanImportLimits {
        let jobs = OleanFrontierJobs {
            threads: NonZeroUsize::new(threads).expect("a positive thread count"),
            worker_stack_bytes: STACK,
        };
        SourceOleanImportLimits {
            jobs,
            read_jobs: jobs,
            ..SourceOleanImportLimits::new(OleanCheckLimits::new(
                1 << 30,
                Budget::for_stack_bytes(STACK),
            ))
        }
    }

    fn import(
        inputs: &[OleanModuleInput<'_>],
        roots: &[Name],
        limits: SourceOleanImportLimits,
    ) -> Result<Outcome<SourceOleanImport>> {
        Engine::from_environment(Environment::new()).import_olean_modules_for_source(
            inputs,
            roots,
            &KVMap::new(),
            limits,
        )
    }

    /// Run on a stack the `.olean` kernel budget is calibrated for, as the
    /// front doors do.
    pub(in crate::source_check::modules) fn on_import_stack<T: Send>(
        body: impl FnOnce() -> T + Send,
    ) -> T {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, body)
                .expect("spawn the import thread")
                .join()
                .expect("the import thread does not panic")
        })
    }

    fn namespace_fixture(imports: &[Name], namespaces: &[Name], declaration: bool) -> Vec<u8> {
        use fln_env::constants::{ConstantVal, DefinitionVal, ReducibilityHints};
        use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
        let imports: Vec<_> = imports
            .iter()
            .map(|module| OleanModuleImport {
                module: module.clone(),
                import_all: false,
                is_exported: false,
                is_meta: false,
            })
            .collect();
        let constants: Vec<_> = declaration
            .then(|| {
                ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: n("sortAlias"),
                        level_params: vec![],
                        type_: Expr::sort(Level::one()),
                    },
                    value: Expr::sort(Level::zero()),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![n("sortAlias")],
                })
            })
            .into_iter()
            .collect();
        encode_module_with_source_metadata(
            OleanModuleWriteInput {
                is_module: false,
                imports: &imports,
                constants: &constants,
                extra_const_names: &[],
            },
            &SourceMetadata {
                namespaces: namespaces.to_vec(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                githash: OLEAN_PIN_COMMIT,
                base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
            },
            OleanWriteBudget::default(),
        )
        .unwrap()
        .bytes
    }

    #[test]
    fn attribute_families_share_only_the_checked_declaration_index() {
        on_import_stack(|| {
            let module = n("Owner");
            let name = n("sortAlias");
            let artifacts = [(
                module.clone(),
                [namespace_fixture(&[], &[], true), vec![], vec![]],
            )];
            let imported = import(
                &inputs(&artifacts),
                std::slice::from_ref(&module),
                limits(1),
            )
            .unwrap()
            .into_complete()
            .unwrap();
            let env = imported.engine.environment();
            let constants = &imported.checked.modules[0].decoded.constants;
            let mut index = AttributeOwnerIndex {
                constants,
                max_declarations: 1,
                max_entries: 2,
                sorted: None,
            };
            assert!(matches!(
                index.family(3),
                Err(SourceOleanImportError::Limit("attribute ownership rows"))
            ));
            assert!(index.sorted.is_none());
            let mut first = index.family(2).unwrap();
            first.validate(env, &module, &name).unwrap();
            assert!(matches!(
                first.validate(env, &module, &name),
                Err(SourceOleanImportError::Metadata {
                    reason: "duplicate attribute for one module declaration",
                    ..
                })
            ));
            let sorted_address = first.declarations.as_ptr().addr();
            drop(first);
            assert!(matches!(
                index.family(3),
                Err(SourceOleanImportError::Limit("attribute ownership rows"))
            ));
            let mut second = index.family(1).unwrap();
            assert_eq!(second.declarations.as_ptr().addr(), sorted_address);
            second.validate(env, &module, &name).unwrap();

            let headers = [ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: constants[0].constant_val().clone(),
                is_unsafe: false,
            })];
            let mut public = AttributeOwnerIndex {
                constants: &headers,
                max_declarations: 1,
                max_entries: 1,
                sorted: None,
            };
            public
                .family(1)
                .unwrap()
                .validate_constant_val(env, &module, &name)
                .unwrap();
            assert!(matches!(
                public.family(1).unwrap().validate(env, &module, &name),
                Err(SourceOleanImportError::Metadata {
                    reason: "an attribute owner differs from its active admitted declaration",
                    ..
                })
            ));
        });
    }

    #[test]
    fn coercion_registrations_require_the_recording_modules_actual_import_closure() {
        use fln_olean::source_extensions::{CoeEntry, CoeFnKind};
        use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};

        on_import_stack(|| {
            let base = n("Base");
            let registration = n("Registration");
            let base_bytes = namespace_fixture(&[], &[], true);
            let encode = |dependency: bool| {
                let imports: Vec<_> = dependency
                    .then(|| OleanModuleImport {
                        module: base.clone(),
                        import_all: false,
                        is_exported: false,
                        is_meta: false,
                    })
                    .into_iter()
                    .collect();
                encode_module_with_source_metadata(
                    OleanModuleWriteInput {
                        is_module: false,
                        imports: &imports,
                        constants: &[],
                        extra_const_names: &[],
                    },
                    &SourceMetadata {
                        // Explicit registerCoercion info need not be inferred
                        // from the target's telescope at the pin.
                        coercions: vec![CoeEntry {
                            declaration: n("sortAlias"),
                            num_args: 1,
                            coercee: 0,
                            kind: CoeFnKind::Coe,
                        }],
                        ..SourceMetadata::default()
                    },
                    OleanWriteHeader {
                        version: OLEAN_ACCEPTED_VERSIONS[0],
                        flags: 1,
                        lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                        githash: OLEAN_PIN_COMMIT,
                        base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
                    },
                    OleanWriteBudget::default(),
                )
                .unwrap()
                .bytes
            };
            let initial = Engine::from_environment(Environment::new());
            let initial_root = initial.logical_root(&KVMap::new());
            for dependency in [true, false] {
                let bytes = encode(dependency);
                let result = initial.import_olean_modules_for_source(
                    &[
                        OleanModuleInput {
                            name: &base,
                            artifact: &base_bytes,
                            server_artifact: None,
                            private_artifact: None,
                        },
                        OleanModuleInput {
                            name: &registration,
                            artifact: &bytes,
                            server_artifact: None,
                            private_artifact: None,
                        },
                    ],
                    &[base.clone(), registration.clone()],
                    &KVMap::new(),
                    limits(1),
                );
                if dependency {
                    let imported = result.unwrap().into_complete().unwrap();
                    assert!(
                        fln_elab::delaborator_tags::DelaboratorTags::read(
                            imported.engine.environment()
                        )
                        .unwrap()
                        .coercion(&n("sortAlias"))
                        .is_some()
                    );
                } else {
                    match result.unwrap_err() {
                        SourceOleanImportError::Metadata {
                            module,
                            declaration,
                            reason,
                        } => {
                            assert_eq!(module, registration);
                            assert_eq!(declaration, n("sortAlias"));
                            assert_eq!(
                                reason,
                                "a coercion registration is outside this module's checked import closure"
                            );
                        }
                        error => panic!("unexpected coercion import error: {error:?}"),
                    }
                }
                assert_eq!(initial.logical_root(&KVMap::new()), initial_root);
                assert!(
                    fln_elab::delaborator_tags::coercions::read(initial.environment())
                        .unwrap()
                        .is_empty()
                );
            }
        });
    }

    #[test]
    fn capture_batches_bound_live_payloads_and_stop_when_consumer_stops() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        #[derive(Default)]
        struct Counts {
            started: AtomicUsize,
            live: AtomicUsize,
            peak: AtomicUsize,
        }
        struct Captured<'a> {
            index: usize,
            counts: &'a Counts,
        }
        impl Drop for Captured<'_> {
            fn drop(&mut self) {
                self.counts.live.fetch_sub(1, Ordering::SeqCst);
            }
        }
        let order: Vec<_> = (0..23).rev().collect();
        for threads in [1, 3, 8] {
            for stop_early in [false, true] {
                let counts = Counts::default();
                let mut captures = capture_batches(&order, limits(threads).read_jobs, |index| {
                    counts.started.fetch_add(1, Ordering::SeqCst);
                    let live = counts.live.fetch_add(1, Ordering::SeqCst) + 1;
                    counts.peak.fetch_max(live, Ordering::SeqCst);
                    Captured {
                        index,
                        counts: &counts,
                    }
                });
                assert_eq!(counts.started.load(Ordering::SeqCst), 0);
                for (position, &expected) in order.iter().enumerate() {
                    let captured = captures.next().unwrap();
                    assert_eq!(
                        captured.index, expected,
                        "replay order is independent of jobs"
                    );
                    let scheduled = ((position / threads + 1) * threads).min(order.len());
                    assert_eq!(counts.started.load(Ordering::SeqCst), scheduled);
                    drop(captured);
                    if stop_early {
                        break;
                    }
                }
                if !stop_early {
                    assert!(captures.next().is_none());
                }
                drop(captures);
                assert_eq!(counts.live.load(Ordering::SeqCst), 0);
                assert!(counts.peak.load(Ordering::SeqCst) <= threads);
                assert_eq!(
                    counts.started.load(Ordering::SeqCst),
                    if stop_early { threads } else { order.len() },
                    "cancellation or refusal must not capture another wave"
                );
            }
        }
    }

    #[test]
    fn discovery_preserves_registration_order_and_the_first_bad_companion() {
        let Some(lib) = pinned_lib() else {
            return;
        };
        let roots = [n("Init.Tactics")];
        let mut artifacts = closure(&lib, &["Init.Tactics"]);
        let discover = |artifacts: &[(Name, [Vec<u8>; 3])], threads| {
            let mut bounds = limits(1);
            bounds.read_jobs = limits(threads).read_jobs;
            discover_extension_candidates(&inputs(artifacts), &roots, bounds)
        };
        let serial = discover(&artifacts, 1).unwrap();
        for name in ["Init.Notation", "Init.Tactics"] {
            assert!(
                serial
                    .0
                    .iter()
                    .any(|(module, names)| *module == n(name) && !names.is_empty()),
                "missing registrations from {name}"
            );
        }
        for threads in [2, 8] {
            assert_eq!(discover(&artifacts, threads).unwrap().0, serial.0);
        }
        on_import_stack(|| {
            let mut checked = import(&inputs(&artifacts), &roots, limits(1))
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(checked.image_candidates(limits(1)).unwrap().0, serial.0);
            checked.parser_journals.reverse();
            assert!(checked.image_candidates(limits(1)).is_err());
            checked.parser_journals.reverse();
            checked.macro_journals.pop();
            assert!(checked.image_candidates(limits(1)).is_err());
        });

        // Input order starts at the root. Its dependency must fail first,
        // even when both private parts fail in the same wave.
        for (module, parts) in &mut artifacts {
            if *module == n("Init.Notation") || *module == n("Init.Tactics") {
                parts[2][0] ^= 1;
            }
        }
        for threads in [1, 2, 8] {
            assert!(matches!(
                discover(&artifacts, threads),
                Err(SourceOleanImportError::Capture {
                    module,
                    error: OleanRegionError::BadMagic,
                }) if module == n("Init.Notation")
            ));
        }
    }

    #[test]
    fn unretained_metadata_keeps_order_and_charges_the_full_capture_budget() {
        use fln_olean::extension_write::{ModuleExtensionInput, encode_module_with_extensions};
        use fln_rt::obj::Obj;

        let first = n("Foreign.first");
        let empty = n("Foreign.empty");
        let attribute = metadata::parser_attribute_extension_name();
        let last = n("Foreign.last");
        let encode = |imports: &[OleanModuleImport]| {
            encode_module_with_extensions(
                OleanModuleWriteInput {
                    is_module: false,
                    imports,
                    constants: &[],
                    extra_const_names: &[],
                },
                &[
                    ModuleExtensionInput {
                        name: &first,
                        entries: &[Obj::mk_string("uninterpreted payload")],
                    },
                    ModuleExtensionInput {
                        name: &empty,
                        entries: &[],
                    },
                    ModuleExtensionInput {
                        name: &attribute,
                        // Retention does not interpret or execute even malformed
                        // attribute builders on ordinary source-import paths.
                        entries: &[Obj::mk_string("retained attribute builder")],
                    },
                    ModuleExtensionInput {
                        name: &last,
                        entries: &[Obj::mk_string("still counted"), Obj::mk_string("twice")],
                    },
                ],
                OleanWriteHeader {
                    version: OLEAN_ACCEPTED_VERSIONS[0],
                    flags: 1,
                    lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                    githash: OLEAN_PIN_COMMIT,
                    base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
                },
                OleanWriteBudget::default(),
            )
            .unwrap()
            .bytes
        };
        let base = n("Base");
        let main = n("Main");
        let artifacts = vec![
            (
                main.clone(),
                [
                    encode(&[OleanModuleImport {
                        module: base.clone(),
                        import_all: false,
                        is_exported: false,
                        is_meta: false,
                    }]),
                    vec![],
                    vec![],
                ],
            ),
            (base.clone(), [encode(&[]), vec![], vec![]]),
        ];
        let modules = inputs(&artifacts);
        let captured_bytes: usize = modules
            .iter()
            .flat_map(|input| {
                OleanView::parse(input.artifact)
                    .unwrap()
                    .extension_payloads(OleanWalkBudget::default(), 1 << 20)
                    .unwrap()
            })
            .flat_map(|block| block.entries)
            .map(|entry| entry.len())
            .sum();
        for threads in [1, 4] {
            let mut bounds = limits(threads);
            bounds.max_capture_bytes = captured_bytes;
            assert!(
                discover_extension_candidates(&modules, std::slice::from_ref(&main), bounds)
                    .unwrap()
                    .is_empty()
            );
            let prepared =
                prepare_source_metadata(&modules, std::slice::from_ref(&main), bounds, None)
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                prepared
                    .reports
                    .iter()
                    .map(|row| &row.module)
                    .collect::<Vec<_>>(),
                vec![&base, &main]
            );
            for report in &prepared.reports {
                assert_eq!(
                    report.uninterpreted,
                    vec![first.clone(), attribute.clone(), last.clone()]
                );
            }
            for (_, blocks) in &prepared.parser_journals {
                assert_eq!(blocks.len(), 1);
                assert_eq!(blocks[0].name, attribute);
                assert_eq!(blocks[0].entries.len(), 1);
                assert!(matches!(
                    metadata::decode_parser_attribute_entries(blocks, DecodeLimits::default()),
                    Err(metadata::DecodeError::Shape { .. })
                ));
            }
            assert_eq!(prepared.decoded, metadata::SourceExtensions::default());
            bounds.max_capture_bytes -= 1;
            assert!(matches!(
                discover_extension_candidates(&modules, std::slice::from_ref(&main), bounds),
                Err(SourceOleanImportError::Limit("captured extension bytes"))
            ));
            assert!(matches!(
                prepare_source_metadata(&modules, std::slice::from_ref(&main), bounds, None),
                Err(SourceOleanImportError::Limit("captured extension bytes"))
            ));
        }
    }

    #[test]
    fn metadata_preflight_refuses_aggregate_limits_before_council_work() {
        on_import_stack(|| {
            let base = n("Base");
            let main = n("Main");
            let closure = vec![
                (
                    main.clone(),
                    [
                        namespace_fixture(std::slice::from_ref(&base), &[n("Second")], false),
                        vec![],
                        vec![],
                    ],
                ),
                (
                    base.clone(),
                    [namespace_fixture(&[], &[n("First")], true), vec![], vec![]],
                ),
            ];
            let input = inputs(&closure);
            let roots = [main];
            let captured_bytes = input
                .iter()
                .map(|input| {
                    OleanView::parse(input.artifact)
                        .unwrap()
                        .extension_payloads(OleanWalkBudget::default(), 1 << 20)
                        .unwrap()
                        .into_iter()
                        .flat_map(|block| block.entries)
                        .map(|entry| entry.len())
                        .sum::<usize>()
                })
                .sum::<usize>();
            for threads in [1, 3] {
                let mut bounded = limits(threads);
                // A council cannot finish even this one valid definition. An
                // earlier metadata error therefore proves no council ran first.
                bounded.check.admission.kernel.steps = 0;
                bounded.metadata.max_entries = 1;
                assert!(matches!(
                    import(&input, &roots, bounded),
                    Err(SourceOleanImportError::Limit("metadata entries"))
                ));
                bounded.metadata.max_entries = 2;
                bounded.max_capture_bytes = captured_bytes - 1;
                assert!(matches!(
                    import(&input, &roots, bounded),
                    Err(SourceOleanImportError::Limit("captured extension bytes"))
                ));
                bounded.max_capture_bytes = captured_bytes;
                assert!(
                    matches!(
                        import(&input, &roots, bounded),
                        Ok(Outcome::Inconclusive(_))
                    ),
                    "successful preflight must still run the council"
                );
                bounded.check.admission.kernel = Budget::for_stack_bytes(STACK);
                let imported = import(&input, &roots, bounded)
                    .unwrap()
                    .into_complete()
                    .unwrap();
                assert_eq!(
                    imported
                        .modules
                        .iter()
                        .map(|report| &report.module)
                        .collect::<Vec<_>>(),
                    vec![&base, &roots[0]]
                );
                assert!(imported.modules.iter().all(|report| report.namespaces == 1));
                let engine = Engine::from_environment(Environment::new());
                let checked = engine
                    .check_olean_modules_scheduled(
                        &input,
                        &KVMap::new(),
                        bounded.check,
                        bounded.jobs,
                        None,
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap();
                let replayed = engine
                    .activate_source_metadata_with::<Sequential>(
                        checked,
                        &input,
                        &roots,
                        &KVMap::new(),
                        bounded,
                        None,
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap();
                crate::assert_checked_sets_identical(
                    &imported.checked,
                    &replayed.checked,
                    "preflight council",
                );
                crate::assert_engines_identical(
                    &imported.engine,
                    &replayed.engine,
                    "preflight activation",
                );
                assert_eq!(imported.modules, replayed.modules);
                assert_eq!(imported.result_logical_root, replayed.result_logical_root);
                imported
                    .contexts
                    .assert_identical(&replayed.contexts, "preflight contexts");
            }
        });
    }

    /// The real Std metadata must pass the source front door's finite defaults.
    /// This reads pinned artifacts as data and performs no declaration council;
    /// success is metadata-preflight coverage, not a claim of full Std admission.
    #[test]
    fn pinned_std_metadata_preflight_fits_defaults_and_preserves_entry_refusal() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        on_import_stack(|| {
            let artifacts = closure(&lib, &["Std"]);
            assert_eq!(
                artifacts.len(),
                fln_elab::source::scope::simp::PINNED_STD_SIMP_MODULES,
                "the measured pinned Std closure"
            );
            let modules = inputs(&artifacts);
            let roots = [n("Std")];
            let source_limits = limits(1);
            let prepared = prepare_source_metadata(&modules, &roots, source_limits, None)
                .expect("the real Std metadata fits the source defaults")
                .into_complete()
                .expect("metadata preflight completes");
            assert_eq!(prepared.reports.len(), artifacts.len());
            assert_eq!(
                prepared.reports.last().map(|report| &report.module),
                Some(&roots[0])
            );
            drop(prepared);

            let mut former_limit = source_limits;
            former_limit.metadata.max_entries = 65_536;
            let failure = match prepare_source_metadata(&modules, &roots, former_limit, None) {
                Err(failure) => failure,
                Ok(_) => panic!("the former entry cap must still refuse the same real metadata"),
            };
            assert!(failure.metadata_resource_exhausted(), "{failure}");
            assert!(matches!(
                failure,
                SourceOleanImportError::Limit("metadata entries")
                    | SourceOleanImportError::Decode(metadata::DecodeError::Limit {
                        resource: "entries"
                    })
            ));

            let mut former_objects_limit = source_limits;
            former_objects_limit.metadata.max_objects = 1_000_000;
            let obj_failure =
                match prepare_source_metadata(&modules, &roots, former_objects_limit, None) {
                    Err(failure) => failure,
                    Ok(_) => {
                        panic!("the former 1M object cap must still refuse the same real metadata")
                    }
                };
            assert!(obj_failure.metadata_resource_exhausted(), "{obj_failure}");
            assert!(matches!(
                obj_failure,
                SourceOleanImportError::Limit(_)
                    | SourceOleanImportError::Decode(metadata::DecodeError::Limit {
                        resource: "objects"
                    })
            ));

            // Std's two views need more than each of the previous ceilings; the
            // previous value of each, alone, still refuses with that resource named.
            let mut former_entries = source_limits;
            former_entries.metadata.max_entries = 1 << 17;
            let failure = match prepare_source_metadata(&modules, &roots, former_entries, None) {
                Err(failure) => failure,
                Ok(_) => panic!("the former 1 << 17 entry ceiling must refuse Std's two views"),
            };
            assert!(failure.metadata_resource_exhausted(), "{failure}");
            assert!(matches!(
                failure,
                SourceOleanImportError::Limit("metadata entries")
                    | SourceOleanImportError::Decode(metadata::DecodeError::Limit {
                        resource: "entries"
                    })
            ));

            let mut former_bytes = source_limits;
            former_bytes.metadata.max_bytes = DecodeLimits::default().max_bytes;
            let failure = match prepare_source_metadata(&modules, &roots, former_bytes, None) {
                Err(failure) => failure,
                Ok(_) => panic!("the former 64 MiB payload ceiling must refuse Std's two views"),
            };
            assert!(failure.metadata_resource_exhausted(), "{failure}");
            assert!(matches!(
                failure,
                SourceOleanImportError::Decode(metadata::DecodeError::Limit {
                    resource: "payload bytes"
                })
            ));

            // The walk allowance was one conversion scope's ceiling for the whole
            // closure; that much still refuses, in a row's own scope.
            let mut former_walk = source_limits;
            former_walk.metadata.max_walk_nodes = DecodeLimits::default().max_walk_nodes;
            let failure = match prepare_source_metadata(&modules, &roots, former_walk, None) {
                Err(failure) => failure,
                Ok(_) => panic!("the former 1M walk allowance must refuse Std's two views"),
            };
            assert!(failure.metadata_resource_exhausted(), "{failure}");
            assert!(matches!(
                failure,
                SourceOleanImportError::Decode(metadata::DecodeError::Conversion(
                    fln_rt::convert::ConvertError::NodeBudgetExhausted { .. }
                ))
            ));
        });
    }

    #[test]
    fn metadata_preflight_cancellation_interrupts_public_header_scan() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        struct CancelSecondHeader(AtomicUsize);
        impl CancellationProbe for CancelSecondHeader {
            fn is_cancelled(&self) -> bool {
                self.0.fetch_add(1, Ordering::Relaxed) >= 1
            }
        }
        let first = n("First");
        let second = n("Second");
        let artifact = namespace_fixture(&[], &[], false);
        let modules = [
            OleanModuleInput {
                name: &first,
                artifact: &artifact,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &second,
                artifact: b"not an olean header",
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let cancel = CancelSecondHeader(AtomicUsize::new(0));
        assert!(matches!(
            metadata_modules(&modules, limits(1).check, Some(&cancel)),
            Ok(Outcome::Inconclusive(_))
        ));
        assert_eq!(cancel.0.load(Ordering::Relaxed), 2);
        assert!(
            matches!(metadata_modules(&modules, limits(1).check, None),
            Err(SourceOleanImportError::Check(error))
                if matches!(&*error, OleanCheckError::ModuleDecode { module, .. } if module == &second)),
            "without cancellation the second public header must be read and refused"
        );
    }

    #[test]
    fn metadata_cancellation_after_a_capture_wave_precedes_its_error() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        struct CancelAfterCapture {
            calls: AtomicUsize,
            before_capture: usize,
        }
        impl CancellationProbe for CancelAfterCapture {
            fn is_cancelled(&self) -> bool {
                self.calls.fetch_add(1, Ordering::Relaxed) >= self.before_capture
            }
        }
        let base = n("Base");
        let root = n("Main");
        let artifacts = vec![
            (
                base.clone(),
                [namespace_fixture(&[], &[], false), vec![], vec![]],
            ),
            (
                root.clone(),
                [namespace_fixture(&[base], &[], false), vec![], vec![]],
            ),
        ];
        let modules = inputs(&artifacts);
        for threads in [1, 3] {
            let mut bounds = limits(threads);
            bounds.capture.max_objects = 0;
            // Before the first capture: preflight, each public header, the
            // capture phase, and the first module. Cancel at the next sample,
            // after next() has returned the wave's first capture error.
            let cancel = CancelAfterCapture {
                calls: AtomicUsize::new(0),
                before_capture: modules.len() + 3,
            };
            assert!(matches!(
                prepare_source_metadata(
                    &modules,
                    std::slice::from_ref(&root),
                    bounds,
                    Some(&cancel)
                ),
                Ok(Outcome::Inconclusive(_))
            ));
            assert_eq!(
                cancel.calls.load(Ordering::Relaxed),
                cancel.before_capture + 1
            );
            assert!(matches!(
                prepare_source_metadata(&modules, std::slice::from_ref(&root), bounds, None),
                Err(SourceOleanImportError::Capture {
                    error: OleanRegionError::BudgetExhausted { .. },
                    ..
                })
            ));
        }
    }

    #[test]
    fn malformed_metadata_preflight_never_reads_or_writes_reuse_records() {
        use super::super::reuse::{
            CheckerIdentity, ImportClosureKey, ImportPostureRequest, ImportReuseStore,
            ReuseVerified,
        };
        use fln_olean::extension_write::{ModuleExtensionInput, encode_module_with_extensions};
        use fln_rt::obj::Obj;
        struct NoStoreAccess;
        impl ImportReuseStore for NoStoreAccess {
            fn base_image_path(&self, _: ImportClosureKey) -> Option<std::path::PathBuf> {
                panic!("malformed metadata must be refused before a base image lookup")
            }
            fn load(&self, _: ImportClosureKey) -> std::result::Result<Option<Vec<u8>>, String> {
                panic!("malformed metadata must be refused before a reuse lookup")
            }
            fn save(&self, _: ImportClosureKey, _: &[u8]) -> std::result::Result<(), String> {
                panic!("malformed metadata must never publish an admission record")
            }
        }
        let artifact = encode_module_with_extensions(
            OleanModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &[ModuleExtensionInput {
                name: &metadata::namespace_extension_name(),
                entries: &[Obj::mk_string("not a namespace Name")],
            }],
            OleanWriteHeader {
                version: OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                githash: OLEAN_PIN_COMMIT,
                base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
            },
            OleanWriteBudget::default(),
        )
        .unwrap();
        let root = n("Main");
        let input = [OleanModuleInput {
            name: &root,
            artifact: &artifact.bytes,
            server_artifact: None,
            private_artifact: None,
        }];
        let engine = Engine::from_environment(Environment::new());
        let before = engine.logical_root(&KVMap::new());
        for threads in [1, 8, 32] {
            for posture in [
                ImportPostureRequest::Recheck,
                ImportPostureRequest::ReuseVerified(ReuseVerified {
                    checker: CheckerIdentity::of_executable(b"metadata-preflight"),
                    store: &NoStoreAccess,
                }),
            ] {
                assert!(matches!(
                    engine.import_olean_modules_with_posture(
                        &input,
                        std::slice::from_ref(&root),
                        &KVMap::new(),
                        limits(threads),
                        posture,
                        None
                    ),
                    Err(SourceOleanImportError::Decode(_))
                ));
            }
        }
        assert_eq!(engine.logical_root(&KVMap::new()), before);
        let cancelled = std::sync::atomic::AtomicBool::new(true);
        assert!(
            matches!(
                engine.import_olean_modules_for_source_with_cancel(
                    &input,
                    std::slice::from_ref(&root),
                    &KVMap::new(),
                    limits(1),
                    Some(&cancelled)
                ),
                Ok(Outcome::Inconclusive(_))
            ),
            "cancellation must stop before decoding even malformed metadata"
        );
    }

    #[test]
    fn exported_reads_preserve_error_order_budget_and_cancellation_across_waves() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        struct CancelSecond(AtomicUsize);
        impl CancellationProbe for CancelSecond {
            fn is_cancelled(&self) -> bool {
                self.0.fetch_add(1, Ordering::Relaxed) == 1
            }
        }

        let first = n("Z");
        let second = n("A");
        let third = n("B");
        let bytes = namespace_fixture(&[], &[], true);
        let parts = [
            (&first, bytes.as_slice()),
            (&second, b"bad"),
            (&third, b"bad"),
        ];
        for jobs in [1, 2, 8, 32] {
            let mut bounds = limits(jobs);
            assert!(matches!(
                decode_exported_parts(&parts, bounds, None),
                Err(SourceOleanImportError::Check(error))
                    if matches!(&*error, OleanCheckError::ModuleDecode { module, .. } if module == &second)
            ));
            let cancel = CancelSecond(AtomicUsize::new(0));
            assert!(matches!(
                decode_exported_parts(&parts, bounds, Some(&cancel)),
                Ok(Outcome::Inconclusive(_))
            ));
            assert_eq!(cancel.0.load(Ordering::Relaxed), 2);
            bounds.check.max_declarations = 0;
            assert!(matches!(
                decode_exported_parts(&parts, bounds, None),
                Err(SourceOleanImportError::Check(error))
                    if matches!(*error, OleanCheckError::DeclarationLimit { observed: 1, limit: 0 })
            ));
        }
    }

    #[test]
    fn activation_retains_the_preflight_reading_only_after_matching_the_private_chain() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        on_import_stack(|| {
            let closure = closure(&lib, &["Init.Prelude"]);
            let inputs = inputs(&closure);
            let roots = [n("Init.Prelude")];
            let limits = limits(1);
            let engine = Engine::from_environment(Environment::new());
            let options = KVMap::new();
            let checked = || {
                engine
                    .check_olean_modules(&inputs, &options, limits.check)
                    .unwrap()
                    .into_complete()
                    .unwrap()
            };
            let prepare = || {
                prepare_source_metadata(&inputs, &roots, limits, None)
                    .unwrap()
                    .into_complete()
                    .unwrap()
            };
            let activate = |checked, prepared| {
                engine.activate_prepared_source_metadata_with::<instances::imported::ImportActivation>(
                    checked, &roots, &options, limits, None, prepared,
                )
            };
            let mut wrong = prepare();
            let part = wrong.exported.get_mut(&roots[0]).unwrap();
            let decoded = std::sync::Arc::get_mut(&mut part.decoded).unwrap();
            decoded.module.is_module = !decoded.module.is_module;
            assert!(matches!(
                activate(checked(), wrong),
                Err(SourceOleanImportError::Internal(
                    "exported and private module headers disagree"
                ))
            ));
            let prepared = prepare();
            let reading = std::sync::Arc::downgrade(&prepared.exported[&roots[0]].decoded);
            let receipt = activate(checked(), prepared)
                .unwrap()
                .into_complete()
                .unwrap();
            assert!(
                reading.upgrade().is_some(),
                "activation decoded the primary part again"
            );
            drop(receipt);
            assert!(
                reading.upgrade().is_none(),
                "the reading escaped its receipt"
            );
        });
    }

    /// The receipt the parallel council produces is the serial one: the same
    /// checked set (engine, roots, module rows with their artifacts and per-module
    /// roots), the same metadata reports and replayed engine, the same retained
    /// import contexts, and the same answer when source is checked against it.
    /// Equality on this closure is evidence for this closure, not a proof of
    /// schedule independence in general.
    #[test]
    fn a_real_closure_imports_identically_at_one_and_several_jobs() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        // Siblings `Init.Data.Cast` and `Init.Data.Option.Coe` import only
        // `Init.Coe`, so two modules are checked side by side.
        let roots = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.Data.Zero"];
        let closure = closure(&lib, &roots);
        assert_eq!(closure.len(), 7, "the closure this test was sized for");
        let inputs = inputs(&closure);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        on_import_stack(|| {
            let serial = import(&inputs, &roots, limits(1))
                .expect("the pinned closure imports")
                .into_complete()
                .expect("the pinned closure imports completely");
            let parallel = import(&inputs, &roots, limits(3))
                .expect("the pinned closure imports")
                .into_complete()
                .expect("the pinned closure imports completely");
            crate::assert_checked_sets_identical(&serial.checked, &parallel.checked, "checked set");
            crate::assert_engines_identical(&serial.engine, &parallel.engine, "metadata engine");
            assert_eq!(serial.result_logical_root, parallel.result_logical_root);
            assert_eq!(serial.modules, parallel.modules, "metadata reports");
            serial
                .contexts
                .assert_identical(&parallel.contexts, "import contexts");
            assert!(
                serial.modules.iter().any(|report| report.instances > 0),
                "the closure carries instance metadata"
            );

            let main = n("Main");
            let source =
                b"prelude\nimport Init.Data.Cast\ntheorem keep (P : Prop) (h : P) : P := h\n";
            let check = |receipt: &SourceOleanImport| {
                receipt
                    .check_source_modules(
                        &[SourceModuleInput {
                            name: &main,
                            source,
                        }],
                        &main,
                        &KVMap::new(),
                        super::super::SourceModuleCheckLimits::new(SourceCheckLimits::new(
                            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
                        )),
                        None,
                    )
                    .expect("source checks against the receipt")
                    .into_complete()
                    .expect("source checks completely")
            };
            let (serial, parallel) = (check(&serial), check(&parallel));
            assert_eq!(
                serial.checked.base_logical_root,
                parallel.checked.base_logical_root
            );
            assert_eq!(
                serial.checked.result_logical_root,
                parallel.checked.result_logical_root
            );
            crate::assert_engines_identical(
                &serial.checked.engine,
                &parallel.checked.engine,
                "source result",
            );
        });
    }

    #[test]
    fn reflexivity_payload_reuse_keeps_view_membership_and_resource_refusals() {
        use fln_rt::convert::inject_name;
        use fln_rt::region::{audit, compact};

        for extension in [
            metadata::DEFEQ_EXTENSION,
            metadata::BACKWARD_DEFEQ_EXTENSION,
        ] {
            let shared = n("sharedTag");
            let private_only = n("privateOnlyTag");
            let entries: Vec<_> = [&shared, &private_only]
                .map(|name| compact(&inject_name(name), 0).unwrap())
                .into();
            let bounds = DecodeLimits {
                max_entries: entries.len(),
                max_bytes: entries.iter().map(Vec::len).sum(),
                max_objects: entries
                    .iter()
                    .map(|entry| audit(entry, 0).unwrap().objects)
                    .sum(),
                ..DecodeLimits::default()
            };
            let mut decoder = metadata::Decoder::new(bounds);
            let mut payloads = BTreeMap::new();
            let mut private = ReflexivityTags::default();
            let extension = n(extension);
            assert_eq!(
                private
                    .capture(
                        &n("Private"),
                        &extension,
                        entries.clone(),
                        &mut decoder,
                        &mut payloads
                    )
                    .unwrap(),
                (2, vec![shared.clone(), private_only.clone()])
            );
            assert_eq!(decoder.remaining_limits().max_entries, 0);
            assert_eq!(decoder.remaining_limits().max_bytes, 0);
            assert_eq!(decoder.remaining_limits().max_objects, 0);

            let mut public = ReflexivityTags::default();
            assert_eq!(
                public
                    .capture(
                        &n("Public"),
                        &extension,
                        vec![entries[0].clone()],
                        &mut decoder,
                        &mut payloads
                    )
                    .unwrap(),
                (1, vec![shared.clone()])
            );
            // A module says what it says, whether it is the first to say it or not.
            assert_eq!(
                private
                    .capture(
                        &n("Later"),
                        &extension,
                        vec![entries[0].clone()],
                        &mut decoder,
                        &mut payloads
                    )
                    .unwrap(),
                (0, vec![shared.clone()])
            );
            assert_eq!(
                public.declarations.as_slice(),
                std::slice::from_ref(&shared)
            );
            assert_eq!(private.declarations, [shared, private_only]);
            assert!(matches!(
                public.capture(
                    &n("Public"),
                    &extension,
                    vec![entries[0].clone(), entries[0].clone()],
                    &mut decoder,
                    &mut payloads
                ),
                Err(SourceOleanImportError::Metadata {
                    reason: "duplicate reflexivity tag in one module",
                    ..
                })
            ));
            let new_payload = compact(&inject_name(&n("newTag")), 0).unwrap();
            assert!(matches!(
                public.capture(
                    &n("Public"),
                    &extension,
                    vec![new_payload],
                    &mut decoder,
                    &mut payloads
                ),
                Err(SourceOleanImportError::Decode(
                    metadata::DecodeError::Limit {
                        resource: "entries"
                    }
                ))
            ));
        }
    }

    #[test]
    fn reflexivity_tags_merge_by_name_across_modules_but_not_within_one() {
        use fln_env::constants::{ConstantVal, DefinitionVal, ReducibilityHints};
        use fln_olean::extension_write::{ModuleExtensionInput, encode_module_with_extensions};
        use fln_rt::convert::inject_name;
        use fln_rt::obj::Obj;
        use fln_rt::region::compact;

        on_import_stack(|| {
            let declaration = n("tag.tag");
            let unshared = inject_name(&declaration);
            let prefix = unshared.try_ctor_child(0).unwrap();
            // Both Name components have the same string. Sharing that string
            // changes compacted bytes without changing a component or its hash.
            let shared = Obj::mk_ctor(
                u8::try_from(unshared.obj_tag()).unwrap(),
                vec![prefix.clone_ref(), prefix.try_ctor_child(1).unwrap()],
                &declaration.hash().to_le_bytes(),
            );
            assert_ne!(compact(&unshared, 0).unwrap(), compact(&shared, 0).unwrap());
            let constants = [ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: declaration.clone(),
                    level_params: vec![],
                    type_: Expr::forall_e(
                        n("A"),
                        Expr::sort(Level::one()),
                        Expr::forall_e(
                            n("x"),
                            Expr::bvar(0).unwrap(),
                            Expr::bvar(1).unwrap(),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                },
                value: Expr::lam(
                    n("A"),
                    Expr::sort(Level::one()),
                    Expr::lam(
                        n("x"),
                        Expr::bvar(0).unwrap(),
                        Expr::bvar(0).unwrap(),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![declaration.clone()],
            })];
            let base = n("Base");
            let main = n("Main");
            let imports = [OleanModuleImport {
                module: base.clone(),
                import_all: false,
                is_exported: false,
                is_meta: false,
            }];
            for extension in [
                metadata::DEFEQ_EXTENSION,
                metadata::BACKWARD_DEFEQ_EXTENSION,
            ] {
                let extension = n(extension);
                let encode =
                    |imports: &[OleanModuleImport], constants: &[ConstantInfo], entries: &[Obj]| {
                        encode_module_with_extensions(
                            OleanModuleWriteInput {
                                is_module: false,
                                imports,
                                constants,
                                extra_const_names: &[],
                            },
                            &[ModuleExtensionInput {
                                name: &extension,
                                entries,
                            }],
                            OleanWriteHeader {
                                version: OLEAN_ACCEPTED_VERSIONS[0],
                                flags: 1,
                                lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                                githash: OLEAN_PIN_COMMIT,
                                base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
                            },
                            OleanWriteBudget::default(),
                        )
                        .unwrap()
                    };
                let first = encode(&[], &constants, std::slice::from_ref(&unshared));
                let run = |entries: &[Obj], limits: SourceOleanImportLimits| {
                    let second = encode(&imports, &[], entries);
                    if entries.len() == 1 && entries[0].identity_token() == shared.identity_token()
                    {
                        let captured = |bytes: &[u8]| {
                            OleanView::parse(bytes)
                                .unwrap()
                                .extension_payloads(OleanWalkBudget::default(), 1 << 20)
                                .unwrap()
                                .into_iter()
                                .find(|block| block.name == extension)
                                .unwrap()
                                .entries
                                .into_iter()
                                .next()
                                .unwrap()
                        };
                        assert_ne!(
                            captured(&first.bytes),
                            captured(&second.bytes),
                            "the real module capture must preserve byte-different equal-name tags"
                        );
                    }
                    let inputs = [
                        OleanModuleInput {
                            name: &base,
                            artifact: &first.bytes,
                            server_artifact: None,
                            private_artifact: None,
                        },
                        OleanModuleInput {
                            name: &main,
                            artifact: &second.bytes,
                            server_artifact: None,
                            private_artifact: None,
                        },
                    ];
                    import(&inputs, std::slice::from_ref(&main), limits)
                };
                for second in [&shared, &unshared] {
                    let imported = run(std::slice::from_ref(second), limits(1))
                        .unwrap()
                        .into_complete()
                        .unwrap();
                    let counts: Vec<_> = imported
                        .modules
                        .iter()
                        .map(|report| report.defeq + report.backward_defeq)
                        .collect();
                    assert_eq!(counts, [1, 0]);
                    use fln_elab::source::scope::simp::defeq;
                    assert_eq!(
                        defeq::read_backward(imported.engine.environment(), || Ok(())).unwrap(),
                        fln_elab::ordered::OrdSet::from_iter([declaration.clone()]),
                    );
                }
                for entries in [
                    vec![shared.clone_ref(), unshared.clone_ref()],
                    vec![shared.clone_ref(), shared.clone_ref()],
                ] {
                    assert!(matches!(
                        run(&entries, limits(1)),
                        Err(SourceOleanImportError::Metadata { module, declaration: repeated, reason: "duplicate reflexivity tag in one module" })
                            if module == main && repeated == declaration
                    ));
                }
                let mut bounded = limits(1);
                bounded.metadata.max_entries = 1;
                assert!(
                    run(std::slice::from_ref(&unshared), bounded)
                        .unwrap()
                        .into_complete()
                        .is_ok(),
                    "byte-identical cross-module tags retain their original cached decode cost"
                );
                assert!(matches!(
                    run(std::slice::from_ref(&shared), bounded),
                    Err(SourceOleanImportError::Decode(
                        metadata::DecodeError::Limit {
                            resource: "entries"
                        }
                    ))
                ));
                let namespace = metadata::namespace_extension_name();
                let tags = [unshared.clone_ref()];
                let namespaces = [inject_name(&n("tag"))];
                let mixed = encode_module_with_extensions(
                    OleanModuleWriteInput {
                        is_module: false,
                        imports: &[],
                        constants: &constants,
                        extra_const_names: &[],
                    },
                    &[
                        ModuleExtensionInput {
                            name: &extension,
                            entries: &tags,
                        },
                        ModuleExtensionInput {
                            name: &namespace,
                            entries: &namespaces,
                        },
                    ],
                    OleanWriteHeader {
                        version: OLEAN_ACCEPTED_VERSIONS[0],
                        flags: 1,
                        lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                        githash: OLEAN_PIN_COMMIT,
                        base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
                    },
                    OleanWriteBudget::default(),
                )
                .unwrap();
                let input = [OleanModuleInput {
                    name: &base,
                    artifact: &mixed.bytes,
                    server_artifact: None,
                    private_artifact: None,
                }];
                let mut bounded = limits(1);
                bounded.metadata.max_entries = 1;
                let exhausted = import(&input, std::slice::from_ref(&base), bounded);
                assert!(
                    matches!(
                        &exhausted,
                        Err(SourceOleanImportError::Limit("metadata entries"))
                    ),
                    "assembly must retain the tag's entry charge: {exhausted:?}"
                );
                bounded.metadata.max_entries = 2;
                assert!(
                    import(&input, std::slice::from_ref(&base), bounded)
                        .unwrap()
                        .into_complete()
                        .is_ok(),
                    "the same mixed journal fits two entries"
                );
                let blocks = OleanView::parse(&mixed.bytes)
                    .unwrap()
                    .extension_payloads(OleanWalkBudget::default(), 1 << 20)
                    .unwrap();
                let tag = blocks.iter().find(|block| block.name == extension).unwrap();
                let tag_bytes = tag.entries[0].len();
                let tag_objects = fln_rt::region::audit(&tag.entries[0], 0).unwrap().objects;
                let total_bytes = blocks
                    .iter()
                    .flat_map(|block| &block.entries)
                    .map(Vec::len)
                    .sum::<usize>();
                let total_objects = blocks
                    .iter()
                    .flat_map(|block| &block.entries)
                    .map(|payload| fln_rt::region::audit(payload, 0).unwrap().objects)
                    .sum::<u64>();
                for (max_bytes, max_objects, resource) in [
                    (tag_bytes, u64::MAX, "payload bytes"),
                    (usize::MAX, tag_objects, "objects"),
                ] {
                    bounded.metadata.max_bytes = max_bytes;
                    bounded.metadata.max_objects = max_objects;
                    let exhausted = import(&input, std::slice::from_ref(&base), bounded);
                    assert!(
                        matches!(&exhausted,
                        Err(SourceOleanImportError::Decode(metadata::DecodeError::Limit { resource: actual }))
                            if *actual == resource),
                        "the final namespace phase must retain {resource}: {exhausted:?}"
                    );
                }
                bounded.metadata.max_bytes = total_bytes;
                bounded.metadata.max_objects = total_objects;
                assert!(
                    import(&input, std::slice::from_ref(&base), bounded)
                        .unwrap()
                        .into_complete()
                        .is_ok(),
                    "the exact combined payload byte/object allowance fits both phases"
                );
            }
        });
    }

    #[test]
    fn imported_backward_only_tags_are_distinct_from_strict_reflexivity() {
        use fln_env::constants::{ConstantVal, TheoremVal};
        use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};

        on_import_stack(|| {
            let base = Engine::from_environment(Environment::new())
                .admit_declarations(
                    &[fln_elab::seed::eq_seed_declaration()],
                    &KVMap::new(),
                    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                )
                .unwrap()
                .into_complete()
                .unwrap()
                .engine;
            let a = Expr::bvar(1).unwrap();
            let x = Expr::bvar(0).unwrap();
            let equality = Expr::app(
                Expr::app(
                    Expr::app(Expr::const_(n("Eq"), vec![Level::one()]), a.clone()),
                    x.clone(),
                ),
                x.clone(),
            );
            let proof = Expr::app(
                Expr::app(Expr::const_(n("Eq.refl"), vec![Level::one()]), a),
                x,
            );
            let type_ = Expr::forall_e(
                n("A"),
                Expr::sort(Level::one()),
                Expr::forall_e(
                    n("x"),
                    Expr::bvar(0).unwrap(),
                    equality,
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            );
            let value = Expr::lam(
                n("A"),
                Expr::sort(Level::one()),
                Expr::lam(n("x"), Expr::bvar(0).unwrap(), proof, BinderInfo::Default),
                BinderInfo::Default,
            );
            let constants: Vec<_> = [n("strict"), n("backward")]
                .into_iter()
                .map(|name| {
                    ConstantInfo::Thm(TheoremVal {
                        base: ConstantVal {
                            name: name.clone(),
                            level_params: vec![],
                            type_: type_.clone(),
                        },
                        value: value.clone(),
                        all: vec![name],
                    })
                })
                .collect();
            let encoded = encode_module_with_source_metadata(
                OleanModuleWriteInput {
                    is_module: false,
                    imports: &[],
                    constants: &constants,
                    extra_const_names: &[],
                },
                &SourceMetadata {
                    defeq: vec![n("strict")],
                    backward_defeq: vec![n("backward")],
                    ..Default::default()
                },
                OleanWriteHeader {
                    version: OLEAN_ACCEPTED_VERSIONS[0],
                    flags: 1,
                    lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                    githash: OLEAN_PIN_COMMIT,
                    base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
                },
                OleanWriteBudget::default(),
            )
            .unwrap();
            let root = n("Tags");
            let inputs = [OleanModuleInput {
                name: &root,
                artifact: &encoded.bytes,
                server_artifact: None,
                private_artifact: None,
            }];
            let imported = base
                .import_olean_modules_for_source(
                    &inputs,
                    std::slice::from_ref(&root),
                    &KVMap::new(),
                    limits(1),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(imported.modules[0].defeq, 1);
            assert_eq!(imported.modules[0].backward_defeq, 2);
            assert!(imported.modules[0].uninterpreted.is_empty());
            use fln_elab::source::scope::simp::defeq;
            let env = imported.engine.environment().clone();
            assert_eq!(
                defeq::read(&env, || Ok(())).unwrap(),
                fln_elab::ordered::OrdSet::from_iter([n("strict")])
            );
            assert_eq!(
                defeq::read_backward(&env, || Ok(())).unwrap(),
                fln_elab::ordered::OrdSet::from_iter([n("strict"), n("backward")])
            );
            // The strict tag already implies its backward flag, so the native
            // journal holds two events instead of three duplicated selections.
            assert_eq!(env.extension(&defeq::journal_name()).unwrap().len(), 2);
            let sequential = base
                .activate_source_metadata_with::<Sequential>(
                    imported.checked,
                    &inputs,
                    std::slice::from_ref(&root),
                    &KVMap::new(),
                    limits(1),
                    None,
                )
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(&env, sequential.engine.environment());
        });
    }

    /// The pin's `@[defeq]` tags (`Lean.defeqAttr`) are activated with each module's
    /// other metadata, so `dsimp` reads an imported rfl lemma as reflexive. None was
    /// imported before: `dsimp` on `P (id x)` made no progress, where the pinned lean
    /// (`prelude`, `import Init.Tactics`) rewrites it with `id_eq` and accepts the proof.
    #[test]
    fn imported_defeq_tags_make_dsimp_use_imported_rfl_lemmas() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let roots = ["Init.Tactics"];
        let closure = closure(&lib, &roots);
        let inputs = inputs(&closure);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        on_import_stack(|| {
            let imported = import(&inputs, &roots, limits(1))
                .expect("the pinned closure imports")
                .into_complete()
                .expect("the pinned closure imports completely");
            let prelude = imported
                .modules
                .iter()
                .find(|report| report.module == n("Init.Prelude"))
                .expect("the closure contains Init.Prelude");
            assert!(prelude.defeq > 0, "Init.Prelude carries defeq tags");
            let main = n("Main");
            let source = b"prelude\nimport Init.Tactics\ntheorem viaIdEq (x : Nat) (P : Nat \xe2\x86\x92 Prop) (h : P x) : P (id x) := by\n  dsimp\n  exact h\n";
            imported
                .check_source_modules(
                    &[SourceModuleInput {
                        name: &main,
                        source,
                    }],
                    &main,
                    &KVMap::new(),
                    super::super::SourceModuleCheckLimits::new(SourceCheckLimits::new(
                        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
                    )),
                    None,
                )
                .expect("dsimp rewrites `id x` with the imported rfl lemma")
                .into_complete()
                .expect("source checks completely");
        });
    }

    #[test]
    fn pinned_opaque_identity_runs_after_complete_private_metadata() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let closure = closure(&lib, &["Init.Core"]);
        let all = inputs(&closure);
        let roots = [n("Init.Core")];
        on_import_stack(|| {
            let imported = import(&all, &roots, limits(1))
                .unwrap()
                .into_complete()
                .unwrap();
            assert!(matches!(
                imported.engine.environment().find(&n("Lean.opaqueId")),
                Some(ConstantInfo::Opaque(_))
            ));
            let run = imported
                .engine
                .execute_source_commands_with_checks(
                    b"#eval Lean.opaqueId 42",
                    &KVMap::new(),
                    EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            let evaluation = run.batch.executions.last().unwrap();
            assert_eq!(
                closed_vm_value(&evaluation.exit).unwrap(),
                Some(ClosedVmValue::Scalar(42))
            );
            let replay =
                execute_flbc_artifact(&evaluation.flbc_artifact, &KVMap::new(), Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                closed_vm_value(&replay).unwrap(),
                Some(ClosedVmValue::Scalar(42))
            );
            // A public journal can omit initialized globals. Missing private
            // metadata must fail before any opaque's value becomes executable.
            let mut incomplete = all.clone();
            let owner = incomplete
                .iter_mut()
                .find(|module| module.name == &roots[0])
                .unwrap();
            owner.private_artifact = None;
            assert!(import(&incomplete, &roots, limits(1)).is_err());
        });
    }

    /// The per-call registration functions, one row at a time: the semantics a
    /// batched [`instances::imported::ImportActivation`] must equal.
    pub(super) struct Sequential(Environment);
    impl Registrar for Sequential {
        fn new(env: Environment) -> Self {
            Sequential(env)
        }
        fn environment(&self) -> &Environment {
            &self.0
        }
        fn register_class(
            self,
            class: &Name,
            parameters: &instances::imported::ClassParameters,
        ) -> std::result::Result<Self, InstanceRegistryError> {
            instances::imported::register_class(&self.0, class, parameters).map(Sequential)
        }
        fn register_instance(
            self,
            declaration: &Name,
            parameters: &instances::imported::InstanceParameters,
        ) -> std::result::Result<Self, InstanceRegistryError> {
            instances::imported::register_instance(&self.0, declaration, parameters).map(Sequential)
        }
        fn register_default(
            self,
            declaration: &Name,
            priority: u32,
        ) -> std::result::Result<Self, InstanceRegistryError> {
            instances::defaults::register(&self.0, declaration, priority).map(Sequential)
        }
        fn register_alias(
            self,
            alias: &Name,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::aliases::AliasError> {
            fln_elab::aliases::register(&self.0, alias, declaration).map(Sequential)
        }
        fn register_protected(
            self,
            declarations: &[Name],
        ) -> std::result::Result<Self, fln_elab::protected_names::ProtectedError> {
            fln_elab::protected_names::register_module(&self.0, declarations).map(Sequential)
        }
        fn register_namespaces(
            self,
            names: &[Name],
        ) -> std::result::Result<Self, InstanceRegistryError> {
            fln_elab::namespaces::register_module(&self.0, names).map(Sequential)
        }
        fn register_aux_recursors(
            self,
            declarations: &[Name],
        ) -> std::result::Result<Self, fln_elab::aux_recursors::AuxRecursorError> {
            fln_elab::aux_recursors::register_module(&self.0, declarations).map(Sequential)
        }
        fn register_original_const_kinds(
            self,
            entries: &[fln_elab::original_const_kinds::OriginalConstKindEntry],
        ) -> std::result::Result<Self, fln_elab::original_const_kinds::OriginalConstKindError>
        {
            fln_elab::original_const_kinds::register_module(&self.0, entries).map(Sequential)
        }
        fn register_delaborator_tags(
            self,
            tags: &[fln_elab::delaborator_tags::DelaboratorTag],
        ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError> {
            fln_elab::delaborator_tags::register_module(&self.0, tags).map(Sequential)
        }
        fn register_coercions(
            self,
            rows: &[(Name, fln_elab::delaborator_tags::CoeFnInfo)],
        ) -> std::result::Result<Self, fln_elab::delaborator_tags::DelaboratorTagError> {
            fln_elab::delaborator_tags::coercions::register(&self.0, rows).map(Sequential)
        }
        fn register_equation_options(
            self,
            rows: &[(Name, fln_core::options::EquationOptions)],
        ) -> std::result::Result<Self, fln_elab::source::scope::simp::SimpSetError> {
            fln_elab::source::scope::simp::equations::register_options(&self.0, rows)
                .map(Sequential)
        }
        fn register_matcher_infos(
            self,
            rows: &[fln_elab::source::matcher::journal::ImportedRow],
        ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
            fln_elab::source::matcher::journal::push_imported_batch(&self.0, rows).map(Sequential)
        }
        fn register_deprecations(
            self,
            entries: &[fln_elab::deprecations::Deprecation],
        ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError> {
            fln_elab::deprecations::register_module(&self.0, entries).map(Sequential)
        }
        fn register_syntax_deprecations(
            self,
            entries: &[fln_elab::deprecations::SyntaxDeprecation],
        ) -> std::result::Result<Self, fln_elab::deprecations::DeprecationError> {
            fln_elab::deprecations::register_syntax(&self.0, entries).map(Sequential)
        }
        fn register_noncomputable(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::noncomputable::NoncomputableError> {
            fln_elab::noncomputable::register(&self.0, declaration).map(Sequential)
        }
        fn register_eliminator_tags(
            self,
            kind: fln_elab::eliminator_tags::TagKind,
            names: &[Name],
        ) -> std::result::Result<Self, fln_elab::eliminator_tags::EliminatorTagError> {
            fln_elab::eliminator_tags::register_module(&self.0, kind, names).map(Sequential)
        }
        fn register_unbox(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::unbox::UnboxError> {
            fln_elab::unbox::register(&self.0, declaration).map(Sequential)
        }
        fn register_never_extract(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::never_extract::NeverExtractError> {
            fln_elab::never_extract::register(&self.0, declaration).map(Sequential)
        }
        fn register_coe_decl(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::coe_decl::CoeDeclError> {
            fln_elab::coe_decl::register(&self.0, declaration).map(Sequential)
        }
        fn register_tagged_return(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::externs::tagged_return::Error> {
            fln_elab::externs::tagged_return::register(&self.0, declaration).map(Sequential)
        }
        fn register_computed_field(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
            fln_elab::computed_fields::tags::register_imported(&self.0, declaration).map(Sequential)
        }
        fn register_match_pattern(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::match_pattern::MatchPatternError> {
            fln_elab::match_pattern::register(&self.0, declaration).map(Sequential)
        }
        fn register_symm(
            self,
            entry: fln_elab::symm::SymmEntry,
        ) -> std::result::Result<Self, fln_elab::symm::SymmRegistryError> {
            fln_elab::symm::register(&self.0, entry).map(Sequential)
        }
        fn register_ext(
            self,
            entry: fln_elab::ext::ExtEntry,
        ) -> std::result::Result<Self, fln_elab::ext::ExtRegistryError> {
            fln_elab::ext::register(&self.0, entry).map(Sequential)
        }
        fn register_congr(
            self,
            entry: fln_elab::congr::StoredCongrEntry,
        ) -> std::result::Result<Self, fln_elab::congr::CongrRegistryError> {
            fln_elab::congr::register(&self.0, entry).map(Sequential)
        }
        fn register_custom_eliminator(
            self,
            entry: fln_elab::custom_eliminators::CustomEliminatorEntry,
        ) -> std::result::Result<Self, fln_elab::custom_eliminators::CustomEliminatorError>
        {
            fln_elab::custom_eliminators::register(&self.0, entry).map(Sequential)
        }
        fn register_grind_patterns(
            self,
            rows: &[fln_elab::grind_patterns::GrindPattern],
        ) -> std::result::Result<Self, fln_elab::grind_patterns::GrindPatternError> {
            fln_elab::grind_patterns::register(&self.0, rows).map(Sequential)
        }
        fn register_defeq(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
            fln_elab::source::scope::simp::defeq::register_imported(&self.0, declaration)
                .map(Sequential)
        }
        fn register_backward_defeq(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::NatDefinitionElabError> {
            fln_elab::source::scope::simp::defeq::register_backward(&self.0, declaration)
                .map(Sequential)
        }
        fn register_reducibility(
            self,
            declaration: &Name,
            status: fln_elab::reducibility::Reducibility,
        ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError> {
            fln_elab::reducibility::register(&self.0, declaration, status).map(Sequential)
        }
        fn register_reducibility_default(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::reducibility::ReducibilityError> {
            fln_elab::reducibility::register_default(&self.0, declaration).map(Sequential)
        }
        fn register_extern(
            self,
            declaration: &Name,
            entries: Vec<fln_elab::externs::ExternEntry>,
        ) -> std::result::Result<Self, fln_elab::externs::ExternError> {
            fln_elab::externs::register(&self.0, declaration, entries).map(Sequential)
        }
        fn register_implemented_by(
            self,
            declaration: &Name,
            implementation: &Name,
        ) -> std::result::Result<Self, fln_elab::implemented_by::ImplementedByError> {
            fln_elab::implemented_by::register(&self.0, declaration, implementation).map(Sequential)
        }
        fn register_imported_csimp(
            self,
            proof: &Name,
        ) -> std::result::Result<Self, fln_elab::csimp::Error> {
            fln_elab::csimp::register_imported(&self.0, proof).map(Sequential)
        }
        fn register_macro_inline(
            self,
            declaration: &Name,
        ) -> std::result::Result<Self, fln_elab::macro_inline::MacroInlineError> {
            fln_elab::macro_inline::register(&self.0, declaration).map(Sequential)
        }
        fn recover_computed_family(
            self,
            family: &Name,
            fields: &[Name],
            inline_fields: &[Name],
            kernel: fln_kernel::verdict::Budget,
            budget: fln_elab::records::RecordBudget,
        ) -> std::result::Result<(Self, bool), fln_elab::computed_fields::ComputedFieldError>
        {
            match fln_elab::computed_fields::recover_imported(
                &self.0,
                family,
                fields,
                inline_fields,
                kernel,
                budget,
            )? {
                Some(env) => Ok((Sequential(env), true)),
                None => Ok((self, false)),
            }
        }
        fn register_structures(
            self,
            rows: &[fln_elab::records::imported::StructureEntry],
        ) -> std::result::Result<Self, fln_elab::records::RecordError> {
            fln_elab::records::imported::register(&self.0, rows).map(Sequential)
        }
        fn finish(self) -> std::result::Result<Environment, InstanceRegistryError> {
            Ok(self.0)
        }
    }

    /// Activating a real closure's metadata through one batched activation gives the
    /// environment, metadata reports, roots and per-module journals that registering
    /// each row through the per-call functions gives (bead `fln-uyuz`). The closure's
    /// declarations are admitted once by the council; the second, identical checked
    /// set comes from the reuse rebuild, which re-proves it by root.
    #[test]
    fn batched_metadata_activation_equals_one_registration_at_a_time() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let roots = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.Data.Zero"];
        let closure = closure(&lib, &roots);
        let inputs = inputs(&closure);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        on_import_stack(|| {
            let base = Engine::from_environment(Environment::new());
            let batched = import(&inputs, &roots, limits(1))
                .expect("the pinned closure imports")
                .into_complete()
                .expect("the pinned closure imports completely");
            assert!(
                batched.modules.iter().any(|report| report.instances > 0)
                    && batched.modules.iter().any(|report| report.classes > 0),
                "the closure carries class and instance metadata"
            );
            let checker = super::super::reuse::CheckerIdentity::of_executable(b"sequential");
            let key = super::super::reuse::ImportClosureKey::compute(
                &inputs,
                &roots,
                &KVMap::new(),
                checker,
            );
            let record = super::super::reuse::ImportReuseRecord::from_admission(
                key,
                checker,
                &KVMap::new(),
                &batched,
            )
            .expect("the admission is recordable");
            let rebuilt = base
                .rebuild_for_test(&inputs, &record)
                .expect("the council's closure re-proves");
            let sequential = base
                .activate_source_metadata_with::<Sequential>(
                    rebuilt,
                    &inputs,
                    &roots,
                    &KVMap::new(),
                    limits(1),
                    None,
                )
                .expect("one registration at a time activates")
                .into_complete()
                .expect("one registration at a time activates completely");
            assert!(
                batched.engine.environment == sequential.engine.environment,
                "the batched and per-call environments differ"
            );
            assert_eq!(batched.result_logical_root, sequential.result_logical_root);
            assert_eq!(batched.modules, sequential.modules);
            assert_eq!(
                batched.contexts.complete.environment, sequential.contexts.complete.environment,
                "complete contexts"
            );

            // A skipped check is invisible on valid metadata, so plant invalid rows
            // over the activated environment: both registrars must refuse each one
            // the same way, and accept the valid control the same way.
            fn outcome<R: Registrar>(
                env: &Environment,
                step: impl Fn(R) -> std::result::Result<R, InstanceRegistryError>,
            ) -> std::result::Result<Environment, InstanceRegistryError> {
                step(R::new(env.clone())).and_then(R::finish)
            }
            let activated = &batched.engine.environment;
            let global = instances::imported::InstanceParameters {
                priority: 1000,
                synth_order: Vec::new(),
                scope: None,
                keys: Vec::new(),
            };
            let scoped = instances::imported::InstanceParameters {
                scope: Some(n("Planted.Scope")),
                ..global.clone()
            };
            let anonymous_scoped = instances::imported::InstanceParameters {
                scope: Some(Name::anonymous()),
                ..global.clone()
            };
            type Answer = std::result::Result<Environment, InstanceRegistryError>;
            type Case<'a> = Box<dyn Fn(&Environment) -> (Answer, Answer) + 'a>;
            let cases: Vec<(&str, Case<'_>)> = vec![
                (
                    "a scoped instance with an anonymous scope",
                    Box::new(|env: &Environment| {
                        let declaration = n("instInhabitedNat");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_instance(&declaration, &anonymous_scoped)
                            }),
                            outcome::<Sequential>(env, |r| {
                                r.register_instance(&declaration, &anonymous_scoped)
                            }),
                        )
                    }),
                ),
                (
                    "a valid global instance additionally registered in a namespace scope",
                    Box::new(|env: &Environment| {
                        let declaration = n("instInhabitedNat");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_instance(&declaration, &scoped)
                            }),
                            outcome::<Sequential>(env, |r| {
                                r.register_instance(&declaration, &scoped)
                            }),
                        )
                    }),
                ),
                (
                    "a declaration that is not an instance",
                    Box::new(|env: &Environment| {
                        let declaration = n("Nat.add");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_instance(&declaration, &global)
                            }),
                            outcome::<Sequential>(env, |r| {
                                r.register_instance(&declaration, &global)
                            }),
                        )
                    }),
                ),
                (
                    "a non-instance declaration registered as a default",
                    Box::new(|env: &Environment| {
                        let declaration = n("Nat.add");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_default(&declaration, 100)
                            }),
                            outcome::<Sequential>(env, |r| r.register_default(&declaration, 100)),
                        )
                    }),
                ),
                (
                    "a default candidate registered twice is preserved",
                    Box::new(|env: &Environment| {
                        let declaration = n("instInhabitedNat");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_default(&declaration, 100)?
                                    .register_default(&declaration, 100)
                            }),
                            outcome::<Sequential>(env, |r| {
                                r.register_default(&declaration, 100)?
                                    .register_default(&declaration, 100)
                            }),
                        )
                    }),
                ),
                (
                    "the valid control: a global upsert of a registered instance",
                    Box::new(|env: &Environment| {
                        let declaration = n("instInhabitedNat");
                        (
                            outcome::<instances::imported::ImportActivation>(env, |r| {
                                r.register_instance(&declaration, &global)
                            }),
                            outcome::<Sequential>(env, |r| {
                                r.register_instance(&declaration, &global)
                            }),
                        )
                    }),
                ),
            ];
            let mut refused = 0;
            for (case, run) in &cases {
                let (batched, sequential) = run(activated);
                assert!(
                    batched == sequential,
                    "{case}: batched {:?}, per-call {:?}",
                    batched.as_ref().err(),
                    sequential.as_ref().err()
                );
                refused += usize::from(batched.is_err());
            }
            assert_eq!(
                refused, 3,
                "three invalid rows are refused; ordinary upserts and repeated defaults succeed"
            );
        });
    }

    /// A refused or exhausted closure is refused the same way at any job count.
    #[test]
    fn a_broken_real_closure_is_refused_identically_at_one_and_several_jobs() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let roots = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.Data.Zero"];
        let mut closure = closure(&lib, &roots);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        let roots = roots.as_slice();
        let refusal = |inputs: &[OleanModuleInput<'_>],
                       limits: &dyn Fn(usize) -> SourceOleanImportLimits| {
            let answers: Vec<OleanCheckError> = [1, 3]
                .into_iter()
                .map(|threads| {
                    let limits = limits(threads);
                    match on_import_stack(move || import(inputs, roots, limits)) {
                        Err(SourceOleanImportError::Check(error)) => *error,
                        other => {
                            panic!("{threads} threads: expected a council refusal, got {other:?}")
                        }
                    }
                })
                .collect();
            assert_eq!(answers[0], answers[1]);
            answers[0].clone()
        };

        // A member missing from the set.
        let without_coe: Vec<_> = inputs(&closure)
            .into_iter()
            .filter(|input| *input.name != n("Init.Coe"))
            .collect();
        assert!(matches!(
            refusal(&without_coe, &limits),
            OleanCheckError::MissingModuleImports { .. }
        ));

        // A planning budget the first module exceeds: the serial door's error,
        // which the frontier would report as a resource non-answer instead.
        let tight = |threads: usize| {
            let mut tight = limits(threads);
            tight.check.max_declarations = 100;
            tight
        };
        assert!(matches!(
            refusal(&inputs(&closure), &tight),
            OleanCheckError::DeclarationLimit { limit: 100, observed } if observed > 100
        ));

        // A corrupted member.
        let coe = closure
            .iter()
            .position(|(name, _)| *name == n("Init.Coe"))
            .expect("Init.Coe is in the closure");
        closure[coe].1[0][0] ^= u8::MAX;
        assert!(matches!(
            refusal(&inputs(&closure), &limits),
            OleanCheckError::ModuleDecode { .. }
        ));
    }

    #[test]
    fn inherited_field_protected_override_tag_is_filtered_while_missing_tags_refuse() {
        let axiom_val = |text: &str| fln_env::constants::AxiomVal {
            base: fln_env::constants::ConstantVal {
                name: n(text),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            is_unsafe: false,
        };
        let parent = axiom_val("DivInvMonoid");
        let default_fn = axiom_val("DivInvMonoid.div._default");
        let real_fn = axiom_val("DivInvMonoid.div_eq_mul_inv");
        let foreign_default = axiom_val("Other.field._default");
        let foreign_parent = axiom_val("Other");
        let env = Engine::from_environment(Environment::new())
            .admit_declarations(
                &[
                    Declaration::Axiom(parent.clone()),
                    Declaration::Axiom(default_fn.clone()),
                    Declaration::Axiom(real_fn.clone()),
                    Declaration::Axiom(foreign_parent),
                    Declaration::Axiom(foreign_default),
                ],
                &KVMap::new(),
                EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
            .environment;
        let module_constants = vec![
            ConstantInfo::Axiom(parent),
            ConstantInfo::Axiom(default_fn),
            ConstantInfo::Axiom(real_fn),
        ];
        let module = n("Mathlib.Algebra.Group.DivInvMonoid");

        // Verified inherited-field override tag is filtered while real tags stay.
        let filtered = filter_inherited_field_protected_tags(
            &module,
            vec![n("DivInvMonoid.div"), n("DivInvMonoid.div_eq_mul_inv")],
            &env,
            &module_constants,
        )
        .unwrap();
        assert_eq!(filtered, vec![n("DivInvMonoid.div_eq_mul_inv")]);

        // Duplicate phantom override tag is still refused.
        let dup = filter_inherited_field_protected_tags(
            &module,
            vec![n("DivInvMonoid.div"), n("DivInvMonoid.div")],
            &env,
            &module_constants,
        );
        assert!(matches!(
            dup,
            Err(SourceOleanImportError::Metadata {
                reason: "a declaration is tagged protected twice",
                ..
            })
        ));

        // Missing tags without an owned ._default / ._autoParam remain unfiltered
        // so register_protected fails closed with UnknownDeclaration.
        let kept_missing = filter_inherited_field_protected_tags(
            &module,
            vec![n("Nat.missing"), n("Other.field")],
            &env,
            &module_constants,
        )
        .unwrap();
        assert_eq!(kept_missing, vec![n("Nat.missing"), n("Other.field")]);
    }
}
