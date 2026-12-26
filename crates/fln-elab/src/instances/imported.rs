//! Search metadata for already checked foreign declarations. This journal is
//! native data, not an admission path or an interpreter for foreign code.
//!
//! Explicit output universes can differ from those inferred from a class type
//! (`univ_out_params`), and prerequisite order belongs to an instance, not its
//! caller. Retain both instead of silently replacing them with local defaults.
use super::*;
use fln_core::expr::BinderInfo;

/// Version 2 adds each instance's stored discrimination-tree path.
const MAGIC: &[u8] = b"FLNIMPI\x02";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassParameters {
    pub out_params: Vec<u32>,
    pub out_level_params: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstanceParameters {
    pub priority: u32,
    /// Absolute positions in the declaration's forall telescope.
    pub synth_order: Vec<u32>,
    /// A scoped registration is retained but is not an ordinary global instance.
    pub scope: Option<Name>,
    /// The pin's discrimination-tree path for the instance's type, as stored
    /// with it (`InstanceEntry.keys`). Empty when unknown: such an instance is
    /// never filtered out of a candidate list.
    pub keys: Vec<super::discr_tree::Key>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Metadata {
    pub classes: OrdMap<Name, ClassParameters>,
    pub instances: OrdMap<Name, InstanceParameters>,
    pub scopes: OrdMap<Name, BTreeSet<Option<Name>>>,
    pub instance_classes: OrdMap<Name, Name>,
}

pub(super) fn name() -> Name {
    Name::from_components(["FrankenLean", "importedInstances", "v2"])
}
fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

fn indices(bytes: &mut &[u8]) -> Result<Vec<u32>, InstanceRegistryError> {
    let count = u32::from_le_bytes(
        take(bytes, 4)?
            .try_into()
            .map_err(|_| InstanceRegistryError::Malformed)?,
    );
    let size = usize::try_from(count)
        .ok()
        .and_then(|n| n.checked_mul(4))
        .ok_or(InstanceRegistryError::Limit)?;
    // Prove the entire storage fits before allocating from its encoded length.
    let data = take(bytes, size)?;
    let mut seen = BTreeSet::new();
    let mut values = Vec::with_capacity(data.len() / 4);
    for chunk in data.as_chunks::<4>().0 {
        let value = u32::from_le_bytes(*chunk);
        if !seen.insert(value) {
            return Err(InstanceRegistryError::Malformed);
        }
        values.push(value);
    }
    Ok(values)
}
fn write_indices(values: &[u32], bytes: &mut Vec<u8>) -> Result<(), InstanceRegistryError> {
    let added = values
        .len()
        .checked_mul(4)
        .and_then(|n| n.checked_add(4))
        .ok_or(InstanceRegistryError::Limit)?;
    if bytes.len().saturating_add(added) > MAX_ENTRY_BYTES {
        return Err(InstanceRegistryError::Limit);
    }
    bytes.extend(
        u32::try_from(values.len())
            .map_err(|_| InstanceRegistryError::Limit)?
            .to_le_bytes(),
    );
    for value in values {
        bytes.extend(value.to_le_bytes());
    }
    Ok(())
}

fn telescope(info: &ConstantInfo) -> Result<Vec<BinderInfo>, InstanceRegistryError> {
    let mut current = &info.constant_val().type_;
    let mut binders = Vec::new();
    for _ in 0..MAX_ENTRY_BYTES {
        match current.node() {
            ExprNode::ForallE {
                binder_info, body, ..
            } => {
                binders.push(*binder_info);
                current = body;
            }
            ExprNode::MData { expr, .. } => current = expr,
            _ => return Ok(binders),
        }
    }
    Err(InstanceRegistryError::Limit)
}
fn validate_indices(values: &[u32], bound: usize) -> Result<(), InstanceRegistryError> {
    let mut seen = BTreeSet::new();
    for value in values {
        if usize::try_from(*value).map_or(true, |v| v >= bound) || !seen.insert(*value) {
            return Err(InstanceRegistryError::Malformed);
        }
    }
    Ok(())
}
fn validate_parameters(
    env: &Environment,
    class: &Name,
    parameters: &ClassParameters,
) -> Result<(), InstanceRegistryError> {
    validate_class(env, class)?;
    if parameters.out_level_params.is_empty() {
        let mut remaining = MAX_ENTRY_BYTES;
        if let Some(Ok(Some(arity))) = env.base_class_forall_sort_arity(class, &mut remaining) {
            return validate_indices(&parameters.out_params, arity as usize);
        }
    }
    let info = env
        .find(class)
        .ok_or_else(|| InstanceRegistryError::UnknownDeclaration(class.clone()))?;
    validate_indices(&parameters.out_params, telescope(info)?.len())?;
    validate_indices(
        &parameters.out_level_params,
        info.constant_val().level_params.len(),
    )
}
fn validate_order(
    env: &Environment,
    declaration: &Name,
    parameters: &InstanceParameters,
) -> Result<Name, InstanceRegistryError> {
    let mut remaining = MAX_ENTRY_BYTES;
    let (class, binders) = match env.base_instance_type_head(declaration, &mut remaining) {
        Some(fln_env::base_layer::BaseInstanceTypeHead::UnsupportedDecl) => {
            return Err(InstanceRegistryError::InvalidInstance(declaration.clone()));
        }
        Some(fln_env::base_layer::BaseInstanceTypeHead::BudgetExhausted) => {
            return Err(InstanceRegistryError::Limit);
        }
        Some(fln_env::base_layer::BaseInstanceTypeHead::HeadConst(binders, head_name))
            if env.is_safe_abbrev_defn(&head_name) == Some(false) =>
        {
            (head_name, binders)
        }
        _ => {
            let class = validate_instance(env, declaration)?;
            let info = env
                .find(declaration)
                .ok_or_else(|| InstanceRegistryError::UnknownDeclaration(declaration.clone()))?;
            // Synthesis positions index the Reference's reducing telescope
            // (computeSynthOrder), so an abbreviation's binders count too.
            let (binders, _) = instance_telescope(env, &info.constant_val().type_)
                .ok_or_else(|| InstanceRegistryError::InvalidInstance(declaration.clone()))?;
            (class, binders)
        }
    };
    validate_indices(&parameters.synth_order, binders.len())?;
    let expected: Vec<_> = binders
        .iter()
        .enumerate()
        .filter_map(|(i, binder)| (*binder == BinderInfo::InstImplicit).then_some(i))
        .collect();
    if parameters.synth_order.len() != expected.len()
        || parameters
            .synth_order
            .iter()
            .any(|i| !expected.contains(&(*i as usize)))
        || parameters.scope.as_ref().is_some_and(Name::is_anonymous)
    {
        return Err(InstanceRegistryError::Malformed);
    }
    Ok(class)
}

/// The imported-instance journal's content identity, if the journal exists.
#[cfg(test)]
pub(super) fn journal_digest(env: &Environment) -> Option<[u8; 32]> {
    env.extension(&name())
        .map(|extension| extension.content_digest().0)
}

/// Read the authoritative imported class policies for native artifact export.
/// Instance models are inspected separately when this module registers their
/// declarations again. Row traversal, payload bytes and declaration telescope
/// visits are charged before use.
pub(super) fn export_classes(
    env: &Environment,
    work_left: &mut usize,
) -> Result<(OrdMap<Name, ClassParameters>, usize), InstanceRegistryError> {
    let Some(extension) = env.extension(&name()) else {
        return Ok((OrdMap::new(), 0));
    };
    if extension.descriptor != descriptor() {
        return Err(InstanceRegistryError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(InstanceRegistryError::Limit);
    }
    let mut result = OrdMap::new();
    let mut bytes_read = 0usize;
    let charge = |left: &mut usize, amount: usize| -> Result<(), InstanceRegistryError> {
        *left = left
            .checked_sub(amount)
            .ok_or(InstanceRegistryError::Limit)?;
        Ok(())
    };
    for (entry, validation) in env.metadata_validation_entries(&name()) {
        charge(work_left, 1)?;
        charge(work_left, entry.payload.len())?;
        bytes_read += entry.payload.len();
        if entry.payload.len() > MAX_ENTRY_BYTES {
            return Err(InstanceRegistryError::Limit);
        }
        let mut bytes = entry
            .payload
            .strip_prefix(MAGIC)
            .ok_or(InstanceRegistryError::Malformed)?;
        match take(&mut bytes, 1)?[0] {
            1 => continue,
            0 => {}
            _ => return Err(InstanceRegistryError::Malformed),
        }
        let class = read_name(&mut bytes)?;
        let parameters = ClassParameters {
            out_params: indices(&mut bytes)?,
            out_level_params: indices(&mut bytes)?,
        };
        if !bytes.is_empty() {
            return Err(InstanceRegistryError::Malformed);
        }
        validate_class(validation, &class)?;
        let info = validation
            .find(&class)
            .ok_or(InstanceRegistryError::Malformed)?
            .constant_val();
        let mut type_ = &info.type_;
        let mut binders = 0;
        loop {
            charge(work_left, 1)?;
            match type_.node() {
                ExprNode::ForallE { body, .. } => {
                    binders += 1;
                    type_ = body;
                }
                ExprNode::MData { expr, .. } => type_ = expr,
                _ => break,
            }
        }
        validate_indices(&parameters.out_params, binders)?;
        validate_indices(&parameters.out_level_params, info.level_params.len())?;
        result.insert(class, parameters);
    }
    Ok((result, bytes_read))
}

/// Read the original index of an imported instance that this module registers
/// again. Native search keeps these imported paths and prerequisite schedules;
/// the exporter must compare them with the newly derived registration before
/// publishing it. Unselected instances retain their admitted import identity
/// and need no telescope walk or allocation here.
pub(super) fn export_instances(
    env: &Environment,
    declarations: &BTreeSet<Name>,
    work_left: &mut usize,
) -> Result<(BTreeMap<Name, InstanceParameters>, usize), InstanceRegistryError> {
    if declarations.is_empty() {
        return Ok((BTreeMap::new(), 0));
    }
    let Some(extension) = env.extension(&name()) else {
        return Ok((BTreeMap::new(), 0));
    };
    if extension.descriptor != descriptor() {
        return Err(InstanceRegistryError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(InstanceRegistryError::Limit);
    }
    let mut result = BTreeMap::new();
    let mut bytes_read = 0usize;
    for (entry, validation) in env.metadata_validation_entries(&name()) {
        *work_left = work_left
            .checked_sub(entry.payload.len().saturating_add(1))
            .ok_or(InstanceRegistryError::Limit)?;
        bytes_read += entry.payload.len();
        if entry.payload.len() > MAX_ENTRY_BYTES {
            return Err(InstanceRegistryError::Limit);
        }
        let mut bytes = entry
            .payload
            .strip_prefix(MAGIC)
            .ok_or(InstanceRegistryError::Malformed)?;
        match take(&mut bytes, 1)?[0] {
            0 => continue,
            1 => {}
            _ => return Err(InstanceRegistryError::Malformed),
        }
        let declaration = read_name(&mut bytes)?;
        if !declarations.contains(&declaration) {
            continue;
        }
        let priority = u32::from_le_bytes(
            take(&mut bytes, 4)?
                .try_into()
                .map_err(|_| InstanceRegistryError::Malformed)?,
        );
        let scope = match take(&mut bytes, 1)?[0] {
            0 => None,
            1 => Some(read_name(&mut bytes)?),
            _ => return Err(InstanceRegistryError::Malformed),
        };
        let parameters = InstanceParameters {
            priority,
            scope,
            synth_order: indices(&mut bytes)?,
            keys: super::discr_tree::read_keys(&mut bytes)?,
        };
        if !bytes.is_empty()
            || declaration.is_anonymous()
            || !validation.contains(&declaration)
            || parameters.scope.as_ref().is_some_and(Name::is_anonymous)
        {
            return Err(InstanceRegistryError::Malformed);
        }
        result.insert(declaration, parameters);
    }
    Ok((result, bytes_read))
}

pub(super) fn read_from(
    env: &Environment,
    mut result: Metadata,
    start: usize,
) -> Result<Metadata, InstanceRegistryError> {
    let Some(extension) = env.extension(&name()) else {
        return Ok(Metadata::default());
    };
    if extension.descriptor != descriptor() {
        return Err(InstanceRegistryError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(InstanceRegistryError::Limit);
    }
    let journal = name();
    let rows = env.metadata_validation_entries(&journal).skip(start);
    for row in fln_parse::shares::read_rows(rows, 256, |(entry, validation)| {
        Row::read(validation, &entry.payload)
    }) {
        result.record(row?);
    }
    Ok(result)
}

/// A valid row of the journal.
enum Row {
    Class(Name, ClassParameters),
    /// An instance, its parameters and the class it is of.
    Instance(Name, InstanceParameters, Name),
}

impl Row {
    fn read(env: &Environment, payload: &[u8]) -> Result<Self, InstanceRegistryError> {
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(InstanceRegistryError::Limit);
        }
        let mut bytes: &[u8] = payload;
        if take(&mut bytes, MAGIC.len())? != MAGIC {
            return Err(InstanceRegistryError::Malformed);
        }
        let tag = take(&mut bytes, 1)?[0];
        let declaration = read_name(&mut bytes)?;
        let row = match tag {
            0 => {
                let parameters = ClassParameters {
                    out_params: indices(&mut bytes)?,
                    out_level_params: indices(&mut bytes)?,
                };
                validate_parameters(env, &declaration, &parameters)?;
                Self::Class(declaration, parameters)
            }
            1 => {
                let priority = u32::from_le_bytes(
                    take(&mut bytes, 4)?
                        .try_into()
                        .map_err(|_| InstanceRegistryError::Malformed)?,
                );
                let scope = match take(&mut bytes, 1)?[0] {
                    0 => None,
                    1 => Some(read_name(&mut bytes)?),
                    _ => return Err(InstanceRegistryError::Malformed),
                };
                let parameters = InstanceParameters {
                    priority,
                    scope,
                    synth_order: indices(&mut bytes)?,
                    keys: super::discr_tree::read_keys(&mut bytes)?,
                };
                let class = validate_order(env, &declaration, &parameters)?;
                Self::Instance(declaration, parameters, class)
            }
            _ => return Err(InstanceRegistryError::Malformed),
        };
        if !bytes.is_empty() {
            return Err(InstanceRegistryError::Malformed);
        }
        Ok(row)
    }
}

impl Metadata {
    /// Validate one journal row and fold it in, as [`read_from`] does for each row in
    /// journal order.
    fn apply(&mut self, env: &Environment, payload: &[u8]) -> Result<(), InstanceRegistryError> {
        self.record(Row::read(env, payload)?);
        Ok(())
    }

    /// A later row for a name replaces the earlier one.
    fn record(&mut self, row: Row) {
        match row {
            Row::Class(class, parameters) => {
                self.classes.insert(class, parameters);
            }
            Row::Instance(declaration, parameters, class) => {
                self.instance_classes.insert(declaration.clone(), class);
                self.scopes
                    .or_default(declaration.clone())
                    .insert(parameters.scope.clone());
                self.instances.insert(declaration, parameters);
            }
        }
    }
}

/// This journal's row for a class (tag 0).
fn class_metadata_payload(
    class: &Name,
    parameters: &ClassParameters,
) -> Result<Vec<u8>, InstanceRegistryError> {
    let mut payload = MAGIC.to_vec();
    payload.push(0);
    write_name(class, &mut payload)?;
    write_indices(&parameters.out_params, &mut payload)?;
    write_indices(&parameters.out_level_params, &mut payload)?;
    Ok(payload)
}

/// This journal's row for an instance (tag 1).
fn instance_metadata_payload(
    declaration: &Name,
    parameters: &InstanceParameters,
) -> Result<Vec<u8>, InstanceRegistryError> {
    let mut payload = MAGIC.to_vec();
    payload.push(1);
    write_name(declaration, &mut payload)?;
    payload.extend(parameters.priority.to_le_bytes());
    payload.push(u8::from(parameters.scope.is_some()));
    if let Some(scope) = &parameters.scope {
        write_name(scope, &mut payload)?;
    }
    write_indices(&parameters.synth_order, &mut payload)?;
    super::discr_tree::write_keys(&parameters.keys, &mut payload)?;
    Ok(payload)
}

fn append(env: &Environment, payload: Vec<u8>) -> Result<Environment, InstanceRegistryError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(InstanceRegistryError::Limit);
    }
    let env = if env.extension(&name()).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| InstanceRegistryError::Malformed)?
    } else {
        env.clone()
    };
    if env
        .extension(&name())
        .is_some_and(|extension| extension.len() >= MAX_ROWS)
    {
        return Err(InstanceRegistryError::Limit);
    }
    env.push_extension_entry(&name(), payload)
        .map_err(|_| InstanceRegistryError::Malformed)
}

/// Activate class metadata only over an existing admitted class declaration.
/// Later journal entries replace earlier metadata, as the foreign extension does.
pub fn register_class(
    env: &Environment,
    class: &Name,
    parameters: &ClassParameters,
) -> Result<Environment, InstanceRegistryError> {
    validate_parameters(env, class, parameters)?;
    let env = super::register_class(env, class)?;
    append(&env, class_metadata_payload(class, parameters)?)
}

/// Preserve the foreign prerequisite permutation and priority. Scoped entries
/// remain dormant; importing them must never grant global instance visibility.
pub fn register_instance(
    env: &Environment,
    declaration: &Name,
    parameters: &InstanceParameters,
) -> Result<Environment, InstanceRegistryError> {
    // Foreign models already carry their registration-time path and schedule.
    // Use the same legacy ordinary rows as batched activation; native capture
    // must not derive a replacement from the importing environment's statuses.
    ImportActivation::new(env.clone())
        .register_instance(declaration, parameters)?
        .finish()
}

/// Activation of an import's class, instance and default-instance journals while
/// its admitted constants stay fixed (bead `fln-uyuz`).
///
/// Row by row this is [`register_class`], [`register_instance`] and
/// [`super::defaults::register`]: the same checks, in the same order, against the
/// same journal state, appending the same rows in the same order. It differs only
/// in keeping that state. Those functions re-read and re-validate every earlier row
/// on each call (including an `instance_telescope` per instance), which made
/// activating the pinned `Init` closure quadratic in its instances.
///
/// Re-reading cannot change an answer here. The constants do not change while this
/// runs, so a row validated once stays valid, and every registration accepted here
/// leaves the journals in a state [`InstanceRegistry::read`] accepts. [`Self::finish`]
/// still reads each journal it touched once, so a disagreement between the kept
/// state and the journals is refused, never trusted.
///
/// Each step consumes the activation: an error drops it, exactly as an error from
/// the per-call functions leaves the caller with no successor environment.
#[derive(Debug)]
pub struct ImportActivation {
    env: Environment,
    registry: Option<(InstanceRegistry, super::Positions)>,
    defaults: Option<usize>,
    structures: Option<crate::records::imported::Activation>,
    grind_patterns: crate::grind_patterns::Activation,
}

/// The ordinary registry as [`InstanceRegistry::read`] would find it in `env`,
/// read on first use.
fn kept<'a>(
    slot: &'a mut Option<(InstanceRegistry, super::Positions)>,
    env: &Environment,
) -> Result<&'a mut (InstanceRegistry, super::Positions), InstanceRegistryError> {
    match slot {
        Some(kept) => Ok(kept),
        None => Ok(slot.insert(InstanceRegistry::read_unsorted(env)?)),
    }
}

/// How many rows the ordinary registry journal holds: the next row's order.
fn ordinary_rows(env: &Environment) -> usize {
    env.extension(&super::extension_name())
        .map_or(0, |state| state.len())
}

impl ImportActivation {
    pub fn new(env: Environment) -> Self {
        Self {
            env,
            registry: None,
            defaults: None,
            structures: None,
            grind_patterns: crate::grind_patterns::Activation::default(),
        }
    }

    /// The environment with every registration so far.
    pub fn environment(&self) -> &Environment {
        &self.env
    }

    /// [`register_class`].
    pub fn register_class(
        mut self,
        class: &Name,
        parameters: &ClassParameters,
    ) -> Result<Self, InstanceRegistryError> {
        validate_parameters(&self.env, class, parameters)?;
        let (registry, positions) = kept(&mut self.registry, &self.env)?;
        validate_class(&self.env, class)?;
        let mut env = self.env.clone();
        if !registry.is_class(class) {
            let order = ordinary_rows(&env);
            let row = super::class_payload(class)?;
            env = super::append(&env, row.clone())?;
            registry.apply_row(&env, positions, order, &row)?;
        }
        let row = class_metadata_payload(class, parameters)?;
        env = append(&env, row.clone())?;
        registry.imported.apply(&env, &row)?;
        self.env = env;
        Ok(self)
    }

    /// [`register_instance`].
    pub fn register_instance(
        mut self,
        declaration: &Name,
        parameters: &InstanceParameters,
    ) -> Result<Self, InstanceRegistryError> {
        validate_order(&self.env, declaration, parameters)?;
        let (registry, positions) = kept(&mut self.registry, &self.env)?;
        let class = validate_instance(&self.env, declaration)?;
        if !registry.is_class(&class) {
            return Err(InstanceRegistryError::UnknownClass(class));
        }
        let (tag, scope) = match &parameters.scope {
            Some(scope) => (3, Some(scope)),
            None => (2, None),
        };
        let order = ordinary_rows(&self.env);
        let row = super::instance_payload(tag, &class, declaration, parameters.priority, scope)?;
        let mut env = super::append(&self.env, row.clone())?;
        registry.apply_row(&env, positions, order, &row)?;
        let row = instance_metadata_payload(declaration, parameters)?;
        env = append(&env, row.clone())?;
        registry.imported.apply(&env, &row)?;
        self.env = env;
        Ok(self)
    }

    /// [`super::defaults::register`].
    pub fn register_default(
        mut self,
        declaration: &Name,
        priority: u32,
    ) -> Result<Self, InstanceRegistryError> {
        let existing = match &mut self.defaults {
            Some(existing) => existing,
            None => self
                .defaults
                .insert(super::defaults::read(&self.env)?.len()),
        };
        if *existing >= MAX_ROWS {
            return Err(InstanceRegistryError::Limit);
        }
        let class = validate_instance(&self.env, declaration)?;
        let (registry, _) = kept(&mut self.registry, &self.env)?;
        if !registry.is_class(&class) {
            return Err(InstanceRegistryError::UnknownClass(class));
        }
        self.env = super::defaults::append(&self.env, declaration, priority)?;
        *existing += 1;
        Ok(self)
    }

    /// Record an imported `export` alias in the environment being activated.
    /// The alias journal is not one this activation keeps or reads, so the
    /// kept class and instance state stays exact.
    pub fn register_alias(
        mut self,
        alias: &Name,
        declaration: &Name,
    ) -> Result<Self, crate::aliases::AliasError> {
        self.env = crate::aliases::register(&self.env, alias, declaration)?;
        Ok(self)
    }

    /// Retain actual namespace registrations independently of export aliases.
    pub fn register_namespaces(mut self, names: &[Name]) -> Result<Self, InstanceRegistryError> {
        self.env = crate::namespaces::register_module(&self.env, names)?;
        Ok(self)
    }

    /// Record one imported module's `protected` declarations in the environment
    /// being activated. Like the alias journal, it is not one this activation
    /// keeps or reads.
    pub fn register_protected(
        mut self,
        declarations: &[Name],
    ) -> Result<Self, crate::protected_names::ProtectedError> {
        self.env = crate::protected_names::register_module(&self.env, declarations)?;
        Ok(self)
    }

    /// Retain one checked module's internal auxiliary-recursor tags. This
    /// journal does not affect the kept class or instance state.
    pub fn register_aux_recursors(
        mut self,
        declarations: &[Name],
    ) -> Result<Self, crate::aux_recursors::AuxRecursorError> {
        self.env = crate::aux_recursors::register_module(&self.env, declarations)?;
        Ok(self)
    }

    /// Retain one checked module's original declaration kinds behind exported
    /// `Axiom` headers (`Lean.privateConstKindsExt`).
    pub fn register_original_const_kinds(
        mut self,
        entries: &[crate::original_const_kinds::OriginalConstKindEntry],
    ) -> Result<Self, crate::original_const_kinds::OriginalConstKindError> {
        self.env = crate::original_const_kinds::register_module(&self.env, entries)?;
        Ok(self)
    }

    /// Record one imported module's delaborator tags. This journal, which the printer
    /// reads, does not affect the kept class or instance state.
    pub fn register_delaborator_tags(
        mut self,
        tags: &[crate::delaborator_tags::DelaboratorTag],
    ) -> Result<Self, crate::delaborator_tags::DelaboratorTagError> {
        self.env = crate::delaborator_tags::register_module(&self.env, tags)?;
        Ok(self)
    }

    /// Preserve coercion printer registrations without changing instance search.
    pub fn register_coercions(
        mut self,
        rows: &[(Name, crate::delaborator_tags::CoeFnInfo)],
    ) -> Result<Self, crate::delaborator_tags::DelaboratorTagError> {
        self.env = crate::delaborator_tags::coercions::register(&self.env, rows)?;
        Ok(self)
    }

    /// Restore the module's equation-generation options after its declarations pass admission.
    pub fn register_equation_options(
        mut self,
        rows: &[(Name, fln_core::options::EquationOptions)],
    ) -> Result<Self, crate::source::scope::simp::SimpSetError> {
        self.env = crate::source::scope::simp::equations::register_options(&self.env, rows)?;
        Ok(self)
    }

    /// Record an imported module's matcher metadata (`Lean.Meta.Match.Extension.extension`)
    /// after its declarations pass admission.
    pub fn register_matcher_infos(
        mut self,
        rows: &[crate::source::matcher::journal::ImportedRow],
    ) -> Result<Self, crate::NatDefinitionElabError> {
        self.env = crate::source::matcher::journal::push_imported_batch(&self.env, rows)?;
        Ok(self)
    }

    /// Record one imported module's `@[deprecated]` entries. This journal, which name
    /// resolution reports from, does not affect the kept class or instance state.
    pub fn register_deprecations(
        mut self,
        entries: &[crate::deprecations::Deprecation],
    ) -> Result<Self, crate::deprecations::DeprecationError> {
        self.env = crate::deprecations::register_module(&self.env, entries)?;
        Ok(self)
    }

    /// Diagnostic metadata only. This cannot register or activate a parser.
    pub fn register_syntax_deprecations(
        mut self,
        entries: &[crate::deprecations::SyntaxDeprecation],
    ) -> Result<Self, crate::deprecations::DeprecationError> {
        self.env = crate::deprecations::register_syntax(&self.env, entries)?;
        Ok(self)
    }

    /// Record a checked owning module's noncomputable tag. This changes no
    /// instance candidate or cached typeclass metadata.
    pub fn register_noncomputable(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::noncomputable::NoncomputableError> {
        self.env = crate::noncomputable::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain an admitted module's distinct expected-type or sparse-cases tags.
    /// Ownership is checked by the importer before native header validation.
    pub fn register_eliminator_tags(
        mut self,
        kind: crate::eliminator_tags::TagKind,
        names: &[Name],
    ) -> Result<Self, crate::eliminator_tags::EliminatorTagError> {
        self.env = crate::eliminator_tags::register_module(&self.env, kind, names)?;
        Ok(self)
    }

    /// Retain the owning module's checked nonrecursive inductive `[unbox]` tag.
    pub fn register_unbox(mut self, declaration: &Name) -> Result<Self, crate::unbox::UnboxError> {
        self.env = crate::unbox::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain the owning module's closed-call extraction/CSE inhibition tag.
    pub fn register_never_extract(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::never_extract::NeverExtractError> {
        self.env = crate::never_extract::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain the checked owning module's coercion expansion tag. Tagging alone
    /// grants no reduction or admission authority to its declaration.
    pub fn register_coe_decl(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::coe_decl::CoeDeclError> {
        self.env = crate::coe_decl::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain the owning module's extern result ABI tag. The compiler checks
    /// its extern and non-scalar requirements when it emits the declaration.
    pub fn register_tagged_return(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::externs::tagged_return::Error> {
        self.env = crate::externs::tagged_return::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain a checked owning module's logical computed-field tag. This does
    /// not create a cached representation or select a runtime implementation.
    pub fn register_computed_field(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::NatDefinitionElabError> {
        self.env = crate::computed_fields::tags::register_imported(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain a checked owning module's pattern-expansion tag without changing
    /// cached class or instance metadata. Registration requires a visible definition.
    pub fn register_match_pattern(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::match_pattern::MatchPatternError> {
        self.env = crate::match_pattern::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain a global/scoped symmetry row after the importer has validated its
    /// declaration and key names in the recording module's checked import closure.
    pub fn register_symm(
        mut self,
        entry: crate::symm::SymmEntry,
    ) -> Result<Self, crate::symm::SymmRegistryError> {
        self.env = crate::symm::register(&self.env, entry)?;
        Ok(self)
    }

    /// Retain a global/scoped extensionality row after the importer has validated its
    /// declaration and key names in the recording module's checked import closure.
    pub fn register_ext(
        mut self,
        entry: crate::ext::ExtEntry,
    ) -> Result<Self, crate::ext::ExtRegistryError> {
        self.env = crate::ext::register(&self.env, entry)?;
        Ok(self)
    }

    /// Retain a global/scoped `simp` congruence row after the importer has validated
    /// its theorem and target function in the recording module's checked import closure.
    pub fn register_congr(
        mut self,
        entry: crate::congr::StoredCongrEntry,
    ) -> Result<Self, crate::congr::CongrRegistryError> {
        self.env = crate::congr::register(&self.env, entry)?;
        Ok(self)
    }

    /// Retain a global/scoped custom `cases`/`induction` eliminator row after the
    /// importer has validated its declaration and target types in the recording
    /// module's checked import closure.
    pub fn register_custom_eliminator(
        mut self,
        entry: crate::custom_eliminators::CustomEliminatorEntry,
    ) -> Result<Self, crate::custom_eliminators::CustomEliminatorError> {
        self.env = crate::custom_eliminators::register(&self.env, entry)?;
        Ok(self)
    }

    /// Append validated explicit E-matching groups without admitting any proof.
    /// The importer checks every referenced declaration in its recording
    /// module's dependency closure before invoking this metadata-only bridge.
    pub fn register_grind_patterns(
        mut self,
        rows: &[crate::grind_patterns::GrindPattern],
    ) -> Result<Self, crate::grind_patterns::GrindPatternError> {
        self.env = self.grind_patterns.register(&self.env, rows)?;
        Ok(self)
    }

    /// Record an imported `@[defeq]` tag
    /// ([`crate::source::scope::simp::defeq::register_imported`]). The tag journal is
    /// not one this activation keeps or reads.
    pub fn register_defeq(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::NatDefinitionElabError> {
        self.env = crate::source::scope::simp::defeq::register_imported(&self.env, declaration)?;
        Ok(self)
    }

    /// Record a backward-only equation tag without promoting it to a strict
    /// `dsimp` rule or changing the kept class/instance activation state.
    pub fn register_backward_defeq(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::NatDefinitionElabError> {
        self.env = crate::source::scope::simp::defeq::register_backward(&self.env, declaration)?;
        Ok(self)
    }

    /// Record one imported reducibility status in the environment being
    /// activated ([`crate::reducibility::register`]). The reducibility journal is
    /// not one this activation keeps or reads, so the kept class and instance
    /// state stays exact.
    pub fn register_reducibility(
        mut self,
        declaration: &Name,
        status: crate::reducibility::Reducibility,
    ) -> Result<Self, crate::reducibility::ReducibilityError> {
        self.env = crate::reducibility::register(&self.env, declaration, status)?;
        Ok(self)
    }

    /// Retain the pin's absent-attribute default independently of kernel hints.
    /// Explicit imported statuses keep precedence and no wire row is invented.
    pub fn register_reducibility_default(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::reducibility::ReducibilityError> {
        self.env = crate::reducibility::register_default(&self.env, declaration)?;
        Ok(self)
    }

    /// Retain explicit imported extern intentions for an admitted declaration.
    /// This separate journal does not change kept class or instance state.
    pub fn register_extern(
        mut self,
        declaration: &Name,
        entries: Vec<crate::externs::ExternEntry>,
    ) -> Result<Self, crate::externs::ExternError> {
        self.env = crate::externs::register(&self.env, declaration, entries)?;
        Ok(self)
    }

    /// Record an imported `@[macro_inline]` tag ([`crate::macro_inline::register`]). This
    /// separate journal does not change kept class or instance state.
    pub fn register_macro_inline(
        mut self,
        declaration: &Name,
    ) -> Result<Self, crate::macro_inline::MacroInlineError> {
        self.env = crate::macro_inline::register(&self.env, declaration)?;
        Ok(self)
    }

    /// Recover a native computed family only after its complete logical and
    /// generated implementation inventory has been checked and regenerated.
    pub fn recover_computed_family(
        mut self,
        family: &Name,
        fields: &[Name],
        inline_fields: &[Name],
        kernel: fln_kernel::verdict::Budget,
        budget: crate::records::RecordBudget,
    ) -> Result<(Self, bool), crate::computed_fields::ComputedFieldError> {
        let recovered = crate::computed_fields::recover_imported(
            &self.env,
            family,
            fields,
            inline_fields,
            kernel,
            budget,
        )?;
        let present = recovered.is_some();
        if let Some(environment) = recovered {
            self.env = environment;
        }
        Ok((self, present))
    }

    /// Retain a compatible imported executable replacement. Logical constants
    /// and the kept class/instance registries remain unchanged.
    pub fn register_implemented_by(
        mut self,
        declaration: &Name,
        implementation: &Name,
    ) -> Result<Self, crate::implemented_by::ImplementedByError> {
        self.env = crate::implemented_by::register(&self.env, declaration, implementation)?;
        Ok(self)
    }

    /// Retain a validated imported `@[csimp]` theorem (`Lean.Compiler.CSimp.ext`).
    pub fn register_imported_csimp(mut self, proof: &Name) -> Result<Self, crate::csimp::Error> {
        self.env = crate::csimp::register_imported(&self.env, proof)?;
        Ok(self)
    }

    /// Retain this module's original structure identities after checked
    /// constructor/projection validation. These journals do not affect the kept
    /// class or instance state, and no declarations are added by registration.
    pub fn register_structures(
        mut self,
        rows: &[crate::records::imported::StructureEntry],
    ) -> Result<Self, crate::records::RecordError> {
        if rows.is_empty() {
            return Ok(self);
        }
        let state = match self.structures.take() {
            Some(state) => state,
            None => crate::records::imported::Activation::read(&self.env)?,
        };
        let (state, env) = state.register(&self.env, rows)?;
        self.structures = Some(state);
        self.env = env;
        Ok(self)
    }

    /// The activated environment, once each journal touched has been read back
    /// whole and found to agree.
    pub fn finish(self) -> Result<Environment, InstanceRegistryError> {
        if self.registry.is_some() {
            InstanceRegistry::read(&self.env)?;
        }
        if self.defaults.is_some() {
            super::defaults::read(&self.env)?;
        }
        if self.structures.is_some() {
            crate::records::imported::ImportedStructures::read(&self.env).map_err(|error| {
                if error == crate::records::RecordError::ResourceLimit {
                    InstanceRegistryError::Limit
                } else {
                    InstanceRegistryError::Malformed
                }
            })?;
        }
        Ok(self.env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_metadata_cannot_be_hidden_by_a_missing_ordinary_registry() {
        for bytes in [vec![], MAGIC.to_vec(), [MAGIC, &[9]].concat()] {
            let env = Environment::new()
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&name(), bytes)
                .unwrap();
            assert!(InstanceRegistry::read(&env).is_err());
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let env = Environment::new().register_extension(foreign).unwrap();
        assert!(InstanceRegistry::read(&env).is_err());
    }

    #[test]
    fn encoded_index_counts_are_checked_before_allocation() {
        let bytes = u32::MAX.to_le_bytes();
        assert!(indices(&mut bytes.as_slice()).is_err());
        let mut bytes = Vec::new();
        write_indices(&[2, 0, 1], &mut bytes).unwrap();
        assert_eq!(indices(&mut bytes.as_slice()).unwrap(), [2, 0, 1]);
        let mut duplicate = Vec::new();
        write_indices(&[1, 1], &mut duplicate).unwrap();
        assert!(indices(&mut duplicate.as_slice()).is_err());
    }
}
