//! Checked imported rules retain their named set, scope and origin orientation.
//! The proof payload is shared with the default importer and is already oriented;
//! the outer direction controls origin identity, never a second proof reversal.
use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportedNamedSimpRule {
    pub set: Name,
    pub rule: ImportedSimpRule,
    pub namespace: Option<Name>,
    pub post: bool,
    pub origin_reverse: bool,
}

/// Append a batch without touching default simp. All declarations must already
/// be admitted; an error publishes no prefix and never mutates the input.
pub fn import_rules(
    env: &Environment,
    rules: &[ImportedNamedSimpRule],
) -> Result<Environment, SimpSetError> {
    validate_journal(env)?;
    let (count, bytes) = env
        .extension(&journal_name())
        .map_or((0, 0), |state| (state.len(), state.payload_bytes()));
    check_journal_capacity(
        count.checked_add(rules.len()).ok_or(SimpSetError::Limit)?,
        bytes,
    )?;
    let mut next = env.clone();
    for imported in rules {
        match &imported.rule {
            ImportedSimpRule::Erase { .. } => return Err(SimpSetError::Malformed),
            ImportedSimpRule::Unfold { .. } | ImportedSimpRule::UnfoldTheorems { .. }
                if imported.origin_reverse =>
            {
                return Err(SimpSetError::Malformed);
            }
            _ => {}
        }
        if !is_journal_set(&imported.set) {
            return Err(SimpSetError::Malformed);
        }
        let row = LocalRegistration {
            set: imported.set.clone(),
            post: imported.post,
            origin_reverse: imported.origin_reverse,
            payload: imported.rule.payload(env)?.into(),
        };
        next = append(&next, encode(&row, imported.namespace.as_ref())?)?;
    }
    Ok(next)
}
