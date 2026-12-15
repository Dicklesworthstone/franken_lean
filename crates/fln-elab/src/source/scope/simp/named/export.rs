//! Export persistent named simp registrations through the checked default-simp
//! projection. Scope, phase, and the source origin's direction belong to the
//! named wrapper; registration-time proof snapshots belong to its inner row.
use super::super::export::{self as default_export, Kind};
use super::super::{SimpSetError, check_journal_capacity};
use super::{MAX_ROW_BYTES, decode, descriptor};
use fln_core::name::Name;
use fln_env::environment::Environment;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub set: Name,
    pub scope: Option<Name>,
    pub kind: Kind,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Registrations {
    pub entries: Vec<Entry>,
    pub work: usize,
    pub bytes_examined: usize,
}

/// Isolate only the default-simp slot, preserving each input's own constants
/// and other metadata. The base remains the module's import snapshot; the
/// result retains its newly checked declarations.
fn projection(env: &Environment) -> Result<Environment, SimpSetError> {
    let expected = super::super::descriptor();
    let registered = match env.extension(&expected.name) {
        Some(state) if state.descriptor == expected => env.clone(),
        Some(_) => return Err(SimpSetError::Malformed),
        None => env
            .register_extension(expected.clone())
            .map_err(|_| SimpSetError::Malformed)?,
    };
    registered
        .reset_extension_from(&Environment::new(), &expected.name)
        .map_err(|_| SimpSetError::Malformed)
}

fn payload(meter: &mut default_export::Meter, bytes: &[u8]) -> Result<(), SimpSetError> {
    if bytes.len() > MAX_ROW_BYTES {
        return Err(SimpSetError::Limit);
    }
    meter.work(bytes.len())?;
    meter.bytes(bytes.len())
}

/// Export the module's persistent additions in registration order, including
/// dormant scoped entries. Local additions and erasures are lexical state and
/// never enter this journal. Exact inherited-prefix checks and both wrapper
/// and inner-payload validation share the caller's remaining work allowance.
pub fn registrations(
    base: &Environment,
    result: &Environment,
    max_work: usize,
) -> Result<Registrations, SimpSetError> {
    let expected = descriptor();
    let prior = base.extension(&expected.name);
    let Some(current) = result.extension(&expected.name) else {
        return if prior.is_some() {
            Err(SimpSetError::Malformed)
        } else {
            Ok(Registrations::default())
        };
    };
    if current.descriptor != expected
        || prior
            .is_some_and(|old| old.descriptor != current.descriptor || old.len() > current.len())
    {
        return Err(SimpSetError::Malformed);
    }
    check_journal_capacity(current.len(), current.payload_bytes())?;
    let inherited_count = prior.map_or(0, |old| old.len());
    let mut inherited = prior.map(|old| old.entries());
    let mut meter = default_export::Meter {
        remaining: max_work,
        bytes: 0,
    };
    let mut rows = Vec::new();
    for (index, entry) in current.entries().enumerate() {
        meter.work(1)?;
        if index < inherited_count {
            let old = inherited
                .as_mut()
                .and_then(Iterator::next)
                .ok_or(SimpSetError::Malformed)?;
            if !Arc::ptr_eq(&old.payload, &entry.payload) {
                payload(&mut meter, &old.payload)?;
                payload(&mut meter, &entry.payload)?;
                if old != entry {
                    return Err(SimpSetError::Malformed);
                }
            }
            continue;
        }
        payload(&mut meter, &entry.payload)?;
        rows.push(decode(&entry.payload)?);
    }
    if rows.is_empty() {
        return Ok(Registrations {
            entries: Vec::new(),
            work: max_work - meter.remaining,
            bytes_examined: meter.bytes,
        });
    }

    // The default exporter visits raw additions without collapsing active
    // origins, so distinct namespaces and pre/post registrations stay ordered.
    let projected_base = projection(base)?;
    let mut projected_result = projection(result)?;
    let default_name = default_export::journal_name();
    for row in &rows {
        meter.work(1)?;
        projected_result = projected_result
            .push_extension_entry(&default_name, Arc::<[u8]>::from(row.payload))
            .map_err(|_| SimpSetError::Malformed)?;
    }
    let projected =
        default_export::registrations(&projected_base, &projected_result, meter.remaining)?;
    meter.work(projected.work)?;
    meter.bytes(projected.bytes_examined)?;
    if projected.entries.len() != rows.len() {
        return Err(SimpSetError::Malformed);
    }
    meter.work(rows.len())?;
    let entries = projected
        .entries
        .into_iter()
        .zip(rows)
        .map(|(mut kind, row)| {
            if let Kind::Theorem(theorem) = &mut kind {
                theorem.post = row.post;
                theorem.origin_reverse = row.origin_reverse;
            }
            Entry {
                set: row.set,
                scope: row.namespace,
                kind,
            }
        })
        .collect();
    Ok(Registrations {
        entries,
        work: max_work - meter.remaining,
        bytes_examined: meter.bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{AttributeScope, Registration, capture};
    use super::*;
    use fln_core::{expr::Expr, level::Level};
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn definitions() -> Environment {
        ["first", "second"]
            .into_iter()
            .fold(Environment::new(), |env, text| {
                let name = n(text);
                let env = env
                    .add_decl(ConstantInfo::Defn(DefinitionVal {
                        base: ConstantVal {
                            name: name.clone(),
                            level_params: vec![],
                            type_: Expr::sort(Level::one()),
                        },
                        value: Expr::sort(Level::zero()),
                        hints: ReducibilityHints::Abbrev,
                        safety: DefinitionSafety::Safe,
                        all: vec![name.clone()],
                    }))
                    .unwrap();
                crate::reducibility::register(
                    &env,
                    &name,
                    crate::reducibility::Reducibility::Reducible,
                )
                .unwrap()
            })
    }

    fn register(env: &Environment, name: &str, scope: AttributeScope) -> Environment {
        let checked = super::super::super::update(env, &n(name), Some((700, false))).unwrap();
        let registration = Registration {
            set: n("method_specs_simp"),
            priority: 700,
            reverse: false,
            post: false,
            scope,
        };
        capture(env, &checked, &registration, &n("Rules"))
            .unwrap()
            .0
    }

    #[test]
    fn own_suffix_keeps_scope_and_exact_work_limit_without_default_leak() {
        let initial = definitions();
        let base = register(&initial, "first", AttributeScope::Global);
        let result = register(&base, "second", AttributeScope::Scoped);
        let before = super::super::super::read(&result).unwrap();
        assert!(before.is_empty());
        let exported = registrations(&base, &result, usize::MAX).unwrap();
        assert_eq!(
            exported.entries,
            vec![Entry {
                set: n("method_specs_simp"),
                scope: Some(n("Rules")),
                kind: Kind::Unfold(n("second")),
            }]
        );
        assert!(exported.bytes_examined > 0);
        assert_eq!(
            registrations(&base, &result, exported.work).unwrap(),
            exported
        );
        assert_eq!(
            registrations(&base, &result, exported.work - 1),
            Err(SimpSetError::Limit)
        );
        assert_eq!(super::super::super::read(&result).unwrap(), before);
        assert_eq!(registrations(&result, &result, 2).unwrap().entries, vec![]);
    }

    #[test]
    fn local_rows_never_become_artifact_registrations() {
        let initial = definitions();
        let result = register(&initial, "first", AttributeScope::Local);
        assert!(
            registrations(&initial, &result, 0)
                .unwrap()
                .entries
                .is_empty()
        );
        assert!(super::super::super::read(&result).unwrap().is_empty());
    }

    #[test]
    fn replaced_missing_and_malformed_named_history_are_refused() {
        let initial = definitions();
        let base = register(&initial, "first", AttributeScope::Global);
        let unrelated = register(&initial, "second", AttributeScope::Global);
        assert_eq!(
            registrations(&base, &unrelated, usize::MAX),
            Err(SimpSetError::Malformed)
        );
        assert_eq!(
            registrations(&base, &initial, usize::MAX),
            Err(SimpSetError::Malformed)
        );
        let malformed = base
            .push_extension_entry(&super::super::journal_name(), b"invalid".as_slice())
            .unwrap();
        assert_eq!(
            registrations(&base, &malformed, usize::MAX),
            Err(SimpSetError::Malformed)
        );
    }
}
