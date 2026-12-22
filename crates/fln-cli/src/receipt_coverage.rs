//! A run receipt is evidence for a particular set, not a source of expected inputs.
//! Reconstruct the canonical stream from the caller's roots and a fresh release
//! council. This also checks framing, every link and the terminal summary without
//! trusting field lookups in the supplied file or accepting other receipt schemas.

use super::{ReceiptWriteError, bytes_hex, json_string};
use fln::{CheckedOleanSet, CheckerPolicyV1, ConstantInfo, Name, VerificationPolicy};
use fln_hash::canon::Canonical;
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;
use std::sync::Mutex;

pub(super) struct Coverage {
    scope: &'static str,
    pub(super) fresh: usize,
    pub(super) prior: Vec<String>,
    // Both axes use zero-based module row numbers in the canonical receipt.
    imports: Vec<Vec<usize>>,
    receipt: Digest,
    lock: Digest,
    decisions: Digest,
}

impl Coverage {
    pub(super) fn json(&self) -> String {
        let imports = self
            .imports
            .iter()
            .map(|row| {
                format!(
                    "[{}]",
                    row.iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            concat!(
                "{{\"schema\":\"fln.check-olean.receipt-coverage/1\",",
                "\"scope\":\"{}\",\"verified\":true,",
                "\"receiptDigest\":\"{}\",\"suiteLockDigest\":\"{}\",",
                "\"decisionDigest\":\"{}\",\"freshDecisions\":{},",
                "\"identicalPriorAdmissions\":{},\"prior\":[{}],\"importRows\":[{}]}}"
            ),
            self.scope,
            self.receipt.to_hex(),
            self.lock.to_hex(),
            self.decisions.to_hex(),
            self.fresh,
            self.prior.len(),
            self.prior.join(","),
            imports
        )
    }
}

fn mismatch(detail: impl Into<String>) -> ReceiptWriteError {
    ReceiptWriteError::Coverage {
        detail: detail.into(),
    }
}

/// Read at most the regenerated size plus one byte, including on a concurrently
/// extended file. An exact prefix without the final newline is not a receipt.
fn compare(path: &Path, expected: &[u8]) -> Result<(), ReceiptWriteError> {
    let metadata = std::fs::symlink_metadata(path).map_err(|error| ReceiptWriteError::Input {
        detail: format!("cannot inspect receipt {}: {error}", path.display()),
    })?;
    if !metadata.is_file() {
        return Err(ReceiptWriteError::Input {
            detail: format!("receipt {} must be a regular file", path.display()),
        });
    }
    let io_error = |error| ReceiptWriteError::Resource {
        detail: format!("cannot read receipt {}: {error}", path.display()),
    };
    let mut file = std::fs::File::open(path).map_err(io_error)?;
    let mut buffer = [0_u8; 16384];
    let mut offset = 0;
    loop {
        let remaining = &expected[offset..];
        let limit = buffer.len().min(remaining.len().saturating_add(1));
        let len = match file.read(&mut buffer[..limit]) {
            Ok(0) if remaining.is_empty() => return Ok(()),
            Ok(len) => len,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(io_error(error)),
        };
        if len == 0 || remaining.get(..len) != Some(&buffer[..len]) {
            let first = offset
                + remaining
                    .iter()
                    .zip(&buffer[..len])
                    .take_while(|(a, b)| a == b)
                    .count();
            let line = expected[..first]
                .iter()
                .filter(|&&byte| byte == b'\n')
                .count()
                + 1;
            return Err(mismatch(format!(
                "closed run differs at row {line}, byte {first}"
            )));
        }
        offset += len;
    }
}

pub(crate) fn bind_name(hasher: &mut DomainHasher, name: &Name) {
    let bytes = name.to_canonical_bytes();
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(&bytes);
}

fn bind_run(
    path: &Path,
    canonical: &str,
    policy: VerificationPolicy,
) -> Result<(Digest, Digest, DomainHasher), ReceiptWriteError> {
    if policy != VerificationPolicy::Release {
        return Err(mismatch("verification requires the release policy"));
    }
    compare(path, canonical.as_bytes())?;
    let receipt = DomainHasher::new(Domain::ArtifactProduct)
        .update(canonical.as_bytes())
        .finalize();
    let lock = DomainHasher::new(Domain::ArtifactProduct)
        .update(include_bytes!("../../../SUITE.lock"))
        .finalize();
    let mut hasher = DomainHasher::new(Domain::TransparencyLeaf);
    hasher.update(b"fln.check-olean.receipt-coverage/1\0");
    hasher.update(&receipt.0);
    hasher.update(&lock.0);
    Ok((receipt, lock, hasher))
}

fn prior_json(module: &Name, declaration: &Name, origin: &Name) -> String {
    format!(
        "{{\"module\":{},\"declaration\":{},\"origin\":{},\"moduleHex\":\"{}\",\"declarationHex\":\"{}\",\"originHex\":\"{}\"}}",
        json_string(&module.to_display_string()),
        json_string(&declaration.to_display_string()),
        json_string(&origin.to_display_string()),
        bytes_hex(&module.to_canonical_bytes()),
        bytes_hex(&declaration.to_canonical_bytes()),
        bytes_hex(&origin.to_canonical_bytes())
    )
}

pub(super) fn verify(
    path: &Path,
    canonical: &str,
    checked: &CheckedOleanSet,
    policy: VerificationPolicy,
) -> Result<Coverage, ReceiptWriteError> {
    let (receipt, lock, mut hasher) = bind_run(path, canonical, policy)?;
    let mut fresh = 0;
    let mut prior = Vec::new();
    let mut indices = BTreeMap::new();
    for module in &checked.modules {
        if indices.insert(&module.name, 0).is_some() {
            return Err(mismatch("duplicate checked module"));
        }
    }
    for (index, slot) in indices.values_mut().enumerate() {
        *slot = index;
    }
    let mut imports = Vec::with_capacity(checked.modules.len());
    imports.resize_with(checked.modules.len(), Vec::new);
    // The admission engine returns modules in serial publication order even
    // under parallel checking. The first copy is the one retained by import.
    let mut owners: BTreeMap<&Name, (&Name, &ConstantInfo)> = BTreeMap::new();
    for module in &checked.modules {
        bind_name(&mut hasher, &module.name);
        let dependencies = &mut imports[indices[&module.name]];
        for import in &module.decoded.module.imports {
            let Some(&dependency) = indices.get(&import.module) else {
                return Err(mismatch("decoded import has no checked module"));
            };
            dependencies.push(dependency);
        }
        let mut expected = BTreeMap::new();
        for info in &module.decoded.constants {
            if expected.insert(info.name(), info).is_some() {
                return Err(mismatch("duplicate declaration in decoded module"));
            }
        }
        hasher.update(&(expected.len() as u64).to_le_bytes());
        for row in &module.declarations {
            let problem = |detail: &str| {
                mismatch(format!(
                    "{} in module {}: {detail}",
                    row.name.to_display_string(),
                    module.name.to_display_string()
                ))
            };
            let info = expected
                .remove(&row.name)
                .ok_or_else(|| problem("unexpected or repeated decision"))?;
            if row.checker.is_none() {
                return Err(problem("no checker agreement"));
            }
            bind_name(&mut hasher, &row.name);
            match row.policy_decision {
                Some(decision) => {
                    if decision != CheckerPolicyV1.decide(policy, decision.content, decision.risks)
                    {
                        return Err(problem("decision differs from release policy"));
                    }
                    hasher.update(&[1]);
                    hasher.update(&decision.content.bytes());
                    owners.entry(info.name()).or_insert((&module.name, info));
                    fresh += 1;
                }
                None => {
                    // A subsumed axiom may also have no decision. Structural
                    // equality with the published copy is required here.
                    let Some(&(origin, original)) = owners.get(&row.name) else {
                        return Err(problem("missing prior admission"));
                    };
                    if original != info {
                        return Err(problem("prior admission is not identical"));
                    }
                    hasher.update(&[0]);
                    bind_name(&mut hasher, origin);
                    prior.push(prior_json(&module.name, &row.name, origin));
                }
            }
        }
        if let Some((name, _)) = expected.first_key_value() {
            return Err(mismatch(format!(
                "missing decision for {} in module {}",
                name.to_display_string(),
                module.name.to_display_string()
            )));
        }
    }
    Ok(Coverage {
        scope: "supplied-roots",
        fresh,
        prior,
        imports,
        receipt,
        lock,
        decisions: hasher.finalize(),
    })
}

/// Keep only compact evidence after each worker releases its decoded terms.
/// Repeats must match the worker's actual import environment. A fresh decision
/// on a subsumed declaration never becomes an owner of the retained binding.
struct ModuleEvidence {
    imports: Vec<Name>,
    fresh: usize,
    admitted: Vec<[u8; 32]>,
    repeats: Vec<(Name, [u8; 32])>,
    digest: Digest,
}

impl ModuleEvidence {
    fn capture(
        module: &Name,
        before: &fln::Environment,
        decoded: &fln::DecodedOlean,
        rows: &[fln::OleanCheckedDeclaration],
    ) -> Result<Self, ReceiptWriteError> {
        let mut expected = BTreeMap::new();
        for info in &decoded.constants {
            if expected.insert(info.name(), info).is_some() {
                return Err(mismatch("duplicate declaration in frontier module"));
            }
        }
        let mut fresh = 0;
        let mut admitted = Vec::new();
        let mut repeats = Vec::new();
        let mut hash = DomainHasher::new(Domain::TransparencyLeaf);
        bind_name(&mut hash, module);
        for row in rows {
            let problem = |why: &str| {
                mismatch(format!(
                    "{why} for {} in module {}",
                    row.name.to_display_string(),
                    module.to_display_string()
                ))
            };
            let info = expected
                .remove(&row.name)
                .ok_or_else(|| problem("unexpected decision"))?;
            if row.checker.is_none() {
                return Err(problem("no checker agreement"));
            }
            bind_name(&mut hash, &row.name);
            if let Some(decision) = row.policy_decision {
                if decision
                    != CheckerPolicyV1.decide(
                        VerificationPolicy::Release,
                        decision.content,
                        decision.risks,
                    )
                {
                    return Err(problem("decision differs from release policy"));
                }
                fresh += 1;
                hash.update(&[1]);
                hash.update(&decision.content.bytes());
                if !before.contains(&row.name) {
                    admitted.push(fln::Environment::decl_content_digest(info).0);
                }
            } else {
                let entry = before
                    .entry(&row.name)
                    .ok_or_else(|| problem("missing prior admission"))?;
                if entry.declaration() != info {
                    return Err(problem("prior admission is not identical"));
                }
                hash.update(&[0]);
                hash.update(&entry.digest().0);
                repeats.push((row.name.clone(), entry.digest().0));
            }
        }
        if !expected.is_empty() {
            return Err(mismatch("missing declaration in frontier decisions"));
        }
        Ok(Self {
            imports: decoded
                .module
                .imports
                .iter()
                .map(|i| i.module.clone())
                .collect(),
            fresh,
            admitted,
            repeats,
            digest: hash.finalize(),
        })
    }
}

#[derive(Default)]
pub(super) struct FrontierEvidence {
    modules: Mutex<BTreeMap<Name, Result<ModuleEvidence, ReceiptWriteError>>>,
}

impl FrontierEvidence {
    pub(super) fn observe(
        &self,
        module: &Name,
        before: &fln::Environment,
        decoded: &fln::DecodedOlean,
        rows: &[fln::OleanCheckedDeclaration],
    ) {
        let data = ModuleEvidence::capture(module, before, decoded, rows);
        if let Ok(mut modules) = self.modules.lock() {
            modules
                .entry(module.clone())
                .and_modify(|slot| *slot = Err(mismatch("duplicate frontier observation")))
                .or_insert(data);
        }
    }

    pub(super) fn verify(
        self,
        path: &Path,
        canonical: &str,
        policy: VerificationPolicy,
        ordered: &[&super::NamedOleanBytes],
    ) -> Result<Coverage, ReceiptWriteError> {
        let (receipt, lock, mut hasher) = bind_run(path, canonical, policy)?;
        let mut modules = self
            .modules
            .into_inner()
            .map_err(|_| mismatch("interrupted observation"))?;
        if modules.len() != ordered.len() {
            return Err(mismatch("frontier observation count differs from receipt"));
        }
        let indices: BTreeMap<_, _> = ordered
            .iter()
            .enumerate()
            .map(|(i, m)| (&m.name, i))
            .collect();
        let mut imports = Vec::with_capacity(ordered.len());
        let mut owners = Vec::with_capacity(ordered.len());
        let mut fresh = 0;
        let mut repeats = Vec::new();
        for (index, module) in ordered.iter().enumerate() {
            let data = modules
                .remove(&module.name)
                .ok_or_else(|| mismatch("missing frontier observation"))??;
            let edges = data
                .imports
                .iter()
                .map(|name| {
                    indices
                        .get(name)
                        .copied()
                        .ok_or_else(|| mismatch("missing frontier import"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            imports.push(edges);
            hasher.update(&data.digest.0);
            fresh += data.fresh;
            owners.push(data.admitted);
            for (name, digest) in data.repeats {
                repeats.push((index, name, digest));
            }
        }
        // Search dependency edges, never publication order. Unrelated executables
        // may both define main, even with identical contents.
        let mut prior = Vec::new();
        for (index, name, digest) in repeats {
            let mut seen = vec![false; ordered.len()];
            seen[index] = true;
            let mut pending = imports[index].clone();
            let origin = loop {
                let Some(next) = pending.pop() else {
                    return Err(mismatch(format!(
                        "no imported owner of {}",
                        name.to_display_string()
                    )));
                };
                if std::mem::replace(&mut seen[next], true) {
                    continue;
                }
                if owners[next].contains(&digest) {
                    break &ordered[next].name;
                }
                pending.extend_from_slice(&imports[next]);
            };
            bind_name(&mut hasher, origin);
            prior.push(prior_json(&ordered[index].name, &name, origin));
        }
        Ok(Coverage {
            scope: "supplied-import-closures",
            fresh,
            prior,
            imports,
            receipt,
            lock,
            decisions: hasher.finalize(),
        })
    }
}
