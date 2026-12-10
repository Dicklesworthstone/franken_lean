//! Minimal parser for this workspace's constrained Cargo.toml style.
//!
//! The guard does not embed a general TOML parser (the universe is closed, D1); it
//! parses exactly the uniform manifest shape the workspace uses and reports anything
//! else as a finding rather than guessing. Supported: `[package]` with `name`/`edition`,
//! the three dependency sections with single-line entries, and `[features]`. Custom
//! target roots, build scripts, renamed packages, and inherited dependencies are rejected:
//! every one of those shapes can make Cargo compile a graph different from the one the
//! structural guard inspected.

use std::collections::BTreeSet;

#[derive(Debug)]
pub struct Dep {
    pub name: String,
    /// Section the dependency was declared in (`dependencies`, `dev-dependencies`,
    /// `build-dependencies`). All sections are held to the same closed-universe rule
    /// until SUITE.lock introduces per-policy tracking (D1).
    pub section: String,
    /// Exact path from a `path = "..."` key. `None` means a registry/version form.
    pub path: Option<String>,
}

#[derive(Debug)]
pub struct Manifest {
    pub name: String,
    /// Package version as written in the manifest. The closure audit compares this
    /// independently with both Cargo.lock and the reviewed allowlist.
    pub version: Option<String>,
    pub edition: String,
    /// Reviewed package license identifier. Cargo accepts many legal spellings; the
    /// guard preserves the exact string so the allowlist, rather than this parser,
    /// remains the policy authority.
    pub license: Option<String>,
    pub deps: Vec<Dep>,
    /// Explicit feature names from the one reviewed `[features]` table.
    ///
    /// Feature values are validated while parsing, but the structural authority
    /// inventory also needs the exact axis cardinality. Keeping the names here
    /// prevents robot evidence from claiming a closed feature class without
    /// deriving it from the same manifest parse that drives the dependency audit.
    pub features: Vec<String>,
}

const DEP_SECTIONS: [&str; 3] = ["dependencies", "dev-dependencies", "build-dependencies"];

fn unquote(v: &str) -> Option<&str> {
    let inner = v.strip_prefix('"')?.strip_suffix('"')?;
    // The current manifest contract deliberately has no TOML escape processing. Failing
    // closed is safer than comparing an unexpanded path against the filesystem.
    (!inner.contains(['\\', '"'])).then_some(inner)
}

fn strip_comment(raw: &str) -> Result<&str, &'static str> {
    let mut quoted = false;
    let mut escaped = false;
    for (idx, ch) in raw.char_indices() {
        if quoted {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = false;
            }
        } else if ch == '"' {
            quoted = true;
        } else if ch == '#' {
            return Ok(&raw[..idx]);
        }
    }
    if quoted {
        Err("unterminated quoted string")
    } else {
        Ok(raw)
    }
}

fn split_table_fields(inner: &str) -> Result<Vec<&str>, &'static str> {
    let mut fields = Vec::new();
    let mut start = 0;
    let mut quoted = false;
    let mut escaped = false;
    let mut square_depth = 0_u32;
    for (idx, ch) in inner.char_indices() {
        if quoted {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = false;
            }
            continue;
        }
        match ch {
            '"' => quoted = true,
            '[' => square_depth = square_depth.saturating_add(1),
            ']' => {
                square_depth = square_depth
                    .checked_sub(1)
                    .ok_or("unbalanced dependency array")?;
            }
            ',' if square_depth == 0 => {
                fields.push(inner[start..idx].trim());
                start = idx + ch.len_utf8();
            }
            '{' | '}' => return Err("nested dependency tables are not supported"),
            _ => {}
        }
    }
    if quoted || square_depth != 0 {
        return Err("unterminated dependency value");
    }
    fields.push(inner[start..].trim());
    Ok(fields)
}

fn string_array(value: &str) -> Result<Vec<String>, &'static str> {
    let inner = value
        .strip_prefix('[')
        .and_then(|v| v.strip_suffix(']'))
        .ok_or("value must be a one-line array")?;
    let fields = split_table_fields(inner)?;
    let mut values = Vec::new();
    let mut seen = BTreeSet::new();
    for (idx, field) in fields.iter().enumerate() {
        if field.is_empty() {
            if idx + 1 == fields.len() {
                continue; // TOML permits one trailing comma.
            }
            return Err("array contains an empty element");
        }
        let value = unquote(field).ok_or("array entries must be quoted strings")?;
        if value.is_empty() {
            return Err("array entries must be non-empty strings");
        }
        if !seen.insert(value) {
            return Err("array contains a duplicate entry");
        }
        values.push(value.to_string());
    }
    Ok(values)
}

fn dependency_path(value: &str) -> Result<Option<String>, &'static str> {
    if unquote(value).is_some() {
        return Ok(None);
    }
    let Some(inner) = value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) else {
        return Err("dependency must be a quoted version or one-line inline table");
    };
    let mut path: Option<String> = None;
    let mut seen = BTreeSet::new();
    let fields = split_table_fields(inner)?;
    let mut field_count = 0_usize;
    for (idx, field) in fields.iter().enumerate() {
        if field.is_empty() {
            if idx + 1 == fields.len() && field_count != 0 {
                continue; // TOML permits one trailing comma.
            }
            return Err("dependency table contains an empty field");
        }
        field_count += 1;
        let (key, raw_value) = field
            .split_once('=')
            .ok_or("dependency table field must be `key = value`")?;
        let key = key.trim();
        if !seen.insert(key) {
            return Err("duplicate dependency table key");
        }
        match key {
            "path" => {
                let value = unquote(raw_value.trim())
                    .filter(|value| !value.is_empty())
                    .ok_or("dependency path must be a non-empty unescaped quoted string")?;
                path = Some(value.to_string());
            }
            // These keys alter compilation but not the package source identity. Parse
            // their complete constrained shapes so malformed TOML cannot be accepted by
            // the guard and interpreted differently by Cargo.
            "features" => {
                string_array(raw_value.trim())?;
            }
            "default-features" | "optional" => match raw_value.trim() {
                "true" | "false" => {}
                _ => return Err("dependency boolean must be exactly true or false"),
            },
            // Renames and alternate sources defeat name-based graph comparison.
            "package" | "git" | "registry" | "version" | "workspace" | "branch" | "tag" | "rev" => {
                return Err("renamed, inherited, registry, or git dependencies are forbidden");
            }
            _ => return Err("unsupported dependency table key"),
        }
    }
    Ok(path)
}

/// One `[patch.crates-io]` entry of the root manifest: `name = { path = "<relative path>" }`
/// and nothing else. The grammar only admits the shape; whether `name` may be patched at all,
/// and to where, is decided against SUITE.lock by `lockfile::audit`.
#[derive(Debug, PartialEq, Eq)]
pub struct RootPatch {
    pub name: String,
    pub path: String,
    pub line: usize,
}

/// The constrained root manifest: `[workspace]` with exactly `resolver` and `members`, optionally
/// followed by one `[patch.crates-io]` table of path-only entries.
#[derive(Debug, PartialEq, Eq)]
pub struct RootManifest {
    pub members: Vec<String>,
    pub crates_io_patches: Vec<RootPatch>,
}

/// Parse a `[patch.crates-io]` entry value: an inline table with the single key `path` whose value
/// is a non-empty quoted string. `git`, `branch`, `version`, `package` and every other key are
/// refused, so a patch can only redirect a registry package to a local directory.
fn patch_path(value: &str) -> Result<String, &'static str> {
    const SHAPE: &str =
        "a [patch.crates-io] entry must be exactly `name = { path = \"<relative path>\" }`";
    let inner = value
        .strip_prefix('{')
        .and_then(|v| v.strip_suffix('}'))
        .ok_or(SHAPE)?;
    let entries: Vec<&str> = inner
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .collect();
    let [entry] = entries.as_slice() else {
        return Err(SHAPE);
    };
    let (k, v) = entry.split_once('=').ok_or(SHAPE)?;
    if k.trim() != "path" {
        return Err(SHAPE);
    }
    unquote(v.trim())
        .filter(|path| !path.is_empty())
        .map(str::to_string)
        .ok_or(SHAPE)
}

pub fn parse_root_manifest(text: &str, display_path: &str) -> Result<RootManifest, String> {
    #[derive(PartialEq)]
    enum Section {
        None,
        Workspace,
        PatchCratesIo,
    }
    let mut section = Section::None;
    let mut saw_workspace = false;
    let mut saw_patch = false;
    let mut members: Option<Vec<String>> = None;
    let mut resolver: Option<String> = None;
    let mut patches: Vec<RootPatch> = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let lineno = idx + 1;
        let line = strip_comment(raw)
            .map_err(|message| format!("{display_path}:{lineno}: {message}"))?
            .trim();
        if line.is_empty() {
            continue;
        }
        let err = |msg: &str| format!("{display_path}:{lineno}: {msg}: `{line}`");
        if line.starts_with('[') {
            match line {
                "[workspace]" => {
                    if saw_workspace {
                        return Err(err("duplicate `[workspace]` section"));
                    }
                    saw_workspace = true;
                    section = Section::Workspace;
                }
                "[patch.crates-io]" => {
                    if !saw_workspace {
                        return Err(err("content before `[workspace]`"));
                    }
                    if saw_patch {
                        return Err(err("duplicate `[patch.crates-io]` section"));
                    }
                    saw_patch = true;
                    section = Section::PatchCratesIo;
                }
                _ => {
                    return Err(err(
                        "only the constrained `[workspace]` root section and a `[patch.crates-io]` of suite packages are supported",
                    ));
                }
            }
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .ok_or_else(|| err("expected `key = value`"))?;
        match section {
            Section::None => return Err(err("content before `[workspace]`")),
            Section::PatchCratesIo => {
                let name = key.trim();
                if name.is_empty()
                    || !name
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
                {
                    return Err(err("a patched package name must be a bare package name"));
                }
                if patches.iter().any(|patch| patch.name == name) {
                    return Err(err("duplicate `[patch.crates-io]` entry"));
                }
                patches.push(RootPatch {
                    name: name.to_string(),
                    path: patch_path(value.trim()).map_err(&err)?,
                    line: lineno,
                });
            }
            Section::Workspace => match key.trim() {
                "resolver" => {
                    if resolver.is_some() {
                        return Err(err("duplicate workspace.resolver key"));
                    }
                    resolver = Some(
                        unquote(value.trim())
                            .ok_or_else(|| err("resolver must be a quoted string"))?
                            .to_string(),
                    );
                }
                "members" => {
                    if members.is_some() {
                        return Err(err("duplicate workspace.members key"));
                    }
                    members = Some(string_array(value.trim()).map_err(&err)?);
                }
                _ => return Err(err("unsupported root workspace key")),
            },
        }
    }
    if resolver.as_deref() != Some("3") {
        return Err(format!(
            "{display_path}: workspace resolver must be exactly `3`"
        ));
    }
    if saw_patch && patches.is_empty() {
        return Err(format!(
            "{display_path}: an empty `[patch.crates-io]` section patches nothing; remove it"
        ));
    }
    Ok(RootManifest {
        members: members.ok_or_else(|| format!("{display_path}: missing workspace.members"))?,
        crates_io_patches: patches,
    })
}

#[derive(Debug, PartialEq, Eq)]
pub struct SuitePackageManifest {
    pub name: String,
    pub version: Option<String>,
    pub license: Option<String>,
    pub links: Option<String>,
    pub proc_macro: bool,
    /// `version.workspace = true` (or `version = { workspace = true }`): the value lives in the
    /// suite repository's `[workspace.package]` and `version` stays `None` until the caller
    /// resolves it with [`parse_suite_workspace_package`]. Never both literal and inherited.
    pub version_inherited: bool,
    /// The same for `license`. `license-file` is neither, so it never satisfies the allowlist's
    /// exact SPDX comparison.
    pub license_inherited: bool,
    /// The manifest declares its own `[workspace]`, so Cargo would resolve inheritance from this
    /// file rather than from the repository root; a caller resolving from the root must refuse.
    pub declares_workspace: bool,
}

/// The audited `[workspace.package]` defaults of a suite repository's root manifest: the values
/// a member's `version.workspace = true` / `license.workspace = true` inherit.
#[derive(Debug, PartialEq, Eq)]
pub struct SuiteWorkspacePackage {
    pub version: Option<String>,
    pub license: Option<String>,
}

/// Classify a `[package]` value as an exact workspace-inheritance marker. Cargo accepts the
/// dotted key `x.workspace = true` and the inline table `x = { workspace = true }`; both mean
/// inheritance and nothing else. `Ok(false)` means "not an inheritance marker" (a literal), and an
/// inline table carrying anything besides `workspace = true` is refused rather than ignored.
fn inline_workspace_marker(value: &str) -> Result<bool, &'static str> {
    let Some(inner) = value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) else {
        return Ok(false);
    };
    let entries: Vec<&str> = inner
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .collect();
    match entries.as_slice() {
        [entry] => match entry.split_once('=') {
            Some((k, v)) if k.trim() == "workspace" && v.trim() == "true" => Ok(true),
            _ => Err("an audited key's inline table may only be `{ workspace = true }`"),
        },
        _ => Err("an audited key's inline table may only be `{ workspace = true }`"),
    }
}

/// Extract the audited `[package]` and `[lib]` metadata from an external
/// `SUITE.lock`-pinned FrankenSuite manifest. Unlike workspace manifests (which
/// stay on the strict single-line [`parse`] grammar), suite repositories carry
/// real multi-section manifests (`[workspace]`, multiline `include = [...]`,
/// `[features]`, `[lints.*]`, target-specific `[dependencies]`). This parser
/// still fails closed on duplicate `[package]`/`[lib]` sections, duplicate
/// audited keys, unterminated multiline strings/arrays, or missing package
/// identity.
pub fn parse_suite_package(text: &str, display_path: &str) -> Result<SuitePackageManifest, String> {
    let mut name: Option<String> = None;
    let mut version: Option<String> = None;
    let mut license: Option<String> = None;
    let mut links: Option<String> = None;
    let mut proc_macro = false;
    let mut version_inherited = false;
    let mut license_inherited = false;
    let mut declares_workspace = false;

    let mut section = String::new();
    let mut seen_package = false;
    let mut seen_lib = false;
    let mut package_keys = BTreeSet::new();
    let mut lib_keys = BTreeSet::new();
    let mut bracket_depth: usize = 0;
    let mut brace_depth: usize = 0;

    for (idx, raw) in text.lines().enumerate() {
        let lineno = idx + 1;
        let line = strip_comment(raw)
            .map_err(|message| format!("{display_path}:{lineno}: {message}"))?
            .trim();
        if line.is_empty() {
            continue;
        }
        let err = |msg: &str| format!("{display_path}:{lineno}: {msg}: `{line}`");

        // While inside a multiline array/inline table (e.g. `include = [ ... ]`),
        // track bracket/brace balance and skip entries without mistaking them for
        // section headers or audited keys.
        if bracket_depth > 0 || brace_depth > 0 {
            update_nesting(line, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
            continue;
        }

        if line.starts_with('[') {
            if line.starts_with("[[") {
                if !line.ends_with("]]") {
                    return Err(err("malformed array-of-tables header"));
                }
                section = line.to_string();
                continue;
            }
            let inner = line
                .strip_prefix('[')
                .and_then(|v| v.strip_suffix(']'))
                .ok_or_else(|| err("malformed section header"))?
                .trim();
            if inner == "package" {
                if seen_package {
                    return Err(err("duplicate `[package]` section"));
                }
                seen_package = true;
            } else if inner == "lib" {
                if seen_lib {
                    return Err(err("duplicate `[lib]` section"));
                }
                seen_lib = true;
            }
            if inner == "workspace" || inner.starts_with("workspace.") {
                declares_workspace = true;
            }
            section = inner.to_string();
            continue;
        }

        if section == "package" {
            let (k, v) = line
                .split_once('=')
                .ok_or_else(|| err("expected `key = value` in `[package]`"))?;
            let (k, v) = (k.trim(), v.trim());
            // `x` and `x.workspace` name the same key: Cargo rejects a manifest carrying both, and
            // so does this parser, so a literal can never shadow an inherited value or vice versa.
            let (base, dotted_inherit) = match k.strip_suffix(".workspace") {
                Some(base) => (base.trim(), true),
                None => (k, false),
            };
            if !package_keys.insert(base.to_string()) {
                return Err(err("duplicate `[package]` key"));
            }
            let inherits = if dotted_inherit {
                if v != "true" {
                    return Err(err("`<key>.workspace` must be exactly `true`"));
                }
                true
            } else if matches!(base, "name" | "version" | "license" | "links") {
                inline_workspace_marker(v).map_err(&err)?
            } else {
                false
            };
            if inherits {
                match base {
                    "version" => version_inherited = true,
                    "license" => license_inherited = true,
                    "name" | "links" => {
                        return Err(err("package.name and package.links must be literal"));
                    }
                    _ => {}
                }
                continue;
            }
            match base {
                "name" => {
                    name = Some(
                        unquote(v)
                            .filter(|value| !value.is_empty())
                            .ok_or_else(|| err("package.name must be a non-empty quoted string"))?
                            .to_string(),
                    );
                }
                "version" => {
                    version = Some(
                        unquote(v)
                            .filter(|value| !value.is_empty())
                            .ok_or_else(|| {
                                err("package.version must be a non-empty quoted string")
                            })?
                            .to_string(),
                    );
                }
                "license" => {
                    license = Some(
                        unquote(v)
                            .filter(|value| !value.is_empty())
                            .ok_or_else(|| {
                                err("package.license must be a non-empty quoted string")
                            })?
                            .to_string(),
                    );
                }
                "links" => {
                    links = Some(
                        unquote(v)
                            .filter(|value| !value.is_empty())
                            .ok_or_else(|| err("package.links must be a non-empty quoted string"))?
                            .to_string(),
                    );
                }
                _ => update_nesting(v, &mut bracket_depth, &mut brace_depth).map_err(&err)?,
            }
        } else if section == "lib" {
            let (k, v) = line
                .split_once('=')
                .ok_or_else(|| err("expected `key = value` in `[lib]`"))?;
            let (k, v) = (k.trim(), v.trim());
            if !lib_keys.insert(k.to_string()) {
                return Err(err("duplicate `[lib]` key"));
            }
            if k == "proc-macro" {
                proc_macro = match v {
                    "true" => true,
                    "false" => false,
                    _ => return Err(err("lib.proc-macro must be true or false")),
                };
            } else {
                update_nesting(v, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
            }
        } else if let Some((_, v)) = line.split_once('=') {
            update_nesting(v.trim(), &mut bracket_depth, &mut brace_depth).map_err(&err)?;
        } else {
            update_nesting(line, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
        }
    }

    if bracket_depth != 0 || brace_depth != 0 {
        return Err(format!(
            "{display_path}: unterminated multiline array or inline table"
        ));
    }
    if !seen_package {
        return Err(format!("{display_path}: missing `[package]` section"));
    }
    Ok(SuitePackageManifest {
        name: name.ok_or_else(|| format!("{display_path}: missing package.name"))?,
        version,
        license,
        links,
        proc_macro,
        version_inherited,
        license_inherited,
        declares_workspace,
    })
}

/// Extract `[workspace.package]` `version` and `license` from a suite repository's root manifest,
/// the only values [`parse_suite_package`]'s inheritance markers may resolve to. Fails closed on
/// a manifest without `[workspace]`, on duplicate keys, on a non-literal value, and on the
/// unterminated multiline shapes the package parser also refuses. An absent key is `None`, which
/// the caller must treat as an unresolvable inheritance, never as an empty value.
pub fn parse_suite_workspace_package(
    text: &str,
    display_path: &str,
) -> Result<SuiteWorkspacePackage, String> {
    let mut version: Option<String> = None;
    let mut license: Option<String> = None;
    let mut section = String::new();
    let mut seen_workspace = false;
    let mut seen_workspace_package = false;
    let mut keys = BTreeSet::new();
    let mut bracket_depth: usize = 0;
    let mut brace_depth: usize = 0;

    for (idx, raw) in text.lines().enumerate() {
        let lineno = idx + 1;
        let line = strip_comment(raw)
            .map_err(|message| format!("{display_path}:{lineno}: {message}"))?
            .trim();
        if line.is_empty() {
            continue;
        }
        let err = |msg: &str| format!("{display_path}:{lineno}: {msg}: `{line}`");
        if bracket_depth > 0 || brace_depth > 0 {
            update_nesting(line, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
            continue;
        }
        if line.starts_with('[') {
            if line.starts_with("[[") {
                if !line.ends_with("]]") {
                    return Err(err("malformed array-of-tables header"));
                }
                section = line.to_string();
                continue;
            }
            let inner = line
                .strip_prefix('[')
                .and_then(|v| v.strip_suffix(']'))
                .ok_or_else(|| err("malformed section header"))?
                .trim();
            match inner {
                "workspace" => {
                    if seen_workspace {
                        return Err(err("duplicate `[workspace]` section"));
                    }
                    seen_workspace = true;
                }
                "workspace.package" => {
                    if seen_workspace_package {
                        return Err(err("duplicate `[workspace.package]` section"));
                    }
                    seen_workspace_package = true;
                }
                _ => {}
            }
            section = inner.to_string();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            update_nesting(line, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
            continue;
        };
        let (k, v) = (k.trim(), v.trim());
        if section == "workspace.package" {
            if !keys.insert(k.to_string()) {
                return Err(err("duplicate `[workspace.package]` key"));
            }
            match k {
                "version" | "license" => {
                    let value = unquote(v)
                        .filter(|value| !value.is_empty())
                        .ok_or_else(|| {
                            err("workspace.package version/license must be a non-empty quoted string")
                        })?
                        .to_string();
                    if k == "version" {
                        version = Some(value);
                    } else {
                        license = Some(value);
                    }
                }
                _ => update_nesting(v, &mut bracket_depth, &mut brace_depth).map_err(&err)?,
            }
        } else {
            // A dotted spelling elsewhere (`package.version = …` under `[workspace]`) would set
            // the same value through a path this parser does not read; refuse it rather than
            // resolve inheritance from an incomplete view.
            if section == "workspace" && k.starts_with("package.") {
                return Err(err("dotted `[workspace]` package keys are not audited"));
            }
            update_nesting(v, &mut bracket_depth, &mut brace_depth).map_err(&err)?;
        }
    }
    if bracket_depth != 0 || brace_depth != 0 {
        return Err(format!(
            "{display_path}: unterminated multiline array or inline table"
        ));
    }
    if !seen_workspace {
        return Err(format!("{display_path}: missing `[workspace]` section"));
    }
    Ok(SuiteWorkspacePackage { version, license })
}

fn update_nesting(
    line: &str,
    bracket_depth: &mut usize,
    brace_depth: &mut usize,
) -> Result<(), &'static str> {
    let mut quoted = false;
    let mut escaped = false;
    for ch in line.chars() {
        if quoted {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = false;
            }
            continue;
        }
        match ch {
            '"' => quoted = true,
            '[' => *bracket_depth = bracket_depth.saturating_add(1),
            ']' => {
                *bracket_depth = bracket_depth
                    .checked_sub(1)
                    .ok_or("unbalanced closing `]`")?;
            }
            '{' => *brace_depth = brace_depth.saturating_add(1),
            '}' => {
                *brace_depth = brace_depth.checked_sub(1).ok_or("unbalanced closing `}`")?;
            }
            _ => {}
        }
    }
    if quoted {
        return Err("unterminated quoted string");
    }
    Ok(())
}

pub fn parse(text: &str, display_path: &str) -> Result<Manifest, String> {
    let mut name: Option<String> = None;
    let mut version: Option<String> = None;
    let mut edition: Option<String> = None;
    let mut license: Option<String> = None;
    let mut deps: Vec<Dep> = Vec::new();
    let mut section: Option<String> = None;
    let mut seen_sections = BTreeSet::new();
    let mut package_keys = BTreeSet::new();
    let mut dependency_keys = BTreeSet::new();
    let mut feature_keys = BTreeSet::new();

    for (idx, raw) in text.lines().enumerate() {
        let lineno = idx + 1;
        let line = strip_comment(raw)
            .map_err(|message| format!("{display_path}:{lineno}: {message}"))?
            .trim();
        if line.is_empty() {
            continue;
        }
        let err = |msg: &str| format!("{display_path}:{lineno}: {msg}: `{line}`");

        if line.starts_with('[') {
            if line.starts_with("[[") {
                return Err(err("custom Cargo targets are not supported"));
            }
            let inner = line
                .strip_prefix('[')
                .and_then(|v| v.strip_suffix(']'))
                .ok_or_else(|| err("malformed section header"))?
                .to_string();
            let known =
                inner == "package" || DEP_SECTIONS.contains(&inner.as_str()) || inner == "features";
            if !known {
                // Anything unrecognized that could smuggle dependencies (target-specific
                // tables, patch/replace) is rejected, not skipped.
                return Err(err("unsupported manifest section"));
            }
            if !seen_sections.insert(inner.clone()) {
                return Err(err("duplicate manifest section"));
            }
            section = Some(inner);
            continue;
        }

        match section.as_deref() {
            Some("package") => {
                if let Some((k, v)) = line.split_once('=') {
                    let (k, v) = (k.trim(), v.trim());
                    if !package_keys.insert(k.to_string()) {
                        return Err(err("duplicate package key"));
                    }
                    match k {
                        "name" => {
                            name = Some(
                                unquote(v)
                                    .filter(|value| !value.is_empty())
                                    .ok_or_else(|| err("name must be a quoted string"))?
                                    .to_string(),
                            );
                        }
                        "version" => {
                            version = Some(
                                unquote(v)
                                    .filter(|value| !value.is_empty())
                                    .ok_or_else(|| {
                                        err("version must be a non-empty quoted string")
                                    })?
                                    .to_string(),
                            );
                        }
                        "edition" => {
                            edition = Some(
                                unquote(v)
                                    .ok_or_else(|| err("edition must be a quoted string"))?
                                    .to_string(),
                            );
                        }
                        "license" => {
                            license = Some(
                                unquote(v)
                                    .filter(|value| !value.is_empty())
                                    .ok_or_else(|| {
                                        err("license must be a non-empty quoted string")
                                    })?
                                    .to_string(),
                            );
                        }
                        "build" | "autobins" | "autolib" | "autoexamples" | "autotests"
                        | "autobenches" | "links" => {
                            return Err(err("custom targets and build scripts are forbidden"));
                        }
                        _ => {} // version, license, publish, …
                    }
                } else {
                    return Err(err("expected `key = value`"));
                }
            }
            Some(s) if DEP_SECTIONS.contains(&s) => {
                let (key, value) = line
                    .split_once('=')
                    .ok_or_else(|| err("expected `<dep> = <spec>`"))?;
                let dep_name = key.trim().to_string();
                if dep_name.is_empty()
                    || !dep_name
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
                {
                    return Err(err("invalid dependency name"));
                }
                if !dependency_keys.insert((s.to_string(), dep_name.clone())) {
                    return Err(err("duplicate dependency key in section"));
                }
                let value = value.trim();
                let path = dependency_path(value).map_err(&err)?;
                deps.push(Dep {
                    name: dep_name,
                    section: s.to_string(),
                    path,
                });
            }
            Some("features") => {
                let (key, value) = line
                    .split_once('=')
                    .ok_or_else(|| err("expected `<feature> = [<entries>]`"))?;
                let feature = key.trim();
                if feature.is_empty()
                    || !feature
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
                {
                    return Err(err("invalid feature name"));
                }
                if !feature_keys.insert(feature.to_string()) {
                    return Err(err("duplicate feature key"));
                }
                string_array(value.trim()).map_err(&err)?;
            }
            Some(_) => return Err(err("unsupported manifest content")),
            None => return Err(err("content before any section header")),
        }
    }

    Ok(Manifest {
        name: name.ok_or_else(|| format!("{display_path}: missing package.name"))?,
        version,
        edition: edition.ok_or_else(|| format!("{display_path}: missing package.edition"))?,
        license,
        deps,
        features: feature_keys.into_iter().collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const OK: &str = "[package]\nname = \"fln-core\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[dependencies]\n";

    #[test]
    fn parses_stub_manifest() {
        let m = parse(OK, "t").expect("parses");
        assert_eq!(m.name, "fln-core");
        assert_eq!(m.version.as_deref(), Some("0.0.0"));
        assert_eq!(m.edition, "2024");
        assert!(m.license.is_none());
        assert!(m.deps.is_empty());
        assert!(m.features.is_empty());
    }

    #[test]
    fn parses_path_and_version_deps() {
        let text = format!(
            "{OK}fln-core = {{ path = \"../fln-core\" }}\nserde = \"1\"\n\n[dev-dependencies]\nfln-hash = {{ path = \"../fln-hash\" }}\n"
        );
        let m = parse(&text, "t").expect("parses");
        assert_eq!(m.deps.len(), 3);
        assert_eq!(m.deps[0].path.as_deref(), Some("../fln-core"));
        assert!(m.deps[1].path.is_none());
        assert_eq!(m.deps[2].section, "dev-dependencies");
    }

    #[test]
    fn rejects_unknown_sections_and_workspace_inheritance() {
        assert!(parse("[patch.crates-io]\nx = \"1\"\n", "t").is_err());
        assert!(parse("[target.'cfg(unix)'.dependencies]\nlibc = \"1\"\n", "t").is_err());
        let ws = format!("{OK}serde.workspace = true\n");
        assert!(parse(&ws, "t").is_err());
    }

    #[test]
    fn features_section_is_validated_without_creating_dependency_edges() {
        let text = format!("{OK}\n[features]\niron = []\nfrontier = [\"iron\", \"dep:fln-jit\"]\n");
        let m = parse(&text, "t").expect("parses");
        assert!(m.deps.is_empty());
        assert_eq!(m.features, ["frontier", "iron"]);

        let malformed = format!("{OK}\n[features]\niron = [\"ok\",, \"bad\"]\n");
        assert!(parse(&malformed, "t").is_err());
        let adjacent_strings = format!("{OK}\n[features]\niron = [\"one\" \"two\"]\n");
        assert!(parse(&adjacent_strings, "t").is_err());
        let duplicate = format!("{OK}\n[features]\niron = [\"same\", \"same\"]\n");
        assert!(parse(&duplicate, "t").is_err());
    }

    #[test]
    fn dependency_path_is_a_key_not_a_substring() {
        let fake = format!("{OK}asupersync = {{ features = [\"pathfinder\"] }}\n");
        let parsed = parse(&fake, "t").expect("supported feature list parses");
        assert!(parsed.deps[0].path.is_none());

        let renamed = format!("{OK}fln-core = {{ package = \"serde\", path = \"../fln-core\" }}\n");
        assert!(parse(&renamed, "t").is_err());
        let dotted = format!("{OK}fln-core.path = \"../fln-core\"\n");
        assert!(parse(&dotted, "t").is_err());

        let typed = format!(
            "{OK}fln-core = {{ path = \"../fln-core\", optional = true, default-features = false, features = [\"one\", \"two\"] }}\n"
        );
        assert!(parse(&typed, "t").is_ok());
        let malformed_bool =
            format!("{OK}fln-core = {{ path = \"../fln-core\", optional = \"yes\" }}\n");
        assert!(parse(&malformed_bool, "t").is_err());
        let duplicate_feature = format!(
            "{OK}fln-core = {{ path = \"../fln-core\", features = [\"same\", \"same\"] }}\n"
        );
        assert!(parse(&duplicate_feature, "t").is_err());

        let trailing_comma = format!("{OK}fln-core = {{ path = \"../fln-core\", }}\n");
        assert!(parse(&trailing_comma, "t").is_ok());
        for malformed_table in [
            "{}",
            "{, path = \"../fln-core\"}",
            "{path = \"../fln-core\",, optional = true}",
            "{path = \"\"}",
            "{path = \"../fln-core\" \"../fln-hash\"}",
        ] {
            let malformed = format!("{OK}fln-core = {malformed_table}\n");
            assert!(
                parse(&malformed, "t").is_err(),
                "accepted {malformed_table}"
            );
        }
    }

    #[test]
    fn suite_package_parser_extracts_multisection_metadata_and_fails_closed() {
        let suite = "\
[workspace]
members = [
    \".\",
    \"sub\",
]

[package]
name = \"asupersync\"
version = \"0.6.2\"
edition = \"2024\"
license = \"LicenseRef-MIT-OpenAI-Anthropic-Rider\"
include = [
    \"Cargo.toml\",
    \"[package]\", # inside array literal, must not reset section
    \"src/**\",
]

[features]
default = [\"runtime-core\"]
slim = [
    \"runtime-core\",
]

[dependencies]
serde = { version = \"1.0\", features = [\"derive\"] }

[[bin]]
name = \"asupersync\"
";
        let parsed = parse_suite_package(suite, "suite/Cargo.toml").expect("parses");
        assert_eq!(parsed.name, "asupersync");
        assert_eq!(parsed.version.as_deref(), Some("0.6.2"));
        assert_eq!(
            parsed.license.as_deref(),
            Some("LicenseRef-MIT-OpenAI-Anthropic-Rider")
        );
        assert!(parsed.links.is_none());
        assert!(!parsed.proc_macro);

        let with_links_and_pm = "\
[package]
name = \"demo-pm\"
version = \"1.0.0\"
license = \"MIT\"
links = \"demo-native\"

[lib]
proc-macro = true
";
        let pm = parse_suite_package(with_links_and_pm, "pm/Cargo.toml").expect("parses");
        assert_eq!(pm.links.as_deref(), Some("demo-native"));
        assert!(pm.proc_macro);

        // Fail closed on duplicate sections, duplicate keys, missing name, or unterminated arrays.
        assert!(
            parse_suite_package("[package]\nname = \"a\"\n[package]\nname = \"b\"\n", "t").is_err()
        );
        assert!(parse_suite_package("[package]\nname = \"a\"\nname = \"b\"\n", "t").is_err());
        assert!(parse_suite_package("[package]\nversion = \"1.0.0\"\n", "t").is_err());
        assert!(parse_suite_package("[package]\nname = \"a\"\ninclude = [\n\"x\"\n", "t").is_err());
    }

    #[test]
    fn rejects_custom_target_roots_and_build_scripts() {
        let custom_lib = format!("{OK}\n[lib]\npath = \"elsewhere.rs\"\n");
        assert!(parse(&custom_lib, "t").is_err());
        let build_script = OK.replace(
            "edition = \"2024\"",
            "edition = \"2024\"\nbuild = \"build.rs\"",
        );
        assert!(parse(&build_script, "t").is_err());
    }

    #[test]
    fn parses_constrained_root_workspace() {
        let root = "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\"]\n";
        assert_eq!(
            parse_root_manifest(root, "Cargo.toml")
                .expect("parses")
                .members,
            vec!["crates/*", "tools/*"]
        );
        assert!(parse_root_manifest(
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/fln-core\"]\nexclude = [\"crates/rogue\"]\n",
            "Cargo.toml"
        )
        .is_err());
    }

    #[test]
    fn rejects_ambiguous_duplicate_workspace_shape() {
        for root in [
            "[workspace]\nresolver = \"3\"\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\"]\n",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\"]\nmembers = [\"crates/*\", \"tools/*\"]\n",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\", \"crates/*\"]\n",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\"]\n[workspace]\n",
        ] {
            assert!(parse_root_manifest(root, "Cargo.toml").is_err());
        }
    }

    #[test]
    fn rejects_ambiguous_duplicate_package_dependency_and_feature_shape() {
        let duplicate_name = OK.replace(
            "name = \"fln-core\"",
            "name = \"fln-core\"\nname = \"fln-core\"",
        );
        assert!(parse(&duplicate_name, "t").is_err());

        let duplicate_package = format!("{OK}\n[package]\nversion = \"0.0.0\"\n");
        assert!(parse(&duplicate_package, "t").is_err());

        let duplicate_dep =
            format!("{OK}fln-hash = \"1\"\nfln-hash = {{ path = \"../fln-hash\" }}\n");
        assert!(parse(&duplicate_dep, "t").is_err());

        let duplicate_dep_section = format!("{OK}\n[dependencies]\n");
        assert!(parse(&duplicate_dep_section, "t").is_err());

        let duplicate_feature = format!("{OK}\n[features]\niron = []\niron = []\n");
        assert!(parse(&duplicate_feature, "t").is_err());
    }
}
