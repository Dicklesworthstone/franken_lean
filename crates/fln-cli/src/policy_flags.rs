//! Global CLI mode & capability policy flags shared across `fln` and `lean`
//! personalities (`--mode faithful|sound|frontier`, `--reproducible`,
//! `--no-plugins`, `--pure-elab`, `--trust standard|release|paranoid`;
//! Plan §3/§17.1; bead `fln-rc1218-bridge-program-gtxv.37`).

use std::cell::RefCell;
use std::ffi::OsString;

use fln_core::mode::Mode;

use crate::UsageError;

/// Trust / consensus posture requested via `--trust`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum CliTrustLevel {
    #[default]
    Standard,
    Release,
    Paranoid,
}

impl CliTrustLevel {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Standard => "standard",
            Self::Release => "release",
            Self::Paranoid => "paranoid",
        }
    }

    fn parse(raw: &str) -> Result<Self, UsageError> {
        match raw.to_ascii_lowercase().as_str() {
            "standard" => Ok(Self::Standard),
            "release" => Ok(Self::Release),
            "paranoid" => Ok(Self::Paranoid),
            other => Err(UsageError(format!(
                "invalid value `{other}` for --trust (expected standard, release, or paranoid)"
            ))),
        }
    }
}

/// Active global policy extracted from `--mode`, `--reproducible`,
/// `--no-plugins`, `--pure-elab`, and `--trust`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct GlobalCliPolicy {
    pub(crate) mode: Mode,
    pub(crate) reproducible: bool,
    pub(crate) no_plugins: bool,
    pub(crate) pure_elab: bool,
    pub(crate) trust: CliTrustLevel,
    pub(crate) trust_explicit: Option<CliTrustLevel>,
}

impl Default for GlobalCliPolicy {
    fn default() -> Self {
        Self {
            mode: Mode::Sound,
            reproducible: false,
            no_plugins: false,
            pure_elab: false,
            trust: CliTrustLevel::Standard,
            trust_explicit: None,
        }
    }
}

thread_local! {
    static ACTIVE_CLI_POLICY: RefCell<GlobalCliPolicy> = RefCell::new(GlobalCliPolicy::default());
    static BUILD_EXPLAIN_LEDGER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(crate) fn build_explain_ledger_enabled() -> bool {
    BUILD_EXPLAIN_LEDGER.with(|cell| cell.get())
}

pub(crate) fn with_build_explain_ledger<T>(enabled: bool, f: impl FnOnce() -> T) -> T {
    let prev = BUILD_EXPLAIN_LEDGER.with(|cell| {
        let old = cell.get();
        cell.set(enabled);
        old
    });
    struct LedgerGuard(bool);
    impl Drop for LedgerGuard {
        fn drop(&mut self) {
            BUILD_EXPLAIN_LEDGER.with(|cell| cell.set(self.0));
        }
    }
    let _guard = LedgerGuard(prev);
    f()
}

pub(crate) fn active_cli_policy() -> GlobalCliPolicy {
    ACTIVE_CLI_POLICY.with(|cell| *cell.borrow())
}

pub(crate) fn with_cli_policy<T>(policy: GlobalCliPolicy, f: impl FnOnce() -> T) -> T {
    let prev = ACTIVE_CLI_POLICY.with(|cell| {
        let old = *cell.borrow();
        *cell.borrow_mut() = policy;
        old
    });
    struct Guard(GlobalCliPolicy);
    impl Drop for Guard {
        fn drop(&mut self) {
            ACTIVE_CLI_POLICY.with(|cell| *cell.borrow_mut() = self.0);
        }
    }
    let _guard = Guard(prev);
    f()
}

pub(crate) const fn mode_as_str(mode: Mode) -> &'static str {
    match mode {
        Mode::Faithful => "faithful",
        Mode::Sound => "sound",
        Mode::Frontier => "frontier",
    }
}

fn parse_mode(raw: &str) -> Result<Mode, UsageError> {
    match raw.to_ascii_lowercase().as_str() {
        "faithful" => Ok(Mode::Faithful),
        "sound" => Ok(Mode::Sound),
        "frontier" => Ok(Mode::Frontier),
        other => Err(UsageError(format!(
            "invalid value `{other}` for --mode (expected faithful, sound, or frontier)"
        ))),
    }
}

/// Extract global CLI policy flags (`--mode`, `--reproducible`, `--no-plugins`,
/// `--pure-elab`, `--trust`), stopping at `--`.
///
/// Enforces fail-closed policy invariants at parse time:
/// - `--no-plugins` paired with `--plugin` or `--load-dynlib` refuses cleanly
///   naming the offending plugin/library!
pub(crate) fn take_global_policy_flags(
    arguments: Vec<OsString>,
    stop_at_run: bool,
) -> Result<(Vec<OsString>, GlobalCliPolicy), UsageError> {
    let mut remaining = Vec::with_capacity(arguments.len());
    let mut policy = GlobalCliPolicy::default();
    let mut requested_plugins: Vec<String> = Vec::new();
    let mut iter = arguments.into_iter();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if !options {
            remaining.push(arg);
            continue;
        }
        if arg == "--" || (stop_at_run && (arg == "--run" || arg == "-r")) {
            options = false;
            remaining.push(arg);
            continue;
        }
        let Some(text) = arg.to_str() else {
            remaining.push(arg);
            continue;
        };
        if text == "--mode" {
            let next = iter.next().ok_or_else(|| {
                UsageError("--mode requires a value (faithful|sound|frontier)".to_owned())
            })?;
            let raw = next
                .to_str()
                .ok_or_else(|| UsageError("--mode must be valid UTF-8".to_owned()))?;
            policy.mode = parse_mode(raw)?;
            continue;
        }
        if let Some(raw) = text.strip_prefix("--mode=") {
            policy.mode = parse_mode(raw)?;
            continue;
        }
        if text == "--reproducible" {
            policy.reproducible = true;
            continue;
        }
        if text == "--no-plugins" {
            policy.no_plugins = true;
            continue;
        }
        if text == "--pure-elab" {
            policy.pure_elab = true;
            continue;
        }
        if text == "--trust" {
            let next = iter.next().ok_or_else(|| {
                UsageError("--trust requires a value (standard|release|paranoid)".to_owned())
            })?;
            let raw = next
                .to_str()
                .ok_or_else(|| UsageError("--trust must be valid UTF-8".to_owned()))?;
            let parsed = CliTrustLevel::parse(raw)?;
            policy.trust = parsed;
            policy.trust_explicit = Some(parsed);
            continue;
        }
        if let Some(raw) = text.strip_prefix("--trust=") {
            let parsed = CliTrustLevel::parse(raw)?;
            policy.trust = parsed;
            policy.trust_explicit = Some(parsed);
            continue;
        }
        // Track plugin requests without consuming them so `--no-plugins` can fail closed with exact name!
        if text == "--plugin" || text == "--load-dynlib" {
            remaining.push(arg);
            if let Some(val) = iter.next() {
                requested_plugins.push(val.to_string_lossy().into_owned());
                remaining.push(val);
            }
            continue;
        }
        if let Some(val) = text
            .strip_prefix("--plugin=")
            .or_else(|| text.strip_prefix("--load-dynlib="))
        {
            requested_plugins.push(val.to_owned());
            remaining.push(arg);
            continue;
        }
        remaining.push(arg);
    }

    if policy.no_plugins && !requested_plugins.is_empty() {
        return Err(UsageError(format!(
            "policy refusal (--no-plugins): plugin loading forbidden for module `{}`",
            requested_plugins[0]
        )));
    }

    Ok((remaining, policy))
}
