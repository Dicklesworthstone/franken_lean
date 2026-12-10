//! The single sanctioned Rule-D2 external subprocess capsule (plan §3, D2, D17;
//! bead `fln-7k0`).
//!
//! # Constitutional laws enforced here
//!
//! 1. **Exactly two optional external tools (D2).** Only
//!    [`D2ToolKind::SystemCCompiler`] (from `--backend c` / `leanc`) and
//!    [`D2ToolKind::SystemGit`] (from Lake dependency fetching) may ever be
//!    spawned. Both the requested executable name and the symlink-resolved
//!    canonical basename are validated against a strict allowlist; shells
//!    (`sh`, `bash`, `dash`, `zsh`), the Reference toolchain (`lean`,
//!    `leanchecker`), SAT solvers (`cadical`, `z3`), network downloaders
//!    (`curl`, `wget`), and archivers (`tar`, `gzip`) are refused before spawn.
//! 2. **Argv-only, environment-allowlisted, private-job isolation.** Every job
//!    clears the inherited environment (`env_clear()`), admits only explicitly
//!    allowlisted keys (never ambient tokens or secrets), executes directly
//!    without shell interpretation, runs with a private `0o700` job directory,
//!    and captures stdout/stderr to private `0o600` files under hard byte
//!    budgets.
//! 3. **Process-tree cancellation (`ProcessGroupChild`).** Timeouts,
//!    cooperative cancellation (`FL-INV-07`), and output-bomb stops kill the
//!    entire process group before reaping the leader so grandchildren never
//!    survive as orphans.
//! 4. **Atomic result publication.** When [`D2AtomicOutput`] is configured, the
//!    external tool writes to a unique staging path in the destination's parent
//!    directory (same filesystem), which is hashed and atomically renamed into
//!    place ONLY on exit 0 without cancellation or budget violation. Any
//!    failure removes the staging file so no half-written product ever appears.
//! 5. **Full provenance + D17 structural reproducibility exclusion.** Every job
//!    hashes its canonical executable (`Domain::ArtifactProduct`) before AND
//!    after execution (catching TOCTOU swaps), records argv (with URL
//!    credentials redacted), admitted env keys (never secret values), and
//!    input/output digests into [`D2ExecutionProvenance`]. Any request under
//!    [`ReproducibilityProfile::Certified`] is refused before spawn, and every
//!    result tags [`ExternalToolProduct`] so `recompute_certified_eligibility`
//!    structurally rejects certified claims.
//! 6. **Absent-tool `CapabilityDenied` names the native alternative.** Missing
//!    `cc` names the native **Iron** backend; missing `git` names **atp / HTTPS
//!    CAS cache sync** — never silent substitution.

use std::ffi::OsString;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use fln_core::mode::{DeterminismClass, ExternalToolProduct, ReproducibilityProfile};
use fln_core::outcome::{Inconclusive, Outcome};
use fln_hash::canon::CanonWriter;
use fln_hash::domain::{Digest, Domain, DomainHasher, hash};
use fln_unsafe_abi::process::ProcessGroupChild;

/// Default hard cap on captured stdout bytes per invocation (1 MiB).
pub const DEFAULT_MAX_STDOUT_BYTES: u64 = 1024 * 1024;
/// Default hard cap on captured stderr bytes per invocation (1 MiB).
pub const DEFAULT_MAX_STDERR_BYTES: u64 = 1024 * 1024;
/// Default hard cap on combined stdout + stderr bytes (2 MiB).
pub const DEFAULT_MAX_COMBINED_OUTPUT_BYTES: u64 = 2 * 1024 * 1024;
/// Default maximum executable file size hashed for provenance (64 MiB).
pub const DEFAULT_MAX_EXECUTABLE_BYTES: u64 = 64 * 1024 * 1024;
/// Default maximum single input/output artifact file size hashed (128 MiB).
pub const DEFAULT_MAX_ARTIFACT_BYTES: u64 = 128 * 1024 * 1024;
/// Default maximum argument count.
pub const DEFAULT_MAX_ARGS: usize = 256;
/// Default maximum single argument byte length (16 KiB).
pub const DEFAULT_MAX_ARG_BYTES: usize = 16 * 1024;
/// Default wall-clock job deadline (120 seconds).
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);
/// Default poll interval while monitoring child process, timeout, and output caps.
pub const DEFAULT_POLL_INTERVAL: Duration = Duration::from_millis(5);

static NEXT_D2_JOB: AtomicU64 = AtomicU64::new(0);
static NEXT_D2_STAGING: AtomicU64 = AtomicU64::new(0);

/// The ONLY two external tools permitted under constitutional Rule D2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum D2ToolKind {
    /// System C compiler (`cc`/`gcc`/`clang`), strictly from `--backend c` / `leanc`.
    SystemCCompiler,
    /// System `git`, strictly from Lake dependency fetching.
    SystemGit,
}

impl D2ToolKind {
    pub const ALL: [D2ToolKind; 2] = [D2ToolKind::SystemCCompiler, D2ToolKind::SystemGit];

    pub const fn label(self) -> &'static str {
        match self {
            D2ToolKind::SystemCCompiler => "cc",
            D2ToolKind::SystemGit => "git",
        }
    }

    pub const fn external_product(self) -> ExternalToolProduct {
        match self {
            D2ToolKind::SystemCCompiler => ExternalToolProduct::SystemCCompiler,
            D2ToolKind::SystemGit => ExternalToolProduct::SystemGit,
        }
    }

    /// All D2 external-tool executions are strictly class `D4External`.
    pub const fn determinism_class(self) -> DeterminismClass {
        let _ = self;
        DeterminismClass::D4External
    }

    /// Native alternative named in every `CapabilityDenied` error (Rule D2).
    pub const fn native_alternative(self) -> &'static str {
        match self {
            D2ToolKind::SystemCCompiler => {
                "use the native Iron backend (fln-comp / Golem) instead of --backend c"
            }
            D2ToolKind::SystemGit => {
                "use atp / HTTPS CAS cache sync or materialize locked dependencies manually"
            }
        }
    }

    /// Strict basename allowlist enforced on BOTH requested and canonicalized
    /// executable names. Rejects shells, Reference `lean`/`leanchecker`,
    /// SAT solvers, network downloaders, archivers, and interpreters.
    pub fn is_allowed_executable_name(self, raw_name: &str) -> bool {
        let name = raw_name.strip_suffix(".exe").unwrap_or(raw_name);
        if name.is_empty() || name.len() > 96 || !name.bytes().all(|b| b.is_ascii_graphic()) {
            return false;
        }
        match self {
            D2ToolKind::SystemGit => name == "git",
            D2ToolKind::SystemCCompiler => is_allowed_c_compiler_basename(name),
        }
    }

    /// Strict allowlist of extra environment variable names callers may pass.
    ///
    /// Note: `PATH`, `HOME`, `TMPDIR`, `TEMP`, and `TMP` are owned exclusively
    /// by the capsule's private `0o700` job sandbox and cannot be overridden by
    /// callers.
    pub fn is_allowed_env_key(self, key: &str) -> bool {
        match self {
            D2ToolKind::SystemCCompiler => matches!(
                key,
                "CPATH"
                    | "C_INCLUDE_PATH"
                    | "LIBRARY_PATH"
                    | "LANG"
                    | "LC_ALL"
                    | "LC_CTYPE"
                    | "LC_MESSAGES"
                    | "SOURCE_DATE_EPOCH"
            ),
            D2ToolKind::SystemGit => matches!(
                key,
                "GIT_INDEX_FILE"
                    | "GIT_DIR"
                    | "GIT_WORK_TREE"
                    | "GIT_AUTHOR_NAME"
                    | "GIT_AUTHOR_EMAIL"
                    | "GIT_COMMITTER_NAME"
                    | "GIT_COMMITTER_EMAIL"
                    | "HTTP_PROXY"
                    | "HTTPS_PROXY"
                    | "ALL_PROXY"
                    | "NO_PROXY"
                    | "http_proxy"
                    | "https_proxy"
                    | "all_proxy"
                    | "no_proxy"
            ),
        }
    }
}

fn is_allowed_c_compiler_basename(name: &str) -> bool {
    if matches!(
        name,
        "cc" | "c89" | "c99" | "c11" | "c17" | "gcc" | "clang" | "clang-cl" | "tcc" | "musl-gcc"
    ) {
        return true;
    }
    // Versioned compiler names: `gcc-15`, `clang-18`, `gcc-13.2`, etc.
    for prefix in ["gcc-", "clang-"] {
        if let Some(ver) = name.strip_prefix(prefix)
            && is_compiler_version_suffix(ver)
        {
            return true;
        }
    }
    // Target-triple prefixed compilers: e.g., `x86_64-linux-gnu-gcc-15`,
    // `aarch64-linux-gnu-gcc`, `x86_64-apple-darwin-clang-18`.
    for marker in ["-gcc", "-clang"] {
        if let Some((triple, rest)) = name.rsplit_once(marker)
            && is_valid_target_triple(triple)
        {
            if rest.is_empty() {
                return true;
            }
            if let Some(ver) = rest.strip_prefix('-')
                && is_compiler_version_suffix(ver)
            {
                return true;
            }
        }
    }
    false
}

fn is_compiler_version_suffix(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 16
        && s.bytes().all(|b| b.is_ascii_digit() || b == b'.')
        && s.bytes().next().is_some_and(|b| b.is_ascii_digit())
        && s.bytes().last().is_some_and(|b| b.is_ascii_digit())
        && !s.contains("..")
}

fn is_valid_target_triple(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 64
        && s.contains('-')
        && s.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_' | b'.')
        })
        && s.bytes().next().is_some_and(|b| b.is_ascii_alphanumeric())
}

fn is_safe_locale_value(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 64
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'@'))
}

/// Hard resource and safety budgets for a D2 subprocess invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct D2Limits {
    pub timeout: Duration,
    pub max_stdout_bytes: u64,
    pub max_stderr_bytes: u64,
    pub max_combined_output_bytes: u64,
    pub max_executable_bytes: u64,
    pub max_artifact_bytes: u64,
    pub max_args: usize,
    pub max_arg_bytes: usize,
    pub poll_interval: Duration,
}

impl Default for D2Limits {
    fn default() -> Self {
        Self {
            timeout: DEFAULT_TIMEOUT,
            max_stdout_bytes: DEFAULT_MAX_STDOUT_BYTES,
            max_stderr_bytes: DEFAULT_MAX_STDERR_BYTES,
            max_combined_output_bytes: DEFAULT_MAX_COMBINED_OUTPUT_BYTES,
            max_executable_bytes: DEFAULT_MAX_EXECUTABLE_BYTES,
            max_artifact_bytes: DEFAULT_MAX_ARTIFACT_BYTES,
            max_args: DEFAULT_MAX_ARGS,
            max_arg_bytes: DEFAULT_MAX_ARG_BYTES,
            poll_interval: DEFAULT_POLL_INTERVAL,
        }
    }
}

/// Specification for atomic result publication of an output file produced by
/// the D2 subprocess (e.g., `cc -o <staging>` -> atomic rename to `final_destination`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct D2AtomicOutput {
    /// Optional flag inserted immediately before the staging path (e.g., `Some("-o")`),
    /// or `None` if `replace_arg_index` rewrites an existing argument slot.
    pub flag: Option<String>,
    /// If set, replaces `args[index]` with the staging path instead of appending.
    pub replace_arg_index: Option<usize>,
    /// Final destination path promoted atomically ONLY on clean exit 0.
    pub final_destination: PathBuf,
}

/// Complete typed specification for one D2 external-tool execution.
#[derive(Debug, Clone)]
pub struct D2JobRequest {
    pub tool: D2ToolKind,
    /// D17 gate: `ReproducibilityProfile::Certified` is refused before spawn.
    pub reproducibility: ReproducibilityProfile,
    /// Optional explicit executable path or command name (e.g., from `LEAN_CC`).
    /// Still strictly checked against `tool.is_allowed_executable_name`.
    pub executable_override: Option<PathBuf>,
    /// Optional `argv[0]` preserved for transcript parity (must satisfy tool allowlist).
    pub invoked_arg0: Option<String>,
    /// Working directory for the child process.
    pub cwd: PathBuf,
    /// Argv arguments (never interpreted by a shell).
    pub args: Vec<OsString>,
    /// Extra environment bindings validated against `tool.is_allowed_env_key`.
    pub extra_allowlisted_env: Vec<(String, OsString)>,
    /// Inherit validated locale keys (`LANG`/`LC_ALL`/`LC_CTYPE`/`LC_MESSAGES`)
    /// rather than forcing `LC_ALL=C` (for `leanc` transcript fidelity).
    pub inherit_safe_locale: bool,
    /// Inherit explicit proxy vars for `SystemGit` without recording values.
    pub inherit_proxy_env: bool,
    /// Optional input files hashed before spawn into `provenance.input_digests`.
    pub input_files: Vec<PathBuf>,
    /// Optional atomic output staging + rename specification.
    pub atomic_output: Option<D2AtomicOutput>,
    /// Optional parent directory for the private `0o700` job directory.
    pub job_parent_dir: Option<PathBuf>,
    /// Keep the private job directory on failure for post-mortem diagnosis.
    pub retain_job_dir_on_failure: bool,
    /// Hard budgets (timeout, output caps, arg caps).
    pub limits: D2Limits,
}

impl D2JobRequest {
    /// Construct a standard D2 request with safe defaults (`Standard` profile).
    pub fn new(tool: D2ToolKind, cwd: impl Into<PathBuf>, args: Vec<OsString>) -> Self {
        Self {
            tool,
            reproducibility: ReproducibilityProfile::Standard,
            executable_override: None,
            invoked_arg0: None,
            cwd: cwd.into(),
            args,
            extra_allowlisted_env: Vec::new(),
            inherit_safe_locale: false,
            inherit_proxy_env: false,
            input_files: Vec::new(),
            atomic_output: None,
            job_parent_dir: None,
            retain_job_dir_on_failure: false,
            limits: D2Limits::default(),
        }
    }
}

/// Complete provenance record emitted for every D2 external-tool execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct D2ExecutionProvenance {
    pub tool: D2ToolKind,
    pub external_product: ExternalToolProduct,
    pub determinism_class: DeterminismClass,
    /// Canonical symlink-resolved executable path.
    pub executable_path: PathBuf,
    /// BLAKE3 `Domain::ArtifactProduct` content digest of the exact binary executed.
    pub executable_digest: Digest,
    /// Redacted argv list (credentials stripped from URLs).
    pub argv_redacted: Vec<String>,
    /// Sorted list of allowlisted environment variable *names* admitted (values omitted).
    pub admitted_env_keys: Vec<String>,
    /// Sorted `(path_label, digest)` pairs for declared inputs.
    pub input_digests: Vec<(String, Digest)>,
    /// Sorted `(path_label, digest)` pairs for atomically published outputs.
    pub output_digests: Vec<(String, Digest)>,
    pub pid: u32,
    pub exit_code: Option<i32>,
    pub stdout_bytes: u64,
    pub stderr_bytes: u64,
    pub stdout_prefix_digest: Digest,
    pub stderr_prefix_digest: Digest,
}

impl D2ExecutionProvenance {
    /// Canonical domain-separated provenance digest (`Domain::OperationalMeta`).
    ///
    /// Swapping the executable binary, any argument, admitted env key, input
    /// digest, or output digest strictly changes this digest so dependent D4
    /// cache records invalidate deterministically.
    pub fn provenance_root(&self) -> Digest {
        let mut writer = CanonWriter::new();
        writer.str("fln.d2-provenance/1");
        writer.str(self.tool.label());
        writer.u8(self.determinism_class.tag());
        writer.str(&self.executable_path.to_string_lossy());
        writer.bytes(&self.executable_digest.0);
        writer.u64(self.argv_redacted.len() as u64);
        for arg in &self.argv_redacted {
            writer.str(arg);
        }
        writer.u64(self.admitted_env_keys.len() as u64);
        for key in &self.admitted_env_keys {
            writer.str(key);
        }
        writer.u64(self.input_digests.len() as u64);
        for (label, digest) in &self.input_digests {
            writer.str(label);
            writer.bytes(&digest.0);
        }
        writer.u64(self.output_digests.len() as u64);
        for (label, digest) in &self.output_digests {
            writer.str(label);
            writer.bytes(&digest.0);
        }
        writer.bool(self.exit_code.is_some());
        if let Some(code) = self.exit_code {
            writer.i64(i64::from(code));
        }
        writer.u64(self.stdout_bytes);
        writer.u64(self.stderr_bytes);
        writer.bytes(&self.stdout_prefix_digest.0);
        writer.bytes(&self.stderr_prefix_digest.0);
        hash(Domain::OperationalMeta, &writer.into_bytes())
    }
}

/// Completed result of a D2 subprocess execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct D2ExecutionResult {
    pub status_code: Option<i32>,
    pub success: bool,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub provenance: D2ExecutionProvenance,
    pub external_product: ExternalToolProduct,
}

/// Typed failure from the D2 subprocess capsule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum D2CapsuleError {
    /// D17 structural exclusion: certified reproducible profiles forbid D2 tools.
    CertifiedReproducibilityForbidden {
        tool: D2ToolKind,
        product: ExternalToolProduct,
    },
    /// Required optional external tool or process-group support is unavailable;
    /// always names the native alternative (Iron / atp CAS sync).
    CapabilityDenied {
        tool: D2ToolKind,
        detail: String,
        alternative: &'static str,
    },
    /// Executable name or symlink target violated the strict D2 tool allowlist.
    DisallowedExecutable { tool: D2ToolKind, requested: String },
    /// Caller attempted to pass a non-allowlisted environment variable.
    DisallowedEnvironmentKey { tool: D2ToolKind, key: String },
    /// Argument count, length, or content violated safety bounds.
    InvalidArgument(String),
    /// Executable content hash changed before or during the job (TOCTOU guard).
    ExecutableChangedDuringJob { path: PathBuf },
    /// Job exceeded its wall-clock timeout; process tree was terminated.
    TimedOut {
        tool: D2ToolKind,
        timeout_ms: u64,
        provenance: Box<D2ExecutionProvenance>,
    },
    /// Job exceeded stdout/stderr byte limit; process tree was terminated.
    OutputLimitExceeded {
        tool: D2ToolKind,
        limit_bytes: u64,
        observed_bytes: u64,
        provenance: Box<D2ExecutionProvenance>,
    },
    /// Filesystem or OS spawn/wait failure.
    Io(String),
}

impl fmt::Display for D2CapsuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            D2CapsuleError::CertifiedReproducibilityForbidden { tool, .. } => write!(
                f,
                "D17 reproducibility violation: external tool '{}' is forbidden under --reproducible (Certified); {}",
                tool.label(),
                tool.native_alternative()
            ),
            D2CapsuleError::CapabilityDenied {
                tool,
                detail,
                alternative,
            } => write!(
                f,
                "external tool '{}' is unavailable ({detail}); {alternative} (D2)",
                tool.label()
            ),
            D2CapsuleError::DisallowedExecutable { tool, requested } => write!(
                f,
                "D2 tool allowlist refused executable '{requested}' for '{}' (only sanctioned system {} binaries are permitted)",
                tool.label(),
                tool.label()
            ),
            D2CapsuleError::DisallowedEnvironmentKey { tool, key } => write!(
                f,
                "D2 environment allowlist refused variable '{key}' for '{}'",
                tool.label()
            ),
            D2CapsuleError::InvalidArgument(msg) => write!(f, "invalid D2 argument: {msg}"),
            D2CapsuleError::ExecutableChangedDuringJob { path } => write!(
                f,
                "D2 executable content digest changed during job: {}",
                path.display()
            ),
            D2CapsuleError::TimedOut {
                tool, timeout_ms, ..
            } => write!(
                f,
                "D2 external tool '{}' timed out after {timeout_ms}ms (process group terminated)",
                tool.label()
            ),
            D2CapsuleError::OutputLimitExceeded {
                tool,
                limit_bytes,
                observed_bytes,
                ..
            } => write!(
                f,
                "D2 external tool '{}' exceeded output limit ({observed_bytes} > {limit_bytes} bytes; process group terminated)",
                tool.label()
            ),
            D2CapsuleError::Io(msg) => write!(f, "D2 I/O error: {msg}"),
        }
    }
}

impl std::error::Error for D2CapsuleError {}

/// Outcome of running a job through the D2 subprocess capsule.
pub type D2CapsuleOutcome = Outcome<Result<D2ExecutionResult, D2CapsuleError>>;

/// Resolved and content-hashed D2 tool binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedD2Executable {
    pub tool: D2ToolKind,
    pub canonical_path: PathBuf,
    pub digest: Digest,
    pub invoked_name: String,
}

/// The single sanctioned Rule-D2 subprocess capsule.
pub struct D2SubprocessCapsule;

impl D2SubprocessCapsule {
    /// Resolve, allowlist-check, and content-hash a D2 tool executable without
    /// spawning it.
    pub fn resolve_executable(
        tool: D2ToolKind,
        override_path: Option<&Path>,
        max_executable_bytes: u64,
    ) -> Result<ResolvedD2Executable, D2CapsuleError> {
        if !cfg!(any(target_os = "linux", target_os = "macos")) {
            return Err(D2CapsuleError::CapabilityDenied {
                tool,
                detail: "process-group cancellation requires Linux or macOS".to_owned(),
                alternative: tool.native_alternative(),
            });
        }

        let (invoked_name, candidate) = match override_path {
            Some(explicit) => {
                let raw = explicit.to_string_lossy().into_owned();
                if explicit.as_os_str().is_empty()
                    || explicit.as_os_str().as_encoded_bytes().contains(&0)
                {
                    return Err(D2CapsuleError::DisallowedExecutable {
                        tool,
                        requested: raw,
                    });
                }
                let requested_base = explicit.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if !tool.is_allowed_executable_name(requested_base) {
                    return Err(D2CapsuleError::DisallowedExecutable {
                        tool,
                        requested: raw,
                    });
                }
                let has_path_sep = explicit.is_absolute()
                    || raw.contains('/')
                    || raw.contains('\\')
                    || explicit.components().count() > 1;
                let located = if has_path_sep {
                    if !explicit.is_file() {
                        return Err(D2CapsuleError::CapabilityDenied {
                            tool,
                            detail: format!("executable '{raw}' not found"),
                            alternative: tool.native_alternative(),
                        });
                    }
                    explicit.to_path_buf()
                } else {
                    locate_in_path(requested_base).ok_or_else(|| {
                        D2CapsuleError::CapabilityDenied {
                            tool,
                            detail: format!("executable '{raw}' not found on PATH"),
                            alternative: tool.native_alternative(),
                        }
                    })?
                };
                (requested_base.to_owned(), located)
            }
            None => {
                let default_name = tool.label();
                let located = locate_in_path(default_name).ok_or_else(|| {
                    D2CapsuleError::CapabilityDenied {
                        tool,
                        detail: format!("'{default_name}' not found on PATH"),
                        alternative: tool.native_alternative(),
                    }
                })?;
                (default_name.to_owned(), located)
            }
        };

        let canonical_path =
            fs::canonicalize(&candidate).map_err(|err| D2CapsuleError::CapabilityDenied {
                tool,
                detail: format!("cannot resolve '{}': {err}", candidate.display()),
                alternative: tool.native_alternative(),
            })?;
        // Defense against symlink-to-shell spoofing (e.g. `/tmp/cc -> /bin/sh`):
        // check the symlink-resolved canonical basename against the allowlist too!
        let canonical_base = canonical_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("");
        if !tool.is_allowed_executable_name(canonical_base) {
            return Err(D2CapsuleError::DisallowedExecutable {
                tool,
                requested: format!("{invoked_name} (resolved to {})", canonical_path.display()),
            });
        }
        if !is_executable_regular_file(&canonical_path)? {
            return Err(D2CapsuleError::CapabilityDenied {
                tool,
                detail: format!(
                    "'{}' is not an executable regular file",
                    canonical_path.display()
                ),
                alternative: tool.native_alternative(),
            });
        }

        let digest = hash_file_bounded(&canonical_path, max_executable_bytes)?;
        Ok(ResolvedD2Executable {
            tool,
            canonical_path,
            digest,
            invoked_name,
        })
    }

    /// Execute one bounded, provenanced, process-group-isolated D2 tool job.
    pub fn run(request: &D2JobRequest, cancel: &mut dyn FnMut() -> bool) -> D2CapsuleOutcome {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("D2 job cancelled before start"));
        }

        // 1. D17 structural reproducibility exclusion.
        if request.reproducibility == ReproducibilityProfile::Certified {
            return Outcome::Complete(Err(D2CapsuleError::CertifiedReproducibilityForbidden {
                tool: request.tool,
                product: request.tool.external_product(),
            }));
        }

        // 2. Validate arguments and env allowlist before touching the filesystem.
        if request.args.len() > request.limits.max_args {
            return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                "argument count {} exceeds limit {}",
                request.args.len(),
                request.limits.max_args
            ))));
        }
        for arg in &request.args {
            if arg.len() > request.limits.max_arg_bytes {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                    "argument byte length {} exceeds limit {}",
                    arg.len(),
                    request.limits.max_arg_bytes
                ))));
            }
            if arg.as_encoded_bytes().contains(&0) {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(
                    "argument contains interior NUL byte".to_owned(),
                )));
            }
        }
        if let Some(arg0) = &request.invoked_arg0
            && !request.tool.is_allowed_executable_name(arg0)
        {
            return Outcome::Complete(Err(D2CapsuleError::DisallowedExecutable {
                tool: request.tool,
                requested: arg0.clone(),
            }));
        }
        for (key, value) in &request.extra_allowlisted_env {
            if !request.tool.is_allowed_env_key(key) {
                return Outcome::Complete(Err(D2CapsuleError::DisallowedEnvironmentKey {
                    tool: request.tool,
                    key: key.clone(),
                }));
            }
            if value.as_encoded_bytes().contains(&0) {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                    "environment value for '{key}' contains NUL byte"
                ))));
            }
            if matches!(key.as_str(), "LANG" | "LC_ALL" | "LC_CTYPE" | "LC_MESSAGES")
                && !value.to_str().is_some_and(is_safe_locale_value)
            {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                    "locale environment variable '{key}' contains unsafe characters"
                ))));
            }
        }

        // 3. Resolve & content-hash executable, and validate working directory.
        let resolved = match Self::resolve_executable(
            request.tool,
            request.executable_override.as_deref(),
            request.limits.max_executable_bytes,
        ) {
            Ok(r) => r,
            Err(err) => return Outcome::Complete(Err(err)),
        };
        if !request.cwd.is_dir() {
            return Outcome::Complete(Err(D2CapsuleError::Io(format!(
                "D2 working directory does not exist or is not a directory: {}",
                request.cwd.display()
            ))));
        }

        // 4. Hash declared input files for provenance.
        let mut input_digests = Vec::with_capacity(request.input_files.len());
        for input in &request.input_files {
            if cancel() {
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "D2 job cancelled while hashing inputs",
                ));
            }
            match hash_file_bounded(input, request.limits.max_artifact_bytes) {
                Ok(digest) => input_digests.push((input.to_string_lossy().into_owned(), digest)),
                Err(err) => return Outcome::Complete(Err(err)),
            }
        }
        input_digests.sort_by(|a, b| a.0.cmp(&b.0));

        // 5. Create private 0o700 job directory + clean-on-drop guard.
        let parent = match &request.job_parent_dir {
            Some(dir) => dir.clone(),
            None => std::env::temp_dir(),
        };
        let job_dir = match create_private_job_dir(&parent, request.tool) {
            Ok(dir) => dir,
            Err(err) => return Outcome::Complete(Err(err)),
        };
        let mut job_guard = JobDirGuard {
            path: job_dir.clone(),
            retain: false,
        };
        let home_dir = job_dir.join("home");
        let tmp_dir = job_dir.join("tmp");
        if let Err(err) = create_private_dir(&home_dir).and_then(|()| create_private_dir(&tmp_dir))
        {
            return Outcome::Complete(Err(D2CapsuleError::Io(err.to_string())));
        }

        // 6. Prepare optional same-filesystem atomic output staging path.
        let mut effective_args = request.args.clone();
        let mut staging_output: Option<(PathBuf, PathBuf)> = None;
        if let Some(atomic) = &request.atomic_output {
            let final_dest = if atomic.final_destination.is_absolute() {
                atomic.final_destination.clone()
            } else {
                request.cwd.join(&atomic.final_destination)
            };
            if let Ok(meta) = fs::symlink_metadata(&final_dest) {
                if meta.file_type().is_symlink() {
                    return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                        "atomic output destination refuses to replace symlink: {}",
                        final_dest.display()
                    ))));
                }
                if meta.is_dir() {
                    return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                        "atomic output destination is an existing directory: {}",
                        final_dest.display()
                    ))));
                }
            }
            let Some(dest_parent) = final_dest.parent() else {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(
                    "atomic output destination has no parent directory".to_owned(),
                )));
            };
            if !dest_parent.is_dir() {
                return Outcome::Complete(Err(D2CapsuleError::Io(format!(
                    "atomic output parent directory does not exist: {}",
                    dest_parent.display()
                ))));
            }
            let Some(dest_name) = final_dest.file_name().and_then(|n| n.to_str()) else {
                return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(
                    "atomic output destination has no valid UTF-8 filename".to_owned(),
                )));
            };
            let seq = NEXT_D2_STAGING.fetch_add(1, Ordering::Relaxed);
            let staging_name = build_staging_filename(dest_name, std::process::id(), seq);
            let staging_path = dest_parent.join(staging_name);
            if let Some(idx) = atomic.replace_arg_index {
                if idx >= effective_args.len() {
                    return Outcome::Complete(Err(D2CapsuleError::InvalidArgument(format!(
                        "atomic output replace_arg_index {idx} out of bounds"
                    ))));
                }
                effective_args[idx] = staging_path.as_os_str().to_owned();
            } else {
                if let Some(flag) = &atomic.flag {
                    effective_args.push(OsString::from(flag));
                }
                effective_args.push(staging_path.as_os_str().to_owned());
            }
            staging_output = Some((staging_path, final_dest));
        }

        // 7. Assemble minimal allowlisted environment.
        let mut env_pairs: Vec<(String, OsString)> = vec![
            ("PATH".to_owned(), OsString::from("/usr/bin:/bin")),
            ("HOME".to_owned(), home_dir.as_os_str().to_owned()),
            ("TMPDIR".to_owned(), tmp_dir.as_os_str().to_owned()),
            ("TEMP".to_owned(), tmp_dir.as_os_str().to_owned()),
            ("TMP".to_owned(), tmp_dir.as_os_str().to_owned()),
        ];
        if request.inherit_safe_locale {
            let mut inherited_any = false;
            for key in ["LANG", "LC_ALL", "LC_CTYPE", "LC_MESSAGES"] {
                if let Some(val) = std::env::var_os(key)
                    && let Some(s) = val.to_str()
                    && is_safe_locale_value(s)
                {
                    env_pairs.push((key.to_owned(), val));
                    inherited_any = true;
                }
            }
            if !inherited_any {
                env_pairs.push(("LC_ALL".to_owned(), OsString::from("C")));
            }
        } else {
            env_pairs.push(("LC_ALL".to_owned(), OsString::from("C")));
        }
        if request.tool == D2ToolKind::SystemGit {
            let hooks_dir = job_dir.join("hooks");
            let git_cfg = job_dir.join("gitconfig");
            let setup_res = create_private_dir(&hooks_dir).and_then(|()| {
                let mut cfg_file = create_private_file(&git_cfg)?;
                cfg_file.write_all(
                    b"[core]\n\tfsmonitor = false\n[credential]\n\thelper =\n[gc]\n\tauto = 0\n[maintenance]\n\tauto = false\n[submodule]\n\trecurse = false\n",
                )
            });
            if let Err(err) = setup_res {
                return Outcome::Complete(Err(D2CapsuleError::Io(err.to_string())));
            }
            // Prepend CLI `-c` overrides after atomic arg indexing so repo-local
            // `.git/config` hooks or fsmonitor cannot defeat the capsule.
            let mut hardened_git_args: Vec<OsString> = vec![
                OsString::from("-c"),
                OsString::from("credential.helper="),
                OsString::from("-c"),
                OsString::from("core.fsmonitor=false"),
                OsString::from("-c"),
                OsString::from(format!("core.hooksPath={}", hooks_dir.display())),
                OsString::from("-c"),
                OsString::from("gc.auto=0"),
                OsString::from("-c"),
                OsString::from("maintenance.auto=false"),
                OsString::from("-c"),
                OsString::from("submodule.recurse=false"),
            ];
            hardened_git_args.extend(effective_args);
            effective_args = hardened_git_args;

            env_pairs.push((
                "XDG_CONFIG_HOME".to_owned(),
                home_dir.as_os_str().to_owned(),
            ));
            env_pairs.push(("GIT_CONFIG_NOSYSTEM".to_owned(), OsString::from("1")));
            env_pairs.push((
                "GIT_CONFIG_GLOBAL".to_owned(),
                git_cfg.as_os_str().to_owned(),
            ));
            env_pairs.push(("GIT_TERMINAL_PROMPT".to_owned(), OsString::from("0")));
            env_pairs.push(("GIT_OPTIONAL_LOCKS".to_owned(), OsString::from("0")));
            env_pairs.push((
                "GIT_ALLOW_PROTOCOL".to_owned(),
                OsString::from("file:http:https"),
            ));
            env_pairs.push((
                "GIT_CEILING_DIRECTORIES".to_owned(),
                job_dir.as_os_str().to_owned(),
            ));
            if request.inherit_proxy_env {
                for key in [
                    "HTTP_PROXY",
                    "HTTPS_PROXY",
                    "ALL_PROXY",
                    "NO_PROXY",
                    "http_proxy",
                    "https_proxy",
                    "all_proxy",
                    "no_proxy",
                ] {
                    if let Some(val) = std::env::var_os(key) {
                        env_pairs.push((key.to_owned(), val));
                    }
                }
            }
        }
        for (k, v) in &request.extra_allowlisted_env {
            env_pairs.retain(|(existing, _)| existing != k);
            env_pairs.push((k.clone(), v.clone()));
        }

        let mut admitted_env_keys: Vec<String> = env_pairs.iter().map(|(k, _)| k.clone()).collect();
        admitted_env_keys.sort();
        admitted_env_keys.dedup();

        // 8. TOCTOU check immediately prior to spawn.
        match hash_file_bounded(
            &resolved.canonical_path,
            request.limits.max_executable_bytes,
        ) {
            Ok(d) if d == resolved.digest => {}
            Ok(_) => {
                cleanup_staging(&staging_output);
                return Outcome::Complete(Err(D2CapsuleError::ExecutableChangedDuringJob {
                    path: resolved.canonical_path,
                }));
            }
            Err(err) => {
                cleanup_staging(&staging_output);
                return Outcome::Complete(Err(err));
            }
        }

        // 9. Spawn through the ONE sanctioned ProcessGroupChild chokepoint.
        let stdout_path = job_dir.join("job.stdout");
        let stderr_path = job_dir.join("job.stderr");
        let arg0 = request
            .invoked_arg0
            .as_deref()
            .unwrap_or(&resolved.invoked_name);
        let run_raw = spawn_governed_in_job(
            &resolved.canonical_path,
            Some(arg0),
            &request.cwd,
            &effective_args,
            &env_pairs,
            &stdout_path,
            &stderr_path,
            request.limits,
            cancel,
        );

        let raw = match run_raw {
            Ok(r) => r,
            Err(RawSpawnError::Cancelled) => {
                cleanup_staging(&staging_output);
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "D2 job cancelled (process group terminated)",
                ));
            }
            Err(RawSpawnError::UnsupportedPlatform(msg)) => {
                cleanup_staging(&staging_output);
                return Outcome::Complete(Err(D2CapsuleError::CapabilityDenied {
                    tool: request.tool,
                    detail: msg,
                    alternative: request.tool.native_alternative(),
                }));
            }
            Err(RawSpawnError::Io(msg)) => {
                cleanup_staging(&staging_output);
                job_guard.retain = request.retain_job_dir_on_failure;
                return Outcome::Complete(Err(D2CapsuleError::Io(msg)));
            }
        };

        // Record logical `request.args` (not ephemeral PID-scoped staging paths)
        // so `provenance_root()` remains deterministic across identical runs.
        let argv_redacted: Vec<String> = request
            .args
            .iter()
            .map(|a| redact_url_credentials(&a.to_string_lossy()))
            .collect();

        let mut provenance = D2ExecutionProvenance {
            tool: request.tool,
            external_product: request.tool.external_product(),
            determinism_class: request.tool.determinism_class(),
            executable_path: resolved.canonical_path.clone(),
            executable_digest: resolved.digest,
            argv_redacted,
            admitted_env_keys,
            input_digests,
            output_digests: Vec::new(),
            pid: raw.pid,
            exit_code: raw.status.code(),
            stdout_bytes: raw.stdout_total_bytes,
            stderr_bytes: raw.stderr_total_bytes,
            stdout_prefix_digest: hash(Domain::OperationalMeta, &raw.stdout),
            stderr_prefix_digest: hash(Domain::OperationalMeta, &raw.stderr),
        };

        if let Some(stop) = raw.stop {
            cleanup_staging(&staging_output);
            job_guard.retain = request.retain_job_dir_on_failure;
            return match stop {
                RawStopReason::Timeout => Outcome::Complete(Err(D2CapsuleError::TimedOut {
                    tool: request.tool,
                    timeout_ms: request.limits.timeout.as_millis() as u64,
                    provenance: Box::new(provenance),
                })),
                RawStopReason::OutputLimit {
                    limit_bytes,
                    observed_bytes,
                } => Outcome::Complete(Err(D2CapsuleError::OutputLimitExceeded {
                    tool: request.tool,
                    limit_bytes,
                    observed_bytes,
                    provenance: Box::new(provenance),
                })),
            };
        }

        // Post-execution TOCTOU verification.
        match hash_file_bounded(
            &resolved.canonical_path,
            request.limits.max_executable_bytes,
        ) {
            Ok(d) if d == resolved.digest => {}
            Ok(_) => {
                cleanup_staging(&staging_output);
                return Outcome::Complete(Err(D2CapsuleError::ExecutableChangedDuringJob {
                    path: resolved.canonical_path,
                }));
            }
            Err(err) => {
                cleanup_staging(&staging_output);
                return Outcome::Complete(Err(err));
            }
        }

        // 10. Atomic output publication ONLY on clean exit 0 + non-cancelled.
        let success = raw.status.success();
        if let Some((staging_path, final_dest)) = staging_output {
            if !success {
                let _ = fs::remove_file(&staging_path);
            } else if cancel() {
                let _ = fs::remove_file(&staging_path);
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "D2 job cancelled before atomic output commit",
                ));
            } else {
                match fs::symlink_metadata(&staging_path) {
                    Err(err) if err.kind() == io::ErrorKind::NotFound => {
                        // Tool succeeded without writing the staging output (e.g., `--version`
                        // or dry-run flags); nothing to promote.
                    }
                    Err(err) => {
                        let _ = fs::remove_file(&staging_path);
                        return Outcome::Complete(Err(D2CapsuleError::Io(err.to_string())));
                    }
                    Ok(meta) if meta.file_type().is_symlink() || !meta.is_file() => {
                        remove_staging_entry(&staging_path);
                        return Outcome::Complete(Err(D2CapsuleError::Io(format!(
                            "atomic staging output is not a regular non-symlink file: {}",
                            staging_path.display()
                        ))));
                    }
                    Ok(_) => {
                        // Re-verify destination has not become a symlink during execution.
                        if let Ok(dest_meta) = fs::symlink_metadata(&final_dest)
                            && (dest_meta.file_type().is_symlink() || dest_meta.is_dir())
                        {
                            let _ = fs::remove_file(&staging_path);
                            return Outcome::Complete(Err(D2CapsuleError::Io(format!(
                                "atomic output destination became a symlink or directory: {}",
                                final_dest.display()
                            ))));
                        }
                        if let Ok(file) = File::open(&staging_path) {
                            let _ = file.sync_all();
                        }
                        match hash_file_bounded(&staging_path, request.limits.max_artifact_bytes) {
                            Ok(out_digest) => {
                                if let Err(err) = fs::rename(&staging_path, &final_dest) {
                                    let _ = fs::remove_file(&staging_path);
                                    return Outcome::Complete(Err(D2CapsuleError::Io(
                                        err.to_string(),
                                    )));
                                }
                                if let Some(parent_dir) = final_dest.parent()
                                    && let Ok(dir_handle) = File::open(parent_dir)
                                {
                                    let _ = dir_handle.sync_all();
                                }
                                provenance
                                    .output_digests
                                    .push((final_dest.to_string_lossy().into_owned(), out_digest));
                            }
                            Err(err) => {
                                let _ = fs::remove_file(&staging_path);
                                return Outcome::Complete(Err(err));
                            }
                        }
                    }
                }
            }
        }

        if !success {
            job_guard.retain = request.retain_job_dir_on_failure;
        }

        Outcome::Complete(Ok(D2ExecutionResult {
            status_code: raw.status.code(),
            success,
            stdout: raw.stdout,
            stderr: raw.stderr,
            provenance,
            external_product: request.tool.external_product(),
        }))
    }
}

// ---------------------------------------------------------------------------
// Crate-internal single spawn chokepoint shared with `git.rs`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RawStopReason {
    Timeout,
    OutputLimit {
        limit_bytes: u64,
        observed_bytes: u64,
    },
}

#[derive(Debug)]
pub(crate) enum RawSpawnError {
    Cancelled,
    UnsupportedPlatform(String),
    Io(String),
}

#[derive(Debug)]
pub(crate) struct RawSpawnOutput {
    pub pid: u32,
    pub status: ExitStatus,
    pub stop: Option<RawStopReason>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub stdout_total_bytes: u64,
    pub stderr_total_bytes: u64,
}

/// The ONE production `Command::new` + `ProcessGroupChild::spawn` call site in
/// `fln-lake` (and `leanc`). Both [`D2SubprocessCapsule::run`] and `git.rs`
/// route through this chokepoint.
#[allow(clippy::too_many_arguments)]
pub(crate) fn spawn_governed_in_job(
    executable: &Path,
    arg0: Option<&str>,
    cwd: &Path,
    args: &[OsString],
    env_pairs: &[(String, OsString)],
    stdout_path: &Path,
    stderr_path: &Path,
    limits: D2Limits,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<RawSpawnOutput, RawSpawnError> {
    if cancel() {
        return Err(RawSpawnError::Cancelled);
    }

    let stdout_file =
        create_private_file(stdout_path).map_err(|e| RawSpawnError::Io(e.to_string()))?;
    let stderr_file =
        create_private_file(stderr_path).map_err(|e| RawSpawnError::Io(e.to_string()))?;

    let mut command = Command::new(executable);
    #[cfg(unix)]
    if let Some(a0) = arg0 {
        use std::os::unix::process::CommandExt;
        command.arg0(a0);
    }
    #[cfg(not(unix))]
    let _ = arg0;

    command
        .current_dir(cwd)
        .env_clear()
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file));

    for (key, value) in env_pairs {
        command.env(key, value);
    }

    let started = Instant::now();
    let mut child = ProcessGroupChild::spawn(&mut command).map_err(|error| {
        if error.kind() == io::ErrorKind::Unsupported {
            RawSpawnError::UnsupportedPlatform(error.to_string())
        } else {
            RawSpawnError::Io(error.to_string())
        }
    })?;
    let pid = child.id();

    let poll_interval = limits.poll_interval.max(Duration::from_millis(1));
    let mut stop: Option<RawStopReason> = None;
    let status = loop {
        if cancel() {
            let _ = child.terminate();
            return Err(RawSpawnError::Cancelled);
        }
        let out_meta = match fs::symlink_metadata(stdout_path) {
            Ok(meta) => meta,
            Err(err) => {
                let _ = child.terminate();
                return Err(RawSpawnError::Io(err.to_string()));
            }
        };
        let err_meta = match fs::symlink_metadata(stderr_path) {
            Ok(meta) => meta,
            Err(err) => {
                let _ = child.terminate();
                return Err(RawSpawnError::Io(err.to_string()));
            }
        };
        if out_meta.file_type().is_symlink()
            || !out_meta.is_file()
            || err_meta.file_type().is_symlink()
            || !err_meta.is_file()
        {
            let _ = child.terminate();
            return Err(RawSpawnError::Io(
                "D2 capture path is no longer a regular non-symlink file".to_owned(),
            ));
        }
        let out_len = out_meta.len();
        let err_len = err_meta.len();
        let combined = out_len.saturating_add(err_len);

        if out_len > limits.max_stdout_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_stdout_bytes,
                observed_bytes: out_len,
            });
            break child
                .terminate()
                .map_err(|e| RawSpawnError::Io(e.to_string()))?;
        }
        if err_len > limits.max_stderr_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_stderr_bytes,
                observed_bytes: err_len,
            });
            break child
                .terminate()
                .map_err(|e| RawSpawnError::Io(e.to_string()))?;
        }
        if combined > limits.max_combined_output_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_combined_output_bytes,
                observed_bytes: combined,
            });
            break child
                .terminate()
                .map_err(|e| RawSpawnError::Io(e.to_string()))?;
        }
        if limits.timeout.is_zero() {
            stop = Some(RawStopReason::Timeout);
            break child
                .terminate()
                .map_err(|e| RawSpawnError::Io(e.to_string()))?;
        }
        if let Some(status) = child
            .try_wait()
            .map_err(|e| RawSpawnError::Io(e.to_string()))?
        {
            break status;
        }
        let elapsed = started.elapsed();
        if elapsed >= limits.timeout {
            stop = Some(RawStopReason::Timeout);
            break child
                .terminate()
                .map_err(|e| RawSpawnError::Io(e.to_string()))?;
        }
        let remaining = limits.timeout.saturating_sub(elapsed);
        std::thread::sleep(poll_interval.min(remaining));
    };

    let stdout_cap = limits
        .max_stdout_bytes
        .min(limits.max_combined_output_bytes);
    let stderr_cap = limits
        .max_stderr_bytes
        .min(limits.max_combined_output_bytes);
    let (stdout, stdout_total_bytes) = read_capture_prefix(stdout_path, stdout_cap)
        .map_err(|e| RawSpawnError::Io(e.to_string()))?;
    let (stderr, stderr_total_bytes) = read_capture_prefix(stderr_path, stderr_cap)
        .map_err(|e| RawSpawnError::Io(e.to_string()))?;

    if stop.is_none() {
        let combined = stdout_total_bytes.saturating_add(stderr_total_bytes);
        if stdout_total_bytes > limits.max_stdout_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_stdout_bytes,
                observed_bytes: stdout_total_bytes,
            });
        } else if stderr_total_bytes > limits.max_stderr_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_stderr_bytes,
                observed_bytes: stderr_total_bytes,
            });
        } else if combined > limits.max_combined_output_bytes {
            stop = Some(RawStopReason::OutputLimit {
                limit_bytes: limits.max_combined_output_bytes,
                observed_bytes: combined,
            });
        }
    }

    Ok(RawSpawnOutput {
        pid,
        status,
        stop,
        stdout,
        stderr,
        stdout_total_bytes,
        stderr_total_bytes,
    })
}

// ---------------------------------------------------------------------------
// Internal filesystem, hashing, and redaction helpers
// ---------------------------------------------------------------------------

struct JobDirGuard {
    path: PathBuf,
    retain: bool,
}

impl Drop for JobDirGuard {
    fn drop(&mut self) {
        if !self.retain {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

fn remove_staging_entry(path: &Path) {
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.is_dir() && !meta.file_type().is_symlink() {
            let _ = fs::remove_dir_all(path);
        } else {
            let _ = fs::remove_file(path);
        }
    }
}

fn cleanup_staging(staging: &Option<(PathBuf, PathBuf)>) {
    if let Some((path, _)) = staging {
        remove_staging_entry(path);
    }
}

/// Build a hidden staging filename in the destination's parent directory that
/// preserves the target file extension (so tools inspecting suffixes like `.o`,
/// `.so`, `.dylib`, or `.s` behave identically) while staying safely under
/// POSIX `NAME_MAX` (255 bytes).
fn build_staging_filename(dest_name: &str, pid: u32, seq: u64) -> String {
    if dest_name.len() <= 180 {
        return format!(".fln-d2-staging.{pid}.{seq}.{dest_name}");
    }
    if let Some((_, ext)) = dest_name.rsplit_once('.')
        && !ext.is_empty()
        && ext.len() <= 16
        && ext.bytes().all(|b| b.is_ascii_alphanumeric())
    {
        return format!(".fln-d2-staging.{pid}.{seq}.{ext}");
    }
    format!(".fln-d2-staging.{pid}.{seq}.tmp")
}

fn create_private_dir(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(path)
}

fn create_private_file(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options.open(path)
}

fn create_private_job_dir(parent: &Path, tool: D2ToolKind) -> Result<PathBuf, D2CapsuleError> {
    fs::create_dir_all(parent).map_err(|e| D2CapsuleError::Io(e.to_string()))?;
    for _ in 0..64 {
        let seq = NEXT_D2_JOB.fetch_add(1, Ordering::Relaxed);
        let dir = parent.join(format!(
            ".fln-d2-{}-{}-{seq}",
            tool.label(),
            std::process::id()
        ));
        match create_private_dir(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(D2CapsuleError::Io(e.to_string())),
        }
    }
    Err(D2CapsuleError::Io(
        "could not allocate unique private D2 job directory".to_owned(),
    ))
}

fn locate_in_path(name: &str) -> Option<PathBuf> {
    let search = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&search) {
        let candidate = dir.join(name);
        if candidate.is_file() && is_executable_regular_file(&candidate).unwrap_or(false) {
            return Some(candidate);
        }
    }
    None
}

fn is_executable_regular_file(path: &Path) -> Result<bool, D2CapsuleError> {
    let meta = fs::metadata(path).map_err(|e| D2CapsuleError::Io(e.to_string()))?;
    if !meta.is_file() {
        return Ok(false);
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        Ok((meta.permissions().mode() & 0o111) != 0)
    }
    #[cfg(not(unix))]
    {
        Ok(true)
    }
}

fn hash_file_bounded(path: &Path, max_bytes: u64) -> Result<Digest, D2CapsuleError> {
    let file = File::open(path).map_err(|e| D2CapsuleError::Io(e.to_string()))?;
    let meta = file
        .metadata()
        .map_err(|e| D2CapsuleError::Io(e.to_string()))?;
    if !meta.is_file() {
        return Err(D2CapsuleError::Io(format!(
            "D2 hashed path is not a regular file: {}",
            path.display()
        )));
    }
    if meta.len() > max_bytes {
        return Err(D2CapsuleError::Io(format!(
            "D2 file '{}' exceeds {} byte bound",
            path.display(),
            max_bytes
        )));
    }
    let mut hasher = DomainHasher::new(Domain::ArtifactProduct);
    let mut reader = file.take(max_bytes.saturating_add(1));
    let mut buf = [0u8; 16 * 1024];
    let mut total = 0u64;
    loop {
        let n = reader
            .read(&mut buf)
            .map_err(|e| D2CapsuleError::Io(e.to_string()))?;
        if n == 0 {
            break;
        }
        total = total.saturating_add(n as u64);
        if total > max_bytes {
            return Err(D2CapsuleError::Io(format!(
                "D2 file '{}' grew past {} byte bound while hashing",
                path.display(),
                max_bytes
            )));
        }
        hasher.update(&buf[..n]);
    }
    Ok(hasher.finalize())
}

fn read_capture_prefix(path: &Path, max_bytes: u64) -> io::Result<(Vec<u8>, u64)> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.is_file() || meta.file_type().is_symlink() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "D2 output capture is not a regular non-symlink file",
        ));
    }
    let file = File::open(path)?;
    let total = file.metadata()?.len();
    let mut out = Vec::new();
    file.take(max_bytes).read_to_end(&mut out)?;
    Ok((out, total))
}

/// Strip userinfo (`user:pass@`), query strings, and fragments from every URL
/// embedded in `text` before writing it into provenance records or error output.
pub fn redact_url_credentials(text: &str) -> String {
    if !text.contains("://") {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(sep) = rest.find("://") {
        out.push_str(&rest[..sep + 3]);
        let after_sep = &rest[sep + 3..];
        let token_end = after_sep
            .find(|c: char| {
                c.is_whitespace()
                    || matches!(c, '\'' | '"' | '<' | '>' | '`' | '(' | ')' | '[' | ']')
            })
            .unwrap_or(after_sep.len());
        let url_tail = &after_sep[..token_end];
        let clean_tail = url_tail.split(['?', '#']).next().unwrap_or(url_tail);
        let auth_end = clean_tail.find('/').unwrap_or(clean_tail.len());
        let (authority, path) = clean_tail.split_at(auth_end);
        let authority = authority
            .rsplit_once('@')
            .map_or(authority, |(_, host)| host);
        out.push_str(authority);
        out.push_str(path);
        rest = &after_sep[token_end..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod redaction_tests {
    use super::redact_url_credentials;

    #[test]
    fn redacts_single_embedded_and_multiple_urls_without_dropping_context() {
        assert_eq!(
            redact_url_credentials("https://user:secret@github.com/org/repo.git?token=abc#frag"),
            "https://github.com/org/repo.git"
        );
        assert_eq!(
            redact_url_credentials("--url=https://user:pass@example.com/a/b"),
            "--url=https://example.com/a/b"
        );
        assert_eq!(
            redact_url_credentials(
                "fatal: repository 'https://user:secret@github.com/org/repo/' not found\n"
            ),
            "fatal: repository 'https://github.com/org/repo/' not found\n"
        );
        assert_eq!(
            redact_url_credentials("a=http://u1:p1@h1/x?k=1 b=https://u2:p2@h2/y#z"),
            "a=http://h1/x b=https://h2/y"
        );
        assert_eq!(redact_url_credentials("no url here"), "no url here");
    }
}
