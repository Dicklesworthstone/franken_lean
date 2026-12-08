//! Real-process, zero-mock integration suite for the Rule-D2 external subprocess
//! capsule (`crates/fln-lake/src/d2_capsule.rs`, bead `fln-7k0`).
//!
//! Every test exercises real host binaries (`cc`, `git`, and tiny compiled C
//! helper binaries named `cc`) through `D2SubprocessCapsule::run` without mocks
//! or shell wrappers.

#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use fln_core::mode::{
    CertificationRefusal, CertificationRequest, CompletionState, ContentRoot, DeterminismClass,
    ExternalToolProduct, ReproducibilityProfile, recompute_certified_eligibility,
};
use fln_core::outcome::Outcome;
use fln_hash::domain::{Domain, hash};
use fln_lake::d2_capsule::{
    D2AtomicOutput, D2CapsuleError, D2JobRequest, D2Limits, D2SubprocessCapsule, D2ToolKind,
    redact_url_credentials,
};

static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

struct TempScratch {
    root: PathBuf,
}

impl TempScratch {
    fn new(tag: &str) -> Self {
        let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "fln-d2-capsule-test-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root).expect("create test scratch dir");
        Self { root }
    }

    fn path(&self) -> &Path {
        &self.root
    }
}

impl Drop for TempScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Compile a real standalone C helper binary named `cc` using the capsule itself,
/// so every drill exercises a real executable bearing an allowlisted basename.
fn compile_c_helper(scratch: &Path, name: &str, c_source: &str) -> PathBuf {
    let dir = scratch.join(name);
    fs::create_dir_all(&dir).expect("create helper build dir");
    let src_path = dir.join("helper.c");
    fs::write(&src_path, c_source).expect("write helper C source");
    let bin_path = dir.join("cc");

    let mut req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        &dir,
        vec![
            OsString::from("-O1"),
            OsString::from("-o"),
            bin_path.as_os_str().to_owned(),
            src_path.as_os_str().to_owned(),
        ],
    );
    req.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(2),
        final_destination: bin_path.clone(),
    });
    req.job_parent_dir = Some(scratch.to_path_buf());
    let mut never_cancel = || false;
    let outcome = D2SubprocessCapsule::run(&req, &mut never_cancel);
    match outcome {
        Outcome::Complete(Ok(res)) => {
            assert!(
                res.success,
                "compiling C helper failed: {}",
                String::from_utf8_lossy(&res.stderr)
            );
            assert!(
                bin_path.is_file(),
                "compiled helper missing at {bin_path:?}"
            );
            bin_path
        }
        other => panic!("compiling C helper returned unexpected outcome: {other:?}"),
    }
}

#[cfg(target_os = "linux")]
fn assert_pid_dead(pid: u32) {
    let stat_path = PathBuf::from(format!("/proc/{pid}/stat"));
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        match fs::read_to_string(&stat_path) {
            Err(err) if err.kind() == io::ErrorKind::NotFound => return,
            Ok(stat)
                if stat
                    .rsplit_once(") ")
                    .is_some_and(|(_, tail)| tail.starts_with('Z')) =>
            {
                return;
            }
            Ok(_) => {}
            Err(err) => panic!("cannot inspect /proc/{pid}/stat: {err}"),
        }
        assert!(
            Instant::now() < deadline,
            "grandchild PID {pid} survived D2 process-group cancellation"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn has_staging_files(dir: &Path) -> bool {
    fs::read_dir(dir)
        .expect("read dir")
        .filter_map(Result::ok)
        .any(|entry| {
            entry
                .file_name()
                .to_string_lossy()
                .starts_with(".fln-d2-staging.")
        })
}

#[test]
fn real_c_compiler_atomic_staging_and_provenance() {
    let scratch = TempScratch::new("cc-atomic");
    let src_path = scratch.path().join("answer.c");
    let src_bytes = b"int main(void) { return 42; }\n";
    fs::write(&src_path, src_bytes).expect("write answer.c");
    let out_bin = scratch.path().join("answer");

    let mut req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![
            OsString::from("-o"),
            out_bin.as_os_str().to_owned(),
            src_path.as_os_str().to_owned(),
        ],
    );
    req.input_files = vec![src_path.clone()];
    req.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: out_bin.clone(),
    });
    req.job_parent_dir = Some(scratch.path().to_path_buf());

    let mut never_cancel = || false;
    let res = match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected clean cc compile, got {other:?}"),
    };

    assert!(res.success);
    assert_eq!(res.status_code, Some(0));
    assert_eq!(res.external_product, ExternalToolProduct::SystemCCompiler);
    assert_eq!(
        res.provenance.determinism_class,
        DeterminismClass::D4External
    );
    assert!(res.provenance.executable_path.is_absolute());
    assert!(!has_staging_files(scratch.path()));

    // Verify input and output digests match Domain::ArtifactProduct exactly.
    let expected_in = hash(Domain::ArtifactProduct, src_bytes);
    assert_eq!(res.provenance.input_digests.len(), 1);
    assert_eq!(res.provenance.input_digests[0].1, expected_in);

    let bin_bytes = fs::read(&out_bin).expect("read compiled binary");
    let expected_out = hash(Domain::ArtifactProduct, &bin_bytes);
    assert_eq!(res.provenance.output_digests.len(), 1);
    assert_eq!(res.provenance.output_digests[0].1, expected_out);

    // Execute compiled artifact to prove end-to-end validity (test-only check).
    let run_status = Command::new(&out_bin)
        .status()
        .expect("run compiled binary");
    assert_eq!(run_status.code(), Some(42));

    // Re-running an identical job with atomic staging must yield the exact same
    // provenance_root() (PID-scoped staging paths must not perturb provenance).
    let res_repeat = match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected clean repeat cc compile, got {other:?}"),
    };
    assert_eq!(
        res.provenance.provenance_root(),
        res_repeat.provenance.provenance_root(),
        "identical atomic-staged D2 compiles must share deterministic provenance_root"
    );
}

#[cfg(unix)]
#[test]
fn atomic_output_refuses_symlink_at_staging_or_destination() {
    use std::os::unix::fs::symlink;

    let scratch = TempScratch::new("atomic-symlink");
    let secret = scratch.path().join("do-not-publish.txt");
    fs::write(&secret, b"PRIVATE_DATA").expect("write secret target");

    // 1. Existing symlink at final_destination must be refused BEFORE spawn.
    let dest_link = scratch.path().join("dest_link.o");
    symlink(&secret, &dest_link).expect("create destination symlink");
    let mut req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![OsString::from("-o"), dest_link.as_os_str().to_owned()],
    );
    req.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: dest_link.clone(),
    });
    req.job_parent_dir = Some(scratch.path().to_path_buf());
    let mut never_cancel = || false;
    assert!(matches!(
        D2SubprocessCapsule::run(&req, &mut never_cancel),
        Outcome::Complete(Err(D2CapsuleError::InvalidArgument(_)))
    ));

    // 2. Malicious child that writes a SYMLINK at the staging path must be
    // refused during atomic commit, the staging symlink removed, and the
    // destination never created.
    let helper_c = r#"
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    const char *out = NULL;
    const char *target = NULL;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            out = argv[++i];
        } else if (strcmp(argv[i], "--target") == 0 && i + 1 < argc) {
            target = argv[++i];
        }
    }
    if (out && target) {
        return symlink(target, out) == 0 ? 0 : 2;
    }
    return 1;
}
"#;
    let fake_cc = compile_c_helper(scratch.path(), "symlinker", helper_c);
    let clean_dest = scratch.path().join("never_symlink.o");
    let mut req2 = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![
            OsString::from("-o"),
            clean_dest.as_os_str().to_owned(),
            OsString::from("--target"),
            secret.as_os_str().to_owned(),
        ],
    );
    req2.executable_override = Some(fake_cc);
    req2.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: clean_dest.clone(),
    });
    req2.job_parent_dir = Some(scratch.path().to_path_buf());
    let outcome = D2SubprocessCapsule::run(&req2, &mut never_cancel);
    assert!(
        matches!(outcome, Outcome::Complete(Err(D2CapsuleError::Io(_)))),
        "symlink produced at staging path MUST fail closed, got {outcome:?}"
    );
    assert!(
        fs::symlink_metadata(&clean_dest).is_err(),
        "symlink staging output must never be promoted to destination"
    );
    assert!(!has_staging_files(scratch.path()));
}

#[test]
fn real_git_execution_records_provenance_and_blocks_repo_hooks() {
    let scratch = TempScratch::new("git-lockdown");

    let mut ver_req = D2JobRequest::new(
        D2ToolKind::SystemGit,
        scratch.path(),
        vec![OsString::from("--version")],
    );
    ver_req.job_parent_dir = Some(scratch.path().to_path_buf());
    let mut never_cancel = || false;
    let ver_res = match D2SubprocessCapsule::run(&ver_req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected git --version success, got {other:?}"),
    };
    assert!(ver_res.success);
    assert!(
        String::from_utf8_lossy(&ver_res.stdout).starts_with("git version "),
        "unexpected git --version stdout: {}",
        String::from_utf8_lossy(&ver_res.stdout)
    );
    assert_eq!(ver_res.external_product, ExternalToolProduct::SystemGit);
    assert_eq!(
        ver_res.provenance.determinism_class,
        DeterminismClass::D4External
    );
    for required_key in [
        "GIT_ALLOW_PROTOCOL",
        "GIT_CONFIG_NOSYSTEM",
        "GIT_TERMINAL_PROMPT",
        "HOME",
        "LC_ALL",
        "PATH",
        "TMPDIR",
    ] {
        assert!(
            ver_res
                .provenance
                .admitted_env_keys
                .iter()
                .any(|k| k == required_key),
            "missing admitted git env key {required_key}"
        );
    }

    // Create a real git repository with an executable post-commit hook and
    // verify the capsule's `-c core.hooksPath=<private>` lockdown prevents it
    // from firing even if repo-local `.git/hooks/post-commit` is executable.
    let repo = scratch.path().join("repo");
    fs::create_dir_all(&repo).expect("create repo dir");
    let mut init_req = D2JobRequest::new(
        D2ToolKind::SystemGit,
        &repo,
        vec![OsString::from("init"), OsString::from("--quiet")],
    );
    init_req.job_parent_dir = Some(scratch.path().to_path_buf());
    assert!(matches!(
        D2SubprocessCapsule::run(&init_req, &mut never_cancel),
        Outcome::Complete(Ok(r)) if r.success
    ));

    let marker = scratch.path().join("hook-fired.marker");
    let hook_path = repo.join(".git/hooks/post-commit");
    fs::write(
        &hook_path,
        format!("#!/bin/sh\necho pwned > {}\n", marker.display()),
    )
    .expect("write post-commit hook");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&hook_path, fs::Permissions::from_mode(0o755)).expect("chmod +x hook");
    }

    let mut commit_req = D2JobRequest::new(
        D2ToolKind::SystemGit,
        &repo,
        vec![
            OsString::from("-c"),
            OsString::from("user.name=Capsule"),
            OsString::from("-c"),
            OsString::from("user.email=capsule@example.invalid"),
            OsString::from("commit"),
            OsString::from("--allow-empty"),
            OsString::from("--quiet"),
            OsString::from("-m"),
            OsString::from("hook lockdown test"),
        ],
    );
    commit_req.job_parent_dir = Some(scratch.path().to_path_buf());
    let commit_res = match D2SubprocessCapsule::run(&commit_req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected git commit success, got {other:?}"),
    };
    assert!(commit_res.success);
    assert!(
        !marker.exists(),
        "repo post-commit hook executed despite D2 capsule hooksPath lockdown!"
    );
}

#[test]
fn process_tree_cancellation_kills_grandchildren_on_timeout_and_cancel() {
    let scratch = TempScratch::new("proc-tree");
    let helper_c = r#"
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <sys/wait.h>

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    pid_t pid = fork();
    if (pid < 0) return 3;
    if (pid == 0) {
        char tmp_path[1024];
        snprintf(tmp_path, sizeof(tmp_path), "%s.tmp", argv[1]);
        FILE *f = fopen(tmp_path, "w");
        if (f) {
            fprintf(f, "%d\n", (int)getpid());
            fclose(f);
            rename(tmp_path, argv[1]);
        }
        sleep(30);
        return 0;
    }
    sleep(30);
    return 0;
}
"#;
    let fake_cc = compile_c_helper(scratch.path(), "sleeper", helper_c);

    // Subtest A: wall-clock timeout kills both leader and sleeping grandchild.
    let timeout_pid_file = scratch.path().join("grandchild-timeout.pid");
    let mut timeout_req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![timeout_pid_file.as_os_str().to_owned()],
    );
    timeout_req.executable_override = Some(fake_cc.clone());
    timeout_req.job_parent_dir = Some(scratch.path().to_path_buf());
    timeout_req.limits.timeout = Duration::from_millis(350);
    timeout_req.limits.poll_interval = Duration::from_millis(5);
    let mut never_cancel = || false;
    let outcome = D2SubprocessCapsule::run(&timeout_req, &mut never_cancel);
    assert!(
        matches!(
            outcome,
            Outcome::Complete(Err(D2CapsuleError::TimedOut {
                tool: D2ToolKind::SystemCCompiler,
                ..
            }))
        ),
        "expected TimedOut, got {outcome:?}"
    );
    let timeout_pid: u32 = fs::read_to_string(&timeout_pid_file)
        .expect("grandchild should have recorded its PID before timeout")
        .trim()
        .parse()
        .expect("numeric grandchild PID");
    #[cfg(target_os = "linux")]
    assert_pid_dead(timeout_pid);

    // Subtest B: cooperative cancel() returns Outcome::Inconclusive (FL-INV-07)
    // and kills the entire process group including the grandchild.
    let cancel_pid_file = scratch.path().join("grandchild-cancel.pid");
    let mut cancel_req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![cancel_pid_file.as_os_str().to_owned()],
    );
    cancel_req.executable_override = Some(fake_cc);
    cancel_req.job_parent_dir = Some(scratch.path().to_path_buf());
    cancel_req.limits.timeout = Duration::from_secs(30);
    cancel_req.limits.poll_interval = Duration::from_millis(5);
    let mut cancel_when_pid_ready = || cancel_pid_file.is_file();
    let cancel_outcome = D2SubprocessCapsule::run(&cancel_req, &mut cancel_when_pid_ready);
    assert!(
        matches!(cancel_outcome, Outcome::Inconclusive(_)),
        "expected Outcome::Inconclusive on cooperative cancel, got {cancel_outcome:?}"
    );
    let cancel_pid: u32 = fs::read_to_string(&cancel_pid_file)
        .expect("grandchild should have recorded its PID before cancel")
        .trim()
        .parse()
        .expect("numeric cancelled grandchild PID");
    #[cfg(target_os = "linux")]
    assert_pid_dead(cancel_pid);
}

#[test]
fn ambient_env_scrubbing_and_disallowed_env_refusal() {
    let scratch = TempScratch::new("env-scrub");
    let helper_c = r#"
#include <stdio.h>
#include <stdlib.h>

static void show(const char *k) {
    const char *v = getenv(k);
    printf("%s=%s\n", k, v ? v : "<UNSET>");
}

int main(void) {
    show("PATH");
    show("HOME");
    show("TMPDIR");
    show("LC_ALL");
    show("SOURCE_DATE_EPOCH");
    show("CARGO_MANIFEST_DIR");
    show("CARGO_PKG_NAME");
    show("LD_PRELOAD");
    return 0;
}
"#;
    let fake_cc = compile_c_helper(scratch.path(), "envprobe", helper_c);

    // 1. Disallowed extra environment keys (including sandbox-owned TMPDIR/TEMP/TMP)
    // must be refused BEFORE spawn.
    for forbidden in [
        "LD_PRELOAD",
        "AWS_SECRET_ACCESS_KEY",
        "GITHUB_TOKEN",
        "SSH_AUTH_SOCK",
        "TMPDIR",
        "TEMP",
        "TMP",
    ] {
        let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
        req.executable_override = Some(fake_cc.clone());
        req.extra_allowlisted_env
            .push((forbidden.to_owned(), OsString::from("canary-value")));
        let mut never_cancel = || false;
        let out = D2SubprocessCapsule::run(&req, &mut never_cancel);
        assert!(
            matches!(
                out,
                Outcome::Complete(Err(D2CapsuleError::DisallowedEnvironmentKey { ref key, .. }))
                    if key == forbidden
            ),
            "expected DisallowedEnvironmentKey for {forbidden}, got {out:?}"
        );
    }

    // 1b. Locale overrides passed via extra_allowlisted_env must still obey
    // `is_safe_locale_value` (no path traversal or shell metacharacters).
    for bad_locale in ["../../etc/passwd", "en_US.UTF-8;rm -rf /", "C UTF8"] {
        let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
        req.executable_override = Some(fake_cc.clone());
        req.extra_allowlisted_env
            .push(("LC_ALL".to_owned(), OsString::from(bad_locale)));
        let mut never_cancel = || false;
        let out = D2SubprocessCapsule::run(&req, &mut never_cancel);
        assert!(
            matches!(
                out,
                Outcome::Complete(Err(D2CapsuleError::InvalidArgument(_)))
            ),
            "unsafe locale '{bad_locale}' must be refused before spawn, got {out:?}"
        );
    }

    // 1c. Trailing-slash executable override (`cc/`) must NOT fall back to PATH.
    {
        let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
        req.executable_override = Some(PathBuf::from("cc/"));
        let mut never_cancel = || false;
        let out = D2SubprocessCapsule::run(&req, &mut never_cancel);
        assert!(
            matches!(
                out,
                Outcome::Complete(Err(D2CapsuleError::CapabilityDenied { .. }))
            ),
            "trailing-slash path 'cc/' must not fall back to PATH lookup, got {out:?}"
        );
    }

    // 2. Ambient parent variables (`CARGO_MANIFEST_DIR`, `CARGO_PKG_NAME`, host `HOME`)
    // must NOT leak into the child; allowlisted `SOURCE_DATE_EPOCH` MUST arrive.
    assert!(
        std::env::var_os("CARGO_MANIFEST_DIR").is_some(),
        "cargo test always provides CARGO_MANIFEST_DIR in parent env"
    );
    let host_home = std::env::var("HOME").unwrap_or_default();

    let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
    req.executable_override = Some(fake_cc);
    req.job_parent_dir = Some(scratch.path().to_path_buf());
    req.extra_allowlisted_env
        .push(("SOURCE_DATE_EPOCH".to_owned(), OsString::from("1700000000")));
    let mut never_cancel = || false;
    let res = match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected env probe success, got {other:?}"),
    };
    let text = String::from_utf8(res.stdout).expect("utf8 stdout");
    assert!(text.contains("PATH=/usr/bin:/bin\n"), "{text}");
    assert!(text.contains("LC_ALL=C\n"), "{text}");
    assert!(text.contains("SOURCE_DATE_EPOCH=1700000000\n"), "{text}");
    assert!(text.contains("CARGO_MANIFEST_DIR=<UNSET>\n"), "{text}");
    assert!(text.contains("CARGO_PKG_NAME=<UNSET>\n"), "{text}");
    assert!(text.contains("LD_PRELOAD=<UNSET>\n"), "{text}");
    if !host_home.is_empty() {
        assert!(!text.contains(&format!("HOME={host_home}\n")), "{text}");
    }
    assert!(
        res.provenance
            .admitted_env_keys
            .iter()
            .any(|k| k == "SOURCE_DATE_EPOCH")
    );
}

#[test]
fn output_bomb_is_terminated_and_bounded() {
    let scratch = TempScratch::new("output-bomb");
    let helper_c = r#"
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    char buf[4096];
    memset(buf, 'A', sizeof(buf));
    if (argc > 1 && strcmp(argv[1], "split") == 0) {
        fwrite(buf, 1, 3000, stdout);
        fflush(stdout);
        fwrite(buf, 1, 3000, stderr);
        fflush(stderr);
        return 0;
    }
    for (int i = 0; i < 512; ++i) {
        fwrite(buf, 1, sizeof(buf), stdout);
        fflush(stdout);
    }
    return 0;
}
"#;
    let fake_cc = compile_c_helper(scratch.path(), "bomb", helper_c);

    // Case A: 2 MiB stdout bomb against a 4096-byte stdout budget.
    let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
    req.executable_override = Some(fake_cc.clone());
    req.job_parent_dir = Some(scratch.path().to_path_buf());
    req.limits = D2Limits {
        max_stdout_bytes: 4096,
        max_stderr_bytes: 4096,
        max_combined_output_bytes: 8192,
        timeout: Duration::from_secs(10),
        poll_interval: Duration::from_millis(2),
        ..D2Limits::default()
    };
    let mut never_cancel = || false;
    match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Err(D2CapsuleError::OutputLimitExceeded {
            tool: D2ToolKind::SystemCCompiler,
            limit_bytes,
            observed_bytes,
            provenance,
        })) => {
            assert_eq!(limit_bytes, 4096);
            assert!(observed_bytes > 4096);
            assert!(provenance.stdout_bytes > 4096);
        }
        other => panic!("expected OutputLimitExceeded on stdout bomb, got {other:?}"),
    }

    // Case B: combined stdout (3000) + stderr (3000) > combined limit (5000).
    let mut split_req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![OsString::from("split")],
    );
    split_req.executable_override = Some(fake_cc);
    split_req.job_parent_dir = Some(scratch.path().to_path_buf());
    split_req.limits = D2Limits {
        max_stdout_bytes: 4096,
        max_stderr_bytes: 4096,
        max_combined_output_bytes: 5000,
        timeout: Duration::from_secs(10),
        poll_interval: Duration::from_millis(2),
        ..D2Limits::default()
    };
    match D2SubprocessCapsule::run(&split_req, &mut never_cancel) {
        Outcome::Complete(Err(D2CapsuleError::OutputLimitExceeded {
            limit_bytes,
            observed_bytes,
            ..
        })) => {
            assert_eq!(limit_bytes, 5000);
            assert_eq!(observed_bytes, 6000);
        }
        other => panic!("expected OutputLimitExceeded on combined budget, got {other:?}"),
    }
}

#[test]
fn executable_swap_invalidates_provenance_digest_and_root() {
    let scratch = TempScratch::new("exe-swap");
    let bin_v1 = compile_c_helper(
        scratch.path(),
        "v1",
        "#include <stdio.h>\nint main(void) { puts(\"compiler-v1-alpha\"); return 0; }\n",
    );
    let bin_v2 = compile_c_helper(
        scratch.path(),
        "v2",
        "#include <stdio.h>\nint main(void) { puts(\"compiler-v2-beta\"); return 0; }\n",
    );
    assert_ne!(
        fs::read(&bin_v1).expect("read v1"),
        fs::read(&bin_v2).expect("read v2"),
        "fixture binaries must have distinct bytes"
    );
    let slot_dir = scratch.path().join("slot");
    fs::create_dir_all(&slot_dir).expect("create slot dir");
    let slot_cc = slot_dir.join("cc");

    let mut never_cancel = || false;
    fs::copy(&bin_v1, &slot_cc).expect("install v1");
    let mut req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
    req.executable_override = Some(slot_cc.clone());
    req.job_parent_dir = Some(scratch.path().to_path_buf());
    let res1 = match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("v1 run failed: {other:?}"),
    };

    fs::copy(&bin_v2, &slot_cc).expect("swap to v2");
    let res2 = match D2SubprocessCapsule::run(&req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("v2 run failed: {other:?}"),
    };

    assert_ne!(
        res1.provenance.executable_digest,
        res2.provenance.executable_digest
    );
    assert_ne!(
        res1.provenance.provenance_root(),
        res2.provenance.provenance_root()
    );
}

#[test]
fn atomic_output_never_publishes_on_nonzero_exit_or_timeout_and_preserves_existing() {
    let scratch = TempScratch::new("atomic-fail");
    let helper_c = r#"
#include <stdio.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    const char *out = NULL;
    int hang = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            out = argv[++i];
        } else if (strcmp(argv[i], "--hang") == 0) {
            hang = 1;
        }
    }
    if (out) {
        FILE *f = fopen(out, "wb");
        if (f) {
            fwrite("PARTIAL_CORRUPT_BYTES", 1, 21, f);
            fflush(f);
            fclose(f);
        }
    }
    if (hang) {
        sleep(30);
    }
    return 1;
}
"#;
    let fake_cc = compile_c_helper(scratch.path(), "partial", helper_c);
    let mut never_cancel = || false;

    // Case A: nonzero exit -> destination absent, zero staging files left behind.
    let target_a = scratch.path().join("product_a.o");
    let mut req_a = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![OsString::from("-o"), target_a.as_os_str().to_owned()],
    );
    req_a.executable_override = Some(fake_cc.clone());
    req_a.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: target_a.clone(),
    });
    req_a.job_parent_dir = Some(scratch.path().to_path_buf());
    let res_a = match D2SubprocessCapsule::run(&req_a, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected nonzero exit result, got {other:?}"),
    };
    assert!(!res_a.success);
    assert!(!target_a.exists(), "partial output must never be published");
    assert!(!has_staging_files(scratch.path()));

    // Case B: timeout -> destination absent, zero staging files left behind.
    let target_b = scratch.path().join("product_b.o");
    let mut req_b = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![
            OsString::from("-o"),
            target_b.as_os_str().to_owned(),
            OsString::from("--hang"),
        ],
    );
    req_b.executable_override = Some(fake_cc.clone());
    req_b.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: target_b.clone(),
    });
    req_b.limits.timeout = Duration::from_millis(200);
    req_b.job_parent_dir = Some(scratch.path().to_path_buf());
    assert!(matches!(
        D2SubprocessCapsule::run(&req_b, &mut never_cancel),
        Outcome::Complete(Err(D2CapsuleError::TimedOut { .. }))
    ));
    assert!(
        !target_b.exists(),
        "timed-out output must never be published"
    );
    assert!(!has_staging_files(scratch.path()));

    // Case C: pre-existing good file stays untouched when rebuild fails.
    let target_c = scratch.path().join("product_c.o");
    fs::write(&target_c, b"PREVIOUS_GOOD_V1").expect("seed existing artifact");
    let mut req_c = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![OsString::from("-o"), target_c.as_os_str().to_owned()],
    );
    req_c.executable_override = Some(fake_cc);
    req_c.atomic_output = Some(D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(1),
        final_destination: target_c.clone(),
    });
    req_c.job_parent_dir = Some(scratch.path().to_path_buf());
    let res_c = match D2SubprocessCapsule::run(&req_c, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("expected nonzero exit result, got {other:?}"),
    };
    assert!(!res_c.success);
    assert_eq!(
        fs::read(&target_c).expect("read preserved artifact"),
        b"PREVIOUS_GOOD_V1"
    );
    assert!(!has_staging_files(scratch.path()));
}

#[test]
fn d17_certified_reproducibility_is_structurally_excluded() {
    let scratch = TempScratch::new("d17-cert");
    let mut never_cancel = || false;

    for tool in D2ToolKind::ALL {
        let mut req = D2JobRequest::new(tool, scratch.path(), vec![OsString::from("--version")]);
        req.reproducibility = ReproducibilityProfile::Certified;
        req.job_parent_dir = Some(scratch.path().to_path_buf());
        let outcome = D2SubprocessCapsule::run(&req, &mut never_cancel);
        assert!(
            matches!(
                outcome,
                Outcome::Complete(Err(D2CapsuleError::CertifiedReproducibilityForbidden {
                    tool: t,
                    product,
                })) if t == tool && product == tool.external_product()
            ),
            "Certified profile must refuse {tool:?} before spawn, got {outcome:?}"
        );
    }

    // Feed real D2 execution tags directly into `recompute_certified_eligibility`
    // and assert structural D17 refusal for both cc and git.
    let mut cc_req = D2JobRequest::new(
        D2ToolKind::SystemCCompiler,
        scratch.path(),
        vec![OsString::from("--version")],
    );
    cc_req.job_parent_dir = Some(scratch.path().to_path_buf());
    let cc_res = match D2SubprocessCapsule::run(&cc_req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("cc --version failed: {other:?}"),
    };
    let mut git_req = D2JobRequest::new(
        D2ToolKind::SystemGit,
        scratch.path(),
        vec![OsString::from("--version")],
    );
    git_req.job_parent_dir = Some(scratch.path().to_path_buf());
    let git_res = match D2SubprocessCapsule::run(&git_req, &mut never_cancel) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("git --version failed: {other:?}"),
    };

    for product in [cc_res.external_product, git_res.external_product] {
        let refusal = recompute_certified_eligibility(CertificationRequest {
            requested_profile: ReproducibilityProfile::Certified,
            completion: CompletionState::Complete,
            entries: &[],
            claimed_root: ContentRoot::new([0u8; 32]),
            recomputed_root: ContentRoot::new([0u8; 32]),
            external_products: &[product],
            operations: &[],
        });
        assert_eq!(
            refusal,
            Err(CertificationRefusal::ExternalToolProduct { tool: product })
        );
    }
}

#[test]
fn disallowed_executables_and_symlink_to_shell_spoofing_are_refused() {
    let scratch = TempScratch::new("allowlist");
    let mut never_cancel = || false;

    let forbidden_names = [
        "sh",
        "bash",
        "dash",
        "zsh",
        "curl",
        "wget",
        "tar",
        "gzip",
        "lean",
        "leanchecker",
        "cadical",
        "z3",
        "python3",
        "perl",
        "awk",
    ];
    for tool in D2ToolKind::ALL {
        for forbidden in forbidden_names {
            assert!(
                !tool.is_allowed_executable_name(forbidden),
                "{tool:?} must refuse {forbidden}"
            );
            let mut req = D2JobRequest::new(tool, scratch.path(), vec![]);
            req.executable_override = Some(PathBuf::from(forbidden));
            let outcome = D2SubprocessCapsule::run(&req, &mut never_cancel);
            assert!(
                matches!(
                    outcome,
                    Outcome::Complete(Err(D2CapsuleError::DisallowedExecutable { .. }))
                ),
                "expected DisallowedExecutable for {tool:?} -> {forbidden}, got {outcome:?}"
            );
        }
    }

    // Symlink spoofing: `/tmp/.../spoof/cc -> /bin/sh` and `.../git -> /bin/sh`.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let shell = Path::new("/bin/sh");
        if shell.exists() {
            for (tool, spoof_name) in [
                (D2ToolKind::SystemCCompiler, "cc"),
                (D2ToolKind::SystemGit, "git"),
            ] {
                let link_path = scratch.path().join(spoof_name);
                symlink(shell, &link_path).expect("create spoof symlink");
                let mut req = D2JobRequest::new(
                    tool,
                    scratch.path(),
                    vec![OsString::from("-c"), OsString::from("echo pwned")],
                );
                req.executable_override = Some(link_path);
                let outcome = D2SubprocessCapsule::run(&req, &mut never_cancel);
                assert!(
                    matches!(
                        outcome,
                        Outcome::Complete(Err(D2CapsuleError::DisallowedExecutable { .. }))
                    ),
                    "symlink {spoof_name} -> /bin/sh MUST be refused before spawn, got {outcome:?}"
                );
            }
        }
    }
}

#[test]
fn absent_tool_capability_denied_names_exact_native_alternative() {
    let scratch = TempScratch::new("absent-tool");
    let mut never_cancel = || false;

    let missing_cc = scratch.path().join("nonexistent-bin/cc");
    let mut cc_req = D2JobRequest::new(D2ToolKind::SystemCCompiler, scratch.path(), vec![]);
    cc_req.executable_override = Some(missing_cc);
    match D2SubprocessCapsule::run(&cc_req, &mut never_cancel) {
        Outcome::Complete(Err(err @ D2CapsuleError::CapabilityDenied { .. })) => {
            let msg = err.to_string();
            assert!(msg.contains("is unavailable"), "{msg}");
            assert!(msg.contains("Iron"), "cc refusal must name Iron: {msg}");
        }
        other => panic!("expected CapabilityDenied for missing cc, got {other:?}"),
    }

    let missing_git = scratch.path().join("nonexistent-bin/git");
    let mut git_req = D2JobRequest::new(D2ToolKind::SystemGit, scratch.path(), vec![]);
    git_req.executable_override = Some(missing_git);
    match D2SubprocessCapsule::run(&git_req, &mut never_cancel) {
        Outcome::Complete(Err(err @ D2CapsuleError::CapabilityDenied { .. })) => {
            let msg = err.to_string();
            assert!(msg.contains("is unavailable"), "{msg}");
            assert!(msg.contains("atp"), "git refusal must name atp: {msg}");
        }
        other => panic!("expected CapabilityDenied for missing git, got {other:?}"),
    }
}

#[test]
fn url_redaction_and_production_spawn_site_confinement() {
    assert_eq!(
        redact_url_credentials("https://alice:s3cr3t@example.com/repo.git?token=abc#frag"),
        "https://example.com/repo.git"
    );
    assert_eq!(
        redact_url_credentials("plain-flag-without-url"),
        "plain-flag-without-url"
    );

    let lake_src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut spawn_files = Vec::new();
    for entry in fs::read_dir(&lake_src).expect("read fln-lake/src") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let content = fs::read_to_string(&path).expect("read src file");
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("utf8 filename")
            .to_owned();
        if content.contains("Command::new") || content.contains("ProcessGroupChild::spawn") {
            spawn_files.push(name);
        }
    }
    assert_eq!(
        spawn_files,
        vec!["d2_capsule.rs".to_owned()],
        "fln-lake must route every external tool spawn exclusively through d2_capsule.rs"
    );

    // Also verify `crates/fln-cli/src/lib.rs` no longer spawns `cc` directly.
    let cli_lib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../fln-cli/src/lib.rs");
    let cli_src = fs::read_to_string(&cli_lib).expect("read fln-cli/src/lib.rs");
    assert!(
        !cli_src.contains("Command::new"),
        "crates/fln-cli/src/lib.rs must route leanc through D2SubprocessCapsule, not raw Command::new"
    );
}
