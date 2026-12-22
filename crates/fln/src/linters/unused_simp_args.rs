//! `linter.unusedSimpArgs` (vendored `src/Lean/Linter/UnusedSimpArgs.lean`
//! and `src/Lean/Meta/Hint.lean`).
//!
//! Renders unused-argument warnings and `[apply]` suggestions (`diffGranularity := .none`
//! in Lean v4.36.0) for explicit `simp [...]` / `simp_all [...]` call sites recorded by
//! elaboration.
use crate::linters::Lint;
use crate::unused_variables::linter_value;
use fln_core::options::KVMap;
use fln_elab::source::scope::simp::lint::SimpCallLint;

/// Format one simp argument as Lean's `PrettyPrinter` renders `argStx`.
fn pretty_arg(raw: &str, is_inv: bool) -> String {
    let trimmed = raw.trim();
    if is_inv {
        let rest = trimmed
            .strip_prefix('←')
            .or_else(|| trimmed.strip_prefix("<-"))
            .unwrap_or(trimmed)
            .trim_start();
        format!("← {rest}")
    } else if let Some(rest) = trimmed.strip_prefix('-') {
        format!("-{}", rest.trim_start())
    } else {
        trimmed.to_owned()
    }
}

/// Emit `linter.unusedSimpArgs` warnings for one command's collected [`SimpCallLint`]s.
/// `normalized_command` is the command slice with CRLF already normalized to LF so byte
/// offsets match `SourceInfo::Original` positions.
pub(crate) fn unused_simp_args(
    normalized_command: &str,
    calls: &[SimpCallLint],
    options: &KVMap,
) -> Vec<Lint> {
    if !linter_value(options, &["linter", "unusedSimpArgs"]) {
        return Vec::new();
    }
    let mut warnings = Vec::new();
    for call in calls {
        if call.poisoned || call.args.is_empty() {
            continue;
        }
        if !call.args.iter().any(|arg| !arg.used) {
            continue;
        }
        if call.tactic_start > call.params_start
            || call.params_start >= call.params_end
            || call.params_end > call.tactic_end
            || call.tactic_end > normalized_command.len()
        {
            continue;
        }
        let Some(tactic_slice) = normalized_command.get(call.tactic_start..call.tactic_end) else {
            continue;
        };
        let Some(params_slice) = normalized_command.get(call.params_start..call.params_end) else {
            continue;
        };
        let expected_kw = if call.is_simp_all { "simp_all" } else { "simp" };
        if !tactic_slice.starts_with(expected_kw)
            || !params_slice.starts_with('[')
            || !params_slice.ends_with(']')
            || tactic_slice.contains('\n')
            || tactic_slice.contains('\r')
            || tactic_slice.contains("--")
            || tactic_slice.contains("/-")
        {
            continue;
        }
        let Some(prefix_raw) = normalized_command.get(call.tactic_start..call.params_start) else {
            continue;
        };
        let Some(suffix_raw) = normalized_command.get(call.params_end..call.tactic_end) else {
            continue;
        };
        let prefix_pp: String = prefix_raw.split_whitespace().collect::<Vec<_>>().join(" ");
        let suffix_pp: String = suffix_raw.split_whitespace().collect::<Vec<_>>().join(" ");

        let mut arg_pretty = Vec::with_capacity(call.args.len());
        let mut spans_valid = true;
        for arg in &call.args {
            if arg.start <= call.params_start || arg.end >= call.params_end || arg.start > arg.end {
                spans_valid = false;
                break;
            }
            let Some(raw) = normalized_command.get(arg.start..arg.end) else {
                spans_valid = false;
                break;
            };
            arg_pretty.push(pretty_arg(raw, arg.is_inv));
        }
        if !spans_valid {
            continue;
        }

        for (index, arg) in call.args.iter().enumerate() {
            if arg.used {
                continue;
            }
            let remaining: Vec<&str> = arg_pretty
                .iter()
                .enumerate()
                .filter_map(|(j, text)| (j != index).then_some(text.as_str()))
                .collect();
            let new_text = if remaining.is_empty() {
                if suffix_pp.is_empty() {
                    prefix_pp.clone()
                } else {
                    format!("{prefix_pp} {suffix_pp}")
                }
            } else {
                let joined = remaining.join(", ");
                if suffix_pp.is_empty() {
                    format!("{prefix_pp} [{joined}]")
                } else {
                    format!("{prefix_pp} [{joined}] {suffix_pp}")
                }
            };
            let mut message = format!(
                "This simp argument is unused:\n  {}\n\nHint: Omit it from the simp argument list.\n  [apply] {new_text}",
                arg_pretty[index]
            );
            if arg.is_inv {
                message.push_str(
                    "\n\nNote: Simp arguments with `←` have the additional effect of removing the \
                     other direction from the simp set, even if the simp argument itself is \
                     unused. If the hint above does not work, try replacing `←` with `-` to only \
                     get that effect and silence this warning.",
                );
            }
            message.push_str(
                "\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`",
            );
            warnings.push(Lint {
                at: arg.start,
                message,
            });
        }
    }
    warnings
}

#[cfg(test)]
mod tests {
    use crate::linters::hint::diff_text;

    #[test]
    fn matches_pin_diffs_across_all_probed_shapes() {
        // 12559.lean
        assert_eq!(
            diff_text("simp [False]", "simp"),
            "simp \u{0335}[\u{0335}F\u{0335}a\u{0335}l\u{0335}s\u{0335}e\u{0335}]\u{0335}"
        );
        // 968.lean
        assert_eq!(
            diff_text(
                "simp only [and_comm, and_left_comm, and_assoc]",
                "simp only [and_comm, and_left_comm]"
            ),
            "simp only [and_comm, and_left_comm,\u{0335} \u{0335}a\u{0335}n\u{0335}d\u{0335}_\u{0335}a\u{0335}s\u{0335}s\u{0335}o\u{0335}c\u{0335}]"
        );
        // simpRwBug.lean
        assert_eq!(
            diff_text("simp [Nat.add_assoc, ih]", "simp [Nat.add_assoc]"),
            "simp [Nat.add_assoc,\u{0335} \u{0335}i\u{0335}h\u{0335}]"
        );
        // Probe t1: ASCII <- arrow omitted
        assert_eq!(
            diff_text("simp [<- Nat.add_comm, h]", "simp [h]"),
            "simp [<\u{0335}-\u{0335} \u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}h]"
        );
        // Probe t2: simp only [x] at h -> simp only at h
        assert_eq!(
            diff_text("simp only [Nat.add_comm] at h", "simp only at h"),
            "simp only [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335}]\u{0335} \u{0335}at h"
        );
        // Probe t3: remaining arg <- h pretty-prints as ← h
        assert_eq!(
            diff_text("simp [Nat.add_comm, <- h]", "simp [← h]"),
            "simp [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}<\u{0335}-\u{0335}[\u{0332}←\u{0332} h]"
        );
        // Probe t4: shared prefix Nat.add_ and suffix zero
        assert_eq!(
            diff_text(
                "simp [-Nat.add_zero, Nat.add_comm, Nat.add_zero]",
                "simp [-Nat.add_zero, Nat.add_zero]"
            ),
            "simp [-Nat.add_zero, Nat.add_c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}zero]"
        );
        // Probe t5: at h |-
        assert_eq!(
            diff_text("simp [Nat.add_comm] at h |-", "simp at h |-"),
            "simp [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335}]\u{0335} \u{0335}at h |-"
        );
    }
}
