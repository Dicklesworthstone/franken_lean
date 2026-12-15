//! Comprehensive E2E and mutation-kill suite for `fln-tui` (Bet B6 Terminal
//! InfoView & Tribunal Dashboards, §16.4).
//!
//! Kills all 6 named mutants from bead `franken_lean-terminal-infoview-client-9q6`:
//! 1. Skipped generation/document-version/epoch recheck;
//! 2. Dropped diagnostic (diagnostics preserved in deterministic order + overflow count);
//! 3. Reordered hypotheses (declaration order strictly preserved + `✝` inaccessible marker);
//! 4. Unbounded widget rendering (OQ-7 unsupported/graded widgets strictly clipped);
//! 5. ANSI leakage into robot output (`fln.goals.tui/1` NDJSON & `NoColor`/`AssistivePlainText`);
//! 6. Provisional-to-verified promotion (provisional OR missing receipt NEVER becomes Verified).
//!
//! Also tests diff-based flicker-free redraw (`is_noop` on identical frames),
//! Unicode wide-char clipping, narrow terminal degradation, disconnect/reconnect
//! snapshot release tracking, build progress & Tribunal dashboards, and `{1,8,32}`-thread determinism.

#![forbid(unsafe_code)]

use std::thread;

use fln_core::expr::Expr;
use fln_core::name::Name;
use fln_tui::{
    BuildPhase, BuildProgressPanel, ConformanceRow, DiagnosticSeverity, DisplayGrade, FrameDiffer,
    GoalView, GoalsPanel, HypothesisView, InfoViewSessionState, ModuleProgress, PanelBudget,
    RenderMode, SnapshotBinding, TerminalSize, TribunalPanel, TuiDiagnostic, TuiError, TuiLimits,
    WidgetGrade, WidgetProjection, contains_ansi_escape, render_build_progress, render_goals_panel,
    render_goals_robot_ndjson, render_tribunal_panel, str_display_width, truncate_display_width,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn sample_binding(pub_gen: u64, ver: u64, snap: u64, receipt: Option<[u8; 32]>) -> SnapshotBinding {
    SnapshotBinding {
        session_id: "lantern-sess-1".to_owned(),
        document_uri: "file:///workspace/Main.lean".to_owned(),
        document_version: ver,
        publication_generation: pub_gen,
        request_id: pub_gen * 10,
        snapshot_id: snap,
        epoch: 432,
        logical_root: [0x55; 32],
        receipt_digest: receipt,
    }
}

fn sample_panel(provisional: bool) -> GoalsPanel {
    GoalsPanel {
        cursor_name: Some(n(&["Mathlib", "Nat", "add_comm"])),
        goals: vec![GoalView {
            index: 0,
            tag: Some("succ".to_owned()),
            target_text: "a + (b + 1) = (b + 1) + a".to_owned(),
            target: Expr::const_(n(&["Eq"]), Vec::new()),
            hypotheses: vec![
                HypothesisView {
                    name: n(&["a"]),
                    ty_text: "Nat".to_owned(),
                    value_text: None,
                    inaccessible: false,
                },
                HypothesisView {
                    name: n(&["b"]),
                    ty_text: "Nat".to_owned(),
                    value_text: Some("n + 1".to_owned()),
                    inaccessible: false,
                },
                HypothesisView {
                    name: n(&["ih"]),
                    ty_text: "a + b = b + a".to_owned(),
                    value_text: None,
                    inaccessible: true,
                },
            ],
        }],
        provisional,
        remaining: 0,
    }
}

#[test]
fn disconnect_drops_the_entire_snapshot_and_is_idempotent() {
    let mut session = InfoViewSessionState::new(432);
    session
        .apply_update(
            sample_binding(1, 1, 43, Some([1; 32])),
            sample_panel(false),
            vec![TuiDiagnostic {
                severity: DiagnosticSeverity::Error,
                line: 1,
                column: 3,
                message: "old error".into(),
            }],
            vec![WidgetProjection {
                widget_id: "old".into(),
                widget_kind: "text".into(),
                grade: WidgetGrade::NativeText,
                lines: vec!["old text".into()],
            }],
        )
        .unwrap();
    assert!(session.cursor_name().is_some());
    session.mark_disconnected();
    session.mark_disconnected();
    assert_eq!(session.released_snapshots(), &[43]);
    assert!(session.active_binding().is_none());
    assert!(session.active_panel().is_none());
    assert!(session.cursor_name().is_none());
    assert!(session.active_diagnostics().is_empty());
    assert!(session.active_widgets().is_empty());
}

#[test]
fn hidden_obligations_are_counted_even_when_no_goal_is_visible() {
    let binding = sample_binding(1, 1, 1, None);
    let mut panel = sample_panel(true);
    panel.goals.clear();
    panel.remaining = 2;
    let limits = TuiLimits::default();
    let frame = render_goals_panel(
        &panel,
        &binding,
        &[],
        &[],
        TerminalSize { cols: 90, rows: 20 },
        PanelBudget::default(),
        limits,
        RenderMode::NoColor,
    );
    assert!(frame.truncated);
    let text = frame.lines.join("\n");
    assert!(text.contains("+2 more goal(s)"), "{text}");
    assert!(!text.contains("No goals"), "{text}");
    let robot = render_goals_robot_ndjson(&panel, &binding, &[], &[], limits);
    assert!(robot.contains(r#""remaining_goals":2"#), "{robot}");
    assert!(robot.contains(r#""truncated":{"goals":true"#), "{robot}");
}

#[test]
fn projection_limits_report_omissions_without_terminal_overflow() {
    let binding = sample_binding(1, 1, 1, None);
    let mut panel = sample_panel(true);
    panel.remaining = 2;
    panel.goals.push(panel.goals[0].clone());
    panel.goals[1].index = 1;
    let limits = TuiLimits {
        max_goals: 1,
        max_hypotheses_per_goal: 2,
        ..TuiLimits::default()
    };
    let frame = render_goals_panel(
        &panel,
        &binding,
        &[],
        &[],
        TerminalSize {
            cols: 100,
            rows: 30,
        },
        PanelBudget::default(),
        limits,
        RenderMode::NoColor,
    );
    assert!(frame.truncated);
    let text = frame.lines.join("\n");
    assert!(text.contains("+3 more goal(s)"), "{text}");
    assert!(text.contains("+1 more hypothesis(es)"), "{text}");
    let robot = render_goals_robot_ndjson(&panel, &binding, &[], &[], limits);
    assert!(robot.contains(r#""remaining_goals":3"#), "{robot}");
    assert!(robot.contains(r#""clipped_hypotheses":1"#), "{robot}");
}

#[test]
fn invisible_scalars_still_spend_the_character_budget() {
    let binding = sample_binding(1, 1, 1, None);
    let mut panel = sample_panel(true);
    panel.goals[0].target_text = format!("x{}", "\u{301}".repeat(200));
    let frame = render_goals_panel(
        &panel,
        &binding,
        &[],
        &[],
        TerminalSize {
            cols: 100,
            rows: 30,
        },
        PanelBudget::default(),
        TuiLimits {
            max_line_chars: 80,
            ..TuiLimits::default()
        },
        RenderMode::NoColor,
    );
    assert!(frame.truncated);
    assert!(frame.lines.iter().all(|line| line.chars().count() <= 80));
    assert!(frame.lines.last().unwrap().ends_with("..."));
}

#[test]
fn session_guards_anti_promotion_reconnect_and_snapshot_release() {
    let mut sess = InfoViewSessionState::new(432);

    // 1. Provisional panel WITH a receipt STILL grades as Provisional (anti-promotion law!).
    let grade_prov_1 = sess
        .apply_update(
            sample_binding(1, 1, 100, Some([0xAA; 32])),
            sample_panel(true),
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
    assert_eq!(grade_prov_1, DisplayGrade::Provisional);

    // 2. Non-provisional panel WITHOUT a receipt STILL grades as Provisional!
    let grade_prov_2 = sess
        .apply_update(
            sample_binding(2, 1, 101, None),
            sample_panel(false),
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
    assert_eq!(grade_prov_2, DisplayGrade::Provisional);
    // Previous snapshot 100 was released automatically!
    assert_eq!(sess.released_snapshots(), &[100]);

    // 3. Non-provisional panel WITH a receipt earns Verified!
    let grade_ver = sess
        .apply_update(
            sample_binding(3, 2, 102, Some([0xBB; 32])),
            sample_panel(false),
            vec![
                TuiDiagnostic {
                    severity: DiagnosticSeverity::Warning,
                    line: 12,
                    column: 4,
                    message: "unused variable `x`".to_owned(),
                },
                TuiDiagnostic {
                    severity: DiagnosticSeverity::Error,
                    line: 8,
                    column: 2,
                    message: "type mismatch".to_owned(),
                },
            ],
            Vec::new(),
        )
        .unwrap();
    assert_eq!(grade_ver, DisplayGrade::Verified);
    assert_eq!(sess.released_snapshots(), &[100, 101]);
    // Diagnostics sorted deterministically: Error before Warning.
    assert_eq!(
        sess.active_diagnostics()[0].severity,
        DiagnosticSeverity::Error
    );

    // 4. Mutant kills: stale generation, stale document version, and epoch mismatch ALL refused!
    assert_eq!(
        sess.apply_update(
            sample_binding(2, 2, 103, Some([0xCC; 32])),
            sample_panel(false),
            Vec::new(),
            Vec::new(),
        )
        .unwrap_err(),
        TuiError::StaleGeneration {
            current_generation: 3,
            received_generation: 2,
        }
    );
    assert_eq!(
        sess.apply_update(
            sample_binding(4, 1, 104, Some([0xCC; 32])),
            sample_panel(false),
            Vec::new(),
            Vec::new(),
        )
        .unwrap_err(),
        TuiError::StaleDocumentVersion {
            current_version: 2,
            received_version: 1,
        }
    );
    let mut wrong_epoch = sample_binding(4, 2, 105, Some([0xCC; 32]));
    wrong_epoch.epoch = 999;
    assert_eq!(
        sess.apply_update(wrong_epoch, sample_panel(false), Vec::new(), Vec::new())
            .unwrap_err(),
        TuiError::EpochMismatch {
            expected: 432,
            actual: 999,
        }
    );

    // 5. Disconnect releases active snapshot 102, drops Verified -> Provisional, and blocks updates.
    sess.mark_disconnected();
    assert!(!sess.is_connected());
    assert_eq!(sess.active_grade(), DisplayGrade::Provisional);
    assert_eq!(sess.released_snapshots(), &[100, 101, 102]);
    assert_eq!(
        sess.apply_update(
            sample_binding(5, 3, 106, Some([0xDD; 32])),
            sample_panel(false),
            Vec::new(),
            Vec::new(),
        )
        .unwrap_err(),
        TuiError::SessionDisconnected
    );

    // 6. Reconnect after daemon restart allows fresh generation 1 cleanly, rejects zombie
    //    replies from the old session_id, and releases active snapshot on direct reconnect/exit!
    sess.reconnect("lantern-sess-2", 433);
    let mut zombie = sample_binding(1, 1, 199, Some([0xEE; 32]));
    zombie.session_id = "lantern-sess-1".to_owned();
    zombie.epoch = 433;
    assert_eq!(
        sess.apply_update(zombie, sample_panel(false), Vec::new(), Vec::new())
            .unwrap_err(),
        TuiError::SessionMismatch {
            expected: "lantern-sess-2".to_owned(),
            actual: "lantern-sess-1".to_owned(),
        }
    );

    let mut b_new = sample_binding(1, 1, 200, Some([0xEE; 32]));
    b_new.session_id = "lantern-sess-2".to_owned();
    b_new.epoch = 433;
    assert_eq!(
        sess.apply_update(b_new, sample_panel(false), Vec::new(), Vec::new())
            .unwrap(),
        DisplayGrade::Verified
    );
    // Direct reconnect without prior mark_disconnected releases snapshot 200 automatically!
    sess.reconnect("lantern-sess-3", 433);
    assert!(sess.active_panel().is_none());
    assert_eq!(sess.released_snapshots(), &[100, 101, 102, 200]);

    let mut b_3 = sample_binding(1, 1, 300, Some([0xFF; 32]));
    b_3.session_id = "lantern-sess-3".to_owned();
    b_3.epoch = 433;
    sess.apply_update(b_3, sample_panel(false), Vec::new(), Vec::new())
        .unwrap();
    assert_eq!(sess.release_active_snapshot(), Some(300));
    assert_eq!(sess.released_snapshots(), &[100, 101, 102, 200, 300]);
}

#[test]
fn bounded_rendering_ansi_sanitization_oq7_widgets_diff_redraw_and_thread_determinism() {
    // Plant hostile ANSI escape sequences inside goal text, diagnostic message, and widget lines!
    let mut panel = sample_panel(false);
    panel.goals[0].target_text = "\x1b[31mEVIL_ANSI\x1b[0m a + b = b + a".to_owned();

    let binding = sample_binding(7, 3, 500, Some([0xAB; 32]));
    let diags = vec![TuiDiagnostic {
        severity: DiagnosticSeverity::Error,
        line: 5,
        column: 1,
        message: "bad \x1b]0;pwned\x07 term".to_owned(),
    }];
    let widgets = vec![WidgetProjection {
        widget_id: "w1".to_owned(),
        widget_kind: "ProofWidgets.HtmlDisplay".to_owned(),
        grade: WidgetGrade::Unsupported {
            reason: "JS host disabled in SSH terminal".to_owned(),
        },
        lines: (0..25).map(|i| format!("widget line {i}")).collect(),
    }];

    let limits = TuiLimits {
        max_widget_lines: 3,
        ..TuiLimits::default()
    };
    let size = TerminalSize { cols: 80, rows: 30 };
    let budget = PanelBudget::default();

    // 1. NoColor and AssistivePlainText emit ZERO ANSI escapes, preserve exact hypothesis order
    //    (`a`, `b`, `ih✝`), preserve diagnostics, and clip unbounded widget to 3 lines + footer!
    let no_color = render_goals_panel(
        &panel,
        &binding,
        &diags,
        &widgets,
        size,
        budget,
        limits,
        RenderMode::NoColor,
    );
    assert!(no_color.lines.iter().all(|l| !contains_ansi_escape(l)));
    let joined = no_color.lines.join("\n");
    assert!(joined.contains("[VERIFIED]"));
    assert!(joined.contains("EVIL_ANSI a + b = b + a"));
    assert!(joined.contains("Diagnostics (1):"));
    assert!(joined.contains("unsupported-fallback"));
    assert!(joined.contains("+22 widget line(s) clipped"));
    // Exact hypothesis order kill test: `a : Nat` precedes `b : Nat` precedes `ih✝ : ...`.
    let pos_a = joined.find("  a : Nat").unwrap();
    let pos_b = joined.find("  b : Nat := n + 1").unwrap();
    let pos_ih = joined.find("  ih✝ : a + b = b + a").unwrap();
    assert!(pos_a < pos_b && pos_b < pos_ih);

    // AssistivePlainText uses ASCII `|-` and zero ANSI.
    let assistive = render_goals_panel(
        &panel,
        &binding,
        &diags,
        &widgets,
        size,
        budget,
        limits,
        RenderMode::AssistivePlainText,
    );
    assert!(assistive.lines.iter().all(|l| !contains_ansi_escape(l)));
    assert!(assistive.lines.iter().any(|l| l.contains("|-")));

    // 2. Ultra-narrow / tiny terminal degrades cleanly without panicking and respects exact line ceiling!
    let tiny = render_goals_panel(
        &panel,
        &binding,
        &diags,
        &widgets,
        TerminalSize { cols: 18, rows: 4 },
        budget,
        limits,
        RenderMode::NoColor,
    );
    assert!(tiny.truncated);
    assert_eq!(tiny.lines.len(), 4);
    assert!(tiny.lines.iter().all(|l| str_display_width(l) <= 18));

    // Unicode wide-character clipping never splits UTF-8 or exceeds display cell budget.
    let (clipped_wide, was_clipped) = truncate_display_width("数学定理证明αβγ", 10);
    assert!(was_clipped);
    assert!(str_display_width(&clipped_wide) <= 10);

    // 3. Flicker-free FrameDiffer: identical frame produces `is_noop == true` with 0 patches!
    let mut differ = FrameDiffer::new();
    let d1 = differ.diff_and_commit(&no_color);
    assert!(!d1.is_noop);
    assert_eq!(d1.patches.len(), no_color.lines.len());
    let d2 = differ.diff_and_commit(&no_color);
    assert!(d2.is_noop);
    assert!(d2.patches.is_empty());
    assert!(d2.cleared_rows.is_empty());

    // Mutating one line yields a minimal 1-row patch!
    let mut changed = no_color.clone();
    changed.lines[0].push_str(" *");
    let d3 = differ.diff_and_commit(&changed);
    assert!(!d3.is_noop);
    assert_eq!(d3.patches.len(), 1);
    assert_eq!(d3.patches[0].row, 0);

    // 4. Robot NDJSON: single line, ZERO ANSI escapes even with hostile input, carries full identity!
    //    Also verify 8-bit C1 CSI (`\u{009B}31m`) is fully stripped cleanly.
    assert_eq!(
        fln_tui::sanitize_terminal_text("ok \u{009B}31mclean"),
        "ok clean"
    );
    let robot = render_goals_robot_ndjson(&panel, &binding, &diags, &widgets, limits);
    assert!(!contains_ansi_escape(&robot));
    assert!(!robot.contains('\n'));
    assert!(robot.contains("\"schema\":\"fln.goals.tui/1\""));
    assert!(robot.contains("\"publication_generation\":7"));
    assert!(robot.contains("\"snapshot_id\":500"));
    assert!(robot.contains("\"grade\":\"verified\""));
    assert!(robot.contains("\"grade\":\"unsupported-fallback\""));
    assert!(robot.contains("\"clipped_lines\":22"));
    assert!(
        robot.contains("\"truncated\":{\"goals\":false,\"diagnostics\":false,\"widgets\":false}")
    );
    assert!(!robot.contains("pwned"));

    // 5. Build progress & Tribunal dashboard panels render cleanly within budgets (NaN-safe!).
    let build_frame = render_build_progress(
        &BuildProgressPanel {
            modules: vec![
                ModuleProgress {
                    name: n(&["Init", "Core"]),
                    phase: BuildPhase::Check,
                    fraction: 0.75,
                    declarations_done: 75,
                    declarations_total: Some(100),
                },
                ModuleProgress {
                    name: n(&["Bad", "NaN"]),
                    phase: BuildPhase::Elaborate,
                    fraction: f64::NAN,
                    declarations_done: 0,
                    declarations_total: None,
                },
            ],
            elapsed_ms: 1234,
            in_progress: true,
        },
        size,
        budget,
        RenderMode::NoColor,
    );
    assert!(build_frame.lines.iter().all(|l| !contains_ansi_escape(l)));
    assert!(build_frame.lines.iter().any(|l| l.contains("75%")));

    let trib_frame = render_tribunal_panel(
        &TribunalPanel {
            rows: vec![ConformanceRow {
                surface: "kernel".to_owned(),
                evidence_level: 3,
                release_level: 2,
                passing: 420,
                failing: 0,
                pending: 5,
            }],
            census_timestamp: 1_765_000_000,
            has_drift: true,
        },
        size,
        budget,
        RenderMode::NoColor,
    );
    assert!(trib_frame.lines[0].contains("DRIFT ALERT"));

    // 6. FL-INV-01 bit-identical rendering & robot NDJSON across {1, 8, 32} concurrent threads!
    for threads in [1usize, 8, 32] {
        let outputs: Vec<(Vec<String>, String)> = thread::scope(|scope| {
            (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let f = render_goals_panel(
                            &panel,
                            &binding,
                            &diags,
                            &widgets,
                            size,
                            budget,
                            limits,
                            RenderMode::NoColor,
                        );
                        let r =
                            render_goals_robot_ndjson(&panel, &binding, &diags, &widgets, limits);
                        (f.lines, r)
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for (lines, r) in outputs {
            assert_eq!(lines, no_color.lines);
            assert_eq!(r, robot);
        }
    }
}
