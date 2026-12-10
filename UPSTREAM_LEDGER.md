# Upstream contributions ledger

This is the W1 governance record for foundation work. It is not an approval to
change `SUITE.lock`: that lock remains authoritative until an isolated candidate
has passed the complete closure, contract/census, Tribunal, migration, rollback,
and unchanged-root joins.

Rows use `upstream-ledger/1`. `state` may only be one of `proposed`,
`investigated`, `upstream-requested`, `accepted-upstream`, `released`,
`pinned-in-SUITE.lock`, `acceptance-evidenced`, `load-bearing`, `rejected`, or
`superseded`. A request, merge, release, or prose rationale alone never promotes
a consumer. Waivers only defer or block a candidate; they never authorize a D1,
D3, D8, unknown-dependency, incomplete-evidence, or load-bearing violation.

```text
schema upstream-ledger/1
entry id=asupersync-ordered-merge|state=investigated|owner=W1|repository=asupersync|link=local-audit:SUITE.lock|rationale=Need deterministic ordered merge for speculative elaboration only if reviewed primitives are insufficient.|gate=Tribunal candidate acceptance|consumer=fln-elab|fallback=keep merge logic in fln-elab until an accepted upstream primitive exists.|revisit=Re-evaluate after the quorum and pipeline primitive audit.
entry id=franken-networkx-incremental-dominators|state=investigated|owner=W1|repository=franken_networkx|link=local-audit:SUITE.lock|rationale=Need incremental dominator maintenance for live declaration-DAG invalidation cones.|gate=Tribunal candidate acceptance|consumer=fln-ledger|fallback=Use the current conservative invalidation walk until upstream acceptance.|revisit=Re-evaluate when live-edit invalidation profiling identifies the dominator boundary.
entry id=frankensearch-transaction-commit-hooks|state=investigated|owner=W1|repository=frankensearch|link=local-audit:SUITE.lock|rationale=Need index commits aligned with Ledger transaction publication.|gate=Tribunal candidate acceptance|consumer=fln-ledger|fallback=Hold index publication behind the Ledger transaction boundary locally.|revisit=Re-evaluate when Bloodhound publishes its first transactional index consumer.
entry id=franken-markdown-lean-lexer-profile|state=investigated|owner=W1|repository=franken_markdown|link=local-audit:SUITE.lock|rationale=Need a shared Lean lexer profile for Folio highlighting.|gate=Tribunal candidate acceptance|consumer=fln-parse|fallback=Keep the lexer profile in FrankenLean until upstream acceptance.|revisit=Re-evaluate when Folio accepts a native syntax-profile extension.
entry id=frankensqlite-cas-blob-access|state=investigated|owner=W1|repository=frankensqlite|link=local-audit:SUITE.lock|rationale=Need CAS blob access patterns proven by Ledger storage workloads.|gate=Tribunal candidate acceptance|consumer=fln-ledger|fallback=Use the existing pinned blob interface without assuming a new access pattern.|revisit=Re-evaluate after the Ledger CAS workload establishes the needed access pattern.
entry id=asupersync-0.7.0-dedicated-pin|state=pinned-in-SUITE.lock|owner=W1|repository=asupersync|link=local-audit:SUITE.lock|rationale=Pin asupersync 6a434c402d1a80bb82be7df58cef6b1cd0bde8f3 (0.7.0) in a dedicated checkout (franken_lean-suite/asupersync) so the shared developer checkout, which advances about 30 commits a day, no longer changes what FrankenLean compiles or reddens FLN-STRUCT-020. At this pin slim-runtime-profile plus full-runtime alone fails asupersync's own deny(dead_code) (src/atp/daemon_control.rs config_path; src/service/discover/async_health.rs with_authority), so fln-cli also requests process and service-protocols.|gate=structure-guard closure audit and fln-cli asupersync lab/cancellation suites|consumer=fln-cli|fallback=Re-pin by SUITE.lock edit plus scripts/ci/checkout_asupersync.sh; an unprovisioned checkout fails the build loudly rather than compiling a different tree.|revisit=Report the reduced-profile dead_code defect upstream; drop the extra features when asupersync gates the two helpers on their callers' features; run the fln-h25 isolated-candidate lane before the next re-pin.
entry id=fastmcp-rust-0.15.0-envoy-transport|state=pinned-in-SUITE.lock|owner=W11|repository=fastmcp_rust|link=local-audit:SUITE.lock|rationale=Pin fastmcp_rust 3e9b981face60168e23d64a3655d98a1c351c93f (0.15.0) in a dedicated checkout (franken_lean-suite/fastmcp_rust) as the MCP framework of fln serve-mcp, replacing a hand-rolled JSON-RPC loop. Four upstream commits were made for this consumer: TLS became an optional default-on transport feature; fastmcp-protocol re-exports serde_json so fln-cli names protocol Values without a direct serde edge (D1); every member declares the exact SPDX license; and fastmcp-server dropped weak fastmcp-client?/ and fastmcp-console?/ feature references, which Cargo writes into a consumer lock even when unused (rust-lang/cargo#10801). With them the closure fln-cli selects (server without defaults plus legacy-2024-11-05, transport without TLS) adds 55 lock packages and no TLS, ring, cc, client or console crate; before them it added 139.|gate=structure-guard closure audit and fln-cli serve-mcp unit and end-to-end suites|consumer=fln-cli|fallback=Re-pin by SUITE.lock edit plus scripts/ci/checkout_asupersync.sh, which provisions every dedicated franken_lean-suite checkout; an unprovisioned checkout fails the build loudly.|revisit=Re-pin once upstream is green: at this pin fastmcp-server's lib tests fail 7 of 2729 deterministically plus a timing-dependent HTTP keepalive test, clippy -D warnings reports two used underscore-prefixed bindings in src/http_admission/security/scope_policy/request.rs test code, and the proxy-tasks single-feature build fails to compile proxy/memory/tasks/tests.rs. 2cb7016c, the upstream commit the four FrankenLean commits were replayed onto, shows every one of these under the same commands (the keepalive race 1 run in 20 alone), so none comes from them.
entry id=fln-bignum-second-suite-consumer|state=investigated|owner=W3|repository=franken_lean|link=local-audit:SUITE.lock|rationale=Kernel-adjacent bignum remains in-repo under the kernel covenant.|gate=Second-suite-consumer review|consumer=fln-kernel|fallback=Keep fln-bignum in-repo.|revisit=Revisit only when a second suite member needs arbitrary precision.
```

An upgrade candidate records canonical run, candidate, component, and ledger
transition identifiers; exact old and proposed lock roots; closure,
contract/census, Tribunal, migration, rollback, and external-evidence roots;
expected/actual stage, rollback outcome, publication authority, cleanup, and the
final current-lock root in one retained NDJSON record. Cancellation, unavailable
external evidence, source drift, or any incomplete join leaves the current lock
untouched and the candidate non-authoritative.

The successful preflight record is intentionally non-promoting: both stage
values are `complete-evidence-join`, rollback is `rollback-proven`, publication
authority is `current-lock-retained`, and cleanup is `candidate-retained`.
