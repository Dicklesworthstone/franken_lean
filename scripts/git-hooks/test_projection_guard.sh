#!/usr/bin/env bash
# Exercises the projection guard against a throwaway repo shaped like the real
# one. Every case asserts the exit code AND that the refusal names its own
# reason, so a guard that refused everything for one generic reason would fail
# here rather than look correct.
set -uo pipefail

[ "$#" -eq 5 ] || {
    printf 'usage: %s HOOK PUBLISHER VALIDATOR VERIFICATION_MANIFEST LIVE_TRACKER\n' "$0" >&2
    exit 2
}

# Resolved before the first `cd`: the harness runs inside a throwaway repo, so a
# relative path handed in from the caller's directory would silently miss and
# every guard case would "fail" for want of a hook rather than for a reason.
abspath() { (cd "$(dirname "$1")" && printf '%s/%s\n' "$(pwd)" "$(basename "$1")"); }
HOOK=$(abspath "$1")
PUBLISHER=$(abspath "$2")
VALIDATOR=$(abspath "$3")
VERIFICATION_MANIFEST=$(abspath "$4")
LIVE_TRACKER=$(abspath "$5")
[ -x "$HOOK" ] || { printf 'harness: %s is not an executable hook\n' "$HOOK" >&2; exit 2; }
[ -x "$PUBLISHER" ] || { printf 'harness: %s is not an executable publisher\n' "$PUBLISHER" >&2; exit 2; }
[ -f "$VALIDATOR" ] || { printf 'harness: %s is not a validator file\n' "$VALIDATOR" >&2; exit 2; }
[ -f "$VERIFICATION_MANIFEST" ] || {
    printf 'harness: %s is not a verification manifest\n' "$VERIFICATION_MANIFEST" >&2
    exit 2
}
[ -f "$LIVE_TRACKER" ] || { printf 'harness: %s is not a tracker export\n' "$LIVE_TRACKER" >&2; exit 2; }
LAB=$(mktemp -d "${TMPDIR:-/tmp}/fln-guard-lab.XXXXXXXX")
PASSES=0
FAILS=0

note() { printf '  %s\n' "$1"; }

check() {
    local name="$1" want_code="$2" want_text="$3" got_code="$4" got_text="$5"
    if [ "$got_code" != "$want_code" ]; then
        printf 'FAIL %s: wanted exit %s, got %s\n%s\n' "$name" "$want_code" "$got_code" "$got_text"
        FAILS=$((FAILS + 1))
        return
    fi
    if [ -n "$want_text" ] && ! printf '%s' "$got_text" | grep -qF "$want_text"; then
        printf 'FAIL %s: exit %s correct but reason did not mention %s\n%s\n' \
            "$name" "$want_code" "$want_text" "$got_text"
        FAILS=$((FAILS + 1))
        return
    fi
    printf 'ok   %s (exit %s)\n' "$name" "$got_code"
    PASSES=$((PASSES + 1))
}

# --- a repo shaped like franken_lean -----------------------------------------
mkdir -p \
    "$LAB/repo/.beads" \
    "$LAB/repo/ci" \
    "$LAB/repo/scripts" \
    "$LAB/repo/tools/structure-guard/kernel-ownership-publisher"
cd "$LAB/repo" || exit 2
git init --quiet -b main .
git config user.email guard@test
git config user.name guard
git config core.hooksPath "$LAB/hooks"
mkdir -p "$LAB/hooks"
cp "$HOOK" "$LAB/hooks/pre-commit"
chmod +x "$LAB/hooks/pre-commit"
# The merge hook is the pre-commit hook's sibling; the rustfmt cells below need it.
if [ -f "$(dirname "$HOOK")/pre-merge-commit" ]; then
    cp "$(dirname "$HOOK")/pre-merge-commit" "$LAB/hooks/pre-merge-commit"
    chmod +x "$LAB/hooks/pre-merge-commit"
fi
# The hook's rustfmt half runs the pinned toolchain's rustfmt with the repo's
# configuration, which rustup resolves from the working directory. Without these
# two files every .rs commit in this lab would format under some other toolchain.
HOOK_REPO=$(cd "$(dirname "$HOOK")/../.." && pwd)
cp "$HOOK_REPO/rust-toolchain.toml" "$HOOK_REPO/rustfmt.toml" .

# The guard finds the publisher through CARGO_TARGET_DIR/debug.
mkdir -p "$LAB/target/debug"
cp "$PUBLISHER" "$LAB/target/debug/kernel-ownership-publisher"
export CARGO_TARGET_DIR="$LAB/target"

write_source() { printf '%s\n' "$@" > .beads/issues.jsonl; }
republish() {
    local result
    if ! result=$("$LAB/target/debug/kernel-ownership-publisher" --root . --wait-ms 30000 --robot); then
        printf 'harness: fixture publication failed\n%s\n' "$result" >&2
        exit 2
    fi
}

# This first lab isolates the projection law. Its prospective verification
# validator is deliberately a total pass fixture; the second lab below uses the
# real scripts/evidence.py and live adoption authority to exercise coverage.
printf '%s\n' \
    'import sys' \
    'if len(sys.argv) < 2 or sys.argv[1] not in ("validate-verification-manifest", "validate-tracker-transition"):' \
    '    raise SystemExit(2)' \
    'print("{\"schema\":\"fln.validation/1\",\"valid\":true}")' \
    > scripts/evidence.py
printf '%s\n' '{"fixture":"projection-only"}' > ci/VERIFICATION_MANIFEST.jsonl

run_commit() {
    local out code
    out=$(git commit "$@" 2>&1)
    code=$?
    printf '%s' "$out"
    return $code
}

# Baseline: a consistent tree that commits cleanly.
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}'
republish
echo hello > README.md
git add -A
out=$(run_commit -q -m base 2>&1); code=$?
check 'baseline consistent commit is accepted' 0 '' "$code" "$out"

# The pin stays fixed. Changing only the nightly invalidates all three
# environment headers, including when the unstaged envelope is already fresh.
mkdir -p contracts
envelope=contracts/EXTERN_BUILTIN_ENVIRONMENT.txt
write_envelope() {
    printf 'suite-lock-sha256\t%s\n' "$(sha256sum SUITE.lock | cut -d' ' -f1)" > "$envelope"
}
printf 'reference fixed\nnightly old\n' > SUITE.lock
write_envelope
git add SUITE.lock "$envelope"
out=$(run_commit -q -m 'initial census' 2>&1); code=$?
check 'matching lock and census are accepted' 0 '' "$code" "$out"
printf 'reference fixed\nnightly new\n' > SUITE.lock
write_envelope
out=$(run_commit -q -o SUITE.lock -m 'nightly only' 2>&1); code=$?
check 'nightly-only bump without its census is refused' 1 'suite-lock-sha256' "$code" "$out"
out=$(run_commit -q -o SUITE.lock "$envelope" -m 'nightly and census' 2>&1); code=$?
check 'repinned census in the same commit is accepted' 0 '' "$code" "$out"

# --- case 1: source changes, projection absent from the commit ---------------
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-c","title":"c"}'
republish
git add .beads/issues.jsonl            # deliberately NOT the projection
out=$(run_commit -q -m 'source only' 2>&1); code=$?
check 'source without projection is refused' 1 'is not a projection of' "$code" "$out"
note 'refused because the working-tree projection is not in the commit'

# --- case 2: source and projection together ----------------------------------
git add ci/KERNEL_CONTRACT_OWNERSHIP.jsonl
out=$(run_commit -q -m 'source and projection' 2>&1); code=$?
check 'source with a matching projection is accepted' 0 '' "$code" "$out"

# --- case 3: equal record count, different ids (a count check would pass) -----
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-ZZZ","title":"z"}'
git add .beads/issues.jsonl
out=$(run_commit -q -m 'same count different ids' 2>&1); code=$?
check 'equal count with different ids is refused' 1 'is not a projection of' "$code" "$out"
note 'this is the case a record_count comparison would wave through'
republish; git add -A; run_commit -q -m 'resync' >/dev/null 2>&1

# --- case 4: a commit that does not touch the tracker export -----------------
echo more >> README.md
git add README.md
out=$(run_commit -q -m 'unrelated change' 2>&1); code=$?
check 'a commit that leaves the export alone is accepted' 0 '' "$code" "$out"

# --- case 5: git commit --only, whose index is not the working tree -----------
# The failure the swarm actually hits: `-o` commits working-tree content for the
# named paths and bypasses the index, so a guard reading the index alone would
# judge the wrong bytes.
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-new","title":"n"}'
out=$(run_commit -q -o .beads/issues.jsonl -m 'only the export' 2>&1); code=$?
check 'commit --only carrying just the export is refused' 1 'is not a projection of' "$code" "$out"
note 'proves the guard reads the prospective tree, not the index or the checkout'

republish
out=$(run_commit -q -o .beads/issues.jsonl ci/KERNEL_CONTRACT_OWNERSHIP.jsonl -m 'only, both' 2>&1); code=$?
check 'commit --only carrying both is accepted' 0 '' "$code" "$out"

# --- case 5b: the prospective tree is stale while the working tree is fresh ---
# The discriminating case, and the one the swarm actually produces: stage the
# export, republish afterwards, forget to `git add` the projection. The commit
# is stale even though the checkout is not, so a guard that hashes the working
# tree passes it. Cases 1 and 5 do NOT discriminate here — in both of them the
# two trees agree, so a working-tree-reading guard gets the right answer for the
# wrong reason. This was found by a surviving mutant, not by inspection.
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-late","title":"l"}'
git add .beads/issues.jsonl        # prospective projection is still the OLD one
republish                          # working-tree projection is now the NEW one
out=$(run_commit -q -m 'staged export, projection republished but unstaged' 2>&1); code=$?
check 'a stale commit under a fresh checkout is refused' 1 'is not a projection of' "$code" "$out"
note 'the checkout is consistent here; only the commit is not'
git add ci/KERNEL_CONTRACT_OWNERSHIP.jsonl
out=$(run_commit -q -m 'projection staged too' 2>&1); code=$?
check 'and is accepted once the projection joins the commit' 0 '' "$code" "$out"

# --- case 5c: the working tree is stale while the prospective tree is fresh ---
# The other direction, which must not produce a false refusal: a consistent pair
# is staged and the checkout then moves on. The commit is fine and must pass.
git add -A; run_commit -q -m sync >/dev/null 2>&1
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-late","title":"l"}' '{"id":"fln-p","title":"p"}'
republish
git add .beads/issues.jsonl ci/KERNEL_CONTRACT_OWNERSHIP.jsonl   # consistent pair staged
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-unstaged","title":"u"}' # checkout moves on
out=$(run_commit -q -m 'consistent commit under a moved-on checkout' 2>&1); code=$?
check 'a consistent commit is accepted even when the checkout has moved on' 0 '' "$code" "$out"
git checkout -- .beads/issues.jsonl 2>/dev/null || true

# --- case 9: the publisher cannot answer --------------------------------------
# A guard that cannot regenerate must refuse, not wave the commit through. Also
# found by a surviving mutant: nothing here covered the undecided path.
mv "$LAB/target/debug/kernel-ownership-publisher" "$LAB/publisher.real"
printf '#!/bin/sh\necho "publisher exploded" >&2\nexit 2\n' > "$LAB/target/debug/kernel-ownership-publisher"
chmod +x "$LAB/target/debug/kernel-ownership-publisher"
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-q","title":"q"}'
git add .beads/issues.jsonl
out=$(run_commit -q -m 'publisher broken' 2>&1); code=$?
check 'an unanswerable question refuses rather than passes' 1 'COULD NOT DECIDE' "$code" "$out"
mv "$LAB/publisher.real" "$LAB/target/debug/kernel-ownership-publisher"
republish; git add -A; run_commit -q -m 'recover' >/dev/null 2>&1

# --- case 6: a leftover candidate in the working tree ------------------------
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-b","title":"b"}' '{"id":"fln-new","title":"n"}' '{"id":"fln-x","title":"x"}'
republish
cp ci/KERNEL_CONTRACT_OWNERSHIP.jsonl ci/KERNEL_CONTRACT_OWNERSHIP.jsonl.candidate
git add .beads/issues.jsonl ci/KERNEL_CONTRACT_OWNERSHIP.jsonl
out=$(run_commit -q -m 'with a leftover candidate' 2>&1); code=$?
check 'a leftover candidate is refused' 1 'died mid-flight' "$code" "$out"
rm -f ci/KERNEL_CONTRACT_OWNERSHIP.jsonl.candidate
out=$(run_commit -q -m 'candidate cleared' 2>&1); code=$?
check 'the same commit is accepted once the candidate is gone' 0 '' "$code" "$out"

# --- case 7: removing the export entirely ------------------------------------
git rm --quiet --cached .beads/issues.jsonl
out=$(run_commit -q -m 'drop the export' 2>&1); code=$?
check 'removing the export is refused' 1 'cannot be derived from an absent source' "$code" "$out"
git reset --quiet

# --- case 8: the guard chains to an existing .git/hooks/pre-commit ------------
mkdir -p .git/hooks
printf '#!/bin/sh\necho CHAINED-GUARD-RAN >&2\nexit 7\n' > .git/hooks/pre-commit
chmod +x .git/hooks/pre-commit
echo chain >> README.md
git add README.md
out=$(run_commit -q -m 'chained' 2>&1); code=$?
# git reports 1 for ANY failed pre-commit hook, so the exit code cannot
# distinguish which hook refused. What proves the chain is that the other hook's
# output is present and this guard's refusal is not.
check 'a pre-existing .git/hooks/pre-commit still runs' 1 'CHAINED-GUARD-RAN' "$code" "$out"
if printf '%s' "$out" | grep -qF 'projection-guard: REFUSED'; then
    printf 'FAIL chaining: this guard refused instead of deferring\n%s\n' "$out"
    FAILS=$((FAILS + 1))
else
    printf 'ok   the chained hook decided, not this one\n'
    PASSES=$((PASSES + 1))
fi

# ...and it must still refuse on its own account before ever reaching the chain.
write_source '{"id":"fln-a","title":"a"}' '{"id":"fln-only-mine","title":"m"}'
git add .beads/issues.jsonl
out=$(run_commit -q -m 'stale, with a chained hook installed' 2>&1); code=$?
check 'a stale commit is refused by this guard even with a chain present' 1 'projection-guard: REFUSED' "$code" "$out"
if printf '%s' "$out" | grep -qF 'CHAINED-GUARD-RAN'; then
    printf 'FAIL chaining: the chain ran despite this guard refusing\n%s\n' "$out"
    FAILS=$((FAILS + 1))
else
    printf 'ok   a refusal short-circuits before the chain\n'
    PASSES=$((PASSES + 1))
fi
rm -f .git/hooks/pre-commit

# --- verification coverage: real validator over the prospective tree ---------
# This second lab starts from the repository's real frozen adoption authority.
# Unlike the projection-only fixture above, every refusal here comes from the
# checked-in validator that scripts/check.sh and cargo test also execute.
mkdir -p \
    "$LAB/coverage-repo/.beads" \
    "$LAB/coverage-repo/ci" \
    "$LAB/coverage-repo/scripts" \
    "$LAB/coverage-hooks" \
    "$LAB/coverage-target/debug"
cd "$LAB/coverage-repo" || exit 2
git init --quiet -b main .
git config user.email guard@test
git config user.name guard
git config core.hooksPath "$LAB/coverage-hooks"
cp "$HOOK" "$LAB/coverage-hooks/pre-commit"
chmod +x "$LAB/coverage-hooks/pre-commit"
if [ -f "$(dirname "$HOOK")/pre-merge-commit" ]; then
    cp "$(dirname "$HOOK")/pre-merge-commit" "$LAB/coverage-hooks/pre-merge-commit"
    chmod +x "$LAB/coverage-hooks/pre-merge-commit"
fi
cp "$PUBLISHER" "$LAB/coverage-target/debug/kernel-ownership-publisher"
cp "$VALIDATOR" scripts/evidence.py
cp "$VERIFICATION_MANIFEST" ci/VERIFICATION_MANIFEST.jsonl
cp "$LIVE_TRACKER" .beads/issues.jsonl
export CARGO_TARGET_DIR="$LAB/coverage-target"

coverage_republish() {
    "$LAB/coverage-target/debug/kernel-ownership-publisher" \
        --root . --wait-ms 30000 --robot >/dev/null
}

rewrite_tracker() {
    local bead_id=$1 bead_state=$2
    jq -c --arg bead "$bead_id" --arg state "$bead_state" \
        'if .id == $bead then .status = $state else . end' \
        .beads/issues.jsonl > .beads/issues.jsonl.next
    mv .beads/issues.jsonl.next .beads/issues.jsonl
}

# A close is `br close` plus the judgement comment that follows it: the validator
# binds a complete row to a bead comment created at or after `closed_at`
# (CLOSURE_BINDING_EFFECTIVE_FROM in scripts/evidence.py, bead
# fln-judgement-row-not-bound-to-its-closure-iumd). A fixture that only flips
# `status` cannot exercise that law, and — because a closed bead with no decidable
# `closed_at` is refused rather than exempted — cannot reach an accepted close
# either.
close_tracker_bead() {
    local bead_id=$1
    jq -c --arg bead "$bead_id" \
        'if .id == $bead then
            .status = "closed"
            | .closed_at = "2026-07-26T22:00:00.000000000Z"
            | .comments = ((.comments // []) + [{
                "id": 999999998,
                "author": "guard-test",
                "text": "prospective-tree closure judgement plant",
                "created_at": "2026-07-26T22:00:30Z"
            }])
        else . end' \
        .beads/issues.jsonl > .beads/issues.jsonl.next
    mv .beads/issues.jsonl.next .beads/issues.jsonl
}

canonicalize_manifest_with() {
    local extra_row=$1
    {
        jq -c . ci/VERIFICATION_MANIFEST.jsonl
        printf '%s\n' "$extra_row"
    } |
        jq -sSc '
            map(with_entries(
                if (.value | type) == "array" then .value |= sort else . end
            )) |
            sort_by(
                if .kind == "adoption" then [0, ""]
                elif .kind == "coverage" then [1, .bead]
                else [2, .scenario]
                end
            )[]
        ' > ci/VERIFICATION_MANIFEST.jsonl.next
    mv ci/VERIFICATION_MANIFEST.jsonl.next ci/VERIFICATION_MANIFEST.jsonl
}

# A real, currently valid tracker/manifest pair is the baseline.
coverage_republish
printf '%s\n' 'verification coverage prospective-tree harness' > README.md
git add \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    ci/VERIFICATION_MANIFEST.jsonl \
    scripts/evidence.py \
    README.md
out=$(run_commit -q -m 'coverage baseline' 2>&1); code=$?
check 'real verification coverage baseline is accepted' 0 '' "$code" "$out"

# A comment edits the tracker bytes but does not create a state obligation.
jq -c '
    if .id == "franken_lean-e5k7" then
        .comments = ((.comments // []) + [{
            "id": 999999999,
            "author": "guard-test",
            "text": "comment-only prospective-tree plant"
        }])
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'comment only' 2>&1); code=$?
check 'a comment-only tracker commit remains valid' 0 '' "$code" "$out"

# A new id with a fresh ownership projection but no verification row is the
# historical e5k7 failure: internally consistent projection, silently missing
# coverage. It must refuse for the coverage reason rather than the id-set reason.
printf '%s\n' '{"id":"franken_lean-hook-coverage-plant","status":"open"}' \
    >> .beads/issues.jsonl
coverage_republish
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    -m 'new bead without coverage' 2>&1); code=$?
check 'a new bead without coverage is refused' 1 \
    'crossed the adoption boundary' "$code" "$out"
if printf '%s' "$out" | grep -qF 'projection-guard: REFUSED'; then
    printf 'FAIL new-bead coverage: projection guard masked the coverage reason\n%s\n' "$out"
    FAILS=$((FAILS + 1))
else
    printf 'ok   matching id projection reached the coverage authority\n'
    PASSES=$((PASSES + 1))
fi

planned_row='{"artifacts":[],"bead":"franken_lean-hook-coverage-plant","behavior_notes":["prospective-tree test fixture"],"boundary":[],"cancellation":[],"claim_ids":[],"claim_type":"bounded_model","error":[],"evidence_kind":"unit","failure_atomicity":[],"fault":[],"fuzz":[],"gate_ids":["W1"],"invariant_ids":[],"kind":"coverage","metamorphic":[],"mock_only":false,"mutation":[],"negative_recovery":[],"owner":"guard-test","parity_rows":[],"property":[],"requirement_ids":[],"resource":[],"scenarios":[],"schema":"fln.verification-manifest/2","skip":"none","unit":[],"workstream":"W1"}'
canonicalize_manifest_with "$planned_row"
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    ci/VERIFICATION_MANIFEST.jsonl \
    -m 'new bead with planned coverage' 2>&1); code=$?
check 'a new bead with matching planned coverage is accepted' 0 '' "$code" "$out"

# Claiming the bead changes only the tracker. The same prospective judgment row
# remains valid because lifecycle is derived from the prospective tracker.
rewrite_tracker franken_lean-hook-coverage-plant in_progress
coverage_republish
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    -m 'claim with derived coverage lifecycle' 2>&1); code=$?
check 'a claim needs no hand-maintained lifecycle transition' 0 '' "$code" "$out"

# A state field is now a defect, not a source of authority. Planting one must
# fail even when its value happens to match the tracker.
jq -c '
    if .kind == "coverage" and .bead == "franken_lean-hook-coverage-plant" then
        .state = "active"
    else .
    end
' ci/VERIFICATION_MANIFEST.jsonl > ci/VERIFICATION_MANIFEST.jsonl.next
mv ci/VERIFICATION_MANIFEST.jsonl.next ci/VERIFICATION_MANIFEST.jsonl
out=$(run_commit -q -o \
    ci/VERIFICATION_MANIFEST.jsonl \
    -m 'plant hand-maintained lifecycle' 2>&1); code=$?
check 'a hand-maintained lifecycle field is refused' 1 \
    'coverage shape differs' "$code" "$out"
jq -c '
    if .kind == "coverage" and .bead == "franken_lean-hook-coverage-plant" then
        del(.state)
    else .
    end
' ci/VERIFICATION_MANIFEST.jsonl > ci/VERIFICATION_MANIFEST.jsonl.next
mv ci/VERIFICATION_MANIFEST.jsonl.next ci/VERIFICATION_MANIFEST.jsonl

# Closing derives `complete`, but lifecycle derivation must not launder a
# sparse prospective row into terminal evidence. The close refuses until the
# bead owner supplies the human judgment fields.
close_tracker_bead franken_lean-hook-coverage-plant
coverage_republish
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    -m 'close without complete judgment' 2>&1); code=$?
check 'a close without complete human judgment is refused' 1 \
    'requirement_ids must not be empty' "$code" "$out"
jq -c '
    if .kind == "coverage" and .bead == "franken_lean-hook-coverage-plant" then
        .artifacts = ["prospective-tree-complete-fixture"] |
        .boundary = ["prospective-tree-complete-boundary"] |
        .cancellation = ["prospective-tree-complete-cancellation"] |
        .claim_ids = ["HOOK-COVERAGE-COMPLETE"] |
        .error = ["prospective-tree-complete-error"] |
        .failure_atomicity = ["prospective-tree-complete-failure-atomicity"] |
        .gate_ids = ["W1"] |
        .negative_recovery = ["prospective-tree-complete-negative-recovery"] |
        .requirement_ids = ["HOOK-COVERAGE-COMPLETE"] |
        .resource = ["prospective-tree-complete-resource"] |
        .scenarios = ["quality_gate"] |
        .unit = ["prospective-tree-complete-unit"]
    else .
    end
' ci/VERIFICATION_MANIFEST.jsonl > ci/VERIFICATION_MANIFEST.jsonl.next
mv ci/VERIFICATION_MANIFEST.jsonl.next ci/VERIFICATION_MANIFEST.jsonl
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    ci/VERIFICATION_MANIFEST.jsonl \
    -m 'close with complete judgment' 2>&1); code=$?
check 'a complete row that does not judge its closure is refused' 1 \
    'does not judge the closure it is filed for' "$code" "$out"
note 'every required array is non-empty here; nothing tied the row to the close'

# The same row, now citing the post-close judgement comment. This is the whole
# law's satisfiability claim executed through the real hook on a prospective
# tree: the citation is authorable BEFORE the commit that carries it, so a
# correct close passes in one pass.
jq -c '
    if .kind == "coverage" and .bead == "franken_lean-hook-coverage-plant" then
        .artifacts = [
            "bead-comment:franken_lean-hook-coverage-plant:999999998",
            "prospective-tree-complete-fixture"
        ]
    else .
    end
' ci/VERIFICATION_MANIFEST.jsonl > ci/VERIFICATION_MANIFEST.jsonl.next
mv ci/VERIFICATION_MANIFEST.jsonl.next ci/VERIFICATION_MANIFEST.jsonl
out=$(run_commit -q -o \
    .beads/issues.jsonl \
    ci/KERNEL_CONTRACT_OWNERSHIP.jsonl \
    ci/VERIFICATION_MANIFEST.jsonl \
    -m 'close with complete judgment' 2>&1); code=$?
check 'a close whose row cites its post-close judgement is accepted' 0 '' "$code" "$out"

# If the prospective validator itself cannot run, fail closed. The invalid
# script is never committed; restoring the fixture makes the worktree clean.
cp scripts/evidence.py "$LAB/coverage-validator.saved"
printf '%s\n' 'raise SystemExit("planted validator failure")' > scripts/evidence.py
out=$(run_commit -q -o scripts/evidence.py -m 'invalid validator' 2>&1); code=$?
check 'an invalid prospective validator refuses rather than passes' 1 \
    'planted validator failure' "$code" "$out"
mv "$LAB/coverage-validator.saved" scripts/evidence.py

# --- the D3 root-attribute guard ---------------------------------------------
# Bead franken_lean-d3-root-attr-no-creation-affordance-sso4. The real tree has
# zero non-compliant roots, so this guard's live population is EMPTY and a run
# against a healthy tree cannot exercise it. Only a planted decoy shows it
# works, and the refusal/accept pair below moves exactly one variable: the
# presence of the attribute in the same path, in consecutive runs.
mkdir -p crates/fln-decoy/tests/common crates/fln-unsafe-decoy/tests

printf 'fn t() {}\n' > crates/fln-decoy/tests/plain.rs
git add crates/fln-decoy/tests/plain.rs
out=$(run_commit -q -m 'new test root, no D3 attribute' 2>&1); code=$?
check 'a new tests/ root without the D3 attribute is refused' 1 \
    'crates/fln-decoy/tests/plain.rs' "$code" "$out"

printf '#![forbid(unsafe_code)]\nfn t() {}\n' > crates/fln-decoy/tests/plain.rs
git add crates/fln-decoy/tests/plain.rs
out=$(run_commit -q -m 'new test root, with D3 attribute' 2>&1); code=$?
check 'the same root WITH the attribute is accepted' 0 '' "$code" "$out"

# Nested, because structure-guard's crate_roots recurses into tests/. A depth-1
# reading of the population misses this case entirely, which is why it is here.
printf 'pub fn helper() {}\n' > crates/fln-decoy/tests/common/mod.rs
git add crates/fln-decoy/tests/common/mod.rs
out=$(run_commit -q -m 'nested test module, no D3 attribute' 2>&1); code=$?
check 'a NESTED tests/ root without the attribute is refused' 1 \
    'crates/fln-decoy/tests/common/mod.rs' "$code" "$out"
printf '#![forbid(unsafe_code)]\npub fn helper() {}\n' > crates/fln-decoy/tests/common/mod.rs
git add crates/fln-decoy/tests/common/mod.rs
run_commit -q -m 'nested test module, repaired' >/dev/null 2>&1

# Two walls this guard must NOT be. A boundary crate's posture is deny, not
# forbid, so demanding forbid there would redden a correct commit...
printf '#![deny(unsafe_code)]\nfn t() {}\n' > crates/fln-unsafe-decoy/tests/boundary.rs
git add crates/fln-unsafe-decoy/tests/boundary.rs
out=$(run_commit -q -m 'boundary-crate test root uses deny' 2>&1); code=$?
check 'a boundary-crate root using deny is not walled by the forbid rule' 0 '' "$code" "$out"

# ...and a multi-lint forbid satisfies D3 exactly as the bare form does.
printf '#![forbid(clippy::all, unsafe_code)]\nfn t() {}\n' > crates/fln-decoy/tests/multi.rs
git add crates/fln-decoy/tests/multi.rs
out=$(run_commit -q -m 'multi-lint forbid form' 2>&1); code=$?
check 'a multi-lint forbid form is accepted, not walled' 0 '' "$code" "$out"

# LARGER THAN THE PIPE BUFFER, which is the cell every small fixture above is blind to.
# The first form of this guard piped printf into `grep -q`; grep exits on the first match, so
# with the attribute near the top of a big blob printf died of SIGPIPE, pipefail promoted 141
# to the pipeline, and the guard refused a CORRECT file. Both directions are asserted, because
# a fix that simply stopped refusing would also stop refusing real violations.
#
# THE SIZE OF THIS FIXTURE IS LOAD-BEARING AND IS NOW ASSERTED, because the defect is a RACE
# and not a threshold -- see the measurement in scripts/git-hooks/pre-commit. Re-measured under
# bash 5.2.37, 40-100 trials per cell: the broken form refuses 5% of the time at 50 627 B, 92%
# at 72 725 B, and only 100% from ~98 KB up. So a fixture shrunk into that band would make THIS
# CELL FLAKY -- it would intermittently pass against a hook reverted to the pipeline form, which
# is the one failure a regression cell must never have. A cell that passes sometimes against the
# defect it exists for reads exactly like a cell that passes.
D3_LARGE_FIXTURE_FLOOR=131072   # measured deterministic at 131 096 B: 40/40 refusals
{
    printf '//! large fixture\n\n#![forbid(unsafe_code)]\n'
    head -c 200000 /dev/zero | tr '\0' 'x' | fold -w 100
    printf '\nfn t() {}\n'
} > crates/fln-decoy/tests/large_ok.rs
d3_fixture_bytes=$(wc -c < crates/fln-decoy/tests/large_ok.rs)
if [ "$d3_fixture_bytes" -lt "$D3_LARGE_FIXTURE_FLOOR" ]; then
    printf 'FAIL the large D3 fixture is %s B, below the %s B floor: this cell would be FLAKY\n' \
        "$d3_fixture_bytes" "$D3_LARGE_FIXTURE_FLOOR"
    FAILS=$((FAILS + 1))
else
    PASSES=$((PASSES + 1))
    note "large D3 fixture is ${d3_fixture_bytes} B, above the ${D3_LARGE_FIXTURE_FLOOR} B non-flaky floor"
fi
git add crates/fln-decoy/tests/large_ok.rs
out=$(run_commit -q -m 'large root WITH the attribute' 2>&1); code=$?
check 'a root larger than the pipe buffer WITH the attribute is accepted' 0 '' "$code" "$out"

{
    printf '//! large fixture, no attribute\n\n'
    head -c 200000 /dev/zero | tr '\0' 'x' | fold -w 100
    printf '\nfn t() {}\n'
} > crates/fln-decoy/tests/large_bad.rs
git add crates/fln-decoy/tests/large_bad.rs
out=$(run_commit -q -m 'large root WITHOUT the attribute' 2>&1); code=$?
check 'a root larger than the pipe buffer WITHOUT it is still refused' 1 \
    'crates/fln-decoy/tests/large_bad.rs' "$code" "$out"
printf '#![forbid(unsafe_code)]\n' | cat - crates/fln-decoy/tests/large_bad.rs \
    > crates/fln-decoy/tests/large_bad.rs.fixed
mv crates/fln-decoy/tests/large_bad.rs.fixed crates/fln-decoy/tests/large_bad.rs
git add crates/fln-decoy/tests/large_bad.rs
run_commit -q -m 'large root repaired' >/dev/null 2>&1

# The guard must be invisible to every commit that adds no crate root.
printf 'unrelated\n' >> README.md
git add README.md
out=$(run_commit -q -m 'unrelated change' 2>&1); code=$?
check 'a commit touching no crate root is unaffected' 0 '' "$code" "$out"

# --- the rustfmt guard ---------------------------------------------------------
# Bead fln-fmt-check-at-commit-time-ofo5. Each refusal is paired with an accept
# that moves exactly one variable: the bytes of the same path. The formatted
# variants are produced by rustfmt itself, so the cells do not encode a guess
# about what rustfmt prints.
mkdir -p crates/fln-fmtdecoy/src/fixtures docs
# This lab was built from the live tracker and manifest only; give it the pinned
# toolchain and the repo's rustfmt configuration, committed, so every cell below
# formats exactly as the real checkout does.
cp "$HOOK_REPO/rust-toolchain.toml" "$HOOK_REPO/rustfmt.toml" .
git add rust-toolchain.toml rustfmt.toml
run_commit -q -m 'pinned toolchain and rustfmt configuration' >/dev/null 2>&1
fmt_stdin() { rustfmt --edition 2024 --config-path rustfmt.toml --emit stdout; }

printf 'pub fn  f( )->u8{1}\n' > crates/fln-fmtdecoy/src/lib.rs
git add crates/fln-fmtdecoy/src/lib.rs
out=$(run_commit -q -m 'unformatted source' 2>&1); code=$?
check 'an unformatted .rs file under crates/ is refused' 1 \
    'crates/fln-fmtdecoy/src/lib.rs' "$code" "$out"
printf 'pub fn  f( )->u8{1}\n' | fmt_stdin > crates/fln-fmtdecoy/src/lib.rs
git add crates/fln-fmtdecoy/src/lib.rs
out=$(run_commit -q -m 'formatted source' 2>&1); code=$?
check 'the same file, formatted, is accepted' 0 '' "$code" "$out"

# git commit -o reads the WORKING TREE, so the guard must judge those bytes and
# not a stale index entry: the index here holds a formatted blob.
printf 'pub fn g() {}\n' > crates/fln-fmtdecoy/src/other.rs
git add crates/fln-fmtdecoy/src/other.rs
run_commit -q -m 'formatted other' >/dev/null 2>&1
printf 'pub fn  g( ){}\n' > crates/fln-fmtdecoy/src/other.rs
out=$(run_commit -q -o crates/fln-fmtdecoy/src/other.rs -m 'commit -o, unformatted worktree' 2>&1); code=$?
check 'under commit -o the working-tree bytes are judged' 1 \
    'crates/fln-fmtdecoy/src/other.rs' "$code" "$out"
printf 'pub fn g() {}\n' > crates/fln-fmtdecoy/src/other.rs

# rustfmt itself skips @generated files; in stdin mode it does not, so the guard must.
printf '// @generated by the harness\npub fn  h( ){}\n' > crates/fln-fmtdecoy/src/generated.rs
git add crates/fln-fmtdecoy/src/generated.rs
out=$(run_commit -q -m 'generated, unformatted' 2>&1); code=$?
check 'an @generated file is not judged' 0 '' "$code" "$out"

# An unparseable fixture is named, never refused: cargo fmt formats only the module tree.
printf 'pub fn broken( {\n' > crates/fln-fmtdecoy/src/fixtures/broken.rs
git add crates/fln-fmtdecoy/src/fixtures/broken.rs
out=$(run_commit -q -m 'unparseable fixture' 2>&1); code=$?
check 'an unparseable .rs file passes and is named' 0 'rustfmt could not parse it' "$code" "$out"

printf 'fn  x( ){}\n' > docs/example.rs
git add docs/example.rs
out=$(run_commit -q -m 'out-of-scope .rs' 2>&1); code=$?
check 'an unformatted .rs file outside crates/ and tools/ is not judged' 0 '' "$code" "$out"

# The check must cost nothing for a commit with no .rs file. A stub rustfmt on PATH
# records each invocation; the second cell is the stub's positive control, without
# which an empty record would prove nothing.
REAL_RUSTFMT=$(command -v rustfmt)
mkdir -p "$LAB/stub"
printf '#!/usr/bin/env bash\nprintf x >> %q\nexec %q "$@"\n' "$LAB/rustfmt.calls" "$REAL_RUSTFMT" \
    > "$LAB/stub/rustfmt"
chmod +x "$LAB/stub/rustfmt"
printf 'more\n' >> README.md
git add README.md
out=$(PATH="$LAB/stub:$PATH" run_commit -q -m 'no .rs file' 2>&1); code=$?
calls=$(cat "$LAB/rustfmt.calls" 2>/dev/null || true)
check 'a commit with no .rs file is accepted' 0 '' "$code" "$out"
if [ -z "$calls" ]; then empty=0; else empty=1; fi
check 'a commit with no .rs file never invokes rustfmt' 0 '' "$empty" "calls: ${calls}"
printf 'pub fn i() {}\n' > crates/fln-fmtdecoy/src/stubbed.rs
git add crates/fln-fmtdecoy/src/stubbed.rs
PATH="$LAB/stub:$PATH" run_commit -q -m 'one .rs file' >/dev/null 2>&1
calls=$(cat "$LAB/rustfmt.calls" 2>/dev/null || true)
if [ -n "$calls" ]; then recorded=0; else recorded=1; fi
check 'the stub records rustfmt when a .rs file is committed' 0 '' "$recorded" "calls: ${calls}"

# No rustfmt at all: refused as undecided, never passed. Only meaningful where the
# system directories hold no rustfmt; otherwise said out loud and skipped.
if ! PATH=/usr/bin:/bin command -v rustfmt >/dev/null 2>&1; then
    printf 'pub fn j() {}\n' > crates/fln-fmtdecoy/src/nofmt.rs
    git add crates/fln-fmtdecoy/src/nofmt.rs
    out=$(PATH=/usr/bin:/bin run_commit -q -m 'no rustfmt on PATH' 2>&1); code=$?
    # git reports any failing hook as exit 1; the hook's own 2 shows in its words.
    check 'a .rs commit with no rustfmt on PATH is undecided, not passed' 1 \
        'COULD NOT DECIDE — this commit changes .rs files and no rustfmt is on PATH' "$code" "$out"
    git reset -q crates/fln-fmtdecoy/src/nofmt.rs
else
    note 'skipped the no-rustfmt cell: /usr/bin or /bin holds a rustfmt'
fi

# Merges run pre-merge-commit, not pre-commit; the drift that reached main on
# 2026-10-13 came in through one. The side branch bypasses the hook on purpose.
git checkout -q -b fmt-side
printf 'pub fn  m( ){}\n' > crates/fln-fmtdecoy/src/merged.rs
git add crates/fln-fmtdecoy/src/merged.rs
git commit -q --no-verify -m 'side: unformatted, hook bypassed'
git checkout -q main
out=$(git merge --no-ff -q -m 'merge unformatted side' fmt-side 2>&1); code=$?
check 'a merge that brings an unformatted file is refused' 1 \
    'crates/fln-fmtdecoy/src/merged.rs' "$code" "$out"
git merge --abort >/dev/null 2>&1 || true
git checkout -q fmt-side
printf 'pub fn  m( ){}\n' | fmt_stdin > crates/fln-fmtdecoy/src/merged.rs
git add crates/fln-fmtdecoy/src/merged.rs
git commit -q --no-verify -m 'side: formatted'
git checkout -q main
out=$(git merge --no-ff -q -m 'merge formatted side' fmt-side 2>&1); code=$?
check 'the same merge with the file formatted is accepted' 0 '' "$code" "$out"

# pre-merge-commit runs the WHOLE pre-commit, not only its rustfmt half: on
# 2026-10-13 merge 708d616b left main's verification manifest invalid, which the
# coverage half would have refused had merges reached it. Here a side branch moves
# the tracker's id set without the projection, and the merge must be refused for it.
git checkout -q -b beads-side
jq -c . .beads/issues.jsonl > .beads/issues.jsonl.next
printf '%s\n' '{"id":"fln-merge-decoy-zzzz","title":"merge decoy","status":"open"}' >> .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
git add .beads/issues.jsonl
git commit -q --no-verify -m 'side: a new bead id, projection not republished'
git checkout -q main
out=$(git merge --no-ff -q -m 'merge stale projection' beads-side 2>&1); code=$?
check 'a merge that moves the id set without the projection is refused' 1 \
    'projection-guard: REFUSED' "$code" "$out"
git merge --abort >/dev/null 2>&1 || true

# --- stale-lineage merge & duplicate comment id guard -------------------------
# Bead fln-beads-stale-merge-guard-xzxt. Exercises both pre-commit and
# pre-merge-commit against the real scripts/evidence.py validator.
#
# 1. Cross-bead duplicate comment id is refused.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .comments = ((.comments // []) + [{
            "id": 999999999,
            "author": "guard-test",
            "text": "cross-bead duplicate of franken_lean-e5k7 comment 999999999",
            "created_at": "2026-07-26T22:05:00Z"
        }])
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'cross-bead dup comment id' 2>&1); code=$?
check 'a cross-bead duplicate comment id is refused' 1 \
    'duplicate comment id 999999999' "$code" "$out"
git checkout -- .beads/issues.jsonl

# 2. Intra-bead duplicate comment id is refused.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .comments = ((.comments // []) + [{
            "id": 999999998,
            "author": "guard-test",
            "text": "intra-bead duplicate of own comment 999999998",
            "created_at": "2026-07-26T22:05:00Z"
        }])
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'intra-bead dup comment id' 2>&1); code=$?
check 'an intra-bead duplicate comment id is refused' 1 \
    'duplicate comment id 999999998' "$code" "$out"
git checkout -- .beads/issues.jsonl

# Stamp updated_at on the closed fixture bead so reopen timestamp comparisons
# match real `br` records.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .updated_at = "2026-07-26T22:00:30Z"
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'stamp closed fixture updated_at' 2>&1); code=$?
check 'stamping updated_at on closed fixture is accepted' 0 '' "$code" "$out"

# 3. Silent reopen (closed -> open, updated_at unchanged) is refused.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .status = "open"
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'silent reopen unchanged updated_at' 2>&1); code=$?
check 'a silent reopen with unchanged updated_at is refused' 1 \
    'tracker-transition-guard: REFUSED' "$code" "$out"
git checkout -- .beads/issues.jsonl

# 4. Silent reopen (closed -> in_progress, older updated_at) is refused.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .status = "in_progress" | .updated_at = "2026-07-26T21:59:59Z"
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'silent reopen older updated_at' 2>&1); code=$?
check 'a silent reopen closed -> in_progress with older updated_at is refused' 1 \
    'updated_at did not advance' "$code" "$out"
git checkout -- .beads/issues.jsonl

# 5. Stale-lineage merge reproducing a6520040: stale branch has the bead open
# with old updated_at, newer main has it closed and has diverged; merging main
# into stale with `-s ours` keeps stale open bytes (HEAD == staged!) and must
# still be refused against MERGE_HEAD.
git checkout -q -b stale-lineage
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .status = "open" | .updated_at = "2026-07-26T21:00:00Z" | del(.closed_at)
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
git add .beads/issues.jsonl
git commit -q --no-verify -m 'stale-lineage: pre-close snapshot'
git checkout -q main
printf 'main diverges from stale-lineage\n' >> README.md
git add README.md
run_commit -q -m 'main advances past stale-lineage branch point' >/dev/null 2>&1
git checkout -q stale-lineage
out=$(git merge --no-ff -s ours -q -m 'stale-lineage merge keeping ours' main 2>&1); code=$?
check 'a stale-lineage merge reverting a closed bead from MERGE_HEAD is refused' 1 \
    'MERGE_HEAD' "$code" "$out"
# After pre-merge-commit refuses, git writes .git/MERGE_HEAD and leaves the
# merge pending; trying to finalize it with `git commit` exercises the
# post-conflict MERGE_HEAD path in pre-commit too.
out=$(run_commit -q -m 'stale-lineage merge commit after pause' 2>&1); code=$?
check 'finalizing that stale-lineage merge via git commit is also refused' 1 \
    'MERGE_HEAD' "$code" "$out"
git merge --abort >/dev/null 2>&1 || true
git checkout -q main

# 6. Legitimate reopen (updated_at advances strictly + adds a comment) is admitted.
jq -c '
    if .id == "franken_lean-hook-coverage-plant" then
        .status = "open"
        | .updated_at = "2026-07-26T22:10:00Z"
        | .comments = ((.comments // []) + [{
            "id": 999999997,
            "author": "guard-test",
            "text": "legitimate reopen with new evidence",
            "created_at": "2026-07-26T22:10:00Z"
        }])
    else .
    end
' .beads/issues.jsonl > .beads/issues.jsonl.next
mv .beads/issues.jsonl.next .beads/issues.jsonl
out=$(run_commit -q -o .beads/issues.jsonl -m 'legitimate reopen' 2>&1); code=$?
check 'a legitimate reopen with advanced updated_at and comment is accepted' 0 '' "$code" "$out"

printf '\n%s passed, %s failed\n' "$PASSES" "$FAILS"
[ "$FAILS" -eq 0 ]
