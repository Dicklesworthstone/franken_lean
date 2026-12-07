/-
Reject-side mutant generator for the kernel differential
(bead `fln-kernel-reject-side-at-scale-bemc`).

Runs ONLY under the stock pinned Reference binary, inside the Tribunal, as a
differential oracle under D8: it loads a target module's environment, mutates
sampled declarations at the `Expr` level, asks the PIN's kernel for a verdict
on every mutant under a fresh name, and persists the whole batch — including
kernel-REJECTED mutants — as a synthetic module via `doCheck := false`, so the
FrankenLean side can judge the identical bytes independently. It is never a
FrankenLean runtime component.

Usage (pinned binary):
  lean --run scripts/tribunal/bemc_mutant_generator.lean \
    <TargetModule> <seed> <mutantsPerDecl> <maxDecls> <outDir>

Outputs in <outDir>:
  <TargetModule>.bemc.olean   — the synthetic module (imports the target only)
  <TargetModule>.bemc.tsv     — one row per mutant:
      origin  fresh  operator  pin_verdict  pin_class

Operator table (anchors the KERNEL_CONTRACT.md rule family each operator aims at):
  swap_args        — swap the two arguments of a sampled 2-ary application
                     (application typing, KR-2xx app rules)
  bump_univ        — `u` becomes `u+1` at a sampled sort (universe discipline,
                     KR-30x sort/level rules)
  nat_lit          — a sampled Nat literal changes value (literal typing and
                     defeq, KR-31x literal rules)
  nat_collide      — plants the measured fln-core packed-word collision pair
                     (`54795` and `229944`, bead bca1d9dd) into one declaration
                     so per-declaration caches see both halves (cache-key adversary)
  proj_idx         — increment the field index of a sampled projection
                     (structure projection typing & cache-key adversary, KR-20x)
  str_lit          — mutate a sampled String literal (string literal typing &
                     defeq, KR-31x)
  const_level_bump — bump the leading universe level on a polymorphic constant
                     reference (universe instantiation & cache-key adversary,
                     KR-105 / KR-30x)
  binder_info_flip — flip `BinderInfo` on a lambda or forall binder
                     (cache-key adversary for binder-info irrelevance, KR-302)
  swap_forall_dom  — swap two adjacent non-dependent forall binder domains
                     (dependent Pi / binder typing, KR-107 / KR-302)
-/
import Lean

open Lean Meta

def exKind : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other msg => s!"other:{msg.takeWhile (· ≠ '\n')}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

/-- Deterministic site counter: how many sites an operator could hit. The
sampler picks a site index first, then the rewriter targets exactly that
site, so one (seed, declaration, operator) names one mutant. -/
partial def countSites (pick : Expr → Bool) : Expr → Nat
  | e@(.app f a) => (if pick e then 1 else 0) + countSites pick f + countSites pick a
  | e@(.lam _ t v _) => (if pick e then 1 else 0) + countSites pick t + countSites pick v
  | e@(.forallE _ t v _) => (if pick e then 1 else 0) + countSites pick t + countSites pick v
  | e@(.letE _ t v b _) =>
    (if pick e then 1 else 0) + countSites pick t + countSites pick v + countSites pick b
  | e@(.mdata _ i) => (if pick e then 1 else 0) + countSites pick i
  | e@(.proj _ _ i) => (if pick e then 1 else 0) + countSites pick i
  | e => if pick e then 1 else 0

/-- Rewrite exactly the selected pre-order occurrence. The remaining count is
shared across siblings, and `none` stops the walk after the selected site. -/
private partial def visitSite (pick : Expr → Bool) (rw : Expr → Expr) (e : Expr) :
    StateM (Option Nat) Expr := do
  let some remaining ← get | return e
  if pick e then
    match remaining with
    | 0 =>
      set (none : Option Nat)
      return rw e
    | n + 1 => set (some n)
  e.traverseChildren (visitSite pick rw)

def rewriteSite (pick : Expr → Bool) (rw : Expr → Expr) (e : Expr) (index : Nat) :
    Option Expr :=
  match (visitSite pick rw e).run (some index) with
  | (result, none) => some result
  | _ => none

-- Repeated occurrences of a shared subterm are distinct sites. In particular,
-- selecting the right argument must consume both sites in the left subtree.
private def siteFixture := mkApp2 (mkConst `f) (mkRawNatLit 1) (mkRawNatLit 1)
private def pickSiteFixture (e : Expr) := e.isApp || e.isLit
#guard countSites pickSiteFixture siteFixture == 4
#guard rewriteSite pickSiteFixture (fun _ => mkRawNatLit 9) siteFixture 0 == some (mkRawNatLit 9)
#guard rewriteSite pickSiteFixture (fun _ => mkRawNatLit 9) siteFixture 1 ==
  some (mkApp (mkRawNatLit 9) (mkRawNatLit 1))
#guard rewriteSite pickSiteFixture (fun _ => mkRawNatLit 9) siteFixture 2 ==
  some (mkApp2 (mkConst `f) (mkRawNatLit 9) (mkRawNatLit 1))
#guard rewriteSite pickSiteFixture (fun _ => mkRawNatLit 9) siteFixture 3 ==
  some (mkApp2 (mkConst `f) (mkRawNatLit 1) (mkRawNatLit 9))
#guard (rewriteSite pickSiteFixture id siteFixture 4).isNone

structure Op where
  name : String
  pick : Expr → Bool
  apply : Expr → Nat → Nat → Option Expr

def singleSiteOp (name : String) (pick : Expr → Bool) (rw : Expr → Expr) : Op :=
  { name, pick, apply := fun e siteIx _ => rewriteSite pick rw e siteIx }

/-- Measured `fln-core` `Expr::lit(Nat)` packed-word collision pair (`bca1d9dd`):
both literals share the full 64-bit `ExprData` word. Planting both halves in one
declaration forces per-declaration kernel/checker caches to separate them solely
by structural verification. -/
def natCollideLow : Nat := 54795
def natCollideHigh : Nat := 229944

def isNatLit : Expr → Bool
  | .lit (.natVal _) => true
  | _ => false

private partial def visitSiteWithHit (pick : Expr → Bool) (rw : Expr → Expr) (e : Expr) :
    StateM (Option Nat × Option Expr) Expr := do
  let (some remaining, hit) ← get | return e
  if pick e then
    match remaining with
    | 0 =>
      set ((none : Option Nat), some e)
      return rw e
    | n + 1 => set (some n, hit)
  e.traverseChildren (visitSiteWithHit pick rw)

def applyNatCollide (e : Expr) (siteIx sites : Nat) : Option Expr :=
  let (e1, (_, hit)) :=
    (visitSiteWithHit isNatLit
      (fun lit => match lit with
        | .lit (.natVal v) =>
          .lit (.natVal (if v == natCollideLow then natCollideHigh else natCollideLow))
        | other => other)
      e).run (some siteIx, none)
  match hit with
  | none => none
  | some orig =>
    if sites < 2 then
      some e1
    else
      let secondSite := (siteIx + 1) % sites
      let secondVal := match orig with
        | .lit (.natVal v) => if v == natCollideLow then natCollideLow else natCollideHigh
        | _ => natCollideHigh
      rewriteSite isNatLit (fun _ => .lit (.natVal secondVal)) e1 secondSite

def flipBinderInfo : BinderInfo → BinderInfo
  | .default => .implicit
  | .implicit => .default
  | .strictImplicit => .default
  | .instImplicit => .default

def ops : Array Op := #[
  singleSiteOp "swap_args"
    (fun e => match e with | .app (.app _ _) _ => true | _ => false)
    (fun e => match e with
      | .app (.app f a) b => .app (.app f b) a
      | e => e),
  singleSiteOp "bump_univ"
    (fun e => match e with | .sort _ => true | _ => false)
    (fun e => match e with
      | .sort u => .sort (.succ u)
      | e => e),
  singleSiteOp "nat_lit"
    isNatLit
    (fun e => match e with
      | .lit (.natVal v) => .lit (.natVal (v + 1))
      | e => e),
  { name := "nat_collide"
    pick := isNatLit
    apply := applyNatCollide },
  singleSiteOp "proj_idx"
    (fun e => match e with | .proj _ _ _ => true | _ => false)
    (fun e => match e with
      | .proj s idx inner => .proj s (idx + 1) inner
      | e => e),
  singleSiteOp "str_lit"
    (fun e => match e with | .lit (.strVal _) => true | _ => false)
    (fun e => match e with
      | .lit (.strVal s) => .lit (.strVal (s ++ "!"))
      | e => e),
  singleSiteOp "const_level_bump"
    (fun e => match e with | .const _ (_ :: _) => true | _ => false)
    (fun e => match e with
      | .const n (u :: us) => .const n ((.succ u) :: us)
      | e => e),
  singleSiteOp "binder_info_flip"
    (fun e => match e with | .lam _ _ _ _ | .forallE _ _ _ _ => true | _ => false)
    (fun e => match e with
      | .lam n t b bi => .lam n t b (flipBinderInfo bi)
      | .forallE n t b bi => .forallE n t b (flipBinderInfo bi)
      | e => e),
  singleSiteOp "swap_forall_dom"
    (fun e => match e with
      | .forallE _ t₁ (.forallE _ t₂ _ _) _ => !t₂.hasLooseBVars && t₁ != t₂
      | _ => false)
    (fun e => match e with
      | .forallE n₁ t₁ (.forallE n₂ t₂ b bi₂) bi₁ =>
        .forallE n₁ t₂ (.forallE n₂ t₁ b bi₂) bi₁
      | e => e)
]

private def applyOpByName (name : String) (e : Expr) : Option Expr :=
  (ops.find? (·.name == name)).bind fun op =>
    let sites := countSites op.pick e
    op.apply e 0 sites

#guard applyOpByName "nat_collide" (mkRawNatLit 0) == some (mkRawNatLit natCollideLow)
#guard applyOpByName "nat_collide" (mkRawNatLit natCollideLow) == some (mkRawNatLit natCollideHigh)
#guard applyOpByName "nat_collide" (mkApp2 (mkConst `Nat.add) (mkRawNatLit 1) (mkRawNatLit 2)) ==
    some (mkApp2 (mkConst `Nat.add) (mkRawNatLit natCollideLow) (mkRawNatLit natCollideHigh))
#guard applyOpByName "nat_collide" (mkApp2 (mkConst `Nat.add) (mkRawNatLit natCollideLow) (mkRawNatLit 0)) ==
    some (mkApp2 (mkConst `Nat.add) (mkRawNatLit natCollideHigh) (mkRawNatLit natCollideLow))

#guard applyOpByName "proj_idx" (.proj `Prod 0 (.const `p [])) ==
    some (.proj `Prod 1 (.const `p []))
#guard applyOpByName "str_lit" (.lit (.strVal "abc")) ==
    some (.lit (.strVal "abc!"))
#guard applyOpByName "const_level_bump" (.const `Eq [.zero]) ==
    some (.const `Eq [.succ .zero])
#guard match applyOpByName "binder_info_flip" (.lam `x (.const `Nat []) (.bvar 0) .default) with
  | some (.lam _ _ _ .implicit) => true
  | _ => false
#guard match applyOpByName "binder_info_flip" (.lam `x (.const `Nat []) (.bvar 0) .default) with
  | some e => !Expr.equal e (.lam `x (.const `Nat []) (.bvar 0) .default)
  | none => false
#guard applyOpByName "swap_forall_dom"
    (.forallE `a (.const `Nat []) (.forallE `b (.const `Bool []) (.bvar 0) .default) .default) ==
    some (.forallE `a (.const `Bool []) (.forallE `b (.const `Nat []) (.bvar 0) .default) .default)

structure Row where
  origin : Name
  fresh : Name
  op : String
  verdict : String
  cls : String

def rowLine (r : Row) : String :=
  s!"{r.origin}\t{r.fresh}\t{r.op}\t{r.verdict}\t{r.cls}"

unsafe def run (target : Name) (seed mutantsPerDecl maxDecls : Nat)
    (outDir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := target }] {}
  -- Deterministic declaration sample: name-sorted theorems and definitions
  -- the TARGET MODULE ITSELF declares. Every imported constant has a module
  -- index, so presence alone matched the whole closure (the first run drew
  -- Add.* from Init.Prelude alphabetically); the filter compares against the
  -- target's own index.
  let some targetIdx := env.getModuleIdx? target
    | throw <| IO.userError s!"module {target} not found in its own import closure"
  let owned := env.constants.toList.filter fun (n, ci) =>
    (env.getModuleIdxFor? n == some targetIdx)
      |>.and (match ci with | .thmInfo _ => true | .defnInfo _ => true | _ => false)
      |>.and (!n.isInternal)
  let sorted := (owned.toArray.qsort (fun a b => a.1.toString < b.1.toString)).toList
  let chosen := sorted.take maxDecls
  IO.FS.createDirAll outDir
  let mut rows : Array Row := #[]
  let mut transport := env
  let mut rng := mkStdGen seed
  let mut idx := 0
  let mut skippedUnmutated := 0
  for (n, ci) in chosen do
    -- Extract the REAL declaration body. `ConstantInfo.value?` defaults to
    -- `allowOpaque := false` and returns `none` for EVERY `.thmInfo`, which
    -- previously caused every theorem to fall back to `ci.type` and die
    -- vacuously at `declTypeMismatch` even without mutation!
    let some value :=
      (match ci with
        | .thmInfo t => some t.value
        | .defnInfo d => some d.value
        | _ => none)
      | continue
    -- Anti-vacuity invariant: verify the unmutated declaration itself is
    -- accepted by the pinned kernel before generating any mutants from it,
    -- guaranteeing every pin=reject row fails because of the mutation.
    let baselineName := Name.str n "_bemc_baseline"
    let baseDecl : Declaration := match ci with
      | .defnInfo d => .defnDecl { d with name := baselineName, value }
      | _ => .thmDecl {
          name := baselineName
          levelParams := ci.levelParams
          type := ci.type
          value := value
        }
    match env.addDeclCore 0 baseDecl none (doCheck := true) with
    | .ok _ => pure ()
    | .error _ =>
      skippedUnmutated := skippedUnmutated + 1
      continue
    let applicable := ops.filterMap fun op =>
      let sites := countSites op.pick value
      if sites > 0 then some (op, sites) else none
    if applicable.isEmpty then
      continue
    for _ in [0:mutantsPerDecl] do
      idx := idx + 1
      -- operator (from applicable set), then a site within its site count, both from the seeded RNG
      let (opIx, rng') := randNat rng 0 (applicable.size - 1)
      rng := rng'
      let some (op, sites) := applicable[opIx]? | continue
      let (siteIx, rng'') := randNat rng 0 (sites - 1)
      rng := rng''
      let some mutated := op.apply value siteIx sites
        | throw <| IO.userError s!"missing mutation site {siteIx}/{sites} for {n} ({op.name})"
      -- Use structural equality (`Expr.equal`), not alpha/binder-info-ignoring `==`,
      -- so `binder_info_flip` cache-key adversaries are preserved rather than filtered out.
      if Expr.equal mutated value then
        continue
      let fresh := Name.str n s!"_bemc_{idx}"
      -- preserve the declaration kind: a def mutant stays a def (hints and
      -- safety carried), a theorem mutant stays a theorem. Wrapping defs as
      -- theorems made every def mutant die at thmTypeIsNotProp before the
      -- mutation was examined — a vacuous reject class (first-run finding).
      let decl : Declaration := match ci with
        | .defnInfo d => .defnDecl { d with name := fresh, value := mutated }
        | _ => .thmDecl {
            name := fresh
            levelParams := ci.levelParams
            type := ci.type
            value := mutated
          }
      let (verdict, cls) :=
        match env.addDeclCore 0 decl none (doCheck := true) with
        | .ok _ => ("accept", "")
        | .error e@(.deterministicTimeout ..) | .error e@(.excessiveMemory ..)
        | .error e@(.deepRecursion ..) | .error e@(.interrupted ..) =>
          ("inconclusive", exKind e)
        | .error e => ("reject", exKind e)
      rows := rows.push { origin := n, fresh, op := op.name, verdict, cls }
      -- every judged mutant rides in the synthetic module, unchecked
      match transport.addDeclCore 0 decl none (doCheck := false) with
      | .ok t => transport := t
      | .error e =>
        throw <| IO.userError s!"failed to transport {fresh}: {exKind e}"
  -- The synthetic module lives under the `Bemc` prefix so the FrankenLean
  -- harness can route it with one extra root entry, and its on-disk path
  -- mirrors its module name component-for-component (the name↔path law every
  -- olean root obeys). String concatenation, never withExtension: a dotted
  -- module name's last component reads as an extension and is silently
  -- replaced (first-run finding: Init.Data.Nat.Basic wrote
  -- Init.Data.Nat.bemc.olean).
  let syntheticName := (`Bemc).append target
  let sealed := transport.setMainModule syntheticName
  let relative := syntheticName.toString.replace "." "/"
  let oleanPath := outDir / s!"{relative}.olean"
  let tsvPath := outDir / s!"{relative}.tsv"
  if let some parent := oleanPath.parent then
    IO.FS.createDirAll parent
  writeModule sealed oleanPath (writeIR := false)
  let tsv := String.intercalate "\n" (rows.toList.map rowLine)
  IO.FS.writeFile tsvPath (tsv ++ "\n")
  let rejects := rows.filter (·.verdict == "reject") |>.size
  let accepts := rows.filter (·.verdict == "accept") |>.size
  let inconclusive := rows.size - rejects - accepts
  let opSummary := String.intercalate " " <| ops.toList.map fun op =>
    let count := rows.filter (·.op == op.name) |>.size
    s!"{op.name}={count}"
  IO.println s!"bemc-generator module={target} decls={chosen.length} skipped_unmutated={skippedUnmutated} mutants={rows.size} \
pin_reject={rejects} pin_accept={accepts} pin_inconclusive={inconclusive} seed={seed} {opSummary}"

unsafe def main (args : List String) : IO Unit := do
  match args with
  | [target, seed, perDecl, maxDecls, outDir] =>
    run target.toName seed.toNat! perDecl.toNat! maxDecls.toNat! ⟨outDir⟩
  | _ =>
    throw <| IO.userError
      "usage: bemc_mutant_generator <TargetModule> <seed> <mutantsPerDecl> <maxDecls> <outDir>"
