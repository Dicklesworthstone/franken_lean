/- Tribunal only. Run the release binary with --run, its lib/lean directory
   and the original slash-separated seed modules of pinned_nat_council.
   Use LIB --ir MODULE for the separate public/private IR name lists.
   The output is a reviewable fixture. Verification never rewrites it. -/
import Lean
open Lean

private partial def key : Name → String
  | .anonymous => "a"
  | .num p n => key p ++ "/n" ++ toString n
  | .str p x => key p ++ "/s" ++ String.quote x

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def main (args : List String) : IO Unit := do
  let lib :: roots := args | throw <| IO.userError "expected lib/lean and roots"
  if let ["--ir", module] := roots then
    let base := System.FilePath.mk lib / (module ++ ".olean")
    let parts ← readModuleDataParts #[base, OLeanLevel.server.adjustFileName base,
      OLeanLevel.private.adjustFileName base]
    let #[(ex, _), _, (full, _)] := parts | throw <| IO.userError "missing module part"
    IO.println s!"reference\t{Lean.githash}\t{module}"
    for n in ex.extraConstNames do IO.println s!"exported\t{key n}"
    for n in full.extraConstNames do IO.println s!"private\t{key n}"
    return
  unless !roots.isEmpty && roots.eraseDups == roots do
    throw <| IO.userError "empty or duplicate seed list"
  IO.println s!"reference\t{Lean.githash}"
  let mut pending := roots.toArray
  let mut i := 0
  while i < pending.size do
    let module := pending[i]!
    i := i + 1
    let base := System.FilePath.mk lib / (module ++ ".olean")
    let parts ← readModuleDataParts #[base, OLeanLevel.server.adjustFileName base,
      OLeanLevel.private.adjustFileName base]
    unless parts.size == 3 do throw <| IO.userError s!"missing companion for {module}"
    let some (ex, _) := parts[0]? | throw <| IO.userError "no public part"
    let some (full, _) := parts[2]? | throw <| IO.userError "no private part"
    unless full.constants.size == full.constNames.size do
      throw <| IO.userError s!"invalid inventory for {module}"
    IO.println s!"module\t{module}\t{full.constants.size}"
    for dep in ex.imports do
      let path := dep.module.toString.replace "." "/"
      unless (path.replace "/" ".").toName == dep.module do
        throw <| IO.userError s!"noncanonical module name {dep.module}"
      IO.println s!"import\t{path}"
      unless pending.contains path do pending := pending.push path
    for c in full.constants, n in full.constNames do
      unless c.name == n do throw <| IO.userError "mismatched declaration name"
      IO.println s!"{kind c}\t{key n}"
