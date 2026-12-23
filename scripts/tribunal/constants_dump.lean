/-
Tribunal oracle: print every constant of the given modules, in stored order.

It is run by the stock pinned `lean` and nothing else:

    lean --run scripts/tribunal/constants_dump.lean LIB MODULE [MODULE ...]

`MODULE` is a path below `LIB` without its extension, such as `Init/Prelude`. The `.olean`,
`.olean.server` and `.olean.private` files are read together with the pin's own
`readModuleDataParts`, and the constants printed are those of the last part present, which
holds a superset of the others. `crates/fln-olean/tests/private_companion_decode.rs` decodes
the same bytes and requires the same list.

Output: `#module MODULE`, then `KIND NAME` per constant, then `#end N`. A name is its
components joined by `.`, without `«»`.
-/
import Lean
open Lean System

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def main : List String → IO UInt32
  | [] => throw <| IO.userError "usage: constants_dump.lean LIB MODULE [MODULE ...]"
  | lib :: modules => do
    let out ← IO.getStdout
    for module in modules do
      let base := FilePath.mk lib / (module ++ ".olean")
      let files ← #[base, base.addExtension "server", base.addExtension "private"].filterM
        (·.pathExists)
      let parts ← readModuleDataParts files
      let some (data, _) := parts.back? | throw <| IO.userError s!"{module}: no such module"
      out.putStrLn s!"#module {module}"
      for info in data.constants do
        out.putStrLn s!"{kind info} {info.name.toString (escape := false)}"
      out.putStrLn s!"#end {data.constants.size}"
    return 0
