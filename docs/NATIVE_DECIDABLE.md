# Native checked decisions

The bounded source seed includes the ordinary inductive families `False`, `True`,
and `Decidable`, the transparent definition `Not`, and checked definitions of
`ite`, `dite`, and `decide`. Every seed candidate crosses the same K1 and independent
checker admission path as user declarations. None is a new axiom.

The standalone seed registers `Decidable p` with two constructors.
`Decidable.isFalse` requires a proof of `Not p`, and `Decidable.isTrue`
requires a proof of `p`. The imported v4.36.0 Prelude has **one** constructor,
`Decidable.intro`, carrying a Boolean and a proof that the Boolean reflects
`p`. It defines `isFalse` and `isTrue` as abbreviations usable in patterns.
The runtime checks the actual representation before erasing the proof.
Instances for `True`, `False`, and negation are ordinary checked definitions.
Unknown decisions remain unresolved obligations.

Both implicit instance parameters and eligible ordinary local dictionaries use
the existing transactional instance search. Users may define and register their
own decisions for any supported predicate. `decide p` maps the actual decision
to a Boolean. `dite p yes no` supplies the proof or refutation to the selected
function. `ite p yes no` ignores that evidence. These functions accept result
sorts including propositions, types and function values.

All source arguments and annotations remain ordinary typing obligations even
when conversion ultimately selects a different branch. Source checking does not
execute a VM/backend and does not trust a host computation of the proposition.

Run `fln check-source --json examples/native_decisions.lean` for a user-defined
predicate, a registered instance, dependent branch functions and computed checks.
Expect ten commands, six theorems and `executed=false`. For examples of
the `decide` tactic, see [decision tactics](NATIVE_DECISION_TACTICS.md).

The standalone seed supports equality on `Nat`, including `Nat.decEq` passed
as a function. Its `String.decEq` returns a Boolean. For the standard
`Decidable` instances on `String` and `Char`, import the library explicitly.

Save this as `Decisions.lean`. The import also provides the printing
instances that Lean needs for `#eval`.

```lean
prelude
import Init.Data.Repr

def same (n m : Nat) : Bool := if _h : n = m then true else false
#eval same 18446744073709551616 18446744073709551616
#eval decide ("λ😀" = "λ")
#eval decide ('λ' = 'λ')
```

Run `fln run --json Decisions.lean` and compare the evaluation values with
`lean Decisions.lean` on v4.36.0. Both should return `true`, `false`, `true`
in that order and exit successfully.
