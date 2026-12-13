prelude
import Init.Data.Repr
import Init.Control.Do

def stepValue {A : Type} (step : ForInStep A) : A :=
  match step with
  | ForInStep.done value => value
  | ForInStep.yield value => value
structure Result (A : Type) where
  value : A
  state : Nat
def State (A : Type) : Type := Nat -> Result A
instance statePure : Pure State := { pure := fun value state => { value := value, state := state } }
def stateNext {A B : Type} (r : Result A) (next : A -> State B) : Result B := next r.value r.state
instance stateBind : Bind State := { bind := fun action next state => stateNext (action state) next }
structure Two where
  first : Nat
  second : Nat
def finishTwo {B : Type} (n : Nat) (f : Nat -> B -> State (ForInStep B)) (step : ForInStep B) : State B :=
  match step with
  | ForInStep.done value => Pure.pure (f := State) value
  | ForInStep.yield value => Bind.bind (m := State) (f n value) (fun last => Pure.pure (f := State) (stepValue last))
def forTwo {B : Type} (xs : Two) (b : B) (f : Nat -> B -> State (ForInStep B)) : State B :=
  Bind.bind (m := State) (f xs.first b) (fun step => finishTwo xs.second f step)
instance stateTwoFor : ForIn State Two Nat := { forIn := fun xs b f => forTwo xs b f }
def items : Two := { first := 1, second := 2 }
def mark (n : Nat) : State PUnit := fun s => { value := PUnit.unit, state := s * 100 + n }
-- Test body
def nested (stop : Nat) : State Nat := do
  for x in items do
    for y in items do
      mark (x * 10 + y)
      if y == 1 then continue
      if x == stop then return (x * 10 + y)
      break
    mark 9
  mark 8
  return 0
theorem first : (nested 1 0).value = 12 := by rfl
theorem firstEffects : (nested 1 0).state = 1112 := by rfl
theorem second : (nested 2 0).value = 22 := by rfl
theorem secondEffects : (nested 2 0).state = 1112092122 := by rfl
theorem absent : (nested 3 0).value = 0 := by rfl
