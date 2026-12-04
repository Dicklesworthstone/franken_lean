-- Reference expectations derived from SimpTheorems.simpGlobalConfig and
-- DiscrTree.getMatchKeyArgs. These probes need execution against both engines.
axiom keyF : Nat → Nat
axiom keyG : Nat → Nat
axiom betaKeyLaw : keyF ((fun x : Nat => x) 0) = 1
axiom zetaKeyLaw : keyF (have n : Nat := 0; n) = 1
axiom deepBetaKeyLaw : keyG (keyG (keyF ((fun x : Nat => x) 0))) = 1
axiom wildcardKeyLaw (n : Nat) : keyF n = 1
axiom noIndexKeyLaw : keyF ((no_index ((fun x : Nat => x) 0)) : Nat) = 1
axiom betaRhsKeyLaw : keyF 0 = (fun n : Nat => n) 1
axiom takeProof (h : (fun p : Prop => p) True) : Nat
axiom proofKeyLaw : takeProof ((fun h : True => h) True.intro) = 0

-- A named global theorem is indexed with beta=true even when supplied explicitly.
-- With -beta, the target argument has the .other key instead of the global .lit 0.
theorem globalBetaIndex : keyF ((fun x : Nat => x) 0) = 1 := by
  fail_if_success simp -beta only [betaKeyLaw]
  simp only [betaKeyLaw]

-- The outer rigid keyG excludes closing directly by the selected proof's type.
theorem globalBetaIndexInsideApplication :
    keyG (keyF ((fun x : Nat => x) 0)) = keyG 1 := by
  fail_if_success simp -beta only [betaKeyLaw]
  simp only [betaKeyLaw]

theorem globalZetaIndexInsideApplication :
    keyG (keyF (have n : Nat := 0; n)) = keyG 1 := by
  fail_if_success simp -zeta only [zetaKeyLaw]
  simp only [zetaKeyLaw]

-- This argument lies beyond the ordinary key cache's bounded lookahead.
theorem globalBetaIndexAtDepth :
    keyG (keyG (keyG (keyF ((fun x : Nat => x) 0)))) = keyG 1 := by
  fail_if_success simp -beta only [deepBetaKeyLaw]
  simp only [deepBetaKeyLaw]

theorem wildcardBetaIndex :
    keyG (keyF ((fun x : Nat => x) 0)) = keyG 1 := by
  simp -beta only [wildcardKeyLaw]

theorem annotatedBetaIndex :
    keyG (keyF ((fun x : Nat => x) 0)) = keyG 1 := by
  simp -beta only [noIndexKeyLaw]

-- Conversion can establish that an explicit argument is an ignored proof.
theorem proofArgumentBetaIndex :
    takeProof ((fun h : True => h) True.intro) = 0 := by
  simp -beta only [proofKeyLaw]

-- Retrieval indexes the oriented rewrite side, not the whole statement.
theorem betaRedexOnlyOnRight : keyF 0 = (fun n : Nat => n) 1 := by
  simp -beta only [betaRhsKeyLaw]

theorem reversedBetaIndex : keyF 0 = (fun n : Nat => n) 1 := by
  fail_if_success simp -beta only [← betaRhsKeyLaw]
  simp only [← betaRhsKeyLaw]

-- Local proofs use the invocation's index configuration and wildcard arguments.
theorem localBetaIndex (h : keyF ((fun x : Nat => x) 0) = 1) :
    keyG (keyF ((fun x : Nat => x) 0)) = keyG 1 := by
  simp -beta only [h]

theorem localZetaIndex (h : keyF (have n : Nat := 0; n) = 1) :
    keyG (keyF (have n : Nat := 0; n)) = keyG 1 := by
  simp -zeta only [h]

-- Reducible projection functions index the primitive projection and receiver;
-- their explicit type parameter is absent from that key.
structure IndexBox (A : Type) where
  value : A

axiom indexedBox : IndexBox ((fun A : Type => A) Nat)
axiom projectionKeyLaw :
    @IndexBox.value ((fun A : Type => A) Nat) indexedBox = 0

theorem projectionTypeArgumentBetaIndex :
    @IndexBox.value ((fun A : Type => A) Nat) indexedBox = 0 := by
  simp -beta only [projectionKeyLaw]

theorem projectionTypeArgumentBetaIndexInsideApplication :
    keyG (@IndexBox.value ((fun A : Type => A) Nat) indexedBox) = keyG 0 := by
  simp -beta only [projectionKeyLaw]

-- Receiver keys remain checked after the named projection unfolds.
axiom plainIndexedBox : IndexBox Nat
axiom projectionReceiverKeyLaw :
    @IndexBox.value Nat ((fun b : IndexBox Nat => b) plainIndexedBox) = 1

theorem projectionReceiverBetaIndex :
    keyG (@IndexBox.value Nat ((fun b : IndexBox Nat => b) plainIndexedBox)) = keyG 1 := by
  fail_if_success simp -beta only [projectionReceiverKeyLaw]
  simp only [projectionReceiverKeyLaw]

-- Class projection receivers are instances and remain wildcard keys.
class IndexedClass where
  value : Nat

attribute [reducible] IndexedClass.value
axiom indexedClassValue : IndexedClass
axiom classProjectionKeyLaw :
    @IndexedClass.value ((fun c : IndexedClass => c) indexedClassValue) = 1

theorem classProjectionReceiverBetaIndex :
    keyG (@IndexedClass.value ((fun c : IndexedClass => c) indexedClassValue)) = keyG 1 := by
  simp -beta only [classProjectionKeyLaw]

-- Source function ascriptions are erased without turning a raw lambda
-- application into a permitted reduction under beta=false.
axiom ascribedIndexFunction : Nat → Nat
axiom ascribedIndexLaw : ascribedIndexFunction ((fun n : Nat => n) 0) = 1

theorem ascribedFunctionBetaIndex (g : Nat → Nat) :
    g (ascribedIndexFunction (((fun n : Nat => n) : Nat → Nat) 0)) = g 1 := by
  fail_if_success simp -beta only [ascribedIndexLaw]
  simp only [ascribedIndexLaw]

-- Function-valued projections also index visible trailing arguments, with
-- the same proof and implicit-argument exclusions as ordinary applications.
structure IndexedFunctions where
  value : Nat → Nat
  proof : True → Nat
  implicitValue : {n : Nat} → Nat
  implicitType : {A : Type} → A → Nat

axiom indexedFunctions : IndexedFunctions
axiom functionProjectionKeyLaw :
    @IndexedFunctions.value indexedFunctions ((fun n : Nat => n) 0) = 1
axiom proofFunctionProjectionKeyLaw :
    @IndexedFunctions.proof indexedFunctions ((fun h : True => h) True.intro) = 1
axiom implicitFunctionProjectionKeyLaw :
    @IndexedFunctions.implicitValue indexedFunctions ((fun n : Nat => n) 0) = 1
axiom typeFunctionProjectionKeyLaw :
    @IndexedFunctions.implicitType indexedFunctions ((fun A : Type => A) Nat) 0 = 1

theorem functionProjectionBetaIndex :
    keyG (@IndexedFunctions.value indexedFunctions ((fun n : Nat => n) 0)) = keyG 1 := by
  fail_if_success simp -beta only [functionProjectionKeyLaw]
  simp only [functionProjectionKeyLaw]

theorem proofFunctionProjectionBetaIndex :
    keyG (@IndexedFunctions.proof indexedFunctions ((fun h : True => h) True.intro)) = keyG 1 := by
  simp -beta only [proofFunctionProjectionKeyLaw]

theorem implicitFunctionProjectionBetaIndex :
    keyG (@IndexedFunctions.implicitValue indexedFunctions ((fun n : Nat => n) 0)) = keyG 1 := by
  simp -beta only [implicitFunctionProjectionKeyLaw]

theorem typeFunctionProjectionBetaIndex :
    keyG (@IndexedFunctions.implicitType indexedFunctions ((fun A : Type => A) Nat) 0) = keyG 1 := by
  fail_if_success simp -beta only [typeFunctionProjectionKeyLaw]
  simp only [typeFunctionProjectionKeyLaw]
