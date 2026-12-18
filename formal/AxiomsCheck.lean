import leanXMSS

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanXMSS`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanXMSS.unforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.unforgeability

/-- info: 'leanXMSS.unforgeabilityMultiUser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.unforgeabilityMultiUser

/-- info: 'leanXMSS.qrpmUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.qrpmUnforgeability

/-- info: 'leanXMSS.multiUserQrpmUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.multiUserQrpmUnforgeability

/-- info: 'leanXMSS.fixedCosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.fixedCosts

/-- info: 'leanXMSS.signingCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.signingCost

/-- info: 'leanXMSS.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.correctness

/-- info: 'leanXMSS.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.randomPermutationModelEquiv

/-- info: 'leanXMSS.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.randomPermutationModelEquiv_prEvent

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanXMSS || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
