module

public import LeanXmssFv

/-!
# The axioms of the main theorems

The build fails if a main theorem rests on anything but Lean's three standard axioms.
-/

/--
info: 'LeanXmssFv.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.answers

/--
info: 'LeanXmssFv.keccak256_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.keccak256_eq

/--
info: 'LeanXmssFv.decode_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.decode_eq_some

/--
info: 'LeanXmssFv.processMessage_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.processMessage_answers

/--
info: 'LeanXmssFv.meets_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.meets_answers

/--
info: 'LeanXmssFv.supportedCode_CODE' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.supportedCode_CODE

/--
info: 'LeanXmssFv.meets_answers_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.meets_answers_meter

/--
info: 'LeanXmssFv.gasMonoCode_CODE' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.gasMonoCode_CODE

/--
info: 'LeanXmssFv.specG_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.specG_answers

/--
info: 'LeanXmssFv.answers_of_runFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.answers_of_runFrame

/--
info: 'LeanXmssFv.initcode_returns_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanXmssFv.initcode_returns_code

/--
info: 'LeanXmssFv.initcode_reverts_of_value' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmssFv.initcode_reverts_of_value
