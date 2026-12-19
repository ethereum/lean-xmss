module

public import LeanXmssFv.Chain

/-!
# The four chains of a pass, at each digit

- Each chain tests its digit, then hashes its value as many times as the digit is below 3.
- One theorem covers each chain at each digit, so that each proof stays small.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The body of chain `j` at the digit `d`: from its first byte to the store of its end.

The three tests of the chain are stated as the code makes them. -/
def LaneBody (j d : Nat) : Prop :=
  ∀ {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {gas : Nat} {i db th ptr dg e P w0 : U256} {L E : ByteArray}
    {size : Nat}, .shapella ≤ fork → 0x140 ≤ size →
    (bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) th = 0 ↔ d ≠ 3) →
    (bitwiseAnd (BitVec.ofNat 256 (128 / 4 ^ j)) db = 0 ↔ d ≠ 2 ∧ d ≠ 3) →
    (bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) db = 0 ↔ d ≠ 1 ∧ d ≠ 3) →
    bodyGas d ≤ gas →
    Hoare fork (Known CODE message (laneStart j) [i, db, th, ptr, dg, e, P] size
        (chainFacts w0 e L E) gas state substate returnData)
      (Known CODE message (laneStart (j + 1) - 4)
        [add (BitVec.ofNat 256 (0x11a + 20 * j)) ptr,
          chainWord w0 e i
            (loadWord message.calldata (add (BitVec.ofNat 256 (0x15c + 20 * j)) ptr).toNat 32) d,
          i, db, th, ptr, dg, e, P] size
        (chainFacts w0 e L E) (gas - bodyGas d) state substate returnData)

/-! ## One script for each digit -/

set_option hygiene false in
/-- Introduces the hypotheses of the body of a chain, with its positions and gas as numbers. -/
macro "lane_intro" : tactic => `(tactic| (
  intro fork message state substate returnData gas i db th ptr dg e P w0 L E size hfork hsize t3
    t2 t1 hgas
  simp only [Nat.reducePow, Nat.reduceDiv] at t3 t2 t1
  simp only [laneStart, Layout.chainStart, chainWord, bodyGas, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub] at hgas ⊢))

set_option hygiene false in
/-- One hash of a chain, in the buffer of position `k`. -/
macro "lane_hash " k:num : tactic => `(tactic| (
  refine Triple.seq (chainStep hfork (k := $k) (by decide) (by decide) hsize (by simp)
    (by simp only [stepGas]; omega)) ?_
  simp only [stepLen, stepGas, Nat.reduceAdd]))

/-- The steps up to the store of the end of the chain. -/
macro "lane_end" : tactic => `(tactic| (
  iterate 4 sp_stepK
  exact Triple.of_imp fun _ h => Known.gas_eq (by omega) h))

set_option hygiene false in
/-- A chain at the digit 0: its three tests fail, then three hashes. -/
macro "lane_digit0" : tactic => `(tactic| (
  lane_intro
  have := t3.mpr (by decide)
  have := t2.mpr (by decide)
  have := t1.mpr (by decide)
  iterate 19 sp_stepK
  lane_hash 0
  sp_stepK
  lane_hash 1
  sp_stepK
  lane_hash 2
  lane_end))

set_option hygiene false in
/-- A chain at the digit 1: its third test passes, then two hashes. -/
macro "lane_digit1" : tactic => `(tactic| (
  lane_intro
  have := t3.mpr (by decide)
  have := t2.mpr (by decide)
  have : ¬_ := fun h => absurd (t1.mp h) (by decide)
  iterate 20 sp_stepK
  lane_hash 1
  sp_stepK
  lane_hash 2
  lane_end))

set_option hygiene false in
/-- A chain at the digit 2: its second test passes, then one hash. -/
macro "lane_digit2" : tactic => `(tactic| (
  lane_intro
  have := t3.mpr (by decide)
  have : ¬_ := fun h => absurd (t2.mp h) (by decide)
  iterate 15 sp_stepK
  lane_hash 2
  lane_end))

set_option hygiene false in
/-- A chain at the digit 3: its first test passes, and no hash. -/
macro "lane_digit3" : tactic => `(tactic| (
  lane_intro
  have : ¬_ := fun h => absurd (t3.mp h) (by decide)
  iterate 13 sp_stepK
  exact Triple.of_imp fun _ h => Known.gas_eq (by omega) h))

/-- Chain 0 of a pass at the digit 0: three hashes. -/
theorem laneBody_0_0 : LaneBody 0 0 := by lane_digit0

/-- Chain 0 of a pass at the digit 1: two hashes. -/
theorem laneBody_0_1 : LaneBody 0 1 := by lane_digit1

/-- Chain 0 of a pass at the digit 2: one hash. -/
theorem laneBody_0_2 : LaneBody 0 2 := by lane_digit2

/-- Chain 0 of a pass at the digit 3: no hash. -/
theorem laneBody_0_3 : LaneBody 0 3 := by lane_digit3

/-- Chain 1 of a pass at the digit 0: three hashes. -/
theorem laneBody_1_0 : LaneBody 1 0 := by lane_digit0

/-- Chain 1 of a pass at the digit 1: two hashes. -/
theorem laneBody_1_1 : LaneBody 1 1 := by lane_digit1

/-- Chain 1 of a pass at the digit 2: one hash. -/
theorem laneBody_1_2 : LaneBody 1 2 := by lane_digit2

/-- Chain 1 of a pass at the digit 3: no hash. -/
theorem laneBody_1_3 : LaneBody 1 3 := by lane_digit3

/-- Chain 2 of a pass at the digit 0: three hashes. -/
theorem laneBody_2_0 : LaneBody 2 0 := by lane_digit0

/-- Chain 2 of a pass at the digit 1: two hashes. -/
theorem laneBody_2_1 : LaneBody 2 1 := by lane_digit1

/-- Chain 2 of a pass at the digit 2: one hash. -/
theorem laneBody_2_2 : LaneBody 2 2 := by lane_digit2

/-- Chain 2 of a pass at the digit 3: no hash. -/
theorem laneBody_2_3 : LaneBody 2 3 := by lane_digit3

/-- Chain 3 of a pass at the digit 0: three hashes. -/
theorem laneBody_3_0 : LaneBody 3 0 := by lane_digit0

/-- Chain 3 of a pass at the digit 1: two hashes. -/
theorem laneBody_3_1 : LaneBody 3 1 := by lane_digit1

/-- Chain 3 of a pass at the digit 2: one hash. -/
theorem laneBody_3_2 : LaneBody 3 2 := by lane_digit2

/-- Chain 3 of a pass at the digit 3: no hash. -/
theorem laneBody_3_3 : LaneBody 3 3 := by lane_digit3

/-- **The body of chain `j`**, from its first byte to the store of its end, at any byte. -/
theorem laneBody {fork : Fork} {message : Message fork} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} {gas : Nat} (hfork : .shapella ≤ fork)
    {j : Nat} (hj : j < 4) {i db th ptr dg e P w0 : U256} {L E : ByteArray} {size : Nat}
    (hsize : 0x140 ≤ size) (hdb : db.toNat < 256) (hth : th = bitwiseAnd db (bitwiseShr 1#256 db))
    (hgas : bodyGas (digitOf j db.toNat) ≤ gas) :
    Hoare fork (Known CODE message (laneStart j) [i, db, th, ptr, dg, e, P] size
        (chainFacts w0 e L E) gas state substate returnData)
      (Known CODE message (laneStart (j + 1) - 4)
        [add (BitVec.ofNat 256 (0x11a + 20 * j)) ptr,
          chainWord w0 e i
            (loadWord message.calldata (add (BitVec.ofNat 256 (0x15c + 20 * j)) ptr).toNat 32)
            (digitOf j db.toNat), i, db, th, ptr, dg, e, P] size
        (chainFacts w0 e L E) (gas - bodyGas (digitOf j db.toNat)) state substate returnData) := by
  obtain ⟨t3, t2, t1⟩ := laneTests hj hdb hth
  have hd : digitOf j db.toNat < 4 := Nat.mod_lt _ (by decide)
  generalize digitOf j db.toNat = d at hd t3 t2 t1 hgas ⊢
  -- The tests as the hypotheses of one theorem for each chain and digit.
  have u3 := (⟨fun h h3 => t3.mpr h3 h, fun h => by_contra fun hx => h (t3.mp hx)⟩ :
    bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) th = 0 ↔ d ≠ 3)
  have u2 := (⟨fun h => ⟨fun h2 => t2.mpr (Or.inl h2) h, fun h3 => t2.mpr (Or.inr h3) h⟩,
    fun h => by_contra fun hx => (t2.mp hx).elim h.1 h.2⟩ :
    bitwiseAnd (BitVec.ofNat 256 (128 / 4 ^ j)) db = 0 ↔ d ≠ 2 ∧ d ≠ 3)
  have u1 := (⟨fun h => ⟨fun h2 => t1.mpr (Or.inl h2) h, fun h3 => t1.mpr (Or.inr h3) h⟩,
    fun h => by_contra fun hx => (t1.mp hx).elim h.1 h.2⟩ :
    bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) db = 0 ↔ d ≠ 1 ∧ d ≠ 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · exact laneBody_0_0 hfork hsize u3 u2 u1 hgas
  · exact laneBody_0_1 hfork hsize u3 u2 u1 hgas
  · exact laneBody_0_2 hfork hsize u3 u2 u1 hgas
  · exact laneBody_0_3 hfork hsize u3 u2 u1 hgas
  · exact laneBody_1_0 hfork hsize u3 u2 u1 hgas
  · exact laneBody_1_1 hfork hsize u3 u2 u1 hgas
  · exact laneBody_1_2 hfork hsize u3 u2 u1 hgas
  · exact laneBody_1_3 hfork hsize u3 u2 u1 hgas
  · exact laneBody_2_0 hfork hsize u3 u2 u1 hgas
  · exact laneBody_2_1 hfork hsize u3 u2 u1 hgas
  · exact laneBody_2_2 hfork hsize u3 u2 u1 hgas
  · exact laneBody_2_3 hfork hsize u3 u2 u1 hgas
  · exact laneBody_3_0 hfork hsize u3 u2 u1 hgas
  · exact laneBody_3_1 hfork hsize u3 u2 u1 hgas
  · exact laneBody_3_2 hfork hsize u3 u2 u1 hgas
  · exact laneBody_3_3 hfork hsize u3 u2 u1 hgas

end LeanXmssFv
