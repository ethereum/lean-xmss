module

public import LeanXmssFv.Decode
public import LeanXmssFv.Steps
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# The dispatcher

- The code checks the value and the whole calldata, then jumps to the body.
- A failed check reverts with no output.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-! ## What the code ends with -/

/-- A stopped frame that answers `result`, keeps the state and the substate, and has `low` gas. -/
def Answers (state : TransactionState) (substate : Substate) (result : Option U256) (low : Nat)
    (evm : Evm fork Nat) : Prop :=
  Answer state result evm ∧ evm.state = state ∧ evm.substate = substate ∧ low ≤ evm.gas

/-- A frame that reverted with no output and kept the state and the substate answers nothing. -/
theorem answers_none_of_halted {g low : Nat} {evm : Evm fork Nat}
    (h : Halted true .empty g state substate evm) (hg : low ≤ g) :
    Answers state substate none low evm := by
  obtain ⟨-, herr, hout, hgas, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hst, hss, hgas ▸ hg⟩

/-- A frame that returned a word and kept the state and the substate answers that word. -/
theorem answers_some_of_halted {g low : Nat} {w : U256} {evm : Evm fork Nat}
    (h : Halted false (wordBytes w) g state substate evm) (hg : low ≤ g) :
    Answers state substate (some w) low evm := by
  obtain ⟨-, herr, hout, hgas, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hst, hss, hgas ▸ hg⟩

/-- The gas of the revert after the checks. -/
def REVERT_GAS : Nat := 4

/-- After a failed check, the code reverts with no output. -/
theorem revertAt (hfork : .shapella ≤ fork) {low : Nat} (hgas : low + REVERT_GAS ≤ gas) :
    Spec fork (Known CODE message (Layout.checkJump + 1) [] 0 [] gas state substate returnData)
      (Answers state substate none low) := by
  unfold REVERT_GAS at hgas
  sp_layout
  iterate 2 sp_stepK
  intro evm hk
  exact (revert_none (Nat.le_trans (by decide) hfork) (by sp_code) (by sp_code)).consequence
    (fun _ h => h) (fun _ h => answers_none_of_halted h (by omega)) evm hk.1

/-- A return of a word, from memory that holds the first word. -/
theorem returnBoolAt (hfork : .shapella ≤ fork) {k : Nat} (hk : k < 2) {low size : Nat}
    {w : U256} {S : List U256} {facts : List (Nat × ByteArray)} (hsize : 32 ≤ size)
    (hS : S.length ≤ 16) (hgas : low + 10 ≤ gas) :
    Spec fork (Known CODE message (Layout.returnBool k) (w :: S) size facts gas state substate
        returnData)
      (Answers state substate (some w) low) := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
  · sp_layout
    iterate 4 sp_stepK
    exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
      ).consequence (fun _ h => h) fun _ h => answers_some_of_halted h (by omega)

/-! ## The checks -/

/-- The calldata word of check `i`, against its value. -/
def neSlot : Nat → Nat
  | 0 => 0x04
  | 1 => 0x24
  | 2 => 0x44
  | 3 => 0x64
  | 4 => 0xc4
  | _ => 0x124

/-- The value of check `i`: the three offsets, then the three lengths. -/
def neValue : Nat → Nat
  | 0 => 0x60
  | 1 => 0xc0
  | 2 => 0x120
  | 3 => 40
  | 4 => 40
  | _ => 2264

/-- The calldata of check `i` of zero padding: the padding after each argument. -/
def zeroSlot : Nat → Nat
  | 0 => 0xac
  | 1 => 0x10c
  | _ => 0xa1c

/-- The number of bytes of padding of check `i`. -/
def zeroBytes : Nat → Nat
  | 0 => 24
  | 1 => 24
  | _ => 8

/-- The word of the checks after check `i` against a value: nonzero once a check fails. -/
abbrev neOr (data : ByteArray) (i : Nat) (bad : U256) : U256 :=
  bitwiseOr (bitwiseXor (BitVec.ofNat 256 (neValue i)) (loadWord data (neSlot i) 32)) bad

/-- The word of the checks after check `i` of zero padding. -/
abbrev zeroOr (data : ByteArray) (i : Nat) (bad : U256) : U256 :=
  bitwiseOr (bitwiseShr (BitVec.ofNat 256 (8 * (32 - zeroBytes i))) (loadWord data (zeroSlot i) 32))
    bad

/-- The word of the checks of the value, the selector and the size. -/
abbrev headOr (message : Message fork) : U256 :=
  bitwiseOr (bitwiseXor 2596#256 (BitVec.ofNat 256 message.calldata.size))
    (bitwiseOr (bitwiseXor 3733934241#256 (bitwiseShr 224#256 (loadWord message.calldata 0 32)))
      message.value)

/-- The word of all the checks: zero exactly when they pass. -/
abbrev checksWord (message : Message fork) : U256 :=
  let data := message.calldata
  zeroOr data 2 (zeroOr data 1 (zeroOr data 0 (neOr data 5 (neOr data 4 (neOr data 3
    (neOr data 2 (neOr data 1 (neOr data 0 (headOr message)))))))))

/-- From the first byte, the checks of the value, the selector and the size. -/
theorem segHead (hfork : .shapella ≤ fork) (hgas : 33 ≤ gas) :
    Hoare fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Known CODE message (Layout.neCheck 0) [headOr message] 0 [] (gas - 33) state substate
        returnData) := by
  sp_layout
  iterate 12 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- Check `i` of a calldata word against its value. -/
theorem segNe {i : Nat} (hi : i < 6) {bad : U256} (hgas : 15 ≤ gas) :
    Hoare fork (Known CODE message (Layout.neCheck i) [bad] 0 [] gas state substate returnData)
      (Known CODE message (Layout.neCheck (i + 1)) [neOr message.calldata i bad] 0 []
        (gas - 15) state substate returnData) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_layout [neOr, neValue, neSlot]
    iterate 5 sp_stepK
    exact Triple.of_imp fun _ h => h

/-- Check `i` of zero padding. -/
theorem segZero (hfork : .shapella ≤ fork) {i : Nat} (hi : i < 3) {bad : U256} (hgas : 15 ≤ gas) :
    Hoare fork (Known CODE message (Layout.zeroCheck i) [bad] 0 [] gas state substate returnData)
      (Known CODE message (Layout.zeroCheck (i + 1)) [zeroOr message.calldata i bad] 0 []
        (gas - 15) state substate returnData) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
  · sp_layout [zeroOr, zeroBytes, zeroSlot, Nat.reduceMul]
    iterate 5 sp_stepK
    exact Triple.of_imp fun _ h => h

/-- The gas of the checks, up to their jump. -/
def CHECKS_GAS : Nat := 33 + 6 * 15 + 3 * 15 + 6

/-- From the first byte, the code computes the word of all the checks. -/
theorem segChecks (hfork : .shapella ≤ fork) (hgas : CHECKS_GAS ≤ gas) :
    Hoare fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Known CODE message Layout.checkJump [BitVec.ofNat 256 Layout.verify,
        isZero (checksWord message)] 0 [] (gas - CHECKS_GAS) state substate returnData) := by
  unfold CHECKS_GAS at hgas ⊢
  refine Triple.seq (segHead hfork (by omega)) ?_
  refine Triple.seq (segNe (i := 0) (by decide) (by omega)) ?_
  refine Triple.seq (segNe (i := 1) (by decide) (by omega)) ?_
  refine Triple.seq (segNe (i := 2) (by decide) (by omega)) ?_
  refine Triple.seq (segNe (i := 3) (by decide) (by omega)) ?_
  refine Triple.seq (segNe (i := 4) (by decide) (by omega)) ?_
  refine Triple.seq (segNe (i := 5) (by decide) (by omega)) ?_
  refine Triple.seq (segZero hfork (i := 0) (by decide) (by omega)) ?_
  refine Triple.seq (segZero hfork (i := 1) (by decide) (by omega)) ?_
  refine Triple.seq (segZero hfork (i := 2) (by decide) (by omega)) ?_
  sp_layout
  iterate 2 sp_stepK
  refine Triple.of_imp fun _ h => Known.gas_eq ?_ h
  omega

/-! ## The dispatcher -/

/-- The arguments of the calldata, as `decode` gives them when the checks pass. -/
abbrev args (message : Message fork) : Call :=
  ⟨bufferRead message.calldata 0x84 40, bufferRead message.calldata 0xe4 40,
    bufferRead message.calldata 0x144 2264⟩

/-- The checks pass exactly when the call carries no value and its calldata decodes. -/
theorem checksWord_eq_zero (hn : message.calldata.size < 2 ^ 64) :
    checksWord message = 0 ↔
      message.value = 0 ∧ decode message.calldata = some (args message) := by
  have e1 := checkSelector message.calldata
  have e2 := checkSize hn
  have n0 := checkWord message.calldata 0x04 (v := 0x60) (by decide)
  have n1 := checkWord message.calldata 0x24 (v := 0xc0) (by decide)
  have n2 := checkWord message.calldata 0x44 (v := 0x120) (by decide)
  have n3 := checkWord message.calldata 0x64 (v := 40) (by decide)
  have n4 := checkWord message.calldata 0xc4 (v := 40) (by decide)
  have n5 := checkWord message.calldata 0x124 (v := 2264) (by decide)
  have z0 := checkZeros message.calldata 0xac (n := 24) (by decide)
  have z1 := checkZeros message.calldata 0x10c (n := 24) (by decide)
  have z2 := checkZeros message.calldata 0xa1c (n := 8) (by decide)
  simp only [checksWord, neOr, zeroOr, headOr, neValue, neSlot, zeroBytes, zeroSlot, or_eq_zero,
    e1, e2, n0, n1, n2, n3, n4, n5, z0, z1, z2]
  unfold decode
  constructor
  · rintro ⟨z2, z1, z0, n5, n4, n3, n2, n1, n0, e2, e1, hv⟩
    exact ⟨hv, ite_eq_left ⟨e2, e1, n0, n1, n2, n3, n4, n5, z0, z1, z2⟩⟩
  · rintro ⟨hv, hd⟩
    by_cases hc : message.calldata.size = 2596 ∧
        leanXMSS.Spec.toNat (bufferRead message.calldata 0 4) = SELECTOR ∧
        leanXMSS.Spec.toNat (word message.calldata 0x04) = 0x60 ∧
        leanXMSS.Spec.toNat (word message.calldata 0x24) = 0xc0 ∧
        leanXMSS.Spec.toNat (word message.calldata 0x44) = 0x120 ∧
        leanXMSS.Spec.toNat (word message.calldata 0x64) = 40 ∧
        leanXMSS.Spec.toNat (word message.calldata 0xc4) = 40 ∧
        leanXMSS.Spec.toNat (word message.calldata 0x124) = 2264 ∧
        zeros (bufferRead message.calldata 0xac 24) ∧ zeros (bufferRead message.calldata 0x10c 24) ∧
        zeros (bufferRead message.calldata 0xa1c 8)
    · obtain ⟨e2, e1, n0, n1, n2, n3, n4, n5, z0, z1, z2⟩ := hc
      exact ⟨z2, z1, z0, n5, n4, n3, n2, n1, n0, e2, e1, hv⟩
    · rw [ite_eq_right hc] at hd
      cases hd

/-- The gas of the dispatcher, up to the body. -/
def DISPATCH_GAS : Nat := CHECKS_GAS + 10

/-- **The dispatcher.** A call with no value whose calldata decodes reaches the body.

Any other call reverts with no output. -/
theorem dispatch (hfork : .shapella ≤ fork) (hn : message.calldata.size < 2 ^ 64)
    {ans : Option U256} {low : Nat}
    (hnone : ¬(message.value = 0 ∧ decode message.calldata = some (args message)) → ans = none)
    (hgas : low + DISPATCH_GAS + REVERT_GAS ≤ gas)
    (hbody : message.value = 0 → decode message.calldata = some (args message) →
      Spec fork (Known CODE message Layout.verify [] 0 [] (gas - DISPATCH_GAS) state substate
          returnData)
        (Answers state substate ans low)) :
    Spec fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Answers state substate ans low) := by
  unfold DISPATCH_GAS at hgas hbody
  refine Spec.seq (segChecks hfork (by omega)) ?_
  by_cases h : message.value = 0 ∧ decode message.calldata = some (args message)
  · -- The checks pass, and the code jumps to the body.
    have hz : isZero (checksWord message) ≠ 0 := by
      unfold isZero
      rw [ite_eq_left ((checksWord_eq_zero hn).mpr h)]
      decide
    simp only [Layout.checkJump, Layout.verify] at hbody ⊢
    sp_stepK
    exact Spec.seq (Triple.of_imp fun _ hk => Known.gas_eq (by omega) hk) (hbody h.1 h.2)
  · -- A check fails, and the code reverts.
    rw [hnone h]
    have hz : isZero (checksWord message) = 0 := by
      unfold isZero
      rw [ite_eq_right fun h0 => h ((checksWord_eq_zero hn).mp h0)]
    sp_layout
    sp_stepK
    exact revertAt hfork (by omega)

end LeanXmssFv
