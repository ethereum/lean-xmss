module

public import LeanXmssFv.Steps

/-!
# The constructor deploys the runtime code

- Run from its first byte with no value, the initcode returns the runtime code, byte for byte.
- With value, it reverts with no output.
- Either way, it keeps the state and the substate.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The initcode ends with the runtime code, from the end of the constructor. -/
theorem bufferRead_initcode :
    (⟨(bufferRead INITCODE Layout.ctorCode CODE_SIZE).toArray⟩ : ByteArray) = CODE := by
  -- The number of the initcode ends with the number of the runtime code.
  have hlow : INITCODE_NUMBER % 2 ^ (8 * 780) = CODE_NUMBER % 2 ^ (8 * 780) := by
    decide +kernel
  apply ByteArray.ext
  apply Array.ext'
  rw [List.toList_toArray, ← bufferRead_zero_size CODE, CODE, NatCode.size_ofNat, bufferRead_eq,
    bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [INITCODE, CODE_SIZE, Layout.ctorCode, NatCode.byteAtOrZero_ofNat, NatCode.natByte,
    INITCODE_SIZE] at hi ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 798 - 1 - (0x12 + i) = 780 - 1 - (0 + i) by omega]
  have key : INITCODE_NUMBER >>> (8 * (780 - 1 - (0 + i))) % 2 ^ 8 =
      CODE_NUMBER >>> (8 * (780 - 1 - (0 + i))) % 2 ^ 8 := by
    rw [NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 780) (by omega), hlow,
      ← NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 780) (by omega)]
  rw [← UInt8.ofNat_mod_size, key, UInt8.ofNat_mod_size]

/-- The gas of a deployment: the check of the value, the copy of 780 bytes and the return. -/
def INITCODE_GAS : Nat := 182

/-- **The initcode returns the runtime code.**

From Shanghai, a call of the initcode with no value returns exactly the runtime code.

It keeps the state and the substate, and uses 182 gas. -/
theorem initcode_returns_code (hfork : .shapella ≤ fork) (hv : message.value = 0)
    (hgas : INITCODE_GAS ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Halted false CODE (gas - INITCODE_GAS) state substate) := by
  unfold INITCODE_GAS at hgas ⊢
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  iterate 2 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- No value: the jump to `do_revert` is not taken.
  refine Triple.seq (Known.of_at fun _ => jumpi_of_eq_zero (by evm_code [INITCODE, INITCODE_NUMBER,
    INITCODE_SIZE]) (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by omega) hv) ?_
  iterate 4 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The copy of the runtime code to memory.
  refine Triple.seq (codecopy_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by decide) (by evm_mem <;> omega)) ?_
  evm_tidyK
  evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The return of the 780 bytes of memory, which are the runtime code.
  have hcode := bufferRead_initcode
  simp only [Layout.ctorCode, CODE_SIZE] at hcode
  exact (return_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) List.mem_cons_self
    (by simp [ByteArray.size, bufferRead_length])).consequence (fun _ h => h)
    fun _ h => by rw [hcode] at h; exact h

/-- **The initcode reverts on value.**

From Shanghai, a call of the initcode with value reverts with no output.

It keeps the state and the substate, and uses 20 gas. -/
theorem initcode_reverts_of_value (hfork : .shapella ≤ fork) (hv : message.value ≠ 0)
    (hgas : 20 ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Halted true .empty (gas - 20) state substate) := by
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  iterate 2 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- Value: the jump to `do_revert` is taken.
  refine Triple.seq (Known.of_at fun _ => jumpi_taken (by evm_code [INITCODE, INITCODE_NUMBER,
    INITCODE_SIZE]) (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by omega) hv
    (by evm_dest [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])) ?_
  evm_tidyK
  iterate 3 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  intro evm hk
  exact (revert_none (Nat.le_trans (by decide) hfork)
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])).consequence
    (fun _ h => h) (fun _ h => h) evm hk.1

end LeanXmssFv
