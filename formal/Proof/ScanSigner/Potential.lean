module

public import Proof.ScanSigner.Card
public import Proof.Scheme.RandomOracle

section

@[expose] public section

/-!
# The partner potential

For one leaf index, the cached encoding inputs `(message, randomness)` and the scan walk on each
message's line of randomizers. A cached input is a hit when its digest is valid; it is partnered when
another cached input of the same leaf index has the same digest. `W y` is the start mass the scan
carries to `y`, `Φ` the mass of the partnered hits and `H` the mass of all hits.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Partner

open leanXMSS.Model leanXMSS.Transfer.LoopWalk LoopWalk

/-- The probability that a fresh uniform output truncates to a valid digest. -/
noncomputable def landing : ℝ≥0∞ :=
  (TargetSum.validDigests.card : ℝ≥0∞) * ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹

/-- The successor of a randomizer. -/
def nextRand : Equiv.Perm Randomness := Equiv.addRight 1

abbrev Position := Message × Randomness

variable (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)

def input (y : Position) : HashInput :=
  Concrete.encodingHashInput parameter root leafIndex y.1 y.2

noncomputable def status (y : Position) : St :=
  match cache (input parameter root leafIndex y) with
  | none => .fresh
  | some output => if TargetSum.ValidDigest (truncateHash output) then .hit else .miss

def IsHit (y : Position) : Prop :=
  ∃ output, cache (input parameter root leafIndex y) = some output ∧
    TargetSum.ValidDigest (truncateHash output)

def IsPartnered (y : Position) : Prop :=
  ∃ output, cache (input parameter root leafIndex y) = some output ∧
    TargetSum.ValidDigest (truncateHash output) ∧
    ∃ z ≠ y, ∃ other, cache (input parameter root leafIndex z) = some other ∧
      truncateHash other = truncateHash output

/-- The start mass the scan on `y`'s message carries to `y`. -/
noncomputable def W (y : Position) : ℝ≥0∞ :=
  ∑ r, reach nextRand landing (fun ρ => status cache parameter root leafIndex (y.1, ρ)) y.2
    signingAttemptLimit r

open Classical in
noncomputable def Φ : ℝ≥0∞ :=
  ∑ y, if IsPartnered cache parameter root leafIndex y then W cache parameter root leafIndex y else 0

open Classical in
noncomputable def H : ℝ≥0∞ :=
  ∑ y, if IsHit cache parameter root leafIndex y then W cache parameter root leafIndex y else 0

open Classical in
/-- The cached inputs of the leaf index. -/
noncomputable def C : Nat :=
  (Finset.univ.filter fun y : Position => (cache (input parameter root leafIndex y)).isSome).card

open Classical in
/-- The cached hits of the leaf index. -/
noncomputable def V : Nat :=
  (Finset.univ.filter fun y : Position => IsHit cache parameter root leafIndex y).card

private theorem bytesLE_injective (byteCount : Nat) : Function.Injective (bytesLE byteCount) := by
  intro left right heq
  have hbytes :
      (fun index : Fin byteCount => UInt8.ofBitVec (left.extractLsb' (8 * index.val) 8)) =
        (fun index : Fin byteCount => UInt8.ofBitVec (right.extractLsb' (8 * index.val) 8)) :=
    List.ofFn_injective heq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  let byte : Fin byteCount := ⟨bit / 8, by omega⟩
  have hbyte := congrFun hbytes byte
  have hbyteBits := congrArg UInt8.toBitVec hbyte
  have hlocal := congrArg (fun value => value.getLsbD (bit % 8)) hbyteBits
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by omega)
  have hposition : 8 * (bit / 8) + bit % 8 = bit := by omega
  simpa [byte, BitVec.getLsbD_extractLsb', hmod, hposition] using hlocal

private theorem bytesBE_eq_reverse (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    bytesBE byteCount value = (bytesLE byteCount value).reverse := by
  refine List.ext_getElem (by simp [bytesBE, bytesLE]) fun i h1 h2 ↦ ?_
  simp only [bytesBE, bytesLE, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]

private theorem bytesBE_injective (byteCount : Nat) : Function.Injective (bytesBE byteCount) := by
  intro left right heq
  rw [bytesBE_eq_reverse, bytesBE_eq_reverse] at heq
  exact bytesLE_injective byteCount (List.reverse_injective heq)

theorem encodingHashInput_injective (parameter : PublicParameter) (root : Digest)
    {leftLeafIndex rightLeafIndex : LeafIndex} {leftMessage rightMessage : Message}
    {leftRandomness rightRandomness : Randomness}
    (heq : Concrete.encodingHashInput parameter root leftLeafIndex leftMessage leftRandomness =
      Concrete.encodingHashInput parameter root rightLeafIndex rightMessage rightRandomness) :
    leftLeafIndex = rightLeafIndex ∧ leftMessage = rightMessage ∧
      leftRandomness = rightRandomness := by
  simp only [Concrete.encodingHashInput, List.append_assoc] at heq
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨hR, heq⟩ := List.append_inj heq (by simp [bytesBE])
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨-, heq⟩ := List.append_inj heq (by simp [bytesLE])
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨hM, he⟩ := List.append_inj heq (by simp [bytesLE])
  refine ⟨Fin.ext ?_, bytesLE_injective 40 hM, bytesBE_injective 20 hR⟩
  have h := congrArg BitVec.toNat (bytesBE_injective 4 he)
  have hl := leftLeafIndex.isLt
  have hr := rightLeafIndex.isLt
  simp only [lifetime, treeHeight] at hl hr
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at h
  exact h

end leanXMSS.Security.Partner
end

end
