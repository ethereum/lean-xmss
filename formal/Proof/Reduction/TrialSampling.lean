module

public import Proof.Reduction.World
public import Proof.Spec.Bytes

section

@[expose] public section

/-!
# A uniform table entry is a fresh randomizer

Lifted to the oracle world, the table signer's trials are the reference signer's bounded attempts
(`liftM_tableSignFrom`). The randomizer base of a uniform hash output, its first 20 bytes read
big-endian, is uniform (`evalDist_randomizer`), so the table signer reading a uniform entry has the
reference signer's distribution (`evalDist_tableSign`).
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Seeded

attribute [local irreducible] Concrete.precomputedSignAttempt

variable {State : Type}

/-- Lifted to the oracle world, the table signer's trials are the reference signer's. -/
theorem liftM_tableSignFrom (base : Randomness) (secretKey : leanXMSS.Security.SecretKey)
    (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) :
    (liftM (tableSignFrom base secretKey leafIndex message attempts trial :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) =
      Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial := by
  induction attempts generalizing trial with
  | zero => simp [tableSignFrom, Concrete.precomputedSignBoundedAttempts_zero_eq]
  | succ attempts ih =>
      simp only [tableSignFrom, Concrete.precomputedSignBoundedAttempts_succ_eq, liftM_bind]
      apply bind_congr
      intro result
      cases result with
      | none => exact ih (trial + 1)
      | some signature => simp

/-- A randomizer's 20 bytes, read back big-endian. -/
def readBack (digest : Digest) : Randomness :=
  leanXMSS.HashSig.ofBigEndianBytes 20 (bytesLE 20 digest)

theorem readBack_injective : Function.Injective readBack := by
  intro x y h
  have hn : (leanXMSS.HashSig.ofBigEndianBytes 20 (bytesLE 20 x)).toNat =
      (leanXMSS.HashSig.ofBigEndianBytes 20 (bytesLE 20 y)).toNat := congrArg BitVec.toNat h
  rw [leanXMSS.Spec.ofBigEndianBytes_toNat, leanXMSS.Spec.ofBigEndianBytes_toNat] at hn
  have hx := leanXMSS.Spec.toNat_lt (bytesLE 20 x)
  have hy := leanXMSS.Spec.toNat_lt (bytesLE 20 y)
  rw [length_bytesLE_digest] at hx hy
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hn
  have hb := congrArg (leanXMSS.Spec.be 20) hn
  have ex := leanXMSS.Spec.be_toNat (bytesLE 20 x)
  have ey := leanXMSS.Spec.be_toNat (bytesLE 20 y)
  rw [length_bytesLE_digest] at ex ey
  rw [ex, ey] at hb
  exact bytesLE_injective 20 hb

theorem readBack_bijective : Function.Bijective readBack :=
  (Finite.injective_iff_bijective).mp readBack_injective

theorem take_bytesLE_keccakAnswer (output : HashOutput) :
    (bytesLE 32 (Bridge.keccakAnswer output)).take 20 = bytesLE 20 (truncateHash output) := by
  refine List.ext_getElem (by simp [bytesLE]) fun i h1 h2 => ?_
  have hi : i < 20 := by simpa [bytesLE] using h2
  simp only [bytesLE, List.getElem_take, List.getElem_ofFn]
  congr 1
  show (BitVec.extractLsb' (8 * i) 8 (output.extractLsb' 0 256)) = BitVec.extractLsb' (8 * i) 8 (output.extractLsb' 0 160)
  ext j hj
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have : 8 * i + j < 160 := by omega
  have : 8 * i + j < 256 := by omega
  simp [*]

/-- The randomizer base of an answer is the read-back of its digest. -/
theorem randomizerBase_eq (output : HashOutput) :
    randomizerBase output = readBack (truncateHash output) := by
  unfold randomizerBase leanXMSS.Generic.randomizerOf readBack
  rw [show leanXMSS.HashSig.littleEndianBytes 32 (Bridge.keccakAnswer output) =
    bytesLE 32 (Bridge.keccakAnswer output) from rfl, take_bytesLE_keccakAnswer]

noncomputable local instance : SampleableType Randomness := SampleableType.ofFintype Randomness

theorem evalDist_uniform_discard {A B : Type} [SampleableType A] (next : ProbComp B) :
    (do let _ ← $ᵗ A; next) =ᵈ (next) :=
  OracleComp.EvalDistEq.bind_const _ _

/-- The randomizer base of a uniform hash output is a uniform randomizer. -/
theorem evalDist_randomizer :
    (randomizerBase <$> ($ᵗ HashOutput)) =ᵈ (Concrete.signingRandomness) := by
  have h1 : randomizerBase = readBack ∘ truncateHash := funext randomizerBase_eq
  rw [h1, Concrete.signingRandomness_eq]
  rw [show (readBack ∘ truncateHash) <$> ($ᵗ HashOutput : ProbComp HashOutput) =
    readBack <$> (truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)) from
      (comp_map _ _ _)]
  exact (EvalDistEq.map Rom.evalDist_truncate_uniformHashOutput readBack).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective readBack_bijective)

/-- A uniform table entry as the randomizer base gives the reference signer. -/
theorem evalDist_tableSign (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : leanXMSS.Security.SecretKey) (leafIndex : LeafIndex) (message : Message) (state : State) :
    (do
      let output ← ($ᵗ HashOutput : ProbComp HashOutput)
      (simulateQ (worldHandler hash) (liftM (tableSign (fun _ => output) secretKey leafIndex message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)).run state) =ᵈ
      ((simulateQ (worldHandler hash) (Concrete.precomputedCappedSign secretKey leafIndex message)).run state) := by
  unfold tableSign Concrete.precomputedCappedSign
  simp only [liftM_tableSignFrom]
  rw [worldHandler_sampling_bind]
  refine EvalDistEq.trans (EvalDistEq.of_eq ?_) (evalDist_randomizer.bind_left _)
  rw [bind_map_left]

end leanXMSS.Security.Seeded
end

end
