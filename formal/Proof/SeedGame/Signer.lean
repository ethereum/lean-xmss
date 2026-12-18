module

public import Proof.SeedGame.Reference

section

@[expose] public section

/-!
# The real signer

Under the prepared cache the real signer is the model's table signer: it derives the same randomizer
base, makes the same trials, and everything it recomputes after a codeword (the chains and the path)
is cached, so it erases to the stored values.
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem xor_one_lt {n k : Nat} (hn : n < 2 ^ k) (hk : 1 ≤ k) : Nat.xor n 1 < 2 ^ k :=
  Nat.xor_lt_two_pow hn (Nat.one_lt_two_pow (by omega))

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem realPath (h : Prepared seed d result cache) (index : LeafIndex) :
    Resolves cache (simulateQ tagHash (leanXMSS.Generic.KeyGenerationAndSigning.treePathWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) d.parameter seed index))
      (fun level => (modelSecretKey d result).treeValue level.castSucc
        (Concrete.authenticationPathNode index level)) := by
  unfold leanXMSS.Generic.KeyGenerationAndSigning.treePathWithHash
  rw [tag_sequenceFin]
  refine Resolves.sequenceFin fun level => ?_
  have hlevel : level.val < 32 := level.isLt
  have hb : index.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 32 - level.val + level.val = 32 by omega]
    exact lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight])
  exact h.realNode level.val (by omega) _ (xor_one_lt hb (by omega))

theorem erases_otsSignFrom (h : Prepared seed d result cache) (index : LeafIndex) (message : Message)
    (base : Randomness)
    (K : Option (leanXMSS.HashSig.Randomizer × (leanXMSS.Generic.ChainIndex → leanXMSS.HashSig.Digest)) →
      OracleComp HashSpec (Option leanXMSS.Generic.Signature))
    (hnone : K none = pure none)
    (hsome : ∀ (randomness : Randomness) (encoding : Encoding),
      Resolves cache (K (some (randomness, fun chain =>
          (modelSecretKey d result).chainValue index chain (encoding chain))))
        (some (toRealSig index
          (Concrete.precomputedSignWithEncoding (modelSecretKey d result) index randomness encoding))))
    (attempts trial : Nat) :
    Erases cache (simulateQ tagHash (leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) d.parameter result.1 index seed message base
          attempts trial) >>= K)
      (Option.map (toRealSig index) <$> (tableSignFrom base (modelSecretKey d result) index message
        attempts trial : OracleComp HashSpec (Option Signature))) := by
  induction attempts generalizing trial with
  | zero =>
      simp only [leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom,
        simulateQ_pure, pure_bind, hnone, map_pure, Option.map_none]
      exact .pure _
  | succ attempts ih =>
      rw [leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom]
      simp only [Concrete.precomputedSignAttempt, simulateQ_bind, bind_assoc, map_bind,
        tag_messageDigest]
      refine (Erases.refl cache _).bind _ _ fun digest => ?_
      rw [decode_eq]
      cases hdec : TargetSum.decodeDigest digest with
      | none =>
          simp only [pure_bind]
          exact ih (trial + 1)
      | some encoding =>
          simp only [pure_bind, map_pure, bind_assoc, simulateQ_bind, simulateQ_pure]
          apply erases_pure_of_resolves
          refine ((otsSecrets_resolves seed d index).mono h.prog_le).bind ?_
          rw [tag_sequenceFin]
          refine (Resolves.sequenceFin (v := fun chain =>
            (modelSecretKey d result).chainValue index chain (encoding chain)) fun chain => ?_).bind ?_
          · rw [tag_chainWalk]
            exact h.chain index chain (encoding chain)
          · exact hsome _ encoding

/-- The real signer erases to the table signer, its signatures translated. -/
theorem erases_sign (h : Prepared seed d result cache) (index : LeafIndex) (message : Message) :
    Erases cache (simulateQ tagHash (leanXMSS.Generic.KeyGenerationAndSigning.signWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) ⟨seed, d.parameter, d.prf, result.1⟩ index
          message))
      (Option.map (toRealSig index) <$> (tableSign d.rnd (modelSecretKey d result) index message :
        OracleComp HashSpec (Option Signature))) := by
  rw [leanXMSS.Generic.KeyGenerationAndSigning.signWithHash,
    ite_eq_right (leanXMSS.Generic.fullTree_not_pruned index)]
  simp only [leanXMSS.Generic.KeyGenerationAndSigning.otsSignWithHash,
    leanXMSS.Generic.KeyGenerationAndSigning.randomizerBaseWithHash, simulateQ_bind,
    tag_oracleHash, bind_map_left, bind_assoc, pure_bind]
  unfold tableSign
  have hR0 : cache (rndInput d.parameter d.prf ⟨index, message⟩) = some (d.rnd ⟨index, message⟩) :=
    h.prog_le (progCache_rnd seed d ⟨index, message⟩)
  change Erases cache (liftM (HashSpec.query (rndInput d.parameter d.prf ⟨index, message⟩)) >>= _) _
  refine .skip _ _ hR0 _ _ ?_
  refine erases_otsSignFrom h index message _ _ ?_ ?_ signingAttemptLimit 0
  · rfl
  · intro randomness encoding
    simp only [simulateQ_bind, simulateQ_pure]
    exact (h.realPath index).bind (.pure _)

end Prepared

end leanXMSS.Security.Bridge
end

end
