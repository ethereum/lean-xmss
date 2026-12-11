module

public import Proof.SeedGame.Program

section

@[expose] public section

/-!
# The honest preparation

The model's key generation over a derivation table computes every chain, leaf and node. After it,
the cache resolves each of these computations to the value the model's secret key stores.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-! ## Tweakable computations -/

theorem onlyQueries_query {S : HashInput → Prop} {x : HashInput} (hx : S x) :
    OnlyQueries S (Concrete.oracleHash x : OracleComp HashSpec HashOutput) := by
  change OnlyQueries S (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)
  rw [← bind_pure (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)]
  exact .query x hx _ fun a => .pure a

theorem tweakableHash_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hpayload : HonestPayloadLength payload.length) :
    OnlyQueries Tweakable (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) :=
  (onlyQueries_query ⟨parameter, domain, payload, hpayload, rfl⟩).bind fun _ => .pure _

theorem chainWalk_tweakable (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    OnlyQueries Tweakable (Concrete.chainWalk parameter index chain start steps value :
      OracleComp HashSpec Digest) := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [Concrete.chainWalk]
      refine ih.bind fun previous => ?_
      split
      · exact tweakableHash_tweakable _ _ _ (.inl (length_valueBytes _))
      · exact .pure _

theorem treeNode_tweakable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    OnlyQueries Tweakable (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      exact (OnlyQueries.sequenceFin fun chain => chainWalk_tweakable _ _ _ _ _ _).bind
        fun _ => tweakableHash_tweakable _ _ _ (.inr (.inr (length_leafPayload _)))
  | succ levels ih =>
      rw [Concrete.treeNode_succ_eq]
      refine (ih _).bind fun _ => (ih _).bind fun _ => ?_
      split
      · exact tweakableHash_tweakable _ _ _ (.inr (.inl (length_nodePayload _ _)))
      · exact .pure _

/-- `resolves_of_run` and `cache_le_of_run` on `HashSpec`, checked on an abstract computation. -/
theorem resolves_and_le_of_run {α : Type} (computation : OracleComp HashSpec α)
    (before : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 ∧ before ≤ result.2 :=
  ⟨resolves_of_run computation before result h, cache_le_of_run computation before result h⟩

end leanXMSS.Security.Bridge
end

end
