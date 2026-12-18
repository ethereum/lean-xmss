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

/-! ## The model key over a table -/

/-- The chain starts: chain `i` of key `idx` is bytes `20 i` to `20 i + 19` of the key's
derivation, as the real signer reads them. -/
def Derivations.secret (d : Derivations) : LeafIndex → ChainIndex → Digest :=
  fun index chain =>
    leanXMSS.HashSig.secretOf chain.val (leanXMSS.HashSig.xofPrefix .chains (xofAnswer (d.ots index)))

/-- The model's key generation with the table's secrets. -/
noncomputable def honestRun (d : Derivations) : OracleComp HashSpec Digest :=
  Concrete.honestKeygen d.parameter d.secret

/-- The model key a logged run of `honestRun` gives. -/
noncomputable def modelSecretKey (d : Derivations) (result : Digest × QueryLog HashSpec) :
    leanXMSS.Security.SecretKey :=
  Concrete.precomputedSecretKey d.parameter result.1 d.secret (hashCacheOfLog result.2)

def modelPublicKey (d : Derivations) (result : Digest × QueryLog HashSpec) : PublicKey :=
  ⟨result.1, d.parameter⟩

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

theorem honestRun_tweakable (d : Derivations) : OnlyQueries Tweakable (honestRun d) := by
  unfold honestRun Concrete.honestKeygen
  exact treeNode_tweakable _ _ _ _

/-! ## The prepared cache -/

/-- `cache` is the cache after the logged run of `honestRun d` with result `result` from the
programmed cache of `seed`. -/
structure Prepared (seed : MasterSeed) (d : Derivations)
    (result : Digest × QueryLog HashSpec)
    (cache : QueryCache HashSpec) : Prop where
  resolves : Resolves cache (honestRun d) result.1
  prog_le : progCache seed d ≤ cache
  log_agree : ∀ x, Tweakable x → hashCacheOfLog result.2 x = cache x

/-- `resolves_of_run` and `cache_le_of_run` on `HashSpec`, checked on an abstract computation: they
take `HashInput →ₒ HashOutput`, and on `honestRun d` the kernel would unfold its `support` to match. -/
theorem resolves_and_le_of_run {α : Type} (computation : OracleComp HashSpec α)
    (before : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 ∧ before ≤ result.2 :=
  ⟨resolves_of_run computation before result h, cache_le_of_run computation before result h⟩

theorem prepared_of_mem (seed : MasterSeed) (d : Derivations)
    (result : Digest × QueryLog HashSpec)
    (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d))) :
    Prepared seed d result cache where
  resolves := by
    have h : (result.1, cache) ∈ support ((simulateQ randomOracle (honestRun d)).run (progCache seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).1
  prog_le := by
    have h : (result.1, cache) ∈ support ((simulateQ randomOracle (honestRun d)).run (progCache seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).2
  log_agree := by
    intro x hx
    have hfinal := withQueryLog_finalCache _ _ _ hmem
    simp only at hfinal
    rw [hfinal, hashCacheOfLog]
    exact extendHashCacheWithLog_congr _ (progCache_tweakable hx).symm

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

/-- A tweakable computation the cache resolves replays from the log to the same value. -/
theorem replay_eq (h : Prepared seed d result cache) {α : Type} {c : OracleComp HashSpec α}
    (hc : OnlyQueries Tweakable c) {v : α} (hv : Resolves cache c v) :
    evalWithAnswerFn (Concrete.replayHash (hashCacheOfLog result.2)) c = v := by
  apply (Resolves.congr hv hc (fun x hx => h.log_agree x hx)).eval
  intro x a hx
  simp [Concrete.replayHash, hx]

end Prepared

end leanXMSS.Security.Bridge
end

end
