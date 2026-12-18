module

public import Proof.SeedGame.Resolution

section

@[expose] public section

/-!
# The prepared key is the model's key

Over a uniform derivation table, the parameter and the chain starts are uniform and independent,
and the model key built from the run equals the model's key generation.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-! ## Chain starts from a key's derivation -/

/-- The chain starts a key's derivation answer gives: chain `i` starts at its bits `160 i`. -/
def startsOf (output : HashOutput) : ChainIndex → Digest :=
  fun chain => output.extractLsb' (160 * chain.val) 160

theorem startsOf_injective : Function.Injective startsOf := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 160 * 80 := by unfold hashOutputBits at hj; omega
  have hc := congrArg (fun f => (f ⟨j / 160, by unfold numChains; omega⟩).getLsbD (j % 160)) h
  simp only [startsOf] at hc
  unfold digestBits at hc
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb'] at hc
  have h1 : j % 160 < 160 := Nat.mod_lt _ (by decide)
  have h2 : 160 * (j / 160) + j % 160 = j := Nat.div_add_mod j 160
  simpa [h1, h2] using hc

theorem card_starts : Fintype.card HashOutput = Fintype.card (ChainIndex → Digest) := by
  simp only [Fintype.card_bitVec, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_mul]
  congr 1
  unfold hashOutputBits digestBits numChains
  rfl

theorem startsOf_bijective : Function.Bijective startsOf :=
  (Fintype.bijective_iff_injective_and_card startsOf).mpr ⟨startsOf_injective, card_starts⟩

/-- The chain starts of a derivation table. -/
def secretsOf (outputs : LeafIndex → HashOutput) : LeafIndex → ChainIndex → Digest :=
  fun key => startsOf (outputs key)

theorem secret_eq (d : Derivations) : d.secret = secretsOf d.ots := by
  funext key chain
  exact secretOf_chains _ _

theorem secretsOf_bijective : Function.Bijective secretsOf :=
  (Equiv.arrowCongr (Equiv.refl LeafIndex) (Equiv.ofBijective startsOf startsOf_bijective)).bijective

/-! ## Samplers -/

theorem evalDist_bind_of_map {α β γ : Type} {s : ProbComp α} {t : ProbComp β} (f : α → β)
    (h : (f <$> s) =ᵈ t) (F : β → ProbComp γ) :
    (t >>= F) =ᵈ (s >>= fun a => F (f a)) :=
  (h.symm.bind_left F).trans (.of_eq (bind_map_left _ _ _))

theorem evalDist_samplePublicParameter : (Concrete.samplePublicParameter) =ᵈ ($ᵗ Digest) := by
  unfold Concrete.samplePublicParameter
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := Digest) _ _ p

theorem evalDist_samplePublicParameter_bind {γ : Type} (F : PublicParameter → ProbComp γ) :
    (Concrete.samplePublicParameter >>= F) =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= fun x => F (truncateHash x)) :=
  evalDist_bind_of_map truncateHash
    (Rom.evalDist_truncate_uniformHashOutput.trans evalDist_samplePublicParameter.symm) F

/-- The chain starts of uniform derivation outputs are uniform. -/
theorem evalDist_sampleSecret_bind {γ : Type} (F : (LeafIndex → ChainIndex → Digest) → ProbComp γ) :
    (Concrete.sampleSecret >>= F) =ᵈ (sampleOts >>= fun b => F (secretsOf b)) := by
  refine evalDist_bind_of_map secretsOf ?_ F
  let := otsSampleable
  let : SampleableType (LeafIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  rw [show sampleOts = $ᵗ (LeafIndex → HashOutput) from rfl]
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := LeafIndex → HashOutput) secretsOf_bijective
  have hsecret : Concrete.sampleSecret =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest)) := by
    unfold Concrete.sampleSecret
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      SampleableType.prEvent_uniformSample_inst_irrel (α := LeafIndex → ChainIndex → Digest) _ _ p
  exact h.trans hsecret.symm

theorem evalDist_drop_randomizers {γ : Type} (X : ProbComp γ) :
    (sampleRandomizerOutputs >>= fun _ => X) =ᵈ (X) :=
  OracleComp.EvalDistEq.bind_const _ _

/-! ## Logged runs from the empty cache -/

theorem evalDist_logged {α β : Type} (c : OracleComp HashSpec α)
    (G : α → QueryCache HashSpec → QueryCache HashSpec → ProbComp β) :
    ((simulateQ randomOracle c.withQueryLog).run ∅ >>= fun p => G p.1.1 (hashCacheOfLog p.1.2) p.2) =ᵈ
      ((simulateQ randomOracle c).run ∅ >>= fun p => G p.1 p.2 p.2) := by
  rw [← withQueryLog_run_forget c ∅, bind_map_left]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro p hp
  have hfinal := withQueryLog_finalCache c ∅ p hp
  rw [hashCacheOfLog, ← hfinal]

theorem run_lift_sample_bind {α β : Type} (c : ProbComp α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl ((liftM c : OracleComp OracleWorld α) >>= next)).run cache =
      c >>= fun a => (simulateQ romImpl (next a)).run cache := by
  rw [simulateQ_bind, StateT.run_bind]
  have h : simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ (unifFwdImpl HashSpec) c :=
    QueryImpl.simulateQ_add_liftM_left _ _ c
  rw [h, unifFwdImpl.simulateQ_run, bind_map_left]

theorem run_lift_hash_bind {α β : Type} (c : OracleComp HashSpec α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl ((liftM c : OracleComp OracleWorld α) >>= next)).run cache =
      (simulateQ randomOracle c).run cache >>= fun r => (simulateQ romImpl (next r.1)).run r.2 := by
  rw [simulateQ_bind, StateT.run_bind]
  have h : simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ randomOracle c :=
    QueryImpl.simulateQ_add_liftM_right _ _ c
  rw [h]

/-! ## The key distribution -/

/-- The game after key generation, on the model key a run of key generation gives. -/
noncomputable def keyCont {β : Type} (H : PublicKey → leanXMSS.Security.SecretKey → QueryCache HashSpec → ProbComp β)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (p : Digest × QueryCache HashSpec) : ProbComp β :=
  H ⟨p.1, parameter⟩ (Concrete.precomputedSecretKey parameter p.1 secret p.2) p.2

/-- The prepared model key over a uniform table has the model's key distribution. -/
theorem evalDist_keygen {β : Type} (H : PublicKey → leanXMSS.Security.SecretKey → QueryCache HashSpec → ProbComp β) :
    (drawDerivations >>= fun d => (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ >>= fun p =>
        H (modelPublicKey d p.1) (modelSecretKey d p.1) p.2) =ᵈ
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅ >>= fun k => H k.1.1 k.1.2 k.2) := by
  have hlogged : ∀ (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest),
      ((simulateQ randomOracle (Concrete.honestKeygen parameter secret :
          OracleComp HashSpec Digest).withQueryLog).run ∅ >>= fun r =>
        H ⟨r.1.1, parameter⟩ (Concrete.precomputedSecretKey parameter r.1.1 secret
          (hashCacheOfLog r.1.2)) r.2) =ᵈ
      ((simulateQ randomOracle (Concrete.honestKeygen parameter secret :
          OracleComp HashSpec Digest)).run ∅ >>= keyCont H parameter secret) :=
    fun parameter secret => evalDist_logged _
      fun (res : Digest) cacheOfLog cache =>
      H ⟨res, parameter⟩ (Concrete.precomputedSecretKey parameter res secret cacheOfLog) cache
  have hleft : ∀ d : Derivations, ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅ >>= fun p =>
      H (modelPublicKey d p.1) (modelSecretKey d p.1) p.2) =ᵈ
        ((simulateQ randomOracle (honestRun d)).run ∅ >>= keyCont H d.parameter d.secret) :=
    fun d => hlogged d.parameter d.secret
  refine (EvalDistEq.bind_right _ hleft).trans ?_
  unfold Concrete.precomputedKeygen
  simp only [run_lift_sample_bind, run_lift_hash_bind, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind]
  refine EvalDistEq.trans ?_ (evalDist_samplePublicParameter_bind _).symm
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro param
  refine EvalDistEq.trans ?_ (evalDist_sampleSecret_bind _).symm
  apply EvalDistEq.bind_right
  intro ots
  simp only [honestRun, Derivations.parameter, secret_eq]
  exact (evalDist_drop_randomizers _).trans (hlogged _ _).symm

end leanXMSS.Security.Bridge
end

end
