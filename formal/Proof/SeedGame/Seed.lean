module

public import Proof.SeedGame.Shape

section

@[expose] public section

/-!
# Eliminating the secrets

The real game draws the seed `S` and derives everything from it. Presampling every derivation of
`S` and the model's key generation, which queries only tweakable inputs, the rest of the real game
erases to the table game over the clean cache with the programmed derivations laid on top
(`evalDist_realFromSeed`). The keys' answer is `P` above a residual whose low 32 bytes are `SK.prf`;
`S` and the residual are independent of the clean game, and every laid entry names `S` or `SK.prf`,
so dropping them all costs at most one `2^-256` guess per expected seed-shaped query of the clean
game (`forgeAdvantage_le_clean`), each query stopped at the first that names either.
-/

open OracleComp OracleSpec ENNReal

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem run_progCache (seed : MasterSeed) (d : Derivations) :
    (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d) =
      (fun p => (p.1, overlay (progCache seed d) p.2)) <$>
        (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ := by
  conv_lhs => rw [← overlay_empty (progCache seed d)]
  exact OnlyQueries.run_overlay (honestRun_tweakable d).withQueryLog (E := progCache seed d)
    (fun x hx => progCache_tweakable hx) ∅

/-- The table game with the programmed derivations dropped from the cache. -/
noncomputable def cleanGame (adversary : leanXMSS.Generic.Security.Adversary) : ProbComp Bool := do
  let d ← drawDerivations
  let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
  (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
    (modelPublicKey d p.1) (modelSecretKey d p.1))).run' p.2

theorem mem_support_progCache {seed : MasterSeed} {d : Derivations}
    {p : (Digest × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅)) :
    (p.1, overlay (progCache seed d) p.2) ∈
      support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)) := by
  rw [run_progCache, support_map]
  exact ⟨p, hp, rfl⟩

/-- The real game from `S`: the table game over the clean cache with the programmed derivations of
`S` laid on top. -/
theorem evalDist_realFromSeed (adversary : leanXMSS.Generic.Security.Adversary) (seed : MasterSeed) :
    ((simulateQ romImpl (realFromSeed adversary seed)).run' ∅) =ᵈ
      (do
        let d ← drawDerivations
        let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
        (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
          (modelPublicKey d p.1) (modelSecretKey d p.1))).run' (overlay (progCache seed d) p.2)) := by
  refine (evalDist_presample_computation _ (liftM (preparation seed) : OracleComp OracleWorld _)
    ∅).trans ?_
  rw [lift_hash_romImpl]
  refine ((run_preparation seed).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro d
  rw [run_progCache, bind_map_left]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro p hp
  have h := prepared_of_mem seed d p.1 _ (mem_support_progCache hp)
  rw [StateT.run'_eq, StateT.run'_eq]
  exact ((erases_afterKeygen adversary h).evalDist_run _ le_rfl).map _

theorem honestRun_withResidual (d : Derivations) (residual : Residual) :
    honestRun (d.withResidual residual) = honestRun d := by
  simp only [honestRun, withResidual_parameter, withResidual_secret]

theorem modelSecretKey_withResidual (d : Derivations) (residual : Residual)
    (result : Digest × QueryLog HashSpec) :
    modelSecretKey (d.withResidual residual) result = modelSecretKey d result := by
  simp only [modelSecretKey, withResidual_parameter, withResidual_secret]

theorem modelPublicKey_withResidual (d : Derivations) (residual : Residual)
    (result : Digest × QueryLog HashSpec) :
    modelPublicKey (d.withResidual residual) result = modelPublicKey d result := by
  simp only [modelPublicKey, withResidual_parameter]

theorem agreeOutside_seeds (d : Derivations) (cache : QueryCache HashSpec)
    (seeds : MasterSeed × Residual) :
    AgreeOutside (fun input => SeedsHit input seeds)
      (overlay (progCache seeds.1 (d.withResidual seeds.2)) cache) cache := by
  have h := agreeOutside_overlay_progCache seeds.1 (d.withResidual seeds.2) cache
  rw [withResidual_prf] at h
  exact h

theorem prEvent_bind_le_add_tsum {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (p : β → Prop) (e : α → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let x ← f a}[p x] ≤ Pr{let x ← g a}[p x] + e a) :
    Pr{let x ← mx >>= f}[p x] ≤ Pr{let x ← mx >>= g}[p x] + ∑' a, Pr{let x ← mx}[x = a] * e a := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact (mul_le_mul' le_rfl (h a ha)).trans_eq (mul_add ..)
  · simp [(prEvent_eq_zero_of_not_mem_support _) ha]

/-- The clean game's expected seed-shaped queries after key generation, the table signer's and the
verification's included. -/
noncomputable def cleanSeedQueries (adversary : leanXMSS.Generic.Security.Adversary) : ℝ≥0∞ :=
  ∑' d, Pr{let x ← drawDerivations}[x = d] *
    ∑' p, Pr{let x ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅}[x = p] *
      expectedSimulatedQueryCount romImpl (hashBad SeedShape)
        (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d p.1)
          (modelSecretKey d p.1)) p.2

/-- **Eliminating both secrets**: at most the clean game, and one `2^-256` guess per expected
seed-shaped query of the clean game. -/
theorem forgeAdvantage_le_clean (adversary : leanXMSS.Generic.Security.Adversary) :
    leanXMSS.Generic.Security.forgeAdvantage adversary ≤
      Pr{let x ← cleanGame adversary}[x = true] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanSeedQueries adversary := by
  set H := fun d : Derivations => (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
  set G := fun (d : Derivations) (p : (Digest × QueryLog HashSpec) × QueryCache HashSpec) =>
    simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
      (modelPublicKey d p.1) (modelSecretKey d p.1))
  have hreal : ((simulateQ romImpl (taggedGame adversary)).run' ∅) =ᵈ
      (sampleMasterSeed >>= fun seed => drawDerivations >>= fun d => H d >>= fun p =>
        (G d p).run' (overlay (progCache seed d) p.2)) := by
    rw [taggedGame_eq, show leanXMSS.HashSig.sampleMasterSeed = sampleMasterSeed from rfl,
      run'_lift_sample_bind]
    exact EvalDistEq.bind_right _ fun seed => evalDist_realFromSeed adversary seed
  have hres : ∀ seed : MasterSeed, (drawDerivations >>= fun d => H d >>= fun p =>
      (G d p).run' (overlay (progCache seed d) p.2)) =ᵈ
      (drawDerivations >>= fun d => ($ᵗ Residual) >>= fun residual => H d >>= fun p =>
        (G d p).run' (overlay (progCache seed (d.withResidual residual)) p.2)) := by
    intro seed
    refine (evalDist_drawDerivations_residual _).trans (.of_eq ?_)
    refine bind_congr fun d => bind_congr fun residual => ?_
    simp only [H, G, honestRun_withResidual, modelSecretKey_withResidual,
      modelPublicKey_withResidual, withResidual_rnd]
  have hswap : (sampleMasterSeed >>= fun seed => drawDerivations >>= fun d =>
      ($ᵗ Residual) >>= fun residual => H d >>= fun p =>
        (G d p).run' (overlay (progCache seed (d.withResidual residual)) p.2)) =ᵈ
      (drawDerivations >>= fun d => H d >>= fun p => sampleSeeds >>= fun seeds =>
        (G d p).run' (overlay (progCache seeds.1 (d.withResidual seeds.2)) p.2)) := by
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun d => ?_
    refine (EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun p => .of_eq ?_
    simp only [sampleSeeds, bind_assoc, pure_bind]
  rw [forgeAdvantage_eq_tagged,
    (hreal.trans ((EvalDistEq.bind_right _ hres).trans hswap)).prEvent_eq (· = true)]
  calc _ ≤ Pr{let x ← cleanGame adversary}[x = true] +
        ∑' d, Pr{let x ← drawDerivations}[x = d] *
          ∑' p, Pr{let x ← H d}[x = p] *
            (1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * expectedSimulatedQueryCount romImpl (hashBad SeedShape)
              (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d p.1)
                (modelSecretKey d p.1)) p.2) :=
      prEvent_bind_le_add_tsum _ _ _ _ _ fun d _ =>
        prEvent_bind_le_add_tsum _ _ _ _ _ fun p _ =>
          probEvent_sampled_cache_change_le shapedGuessBound_seeds _ _ p.2
            (agreeOutside_seeds d p.2) _
    _ = _ := by
      rw [cleanSeedQueries, ← ENNReal.tsum_mul_left]
      refine congrArg _ (tsum_congr fun d => ?_)
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun p => by ring

end leanXMSS.Security.Bridge
end

end
