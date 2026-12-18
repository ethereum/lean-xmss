module

public import Proof.SeedGame.Game

section

@[expose] public section

/-!
# From the real experiment to the table game

The real game from the seed `S` (`realFromSeed`). Presampling every derivation and the model's key
generation before it changes nothing (`preparation`, `run_preparation`); afterwards the real key
generation is cached and the rest of the real game erases to the model's game with the table signer
(`erases_afterKeygen`).
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-- The model's key generation over the table, after programming the derivations. -/
noncomputable def preparation (seed : MasterSeed) :
    OracleComp HashSpec (Derivations × (Digest ×
      QueryLog HashSpec)) := do
  let d ← programDerivations seed
  let result ← (honestRun d).withQueryLog
  return (d, result)

theorem run_preparation (seed : MasterSeed) :
    ((simulateQ randomOracle (preparation seed)).run ∅) =ᵈ
      (do
        let d ← drawDerivations
        let r ← (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)
        pure ((d, r.1), r.2)) := by
  unfold preparation
  rw [simulateQ_bind, StateT.run_bind]
  refine (evalDist_programDerivations_draw seed _).trans (.of_eq ?_)
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

/-- The real game from the seed `S`. -/
noncomputable def realFromSeed (adversary : leanXMSS.Generic.Security.Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool :=
  (liftM (realKeygen seed) : OracleComp OracleWorld _) >>= fun keys =>
    realRest adversary keys.1 keys.2

theorem erases_afterKeygen (adversary : leanXMSS.Generic.Security.Adversary) {seed : MasterSeed}
    {d : Derivations} {result : Digest × QueryLog HashSpec} {cache : QueryCache HashSpec}
    (h : Prepared seed d result cache) :
    Erases (worldKnown cache) (realFromSeed adversary seed)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d result)
        (modelSecretKey d result)) :=
  (erases_pure_of_resolves (computation := realKeygen seed) h.realKeygen).lift_hash.bind_known _ _
    (h.erases_rest adversary)

theorem lift_hash_romImpl {α : Type} (c : OracleComp HashSpec α) :
    simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ randomOracle c :=
  QueryImpl.simulateQ_add_liftM_right _ _ c

end leanXMSS.Security.Bridge
end

end
