module

public import Proof.Own.Model
public import Proof.SeedGame.Count

section

@[expose] public section

/-!
# The adversary's own count, from the statement to the model

The translated, memoized adversary makes no more hash calls of its own than the statement's: the
translation forwards each hash query once, tagged, and memoization forwards every base query once. Both
secrets eliminated at once (`forgeAdvantage_le_clean`), the clean game's expected seed-shaped queries
are the model adversary's and the verification's (`cleanSeedQueries_le`), and lane 2 pays for the
adversary's (`concreteScheme_security`): the bound at the adversary's own count
(`romAdversaryBound`, `leanXMSS_security`).
-/

open OracleComp OracleSpec ENNReal

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-- Memoization forwards each base query once and adds none. -/
theorem memoize_own {ι : Type} {base : OracleSpec ι} {Request Answer : Type} [DecidableEq Request]
    (p : ι → Prop) [DecidablePred p] {α : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    ∀ (n : ℕ) (cache : QueryCache (Request →ₒ Answer)), IsQueryBoundP computation (OnWorld p) n →
      IsQueryBoundP (memoize computation cache) (OnWorld p) n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro n cache _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n cache h
      rw [isQueryBoundP_query_bind_iff] at h
      cases input with
      | inl input =>
          rw [memoize_base, isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun answer => ih answer _ cache (h.2 answer)⟩
      | inr request =>
          rw [memoize_request]
          have hnext := fun answer => h.2 answer
          rw [ite_eq_right (not_onWorld_inr p request)] at hnext
          split
          · exact ih _ n cache (hnext _)
          · rw [isQueryBoundP_query_bind_iff, ite_eq_right (not_onWorld_inr p request)]
            exact ⟨Or.inl (not_onWorld_inr p request), fun answer => ih answer n _ (hnext answer)⟩

/-- A query of the statement's world to either hash. -/
def IsGenericHashQuery : leanXMSS.Generic.OracleWorld.Domain → Prop := fun input => input matches .inr _

instance : DecidablePred IsGenericHashQuery := fun input => by
  unfold IsGenericHashQuery; infer_instance

/-- The translation forwards each hash query once, tagged, and adds none. -/
theorem adversaryImpl_own {α : Type}
    (computation : OracleComp (leanXMSS.Generic.OracleWorld + leanXMSS.Generic.SigningOracleSpec) α) :
    ∀ n : ℕ, IsQueryBoundP computation (OnWorld IsGenericHashQuery) n →
      IsQueryBoundP (simulateQ adversaryImpl computation) (OnWorld IsWorldHashQuery) n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro n _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n h
      rw [isQueryBoundP_query_bind_iff] at h
      rw [simulateQ_query_bind]
      rcases input with (k | x | y) | request
      · change IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query (.inl (.inl k))) >>= fun u =>
          simulateQ adversaryImpl (next u)) _ n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [OnWorld, IsWorldHashQuery]), fun answer => by
          simpa [OnWorld, IsWorldHashQuery, IsGenericHashQuery] using ih answer _ (h.2 answer)⟩
      · change IsQueryBoundP ((keccakAnswer <$>
          liftM ((OracleWorld + SigningSpec).query (.inl (.inr (keccakTag ++ x))))) >>= fun u =>
            simulateQ adversaryImpl (next u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
        exact ⟨by simpa [OnWorld, IsWorldHashQuery, IsGenericHashQuery] using h.1, fun answer => by
          simpa [OnWorld, IsWorldHashQuery, IsGenericHashQuery] using ih _ _ (h.2 (keccakAnswer answer))⟩
      · change IsQueryBoundP ((xofAnswer <$>
          liftM ((OracleWorld + SigningSpec).query (.inl (.inr (xofTag ++ y))))) >>= fun u =>
            simulateQ adversaryImpl (next u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
        exact ⟨by simpa [OnWorld, IsWorldHashQuery, IsGenericHashQuery] using h.1, fun answer => by
          simpa [OnWorld, IsWorldHashQuery, IsGenericHashQuery] using ih _ _ (h.2 (xofAnswer answer))⟩
      · change IsQueryBoundP ((Option.map (toRealSig request.leafIndex) <$>
          liftM ((OracleWorld + SigningSpec).query (.inr (toModelReq request)))) >>= fun u =>
            simulateQ adversaryImpl (next u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff,
          ite_eq_right (not_onWorld_inr _ _)]
        have hnext := fun answer => h.2 answer
        rw [ite_eq_right (not_onWorld_inr _ _)] at hnext
        exact ⟨Or.inl (not_onWorld_inr _ _), fun answer => by
          simpa only [Function.comp_apply, pure_bind] using ih _ n (hnext _)⟩

theorem realOwn_iff (t : (leanXMSS.Generic.OracleWorld + leanXMSS.Generic.SigningOracleSpec).Domain) :
    (t matches .inl (.inr _)) = true ↔ OnWorld IsGenericHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [OnWorld, IsGenericHashQuery]

/-- The model adversary's own hash calls are at most the statement adversary's. -/
theorem modelAdversary_own (adversary : leanXMSS.Generic.Security.Adversary) (q : Nat)
    (hadv : leanXMSS.Generic.Security.AdversaryHashQueryBound adversary q) :
    OwnHashBound (modelAdversary adversary) q := by
  intro publicKey
  refine (isQueryBoundP_congr_pred isAdvHashAction_iff).mpr ?_
  refine memoize_own IsWorldHashQuery _ q ∅ ?_
  change IsQueryBoundP (toModelForgery <$> simulateQ adversaryImpl (adversary.main (toRealPk publicKey))) _ q
  rw [isQueryBoundP_map_iff]
  exact adversaryImpl_own _ q ((isQueryBoundP_congr_pred realOwn_iff).mp (hadv _))

/-! ## The bound -/

/-- The model's signer, run on a request, is the unlogged source adversary's. -/
theorem runWorldSigning_eq_source (publicKey : PublicKey) (secretKey : SecretKey) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    runWorldSigning (fun request => Concrete.scheme.sign secretKey request.leafIndex request.message)
        computation =
      simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) computation := by
  unfold runWorldSigning
  congr 1
  funext input
  rcases input with _ | _ <;> rfl

/-- The seed-shaped queries are off the model's tweakable and digest inputs. -/
theorem offTweakable_seedShape : OffTweakable (hashBad SeedShape) :=
  ⟨fun _ => id, not_seedShape_tweakableHashInput, not_seedShape_encodingHashInput⟩

/-- **The bound at the adversary's own count**: the model's `(2q + ownModelSlack) / 2^160` (both lanes,
lane 2 paying for the adversary's guesses of the seeds), and the verification's seed-shaped queries,
at most `verifyHashCalls` guesses over `2^256`. -/
noncomputable def romAdversaryBound (q : Nat) : ℝ≥0∞ :=
  ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 160 : Nat) : ℝ≥0∞) +
    (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞)

/-- **leanXMSS at the adversary's own hash calls**, for every own count `q`, in the random-oracle
model: at most `romAdversaryBound q`. -/
theorem leanXMSS_security (q : Nat) (adversary : leanXMSS.Generic.Security.Adversary)
    (hadv : leanXMSS.Generic.Security.AdversaryHashQueryBound adversary q) :
    leanXMSS.Generic.Security.forgeAdvantage adversary ≤ romAdversaryBound q := by
  by_cases hq : q < 2 ^ 159
  · have hmodel := concreteScheme_security q (modelAdversary adversary)
      (modelAdversary_own adversary q hadv) hq (hashBad SeedShape) offTweakable_seedShape
    have hterm : ∀ keyResult, extraTerm (hashBad SeedShape) (modelAdversary adversary) keyResult =
        modelSeedQueries (modelAdversary adversary) keyResult := fun keyResult => by
      rw [extraTerm, modelSeedQueries, runWorldSigning_eq_source keyResult.1.1]
    simp only [hterm] at hmodel
    set E := ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
      modelSeedQueries (modelAdversary adversary) keyResult
    calc leanXMSS.Generic.Security.forgeAdvantage adversary
        ≤ Pr{let x ← cleanGame adversary}[x = true] +
          1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanSeedQueries adversary := forgeAdvantage_le_clean adversary
      _ ≤ Pr{let x ← refGame adversary}[x = true] +
          1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * (E + verifyHashCalls) :=
        add_le_add (cleanGame_le_ref adversary) (mul_le_mul' le_rfl (cleanSeedQueries_le adversary))
      _ = (forgeAdvantage Concrete.scheme (modelAdversary adversary) + E / ((2 ^ 256 : Nat) : ℝ≥0∞)) +
          (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
        rw [refGame_eq, mul_add, add_assoc]
        simp only [div_eq_mul_inv, one_mul, mul_comm]
      _ ≤ romAdversaryBound q := add_le_add hmodel le_rfl
  · calc leanXMSS.Generic.Security.forgeAdvantage adversary ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 160 : Nat) : ℝ≥0∞) / ((2 ^ 160 : Nat) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 160 : Nat) : ℝ≥0∞) :=
        ENNReal.div_le_div (by exact_mod_cast (show 2 ^ 160 ≤ 2 * q + ownModelSlack by omega)) le_rfl
      _ ≤ romAdversaryBound q := le_self_add

end leanXMSS.Security.Bridge
end

end
