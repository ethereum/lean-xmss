module

public import Proof.Correctness.Rom
public import Proof.Correctness.Fixed
public import Proof.Spec.Eager
public import Model.Correctness

@[expose] public section

/-!
# Correctness over the random permutation

Under a fixed permutation the scheme is the scheme over fixed hashes (`simulate_fixed_keygen`, …),
so a signature that the signer returns verifies (`Gen.verify_signTries`), and the correctness game
rejects only when the signer returns nothing. The game of `failScheme`, against the adversary of the
correctness game, is won exactly then (`forgeryGame_failScheme`); over the random permutation it is
won with probability at most `(q + Vc) · δ + Q² / 2^509` (`advantageAtMost_of_romBoundAdv`), so the
correctness game rejects at most as often (`correct_of_delta`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Correctness

open Model Transfer Transfer.SufCma Spec Spec.Gen Calls HashSig Generic

/-! ### The sponges under a fixed permutation -/

theorem MonadMap.absorbWith {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M]
    [LawfulMonad M'] (φ : Gen.MonadMap M M') (π : KeccakState → M KeccakState) (first : UInt8) :
    ∀ n s d, φ.app (Keccak.absorbWith π first n s d) =
      Keccak.absorbWith (fun x ↦ φ.app (π x)) first n s d
  | 0, _, _ => rfl
  | n + 1, s, d => by
    simp only [Keccak.absorbWith, φ.app_bind, Keccak.absorbBlockWith, MonadMap.absorbWith φ π first n]

theorem MonadMap.keccak256With {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M]
    [LawfulMonad M'] (φ : Gen.MonadMap M M') (π : KeccakState → M KeccakState) (d : Bytes) :
    φ.app (Keccak.keccak256With π d) = Keccak.keccak256With (fun x ↦ φ.app (π x)) d := by
  simp only [Keccak.keccak256With, φ.app_bind, φ.app_pure, MonadMap.absorbWith]

theorem MonadMap.squeezeWith {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M]
    [LawfulMonad M'] (φ : Gen.MonadMap M M') (π : KeccakState → M KeccakState) :
    ∀ more s, φ.app (Keccak.squeezeWith π more s) =
      Keccak.squeezeWith (fun x ↦ φ.app (π x)) more s
  | 0, _ => φ.app_pure _
  | more + 1, s => by
    simp only [Keccak.squeezeWith, φ.app_bind, φ.app_pure, MonadMap.squeezeWith φ π more]

theorem MonadMap.shake256With {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M]
    [LawfulMonad M'] (φ : Gen.MonadMap M M') (π : KeccakState → M KeccakState) (d : Bytes)
    (L : ℕ) :
    φ.app (Keccak.shake256With π d L) = Keccak.shake256With (fun x ↦ φ.app (π x)) d L := by
  simp only [Keccak.shake256With, φ.app_bind, φ.app_pure, MonadMap.absorbWith, MonadMap.squeezeWith]

/-- Keccak-256 under a fixed permutation. -/
def keccakOf (σ : Equiv.Perm KeccakState) (d : Bytes) : Id Bytes :=
  Keccak.digestBytes (Keccak.keccak256With (m := Id) (fun s ↦ pure (σ s)) d).run

/-- SHAKE256 under a fixed permutation, read to a call's length. -/
def shakeOf (σ : Equiv.Perm KeccakState) (d : Bytes) (k : XofRead) : Id Bytes :=
  (Keccak.shake256With (m := Id) (fun s ↦ pure (σ s)) d k.bytes).run.toList

theorem keccakOf_length (σ : Equiv.Perm KeccakState) (d : Bytes) : N ≤ (keccakOf σ d).run.length := by
  change N ≤ (Keccak.digestBytes _).length
  rw [digestBytes_length]
  decide

theorem shakeOf_length (σ : Equiv.Perm KeccakState) (d : Bytes) (k : XofRead) :
    (shakeOf σ d k).run.length = k.bytes :=
  Vector.length_toList

theorem fixed_permutation (σ : Equiv.Perm KeccakState) :
    (fun x ↦ (simulateMap (permutationImpl σ)).app (queryPermutation x)) =
      fun x ↦ (pureMap ProbComp).app (pure (σ x) : Id KeccakState) := by
  funext x
  change simulateQ (permutationImpl σ) (queryPermutation x) = _
  rw [queryPermutation, simulateQ_spec_query]
  rfl

theorem simulate_keccak (σ : Equiv.Perm KeccakState) (d : Bytes) :
    simulateQ (permutationImpl σ) (keccak256 d) = (pureMap ProbComp).app (keccakOf σ d) := by
  rw [Spec.keccak256, simulateQ_map]
  change Keccak.digestBytes <$> (simulateMap (permutationImpl σ)).app
    (Keccak.keccak256With queryPermutation d) = _
  rw [MonadMap.keccak256With, fixed_permutation, ← MonadMap.keccak256With (pureMap ProbComp)]
  rfl

theorem simulate_shake (σ : Equiv.Perm KeccakState) (d : Bytes) (k : XofRead) :
    simulateQ (permutationImpl σ) (shake d k) = (pureMap ProbComp).app (shakeOf σ d k) := by
  rw [shake, Spec.shake256, simulateQ_map]
  change Vector.toList <$> (simulateMap (permutationImpl σ)).app
    (Keccak.shake256With queryPermutation d k.bytes) = _
  rw [MonadMap.shake256With, fixed_permutation, ← MonadMap.shake256With (pureMap ProbComp)]
  rfl

theorem simulate_fixed_kh (σ : Equiv.Perm KeccakState) :
    (fun d ↦ simulateQ (permutationImpl σ) (keccak256 d)) =
      fun d ↦ (pureMap ProbComp).app (keccakOf σ d) :=
  funext (simulate_keccak σ)

theorem simulate_fixed_sh (σ : Equiv.Perm KeccakState) :
    (fun d k ↦ simulateQ (permutationImpl σ) (shake d k)) =
      fun d k ↦ (pureMap ProbComp).app (shakeOf σ d k) :=
  funext fun d ↦ funext (simulate_shake σ d)

theorem simulate_fixed_keygen (σ : Equiv.Perm KeccakState) (seed : Bytes) (first last : ℕ) :
    simulateQ (permutationImpl σ) (Spec.keygen seed first last) =
      pure (keygen (keccakOf σ) (shakeOf σ) first last seed).run := by
  rw [keygen_eq]
  refine ((simulateMap (permutationImpl σ)).keygen keccak256 shake first last seed).trans ?_
  change keygen (fun d ↦ simulateQ (permutationImpl σ) (keccak256 d))
    (fun d k ↦ simulateQ (permutationImpl σ) (shake d k)) first last seed = _
  rw [simulate_fixed_kh, simulate_fixed_sh]
  exact ((pureMap ProbComp).keygen (keccakOf σ) (shakeOf σ) first last seed).symm

theorem simulate_fixed_signTries (σ : Equiv.Perm KeccakState) (sk : Spec.SecretKey) (e : ℕ) (m : Bytes) :
    simulateQ (permutationImpl σ) (Spec.signTries sk e m) =
      pure (signTries (keccakOf σ) (shakeOf σ) sk e m).run := by
  rw [signTries_eq]
  refine ((simulateMap (permutationImpl σ)).signTries keccak256 shake sk e m).trans ?_
  change signTries (fun d ↦ simulateQ (permutationImpl σ) (keccak256 d))
    (fun d k ↦ simulateQ (permutationImpl σ) (shake d k)) sk e m = _
  rw [simulate_fixed_kh, simulate_fixed_sh]
  exact ((pureMap ProbComp).signTries (keccakOf σ) (shakeOf σ) sk e m).symm

theorem simulate_fixed_verify (σ : Equiv.Perm KeccakState) (pk : Bytes) (e : ℕ) (m sig : Bytes) :
    simulateQ (permutationImpl σ) (Spec.verify pk e m sig) =
      pure (verify (keccakOf σ) pk e m sig).run := by
  rw [verify_eq]
  refine ((simulateMap (permutationImpl σ)).verify keccak256 pk e m sig).trans ?_
  change verify (fun d ↦ simulateQ (permutationImpl σ) (keccak256 d)) pk e m sig = _
  rw [simulate_fixed_kh]
  exact ((pureMap ProbComp).verify (keccakOf σ) pk e m sig).symm

/-! ### The two games under a fixed permutation -/

/-- The signer's result under a fixed permutation, for a seed, a leaf range, a leaf index and a message. -/
def fixedSign (σ : Equiv.Perm KeccakState)
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    Option Bytes :=
  (signTries (keccakOf σ) (shakeOf σ)
    (keygen (keccakOf σ) (shakeOf σ) f.2.1.first f.2.1.last f.1.toList).run.2 f.2.2.1.val
    f.2.2.2.toList).run.1

theorem correctnessGame_fixed (σ : Equiv.Perm KeccakState)
    (A : OracleComp RandomPermutationOracles
      (Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN)) :
    simulateQ (permutationImpl σ) (correctnessGame scheme A) =
      simulateQ (permutationImpl σ) A >>= fun f ↦ pure (match fixedSign σ f with
        | some sig =>
          (verify (keccakOf σ) (keygen (keccakOf σ) (shakeOf σ) f.2.1.first f.2.1.last f.1.toList).run.1
            f.2.2.1.val f.2.2.2.toList sig).run
        | none => false) := by
  unfold correctnessGame
  simp only [simulateQ_bind]
  refine bind_congr fun f ↦ ?_
  obtain ⟨seed, r, e, m⟩ := f
  change simulateQ (permutationImpl σ) (Spec.keygen seed.toList r.first r.last) >>= _ = _
  rw [simulate_fixed_keygen, pure_bind]
  unfold fixedSign
  dsimp only
  generalize (keygen (keccakOf σ) (shakeOf σ) r.first r.last seed.toList).run = keys
  rcases keys with ⟨pk, sk⟩
  dsimp only
  change simulateQ (permutationImpl σ) (Spec.sign sk e.val m.toList) >>= _ = _
  rw [← signTries_fst, simulateQ_map, simulate_fixed_signTries, map_pure, pure_bind]
  generalize (signTries (keccakOf σ) (shakeOf σ) sk e.val m.toList).run = res
  rcases res with ⟨_ | sig, t⟩
  · rfl
  · exact simulate_fixed_verify σ _ _ _ _

theorem signFails_fixed (σ : Equiv.Perm KeccakState)
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) (hf : f.2.1.contains f.2.2.1) :
    simulateQ (permutationImpl σ) (simulateQ overPi (signFails f)) =
      pure (fixedSign σ f).isNone := by
  rw [signFails, ite_eq_left hf, simulateQ_map, simulateQ_bind, simulate_keygen]
  simp only [simulate_signTries]
  rw [simulateQ_map, simulateQ_bind, simulate_fixed_keygen, pure_bind, simulate_fixed_signTries,
    map_pure]
  rfl

/-! ### The adversary of the correctness game in the game of `failScheme` -/

/-- An adversary without a signing oracle as one that does not use it. -/
def embedImpl : QueryImpl RandomPermutationOracles
    (OracleComp (RandomPermutationOracles + (Unit →ₒ Unit))) :=
  fun t ↦ liftM ((RandomPermutationOracles + (Unit →ₒ Unit)).query (.inl t))

theorem run_embed {α : Type} (sign : Unit → OracleComp RandomPermutationOracles Unit)
    (A : OracleComp RandomPermutationOracles α) :
    (simulateQ (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging sign) (simulateQ embedImpl A)).run = (fun a ↦ (a, [])) <$> A := by
  induction A using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
    simp only [embedImpl, simulateQ_spec_query, WriterT.run_bind', ih]
    have h : ((QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp RandomPermutationOracles)) +
          QueryImpl.withLogging sign) (Sum.inl t)).run =
        (fun u ↦ (u, (∅ : QueryLog (Unit →ₒ Unit)))) <$>
          (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _) := rfl
    rw [h, bind_map_left, map_bind]
    refine bind_congr fun u ↦ ?_
    simp

/-- The game of `failScheme` against the adversary of the correctness game. -/
theorem forgeryGame_failScheme
    (A : OracleComp RandomPermutationOracles
      (Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN)) :
    SufCma.forgeryGame failOver (fun _ ↦ simulateQ embedImpl A) =
      A >>= fun f ↦ simulateQ overPi (signFails f) := by
  unfold SufCma.forgeryGame
  simp only [SchemeWithTwoHashes.overPermutation, failScheme, simulateQ_pure, pure_bind, run_embed,
    bind_map_left, Bool.true_and, bind_pure]
  rfl

/-- The game of `failScheme` over the random permutation: won with probability at most
`(q + Vc) · δ + Q² / 2^509`. -/
theorem failGame_le (δ : ℝ≥0∞) (hδ : rho ^ 2 ^ 31 ≤ δ) (q : ℕ)
    (A : OracleComp RandomPermutationOracles
      (Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN))
    (hA : QueryCostAtMost A permutationCallCost q) :
    Pr{let b ← runWithRandomPermutation (A >>= fun f ↦
        simulateQ overPi (signFails f))}[b = true] ≤
      ((q + Vc : ℕ) : ℝ≥0∞) * δ + ((0 + (q + 0 * 0) + Vc : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  have h := advantageAtMost_of_romBoundAdv keccakReading xofReadingOf failScheme
    (romBoundAdv_failScheme δ hδ)
    (fun _ ↦ (by
      show QueryCostAtMost (simulateQ overPi (pure ((), ()))) _ 0
      rw [simulateQ_pure]
      exact isWeightBound_pure _ _ 0 :
        QueryCostAtMost (simulateQ overPi (pure ((), ()))) permutationCallCost 0))
    (s := 0) (fun _ _ ↦ by
      show QueryCostAtMost (simulateQ overPi (pure ())) _ 0
      rw [simulateQ_pure]
      exact isWeightBound_pure _ _ 0)
    (V := Vc) (fun _ f ↦ signFails_cost f) q (fun _ ↦ simulateQ embedImpl A)
    (fun _ ↦ isWeightBound_simulateQ embedImpl permutationCallCost adversaryPermutationCost
      (fun t ↦ isWeightBound_query _ (Sum.inl t)) hA)
    (fun _ ↦ isWeightBound_simulateQ embedImpl (fun _ ↦ 0) signingRequestCost
      (fun t ↦ isWeightBound_query _ (Sum.inl t)) (QueryCostAtMost.zero_weight A))
  rwa [forgeryGame_failScheme] at h

/-- **Correctness from the share of rejected answers**: for any adversary of `q` calls of `π` and
`π⁻¹` outputting a seed, leaf range, active leaf index in that range and message, the correctness
game rejects with probability at most `(q + Vc) · δ + Q² / 2^509`, when `rho ^ 2^31 ≤ δ`. -/
theorem correct_of_delta (δ : ℝ≥0∞) (hδ : rho ^ 2 ^ 31 ≤ δ) :
    Correct scheme fun q ↦
      ((q + Vc : ℕ) : ℝ≥0∞) * δ + ((0 + (q + 0 * 0) + Vc : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  intro q A hA hvalid
  refine le_trans ?_ (failGame_le δ hδ q A hA)
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [correctnessGame_fixed σ A, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun f hf ↦ ?_
  rw [signFails_fixed σ f (hvalid f (support_simulateQ_subset _ _ hf))]
  rcases h : fixedSign σ f with _ | sig
  · simp
  · have hv := verify_signTries (keccakOf σ) (shakeOf σ) (shakeOf_length σ) (keccakOf_length σ)
      f.1.toList f.2.1.first_le_last f.2.1.last_lt f.2.2.1.val f.2.2.2.toList sig h
    simp [hv]

end leanXMSS.Correctness
