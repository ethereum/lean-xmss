module

public import Proof.Transfer.CountingModes
public import Proof.Spec.Transport

@[expose] public section

/-!
# From a bound in the proofs' game to security on every path

The security proof ends in a bound on the proofs' game (`Proof/Transfer/SufCma.lean`) for its own
scheme, whose requests and forgeries are structures, for adversaries that make at most `N` signing
requests (`SufCma.AdvantageAtMost`). A scheme of the statement whose algorithms are those of that
scheme, read through the maps between the requests and the forgeries, has the same bound
(`advantageAtMost_toSufCma`). A winning transcript requests no index twice, so it has at most as
many requests as there are indices: an adversary cut to that many requests wins as often, and a bound
for at most `N ≥ |Index|` requests is a bound for any number of requests
(`stronglyUnforgeableOnPaths_of_advantageAtMost`). Bounds of the form `(a·q + c) · 2^-(bits + k)`
are `(q + slack) · 2^-bits` when `a ≤ 2^k` and `c ≤ slack · 2^k` (`scaled_bound_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Model

open Model Transfer

variable {Seed Range PK SK Index M Sig Req F : Type}

/-! ## Relabelling requests and forgeries -/

/-- The signing phase of an adversary whose requests are relabelled by `toReq`: the phase of the
adversary, with the requests of its transcript relabelled. -/
theorem phase_translate (toReq : Index × M → Req)
    (signS : Req → OracleComp RandomPermutationOracles (Option Sig))
    (sign : Index × M → OracleComp RandomPermutationOracles (Option Sig))
    (hsign : ∀ r, signS (toReq r) = sign r) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) α) :
    phase signS (simulateQ (translate toReq id) oa) =
      (fun z ↦ (z.1, z.2.map fun e ↦ (⟨toReq e.1, e.2⟩ : (_ : Req) × Option Sig))) <$>
        phase sign oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rcases t with t | r
    · have hR : simulateQ (translate toReq id)
          (liftM ((RandomPermutationOracles + SigningOracle Index M Sig).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Option Sig)).query (.inl t)) >>= fun u ↦
            simulateQ (translate toReq id) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hR, phase_query_bind_inl, phase_query_bind_inl, map_bind]
      exact bind_congr fun u ↦ ih u
    · have hR : simulateQ (translate toReq id)
          (liftM ((RandomPermutationOracles + SigningOracle Index M Sig).query (.inr r)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Option Sig)).query (.inr (toReq r))) >>= fun u ↦
            simulateQ (translate toReq id) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        simp [translate]
      rw [hR, phase_query_bind_inr, phase_query_bind_inr, hsign, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih u, Functor.map_map, Functor.map_map]
      rfl

theorem translate_signingRequestCost {Req' Resp Resp' : Type} (request : Req' → Req)
    (response : Resp → Resp') (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) SufCma.signingRequestCost
      (SufCma.signingRequestCost t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono
      (by simp [SufCma.signingRequestCost]))

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- A scheme of the proofs' game whose algorithms are those of a scheme of the statement fixed at
`r`, read through `toReq` and `toF`, and whose winning condition is the statement's on the relabelled
transcript: a bound on its game is a bound on the statement scheme's. -/
theorem advantageAtMost_toSufCma (scheme : SignatureScheme Seed Range PK SK Index M Sig) (r : Range)
    (S : SufCma.Scheme Seed PK SK Req (Option Sig) F) (toReq : Index × M → Req)
    (toF : Index × M × Sig → F)
    (hseed : S.sampleSeed = scheme.sampleSeed)
    (hkeys : ∀ s, S.generateKeys s = scheme.generateKeys s r)
    (hsign : ∀ sk req, S.sign sk (toReq req) = scheme.sign sk req.1 req.2)
    (hverify : ∀ pk f, S.verify pk (toF f) = scheme.verify pk f.1 f.2.1 f.2.2)
    (hwin : ∀ (L : QueryLog (SigningOracle Index M Sig)) f,
      S.winningCondition (L.map fun e ↦ ⟨toReq e.1, e.2⟩) (toF f) =
        (scheme.toSufCma r).winningCondition L f)
    {N : ℕ} {bound : ℕ → ℝ≥0∞} (h : SufCma.AdvantageAtMost S N bound) :
    SufCma.AdvantageAtMost (scheme.toSufCma r) N bound := by
  intro q adversary hq hn
  have hgame : SufCma.forgeryGame (scheme.toSufCma r) adversary =
      SufCma.forgeryGame S fun pk ↦ toF <$> simulateQ (translate toReq id) (adversary pk) := by
    rw [forgeryGame_eq, forgeryGame_eq, hseed]
    refine bind_congr fun seed ↦ ?_
    rw [hkeys]
    refine bind_congr fun keys ↦ ?_
    rw [phase_map, phase_translate toReq (S.sign keys.2) ((scheme.toSufCma r).sign keys.2)
      (hsign keys.2), Functor.map_map, bind_map_left]
    refine bind_congr fun z ↦ ?_
    rw [hverify, hwin]
    rfl
  rw [hgame]
  exact h q _
    (fun pk ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost toReq id) (hq _)))
    (fun pk ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_signingRequestCost toReq id) (hn _)))

/-! ## Any number of signing requests -/

/-- `q · 2^-bits` is at least one once `q ≥ 2^bits`. -/
theorem one_le_mul_inv_pow {q bits : ℕ} (hq : 2 ^ bits ≤ q) :
    1 ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ bits * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow]
    _ ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        gcongr
        exact_mod_cast hq

/-- Cut phase 2 of a two-phase adversary to at most `N` signing requests on every path. -/
noncomputable def truncateSigningTwoPhase
    (adversary : ForgeryAdversary Range PK Index M Sig) (N : ℕ) :
    ForgeryAdversary Range PK Index M Sig :=
  Functor.map (f := OracleComp RandomPermutationOracles)
    (fun p ↦ (p.1, fun pk ↦ truncate SufCma.signingRequestCost (p.2 pk) N)) adversary

theorem twoPhaseQueryCostAtMost_truncateSigningTwoPhase
    {adversary : ForgeryAdversary Range PK Index M Sig} {q : ℕ}
    (hq : TwoPhaseQueryCostAtMost adversary q) (N : ℕ) :
    TwoPhaseQueryCostAtMost (truncateSigningTwoPhase adversary N) q := by
  induction adversary using OracleComp.inductionOn generalizing q with
  | pure p =>
    rw [truncateSigningTwoPhase, map_pure, twoPhaseQueryCostAtMost_pure]
    rw [twoPhaseQueryCostAtMost_pure] at hq
    intro pk
    exact (hq pk).truncate _ _
  | query_bind t k ih =>
    rw [truncateSigningTwoPhase, map_bind, twoPhaseQueryCostAtMost_query_bind]
    rw [twoPhaseQueryCostAtMost_query_bind] at hq
    exact ⟨hq.1, fun u ↦ ih u (hq.2 u)⟩

theorem signingCost_truncateSigningTwoPhase
    (adversary : ForgeryAdversary Range PK Index M Sig) (N : ℕ) :
    ∀ p ∈ support (m := OracleComp RandomPermutationOracles) (truncateSigningTwoPhase adversary N),
      ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N := by
  intro p hp pk
  rw [truncateSigningTwoPhase, support_map] at hp
  rcases hp with ⟨p', -, rfl⟩
  exact truncate_cost _ _ _

/-- A bound on `plainTwoPhaseGame` for adversaries that make at most `N` signing requests, `N` at
least the number of indices, that is at most `(q + slack) · 2^-bits` below `2^bits` calls: security
on every path, for any number of signing requests. -/
theorem stronglyUnforgeableOnPaths_of_boundedSigning [Fintype Index]
    (scheme : SignatureScheme Seed Range PK SK Index M Sig) {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : ∀ q (adversary : ForgeryAdversary Range PK Index M Sig),
      TwoPhaseQueryCostAtMost adversary q →
      (∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
        ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N) →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame scheme adversary)}[b = true] ≤ bound q)
    (hN : Fintype.card Index ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    StronglyUnforgeableOnPaths scheme slack bits := by
  intro q adversary hq
  by_cases hq2 : q < 2 ^ bits
  · refine le_trans ?_ ((h q (truncateSigningTwoPhase adversary N)
      (twoPhaseQueryCostAtMost_truncateSigningTwoPhase hq N)
      (signingCost_truncateSigningTwoPhase adversary N)).trans (hbound q hq2))
    refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
    have hL : plainTwoPhaseGame scheme adversary =
        (do let pair ← adversary; plainAfterPre scheme pair) := rfl
    have hR : plainTwoPhaseGame scheme (truncateSigningTwoPhase adversary N) =
        (do let pair ← adversary
            plainAfterPre scheme
              (pair.1, fun pk ↦ truncate SufCma.signingRequestCost (pair.2 pk) N)) := by
      rw [truncateSigningTwoPhase]
      change (Functor.map (f := OracleComp RandomPermutationOracles) _ adversary >>= _) = _
      rw [bind_map_left]
      rfl
    rw [hL, hR, simulateQ_bind, simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun pair ↦ ?_
    unfold plainAfterPre
    rw [simulateQ_bind, simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
    rw [simulateQ_bind, simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
    have key := prEvent_phase_le_truncate_signing σ (fun req ↦ scheme.sign keys.2 req.1 req.2) N
      (plainTail scheme pair.1 keys.1) (fun b ↦ b = true) ?_ (pair.2 keys.1) []
    · simpa using key
    · intro x L hL
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_
      simp only [plainTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff] at hb
      obtain ⟨v, -, rfl⟩ := hb
      intro hw
      simp only [SignatureScheme.toSufCma, Bool.and_eq_true, decide_eq_true_eq] at hw
      have := hw.1.1.length_le_card
      rw [List.length_map] at this
      omega
  · exact (prEvent_le_one _).trans ((one_le_mul_inv_pow (q := q) (bits := bits) (by omega)).trans
      (by gcongr; exact le_self_add))

/-- A bound `(a·q + c) · 2^-(bits + k)` with `a ≤ 2^k` and `c ≤ slack · 2^k` is at most
`(q + slack) · 2^-bits`. -/
theorem scaled_bound_le {a c k bits slack : ℕ} (ha : a ≤ 2 ^ k) (hc : c ≤ slack * 2 ^ k) (q : ℕ) :
    ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k) ≤
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have hnat : a * q + c ≤ (q + slack) * 2 ^ k := by
    rw [Nat.add_mul, Nat.mul_comm q]
    exact Nat.add_le_add (Nat.mul_le_mul_right q ha) hc
  have hone : (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow]
  calc ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k)
      ≤ (((q + slack) * 2 ^ k : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k) := by
        gcongr
    _ = ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        rw [pow_add, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        calc ((q : ℝ≥0∞) + slack) * 2 ^ k * ((2 : ℝ≥0∞)⁻¹ ^ bits * (2 : ℝ≥0∞)⁻¹ ^ k)
            = ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits * (2 ^ k * (2 : ℝ≥0∞)⁻¹ ^ k) := by ring
          _ = _ := by rw [hone, mul_one]

end leanXMSS.Model

end
