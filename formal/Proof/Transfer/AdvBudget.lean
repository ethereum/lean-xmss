module

public import Proof.Transfer.OnPaths
public import Proof.Transfer.TwoHashes
public import Proof.Transfer.PiOnly
public import Proof.Transfer.Linear

section

@[expose] public section

/-!
# The SUF-CMA game is the two-hash form, the hashes over `π`

A two-hash scheme with its hashes over `π` is a scheme of the SUF-CMA game of
`Proof/Transfer/SufCma.lean`, whose game is the two-hash one (`forgeryGame_overPermutation`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Transfer

open Model

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

theorem forgeryGame_overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    SufCma.forgeryGame (S.overPermutation e₁ len rd) main = forgeryGameWithHash e₁ len rd S main :=
  rfl

/-- The permutation calls of a hash query over `π`, SHAKE256 being read to `len k` bytes. -/
def hashPermutationCost (len : K → ℕ) : List UInt8 ⊕ (List UInt8 × K) → ℕ
  | .inl m => m.length / 136 + 1
  | .inr (m, k) => m.length / 136 + 1 + (len k - 1) / 136

theorem twoHashOverPermutation_cost (t : List UInt8 ⊕ (List UInt8 × K)) :
    QueryCostAtMost (twoHashOverPermutation e₁ len rd t) permutationCallCost
      (hashPermutationCost len t) := by
  rcases t with m | ⟨m, k⟩
  · exact isWeightBound_map _ (isWeightBound_map _ (keccak256With_cost m))
  · exact isWeightBound_map _ (shake256With_cost m (len k))

theorem simulateQ_twoHashOverPermutation_cost {β : Type} {X : OracleComp (TwoHashSpec R₁ R₂ K) β}
    {Q : ℕ} (h : QueryCostAtMost X (hashPermutationCost len) Q) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation e₁ len rd) X) permutationCallCost Q :=
  isWeightBound_simulateQ _ _ _ (twoHashOverPermutation_cost e₁ len rd) h

end leanXMSS.Transfer

end

end

section

@[expose] public section

/-!
# SUF-CMA security at the adversary's own count, with two hash functions

A random-oracle bound at the adversary's own count (`RomBoundAdv`) gives a bound on the advantage over
`π` (`advantageAtMost_of_romBoundAdv`), plus the sponges' indifferentiability term `Q² / 2^509` for the
game's permutation calls `Q`.
-/

open OracleComp OracleSpec MeasureTheory
open leanXMSS.Lanes
open scoped ENNReal

namespace leanXMSS.Transfer

open Model
open SufCma (adversaryPermutationCost signingRequestCost)

section Weight

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {α : Type}

theorem _root_.leanXMSS.Transfer.QueryCostAtMost.mul_weight {oa : OracleComp spec α} {w : ι → ℕ} {a : ℕ} (k : ℕ)
    (h : QueryCostAtMost oa w a) : QueryCostAtMost oa (fun t ↦ k * w t) (k * a) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => trivial
  | query_bind t k' ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left k h.1, fun u ↦ ?_⟩
    rw [← Nat.mul_sub]
    exact ih u (h.2 u)

theorem isWeightBound_run_simulateQ_writer {L : Type} [EmptyCollection L] [Append L]
    [LawfulAppend L] (impl : QueryImpl spec (WriterT L (OracleComp spec'))) (w : ι → ℕ)
    (w' : ι' → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t).run w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (simulateQ impl oa).run w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind']
    exact ((hstep t).bind fun z ↦ isWeightBound_map _ (ih z.1 (h.2 z.1))).mono (by omega)

end Weight

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₁] [SampleableType R₂]

/-! ## The bound at the adversary's own count, in the random-oracle model -/

def advHashCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

def requestCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **A random-oracle bound at the adversary's own count**: every ROM adversary that itself makes
at most `q` hash calls and at most `maxRequests` signing requests on every path, whatever the
answers, wins with probability at most `bound q`. Key generation, the signer's answers and the
forgery's verification are not charged to `q`. -/
def RomBoundAdv (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (bound : ℕ → ℝ≥0∞) (maxRequests : ℕ) : Prop :=
  ∀ q (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
    (∀ pk, QueryCostAtMost (main pk) requestCalls maxRequests) →
      Pr{let r ← romExperiment cut S main}[r.1 = true] ≤ bound q

/-! ## The adversary's calls through its readings -/

def advCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl t => permCallsH t
  | .inr _ => 0

def requestCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

def advCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl t => permCallsB t
  | .inr _ => 0

def requestCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

def advCallsM : (ℕ ⊕ ((List UInt8 ⊕ (List UInt8 × K)) ⊕ XofInput)) ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

def requestCallsM : (ℕ ⊕ ((List UInt8 ⊕ (List UInt8 × K)) ⊕ XofInput)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem embedS_advCalls (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) advCallsH (adversaryPermutationCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by
      simp [advCallsH, permCallsH, adversaryPermutationCost, permutationCallCost])

theorem embedS_requests (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) requestCallsH (signingRequestCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by simp [requestCallsH, signingRequestCost])

theorem relabelS_advCalls (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) advCallsB (advCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, permCallsB, advCallsH, permCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, permCallsB, advCallsH, permCallsH]))
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, permCallsB, advCallsH, permCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, advCallsH])

theorem relabelS_requests (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) requestCallsB (requestCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])

variable (e₁ : DigestBytes ≃ R₁) {nb n₂ : ℕ} (R : XofReading R₂ K 136 nb n₂)

theorem ofKS_advCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t) (advCallsM (K := K))
      (romCalls t) := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, romCalls])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, romCalls])

theorem ofKS_requestCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t) requestCallsM 0 := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])

theorem simAdvM_advCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState RateBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t).run s)
      advCallsM (advCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ _ _ ofKS_advCallsM (isWeightBound_idealImpl t s)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advCallsM, advCallsB]))

theorem simAdvM_requestCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState RateBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t).run s)
      requestCallsM (requestCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ (fun _ ↦ 0) _ ofKS_requestCallsM
      (QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsM, requestCallsB]))

theorem toNS_advHashCalls (t : (Mixed R₁ R₂ K).Domain ⊕ Req)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ R t).run c) advHashCalls
      (advCallsM t) := by
  rcases t with t | r
  · have ht := isWeightBound_mixedToNarrow (wideSplit e₁) R t c
    rw [narrowCalls_eq] at ht
    show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ R t).run c)) advHashCalls (advCallsM (.inl t))
    refine isWeightBound_simulateQ _ hashCalls advHashCalls
      (fun u ↦ (isWeightBound_query advHashCalls (.inl u)).mono (by
        rcases u with n | m <;> simp [advHashCalls, hashCalls])) (ht.mono ?_)
    rcases t with n | m <;> simp [advCallsM, mixedCalls]
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advHashCalls, advCallsM]))

theorem toNS_requestCalls (t : (Mixed R₁ R₂ K).Domain ⊕ Req)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ R t).run c) requestCalls
      (requestCallsM t) := by
  rcases t with t | r
  · show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ R t).run c)) requestCalls 0
    exact isWeightBound_simulateQ _ (fun _ ↦ 0) requestCalls
      (fun u ↦ (isWeightBound_query requestCalls (.inl u)).mono (by simp [requestCalls]))
      (QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCalls, requestCallsM]))

/-- The statement's adversary read as a ROM adversary of the two random oracles. -/
noncomputable def romAdvOf (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F :=
  romAdv e₁ R fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))

theorem romAdvOf_advHashCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (q : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) adversaryPermutationCost q) :
    QueryCostAtMost (romAdvOf e₁ R main pk) advHashCalls q := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_advCalls h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_advCalls h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂) (K := K)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) advCallsM q :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_advCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_advHashCalls e₁ R) h3 _)

theorem romAdvOf_requestCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (n : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) signingRequestCost n) :
    QueryCostAtMost (romAdvOf e₁ R main pk) requestCalls n := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_requests h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_requests h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂) (K := K)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) requestCallsM n :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_requestCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_requestCalls e₁ R) h3 _)

/-! ## The game's total permutation calls -/

/-- **The game's permutation calls**: key generation's, the adversary's own, its requests' and the
verification's, from worst-case bounds on each. -/
theorem forgeryGame_cost (scheme : SufCma.Scheme Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) {K s V q n : ℕ}
    (hK : ∀ seed, QueryCostAtMost (scheme.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (scheme.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (scheme.verify pk f) permutationCallCost V)
    (hq : ∀ pk, QueryCostAtMost (main pk) SufCma.adversaryPermutationCost q)
    (hn : ∀ pk, QueryCostAtMost (main pk) SufCma.signingRequestCost n) :
    QueryCostAtMost (SufCma.forgeryGame scheme main) permutationCallCost (K + (q + s * n) + V) := by
  unfold SufCma.forgeryGame
  have h0 := isWeightBound_liftM_probComp permutationCallCost (fun _ ↦ rfl) scheme.sampleSeed
  have hrest : ∀ keys : PK × SK, QueryCostAtMost (do
      let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
        (simulateQ
          (QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign keys.2)) (main keys.1)).run
      let verified ← scheme.verify keys.1 forgery
      return scheme.winningCondition log forgery && verified) permutationCallCost
        ((q + s * n) + V) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk)
        (fun t ↦ SufCma.adversaryPermutationCost t + s * SufCma.signingRequestCost t) (q + s * n) :=
      (hq pk).add_weight ((hn pk).mul_weight s)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
        QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign sk))
      (fun t ↦ SufCma.adversaryPermutationCost t + s * SufCma.signingRequestCost t)
      permutationCallCost
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Req →ₒ Resp)))) <$>
            (liftM (RandomPermutationOracles.query t) : OracleComp _ _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            simp [SufCma.adversaryPermutationCost, SufCma.signingRequestCost]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Req) × Resp)])) (hs sk r)
          simpa [SufCma.adversaryPermutationCost, SufCma.signingRequestCost] using h) hw
    exact hphase.bind fun z ↦ (hV pk z.1).bind fun _ ↦ isWeightBound_pure _ _ 0
  have := h0.bind fun seed ↦ (hK seed).bind hrest
  refine this.mono (by omega)

/-! ## The end theorem -/

/-- For an adversary whose game makes at most `Q` calls of `π` and `π⁻¹` on every path, the ROM
adversary `romAdvOf e₁ R main` wins the ROM game with probability at least the statement's minus
`Q² / 2^509`, and its experiment makes at most `Q` hash calls. -/
theorem forgeryGame_le_rom (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (SufCma.forgeryGame (S.overPermutation e₁ R.len R.rd) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (S.overPermutation e₁ R.len R.rd) main)}[b = true] ≤
        Pr{let r ← romExperiment R.cut S (romAdvOf e₁ R main)}[r.1 = true] +
          (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment R.cut S (romAdvOf e₁ R main)), r.2 ≤ Q := by
  have hQH : QueryCostAtMost (rpmGameH e₁ R.len R.rd S fun pk ↦ simulateQ embedS (main pk))
      permCallsH Q := by
    have h := hQ
    rw [forgeryGame_overPermutation, rpmGame_eq_expand, isWeightBound_expand_iff] at h
    exact h
  have hprob :
      Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (S.overPermutation e₁ R.len R.rd) main)}[b = true] =
        Pr{let b ← rpmExperimentH e₁ R.len R.rd S fun pk ↦ simulateQ embedS (main pk)}[b = true] := by
    rw [forgeryGame_overPermutation, rpmGame_eq_expand, runK_expand]
    rfl
  rw [hprob]
  exact rpm_le_romH e₁ R S _ Q hQH

/-- A ROM bound `ε q` in the experiment's hash calls gives the bound `ε Q + Q² / 2^509` for every
adversary of the statement's game whose game makes at most `Q` calls of `π` and `π⁻¹`. -/
theorem rpm_bound (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment R.cut S main), r.2 ≤ q) →
        Pr{let r ← romExperiment R.cut S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (SufCma.forgeryGame (S.overPermutation e₁ R.len R.rd) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (S.overPermutation e₁ R.len R.rd) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  obtain ⟨h1, h2⟩ := forgeryGame_le_rom e₁ R S main Q hQ
  exact h1.trans (add_le_add (hrom Q _ h2) le_rfl)

/-- **SUF-CMA security at the adversary's own count, from the random-oracle bound.** A two-hash
scheme whose ROM experiment is won with probability at most `bound q` by every adversary making `q`
hash calls itself and `maxRequests` signing requests, and whose key generation, signer and verifier
over `π` make at most `K`, `s` per request and `V` permutation calls on every path, has over `π` the
advantage `bound q + Q² / 2^509` against an adversary that itself makes `q` calls of `π` and `π⁻¹`,
where `Q = K + (q + s · maxRequests) + V` is the game's total of permutation calls (the sponges'
indifferentiability term). -/
theorem advantageAtMost_of_romBoundAdv (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    {bound : ℕ → ℝ≥0∞} {maxRequests K s V : ℕ}
    (hrom : RomBoundAdv R.cut S bound maxRequests)
    (hK : ∀ seed, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).verify pk f)
      permutationCallCost V) :
    SufCma.AdvantageAtMost (S.overPermutation e₁ R.len R.rd) maxRequests fun q ↦
      bound q + ((K + (q + s * maxRequests) + V : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  intro q main hq hn
  obtain ⟨h1, -⟩ := forgeryGame_le_rom e₁ R S main _ (forgeryGame_cost _ main hK hs hV hq hn)
  exact h1.trans (add_le_add (hrom q (romAdvOf e₁ R main)
    (fun pk ↦ romAdvOf_advHashCalls e₁ R main q pk (hq pk))
    (fun pk ↦ romAdvOf_requestCalls e₁ R main maxRequests pk (hn pk))) le_rfl)

end SufCma

end leanXMSS.Transfer
end

end
