module

public import Proof.Signing.Adaptive
public import Proof.Spec.Costs
public import Proof.Transfer.Truncate
public import Proof.Transfer.SingleUser
public import Proof.Transfer.BudgetsOnPaths

@[expose] public section

/-!
# The signer at an adversary's leaf index and message, over the random permutation

The scheme of the adaptive signer (`adaptiveScheme`) over `π` (`adaptiveOver`) is the
specification on the keys of key generation: its key generation is the specification's, with the
secret key in the public key, its signer the specification's, and its verifier the flag of a failed
or slow signature (`adaptiveOver_generateKeys`, `adaptiveOver_sign`, `adaptiveOver_verify`). Its
honest parties make at most `keygenCalls`, `signCalls` and `signCalls` calls of `π` on every path.
The random-oracle bound `(q + 1) · rho ^ X` (`romBoundAdv_adaptive`) moves to `π` with the sponges'
term `Q² / 2^509`, for adversaries of at most `2^32` signing requests (`advantageAtMost_adaptive`).

The signing-cost game of the statement is won at most as often as the SUF-CMA game of that scheme
against the adversary that ignores the secret key (`prEvent_signingCostGame_le`): a signature of
more than `signFixed + X` calls is one of more than `X` attempts (`slow_of_tries`). A winning
transcript requests no leaf index twice, so it has at most `2^32` requests: the adversary cut to
`2^32` requests wins as often (`prEvent_forgeryGame_le_truncate`). So signing at an adversary's leaf
index and message takes at most `signFixed + X` calls except with probability
`(q + 1) · rho ^ X + (keygenCalls + q + 2^32 · signCalls + signCalls)² / 2^509`
(`signsWithin_adaptive`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Spec.Gen

open Model Transfer Transfer.SufCma Calls HashSig Generic

/-! ### Worst-case costs from runs -/

/-- A bound on the calls of every run is a worst-case bound. -/
theorem queryCostAtMost_of_runs {α : Type} {Q : ℕ} :
    ∀ (x : Perm α), Runs x (fun _ n ↦ n ≤ Q) → QueryCostAtMost x permutationCallCost Q := by
  intro x
  induction x using OracleComp.inductionOn generalizing Q with
  | pure a => intro _; trivial
  | query_bind t k ih =>
    intro h
    rw [isWeightBound_query_bind_iff]
    have hk : ∀ u, Runs (k u) fun _ n ↦ permutationCallCost t + n ≤ Q := by
      intro u r hr
      refine h (r.1, permutationCallCost t + r.2) ?_
      rw [withQueryCost_query_bind]
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      exact ⟨u, by simp, r, hr, rfl⟩
    refine ⟨?_, fun u ↦ ih u fun r hr ↦ ?_⟩
    · obtain ⟨u⟩ : Nonempty (RandomPermutationOracles.Range t) := by
        rcases t with n | q
        · exact ⟨(0 : Fin (n + 1))⟩
        · exact ⟨Vector.replicate 25 0⟩
      obtain ⟨r, hr⟩ := support_nonempty (withQueryCost permutationCallCost (k u))
      have := hk u r hr
      omega
    · have := hk u r hr
      omega

variable (b : Fin (H + 1))

/-- Key generation from a seed and one signature: at most `keygenCalls b + signCalls` calls. -/
theorem runs_keygenSign (seed : Bytes) (hseed : seed.length = 32) (e : ℕ) (m : Bytes) :
    Runs (Spec.keygen seed b >>= fun keys ↦ Spec.signTries keys.2 e m)
      fun _ n ↦ n ≤ keygenCalls b + signCalls :=
  (runs_keygen seed b hseed).bind fun keys n hk ↦ (runs_signTries keys.2 hk.1 e m).mono
    fun r n' h ↦ by
      rw [hk.2]
      have := h.2
      have := h.1
      unfold signCalls
      omega

/-! ### The scheme over `π` -/

/-- `adaptiveScheme` over `π`. -/
noncomputable abbrev adaptiveOver (b : Fin (H + 1)) (X : ℕ) :=
  (adaptiveScheme b X).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd

omit b in
theorem Shaped.wellFormed {b : Fin (H + 1)} {sk : SecretKey} (h : Shaped b sk) : sk.WellFormed :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.elim (fun h ↦ h ▸ Nat.zero_le _) le_of_eq⟩

/-- Key generation over `π` from a 32-byte seed gives a shaped secret key. -/
theorem shaped_of_mem_support_spec_keygen {S : Bytes} (hS : S.length = 32)
    {keys : Bytes × SecretKey} (h : keys ∈ support (Spec.keygen S b)) : Shaped b keys.2 := by
  rw [← simulate_keygen] at h
  exact shaped_of_mem_support_keygenWith (c := CACHED) hS (support_simulateQ_subset _ _ h)

theorem adaptiveOver_generateKeys (X : ℕ) (seed : Vector UInt8 32) :
    (adaptiveOver b X).generateKeys seed =
      (fun keys ↦ (keys, keys.2)) <$> Spec.keygen seed.toList b := by
  change simulateQ overPi ((adaptiveScheme b X).keygen seed) = _
  rw [adaptiveScheme_keygen, simulateQ_map, simulate_keygen]

theorem adaptiveOver_sign (X : ℕ) {sk : SecretKey} (h : Shaped b sk) (r : (Line b)) :
    (adaptiveOver b X).sign sk r = Prod.fst <$> Spec.signTries sk r.1 r.2.toList := by
  change simulateQ overPi ((adaptiveScheme b X).sign sk r) = _
  rw [adaptiveScheme_sign X h, simulateQ_map, simulate_signTries]

theorem adaptiveOver_verify (X : ℕ) {pk : Bytes × SecretKey} (h : Shaped b pk.2) (f : (Line b)) :
    (adaptiveOver b X).verify pk f = slowFlag X <$> Spec.signTries pk.2 f.1 f.2.toList := by
  change simulateQ overPi ((adaptiveScheme b X).verify pk f) = _
  rw [adaptiveScheme_verify X h, simulateQ_map, simulate_signTries]

/-! ### The costs of its honest parties -/

theorem adaptiveOver_keygen_cost (X : ℕ) (seed : Vector UInt8 32) :
    QueryCostAtMost ((adaptiveOver b X).generateKeys seed) permutationCallCost (keygenCalls b) := by
  rw [adaptiveOver_generateKeys]
  exact isWeightBound_map _ (queryCostAtMost_of_runs _
    ((runs_keygen seed.toList b (by simp)).mono fun _ _ h ↦ h.2.le))

omit b in
theorem signTries_cost {b : Fin (H + 1)} {sk : SecretKey} (h : Shaped b sk) (e : ℕ) (m : Bytes) :
    QueryCostAtMost (Spec.signTries sk e m) permutationCallCost signCalls :=
  queryCostAtMost_of_runs _ ((runs_signTries sk h.wellFormed e m).mono fun _ _ h ↦
    h.2.trans (Nat.add_le_add_left h.1 _))

theorem adaptiveOver_sign_cost (X : ℕ) (sk : SecretKey) (r : (Line b)) :
    QueryCostAtMost ((adaptiveOver b X).sign sk r) permutationCallCost signCalls := by
  by_cases h : Shaped b sk
  · rw [adaptiveOver_sign b X h]
    exact isWeightBound_map _ (signTries_cost h _ _)
  · change QueryCostAtMost (simulateQ overPi ((adaptiveScheme b X).sign sk r)) _ _
    simp only [adaptiveScheme, h, ite_false, simulateQ_pure]
    exact isWeightBound_pure _ _ _

theorem adaptiveOver_verify_cost (X : ℕ) (pk : Bytes × SecretKey) (f : (Line b)) :
    QueryCostAtMost ((adaptiveOver b X).verify pk f) permutationCallCost signCalls := by
  by_cases h : Shaped b pk.2
  · rw [adaptiveOver_verify b X h]
    exact isWeightBound_map _ (signTries_cost h _ _)
  · change QueryCostAtMost (simulateQ overPi ((adaptiveScheme b X).verify pk f)) _ _
    simp only [adaptiveScheme, h, ite_false, simulateQ_pure]
    exact isWeightBound_pure _ _ _

/-- **The adaptive signer over `π`**: against an adversary of at most `q` calls of `π` and `π⁻¹`
and `2^b` signing requests, `(q + 1) · rho ^ X` and the sponges' term for the game's calls. -/
theorem advantageAtMost_adaptive {X : ℕ} (hX : X ≤ ATTEMPTS) :
    SufCma.AdvantageAtMost (adaptiveOver b X) (2 ^ b.val) fun q ↦
      ((q : ℝ≥0∞) + 1) * rho ^ X +
        ((keygenCalls b + (q + signCalls * 2 ^ b.val) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
  advantageAtMost_of_romBoundAdv keccakReading xofReadingOf (adaptiveScheme b X)
    (romBoundAdv_adaptive hX _) (adaptiveOver_keygen_cost b X) (adaptiveOver_sign_cost b X)
    (adaptiveOver_verify_cost b X)

/-! ### The signing-cost game -/

/-- The signing oracles of the statement, with a transcript `L` so far: the signing phase, its
transcript after `L`. -/
theorem run_signingOracles {α : Type} (sk : SecretKey)
    (oa : OracleComp (RandomPermutationOracles + ((Line b) →ₒ Option Bytes)) α) (L : (SignLog b)) :
    (simulateQ (signingOracles (scheme b) sk) oa).run L =
      (fun z ↦ (z.1, L ++ z.2)) <$> phase (fun r ↦ (scheme b).sign sk r.1 r.2) oa := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rcases t with t | r
    · rw [phase_query_bind_inl, simulateQ_query_bind, StateT.run_bind, map_bind]
      simp [signingOracles, ih]
    · rw [phase_query_bind_inr, simulateQ_query_bind, StateT.run_bind, map_bind]
      simp [signingOracles, ih]

theorem signingCostGame_eq {Seed PK SK Index M Sig : Type} [DecidableEq Index]
    (S : SignatureScheme Seed PK SK Index M Sig)
    (adversary : PK →
      OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (Index × M)) :
    Transfer.plainSigningCostGame S adversary =
      liftM S.sampleSeed >>= fun seed ↦ S.generateKeys seed >>= fun keys ↦
        (simulateQ (signingOracles S keys.2) (adversary keys.1)).run [] >>= fun z ↦
          withQueryCost permutationCallCost (S.sign keys.2 z.1.1 z.1.2) >>= fun r ↦
            pure (decide (SingleUser.NoIndexReused (z.2 ++ [⟨z.1, r.1⟩])), r.1, r.2) :=
  rfl

theorem scheme_sampleSeed : (scheme b).sampleSeed = ($ᵗ Vector UInt8 32 : ProbComp _) := by
  simp only [scheme]

theorem scheme_generateKeys (seed : Vector UInt8 32) :
    (scheme b).generateKeys seed = Spec.keygen seed.toList b := by
  simp only [scheme]

theorem scheme_sign (sk : SecretKey) (e : Fin (2 ^ b.val)) (m : Vector UInt8 MSG_LEN) :
    (scheme b).sign sk e m = Prod.fst <$> Spec.signTries sk e m.toList := by
  simp only [scheme, signTries_fst]

theorem noIndexReused_append_singleton (L : (SignLog b)) (f : (Line b)) (a a' : Option Bytes) :
    SingleUser.NoIndexReused (L ++ [⟨f, a⟩]) ↔ SingleUser.NoIndexReused (L ++ [⟨f, a'⟩]) := by
  simp [SingleUser.NoIndexReused]

/-- The last signature: of more than `signFixed + X` calls, or none, only if the verifier of
`adaptiveScheme` accepts. -/
theorem prEvent_lastSign_le (X : ℕ) (σ : Equiv.Perm KeccakState) {pk : Bytes × SecretKey}
    (hsh : Shaped b pk.2) (L : (SignLog b)) (f : (Line b)) :
    Pr{let out ← simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost ((scheme b).sign pk.2 f.1 f.2) >>= fun r ↦
          pure (decide (SingleUser.NoIndexReused (L ++ [⟨f, r.1⟩])), r.1, r.2))}[
        out.1 = true ∧ (out.2.1 = none ∨ signFixed + X < out.2.2)] ≤
      Pr{let w ← simulateQ (permutationImpl σ) ((adaptiveOver b X).verify pk f >>= fun v ↦
        pure ((adaptiveScheme b X).win L f && v))}[w = true] := by
  set W := withQueryCost permutationCallCost (Spec.signTries pk.2 f.1 f.2.toList)
  have hL : (withQueryCost permutationCallCost ((scheme b).sign pk.2 f.1 f.2) >>= fun r ↦
      pure (decide (SingleUser.NoIndexReused (L ++ [⟨f, r.1⟩])), r.1, r.2)) =
      (fun r ↦ (decide (SingleUser.NoIndexReused (L ++ [⟨f, r.1.1⟩])), r.1.1, r.2)) <$> W := by
    rw [scheme_sign, withQueryCost_map, bind_map_left, ← bind_pure_comp]
  have hR : ((adaptiveOver b X).verify pk f >>= fun v ↦ pure ((adaptiveScheme b X).win L f && v)) =
      (fun r ↦ (adaptiveScheme b X).win L f && slowFlag X r.1) <$> W := by
    rw [adaptiveOver_verify b X hsh, ← fst_map_withQueryCost permutationCallCost
      (Spec.signTries pk.2 f.1 f.2.toList), Functor.map_map, bind_map_left, ← bind_pure_comp]
  rw [hL, hR, simulateQ_map, simulateQ_map, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun r hr hev ↦ ?_
  simp only [decide_eq_true_eq] at hev
  have hslow := slow_of_tries hsh.wellFormed f.1 f.2.toList X r (support_simulateQ_subset _ _ hr)
    hev.2
  simp only [adaptiveScheme, Bool.and_eq_true, decide_eq_true_eq, slowFlag_eq_true]
  exact ⟨(noIndexReused_append_singleton b L f _ _).mp hev.1, hslow⟩

/-- **The signing-cost game against the game of `adaptiveScheme`**: the signer fails or makes more
than `signFixed + X` calls at the adversary's unused leaf index at most as often as the adversary,
ignoring the secret key, wins the game of `adaptiveOver b X`. -/
theorem prEvent_signingCostGame_le (X : ℕ)
    (A : Bytes → OracleComp (RandomPermutationOracles + ((Line b) →ₒ Option Bytes)) (Line b)) :
    Pr{let out ← runWithRandomPermutation (Transfer.plainSigningCostGame (scheme b) A)}[
        out.1 = true ∧ (out.2.1 = none ∨ signFixed + X < out.2.2)] ≤
      Pr{let w ← runWithRandomPermutation (forgeryGame (adaptiveOver b X) fun pk ↦ A pk.1)}[
        w = true] := by
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [signingCostGame_eq, forgeryGame_eq]
  simp only [adaptiveOver_generateKeys, scheme_generateKeys, run_signingOracles, simulateQ_bind,
    bind_map_left, List.nil_append]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun keys hkeys ↦ ?_
  have hsh : Shaped b keys.2 :=
    shaped_of_mem_support_spec_keygen b (by simp) (support_simulateQ_subset _ _ hkeys)
  have hsign : (adaptiveOver b X).sign keys.2 = fun r ↦ (scheme b).sign keys.2 r.1 r.2 :=
    funext fun r ↦ by rw [adaptiveOver_sign b X hsh, scheme_sign]
  rw [hsign]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
  have h := prEvent_lastSign_le b X σ hsh z.2 z.1
  simp only [simulateQ_bind] at h
  exact h

/-- **At most `2^b` signing requests**: a winning transcript requests no leaf index twice, so the
adversary cut to `2^b` requests wins as often. -/
theorem prEvent_forgeryGame_le_truncate (X : ℕ)
    (A : Bytes × SecretKey → OracleComp (RandomPermutationOracles + ((Line b) →ₒ Option Bytes)) (Line b)) :
    Pr{let w ← runWithRandomPermutation (forgeryGame (adaptiveOver b X) A)}[w = true] ≤
      Pr{let w ← runWithRandomPermutation (forgeryGame (adaptiveOver b X) fun pk ↦
        truncate signingRequestCost (A pk) (2 ^ b.val))}[w = true] := by
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [forgeryGame_eq, forgeryGame_eq, simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  rw [simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  have key := prEvent_phase_le_truncate_signing σ ((adaptiveOver b X).sign keys.2) (2 ^ b.val)
    (fun z ↦ (adaptiveOver b X).verify keys.1 z.1 >>= fun v ↦
      pure ((adaptiveOver b X).winningCondition z.2 z.1 && v)) (fun w ↦ w = true) ?_ (A keys.1) []
  · simpa using key
  · intro x L hL
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun w hb ↦ ?_
    simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hb
    obtain ⟨v, -, rfl⟩ := hb
    intro hw
    rw [Bool.and_eq_true] at hw
    have hw1 : SingleUser.NoIndexReused (L ++ [⟨x, none⟩]) := of_decide_eq_true hw.1
    have := hw1.length_le_card
    simp only [List.length_map, List.length_append, List.length_singleton, Fintype.card_fin] at this
    omega

theorem ownCalls_eq : (ownCalls : RandomPermutationOracles.Domain ⊕ (Line b) → ℕ) =
    adversaryPermutationCost := by
  funext t
  rcases t with t | r <;> rfl

/-- **Signing at a leaf index and a message an adversary chooses**: within `signFixed + X` calls,
except with probability `(q + 1) · rho ^ X` and the sponges' term for the game of at most `2^b`
signatures. -/
theorem signsWithin_adaptive {X : ℕ} (hX : X ≤ ATTEMPTS) :
    Transfer.SignsWithinOnPaths (scheme b) (signFixed + X) fun q ↦ ((q : ℝ≥0∞) + 1) * rho ^ X +
      ((keygenCalls b + (q + signCalls * 2 ^ b.val) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  intro q A hA
  refine (prEvent_signingCostGame_le b X A).trans
    ((prEvent_forgeryGame_le_truncate b X _).trans ?_)
  refine advantageAtMost_adaptive b hX q _ (fun pk ↦ ?_) (fun pk ↦ truncate_cost _ _ _)
  rw [← ownCalls_eq b]
  exact (hA pk.1).truncate _ _

end leanXMSS.Spec.Gen
