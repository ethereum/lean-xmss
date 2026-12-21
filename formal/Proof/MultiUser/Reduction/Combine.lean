module

public import Proof.MultiUser.Reduction.LazyBound
public import Proof.MultiUser.Reduction.DigestBound
public import Proof.MultiUser.Transfer

@[expose] public section

/-!
# Combining the lazy simulator and digest-collision bounds

Combines `lazyFlagCost_play_le` (non-digest queries) and `digestColl_play_le` (digest queries)
inside `tableGame qH A` under `lazySim (builder N).graph`, averages `stepBound` over the initial
public-key reveals via `expectedValue_lazySim_le_average`, and composes with
`average_seededGame_le_event` and `romWin_le_average_seededGame` to obtain the multi-user ROM
forgery bound `muRomBound`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.Generic.RandomPermutationModel
  leanXMSS.HashSig.OverPermutation leanXMSS.MultiUser leanXMSS.MultiUser.Sim
  leanXMSS.MultiUser.Hidden leanXMSS.MultiUser.Cover RandomOracleModel

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash

variable {N : ℕ}

/-! ## Multi-user ROM forgery bound -/

/-- Multi-user ROM forgery bound for `N` users and `qH` total hash calls (adversary + verifier): a
hash call claims or aims at digests (`2 / 2^160`) or claims one of the `N` seeds or randomizer
secrets (`N / 2^256`), not both, and adds `2 / 2^320` for each pair of users with one public
parameter. -/
noncomputable def forgeryBound (N qH : ℕ) : ℝ≥0∞ :=
  ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256 + (1 + (322 * 2 ^ 32 : ℕ)) / 2 ^ 320) +
    (max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) + 2 * ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320) * qH

/-! ## Helpers -/

theorem expectedValue_sum_finset {α ι : Type} (c : ProbComp α) (s : Finset ι)
    (g : ι → α → ℝ≥0∞) :
    expectedValue c (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectedValue c (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expectedValue]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expectedValue_add, ih]

theorem expectedValue_const_mul {α : Type} (c : ProbComp α) (k : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expectedValue c (fun x => k * f x) = k * expectedValue c f := by
  unfold expectedValue
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => (mul_left_comm _ _ _).symm

theorem expectedValue_mul_const {α : Type} (c : ProbComp α) (f : α → ℝ≥0∞) (k : ℝ≥0∞) :
    expectedValue c (fun x => f x * k) = expectedValue c f * k := by
  simpa only [mul_comm] using expectedValue_const_mul c k f

theorem two_div_digestBits_le_stepBound (pk : Fin N → PublicKey) :
    (2 : ℝ≥0∞) / 2 ^ digestBits ≤ stepBound pk := by
  unfold stepBound
  refine le_trans ?_ (le_max_left _ _)
  refine ENNReal.div_le_div_right ?_ _
  have h1 : (1 : ℝ≥0∞) ≤ ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_add_right 1 (sharedPairs pk)
  simpa only [mul_one] using mul_le_mul' le_rfl h1

/-! ## Bounding `Event + cost` across `play` -/

open Classical in
theorem expectedValue_event_play_le {qH : ℕ} (hqH : qH < 2 ^ 159) (A : Main N)
    {pk : Fin N → PublicKey} (hinj : Function.Injective pk) {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hz0 : z0.1 = Sim.State.init) (hco0 : z0.2.cost = 0) :
    expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0)
        (fun r => (if Event ((some (pk, r.1), r.2.1), r.2.2) then (1 : ℝ≥0∞) else 0) +
          r.2.2.cost) ≤
      stepBound pk * qH := by
  have hpt : ∀ r : Outcome N × SimState N,
      (if Event ((some (pk, r.1), r.2.1), r.2.2) then (1 : ℝ≥0∞) else 0) + r.2.2.cost ≤
        ((if r.2.1.flag then 1 else 0) + r.2.2.cost) +
          (if DigestColl pk r.2.1 r.1.2 then 1 else 0) := by
    intro r
    have hev : Event ((some (pk, r.1), r.2.1), r.2.2) ↔
        r.2.1.flag = true ∨ DigestColl pk r.2.1 r.1.2 := by
      unfold Event
      constructor
      · rintro (h | ⟨pk', o', hEq, h⟩)
        · exact Or.inl h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
          exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨pk, r.1, rfl, h⟩
    by_cases hf : r.2.1.flag = true
    · rw [ite_eq_left (hev.mpr (Or.inl hf)), ite_eq_left hf]
      exact le_self_add
    · by_cases hd : DigestColl pk r.2.1 r.1.2
      · rw [ite_eq_left (hev.mpr (Or.inr hd)), ite_eq_right hf, ite_eq_left hd]
        simp [add_comm]
      · have hno : ¬Event ((some (pk, r.1), r.2.1), r.2.2) :=
          fun h => (hev.mp h).elim hf hd
        rw [ite_eq_right hno, ite_eq_right hf, ite_eq_right hd]
        simp
  have hflag : z0.1.flag = false := by rw [hz0]; rfl
  have hlog0 : z0.1.log = fun _ => none := by rw [hz0]; rfl
  have h1 := lazyFlagCost_play_le qH A pk z0 h0 hflag hco0
  have h2 := digestColl_play_le hqH A hinj h0 hlog0
  calc expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0)
          (fun r => (if Event ((some (pk, r.1), r.2.1), r.2.2) then (1 : ℝ≥0∞) else 0) +
            r.2.2.cost)
      ≤ expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0)
          (fun r => ((if r.2.1.flag then (1 : ℝ≥0∞) else 0) + r.2.2.cost) +
            (if DigestColl pk r.2.1 r.1.2 then 1 else 0)) :=
        expectedValue_mono _ hpt
    _ = expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0)
          (fun r => (if r.2.1.flag then 1 else 0) + r.2.2.cost) +
        Pr{let r ← (simulateQ (gameLazy (N := N)) (play qH A pk)).run z0}[
          DigestColl pk r.2.1 r.1.2] := by
        rw [expectedValue_add, expectedValue_ite_one]
    _ ≤ stepBound pk * playExpectedCost qH A pk (nonDigestStep qH) z0 +
        (2 / 2 ^ digestBits) * playExpectedCost qH A pk (digestStep qH) z0 :=
        add_le_add h1 h2
    _ ≤ stepBound pk * playExpectedCost qH A pk (nonDigestStep qH) z0 +
        stepBound pk * playExpectedCost qH A pk (digestStep qH) z0 :=
        add_le_add le_rfl (mul_le_mul' (two_div_digestBits_le_stepBound pk) le_rfl)
    _ = stepBound pk * playExpectedCost qH A pk (hashStep qH) z0 := by
        rw [← mul_add, ← playExpectedCost_add]
        congr 1
        refine congrArg (fun c => playExpectedCost qH A pk c z0) ?_
        funext t s
        exact nonDigestStep_add_digestStep qH t s
    _ ≤ stepBound pk * qH :=
        mul_le_mul' le_rfl (playExpectedCost_hashStep_le qH A pk z0)

/-! ## Averaging `stepBound` over public-key reveals -/

theorem expectedValue_sharedPairs_lazy_le :
    expectedValue ((simulateQ (lazySim (builder N).graph)
        (sequenceFin fun u : Fin N => revealPublicKey u)).run (State.init, Hidden.State.init ∅))
        (fun w => (sharedPairs w.1 : ℝ≥0∞)) ≤
      ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) := by
  set P := (simulateQ (lazySim (builder N).graph)
    (sequenceFin fun u : Fin N => revealPublicKey u)).run (State.init, Hidden.State.init ∅)
  have hcast : ∀ w : (Fin N → PublicKey) × SimState N,
      (sharedPairs w.1 : ℝ≥0∞) =
        ∑ v : Fin N, ∑ u : Fin N,
          if u < v then (if (w.1 u).parameter = (w.1 v).parameter then (1 : ℝ≥0∞) else 0) else 0 := by
    intro w
    unfold sharedPairs
    push_cast
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u < v <;> by_cases hP : (w.1 u).parameter = (w.1 v).parameter <;>
      simp [huv, hP]
  simp_rw [hcast]
  rw [expectedValue_sum_finset]
  simp_rw [expectedValue_sum_finset]
  rw [← sum_lt_const N (1 / 2 ^ 160)]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · simp only [ite_eq_left huv]
    have hlaw := expectedValue_lazySim_le_average (builder N).graph
      (sequenceFin fun u : Fin N => revealPublicKey u) pkOf
      (fun _ => (List.ofFn fun u : Fin N => pkCoords u).flatten)
      (fun T => revealsT_sequenceFin (T := T) _ _ _ fun u => revealsT_revealPublicKey T u)
      (fun w hw => (linv_after_pks hw).2.2)
      (fun pk => (pk u).parameter = (pk v).parameter)
    exact hlaw.trans (average_param_eq_le (ne_of_lt huv))
  · simp only [ite_eq_right huv]
    exact (expectedValue_const P 0).le

theorem expectedValue_stepBound_lazy_le :
    expectedValue ((simulateQ (lazySim (builder N).graph)
        (sequenceFin fun u : Fin N => revealPublicKey u)).run (State.init, Hidden.State.init ∅))
        (fun w => stepBound w.1) ≤
      max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) + 2 * ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  set P := (simulateQ (lazySim (builder N).graph)
    (sequenceFin fun u : Fin N => revealPublicKey u)).run (State.init, Hidden.State.init ∅)
  have hpoint : ∀ w : (Fin N → PublicKey) × SimState N,
      stepBound w.1 ≤
        max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) + (2 / 2 ^ 160) * (sharedPairs w.1 : ℝ≥0∞) := by
    intro w
    have hsplit : 2 * ((1 + sharedPairs w.1 : ℕ) : ℝ≥0∞) / 2 ^ 160 =
        2 / 2 ^ 160 + (2 / 2 ^ 160) * (sharedPairs w.1 : ℝ≥0∞) := by
      push_cast
      simp only [div_eq_mul_inv]
      ring
    unfold stepBound
    change max (2 * ((1 + sharedPairs w.1 : ℕ) : ℝ≥0∞) / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) ≤ _
    refine max_le ?_ ((le_max_right _ _).trans le_self_add)
    rw [hsplit]
    exact add_le_add (le_max_left _ _) le_rfl
  refine (expectedValue_mono _ hpoint).trans ?_
  rw [expectedValue_add, expectedValue_const, expectedValue_const_mul]
  have hprod : (2 : ℝ≥0∞) / 2 ^ 160 * (((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160)) =
      2 * ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
    have hpow : (2 : ℝ≥0∞) ^ 160 * 2 ^ 160 = 2 ^ 320 := by rw [← pow_add]
    simp only [div_eq_mul_inv, one_mul]
    rw [← hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (pow_ne_top ofNat_ne_top))]
    ring
  calc max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) +
        (2 / 2 ^ 160) * expectedValue P (fun w => (sharedPairs w.1 : ℝ≥0∞))
      ≤ max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) +
        (2 / 2 ^ 160) * (((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl expectedValue_sharedPairs_lazy_le)
    _ = max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) + 2 * ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
        rw [hprod]

/-! ## Combining across `tableGame`, `seededGame`, and `romExperiment` -/

open Classical in
theorem expectedValue_event_tableGame_le {qH : ℕ} (hqH : qH < 2 ^ 159) (A : Main N) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run
        (State.init, Hidden.State.init ∅))
        (fun w => (if Event ((w.1, w.2.1), w.2.2) then (1 : ℝ≥0∞) else 0) + w.2.2.cost) ≤
      (max (2 / 2 ^ 160) ((N : ℝ≥0∞) / 2 ^ 256) + 2 * ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320) *
        qH := by
  unfold tableGame
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  have hinner : ∀ w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run (State.init, Hidden.State.init ∅)),
      expectedValue ((simulateQ (lazySim (builder N).graph)
          (if Function.Injective w.1 then (fun o => some (w.1, o)) <$>
            simulateQ keysImpl (play qH A w.1) else pure none)).run w.2)
          (fun r => (if Event ((r.1, r.2.1), r.2.2) then (1 : ℝ≥0∞) else 0) + r.2.2.cost) ≤
        stepBound w.1 * qH := by
    intro ⟨pk, z0⟩ hw
    obtain ⟨h0, hz0, hco0⟩ := linv_after_pks hw
    by_cases hinj : Function.Injective pk
    · rw [ite_eq_left hinj, simulateQ_map, simulateQ_gameLazy, StateT.run_map, expectedValue_map]
      exact expectedValue_event_play_le hqH A hinj h0 hz0 hco0
    · rw [ite_eq_right hinj, simulateQ_pure, StateT.run_pure, expectedValue_pure]
      have hno : ¬Event ((none, z0.1), z0.2) := by
        unfold Event
        rw [hz0]
        simp [Sim.State.init]
      rw [ite_eq_right hno, hco0, add_zero]
      exact bot_le
  calc _ ≤ expectedValue ((simulateQ (lazySim (builder N).graph)
              (sequenceFin fun u : Fin N => revealPublicKey u)).run
              (State.init, Hidden.State.init ∅)) (fun w => stepBound w.1 * qH) :=
            expectedValue_mono_of_support hinner
    _ = expectedValue ((simulateQ (lazySim (builder N).graph)
              (sequenceFin fun u : Fin N => revealPublicKey u)).run
              (State.init, Hidden.State.init ∅)) (fun w => stepBound w.1) * qH :=
            expectedValue_mul_const _ _ _
    _ ≤ _ := mul_le_mul' expectedValue_stepBound_lazy_le le_rfl

/-- **The game of `N` keys is won with probability at most `forgeryBound N qH`.** -/
theorem average_seededGame_le_forgeryBound (N qH : ℕ) (A : Main N) :
    average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won z.1]) ≤
      forgeryBound N qH := by
  by_cases hqH : qH < 2 ^ 159
  · refine (average_seededGame_le_event qH A).trans ?_
    unfold forgeryBound
    refine add_le_add ?_ (expectedValue_event_tableGame_le hqH A)
    refine average_not_good_le.trans ?_
    gcongr
    exact_mod_cast card_sep_le
  · have hge : 2 ^ 159 ≤ qH := Nat.le_of_not_lt hqH
    have hprob : average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won z.1]) ≤ 1 :=
      (average_mono fun _ => prEvent_le_one _).trans (average_const 1).le
    refine hprob.trans ?_
    unfold forgeryBound
    refine le_trans ?_ le_add_self
    have h1 : (1 : ℝ≥0∞) ≤ (2 / 2 ^ 160) * (qH : ℝ≥0∞) := by
      have h2 : (2 : ℝ≥0∞) ^ 160 = 2 * 2 ^ 159 := by rw [pow_succ']
      have hne0 : (2 : ℝ≥0∞) ^ 160 ≠ 0 := pow_ne_zero _ two_ne_zero
      have hnet : (2 : ℝ≥0∞) ^ 160 ≠ ⊤ := pow_ne_top ofNat_ne_top
      have hq : (2 : ℝ≥0∞) ^ 159 ≤ (qH : ℝ≥0∞) := by exact_mod_cast hge
      calc (1 : ℝ≥0∞) = (2 ^ 160 : ℝ≥0∞) / 2 ^ 160 := (ENNReal.div_self hne0 hnet).symm
        _ = (2 / 2 ^ 160) * (2 ^ 159 : ℝ≥0∞) := by
            rw [h2, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ (2 / 2 ^ 160) * (qH : ℝ≥0∞) := mul_le_mul' le_rfl hq
    exact h1.trans (mul_le_mul' ((le_max_left _ _).trans le_self_add) le_rfl)

/-- **The multi-user random-oracle bound for `N` users of `schemeWithHash`.** -/
theorem muRomBound (N : ℕ) :
    MuRomBound xofReadingOf.cut schemeWithHash N (fun q => forgeryBound N (q + 114)) := by
  intro q main hq
  exact (romWin_le_average_seededGame q main hq).trans
    (average_seededGame_le_forgeryBound N (q + 114) (uMain main))

end leanXMSS.MultiUser.Core

end
