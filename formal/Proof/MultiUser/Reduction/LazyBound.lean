module

public import Proof.MultiUser.Reduction.Won
public import Proof.MultiUser.Simulator.RevealLaw
public import Proof.ScanSigner.Frame

@[expose] public section

/-!
# Bounding `flag` and `cost` under the lazy simulator

Under `lazySim (builder N).graph`, after `revealPublicKey` reveals all `N` public keys `pk`:
* `LInv pk` holds throughout `play qH A pk`: `Fresh`, `known (paramC u) = some (pk u).parameter`,
  `seedC u` and `prfC u` are unrevealed, and `partC (randNode u e m) .lo` is unrevealed until
  `(u, ⟨e, m⟩)` is signed.
* Every `digestInput` query has zero claims and zero targets, so it never changes `flag` or `cost`.
  In particular `signHandler pk` changes `flag` and `cost` by `0`.
* Every non-`digestInput` query in `worldHandler qH` increases `1{flag} + cost` in expectation by
  at most `stepBound pk = max (2 * (1 + sharedPairs pk) / 2^160) (N / 2^256)`: a tweakable-hash
  input claims and aims at digests, any other input claims a seed or a randomizer's secret.

Combining over both phases of `play qH A pk` gives
`E[1{flag} + cost] ≤ stepBound pk * playExpectedCost qH A pk (nonDigestStep qH) z0`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation
  leanXMSS.MultiUser leanXMSS.MultiUser.Sim leanXMSS.MultiUser.Hidden
  leanXMSS.MultiUser.Cover leanXMSS.Security RandomOracleModel

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash

variable {N : ℕ}

/-! ## Lazy handlers and total expected cost of `play` -/

/-- `GameSpec N` answered by `lazySim (builder N).graph` via `keysImpl`. -/
noncomputable def gameLazy : QueryImpl (GameSpec N) (StateT (SimState N) ProbComp) :=
  fun t => simulateQ (lazySim (builder N).graph) (keysImpl t)

theorem simulateQ_gameLazy {α : Type} (X : OracleComp (GameSpec N) α) :
    simulateQ (lazySim (builder N).graph) (simulateQ keysImpl X) = simulateQ (gameLazy (N := N)) X := by
  rw [simulateQ_comp]; rfl

theorem gameLazy_sample (n : ℕ) :
    gameLazy (N := N) (.inl (.inl n)) = lazySample (builder N).graph n :=
  simulateQ_spec_query _ _

theorem gameLazy_hash (x : D) :
    gameLazy (N := N) (.inl (.inr x)) = lazyHash (builder N).graph x :=
  simulateQ_spec_query _ _

theorem simulateQ_gameLazy_askBase (u : Fin N) (e : LeafIndex) (m : Message) :
    simulateQ (gameLazy (N := N)) (askBase u e m) =
      simulateQ (lazySim (builder N).graph) (revealBase u e m) :=
  simulateQ_spec_query _ _

theorem simulateQ_gameLazy_askTail (u : Fin N) (e : LeafIndex) (w : Encoding) :
    simulateQ (gameLazy (N := N)) (askTail u e w) =
      simulateQ (lazySim (builder N).graph) (revealTail u e w) :=
  simulateQ_spec_query _ _

/-- Combined handler for the adversary phase of `play qH A pk` under `gameLazy`. -/
noncomputable def lazyImpl (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (UWorld + SignSpec N) (StateT (GameState N × SimState N) ProbComp) :=
  stack (worldHandler (N := N) qH + signHandler pk) (gameLazy (N := N))

/-- Combined handler for the verification phase of `play qH A pk` under `gameLazy`. -/
noncomputable def lazyWorld (qH : ℕ) :
    QueryImpl UWorld (StateT (GameState N × SimState N) ProbComp) :=
  stack (worldHandler (N := N) qH) (gameLazy (N := N))

/-- Total expected cost of a world-query cost function `cW` across both phases of `play qH A pk`. -/
noncomputable def playExpectedCost (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey)
    (cW : UWorld.Domain → GameState N × SimState N → ℝ≥0∞) (z0 : SimState N) : ℝ≥0∞ :=
  expectedSimulatedCost (lazyImpl qH pk) (Sum.elim cW fun _ _ => 0) (A pk) ({}, z0) +
    expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) fun r =>
      expectedSimulatedCost (lazyWorld qH) cW
        (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2

theorem playExpectedCost_add (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey)
    (c₁ c₂ : UWorld.Domain → GameState N × SimState N → ℝ≥0∞) (z0 : SimState N) :
    playExpectedCost qH A pk (fun t s => c₁ t s + c₂ t s) z0 =
      playExpectedCost qH A pk c₁ z0 + playExpectedCost qH A pk c₂ z0 := by
  unfold playExpectedCost
  have h1 : (Sum.elim (fun t s => c₁ t s + c₂ t s) (fun _ _ => (0 : ℝ≥0∞)) :
      (UWorld + SignSpec N).Domain → GameState N × SimState N → ℝ≥0∞) =
      fun t s => Sum.elim c₁ (fun _ _ => 0) t s + Sum.elim c₂ (fun _ _ => 0) t s := by
    funext t s; rcases t with w | req <;> simp
  rw [h1, expectedSimulatedCost_add]
  have h2 : (fun r : (Fin N × Forgery) × GameState N × SimState N =>
      expectedSimulatedCost (lazyWorld qH) (fun t s => c₁ t s + c₂ t s)
        (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2) =
      fun r => expectedSimulatedCost (lazyWorld qH) c₁
          (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2 +
        expectedSimulatedCost (lazyWorld qH) c₂
          (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2 := by
    funext r; exact expectedSimulatedCost_add _ _ _ _ _
  rw [h2, expectedValue_add]
  ring

theorem playExpectedCost_mono (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey)
    {c₁ c₂ : UWorld.Domain → GameState N × SimState N → ℝ≥0∞}
    (hle : ∀ t s, c₁ t s ≤ c₂ t s) (z0 : SimState N) :
    playExpectedCost qH A pk c₁ z0 ≤ playExpectedCost qH A pk c₂ z0 := by
  refine add_le_add (expectedSimulatedCost_mono _ (fun t s => ?_) _ _)
    (expectedValue_mono _ fun r => expectedSimulatedCost_mono _ hle _ _)
  rcases t with w | req
  · exact hle w s
  · exact le_rfl

/-- Indicator of a budgeted hash query in `worldHandler qH`. -/
def hashStep (qH : ℕ) : UWorld.Domain → GameState N × SimState N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr _, s => if s.1.hashes < qH then 1 else 0

/-- Whether a unified-oracle input is a message-digest input (for any key). -/
def IsAnyDigestInput (x : D) : Prop :=
  ∃ r P root m e, x = .inl (digestInput r P root m e)

open Classical in
/-- Indicator of a budgeted non-digest hash query. -/
noncomputable def nonDigestStep (qH : ℕ) : UWorld.Domain → GameState N × SimState N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr x, s => if s.1.hashes < qH ∧ ¬IsAnyDigestInput x then 1 else 0

open Classical in
/-- Indicator of a budgeted digest hash query. -/
noncomputable def digestStep (qH : ℕ) : UWorld.Domain → GameState N × SimState N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr x, s => if s.1.hashes < qH ∧ IsAnyDigestInput x then 1 else 0

theorem nonDigestStep_add_digestStep (qH : ℕ) (t : UWorld.Domain)
    (s : GameState N × SimState N) :
    nonDigestStep qH t s + digestStep qH t s = hashStep qH t s := by
  rcases t with n | x
  · simp [nonDigestStep, digestStep, hashStep]
  · classical
    simp only [nonDigestStep, digestStep, hashStep]
    by_cases hlt : s.1.hashes < qH
    · by_cases hd : IsAnyDigestInput x <;> simp [hlt, hd]
    · simp [hlt]

/-- `play qH A pk` run under `gameLazy`, split into adversary phase then verification phase. -/
theorem expectedValue_play_gameLazy (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z0 : SimState N)
    (f : Outcome N × SimState N → ℝ≥0∞) :
    expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0) f =
      expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) fun r1 =>
        expectedValue ((simulateQ (lazyWorld qH)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2) fun r2 =>
            f (((r1.1, r2.1), r2.2.1), r2.2.2) := by
  unfold play
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, expectedValue_bind,
    simulateQ_stack, expectedValue_map]
  refine expectedValue_congr_of_support fun r1 _ => ?_
  dsimp only
  rw [StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, expectedValue_map]
  rfl

/-- Total budgeted hash queries across `play qH A pk` are at most `qH`. -/
theorem playExpectedCost_hashStep_le (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z0 : SimState N) :
    playExpectedCost qH A pk (hashStep qH) z0 ≤ qH := by
  let Inv : GameState N × SimState N → Prop := fun s => s.1.hashes ≤ qH
  have hworld_inv : ∀ t s, Inv s → ∀ r ∈ support ((lazyWorld qH t).run s), Inv r.2 := by
    intro t ⟨g, z⟩ hs r hr
    rcases t with n | x
    · simp only [lazyWorld, stack, StateT.run_mk, worldHandler, StateT.run_lift, simulateQ_bind,
        StateT.run_bind, support_map, Set.mem_image] at hr
      obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨y', z''⟩, _, hr2⟩ := hr
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr2
      obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      exact hs
    · simp only [lazyWorld, stack, StateT.run_mk, worldHandler, support_map, Set.mem_image] at hr
      obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
      by_cases hlt : g.hashes < qH
      · rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map] at hr
        obtain ⟨⟨y', z''⟩, _, heq⟩ := hr
        obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        change g.hashes + 1 ≤ qH; omega
      · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hr
        obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        exact hs
  have hsign_hashes : ∀ req (g : GameState N) (z : SimState N) r,
      r ∈ support ((lazyImpl qH pk (.inr req)).run (g, z)) → r.2.1.hashes = g.hashes := by
    intro req g z r hr
    simp only [lazyImpl, stack, StateT.run_mk, QueryImpl.add_apply, signHandler, support_map,
      Set.mem_image] at hr
    obtain ⟨⟨⟨ans, g'⟩, z'⟩, hr, rfl⟩ := hr
    cases hans : g.answer req with
    | some prev =>
      rw [hans, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      rfl
    | none =>
      rw [hans, simulateQ_map, StateT.run_map, support_map] at hr
      obtain ⟨⟨found, z''⟩, _, heq⟩ := hr
      obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      rfl
  have himpl_inv : ∀ t s, Inv s → ∀ r ∈ support ((lazyImpl qH pk t).run s), Inv r.2 := by
    intro t ⟨g, z⟩ hs r hr
    rcases t with w | req
    · exact hworld_inv w (g, z) hs r hr
    · change r.2.1.hashes ≤ qH
      rw [hsign_hashes req g z r hr]
      exact hs
  have hworld_ge : ∀ t (s : GameState N × SimState N), Inv s →
      (s.1.hashes : ℝ≥0∞) + hashStep qH t s ≤
        ∑' r, Pr{let x ← (lazyWorld qH t).run s}[x = r] * (r.2.1.hashes : ℝ≥0∞) := by
    intro t ⟨g, z⟩ _
    change _ ≤ expectedValue ((lazyWorld qH t).run (g, z)) (fun r => (r.2.1.hashes : ℝ≥0∞))
    rcases t with n | x
    · simp only [hashStep, add_zero, lazyWorld, stack, StateT.run_mk, worldHandler, StateT.run_lift,
        simulateQ_bind, StateT.run_bind, expectedValue_map, expectedValue_bind,
        simulateQ_pure, StateT.run_pure, expectedValue_pure]
      rw [expectedValue_const]
    · dsimp only [hashStep, lazyWorld, stack, worldHandler]
      simp only [StateT.run_mk, expectedValue_map]
      by_cases hlt : g.hashes < qH
      · simp only [hlt, ↓reduceIte, simulateQ_map, StateT.run_map, expectedValue_map,
          expectedValue_const, Nat.cast_add, Nat.cast_one, le_rfl]
      · simp only [hlt, ↓reduceIte, add_zero, simulateQ_pure, StateT.run_pure, expectedValue_pure,
          le_rfl]
  have himpl_ge : ∀ t (s : GameState N × SimState N), Inv s →
      (s.1.hashes : ℝ≥0∞) + Sum.elim (hashStep qH) (fun _ _ => 0) t s ≤
        ∑' r, Pr{let x ← (lazyImpl qH pk t).run s}[x = r] * (r.2.1.hashes : ℝ≥0∞) := by
    intro t s hs
    rcases t with w | req
    · exact hworld_ge w s hs
    · simp only [Sum.elim_inr, add_zero]
      change (s.1.hashes : ℝ≥0∞) ≤
        expectedValue ((lazyImpl qH pk (.inr req)).run s) (fun r => (r.2.1.hashes : ℝ≥0∞))
      rw [expectedValue_congr_of_support fun r hr => by rw [hsign_hashes req s.1 s.2 r hr],
        expectedValue_const]
  have h1 := expectedFinal_ge (lazyImpl qH pk) himpl_inv (fun s => (s.1.hashes : ℝ≥0∞))
    (Sum.elim (hashStep qH) fun _ _ => 0) himpl_ge (A pk) ({}, z0) (Nat.zero_le qH)
  have h0 : (({} : GameState N).hashes : ℝ≥0∞) = 0 := by simp
  rw [h0, zero_add] at h1
  have h2 : ∀ r1 ∈ support ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)),
      (r1.2.1.hashes : ℝ≥0∞) + expectedSimulatedCost (lazyWorld qH) (hashStep qH)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 ≤ qH := by
    intro r1 hr1
    have hinv1 : Inv r1.2 := OracleComp.simulateQ_run_preservesInv _ _ himpl_inv _ _
      (Nat.zero_le qH) r1 hr1
    refine (expectedFinal_ge (lazyWorld qH) hworld_inv (fun s => (s.1.hashes : ℝ≥0∞))
      (hashStep qH) hworld_ge _ r1.2 hinv1).trans ?_
    change expectedValue ((simulateQ (lazyWorld qH)
      (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2)
      (fun r2 : Bool × GameState N × SimState N => (r2.2.1.hashes : ℝ≥0∞)) ≤ qH
    refine (expectedValue_mono_of_support fun r2 hr2 => ?_).trans (le_of_eq (expectedValue_const _ _))
    exact Nat.cast_le.mpr (OracleComp.simulateQ_run_preservesInv _ _ hworld_inv _ _ hinv1 r2 hr2)
  unfold playExpectedCost
  calc expectedSimulatedCost (lazyImpl qH pk) (Sum.elim (hashStep qH) fun _ _ => 0) (A pk) ({}, z0) +
        expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r =>
          expectedSimulatedCost (lazyWorld qH) (hashStep qH)
            (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2)
      ≤ expectedFinal (lazyImpl qH pk) (fun s => (s.1.hashes : ℝ≥0∞)) (A pk) ({}, z0) +
        expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r =>
          expectedSimulatedCost (lazyWorld qH) (hashStep qH)
            (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2) :=
          add_le_add h1 le_rfl
    _ = expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r =>
          (r.2.1.hashes : ℝ≥0∞) + expectedSimulatedCost (lazyWorld qH) (hashStep qH)
            (simulateQ uHash (verifyProg (pk r.1.1) r.1.2)) r.2) :=
          (expectedValue_add _ _ _).symm
    _ ≤ expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun _ => (qH : ℝ≥0∞)) :=
          expectedValue_mono_of_support fun r1 hr1 => h2 r1 hr1
    _ = qH := expectedValue_const _ _

/-! ## `LazyAsTable` for key reveals and initial state of `tableGame` -/

theorem lazyAsTable_sequenceFin {α : Type} :
    ∀ {n : ℕ} (f : Fin n → KeyProg N α),
      (∀ i, LazyAsTable (builder N).graph (f i)) →
      LazyAsTable (builder N).graph (sequenceFin f)
  | 0, _, _ => by rw [sequenceFin.eq_1]; exact LazyAsTable.pure _
  | n + 1, f, h => by
    rw [sequenceFin.eq_2]
    exact (h 0).bind fun head =>
      (lazyAsTable_sequenceFin (fun j => f j.succ) (fun j => h j.succ)).bind fun tail =>
        LazyAsTable.pure _

theorem lazyAsTable_revealCoord (c : Coord N) :
    LazyAsTable (builder N).graph (revealCoord c) := LazyAsTable.reveal c

theorem lazyAsTable_revealPart (b : Node N) (t : Tag) :
    LazyAsTable (builder N).graph (revealPart b t) :=
  (lazyAsTable_revealCoord (partC b t)).map _

theorem lazyAsTable_revealPublicKey (u : Fin N) :
    LazyAsTable (builder N).graph (revealPublicKey u) :=
  (lazyAsTable_revealPart (ixNode u rootIx) .lo).bind fun _ =>
    (lazyAsTable_revealCoord (paramC u)).bind fun _ => LazyAsTable.pure _

theorem lazyAsTable_revealBase (u : Fin N) (e : LeafIndex) (m : Message) :
    LazyAsTable (builder N).graph (revealBase u e m) :=
  (lazyAsTable_revealPart (randNode u e m) .lo).map _

theorem lazyAsTable_revealTail (u : Fin N) (e : LeafIndex) (w : Encoding) :
    LazyAsTable (builder N).graph (revealTail u e w) :=
  (lazyAsTable_sequenceFin _ fun _ => lazyAsTable_revealPart _ _).bind fun _ =>
    (lazyAsTable_sequenceFin _ fun _ => lazyAsTable_revealPart _ _).bind fun _ =>
      LazyAsTable.pure _

/-! ## Lazy invariant `LInv` -/

/-- Invariant maintained by `play qH A pk` under `gameLazy`. -/
structure LInv (pk : Fin N → PublicKey) (w : GameState N × SimState N) : Prop where
  fresh : Fresh w.2
  params : ∀ u : Fin N, w.2.2.known (paramC u) = some (pk u).parameter
  noSeed : ∀ u : Fin N, w.2.2.known (seedC u) = none
  noPrf : ∀ u : Fin N, w.2.2.known (prfC u) = none
  noRand : ∀ u e m, w.1.answer (u, ⟨e, m⟩) = none →
    w.2.2.known (partC (randNode u e m) .lo) = none

theorem LInv.of_lazyHash {pk : Fin N → PublicKey} {g g' : GameState N} {z : SimState N}
    (h : LInv pk (g, z)) (hsigned : g'.signed = g.signed) {x : D}
    {w : Rng × SimState N} (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) :
    LInv pk (g', w.2) := by
  have hle := knownLE_of_mem_lazySim (builder N).graph (.inl (.inr x)) hw
  have hnoMatch : ∀ b, findL z.2.known ((builder N).graph.claims x) = some b →
      (∀ u, b ≠ keysNode u) ∧ (∀ u e, b ≠ ixNode u (.secrets e)) ∧
      (∀ u e m, b ≠ randNode u e m) := by
    intro b hfind
    obtain ⟨T, _, hins⟩ := (builder N).build_of_findL hfind
    refine ⟨fun u hb => ?_, fun u e hb => ?_, fun u e m hb => ?_⟩
    · subst hb
      have := hins (seedC u) (by simp [builder, insOf])
      rw [h.noSeed u] at this; simp at this
    · subst hb
      have := hins (seedC u) (by simp [builder, insOf])
      rw [h.noSeed u] at this; simp at this
    · subst hb
      have := hins (prfC u) (by simp [builder, insOf])
      rw [h.noPrf u] at this; simp at this
  have hnone_of : ∀ c, z.2.known c = none →
      (∀ b, findL z.2.known ((builder N).graph.claims x) = some b → c ∉ (builder N).outs b) →
      w.2.2.known c = none := by
    intro c hc hnot
    by_contra hne
    have hsome : (w.2.2.known c).isSome = true := by cases h' : w.2.2.known c <;> simp_all
    rcases known_of_mem_lazyHash (builder N).graph hw hsome with h1 | ⟨b, hfind, hmem⟩
    · simp [hc] at h1
    · exact hnot b hfind hmem
  refine
    { fresh := fresh_of_mem_lazyHash (builder N).graph h.fresh hw
      params := fun u => hle _ _ (h.params u)
      noSeed := fun u => hnone_of (seedC u) (h.noSeed u) fun b _ hmem => by
        obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem; cases ht
      noPrf := fun u => hnone_of (prfC u) (h.noPrf u) fun b hfind hmem => by
        obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
        have hb : b = keysNode u := by cases ht; rfl
        exact (hnoMatch b hfind).1 u hb
      noRand := fun u e m hans => hnone_of (partC (randNode u e m) .lo)
        (h.noRand u e m (by unfold GameState.answer at hans ⊢; rwa [hsigned] at hans))
        fun b hfind hmem => by
          obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
          have hb : b = randNode u e m := by cases ht; rfl
          exact (hnoMatch b hfind).2.2 u e m hb }

theorem linv_after_pks {pk : Fin N → PublicKey} {z : SimState N}
    (hw : (pk, z) ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run (Sim.State.init, Hidden.State.init ∅))) :
    LInv pk ({}, z) ∧ z.1 = Sim.State.init ∧ z.2.cost = 0 := by
  let T : Table N := Hidden.overlay z.2.known fun _ => default
  have hT : KnownT T z.2.known := knownT_overlay z.2.known _
  have hlat := lazyAsTable_sequenceFin (N := N) _ fun u => lazyAsTable_revealPublicKey u
  have hrev := revealsT_sequenceFin (T := T) _ _ _ fun u => revealsT_revealPublicKey T u
  have heq := hlat.eq_of_revealsT hw hT hrev
  obtain ⟨hpk, hz⟩ := Prod.mk.inj heq
  subst hpk
  have hcost : z.2.cost = 0 := by
    have h2 := congrArg Prod.snd hz
    dsimp only at h2
    rw [h2]
    have hfold : ∀ cs (hs : HState (Coord N) (Val (N := N)) D Rng),
        (revealAllT T cs hs).cost = hs.cost := by
      intro cs
      induction cs with
      | nil => intro hs; rfl
      | cons c cs ih => intro hs; rw [revealAllT_cons, ih]; unfold revealStepT; split <;> rfl
    rw [hfold]; rfl
  have hz1 : z.1 = Sim.State.init := congrArg Prod.fst hz
  have hknown_init : KnownT T (Hidden.State.init (κ := Coord N) (R := Val (N := N))
      (∅ : Eager.Cache D Rng)).known := fun c v h => by simp [Hidden.State.init] at h
  have hnot_pk : ∀ c, c ∉ (List.ofFn fun u : Fin N => pkCoords u).flatten → z.2.known c = none := by
    intro c hc
    have h2 := congrArg Prod.snd hz
    dsimp only at h2
    rw [h2]
    by_contra hne
    have hsome : ((revealAllT T (List.ofFn fun u : Fin N => pkCoords u).flatten
        (Hidden.State.init (∅ : Eager.Cache D Rng))).known c).isSome = true := by
      cases h' : (revealAllT T _ _).known c <;> simp_all
    rcases isSome_known_revealAllT T _ _ c hsome with h0 | hmem
    · simp [Hidden.State.init] at h0
    · exact hc hmem
  refine ⟨?_, hz1, hcost⟩
  refine
    { fresh := fun x _ => by
        have h2 := congrArg Prod.snd hz; dsimp only at h2
        rw [h2, revealAllT_base]; rfl
      params := fun u => by
        have h2 := congrArg Prod.snd hz; dsimp only at h2
        rw [h2]
        exact revealAllT_known_of_mem hknown_init
          (List.mem_flatten.mpr ⟨pkCoords u, List.mem_ofFn.mpr ⟨u, rfl⟩, by simp [pkCoords]⟩)
      noSeed := fun u => hnot_pk (seedC u) fun hc => by
        obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
        obtain ⟨u', rfl⟩ := List.mem_ofFn.mp hcs
        simp [pkCoords, seedC, paramC, partC] at hc
      noPrf := fun u => hnot_pk (prfC u) fun hc => by
        obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
        obtain ⟨u', rfl⟩ := List.mem_ofFn.mp hcs
        simp [pkCoords, prfC, paramC, partC, keysNode, ixNode] at hc
      noRand := fun u e m _ => hnot_pk (partC (randNode u e m) .lo) fun hc => by
        obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
        obtain ⟨u', rfl⟩ := List.mem_ofFn.mp hcs
        simp [pkCoords, randNode, paramC, partC, keysNode, ixNode] at hc }

/-! ## Digest inputs have zero claims and zero targets -/

theorem claimsAt_eq_none_of_digest {x : D} (hx : IsAnyDigestInput x) (b : Node N) :
    (builder N).claimsAt b x = none := by
  obtain ⟨r, P, root, m, e, rfl⟩ := hx
  unfold Builder.claimsAt
  rw [dite_eq_right]
  rintro ⟨T, hT⟩
  exact build_ne_digestInput T b r P root m e hT

theorem target_eq_none_of_digest {x : D} (hx : IsAnyDigestInput x) (b : Node N) (y : Rng) :
    target b x y = none := by
  obtain ⟨r, P, root, m, e, rfl⟩ := hx
  cases h : target b (.inl (digestInput r P root m e)) y with
  | none => rfl
  | some cl =>
    exfalso
    rcases b with ⟨u, ⟨⟩ | i | ⟨e', m'⟩⟩
    · simp [target] at h
    · obtain ⟨P', dom', payload', t', hrange', hlen', heq, _, _⟩ := target_eq_some h
      exact digest_ne_tweakable_honest r P P' root m e dom' payload' hlen' heq
    · simp [target] at h

theorem findL_of_digest (known : ∀ c, Option (Val (N := N) c)) {x : D} (hx : IsAnyDigestInput x) :
    findL known ((builder N).graph.claims x) = none := by
  cases h : findL known ((builder N).graph.claims x) with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨cl, hmem, _⟩ := findL_some h
    rw [(builder N).mem_claims] at hmem
    rw [claimsAt_eq_none_of_digest hx b] at hmem
    cases hmem

theorem findCost_of_digest (known : ∀ c, Option (Val (N := N) c)) {x : D} (hx : IsAnyDigestInput x) :
    findCost known ((builder N).graph.claims x) = 0 := by
  refine le_antisymm ((builder N).findCost_le known x |>.trans ?_) zero_le
  rw [Finset.sum_eq_zero]
  intro b _
  simp [Builder.nodeCost, claimsAt_eq_none_of_digest hx b]

theorem targetCost_of_digest (known : ∀ c, Option (Val (N := N) c)) {x : D} (hx : IsAnyDigestInput x)
    (y : Rng) : targetCost known ((builder N).graph.targets x y) = 0 := by
  rw [(builder N).targetCost_eq]
  rw [Finset.sum_eq_zero]
  intro b _
  unfold Builder.siteCost
  change ((target b x y).map (failCost known)).getD 0 = 0
  rw [target_eq_none_of_digest hx b y]; rfl

theorem anyL_of_digest (known : ∀ c, Option (Val (N := N) c)) {x : D} (hx : IsAnyDigestInput x)
    (y : Rng) : anyL known ((builder N).graph.targets x y) = false := by
  cases h : anyL known ((builder N).graph.targets x y) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨b, t, ht, _⟩ := ((builder N).anyL_eq_true known x y).mp h
    change target b x y = some t at ht
    rw [target_eq_none_of_digest hx b y] at ht
    cases ht

theorem lazyHash_digest_preserves_flag_cost {x : D} (hx : IsAnyDigestInput x) {z : SimState N}
    {w : Rng × SimState N} (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) :
    w.2.1.flag = z.1.flag ∧ w.2.2.cost = z.2.cost := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog, findL_of_digest hs.known hx] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, _, rfl⟩ := hw
    simp [hashFreshL, findCost_of_digest hs.known hx, targetCost_of_digest hs.known hx,
      anyL_of_digest hs.known hx]
  · rw [hlog, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact ⟨rfl, rfl⟩

/-! ## Per-query `flag` and `cost` bounds under `LInv` -/

/-- An honest tweakable-hash input: `P ‖ A ‖ payload`, its address in range and its payload of the
honest length. Only its answer can hit a target, and its claims are digests; any other input claims
a seed or a randomizer's secret. -/
def IsTweakable (x : D) : Prop :=
  ∃ (P : PublicParameter) (dom : HashDomain) (payload : HashInput), hashDomainInRange dom ∧
    payload.length = honestLength dom ∧ x = .inl (thInput P (hashDomainFields dom) payload)

/-- Per-query bound on `E[Δ(1{flag} + cost)]` for a non-digest query: a tweakable-hash input claims
and aims at digests, `2 (1 + sharedPairs) / 2^160`; any other input claims a seed or a randomizer's
secret, `N / 2^256`. -/
noncomputable def stepBound (pk : Fin N → PublicKey) : ℝ≥0∞ :=
  max (2 * ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits) ((N : ℝ≥0∞) / 2 ^ 256)

theorem card_val_seedC (u : Fin N) : Fintype.card (Val (seedC u)) = 2 ^ 256 := by
  change Fintype.card (BitVec 256) = 2 ^ 256
  rw [Fintype.card_bitVec]

theorem card_val_prfC (u : Fin N) : Fintype.card (Val (prfC u)) = 2 ^ 256 := by
  change Fintype.card (BitVec (kindWidth .keys .prf)) = 2 ^ 256
  rw [Fintype.card_bitVec]; rfl

theorem card_val_partC {b : Node N} {t : Tag} (hw : width b t = digestBits) :
    Fintype.card (Val (partC b t)) = 2 ^ digestBits := by
  change Fintype.card (BitVec (width b t)) = 2 ^ digestBits
  rw [hw, Fintype.card_bitVec]

theorem failCost_param_ne {known : ∀ c, Option (Val (N := N) c)} {u : Fin N} {P P' : PublicParameter}
    (hkn : known (paramC u) = some P') (hne : P' ≠ P) (rest : List (Claim (Coord N) Val)) :
    failCost known (⟨paramC u, P⟩ :: rest) = 0 := by
  unfold failCost
  rw [ite_eq_right (by rw [hkn]; exact fun h => hne (Option.some.inj h))]
  unfold guessCost
  rw [hkn]; rfl

/-- The claims of a surrogate's input: the parameter, then the seed, of each user. -/
theorem sum_nodeCost_surrogate {pk : Fin N → PublicKey} {known : ∀ c, Option (Val (N := N) c)}
    (hparams : ∀ u, known (paramC u) = some (pk u).parameter) {T₀ : Table N} {u₀ : Fin N}
    {i₀ : Ix} (hsur₀ : i₀.isSurrogate = true) {x : D}
    (hx : x = .inr (surrogateInput (param T₀ u₀) i₀.level (seed T₀ u₀))) :
    ∑ b : Node N, (builder N).nodeCost known x b ≤ (N : ℝ≥0∞) / 2 ^ 256 := by
  have hzero : ∀ b : Node N, (∀ u, b ≠ ixNode u i₀) → (builder N).nodeCost known x b = 0 := by
    intro b hb
    unfold Builder.nodeCost
    cases h : (builder N).claimsAt b x with
    | none => rfl
    | some cl =>
      exfalso
      obtain ⟨T', hT', _⟩ := (builder N).claimsAt_eq_some h
      change build T' b = x at hT'
      rw [hx] at hT'
      rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
      · rw [build_keys] at hT'
        exact keysInput_ne_surrogateInput _ _ _ _ (Sum.inr.inj hT')
      · rcases build_ix T' u i with ⟨e, rfl, hb', -⟩ | ⟨hsur, hb', -⟩ | ⟨dom, -, hb', -⟩ <;>
          rw [hb'] at hT'
        · exact secretsInput_ne_surrogateInput _ _ _ _ _ _ (Sum.inr.inj hT')
        · obtain ⟨-, hz, -⟩ :=
            surrogateInput_inj (Ix.level_lt hsur) (Ix.level_lt hsur₀) (Sum.inr.inj hT')
          exact hb u (by rw [Ix.eq_of_level hsur hsur₀ hz])
        · cases hT'
      · rw [build_rand] at hT'; cases hT'
  have hle : ∀ u : Fin N, (builder N).nodeCost known x (ixNode u i₀) ≤ 1 / 2 ^ 256 := by
    intro u
    unfold Builder.nodeCost
    cases h : (builder N).claimsAt (ixNode u i₀) x with
    | none => exact zero_le
    | some cl =>
      obtain ⟨T', _, rfl⟩ := (builder N).claimsAt_eq_some h
      dsimp only [Option.map_some, Option.getD_some]
      rw [show (builder N).ins T' (ixNode u i₀) = insOf (ixNode u i₀) from rfl,
        insOf_surrogate u hsur₀]
      change failCost known [⟨paramC u, param T' u⟩, ⟨seedC u, T' (seedC u)⟩] ≤ _
      by_cases hP : (pk u).parameter = param T' u
      · unfold failCost
        rw [ite_eq_left (by rw [hparams u, hP]; rfl)]
        refine failCost_le known _ _ fun e he => ?_
        simp only [List.mem_singleton] at he
        subst he; rw [card_val_seedC, Nat.cast_pow, Nat.cast_ofNat]
      · rw [failCost_param_ne (hparams u) hP]; exact zero_le
  calc ∑ b : Node N, (builder N).nodeCost known x b
      = ∑ u : Fin N, (builder N).nodeCost known x (ixNode u i₀) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun u : Fin N => ixNode u i₀))]
        · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
        · intro b _ hb
          exact hzero b fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
    _ ≤ ∑ _u : Fin N, (1 : ℝ≥0∞) / 2 ^ 256 := Finset.sum_le_sum fun u _ => hle u
    _ = (N : ℝ≥0∞) / 2 ^ 256 := by simp [div_eq_mul_inv]

open Classical in
theorem findCost_le_of_params {pk : Fin N → PublicKey} {known : ∀ c, Option (Val (N := N) c)}
    (hparams : ∀ u, known (paramC u) = some (pk u).parameter) (x : D) :
    findCost known ((builder N).graph.claims x) ≤
      if IsTweakable x then ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits
      else (N : ℝ≥0∞) / 2 ^ 256 := by
  refine ((builder N).findCost_le known x).trans ?_
  have hsum_users : ∀ (P : PublicParameter) (f : Fin N → ℝ≥0∞) (c : ℝ≥0∞),
      (∀ u, f u ≤ if (pk u).parameter = P then c else 0) →
      (∑ u : Fin N, f u) ≤ ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) * c := by
    intro P f c hf
    calc ∑ u : Fin N, f u
        ≤ ∑ u : Fin N, if (pk u).parameter = P then c else 0 := Finset.sum_le_sum fun u _ => hf u
      _ = ((Finset.univ.filter fun u : Fin N => (pk u).parameter = P).card : ℝ≥0∞) * c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) * c :=
          mul_le_mul' (Nat.cast_le.mpr (card_users_with_param_le pk P)) le_rfl
  by_cases hex : ∃ b, ((builder N).claimsAt b x).isSome = true
  · obtain ⟨b₀, hb₀⟩ := hex
    obtain ⟨cl₀, hcl₀⟩ := Option.isSome_iff_exists.mp hb₀
    obtain ⟨T₀, hT₀, _⟩ := (builder N).claimsAt_eq_some hcl₀
    change build T₀ b₀ = x at hT₀
    rcases b₀ with ⟨u₀, ⟨⟩ | i₀ | ⟨e₀, m₀⟩⟩
    · -- `x = .inr (keysInput (seed T₀ u₀))`
      have hx : x = .inr (keysInput (seed T₀ u₀)) := hT₀.symm.trans (build_keys T₀ u₀)
      have hzero : ∀ b : Node N, (∀ u, b ≠ keysNode u) → (builder N).nodeCost known x b = 0 := by
        intro b hb
        unfold Builder.nodeCost
        cases h : (builder N).claimsAt b x with
        | none => rfl
        | some cl =>
          exfalso
          obtain ⟨T', hT', _⟩ := (builder N).claimsAt_eq_some h
          change build T' b = x at hT'
          rw [hx] at hT'
          rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
          · exact hb u rfl
          · cases hdom : i.domain with
            | none =>
              cases i with
              | secrets e =>
                rw [build_secrets] at hT'
                exact keysInput_ne_secretsInput _ _ _ _ (Sum.inr.inj hT'.symm)
              | chain _ _ _ => simp [Ix.domain, Ix.address, Ix.isSurrogate_chain] at hdom
              | leaf ℓe =>
                have hsur := Ix.isSurrogate_of_domain_none hdom (by simp)
                rw [build_surrogate T' u hsur] at hT'
                exact keysInput_ne_surrogateInput _ _ _ _ (Sum.inr.inj hT').symm
              | node ℓl ℓj =>
                have hsur := Ix.isSurrogate_of_domain_none hdom (by simp)
                rw [build_surrogate T' u hsur] at hT'
                exact keysInput_ne_surrogateInput _ _ _ _ (Sum.inr.inj hT').symm
            | some dom =>
              rw [build_tweak T' u hdom] at hT'; cases hT'
          · rw [build_rand] at hT'; cases hT'
      have hle_k : ∀ u : Fin N, (builder N).nodeCost known x (keysNode u) ≤ 1 / 2 ^ 256 := by
        intro u
        unfold Builder.nodeCost
        cases h : (builder N).claimsAt (keysNode u) x with
        | none => exact zero_le
        | some cl =>
          obtain ⟨T', _, rfl⟩ := (builder N).claimsAt_eq_some h
          dsimp only [Option.map_some, Option.getD_some]
          refine failCost_le known _ _ fun e he => ?_
          simp only [builder, insOf, List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; rw [card_val_seedC, Nat.cast_pow, Nat.cast_ofNat]
      calc ∑ b : Node N, (builder N).nodeCost known x b
          = ∑ u : Fin N, (builder N).nodeCost known x (keysNode u) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (keysNode (N := N))))]
            · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
            · intro b _ hb
              exact hzero b fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
        _ ≤ ∑ _u : Fin N, (1 : ℝ≥0∞) / 2 ^ 256 := Finset.sum_le_sum fun u _ => hle_k u
        _ = (N : ℝ≥0∞) / 2 ^ 256 := by simp [div_eq_mul_inv]
        _ ≤ _ := (ite_eq_right (by rintro ⟨_, _, _, _, _, h⟩; rw [hx] at h; cases h)).ge
    · cases hdom₀ : i₀.domain with
      | none =>
        cases i₀ with
        | secrets e₀ =>
          have hx : x = .inr (secretsInput (param T₀ u₀) e₀ (seed T₀ u₀)) :=
            hT₀.symm.trans (build_secrets T₀ u₀ e₀)
          have hzero : ∀ b : Node N, (∀ u, b ≠ ixNode u (.secrets e₀)) →
              (builder N).nodeCost known x b = 0 := by
            intro b hb
            unfold Builder.nodeCost
            cases h : (builder N).claimsAt b x with
            | none => rfl
            | some cl =>
              exfalso
              obtain ⟨T', hT', _⟩ := (builder N).claimsAt_eq_some h
              change build T' b = x at hT'
              rw [hx] at hT'
              rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
              · rw [build_keys] at hT'
                exact keysInput_ne_secretsInput _ _ _ _ (Sum.inr.inj hT')
              · cases hdom : i.domain with
                | none =>
                  cases i with
                  | secrets e =>
                    rw [build_secrets] at hT'
                    obtain ⟨_, he, _⟩ := secretsInput_inj (Sum.inr.inj hT')
                    exact hb u (by rw [he])
                  | chain _ _ _ => simp [Ix.domain, Ix.address, Ix.isSurrogate_chain] at hdom
                  | leaf ℓe =>
                    have hsur := Ix.isSurrogate_of_domain_none hdom (by simp)
                    rw [build_surrogate T' u hsur] at hT'
                    exact secretsInput_ne_surrogateInput _ _ _ _ _ _ (Sum.inr.inj hT').symm
                  | node ℓl ℓj =>
                    have hsur := Ix.isSurrogate_of_domain_none hdom (by simp)
                    rw [build_surrogate T' u hsur] at hT'
                    exact secretsInput_ne_surrogateInput _ _ _ _ _ _ (Sum.inr.inj hT').symm
                | some dom =>
                  rw [build_tweak T' u hdom] at hT'; cases hT'
              · rw [build_rand] at hT'; cases hT'
          have hle_s : ∀ u : Fin N, (builder N).nodeCost known x (ixNode u (.secrets e₀)) ≤
              1 / 2 ^ 256 := by
            intro u
            unfold Builder.nodeCost
            cases h : (builder N).claimsAt (ixNode u (.secrets e₀)) x with
            | none => exact zero_le
            | some cl =>
              obtain ⟨T', _, rfl⟩ := (builder N).claimsAt_eq_some h
              dsimp only [Option.map_some, Option.getD_some]
              simp only [builder, insOf, List.map_cons, List.map_nil]
              change failCost known [⟨paramC u, param T' u⟩, ⟨seedC u, T' (seedC u)⟩] ≤ _
              by_cases hP : (pk u).parameter = param T' u
              · unfold failCost
                rw [ite_eq_left (by rw [hparams u, hP]; rfl)]
                refine failCost_le known _ _ fun e he => ?_
                simp only [List.mem_singleton] at he
                subst he; rw [card_val_seedC, Nat.cast_pow, Nat.cast_ofNat]
              · rw [failCost_param_ne (hparams u) hP]; exact zero_le
          calc ∑ b : Node N, (builder N).nodeCost known x b
              = ∑ u : Fin N, (builder N).nodeCost known x (ixNode u (.secrets e₀)) := by
                rw [← Finset.sum_subset (Finset.subset_univ
                  (Finset.univ.image fun u : Fin N => ixNode u (.secrets e₀)))]
                · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
                · intro b _ hb
                  exact hzero b fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
            _ ≤ ∑ _u : Fin N, (1 : ℝ≥0∞) / 2 ^ 256 := Finset.sum_le_sum fun u _ => hle_s u
            _ = (N : ℝ≥0∞) / 2 ^ 256 := by simp [div_eq_mul_inv]
            _ ≤ _ := (ite_eq_right (by rintro ⟨_, _, _, _, _, h⟩; rw [hx] at h; cases h)).ge
        | chain _ _ _ => simp [Ix.domain, Ix.address, Ix.isSurrogate_chain] at hdom₀
        | leaf ℓe =>
          have hsur₀ := Ix.isSurrogate_of_domain_none hdom₀ (by simp)
          have hx := hT₀.symm.trans (build_surrogate T₀ u₀ hsur₀)
          exact (sum_nodeCost_surrogate hparams hsur₀ hx).trans
            (ite_eq_right (by rintro ⟨_, _, _, _, _, h⟩; rw [hx] at h; cases h)).ge
        | node ℓl ℓj =>
          have hsur₀ := Ix.isSurrogate_of_domain_none hdom₀ (by simp)
          have hx := hT₀.symm.trans (build_surrogate T₀ u₀ hsur₀)
          exact (sum_nodeCost_surrogate hparams hsur₀ hx).trans
            (ite_eq_right (by rintro ⟨_, _, _, _, _, h⟩; rw [hx] at h; cases h)).ge
      | some dom₀ =>
        have hx : x = .inl (thInput (param T₀ u₀) (hashDomainFields dom₀) (i₀.payload (lab T₀ u₀))) :=
          hT₀.symm.trans (build_tweak T₀ u₀ hdom₀)
        have hzero : ∀ b : Node N, (∀ u, b ≠ ixNode u i₀) →
            (builder N).nodeCost known x b = 0 := by
          intro b hb
          unfold Builder.nodeCost
          cases h : (builder N).claimsAt b x with
          | none => rfl
          | some cl =>
            exfalso
            obtain ⟨T', hT', _⟩ := (builder N).claimsAt_eq_some h
            change build T' b = x at hT'
            rw [hx] at hT'
            rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
            · rw [build_keys] at hT'; cases hT'
            · cases hdom' : i.domain with
              | none =>
                cases i with
                | secrets e => rw [build_secrets] at hT'; cases hT'
                | chain _ _ _ => simp [Ix.domain, Ix.address, Ix.isSurrogate_chain] at hdom'
                | leaf ℓe =>
                  have hsur := Ix.isSurrogate_of_domain_none hdom' (by simp)
                  rw [build_surrogate T' u hsur] at hT'
                  cases hT'
                | node ℓl ℓj =>
                  have hsur := Ix.isSurrogate_of_domain_none hdom' (by simp)
                  rw [build_surrogate T' u hsur] at hT'
                  cases hT'
              | some dom' =>
                rw [build_tweak T' u hdom'] at hT'
                obtain ⟨_, hf, _⟩ := thInput_inj (Sum.inl.inj hT')
                have hdeq := hashDomainFields_inj (Ix.domain_inRange hdom')
                  (Ix.domain_inRange hdom₀) hf
                rw [hdeq] at hdom'
                exact hb u (by rw [Ix.eq_of_domain hdom' hdom₀])
            · rw [build_rand] at hT'
              exact randomizer_ne_tweakable_honest _ _ _ _ _ dom₀ _
                (Ix.payload_length (lab T₀ u₀) hdom₀) (Sum.inl.inj hT')
        have hle_t : ∀ u : Fin N, (builder N).nodeCost known x (ixNode u i₀) ≤
            if (pk u).parameter = param T₀ u₀ then 1 / 2 ^ digestBits else 0 := by
          intro u
          unfold Builder.nodeCost
          cases h : (builder N).claimsAt (ixNode u i₀) x with
          | none => exact zero_le
          | some cl =>
            obtain ⟨T', hT', rfl⟩ := (builder N).claimsAt_eq_some h
            dsimp only [Option.map_some, Option.getD_some]
            change build T' (ixNode u i₀) = x at hT'
            rw [hx, build_tweak T' u hdom₀] at hT'
            obtain ⟨hP, _, _⟩ := thInput_inj (Sum.inl.inj hT')
            have hins : (builder N).ins T' (ixNode u i₀) =
                paramC u :: i₀.reads.map fun p => partC (ixNode u p.1) p.2 := insOf_tweak u hdom₀
            rw [hins, List.map_cons]
            change failCost known (⟨paramC u, param T' u⟩ :: _) ≤ _
            by_cases hPu : (pk u).parameter = param T₀ u₀
            · rw [ite_eq_left hPu]
              unfold failCost
              rw [ite_eq_left (by rw [hparams u, hPu, ← hP]; rfl)]
              refine failCost_le known _ _ fun e he => ?_
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
              rw [card_val_partC (b := ixNode u p.1) (t := p.2) (Ix.width_reads hp),
                Nat.cast_pow, Nat.cast_ofNat]
            · rw [ite_eq_right hPu, failCost_param_ne (hparams u) (by rw [← hP] at hPu; exact hPu)]
        calc ∑ b : Node N, (builder N).nodeCost known x b
            = ∑ u : Fin N, (builder N).nodeCost known x (ixNode u i₀) := by
              rw [← Finset.sum_subset (Finset.subset_univ
                (Finset.univ.image fun u : Fin N => ixNode u i₀))]
              · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
              · intro b _ hb
                exact hzero b fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
          _ ≤ ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) * (1 / 2 ^ digestBits) :=
              hsum_users (param T₀ u₀) _ _ hle_t
          _ = ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits := by rw [mul_one_div]
          _ ≤ _ := (ite_eq_left ⟨param T₀ u₀, dom₀, i₀.payload (lab T₀ u₀),
              Ix.domain_inRange hdom₀, Ix.payload_length _ hdom₀, hx⟩).ge
    · -- `x = .inl (randomizerInput (prf T₀ u₀) (param T₀ u₀) m₀ e₀)`
      have hx : x = .inl (randomizerInput (prf T₀ u₀) (param T₀ u₀) m₀ e₀) :=
        hT₀.symm.trans (build_rand T₀ u₀ e₀ m₀)
      have hzero : ∀ b : Node N, (∀ u, b ≠ randNode u e₀ m₀) →
          (builder N).nodeCost known x b = 0 := by
        intro b hb
        unfold Builder.nodeCost
        cases h : (builder N).claimsAt b x with
        | none => rfl
        | some cl =>
          exfalso
          obtain ⟨T', hT', _⟩ := (builder N).claimsAt_eq_some h
          change build T' b = x at hT'
          rw [hx] at hT'
          rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
          · rw [build_keys] at hT'; cases hT'
          · cases hdom' : i.domain with
            | none =>
              cases i with
              | secrets e => rw [build_secrets] at hT'; cases hT'
              | chain _ _ _ => simp [Ix.domain, Ix.address, Ix.isSurrogate_chain] at hdom'
              | leaf ℓe =>
                have hsur := Ix.isSurrogate_of_domain_none hdom' (by simp)
                rw [build_surrogate T' u hsur] at hT'
                cases hT'
              | node ℓl ℓj =>
                have hsur := Ix.isSurrogate_of_domain_none hdom' (by simp)
                rw [build_surrogate T' u hsur] at hT'
                cases hT'
            | some dom' =>
              rw [build_tweak T' u hdom'] at hT'
              exact randomizer_ne_tweakable_honest _ _ _ _ _ dom' _
                (Ix.payload_length (lab T' u) hdom') (Sum.inl.inj hT'.symm)
          · rw [build_rand] at hT'
            obtain ⟨_, _, hm, he⟩ := randomizerInput_inj (Sum.inl.inj hT')
            exact hb u (by rw [hm, he])
      have hle_r : ∀ u : Fin N, (builder N).nodeCost known x (randNode u e₀ m₀) ≤ 1 / 2 ^ 256 := by
        intro u
        unfold Builder.nodeCost
        cases h : (builder N).claimsAt (randNode u e₀ m₀) x with
        | none => exact zero_le
        | some cl =>
          obtain ⟨T', _, rfl⟩ := (builder N).claimsAt_eq_some h
          dsimp only [Option.map_some, Option.getD_some]
          simp only [builder, insOf, List.map_cons, List.map_nil]
          change failCost known [⟨paramC u, param T' u⟩, ⟨prfC u, T' (prfC u)⟩] ≤ _
          by_cases hP : (pk u).parameter = param T' u
          · unfold failCost
            rw [ite_eq_left (by rw [hparams u, hP]; rfl)]
            refine failCost_le known _ _ fun e he => ?_
            simp only [List.mem_singleton] at he
            subst he; rw [card_val_prfC, Nat.cast_pow, Nat.cast_ofNat]
          · rw [failCost_param_ne (hparams u) hP]; exact zero_le
      calc ∑ b : Node N, (builder N).nodeCost known x b
          = ∑ u : Fin N, (builder N).nodeCost known x (randNode u e₀ m₀) := by
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.image fun u : Fin N => randNode u e₀ m₀))]
            · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
            · intro b _ hb
              exact hzero b fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
        _ ≤ ∑ _u : Fin N, (1 : ℝ≥0∞) / 2 ^ 256 := Finset.sum_le_sum fun u _ => hle_r u
        _ = (N : ℝ≥0∞) / 2 ^ 256 := by simp [div_eq_mul_inv]
        _ ≤ _ := (ite_eq_right (by
            rintro ⟨_, _, _, -, hlen, h⟩
            rw [hx] at h
            exact randomizer_ne_tweakable_honest _ _ _ _ _ _ _ hlen (Sum.inl.inj h))).ge
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro b _
      have hnone : (builder N).claimsAt b x = none := by
        cases h : (builder N).claimsAt b x with
        | none => rfl
        | some cl => exact absurd ⟨b, by simp [h]⟩ hex
      simp [Builder.nodeCost, hnone]

theorem average_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ≥0∞) :
    average (fun p : α × β => f p.1) = average f := by
  rw [average_prod]
  exact congrArg average (funext fun x => average_const (α := β) (f x))

theorem average_truncateHash_eq (d : Digest) :
    average (fun y : Rng => if truncateHash y.1 = d then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ digestBits := by
  rw [average_fst (α := HashOutput) (β := XofOutput) (fun h => if truncateHash h = d then (1 : ℝ≥0∞) else 0)]
  have h2 := average_equiv loHiEquiv (fun p : Digest × BitVec (256 - digestBits) =>
    if p.1 = d then (1 : ℝ≥0∞) else 0)
  change average (fun h : HashOutput => if (loHiEquiv h).1 = d then (1 : ℝ≥0∞) else 0) = _
  rw [h2, average_fst (α := Digest) (β := BitVec (256 - digestBits))
    (fun x => if x = d then (1 : ℝ≥0∞) else 0)]
  unfold average
  rw [Finset.sum_ite_eq' Finset.univ d (fun _ => (1 : ℝ≥0∞))]
  simp [Fintype.card_bitVec, div_eq_mul_inv]

open Classical in
theorem average_flag_add_targetCost_le {pk : Fin N → PublicKey}
    {known : ∀ c, Option (Val (N := N) c)}
    (hparams : ∀ u, known (paramC u) = some (pk u).parameter) (x : D) :
    average (fun y : Rng =>
        (if anyL known ((builder N).graph.targets x y) then (1 : ℝ≥0∞) else 0) +
          targetCost known ((builder N).graph.targets x y)) ≤
      if IsTweakable x then ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits else 0 := by
  -- For a fixed `x`, either `x = .inl (thInput P (hashDomainFields dom) payload)` with `aim dom = some (i, t)`,
  -- or `target b x y = none` for all `b, y`.
  by_cases hex : ∃ (P : PublicParameter) (dom : HashDomain) (payload : HashInput) (i : Ix) (t : Tag),
      hashDomainInRange dom ∧ payload.length = honestLength dom ∧
      x = .inl (thInput P (hashDomainFields dom) payload) ∧ aim dom = some (i, t)
  · obtain ⟨P, dom, payload, i, t, hrange, hlen, rfl, haim⟩ := hex
    rw [ite_eq_left ⟨P, dom, payload, hrange, hlen, rfl⟩]
    have htarget_none : ∀ (b : Node N) y, (∀ u : Fin N, b ≠ ixNode u i) →
        target b (.inl (thInput P (hashDomainFields dom) payload)) y = none := by
      intro b y hb
      cases h : target b (.inl (thInput P (hashDomainFields dom) payload)) y with
      | none => rfl
      | some cl =>
        exfalso
        rcases b with ⟨u, ⟨⟩ | i' | ⟨e', m'⟩⟩
        · simp [target] at h
        · obtain ⟨P', dom', payload', t', hrange', -, heq, haim', _⟩ := target_eq_some h
          obtain ⟨-, hf, -⟩ := thInput_inj heq
          obtain rfl := hashDomainFields_inj hrange hrange' hf
          rw [haim] at haim'
          exact hb u (by rw [(Prod.mk.inj (Option.some.inj haim')).1])
        · simp [target] at h
    have htarget_eq : ∀ (u : Fin N) (y : Rng), target (ixNode u i) (.inl (thInput P (hashDomainFields dom) payload)) y =
        some [⟨paramC u, P⟩, ⟨partC (ixNode u i) t, ofDigest (truncateHash y.1)⟩] := by
      intro u y
      cases h : target (ixNode u i) (.inl (thInput P (hashDomainFields dom) payload)) y with
      | none =>
        exfalso
        simp only [target, ixNode] at h
        split at h
        · exact absurd h (by simp)
        · rename_i hnot
          exact hnot ⟨(P, dom, payload, t), hrange, hlen, rfl, haim⟩
      | some cl =>
        obtain ⟨P', dom', payload', t', hrange', -, heq, haim', rfl⟩ := target_eq_some h
        obtain ⟨hP, hf, -⟩ := thInput_inj heq
        obtain rfl := hashDomainFields_inj hrange hrange' hf
        rw [haim] at haim'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj haim')
        rw [hP]
    have hpoint : ∀ y : Rng,
        (if anyL known ((builder N).graph.targets (.inl (thInput P (hashDomainFields dom) payload)) y)
          then (1 : ℝ≥0∞) else 0) +
          targetCost known ((builder N).graph.targets (.inl (thInput P (hashDomainFields dom) payload)) y) ≤
        ∑ u : Fin N,
          if (pk u).parameter = P then
            match known (partC (ixNode u i) t) with
            | none => (1 : ℝ≥0∞) / 2 ^ digestBits
            | some v => if asDigest v = truncateHash y.1 then 1 else 0
          else 0 := by
      intro y
      have hany_le : (if anyL known ((builder N).graph.targets
            (.inl (thInput P (hashDomainFields dom) payload)) y) then (1 : ℝ≥0∞) else 0) ≤
          ∑ u : Fin N, if (pk u).parameter = P then
            match known (partC (ixNode u i) t) with
            | none => 0
            | some v => if asDigest v = truncateHash y.1 then 1 else 0
          else 0 := by
        by_cases ha : anyL known ((builder N).graph.targets
            (.inl (thInput P (hashDomainFields dom) payload)) y) = true
        · rw [ite_eq_left ha]
          obtain ⟨b, cl, hcl, hall⟩ := ((builder N).anyL_eq_true known _ y).mp ha
          change target b (.inl (thInput P (hashDomainFields dom) payload)) y = some cl at hcl
          obtain ⟨u, rfl⟩ : ∃ u : Fin N, b = ixNode u i := by
            by_contra hno; push Not at hno
            rw [htarget_none b y hno] at hcl; cases hcl
          rw [htarget_eq u y] at hcl
          obtain rfl := Option.some.inj hcl
          have hP : (pk u).parameter = P := by
            have h1 := hall ⟨paramC u, P⟩ (by simp)
            rw [hparams u] at h1; exact Option.some.inj h1
          have hv : known (partC (ixNode u i) t) = some (ofDigest (truncateHash y.1)) :=
            hall ⟨partC (ixNode u i) t, ofDigest (truncateHash y.1)⟩ (by simp)
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ u))
          rw [ite_eq_left hP, hv]
          have hw : width (ixNode u i) t = digestBits := aim_width haim
          have has : asDigest (ofDigest (w := width (ixNode u i) t) (truncateHash y.1)) =
              truncateHash y.1 := by
            unfold asDigest ofDigest
            apply BitVec.eq_of_toNat_eq
            simp [hw]
          dsimp only
          rw [ite_eq_left has]
        · rw [ite_eq_right ha]; exact zero_le
      have htc_le : targetCost known ((builder N).graph.targets
            (.inl (thInput P (hashDomainFields dom) payload)) y) ≤
          ∑ u : Fin N, if (pk u).parameter = P then
            match known (partC (ixNode u i) t) with
            | none => (1 : ℝ≥0∞) / 2 ^ digestBits
            | some _ => 0
          else 0 := by
        rw [(builder N).targetCost_eq]
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun u : Fin N => ixNode u i))]
        · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by cases h; rfl)]
          refine Finset.sum_le_sum fun u _ => ?_
          unfold Builder.siteCost
          dsimp only [builder]
          rw [htarget_eq u y]
          dsimp only [Option.map_some, Option.getD_some]
          by_cases hP : (pk u).parameter = P
          · rw [ite_eq_left hP]
            unfold failCost
            rw [ite_eq_left (by rw [hparams u, hP]; rfl)]
            cases hv : known (partC (ixNode u i) t) with
            | none =>
              unfold failCost
              rw [ite_eq_right (by rw [hv]; simp)]
              unfold guessCost
              rw [hv, Option.isSome_none, ite_eq_right (by decide)]
              dsimp only
              rw [card_val_partC (b := ixNode u i) (t := t) (aim_width haim),
                Nat.cast_pow, Nat.cast_ofNat]
            | some v =>
              unfold failCost
              split_ifs
              · exact zero_le
              · unfold guessCost; rw [hv]; exact zero_le
          · rw [ite_eq_right hP, failCost_param_ne (hparams u) hP]
        · intro b _ hb
          unfold Builder.siteCost
          dsimp only [builder]
          rw [htarget_none b y fun u heq => hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)]
          rfl
      refine (add_le_add hany_le htc_le).trans (le_of_eq ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hP : (pk u).parameter = P
      · rw [ite_eq_left hP, ite_eq_left hP, ite_eq_left hP]
        cases known (partC (ixNode u i) t) <;> simp
      · simp [hP]
    refine (average_mono hpoint).trans ?_
    rw [average_sum_finset]
    calc ∑ u : Fin N, average (fun y : Rng =>
            if (pk u).parameter = P then
              match known (partC (ixNode u i) t) with
              | none => (1 : ℝ≥0∞) / 2 ^ digestBits
              | some v => if asDigest v = truncateHash y.1 then 1 else 0
            else 0)
        ≤ ∑ u : Fin N, if (pk u).parameter = P then (1 : ℝ≥0∞) / 2 ^ digestBits else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hP : (pk u).parameter = P
          · rw [ite_eq_left hP]
            have heq0 : (fun y : Rng => if (pk u).parameter = P then
                match known (partC (ixNode u i) t) with
                | none => (1 : ℝ≥0∞) / 2 ^ digestBits
                | some v => if asDigest v = truncateHash y.1 then 1 else 0
                else 0) = (fun y : Rng =>
                match known (partC (ixNode u i) t) with
                | none => (1 : ℝ≥0∞) / 2 ^ digestBits
                | some v => if asDigest v = truncateHash y.1 then 1 else 0) :=
              funext fun _ => ite_eq_left hP
            rw [heq0]
            cases known (partC (ixNode u i) t) with
            | none => exact (average_const _).le
            | some v =>
              have heq : (fun y : Rng => if asDigest v = truncateHash y.1 then (1 : ℝ≥0∞) else 0) =
                  (fun y : Rng => if truncateHash y.1 = asDigest v then (1 : ℝ≥0∞) else 0) :=
                funext fun y => by simp [eq_comm]
              rw [heq, average_truncateHash_eq]
          · simp [hP, average_const]
      _ = ((Finset.univ.filter fun u : Fin N => (pk u).parameter = P).card : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ digestBits) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits := by
          rw [mul_one_div]
          exact ENNReal.div_le_div_right (Nat.cast_le.mpr (card_users_with_param_le pk P)) _
  · have hnone : ∀ (b : Node N) y, target b x y = none := by
      intro b y
      cases h : target b x y with
      | none => rfl
      | some cl =>
        exfalso
        rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
        · simp [target] at h
        · cases x with
          | inr _ => simp [target] at h
          | inl x' =>
            obtain ⟨P, dom, payload, t, hrange, hlen, heq, haim, _⟩ := target_eq_some h
            exact hex ⟨P, dom, payload, i, t, hrange, hlen, congrArg Sum.inl heq, haim⟩
        · simp [target] at h
    have hzero : ∀ y : Rng,
        (if anyL known ((builder N).graph.targets x y) then (1 : ℝ≥0∞) else 0) +
          targetCost known ((builder N).graph.targets x y) = 0 := by
      intro y
      have ha : anyL known ((builder N).graph.targets x y) = false := by
        cases h : anyL known ((builder N).graph.targets x y) with
        | false => rfl
        | true =>
          obtain ⟨b, t, ht, _⟩ := ((builder N).anyL_eq_true known x y).mp h
          dsimp only [builder] at ht
          rw [hnone b y] at ht; cases ht
      have htc : targetCost known ((builder N).graph.targets x y) = 0 := by
        rw [(builder N).targetCost_eq]
        exact Finset.sum_eq_zero fun b _ => by simp [Builder.siteCost, builder, hnone b y]
      rw [ha, htc]; simp
    simp_rw [hzero]
    rw [average_const]; exact zero_le

/-! ## Step bounds on `flag + cost` -/

/-- Potential `1{flag} + cost` on `GameState N × SimState N`. -/
def flagCost (w : GameState N × SimState N) : ℝ≥0∞ :=
  (if w.2.1.flag then 1 else 0) + w.2.2.cost

open Classical in
theorem lazyHash_flagCost_step {pk : Fin N → PublicKey} {g g' : GameState N} {z : SimState N}
    (h : LInv pk (g, z)) (x : D) :
    expectedValue ((lazyHash (builder N).graph x).run z) (fun r => flagCost (g', r.2)) ≤
      flagCost (g, z) + if IsAnyDigestInput x then 0 else stepBound pk := by
  by_cases hd : IsAnyDigestInput x
  · rw [ite_eq_left hd, add_zero]
    refine (expectedValue_mono_of_support fun r hr => ?_).trans (le_of_eq (expectedValue_const _ _))
    obtain ⟨hf, hc⟩ := lazyHash_digest_preserves_flag_cost hd hr
    simp [flagCost, hf, hc]
  · rw [ite_eq_right hd]
    obtain ⟨s, hs⟩ := z
    rcases hlog : s.log x with _ | y
    · rcases hfind : findL hs.known ((builder N).graph.claims x) with _ | b
      · rw [expectedValue_lazyHash_fresh (builder N).graph hlog hfind (h.fresh x hlog)]
        have hpt : ∀ y : Rng,
            flagCost (g', (hashFreshL (builder N).graph x s hs (y, hs.base.cacheQuery x y)).2) ≤
            flagCost (g, (s, hs)) + findCost hs.known ((builder N).graph.claims x) +
              ((if anyL hs.known ((builder N).graph.targets x y) then 1 else 0) +
                targetCost hs.known ((builder N).graph.targets x y)) := by
          intro y
          simp only [flagCost, hashFreshL, addCost_cost]
          have hbool : (if (s.flag || anyL hs.known ((builder N).graph.targets x y)) = true
              then (1 : ℝ≥0∞) else 0) ≤
              (if s.flag = true then 1 else 0) +
                (if anyL hs.known ((builder N).graph.targets x y) = true then 1 else 0) := by
            cases s.flag <;> cases anyL hs.known ((builder N).graph.targets x y) <;> simp
          calc (if (s.flag || anyL hs.known ((builder N).graph.targets x y)) = true
                then (1 : ℝ≥0∞) else 0) +
                (hs.cost + (findCost hs.known ((builder N).graph.claims x) +
                  targetCost hs.known ((builder N).graph.targets x y)))
              ≤ ((if s.flag = true then 1 else 0) +
                  (if anyL hs.known ((builder N).graph.targets x y) = true then 1 else 0)) +
                (hs.cost + (findCost hs.known ((builder N).graph.claims x) +
                  targetCost hs.known ((builder N).graph.targets x y))) :=
                add_le_add hbool le_rfl
            _ = _ := by ring
        refine (average_mono hpt).trans ?_
        rw [average_add, average_const]
        have hfc := findCost_le_of_params h.params x
        have htc := average_flag_add_targetCost_le h.params x
        rw [add_assoc]
        refine add_le_add le_rfl ((add_le_add hfc htc).trans ?_)
        unfold stepBound
        split_ifs
        · rw [two_mul, ENNReal.add_div]
          exact le_max_left _ _
        · rw [add_zero]
          exact le_max_right _ _
      · -- `findL = some b`: `hashNodeL` does not touch `flag` and adds `findCost`
        rw [lazyHash_run, hlog, hfind]
        dsimp only
        rw [expectedValue_map]
        refine (expectedValue_mono_of_support fun r hr => ?_).trans (le_of_eq (expectedValue_const _ _))
        obtain ⟨_, _, hcost, _, _, _⟩ := of_mem_support_readAll_lazy _ _ _ r hr
        simp only [flagCost, hashNodeL, hcost, addCost_cost]
        have hfc := findCost_le_of_params h.params x
        have hstep : (if IsTweakable x then ((1 + sharedPairs pk : ℕ) : ℝ≥0∞) / 2 ^ digestBits
            else (N : ℝ≥0∞) / 2 ^ 256) ≤ stepBound pk := by
          unfold stepBound
          split_ifs
          · refine le_max_of_le_left ?_
            rw [two_mul, ENNReal.add_div]
            exact le_self_add
          · exact le_max_right _ _
        calc (if s.flag = true then (1 : ℝ≥0∞) else 0) +
              (hs.cost + findCost hs.known ((builder N).graph.claims x))
            = flagCost (g, (s, hs)) + findCost hs.known ((builder N).graph.claims x) := by
              simp [flagCost, add_assoc]
          _ ≤ flagCost (g, (s, hs)) + stepBound pk := add_le_add le_rfl (hfc.trans hstep)
    · rw [lazyHash_run_logged (builder N).graph hlog, expectedValue_pure]
      exact le_self_add

/-! ## `LInv` preservation and zero `flagCost` change on `signHandler` -/

theorem lazy_otsScan_step {pk : Fin N → PublicKey} (u : Fin N) (e : LeafIndex) (m : Message)
    (base : Randomizer) :
    ∀ (attempts offset : ℕ) (z : SimState N),
      Fresh z → (∀ u', z.2.known (paramC u') = some (pk u').parameter) →
      (∀ u', z.2.known (seedC u') = none) → (∀ u', z.2.known (prfC u') = none) →
      ∀ r ∈ support ((simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) (pk u).parameter (pk u).root e m base
            attempts offset)))).run z),
        Fresh r.2 ∧
        (∀ u', r.2.2.known (paramC u') = some (pk u').parameter) ∧
        (∀ u', r.2.2.known (seedC u') = none) ∧
        (∀ u', r.2.2.known (prfC u') = none) ∧
        (∀ u' e' m', z.2.known (partC (randNode u' e' m') .lo) = none →
          r.2.2.known (partC (randNode u' e' m') .lo) = none) ∧
        r.2.1.flag = z.1.flag ∧ r.2.2.cost = z.2.cost
  | 0, _, z, hfr, hpa, hse, hpr, r, hr => by
    simp only [otsScan, simulateQ_pure, liftWorld, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hfr, hpa, hse, hpr, fun _ _ _ h => h, rfl, rfl⟩
  | attempts + 1, offset, z, hfr, hpa, hse, hpr, r, hr => by
    unfold otsScan at hr
    rw [simulateQ_liftWorld, simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨dig, z1⟩, h1, hr⟩ := hr
    unfold messageDigestWithHash oracleHashWithHash at h1
    rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h1
    obtain ⟨⟨y, z1'⟩, hy, hpure⟩ := h1
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpure
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpure
    have hq : simulateQ (fun t => gameLazy (N := N) (.inl t)) (simulateQ uHash
        (liftM (SchemeHashSpec.query (.inl (digestInput (base + BitVec.ofNat digestBits offset)
          (pk u).parameter (pk u).root m e))))) =
        (fun o : Rng => o.1) <$> lazyHash (builder N).graph
          (.inl (digestInput (base + BitVec.ofNat digestBits offset) (pk u).parameter (pk u).root m e)) := by
      rw [simulateQ_spec_query]; unfold uHash
      rw [simulateQ_map, simulateQ_spec_query, gameLazy_hash]
      rfl
    change (y, z1) ∈ support ((simulateQ (fun t => gameLazy (N := N) (.inl t))
      (simulateQ uHash (liftM (SchemeHashSpec.query (.inl (digestInput
        (base + BitVec.ofNat digestBits offset) (pk u).parameter (pk u).root m e)))))).run z) at hy
    rw [hq, StateT.run_map, support_map] at hy
    obtain ⟨⟨y', z1''⟩, hy', heq2⟩ := hy
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
    have hdig : IsAnyDigestInput (.inl (digestInput (base + BitVec.ofNat digestBits offset)
        (pk u).parameter (pk u).root m e)) := ⟨_, _, _, _, _, rfl⟩
    obtain ⟨hfl1, hco1⟩ := lazyHash_digest_preserves_flag_cost hdig hy'
    have hfr1 := fresh_of_mem_lazyHash (builder N).graph hfr hy'
    have hkn1 : z1''.2.known = z.2.known := by
      obtain ⟨s, hs⟩ := z
      rw [lazyHash_run] at hy'
      rcases hlog : s.log _ with _ | _
      · rw [hlog, findL_of_digest hs.known hdig] at hy'
        simp only [support_map, Set.mem_image] at hy'
        obtain ⟨_, _, h'⟩ := hy'; cases h'; rfl
      · rw [hlog, support_pure, Set.mem_singleton_iff] at hy'; cases hy'; rfl
    cases hdec : Codeword.decode dig with
    | some w =>
      rw [hdec, simulateQ_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨hfr1, fun u' => by rw [hkn1]; exact hpa u', fun u' => by rw [hkn1]; exact hse u',
        fun u' => by rw [hkn1]; exact hpr u', fun u' e' m' h => by rw [hkn1]; exact h, hfl1, hco1⟩
    | none =>
      rw [hdec, ← simulateQ_liftWorld] at hr
      obtain ⟨hfr2, hpa2, hse2, hpr2, hra2, hfl2, hco2⟩ :=
        lazy_otsScan_step u e m base attempts (offset + 1) z1'' hfr1
          (fun u' => by rw [hkn1]; exact hpa u')
          (fun u' => by rw [hkn1]; exact hse u')
          (fun u' => by rw [hkn1]; exact hpr u') r hr
      exact ⟨hfr2, hpa2, hse2, hpr2, fun u' e' m' h => hra2 u' e' m' (by rw [hkn1]; exact h),
        hfl2.trans hfl1, hco2.trans hco1⟩

theorem lazy_reveals_preserves {α : Type} {X : KeyProg N α}
    (hlat : LazyAsTable (builder N).graph X) {cs : List (Coord N)}
    (hrev : ∀ T : Table N, ∃ v, RevealsT (builder N).graph T X v cs)
    {z : SimState N} {w : α × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) X).run z)) :
    w.2.1 = z.1 ∧ w.2.2.base = z.2.base ∧ w.2.2.cost = z.2.cost ∧
    KnownLE z.2.known w.2.2.known ∧ (∀ c, c ∉ cs → w.2.2.known c = z.2.known c) := by
  let T : Table N := Hidden.overlay w.2.2.known fun _ => default
  have hT : KnownT T w.2.2.known := knownT_overlay w.2.2.known _
  obtain ⟨v, hv⟩ := hrev T
  have heq := hlat.eq_of_revealsT hw hT hv
  obtain ⟨_, hz⟩ := Prod.mk.inj heq
  obtain ⟨hz1, hz2⟩ := Prod.mk.inj hz
  have hcost : ∀ l (hs : HState (Coord N) (Val (N := N)) D Rng), (revealAllT T l hs).cost = hs.cost := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons c l ih => intro hs; rw [revealAllT_cons, ih]; unfold revealStepT; split <;> rfl
  have hnone : ∀ l (hs : HState (Coord N) (Val (N := N)) D Rng) c, c ∉ l →
      (revealAllT T l hs).known c = hs.known c := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons d l ih =>
      intro hs c hc
      rw [revealAllT_cons, ih _ c (fun hm => hc (List.mem_cons_of_mem _ hm))]
      unfold revealStepT
      split
      · rfl
      · exact Function.update_of_ne (fun h => hc (by rw [h]; exact List.mem_cons_self)) _ _
  refine ⟨hz1, by rw [hz2, revealAllT_base], by rw [hz2, hcost],
    by rw [hz2]; exact knownLE_revealAllT T cs z.2, fun c hc => by rw [hz2]; exact hnone cs z.2 c hc⟩

theorem LInv.worldStep {pk : Fin N → PublicKey} (qH : ℕ) (t : UWorld.Domain)
    (s : GameState N × SimState N) (h : LInv pk s)
    (r : UWorld.Range t × GameState N × SimState N)
    (hr : r ∈ support ((lazyWorld qH t).run s)) : LInv pk r.2 := by
  obtain ⟨g, z⟩ := s
  rcases t with n | x
  · simp only [lazyWorld, stack, StateT.run_mk, worldHandler, StateT.run_lift, simulateQ_bind,
      StateT.run_bind, support_map, Set.mem_image] at hr
    obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨y', z''⟩, hy, hr2⟩ := hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr2
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    have hy' : (y, z') ∈ support ((lazySample (builder N).graph n).run z) := by
      have : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          lazySample (builder N).graph n := by
        rw [simulateQ_spec_query]; exact gameLazy_sample n
      rwa [← this]
    rw [lazySample_run, Eager.sampleStep_run, support_map] at hy'
    obtain ⟨u, hu, heq⟩ := hy'
    rw [support_map] at hu
    obtain ⟨v, _, rfl⟩ := hu
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact h
  · simp only [lazyWorld, stack, StateT.run_mk, worldHandler, support_map, Set.mem_image] at hr
    obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
    by_cases hlt : g.hashes < qH
    · rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map] at hr
      obtain ⟨⟨y', z''⟩, hy, heq⟩ := hr
      obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      have hy' : (y', z'') ∈ support ((lazyHash (builder N).graph x).run z) := by
        have : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
            lazyHash (builder N).graph x := by
          rw [simulateQ_spec_query]; exact gameLazy_hash x
        rwa [← this]
      exact h.of_lazyHash (g' := { g with hashes := g.hashes + 1 }) rfl hy'
    · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hr
      obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      exact ⟨h.fresh, h.params, h.noSeed, h.noPrf, h.noRand⟩

theorem LInv.signStep_and_flagCost {pk : Fin N → PublicKey} (qH : ℕ)
    (req : Fin N × SigningRequest) (s : GameState N × SimState N) (h : LInv pk s)
    (r : Option Signature × GameState N × SimState N)
    (hr : r ∈ support ((lazyImpl qH pk (.inr req)).run s)) :
    LInv pk r.2 ∧ flagCost r.2 = flagCost s := by
  obtain ⟨g, z⟩ := s
  obtain ⟨u, rq⟩ := req
  simp only [lazyImpl, stack, StateT.run_mk, QueryImpl.add_apply, signHandler, support_map,
    Set.mem_image] at hr
  obtain ⟨⟨⟨ans, g'⟩, z'⟩, hr, rfl⟩ := hr
  cases hans : g.answer (u, rq) with
  | some prev =>
    rw [hans, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    exact ⟨⟨h.fresh, h.params, h.noSeed, h.noPrf, h.noRand⟩, rfl⟩
  | none =>
    rw [hans, simulateQ_map, StateT.run_map, support_map] at hr
    obtain ⟨⟨found, z''⟩, hr, heq⟩ := hr
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    have hans_app : ∀ (optSig : Option Signature) u' e' m',
        (GameState.mk (g.signed ++ [((u, rq), optSig)])
          (if g.leafUsed u rq.leafIndex then u :: g.reused else g.reused)
          (g.opened ++ (found.map fun s => (u, rq.leafIndex, s.2)).toList)
          g.hashes g.over).answer (u', ⟨e', m'⟩) = none →
        (u', (⟨e', m'⟩ : SigningRequest)) ≠ (u, rq) ∧ g.answer (u', ⟨e', m'⟩) = none := by
      intro optSig u' e' m' ha
      unfold GameState.answer at ha ⊢
      rw [Option.map_eq_none_iff, List.find?_eq_none] at ha
      refine ⟨fun heq => ?_, Option.map_eq_none_iff.mpr (List.find?_eq_none.mpr fun entry hm =>
        ha entry (List.mem_append_left _ hm))⟩
      have hbad := ha ((u, rq), optSig) (List.mem_append_right _ (List.mem_singleton_self _))
      simp [heq] at hbad
    unfold signVia at hr
    split at hr
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      refine ⟨⟨h.fresh, h.params, h.noSeed, h.noPrf, fun u' e' m' ha => ?_⟩, rfl⟩
      obtain ⟨-, ha'⟩ := hans_app none u' e' m' ha
      exact h.noRand u' e' m' ha'
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨base, z1⟩, hbase, hr⟩ := hr
    rw [simulateQ_gameLazy_askBase] at hbase
    obtain ⟨hz1_1, hz1_base, hz1_cost, hz1_le, hz1_other⟩ :=
      lazy_reveals_preserves (lazyAsTable_revealBase u rq.leafIndex rq.message)
        (fun T => ⟨_, revealsT_revealBase T u rq.leafIndex rq.message⟩) hbase
    have hfr1 : Fresh z1 := fun x hx => by
      rw [hz1_base]; exact h.fresh x (by rwa [hz1_1] at hx)
    have hpa1 : ∀ u', z1.2.known (paramC u') = some (pk u').parameter :=
      fun u' => hz1_le _ _ (h.params u')
    have hse1 : ∀ u', z1.2.known (seedC u') = none := fun u' => by
      rw [hz1_other _ (by simp [seedC, partC])]; exact h.noSeed u'
    have hpr1 : ∀ u', z1.2.known (prfC u') = none := fun u' => by
      rw [hz1_other _ (by simp [prfC, partC, keysNode, randNode])]; exact h.noPrf u'
    have hra1 : ∀ u' e' m', (u', (⟨e', m'⟩ : SigningRequest)) ≠ (u, rq) →
        g.answer (u', ⟨e', m'⟩) = none → z1.2.known (partC (randNode u' e' m') .lo) = none := by
      intro u' e' m' hne ha
      rw [hz1_other _ (by
        simp only [List.mem_singleton]
        intro hc
        have hnode : randNode u' e' m' = randNode u rq.leafIndex rq.message := by cases hc; rfl
        have h1 : u' = u := congrArg Prod.fst hnode
        have h2 : (e', m') = (rq.leafIndex, rq.message) := by
          cases hnode; rfl
        exact hne (Prod.ext h1 (by cases rq; cases h2; rfl)))]
      exact h.noRand u' e' m' ha
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨scanRes, z2⟩, hscan, hr⟩ := hr
    obtain ⟨hfr2, hpa2, hse2, hpr2, hra2, hfl2, hco2⟩ :=
      lazy_otsScan_step u rq.leafIndex rq.message base randomizerAttemptLimit 0 z1
        hfr1 hpa1 hse1 hpr1 _ hscan
    cases scanRes with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      refine ⟨⟨hfr2, hpa2, hse2, hpr2, fun u' e' m' ha => ?_⟩, ?_⟩
      · obtain ⟨hne, ha'⟩ := hans_app none u' e' m' ha
        exact hra2 u' e' m' (hra1 u' e' m' hne ha')
      · dsimp only at hfl2 hz1_1 hco2 hz1_cost
        simp [flagCost, hfl2, hz1_1, hco2, hz1_cost]
    | some rw_ =>
      obtain ⟨r_, w⟩ := rw_
      dsimp only at hr
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨tail, z3⟩, htail, hr⟩ := hr
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [simulateQ_gameLazy_askTail] at htail
      obtain ⟨hz3_1, hz3_base, hz3_cost, hz3_le, hz3_other⟩ :=
        lazy_reveals_preserves (lazyAsTable_revealTail u rq.leafIndex w)
          (fun T => ⟨_, revealsT_revealTail T u rq.leafIndex w⟩) htail
      have hnot_tail_seed : ∀ u', seedC u' ∉ tailCoords u rq.leafIndex w := fun u' hc => by
        unfold tailCoords at hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
          simp [seedC, chainValCoord, partC] at hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hcs
          simp [seedC, pathCoord, partC] at hc
      have hnot_tail_prf : ∀ u', prfC u' ∉ tailCoords u rq.leafIndex w := fun u' hc => by
        unfold tailCoords at hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
          simp only [List.mem_singleton] at hc
          unfold prfC chainValCoord chainValPart at hc
          split at hc <;> simp [partC, keysNode, ixNode] at hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hcs
          simp only [List.mem_singleton] at hc
          unfold prfC pathCoord pathPart at hc
          by_cases h0 : l.val = 0 <;> simp [h0, partC, keysNode, ixNode] at hc
      have hnot_tail_rand : ∀ u' e' m',
          partC (randNode u' e' m') .lo ∉ tailCoords u rq.leafIndex w := fun u' e' m' hc => by
        unfold tailCoords at hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
          simp only [List.mem_singleton] at hc
          unfold chainValCoord chainValPart at hc
          split at hc <;> simp [partC, randNode, ixNode] at hc
        · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hcs
          simp only [List.mem_singleton] at hc
          unfold pathCoord pathPart at hc
          by_cases h0 : l.val = 0 <;> simp [h0, partC, randNode, ixNode] at hc
      refine ⟨⟨fun x hx => by rw [hz3_base]; exact hfr2 x (by rwa [hz3_1] at hx),
        fun u' => hz3_le _ _ (hpa2 u'),
        fun u' => by rw [hz3_other _ (hnot_tail_seed u')]; exact hse2 u',
        fun u' => by rw [hz3_other _ (hnot_tail_prf u')]; exact hpr2 u',
        fun u' e' m' ha => by
          obtain ⟨hne, ha'⟩ := hans_app (some ⟨rq.leafIndex, r_, tail.1, tail.2⟩) u' e' m' ha
          rw [hz3_other _ (hnot_tail_rand u' e' m')]
          exact hra2 u' e' m' (hra1 u' e' m' hne ha')⟩, ?_⟩
      dsimp only at hz3_1 hfl2 hz1_1 hz3_cost hco2 hz1_cost
      simp [flagCost, hz3_1, hfl2, hz1_1, hz3_cost, hco2, hz1_cost]

theorem LInv.implStep {pk : Fin N → PublicKey} (qH : ℕ) (t : (UWorld + SignSpec N).Domain)
    (s : GameState N × SimState N) (h : LInv pk s)
    (r : (UWorld + SignSpec N).Range t × GameState N × SimState N)
    (hr : r ∈ support ((lazyImpl qH pk t).run s)) : LInv pk r.2 := by
  rcases t with w | req
  · exact LInv.worldStep qH w s h r hr
  · exact (LInv.signStep_and_flagCost qH req s h r hr).1

/-! ## Main theorem of `LazyBound` -/

open Classical in
theorem lazyFlagCost_worldStep {pk : Fin N → PublicKey} (qH : ℕ) (t : UWorld.Domain)
    (s : GameState N × SimState N) (h : LInv pk s) :
    ∑' r, Pr{let x ← (lazyWorld qH t).run s}[x = r] * flagCost r.2 ≤
      flagCost s + stepBound pk * nonDigestStep qH t s := by
  obtain ⟨g, z⟩ := s
  change expectedValue ((lazyWorld qH t).run (g, z)) (fun r => flagCost r.2) ≤ _
  rcases t with n | x
  · simp only [nonDigestStep, mul_zero, add_zero, lazyWorld, stack, StateT.run_mk, worldHandler,
      StateT.run_lift, simulateQ_bind, StateT.run_bind, expectedValue_map, expectedValue_bind,
      simulateQ_pure, StateT.run_pure, expectedValue_pure]
    have hq : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
        lazySample (builder N).graph n := by
      rw [simulateQ_spec_query]; exact gameLazy_sample n
    rw [hq, lazySample_run, expectedValue_map]
    dsimp only [flagCost]
    exact (expectedValue_const ((Eager.sampleStep n).run z.2.base)
      ((if z.1.flag = true then 1 else 0) + z.2.cost)).le
  · dsimp only [lazyWorld, stack, worldHandler]
    simp only [StateT.run_mk, expectedValue_map]
    by_cases hlt : g.hashes < qH
    · rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, expectedValue_map]
      have hq : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
          lazyHash (builder N).graph x := by
        rw [simulateQ_spec_query]; exact gameLazy_hash x
      rw [hq]
      refine (lazyHash_flagCost_step h x).trans (le_of_eq ?_)
      simp only [nonDigestStep]
      by_cases hd : IsAnyDigestInput x <;> simp [hlt, hd]
    · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, expectedValue_pure]
      simp [flagCost, nonDigestStep, hlt]

theorem lazyFlagCost_implStep {pk : Fin N → PublicKey} (qH : ℕ) (t : (UWorld + SignSpec N).Domain)
    (s : GameState N × SimState N) (h : LInv pk s) :
    ∑' r, Pr{let x ← (lazyImpl qH pk t).run s}[x = r] * flagCost r.2 ≤
      flagCost s + Sum.elim (fun w s' => stepBound pk * nonDigestStep qH w s') (fun _ _ => 0) t s := by
  rcases t with w | req
  · exact lazyFlagCost_worldStep qH w s h
  · simp only [Sum.elim_inr, add_zero]
    change expectedValue ((lazyImpl qH pk (.inr req)).run s) (fun r => flagCost r.2) ≤ flagCost s
    exact (expectedValue_congr_of_support fun r hr =>
      (LInv.signStep_and_flagCost qH req s h r hr).2).trans_le (expectedValue_const _ _).le

/-- **Expected `1{flag} + cost` across `play qH A pk` under `gameLazy`.** -/
theorem lazyFlagCost_play_le (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z0 : SimState N)
    (h0 : LInv pk ({}, z0)) (hfl : z0.1.flag = false) (hco : z0.2.cost = 0) :
    expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0)
        (fun r => (if r.2.1.flag then 1 else 0) + r.2.2.cost) ≤
      stepBound pk * playExpectedCost qH A pk (nonDigestStep qH) z0 := by
  have hfc0 : flagCost (({} : GameState N), z0) = 0 := by simp [flagCost, hfl, hco]
  rw [expectedValue_play_gameLazy]
  have h2 : ∀ r1 ∈ support ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)),
      expectedValue ((simulateQ (lazyWorld qH)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2) (fun r2 => flagCost r2.2) ≤
        flagCost r1.2 + stepBound pk * expectedSimulatedCost (lazyWorld qH) (nonDigestStep qH)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 := by
    intro r1 hr1
    have hinv1 := OracleComp.simulateQ_run_preservesInv _ _ (LInv.implStep qH) _ _ h0 r1 hr1
    have hle := expectedFinal_le (lazyWorld qH) (LInv.worldStep qH) flagCost
      (fun w s => stepBound pk * nonDigestStep qH w s) (lazyFlagCost_worldStep qH)
      (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 hinv1
    rwa [expectedSimulatedCost_const_mul] at hle
  have h1 := expectedFinal_le (lazyImpl qH pk) (LInv.implStep qH) flagCost
    (Sum.elim (fun w s => stepBound pk * nonDigestStep qH w s) fun _ _ => 0)
    (lazyFlagCost_implStep qH) (A pk) ({}, z0) h0
  have hmul : (Sum.elim (fun w s => stepBound pk * nonDigestStep qH w s) (fun _ _ => (0 : ℝ≥0∞)) :
      (UWorld + SignSpec N).Domain → GameState N × SimState N → ℝ≥0∞) =
      fun t s => stepBound pk * Sum.elim (nonDigestStep qH) (fun _ _ => 0) t s := by
    funext t s; rcases t with w | req <;> simp
  rw [hmul, expectedSimulatedCost_const_mul, hfc0, zero_add] at h1
  calc expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r1 =>
          expectedValue ((simulateQ (lazyWorld qH)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2)
              (fun r2 => flagCost r2.2))
      ≤ expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r1 =>
          flagCost r1.2 + stepBound pk * expectedSimulatedCost (lazyWorld qH) (nonDigestStep qH)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) :=
        expectedValue_mono_of_support fun r1 hr1 => h2 r1 hr1
    _ = expectedFinal (lazyImpl qH pk) flagCost (A pk) ({}, z0) +
        stepBound pk * expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r1 =>
          expectedSimulatedCost (lazyWorld qH) (nonDigestStep qH)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) := by
        rw [expectedValue_add]
        congr 1
        unfold expectedValue
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun r1 => (mul_left_comm _ _ _).symm
    _ ≤ stepBound pk * expectedSimulatedCost (lazyImpl qH pk)
          (Sum.elim (nonDigestStep qH) fun _ _ => 0) (A pk) ({}, z0) +
        stepBound pk * expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) (fun r1 =>
          expectedSimulatedCost (lazyWorld qH) (nonDigestStep qH)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) :=
        add_le_add h1 le_rfl
    _ = stepBound pk * playExpectedCost qH A pk (nonDigestStep qH) z0 := by
        unfold playExpectedCost; rw [mul_add]

end leanXMSS.MultiUser.Core

end
