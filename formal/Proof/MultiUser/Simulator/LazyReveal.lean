module

public import Proof.MultiUser.Simulator.LazySteps
public import Proof.MultiUser.Simulator.Known

@[expose] public section

/-!
# Programs that only reveal, with the lazy table

With the lazy table a revealed value never changes, so what was revealed only grows. A program
that only reveals does with the lazy table what it does with any table that has the values
revealed at the end (`LazyAsTable`): its description with a table (`RevealsT`) describes every
run with the lazy table.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α β : Type}
  [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]

variable (G : Graph κ R ι D Rng)

/-! ## What was revealed stays revealed -/

/-- Every query to the lazy simulator keeps what was revealed. -/
theorem knownLE_of_mem_lazySim (t : (World D Rng + Access κ R).Domain)
    {z : State D Rng × HState κ R D Rng}
    {w : (World D Rng + Access κ R).Range t × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((lazySim G t).run z)) : KnownLE z.2.known w.2.2.known := by
  rcases t with (n | x) | c | ⟨c, v⟩
  · change w ∈ support ((lazySample G n).run z) at hw
    rw [lazySample_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, -, rfl⟩ := hw
    exact KnownLE.refl _
  · change w ∈ support ((lazyHash G x).run z) at hw
    obtain ⟨s, hs⟩ := z
    rw [lazyHash_run] at hw
    rcases hlog : s.log x with _ | y
    · rw [hlog] at hw
      rcases hfind : findL hs.known (G.claims x) with _ | b
      · rw [hfind] at hw
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨r, -, rfl⟩ := hw
        exact KnownLE.refl _
      · rw [hfind] at hw
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        obtain ⟨-, -, -, hle, -⟩ := of_mem_support_readAll_lazy _ _ _ r hr
        exact hle
    · rw [hlog] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact KnownLE.refl _
  · change w ∈ support ((lazyReveal G c).run z) at hw
    obtain ⟨-, -, -, -, hc, hrest, hval⟩ := of_mem_support_lazyReveal G hw
    intro d v hd
    by_cases hdc : d = c
    · subst hdc
      rw [hc, hval v hd]
    · rw [hrest d hdc]
      exact hd
  · change w ∈ support ((lazyGuess G c v).run z) at hw
    rw [lazyGuess_run] at hw
    simp only [support_pure] at hw
    subst hw
    exact KnownLE.refl _

/-- A run with the lazy simulator keeps what was revealed. -/
theorem knownLE_of_mem_simulateQ_lazySim (X : Prog D Rng κ R α)
    {z : State D Rng × HState κ R D Rng} {w : α × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((simulateQ (lazySim G) X).run z)) : KnownLE z.2.known w.2.2.known :=
  OracleComp.simulateQ_run_preservesInv (lazySim G) (fun z' => KnownLE z.2.known z'.2.known)
    (fun t _ h _ hw' => h.trans (knownLE_of_mem_lazySim G t hw')) X z (KnownLE.refl _) w hw

/-- **What a hash call with the lazy table reveals**: the label of the node that it found. -/
theorem known_of_mem_lazyHash {x : D} {z : State D Rng × HState κ R D Rng}
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyHash G x).run z))
    {c : κ} (hc : (w.2.2.known c).isSome = true) :
    (z.2.known c).isSome = true ∨
      ∃ b, findL z.2.known (G.claims x) = some b ∧ c ∈ G.outs b := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact Or.inl hc
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨-, -, -, -, -, hrest⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      by_cases hmem : c ∈ G.outs b
      · exact Or.inr ⟨b, rfl, hmem⟩
      · refine Or.inl ?_
        have := (hrest c hmem).1
        simpa [hashNodeL, this] using hc
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Or.inl hc

/-- A hash call with the lazy table keeps the log and logs its answer. -/
theorem log_of_mem_lazyHash {x : D} {z : State D Rng × HState κ R D Rng}
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyHash G x).run z)) :
    (∀ x' y', z.1.log x' = some y' → w.2.1.log x' = some y') ∧ w.2.1.log x = some w.1 := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    have hkeep : ∀ (v : Rng) x' y', s.log x' = some y' →
        Function.update s.log x (some v) x' = some y' := by
      intro v x' y' hxy
      have hne : x' ≠ x := fun h => by
        subst h
        rw [hlog] at hxy
        exact absurd hxy (by simp)
      rw [Function.update_of_ne hne]
      exact hxy
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact ⟨hkeep _, by simp [hashFreshL]⟩
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact ⟨hkeep _, by simp [hashNodeL]⟩
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ h => h, hlog⟩

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)]
  [∀ c, Inhabited (R c)] in
theorem KnownT.of_le {T : ∀ c, R c} {known known' : ∀ c, Option (R c)}
    (h : KnownT T known') (hle : KnownLE known known') : KnownT T known :=
  fun c v hc => h c v (hle c v hc)

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)]
  [∀ c, Inhabited (R c)] in
/-- A table that has the revealed values. -/
theorem knownT_overlay (known : ∀ c, Option (R c)) (g : ∀ c, R c) :
    KnownT (Hidden.overlay known g) known :=
  fun _ _ hc => (Hidden.overlay_of_some hc g).symm

/-! ## Programs that only reveal -/

/-- With the lazy table the program runs as with any table that has the values revealed at the
end. -/
def LazyAsTable (X : Prog D Rng κ R α) : Prop :=
  ∀ z, ∀ w ∈ support ((simulateQ (lazySim G) X).run z), ∀ T : ∀ c, R c,
    KnownT T w.2.2.known → (simulateQ (tableSim G T) X).run z = pure w

variable {G}

theorem LazyAsTable.pure (a : α) : LazyAsTable G (Pure.pure a : Prog D Rng κ R α) := by
  intro z w hw T _
  rw [simulateQ_pure, StateT.run_pure] at hw ⊢
  simp only [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]

theorem LazyAsTable.reveal (c : κ) : LazyAsTable G (Sim.reveal c : Prog D Rng κ R (R c)) := by
  intro z w hw T hT
  have hl : simulateQ (lazySim G) (Sim.reveal c) = lazyReveal G c := simulateQ_spec_query _ _
  have ht : simulateQ (tableSim G T) (Sim.reveal c) = revealSim G T c := simulateQ_spec_query _ _
  rw [hl, lazyReveal_run] at hw
  rw [ht, revealSim_run]
  rcases hk : z.2.known c with _ | r
  · rw [hk] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, -, rfl⟩ := hw
    have hr : r = T c := hT c r (by simp)
    subst hr
    simp [revealStepT, hk]
  · rw [hk] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    have hr : r = T c := hT c r hk
    subst hr
    simp [revealStepT, hk]

theorem LazyAsTable.bind {X : Prog D Rng κ R α} {f : α → Prog D Rng κ R β}
    (hX : LazyAsTable G X) (hf : ∀ a, LazyAsTable G (f a)) : LazyAsTable G (X >>= f) := by
  intro z w hw T hT
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
  obtain ⟨w1, hw1, hw⟩ := hw
  have hT1 : KnownT T w1.2.2.known :=
    hT.of_le (knownLE_of_mem_simulateQ_lazySim G (f w1.1) hw)
  rw [simulateQ_bind, StateT.run_bind, hX z w1 hw1 T hT1, pure_bind]
  exact hf w1.1 w1.2 w hw T hT

theorem LazyAsTable.map {X : Prog D Rng κ R α} (f : α → β) (hX : LazyAsTable G X) :
    LazyAsTable G (f <$> X) := by
  rw [map_eq_bind_pure_comp]
  exact hX.bind fun a => LazyAsTable.pure _

theorem LazyAsTable.readAll (cs : List κ) (g : ∀ c, R c) :
    LazyAsTable G (Sim.readAll cs g : Prog D Rng κ R _) := by
  induction cs generalizing g with
  | nil => exact LazyAsTable.pure g
  | cons c cs ih => exact (LazyAsTable.reveal c).bind fun r => ih _

/-- **A program that only reveals, with the lazy table.** Every run returns what the program
returns with a table that has the values revealed at the end, and reveals what it reveals with
that table. -/
theorem LazyAsTable.eq_of_revealsT {X : Prog D Rng κ R α} (hX : LazyAsTable G X)
    {z : State D Rng × HState κ R D Rng} {w : α × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((simulateQ (lazySim G) X).run z)) {T : ∀ c, R c}
    (hT : KnownT T w.2.2.known) {v : α} {cs : List κ} (hr : RevealsT G T X v cs) :
    w = (v, z.1, revealAllT T cs z.2) := by
  have h := congrArg support (hX z w hw T hT)
  rw [hr z, support_pure, support_pure] at h
  exact (Set.singleton_eq_singleton_iff.mp h).symm

end leanXMSS.MultiUser.Sim

end
