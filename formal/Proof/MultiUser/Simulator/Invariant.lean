module

public import Proof.MultiUser.Simulator.Exact
public import Proof.MultiUser.Simulator.Lazy

@[expose] public section

/-!
# What the simulator keeps hidden

A set of coordinates is public. It is closed if a node whose claims are all at public
coordinates has its label at public coordinates. As long as the program reveals public values
only, the simulator with a table keeps three things true (`Inv`):

* its answers are those of the labelled oracle (`Consistent`);
* unless a guess at a hidden value was right, only public values are revealed, and every input
  of a node that it answered claims public values only (`Sound`);
* if an answer of the random oracle met a target, the flag is set (`Flagged`).

With the lazy table, only public values are revealed (`Private`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α : Type}

/-- A node whose claims are all at public coordinates has its label at public coordinates. -/
def Closed (G : Graph κ R ι D Rng) (Pub : κ → Prop) : Prop :=
  ∀ x b cl, (b, cl) ∈ G.claims x → (∀ e ∈ cl, Pub e.1) → ∀ c ∈ G.outs b, Pub c

/-- Only public values are revealed. -/
def Private (Pub : κ → Prop) (known : ∀ c, Option (R c)) : Prop :=
  ∀ c, (known c).isSome = true → Pub c

theorem Private.mono {Pub Pub' : κ → Prop} {known : ∀ c, Option (R c)} (h : Private Pub known)
    (hPub : ∀ c, Pub c → Pub' c) : Private Pub' known :=
  fun c hc => hPub c (h c hc)

/-- Unless a guess at a hidden value was right: only public values are revealed, and every input
of a node that the simulator answered claims public values only. -/
def Sound (G : Graph κ R ι D Rng) (T : ∀ c, R c) (Pub : κ → Prop) (s : State D Rng)
    (hs : HState κ R D Rng) : Prop :=
  hs.hit = true ∨ (Private Pub hs.known ∧ ∀ x y, s.log x = some y → ∀ b, G.input T b = x →
    ∃ cl, (b, cl) ∈ G.claims x ∧ Holds T cl ∧ ∀ e ∈ cl, Pub e.1)

/-- If the answer to an input of no node met a target, the flag is set. -/
def Flagged (G : Graph κ R ι D Rng) (T : ∀ c, R c) (s : State D Rng) : Prop :=
  ∀ x y, s.log x = some y → (¬∃ b, G.input T b = x) →
    (∃ target ∈ G.targets x y, Holds T target) → s.flag = true

variable {G : Graph κ R ι D Rng} {T : ∀ c, R c} {Pub : κ → Prop}

theorem Sound.mono {Pub' : κ → Prop} {s : State D Rng} {hs : HState κ R D Rng}
    (h : Sound G T Pub s hs) (hPub : ∀ c, Pub c → Pub' c) : Sound G T Pub' s hs := by
  rcases h with h | ⟨hk, hlog⟩
  · exact Or.inl h
  · refine Or.inr ⟨hk.mono hPub, fun x y hxy b hb => ?_⟩
    obtain ⟨cl, hmem, hholds, hcl⟩ := hlog x y hxy b hb
    exact ⟨cl, hmem, hholds, fun e he => hPub _ (hcl e he)⟩

/-- A state with the same log, in which a hit stays a hit and nothing but public values is
revealed in addition. -/
theorem Sound.of_known {s : State D Rng} {hs hs' : HState κ R D Rng} (h : Sound G T Pub s hs)
    (hhit : hs.hit = true → hs'.hit = true)
    (hknown : ∀ c, (hs'.known c).isSome = true → (hs.known c).isSome = true ∨ Pub c) :
    Sound G T Pub s hs' := by
  rcases h with h | ⟨hk, hlog⟩
  · exact Or.inl (hhit h)
  · exact Or.inr ⟨fun c hc => (hknown c hc).elim (hk c) id, hlog⟩

section Table

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)]

omit [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)] in
/-- After the label of a node was read, the revealed coordinates are those from before and those
of the label. -/
theorem isSome_known_readAllT (cs : List κ) (g : ∀ c, R c) (hs : HState κ R D Rng) (c : κ)
    (h : ((readAllT T cs g hs).2.known c).isSome = true) :
    (hs.known c).isSome = true ∨ c ∈ cs := by
  by_contra hno
  push Not at hno
  have hnone : (readAllT T cs g hs).2.known c = none :=
    (readAllT_known_eq_none T cs g hs c).mpr ⟨by simpa using hno.1, hno.2⟩
  simp [hnone] at h

omit [SampleableType Rng] in
theorem sound_hashNodeT (hT : Function.Injective (G.input T)) (hclosed : Closed G Pub) {x : D}
    {s : State D Rng} {hs : HState κ R D Rng} (h : Sound G T Pub s hs) {b : ι}
    (hfind : (findNodeT T (G.claims x) hs).1 = some b) :
    Sound G T Pub (hashNodeT G T x s hs b).2.1 (hashNodeT G T x s hs b).2.2 := by
  have hb := input_of_findNodeT hfind
  obtain ⟨cl, hmem, hholds, hk⟩ := findNodeT_some T hfind
  rcases hk with hhit | hk
  · exact Or.inl (by simpa [hashNodeT] using hhit)
  rcases h with h | ⟨hpriv, hlog⟩
  · exact Or.inl (by simpa [hashNodeT] using findNodeT_hit_of_hit T (G.claims x) h)
  have hcl : ∀ e ∈ cl, Pub e.1 := fun e he => hpriv e.1 (hk e he)
  refine Or.inr ⟨fun c hc => ?_, fun x' y' hxy b' hb' => ?_⟩
  · rcases isSome_known_readAllT _ _ _ c hc with hc | hc
    · exact hpriv c (by simpa using hc)
    · exact hclosed x b cl hmem hcl c hc
  · by_cases hx : x' = x
    · subst hx
      rw [hT (hb'.trans hb.symm)]
      exact ⟨cl, hmem, hholds, hcl⟩
    · simp only [hashNodeT, Function.update_of_ne hx] at hxy
      exact hlog x' y' hxy b' hb'

omit [DecidableEq κ] [∀ c, Inhabited (R c)] [SampleableType Rng] in
theorem sound_hashFreshT {x : D} {s : State D Rng} {hs : HState κ R D Rng}
    (h : Sound G T Pub s hs) (hfind : (findNodeT T (G.claims x) hs).1 = none)
    (r : Rng × Eager.Cache D Rng) :
    Sound G T Pub (hashFreshT G T x s hs r).2.1 (hashFreshT G T x s hs r).2.2 := by
  rcases h with h | ⟨hpriv, hlog⟩
  · refine Or.inl ?_
    simp only [hashFreshT]
    exact anyTargetT_hit_of_hit T _ (findNodeT_hit_of_hit T (G.claims x) h)
  · refine Or.inr ⟨fun c hc => hpriv c (by simpa [hashFreshT] using hc),
      fun x' y' hxy b' hb' => ?_⟩
    by_cases hx : x' = x
    · subst hx
      exact absurd ⟨b', hb'⟩ (not_input_of_findNodeT hfind)
    · simp only [hashFreshT, Function.update_of_ne hx] at hxy
      exact hlog x' y' hxy b' hb'

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [SampleableType Rng]
  [∀ c, Inhabited (R c)] in
theorem flagged_hashNodeT {x : D} {s : State D Rng}
    (h : Flagged G T s) {b : ι} (hb : G.input T b = x) (lbl : Rng) :
    Flagged G T { s with log := Function.update s.log x (some lbl) } := by
  intro x' y' hxy hno htarget
  by_cases hx : x' = x
  · subst hx
    exact absurd ⟨b, hb⟩ hno
  · simp only [Function.update_of_ne hx] at hxy
    exact h x' y' hxy hno htarget

omit [DecidableEq κ] [∀ c, Inhabited (R c)] [SampleableType Rng] in
theorem flagged_hashFreshT {x : D} {s : State D Rng} {hs : HState κ R D Rng}
    (h : Flagged G T s) (r : Rng × Eager.Cache D Rng) :
    Flagged G T (hashFreshT G T x s hs r).2.1 := by
  intro x' y' hxy hno htarget
  simp only [hashFreshT] at hxy ⊢
  by_cases hx : x' = x
  · subst hx
    rw [Function.update_self, Option.some.injEq] at hxy
    subst hxy
    rw [Bool.or_eq_true]
    exact Or.inr ((anyTargetT_fst T _ _).mpr htarget)
  · rw [Function.update_of_ne hx] at hxy
    rw [Bool.or_eq_true]
    exact Or.inl (h x' y' hxy hno htarget)

variable (G T Pub) in
/-- What the simulator with the table `T` keeps true as long as public values only are
revealed. -/
structure Inv (z : State D Rng × HState κ R D Rng) : Prop where
  consistent : Consistent G T z.1 z.2
  sound : Sound G T Pub z.1 z.2
  flagged : Flagged G T z.1

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
theorem Inv.mono {Pub' : κ → Prop} {z : State D Rng × HState κ R D Rng} (h : Inv G T Pub z)
    (hPub : ∀ c, Pub c → Pub' c) : Inv G T Pub' z :=
  ⟨h.consistent, h.sound.mono hPub, h.flagged⟩

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
/-- Before any query. -/
theorem inv_init (G : Graph κ R ι D Rng) (T : ∀ c, R c) (Pub : κ → Prop)
    (cache : Eager.Cache D Rng) : Inv G T Pub (State.init, Hidden.State.init cache) where
  consistent := fun _ _ h => absurd h (by simp [State.init])
  sound := Or.inr ⟨fun c hc => absurd hc (by simp [Hidden.State.init]),
    fun _ _ h => absurd h (by simp [State.init])⟩
  flagged := fun _ _ h => absurd h (by simp [State.init])

theorem inv_of_mem_sampleSim {n : ℕ} {z : State D Rng × HState κ R D Rng} (hz : Inv G T Pub z)
    {w : Fin (n + 1) × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((sampleSim G T n).run z)) : Inv G T Pub w.2 := by
  have hc := consistent_of_mem_sampleSim hz.consistent hw
  rw [sampleSim_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨r, -, rfl⟩ := hw
  exact ⟨hc, hz.sound.of_known (fun h => h) fun c hc => Or.inl hc, hz.flagged⟩

/-- A hash call keeps the invariant. -/
theorem inv_of_mem_hashSim (hT : Function.Injective (G.input T)) (hclosed : Closed G Pub) {x : D}
    {z : State D Rng × HState κ R D Rng} (hz : Inv G T Pub z)
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((hashSim G T x).run z)) :
    Inv G T Pub w.2 := by
  have hc := consistent_of_mem_hashSim hT hz.consistent hw
  obtain ⟨s, hs⟩ := z
  rw [hashSim_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact ⟨hc, sound_hashFreshT hz.sound hfind r, flagged_hashFreshT hz.flagged r⟩
    · rw [hfind] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨hc, sound_hashNodeT hT hclosed hz.sound hfind,
        flagged_hashNodeT hz.flagged (input_of_findNodeT hfind) _⟩
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hz

/-- The reveal of a public value keeps the invariant. -/
theorem inv_of_mem_revealSim {c : κ} (hc : Pub c) {z : State D Rng × HState κ R D Rng}
    (hz : Inv G T Pub z) {w : R c × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((revealSim G T c).run z)) : Inv G T Pub w.2 := by
  have hcons := consistent_of_mem_revealSim hz.consistent hw
  rw [revealSim_run] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  refine ⟨hcons, hz.sound.of_known (fun h => by simpa using h) fun d hd => ?_, hz.flagged⟩
  by_cases hdc : d = c
  · exact Or.inr (hdc ▸ hc)
  · refine Or.inl ?_
    by_contra hno
    have hnone : (revealStepT T c z.2).known d = none :=
      (revealStepT_known_eq_none T c d z.2).mpr ⟨by simpa using hno, hdc⟩
    simp [hnone] at hd

theorem inv_of_mem_guessSim {c : κ} {v : R c} {z : State D Rng × HState κ R D Rng}
    (hz : Inv G T Pub z) {w : Bool × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((guessSim G T c v).run z)) : Inv G T Pub w.2 := by
  have hcons := consistent_of_mem_guessSim hz.consistent hw
  rw [guessSim_run] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨hcons, hz.sound.of_known (guessStepT_hit_of_hit T _) fun d hd =>
    Or.inl (by simpa using hd), hz.flagged⟩

/-- A hash call logs its answer and keeps what was logged. -/
theorem log_of_mem_hashSim {x : D} {z : State D Rng × HState κ R D Rng}
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((hashSim G T x).run z)) :
    w.2.1.log x = some w.1 ∧ ∀ x' y', z.1.log x' = some y' → w.2.1.log x' = some y' := by
  obtain ⟨s, hs⟩ := z
  rw [hashSim_run] at hw
  rcases hlog : s.log x with _ | y
  · have hkeep : ∀ (lbl : Rng) x' y', s.log x' = some y' →
        Function.update s.log x (some lbl) x' = some y' := fun lbl x' y' h => by
      have hx : x' ≠ x := fun hx => by subst hx; simp [hlog] at h
      rw [Function.update_of_ne hx, h]
    rw [hlog] at hw
    rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact ⟨by simp [hashFreshT], fun x' y' h => by simpa [hashFreshT] using hkeep _ x' y' h⟩
    · rw [hfind] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨by simp [hashNodeT], fun x' y' h => by simpa [hashNodeT] using hkeep _ x' y' h⟩
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hlog, fun _ _ h => h⟩

end Table

section Lazy

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]

omit [DecidableEq κ] [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
/-- The node that is found with the lazy table has claims that are all revealed values. -/
theorem findL_some {known : ∀ c, Option (R c)} {claims : List (ι × List (Claim κ R))} {b : ι}
    (h : findL known claims = some b) : ∃ cl, (b, cl) ∈ claims ∧ AllKnown known cl := by
  induction claims with
  | nil => simp [findL] at h
  | cons bc rest ih =>
    unfold findL at h
    by_cases hk : AllKnown known bc.2
    · rw [ite_eq_left hk] at h
      exact ⟨bc.2, by simp [← Option.some.inj h], hk⟩
    · rw [ite_eq_right hk] at h
      obtain ⟨cl, hmem, hcl⟩ := ih h
      exact ⟨cl, List.mem_cons_of_mem _ hmem, hcl⟩

/-- A hash call with the lazy table reveals public values only. -/
theorem private_of_mem_lazyHash (hclosed : Closed G Pub) {x : D}
    {z : State D Rng × HState κ R D Rng} (hz : Private Pub z.2.known)
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyHash G x).run z)) :
    Private Pub w.2.2.known := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact hz
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨cl, hmem, hcl⟩ := findL_some hfind
      obtain ⟨-, -, -, -, -, hrest⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      intro c hc
      by_cases hmemc : c ∈ G.outs b
      · exact hclosed x b cl hmem (fun e he => hz e.1 (by simp [hcl e he])) c hmemc
      · refine hz c ?_
        have := (hrest c hmemc).1
        simpa [hashNodeL, this] using hc
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hz

end Lazy

end leanXMSS.MultiUser.Sim

end
