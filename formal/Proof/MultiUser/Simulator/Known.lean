module

public import Proof.MultiUser.Simulator.Invariant

@[expose] public section

/-!
# What the simulator has revealed

With a table, the values that the simulator revealed are those of the table (`KnownT`), they stay
revealed (`KnownLE`), and the label of every node whose input it answered is revealed
(`Revealed`). A program that only reveals values (`RevealsT`) leaves the simulator as it is,
except for the values that it reveals.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng σ α β : Type}

/-- The revealed values are those of the table. -/
def KnownT (T : ∀ c, R c) (known : ∀ c, Option (R c)) : Prop :=
  ∀ c v, known c = some v → v = T c

/-- What was revealed stays revealed. -/
def KnownLE (known known' : ∀ c, Option (R c)) : Prop :=
  ∀ c v, known c = some v → known' c = some v

theorem KnownLE.refl (known : ∀ c, Option (R c)) : KnownLE known known := fun _ _ h => h

theorem KnownLE.trans {known known' known'' : ∀ c, Option (R c)} (h : KnownLE known known')
    (h' : KnownLE known' known'') : KnownLE known known'' := fun c v hc => h' c v (h c v hc)

theorem KnownLE.isSome {known known' : ∀ c, Option (R c)} (h : KnownLE known known') {c : κ}
    (hc : (known c).isSome = true) : (known' c).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
  rw [h c v hv]
  rfl

/-! ## Reveals -/

section Reveal

variable [DecidableEq κ] (T : ∀ c, R c)

theorem knownLE_revealStepT (c : κ) (hs : Hidden.State κ R σ) :
    KnownLE hs.known (revealStepT T c hs).known := by
  intro d v hd
  unfold revealStepT
  split
  · exact hd
  · rename_i h
    have hdc : d ≠ c := fun hdc => by
      subst hdc
      simp [hd] at h
    change Function.update hs.known c (some (T c)) d = some v
    rw [Function.update_of_ne hdc]
    exact hd

variable {T}

theorem knownT_revealStepT {c : κ} {hs : Hidden.State κ R σ} (h : KnownT T hs.known) :
    KnownT T (revealStepT T c hs).known := by
  intro d v hd
  unfold revealStepT at hd
  split at hd
  · exact h d v hd
  · by_cases hdc : d = c
    · subst hdc
      change Function.update hs.known d (some (T d)) d = some v at hd
      rw [Function.update_self] at hd
      exact (Option.some.inj hd).symm
    · change Function.update hs.known c (some (T c)) d = some v at hd
      rw [Function.update_of_ne hdc] at hd
      exact h d v hd

theorem revealStepT_known_self {c : κ} {hs : Hidden.State κ R σ} (h : KnownT T hs.known) :
    (revealStepT T c hs).known c = some (T c) := by
  unfold revealStepT
  split
  · rename_i hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    rw [hv, h c v hv]
  · change Function.update hs.known c (some (T c)) c = some (T c)
    rw [Function.update_self]

variable (T)

/-- The state of the table after the reveals of the coordinates of a list. -/
def revealAllT (cs : List κ) (hs : Hidden.State κ R σ) : Hidden.State κ R σ :=
  cs.foldl (fun hs c => revealStepT T c hs) hs

@[simp] theorem revealAllT_nil (hs : Hidden.State κ R σ) : revealAllT T [] hs = hs := rfl

@[simp] theorem revealAllT_cons (c : κ) (cs : List κ) (hs : Hidden.State κ R σ) :
    revealAllT T (c :: cs) hs = revealAllT T cs (revealStepT T c hs) := rfl

theorem revealAllT_append (cs cs' : List κ) (hs : Hidden.State κ R σ) :
    revealAllT T (cs ++ cs') hs = revealAllT T cs' (revealAllT T cs hs) := by
  unfold revealAllT
  rw [List.foldl_append]

@[simp] theorem revealAllT_base (cs : List κ) (hs : Hidden.State κ R σ) :
    (revealAllT T cs hs).base = hs.base := by
  induction cs generalizing hs with
  | nil => rfl
  | cons c cs ih => rw [revealAllT_cons, ih, revealStepT_base]

@[simp] theorem revealAllT_hit (cs : List κ) (hs : Hidden.State κ R σ) :
    (revealAllT T cs hs).hit = hs.hit := by
  induction cs generalizing hs with
  | nil => rfl
  | cons c cs ih => rw [revealAllT_cons, ih, revealStepT_hit]

theorem knownLE_revealAllT (cs : List κ) (hs : Hidden.State κ R σ) :
    KnownLE hs.known (revealAllT T cs hs).known := by
  induction cs generalizing hs with
  | nil => exact KnownLE.refl _
  | cons c cs ih => exact (knownLE_revealStepT T c hs).trans (ih _)

variable {T}

theorem knownT_revealAllT {cs : List κ} {hs : Hidden.State κ R σ} (h : KnownT T hs.known) :
    KnownT T (revealAllT T cs hs).known := by
  induction cs generalizing hs with
  | nil => exact h
  | cons c cs ih => exact ih (knownT_revealStepT h)

/-- The values at the coordinates of the list are revealed. -/
theorem revealAllT_known_of_mem {cs : List κ} {hs : Hidden.State κ R σ} (h : KnownT T hs.known)
    {c : κ} (hc : c ∈ cs) : (revealAllT T cs hs).known c = some (T c) := by
  induction cs generalizing hs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [revealAllT_cons]
    by_cases hmem : c ∈ cs
    · exact ih (knownT_revealStepT h) hmem
    · have hcd : c = d := by simpa [hmem] using hc
      subst hcd
      exact knownLE_revealAllT T cs _ c _ (revealStepT_known_self h)

variable (T)

/-- Only the values at the coordinates of the list are new. -/
theorem isSome_known_revealAllT (cs : List κ) (hs : Hidden.State κ R σ) (c : κ)
    (h : ((revealAllT T cs hs).known c).isSome = true) : (hs.known c).isSome = true ∨ c ∈ cs := by
  induction cs generalizing hs with
  | nil => exact Or.inl h
  | cons d cs ih =>
    rcases ih _ h with h' | h'
    · by_cases hcd : c = d
      · exact Or.inr (by simp [hcd])
      · refine Or.inl ?_
        by_contra hno
        have hnone : (revealStepT T d hs).known c = none :=
          (revealStepT_known_eq_none T d c hs).mpr ⟨by simpa using hno, hcd⟩
        simp [hnone] at h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- Reading the coordinates of a list leaves the table as revealing them does. -/
theorem readAllT_snd (cs : List κ) (g : ∀ c, R c) (hs : Hidden.State κ R σ) :
    (readAllT T cs g hs).2 = revealAllT T cs hs := by
  induction cs generalizing g hs with
  | nil => rfl
  | cons c cs ih =>
    unfold readAllT
    rw [ih, revealAllT_cons]

/-- What reading the coordinates of a list returns does not depend on the state. -/
theorem readAllT_fst_eq (cs : List κ) (g : ∀ c, R c) (hs hs' : Hidden.State κ R σ) :
    (readAllT T cs g hs).1 = (readAllT T cs g hs').1 := by
  induction cs generalizing g hs hs' with
  | nil => rfl
  | cons c cs ih =>
    unfold readAllT
    exact ih _ _ _

end Reveal

/-! ## The steps of the simulator -/

section Steps

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)]

/-- The label of every node whose input was answered is revealed. -/
def Revealed (G : Graph κ R ι D Rng) (T : ∀ c, R c) (s : State D Rng)
    (known : ∀ c, Option (R c)) : Prop :=
  ∀ x y, s.log x = some y → ∀ b, G.input T b = x → ∀ c ∈ G.outs b, (known c).isSome = true

variable {G : Graph κ R ι D Rng} {T : ∀ c, R c}

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
theorem Revealed.mono {s : State D Rng} {known known' : ∀ c, Option (R c)}
    (h : Revealed G T s known) (hle : KnownLE known known') : Revealed G T s known' :=
  fun x y hxy b hb c hc => hle.isSome (h x y hxy b hb c hc)

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
theorem revealed_init (G : Graph κ R ι D Rng) (T : ∀ c, R c) (known : ∀ c, Option (R c)) :
    Revealed G T State.init known :=
  fun _ _ h => absurd h (by simp [State.init])

/-- A sample changes neither the log nor what is revealed. -/
theorem known_of_mem_sampleSim {n : ℕ} {z : State D Rng × HState κ R D Rng}
    {w : Fin (n + 1) × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((sampleSim G T n).run z)) :
    w.2.1 = z.1 ∧ w.2.2.known = z.2.known := by
  rw [sampleSim_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨r, -, rfl⟩ := hw
  exact ⟨rfl, rfl⟩

/-- A hash call reveals values of the table only, and the label of the node that it answers. -/
theorem known_of_mem_hashSim (hT : Function.Injective (G.input T)) {x : D}
    {z : State D Rng × HState κ R D Rng} (hk : KnownT T z.2.known)
    (hr : Revealed G T z.1 z.2.known) {w : Rng × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((hashSim G T x).run z)) :
    KnownT T w.2.2.known ∧ KnownLE z.2.known w.2.2.known ∧ Revealed G T w.2.1 w.2.2.known := by
  obtain ⟨s, hs⟩ := z
  rw [hashSim_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      have hkn : (hashFreshT G T x s hs r).2.2.known = hs.known := by simp [hashFreshT]
      refine ⟨by rw [hkn]; exact hk, by rw [hkn]; exact KnownLE.refl _, ?_⟩
      rw [hkn]
      intro x' y' hxy b hb c hc
      simp only [hashFreshT] at hxy
      by_cases hx : x' = x
      · subst hx
        exact absurd ⟨b, hb⟩ (not_input_of_findNodeT hfind)
      · rw [Function.update_of_ne hx] at hxy
        exact hr x' y' hxy b hb c hc
    · rw [hfind] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      have hkn : (hashNodeT G T x s hs b).2.2 =
          revealAllT T (G.outs b) (findNodeT T (G.claims x) hs).2 := by
        simp only [hashNodeT]
        exact readAllT_snd T _ _ _
      have hk' : KnownT T (findNodeT T (G.claims x) hs).2.known := by
        rw [findNodeT_known]
        exact hk
      have hle : KnownLE hs.known (revealAllT T (G.outs b) (findNodeT T (G.claims x) hs).2).known := by
        have := knownLE_revealAllT T (G.outs b) (findNodeT T (G.claims x) hs).2
        rwa [findNodeT_known] at this
      rw [hkn]
      refine ⟨knownT_revealAllT hk', hle, ?_⟩
      intro x' y' hxy b' hb' c hc
      simp only [hashNodeT] at hxy
      by_cases hx : x' = x
      · subst hx
        obtain rfl : b' = b := hT (hb'.trans (input_of_findNodeT hfind).symm)
        rw [revealAllT_known_of_mem hk' hc]
        rfl
      · rw [Function.update_of_ne hx] at hxy
        exact hle.isSome (hr x' y' hxy b' hb' c hc)
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hk, KnownLE.refl _, hr⟩

end Steps

/-! ## Programs that only reveal -/

section Reveals

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)]

/-- With the table `T`, the program reveals the values at the coordinates `cs`, in this order,
does nothing else, and returns `v`. -/
def RevealsT (G : Graph κ R ι D Rng) (T : ∀ c, R c) (X : Prog D Rng κ R α) (v : α)
    (cs : List κ) : Prop :=
  ∀ z : State D Rng × HState κ R D Rng,
    (simulateQ (tableSim G T) X).run z = pure (v, z.1, revealAllT T cs z.2)

variable {G : Graph κ R ι D Rng} {T : ∀ c, R c}

theorem RevealsT.pure (a : α) : RevealsT G T (Pure.pure a) a [] := fun z => by
  rw [simulateQ_pure, StateT.run_pure]
  rfl

theorem RevealsT.reveal (c : κ) : RevealsT G T (Sim.reveal c) (T c) [c] := fun z => by
  have h : simulateQ (tableSim G T) (Sim.reveal c) = revealSim G T c := simulateQ_spec_query _ _
  rw [h, revealSim_run]
  rfl

theorem RevealsT.bind {X : Prog D Rng κ R α} {f : α → Prog D Rng κ R β} {a : α} {b : β}
    {cs cs' : List κ} (hx : RevealsT G T X a cs) (hf : RevealsT G T (f a) b cs') :
    RevealsT G T (X >>= f) b (cs ++ cs') := fun z => by
  rw [simulateQ_bind, StateT.run_bind, hx z, pure_bind, hf, revealAllT_append]

theorem RevealsT.map {X : Prog D Rng κ R α} {a : α} {cs : List κ} (f : α → β)
    (hx : RevealsT G T X a cs) : RevealsT G T (f <$> X) (f a) cs := fun z => by
  rw [simulateQ_map, StateT.run_map, hx z, map_pure]

theorem RevealsT.congr {X : Prog D Rng κ R α} {a a' : α} {cs cs' : List κ}
    (hx : RevealsT G T X a cs) (ha : a = a') (hcs : cs = cs') : RevealsT G T X a' cs' :=
  ha ▸ hcs ▸ hx

/-- Reading the coordinates of a list reveals them. -/
theorem RevealsT.readAll (cs : List κ) (g : ∀ c, R c) :
    ∃ g' : ∀ c, R c, RevealsT G T (Sim.readAll cs g) g' cs ∧ (∀ c ∈ cs, g' c = T c) ∧
      ∀ c, c ∉ cs → g' c = g c := by
  induction cs generalizing g with
  | nil => exact ⟨g, RevealsT.pure g, fun c hc => absurd hc (by simp), fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨g', hrun, hin, hout⟩ := ih (Function.update g c (T c))
    refine ⟨g', ?_, fun d hd => ?_, fun d hd => ?_⟩
    · unfold Sim.readAll
      exact (RevealsT.reveal c).bind hrun
    · by_cases hmem : d ∈ cs
      · exact hin d hmem
      · have hdc : d = c := by simpa [hmem] using hd
        subst hdc
        rw [hout d hmem, Function.update_self]
    · have h1 : d ≠ c := fun h => hd (by simp [h])
      have h2 : d ∉ cs := fun h => hd (List.mem_cons_of_mem _ h)
      rw [hout d h2, Function.update_of_ne h1]

/-- The simulator after a program that only reveals public values. -/
theorem RevealsT.inv {Pub : κ → Prop} {X : Prog D Rng κ R α} {a : α} {cs : List κ}
    (_hx : RevealsT G T X a cs) (hcs : ∀ c ∈ cs, Pub c) {z : State D Rng × HState κ R D Rng}
    (hz : Inv G T Pub z) : Inv G T Pub (z.1, revealAllT T cs z.2) :=
  ⟨hz.consistent.of_base_eq (revealAllT_base T cs z.2),
    hz.sound.of_known (fun h => by simpa using h) fun c hc =>
      (isSome_known_revealAllT T cs z.2 c hc).imp id (hcs c),
    hz.flagged⟩

end Reveals

end leanXMSS.MultiUser.Sim

end
