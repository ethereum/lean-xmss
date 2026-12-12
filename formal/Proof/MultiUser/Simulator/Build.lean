module

public import Proof.MultiUser.Simulator.Invariant

@[expose] public section

/-!
# Hash structures from the way inputs are built

A hash structure is given here by the coordinates that the input of a node is made of, and the
input as a function of the table that these coordinates determine, and that determines them. The
claims of a hash input then need no parser: an input names the nodes whose input it is under
some table, with the values of that table.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α : Type}

/-- A hash structure, by the way the inputs of its nodes are built. The coordinates that an input
is made of may depend on the values at these coordinates: the first ones say which the others
are. -/
structure Builder (κ : Type) (R : κ → Type) (ι D Rng : Type) where
  /-- The coordinates that the input of a node is made of. -/
  ins : (∀ c, R c) → ι → List κ
  /-- The input that a node hashes. -/
  build : (∀ c, R c) → ι → D
  ins_congr : ∀ T T' b, (∀ c ∈ ins T' b, T c = T' c) → ins T b = ins T' b
  build_congr : ∀ T T' b, (∀ c ∈ ins T' b, T c = T' c) → build T b = build T' b
  build_inj : ∀ T T' b, build T b = build T' b → ∀ c ∈ ins T' b, T c = T' c
  /-- The coordinates that the label of a node is made of. -/
  outs : ι → List κ
  /-- The label of a node. -/
  label : (∀ c, R c) → ι → Rng
  label_congr : ∀ T T' b, (∀ c ∈ outs b, T c = T' c) → label T b = label T' b
  /-- The claims under which the answer `y` to the input `x` meets the target of a node. -/
  target : ι → D → Rng → Option (List (Claim κ R))

namespace Builder

variable (B : Builder κ R ι D Rng)

/-- Tables under which a node hashes the same input have the same coordinates for it. -/
theorem ins_eq_of_build_eq {T T' : ∀ c, R c} {b : ι} (h : B.build T b = B.build T' b) :
    B.ins T b = B.ins T' b :=
  B.ins_congr T T' b (B.build_inj T T' b h)

open scoped Classical in
/-- The claims of the input `x` for the node `b`: the values of a table under which `x` is the
input of `b`, if there is one. -/
noncomputable def claimsAt (b : ι) (x : D) : Option (List (Claim κ R)) :=
  if h : ∃ T, B.build T b = x then some ((B.ins h.choose b).map fun c => ⟨c, h.choose c⟩)
  else none

theorem claimsAt_eq_some {b : ι} {x : D} {cl : List (Claim κ R)} (h : B.claimsAt b x = some cl) :
    ∃ T, B.build T b = x ∧ cl = (B.ins T b).map fun c => ⟨c, T c⟩ := by
  unfold claimsAt at h
  split at h
  · rename_i hex
    exact ⟨hex.choose, hex.choose_spec, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

theorem claimsAt_isSome {T : ∀ c, R c} {b : ι} : (B.claimsAt b (B.build T b)).isSome = true := by
  unfold claimsAt
  rw [dite_eq_left ⟨T, rfl⟩]
  rfl

theorem claimsAt_eq_none {b : ι} {x : D} (h : B.claimsAt b x = none) (T : ∀ c, R c) :
    B.build T b ≠ x := by
  intro hx
  have := B.claimsAt_isSome (T := T) (b := b)
  rw [hx, h] at this
  simp at this

/-- The claims of an input for a node hold under a table exactly if it is the input of the node
under that table. -/
theorem holds_claimsAt {b : ι} {x : D} {cl : List (Claim κ R)} (h : B.claimsAt b x = some cl)
    (T : ∀ c, R c) : Holds T cl ↔ B.build T b = x := by
  obtain ⟨T', hT', rfl⟩ := B.claimsAt_eq_some h
  constructor
  · intro hholds
    rw [← hT']
    exact B.build_congr T T' b fun c hc => hholds ⟨c, T' c⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro hx e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact B.build_inj T T' b (hx.trans hT'.symm) c hc

/-- The claims of an input for a node are at the coordinates of the input of the node. -/
theorem mem_ins_of_claimsAt {b : ι} {x : D} {cl : List (Claim κ R)}
    (h : B.claimsAt b x = some cl) {T : ∀ c, R c} (hx : B.build T b = x) {e : Claim κ R}
    (he : e ∈ cl) : e.1 ∈ B.ins T b := by
  obtain ⟨T', hT', rfl⟩ := B.claimsAt_eq_some h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  rw [B.ins_eq_of_build_eq (hx.trans hT'.symm)]
  exact hc

theorem exists_claim_of_mem_ins {b : ι} {x : D} {cl : List (Claim κ R)}
    (h : B.claimsAt b x = some cl) {T : ∀ c, R c} (hx : B.build T b = x) {c : κ}
    (hc : c ∈ B.ins T b) : ∃ e ∈ cl, e.1 = c := by
  obtain ⟨T', hT', rfl⟩ := B.claimsAt_eq_some h
  rw [B.ins_eq_of_build_eq (hx.trans hT'.symm)] at hc
  exact ⟨⟨c, T' c⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩

variable [Fintype ι]

/-- The hash structure. -/
noncomputable def graph : Graph κ R ι D Rng where
  input := B.build
  claims x := Finset.univ.toList.filterMap fun b => (B.claimsAt b x).map fun cl => (b, cl)
  claims_spec := by
    intro T x b
    constructor
    · intro hx
      rcases hcl : B.claimsAt b x with _ | cl
      · exact absurd hx (B.claimsAt_eq_none hcl T)
      · refine ⟨cl, List.mem_filterMap.mpr ⟨b, by simp, by simp [hcl]⟩,
          (B.holds_claimsAt hcl T).mpr hx⟩
    · rintro ⟨cl, hmem, hholds⟩
      obtain ⟨b', -, hb'⟩ := List.mem_filterMap.mp hmem
      rcases hcl : B.claimsAt b' x with _ | cl'
      · simp [hcl] at hb'
      · simp only [hcl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact (B.holds_claimsAt hcl T).mp hholds
  outs := B.outs
  label := B.label
  label_congr := B.label_congr
  targets x y := Finset.univ.toList.filterMap fun b => B.target b x y

theorem mem_claims {x : D} {b : ι} {cl : List (Claim κ R)} :
    (b, cl) ∈ B.graph.claims x ↔ B.claimsAt b x = some cl := by
  change (b, cl) ∈ Finset.univ.toList.filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b', -, hb'⟩
    rcases hcl : B.claimsAt b' x with _ | cl'
    · simp [hcl] at hb'
    · simp only [hcl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hcl
  · intro h
    exact ⟨b, by simp, by simp [h]⟩

theorem mem_targets {x : D} {y : Rng} {target : List (Claim κ R)} :
    target ∈ B.graph.targets x y ↔ ∃ b, B.target b x y = some target := by
  change target ∈ Finset.univ.toList.filterMap _ ↔ _
  rw [List.mem_filterMap]
  exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, by simp, hb⟩⟩

/-- A set of coordinates is closed if the label of a node is public whenever its input is. -/
theorem closed_graph {Pub : κ → Prop}
    (h : ∀ T b, (∀ c ∈ B.ins T b, Pub c) → ∀ c ∈ B.outs b, Pub c) : Closed B.graph Pub := by
  intro x b cl hmem hcl c hc
  rw [mem_claims] at hmem
  obtain ⟨T, hT, -⟩ := B.claimsAt_eq_some hmem
  refine h T b (fun c' hc' => ?_) c hc
  obtain ⟨e, he, rfl⟩ := B.exists_claim_of_mem_ins hmem hT hc'
  exact hcl e he

/-- With a sound simulator, unless a guess at a hidden value was right: the input of a node that
was answered is made of public values only. -/
theorem public_of_sound {T : ∀ c, R c} {Pub : κ → Prop} {s : State D Rng}
    {hs : HState κ R D Rng} (h : Sound B.graph T Pub s hs) {b : ι} {y : Rng}
    (hlog : s.log (B.build T b) = some y) : hs.hit = true ∨ ∀ c ∈ B.ins T b, Pub c := by
  rcases h with h | ⟨-, hlog'⟩
  · exact Or.inl h
  · obtain ⟨cl, hmem, -, hcl⟩ := hlog' _ y hlog b rfl
    rw [mem_claims] at hmem
    refine Or.inr fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := B.exists_claim_of_mem_ins hmem rfl hc
    exact hcl e he

/-- With a flagged simulator: if the answer to an input of no node meets the target of a node,
the flag is set. -/
theorem flag_of_flagged {T : ∀ c, R c} {s : State D Rng} (h : Flagged B.graph T s) {x : D}
    {y : Rng} (hlog : s.log x = some y) (hno : ∀ b, B.build T b ≠ x) {b : ι}
    {target : List (Claim κ R)} (htarget : B.target b x y = some target)
    (hholds : Holds T target) : s.flag = true :=
  h x y hlog (fun ⟨b', hb'⟩ => hno b' hb') ⟨target, B.mem_targets.mpr ⟨b, htarget⟩, hholds⟩

end Builder

/-! ## The cost of the guesses with the lazy table -/

section Cost

variable [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]

/-- Looking for a node costs at most what its candidates cost. -/
theorem findCost_le_sum (known : ∀ c, Option (R c)) (claims : List (ι × List (Claim κ R))) :
    findCost known claims ≤ (claims.map fun bc => failCost known bc.2).sum := by
  induction claims with
  | nil => simp [findCost]
  | cons bc rest ih =>
    rw [findCost, List.map_cons, List.sum_cons]
    split
    · exact zero_le
    · exact add_le_add_right ih _

theorem sum_map_filterMap {β γ : Type} (l : List β) (g : β → Option γ) (f : γ → ℝ≥0∞) :
    ((l.filterMap g).map f).sum = (l.map fun b => ((g b).map f).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    rcases g b with _ | a <;> simp

variable [Fintype ι] (B : Builder κ R ι D Rng)

/-- The cost of a node as a candidate for an input. -/
noncomputable def Builder.nodeCost (known : ∀ c, Option (R c)) (x : D) (b : ι) : ℝ≥0∞ :=
  ((B.claimsAt b x).map (failCost known)).getD 0

/-- The cost of the target of a node for an input and its answer. -/
noncomputable def Builder.siteCost (known : ∀ c, Option (R c)) (x : D) (y : Rng) (b : ι) :
    ℝ≥0∞ :=
  ((B.target b x y).map (failCost known)).getD 0

theorem Builder.findCost_le (known : ∀ c, Option (R c)) (x : D) :
    findCost known (B.graph.claims x) ≤ ∑ b, B.nodeCost known x b := by
  refine (findCost_le_sum known _).trans (le_of_eq ?_)
  change ((Finset.univ.toList.filterMap fun b => (B.claimsAt b x).map fun cl => (b, cl)).map
    fun bc => failCost known bc.2).sum = _
  rw [sum_map_filterMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Builder.nodeCost
  rcases B.claimsAt b x with _ | cl <;> rfl

theorem Builder.targetCost_eq (known : ∀ c, Option (R c)) (x : D) (y : Rng) :
    targetCost known (B.graph.targets x y) = ∑ b, B.siteCost known x y b := by
  change ((Finset.univ.toList.filterMap fun b => B.target b x y).map (failCost known)).sum = _
  rw [sum_map_filterMap, Finset.sum_map_toList]
  rfl

omit [∀ c, Fintype (R c)] in
theorem Builder.anyL_eq_true (known : ∀ c, Option (R c)) (x : D) (y : Rng) :
    anyL known (B.graph.targets x y) = true ↔
      ∃ b target, B.target b x y = some target ∧ AllKnown known target := by
  unfold anyL
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨target, hmem, hall⟩
    obtain ⟨b, hb⟩ := B.mem_targets.mp hmem
    exact ⟨b, target, hb, hall⟩
  · rintro ⟨b, target, hb, hall⟩
    exact ⟨target, B.mem_targets.mpr ⟨b, hb⟩, hall⟩

omit [∀ c, Fintype (R c)] in
/-- The node that is found with the lazy table hashes the input under a table whose values at
the coordinates of that input are all revealed. -/
theorem Builder.build_of_findL {known : ∀ c, Option (R c)} {x : D} {b : ι}
    (h : findL known (B.graph.claims x) = some b) :
    ∃ T, B.build T b = x ∧ ∀ c ∈ B.ins T b, known c = some (T c) := by
  obtain ⟨cl, hmem, hall⟩ := findL_some h
  rw [B.mem_claims] at hmem
  obtain ⟨T, hT, rfl⟩ := B.claimsAt_eq_some hmem
  exact ⟨T, hT, fun c hc => hall ⟨c, T c⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

end Cost

end leanXMSS.MultiUser.Sim

end
