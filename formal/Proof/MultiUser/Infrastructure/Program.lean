module

public import Proof.MultiUser.Infrastructure.Eager

@[expose] public section

/-!
# Labels in place of hashes

In a hash structure every node hashes an input that is made of the hashes of other nodes: a chain,
a tree. Call the hash of a node its label. The input of a node depends on the labels of nodes of
smaller rank only, and different nodes hash different inputs.

With a random oracle the labels are uniform and independent, and they are independent of the
answers of the oracle to all other inputs. So the oracle may be replaced by this one: draw a
uniform label for every node, answer the input of a node by its label, and answer every other
input lazily. The output of a computation keeps its distribution, except when the labels make two
nodes hash the same input (`expectedValue_run_le_average_wrap`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser.RandomOracleModel

/-- Simulating a simulation is simulating with the simulated queries. -/
theorem simulateQ_comp {κ κ' α : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl' : QueryImpl spec' m)
    (w : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α) :
    simulateQ impl' (simulateQ w oa) = simulateQ (fun t => simulateQ impl' (w t)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u

/-- A hash structure: the input that each node hashes, as a function of the labels. The input of
a node depends on the labels of nodes of smaller rank only. -/
structure Labelling (ι D R : Type) where
  input : (ι → R) → ι → D
  rank : ι → ℕ
  input_congr : ∀ L L' b, (∀ c, rank c < rank b → L c = L' c) → input L b = input L' b

namespace Labelling

variable {ι D R α : Type} (S : Labelling ι D R)

/-- The inputs that some node hashes under some labels. -/
abbrev cells : Set D := Set.range fun p : (ι → R) × ι => S.input p.1 p.2

/-- Under these labels, different nodes hash different inputs. -/
def Good (L : ι → R) : Prop := Function.Injective (S.input L)

/-- The input of a node, as a cell. -/
def cell (L : ι → R) (b : ι) : S.cells := ⟨S.input L b, (L, b), rfl⟩

open scoped Classical in
/-- The table `g` with the inputs of the nodes answered by their labels. -/
noncomputable def program (g : S.cells → R) (L : ι → R) : S.cells → R :=
  fun a => if h : ∃ b, S.input L b = a.1 then L h.choose else g a

/-- The answers of a table to the inputs of the nodes under the labels `L`. -/
def relabel (g : S.cells → R) (L : ι → R) : ι → R := fun b => g (S.cell L b)

theorem choose_eq {L : ι → R} (hL : S.Good L) {b : ι} (h : ∃ b', S.input L b' = S.input L b) :
    h.choose = b :=
  hL h.choose_spec

theorem cell_choose {L : ι → R} {a : S.cells} (h : ∃ b, S.input L b = a.1) :
    S.cell L h.choose = a :=
  Subtype.ext h.choose_spec

theorem program_cell (g : S.cells → R) {L : ι → R} (hL : S.Good L) (b : ι) :
    S.program g L (S.cell L b) = L b := by
  have h : ∃ b', S.input L b' = (S.cell L b).1 := ⟨b, rfl⟩
  unfold program
  rw [dite_eq_left h]
  exact congrArg L (S.choose_eq hL h)

theorem program_of_not (g : S.cells → R) (L : ι → R) {a : S.cells}
    (h : ¬∃ b, S.input L b = a.1) : S.program g L a = g a := by
  unfold program
  rw [dite_eq_right h]

/-- The table that answers the inputs of the nodes by their labels has these labels. -/
theorem relabel_program (g : S.cells → R) {L : ι → R} (hL : S.Good L) :
    S.relabel (S.program g L) L = L :=
  funext fun b => S.program_cell g hL b

/-- Relabelling `n` times fixes the labels of the nodes of rank below `n`, whatever the labels
at the start. -/
theorem iterate_relabel (g : S.cells → R) :
    ∀ (n : ℕ) (L L' : ι → R) (b : ι), S.rank b < n →
      (S.relabel g)^[n] L b = (S.relabel g)^[n] L' b
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, L, L', b, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold relabel
    refine congrArg g (Subtype.ext ?_)
    exact S.input_congr _ _ b fun c hc => iterate_relabel g n L L' c (by omega)

variable [Fintype ι] [Inhabited R]

/-- The labels of a table: the answers to the inputs of the nodes, from the smallest rank up. -/
def labels (g : S.cells → R) : ι → R :=
  (S.relabel g)^[Finset.univ.sup S.rank + 1] fun _ => default

omit [Inhabited R] in
theorem rank_lt (b : ι) : S.rank b < Finset.univ.sup S.rank + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := S.rank) (Finset.mem_univ b))

/-- The labels of a table are the only labels that the table answers with. -/
theorem labels_eq_of_relabel {g : S.cells → R} {L : ι → R} (h : S.relabel g L = L) :
    S.labels g = L := by
  funext b
  have hfix : (S.relabel g)^[Finset.univ.sup S.rank + 1] L = L := Function.iterate_fixed h _
  rw [labels, S.iterate_relabel g _ _ L b (S.rank_lt b), hfix]

theorem relabel_labels (g : S.cells → R) : S.relabel g (S.labels g) = S.labels g := by
  funext b
  rw [labels, ← Function.iterate_succ_apply' (S.relabel g), Function.iterate_succ_apply]
  exact S.iterate_relabel g _ _ _ b (S.rank_lt b)

theorem labels_program (g : S.cells → R) {L : ι → R} (hL : S.Good L) :
    S.labels (S.program g L) = L :=
  S.labels_eq_of_relabel (S.relabel_program g hL)

open scoped Classical in
/-- A table with the answers at the inputs of the nodes replaced by other answers. -/
noncomputable def unprogram (g : S.cells → R) (j : ι → R) : S.cells → R :=
  fun a => if h : ∃ b, S.input (S.labels g) b = a.1 then j h.choose else g a

open scoped Classical in
theorem unprogram_of_labels {g : S.cells → R} {L : ι → R} (hg : S.labels g = L) (j : ι → R)
    (a : S.cells) :
    S.unprogram g j a = if h : ∃ b, S.input L b = a.1 then j h.choose else g a := by
  subst hg
  rfl

theorem unprogram_program (g : S.cells → R) {L : ι → R} (hL : S.Good L) :
    S.unprogram (S.program g L) (S.relabel g L) = g := by
  funext a
  rw [S.unprogram_of_labels (S.labels_program g hL)]
  by_cases h : ∃ b, S.input L b = a.1
  · rw [dite_eq_left h]
    exact congrArg g (S.cell_choose h)
  · rw [dite_eq_right h, S.program_of_not g L h]

theorem program_unprogram (g : S.cells → R) (j : ι → R) :
    S.program (S.unprogram g j) (S.labels g) = g := by
  funext a
  by_cases h : ∃ b, S.input (S.labels g) b = a.1
  · simp only [program, dite_eq_left h]
    exact (congrFun (S.relabel_labels g) _).symm.trans (congrArg g (S.cell_choose h))
  · simp only [program, dite_eq_right h, unprogram]

theorem relabel_unprogram (g : S.cells → R) (j : ι → R) (hg : S.Good (S.labels g)) :
    S.relabel (S.unprogram g j) (S.labels g) = j := by
  funext b
  have h : ∃ b', S.input (S.labels g) b' = (S.cell (S.labels g) b).1 := ⟨b, rfl⟩
  simp only [relabel, unprogram, dite_eq_left h]
  exact congrArg j (S.choose_eq hg h)

variable [DecidableEq ι] [DecidableEq D] [Fintype R]

noncomputable instance : Fintype S.cells := Fintype.ofFinite _

open scoped Classical in
/-- **A uniform table is a uniform table programmed with uniform labels**, where the labels make
different nodes hash different inputs. -/
theorem average_program (F : (S.cells → R) → ℝ≥0∞) :
    average (fun g : S.cells → R => if S.Good (S.labels g) then F g else 0) =
      average fun L : ι → R =>
        if S.Good L then average fun g : S.cells → R => F (S.program g L) else 0 := by
  have hsum : ∑ p : (S.cells → R) × (ι → R), (if S.Good p.2 then F (S.program p.1 p.2) else 0) =
      ∑ p : (S.cells → R) × (ι → R), (if S.Good (S.labels p.1) then F p.1 else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p => (S.program p.1 p.2, S.relabel p.1 p.2))
      (fun p => (S.unprogram p.1 p.2, S.labels p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [S.labels_program p.1 hp.2]
      exact hp.2
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext (S.unprogram_program p.1 hp.2) (S.labels_program p.1 hp.2)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext (S.program_unprogram p.1 p.2) (S.relabel_unprogram p.1 p.2 hp.2)
    · intro p _
      rfl
  let G : (S.cells → R) → ℝ≥0∞ := fun g => if S.Good (S.labels g) then F g else 0
  let G' : (ι → R) → ℝ≥0∞ := fun L =>
    if S.Good L then average fun g : S.cells → R => F (S.program g L) else 0
  have h1 : average (fun p : (S.cells → R) × (ι → R) => G p.1) = average G := by
    rw [average_prod]
    exact congrArg _ (funext fun g => average_const (α := ι → R) (G g))
  have h2 : average (fun p : (S.cells → R) × (ι → R) =>
      if S.Good p.2 then F (S.program p.1 p.2) else 0) = average G' := by
    rw [average_prod, average_comm]
    refine congrArg _ (funext fun L => ?_)
    by_cases hL : S.Good L
    · simp only [G', ite_eq_left hL]
    · simp only [G', ite_eq_right hL]
      exact average_const _
  change average G = average G'
  rw [← h1, ← h2]
  simp only [average]
  rw [hsum]

open scoped Classical in
/-- The labels of a uniform table make two nodes hash the same input as often as uniform labels
do. -/
theorem average_not_good :
    average (fun g : S.cells → R => if S.Good (S.labels g) then (0 : ℝ≥0∞) else 1) =
      average fun L : ι → R => if S.Good L then (0 : ℝ≥0∞) else 1 := by
  have hgood := S.average_program fun _ => (1 : ℝ≥0∞)
  simp only [average_const] at hgood
  have hsplit : ∀ {β : Type} [Fintype β] [Nonempty β] (c : β → Prop) [DecidablePred c],
      average (fun x => if c x then (1 : ℝ≥0∞) else 0) +
        average (fun x => if c x then (0 : ℝ≥0∞) else 1) = 1 := by
    intro β _ _ c _
    rw [← average_add]
    have : (fun x => (if c x then (1 : ℝ≥0∞) else 0) + if c x then (0 : ℝ≥0∞) else 1) =
        fun _ => 1 := funext fun x => by split <;> simp
    rw [this, average_const]
  have hfin : average (fun g : S.cells → R => if S.Good (S.labels g) then (1 : ℝ≥0∞) else 0) ≠
      ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (average_le_of_le fun g => by split <;> simp)
  have h1 := hsplit fun g : S.cells → R => S.Good (S.labels g)
  have h2 := hsplit fun L : ι → R => S.Good L
  rw [← hgood] at h2
  exact (ENNReal.add_right_inj hfin).mp (h1.trans h2.symm)

/-! ## The oracle that answers the inputs of the nodes by their labels -/

open scoped Classical in
/-- A hash call when the inputs of the nodes are answered by their labels: every other input
goes to the oracle. -/
noncomputable def wrapHash (L : ι → R) (x : D) : OracleComp (World D R) R :=
  if h : ∃ b, S.input L b = x then pure (L h.choose) else liftM ((World D R).query (.inr x))

/-- The oracles when the inputs of the nodes are answered by their labels. -/
noncomputable def wrap (L : ι → R) : QueryImpl (World D R) (OracleComp (World D R))
  | .inl n => liftM ((World D R).query (.inl n))
  | .inr x => S.wrapHash L x

variable [SampleableType R]

omit [Inhabited R] in
open scoped Classical in
/-- With the cells drawn in advance, answering the inputs of the nodes by their labels is
programming the table. -/
theorem simulateQ_eager_wrap (g : S.cells → R) (L : ι → R) (oa : OracleComp (World D R) α) :
    simulateQ (Eager.eagerImpl (· ∈ S.cells) g) (simulateQ (S.wrap L) oa) =
      simulateQ (Eager.eagerImpl (· ∈ S.cells) (S.program g L)) oa := by
  rw [simulateQ_comp]
  refine congrArg (fun impl => simulateQ impl oa) (funext fun t => ?_)
  rcases t with n | x
  · exact simulateQ_spec_query _ _
  · change simulateQ _ (S.wrapHash L x) = Eager.hashEager (· ∈ S.cells) (S.program g L) x
    unfold wrapHash
    by_cases h : ∃ b, S.input L b = x
    · have hx : x ∈ S.cells := ⟨(L, h.choose), h.choose_spec⟩
      rw [dite_eq_left h, simulateQ_pure, Eager.hashEager, dite_eq_left hx]
      have h' : ∃ b, S.input L b = (⟨x, hx⟩ : S.cells).1 := h
      simp only [program, dite_eq_left h']
    · rw [dite_eq_right h, simulateQ_spec_query]
      change Eager.hashEager (· ∈ S.cells) g x = _
      unfold Eager.hashEager
      by_cases hx : x ∈ S.cells
      · rw [dite_eq_left hx, dite_eq_left hx, S.program_of_not g L (a := ⟨x, hx⟩) h]
      · rw [dite_eq_right hx, dite_eq_right hx]

open scoped Classical in
/-- **Labels in place of hashes.** A value under the lazy random oracle is at most its value
under the oracle that answers the input of every node by a uniform label and every other input
lazily, the labels that make two nodes hash the same input counting as `1`. -/
theorem expectedValue_run_le_average_wrap (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1)
    (oa : OracleComp (World D R) α) :
    expectedValue ((simulateQ (impl D R) oa).run ∅) (fun z => f z.1) ≤
      average fun L : ι → R =>
        if S.Good L then
          expectedValue ((simulateQ (impl D R) (simulateQ (S.wrap L) oa)).run ∅) (fun z => f z.1)
        else 1 := by
  rw [Eager.expectedValue_run_eq_average_eager (· ∈ S.cells) f oa]
  have hle : ∀ g : S.cells → R,
      expectedValue ((simulateQ (Eager.eagerImpl (· ∈ S.cells) g) oa).run ∅) (fun z => f z.1) ≤
        (if S.Good (S.labels g) then
          expectedValue ((simulateQ (Eager.eagerImpl (· ∈ S.cells) g) oa).run ∅) (fun z => f z.1)
          else 0) + if S.Good (S.labels g) then (0 : ℝ≥0∞) else 1 := by
    intro g
    by_cases hg : S.Good (S.labels g)
    · simp [hg]
    · simp only [ite_eq_right hg, zero_add]
      exact expectedValue_le_of_le _ fun z => hf z.1
  refine le_trans (average_mono hle) ?_
  rw [average_add, S.average_program, S.average_not_good, ← average_add]
  refine average_mono fun L => ?_
  by_cases hL : S.Good L
  · simp only [ite_eq_left hL, add_zero]
    rw [Eager.expectedValue_run_eq_average_eager (· ∈ S.cells) f (simulateQ (S.wrap L) oa)]
    refine le_of_eq (congrArg _ (funext fun g => ?_))
    rw [S.simulateQ_eager_wrap]
  · simp [hL]

end Labelling

end leanXMSS.MultiUser

end
