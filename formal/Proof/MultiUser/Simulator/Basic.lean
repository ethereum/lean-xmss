module

public import Proof.MultiUser.Infrastructure.Hidden
public import Proof.MultiUser.Infrastructure.Eager
public import Proof.MultiUser.Infrastructure.Handlers

@[expose] public section

/-!
# A hash oracle over a hidden table

A hash structure has nodes; the input that a node hashes is made of values of a table, and so is
its label, the hash of that input. The oracle that answers the input of every node by its label
needs the whole table to recognize these inputs.

The simulator answers the same queries with two kinds of access to the table only: it reveals a
value, or guesses one. A hash input names the nodes whose input it can be, each with the values
it then claims for the coordinates of that input (`Graph.claims`). The simulator guesses the
claims one by one. If all are right, the input is the input of the node: it reveals the label and
answers with it. Otherwise it asks the random oracle, and checks the answer against the targets
of the input (`Graph.targets`), again by guesses.

This file defines the simulator and what its programs do with a fixed table.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng σ α : Type}

/-- A claim: a coordinate and a value for it. -/
abbrev Claim (κ : Type) (R : κ → Type) := Σ c, R c

/-- The table has the claimed values. -/
def Holds (T : ∀ c, R c) (claims : List (Claim κ R)) : Prop := ∀ e ∈ claims, T e.1 = e.2

instance [∀ c, DecidableEq (R c)] (T : ∀ c, R c) (claims : List (Claim κ R)) :
    Decidable (Holds T claims) :=
  inferInstanceAs (Decidable (∀ e ∈ claims, T e.1 = e.2))

/-- A hash structure over a table. -/
structure Graph (κ : Type) (R : κ → Type) (ι D Rng : Type) where
  /-- The input that a node hashes. -/
  input : (∀ c, R c) → ι → D
  /-- The nodes whose input a hash input can be, each with the values that the input then
  claims for coordinates of the table. -/
  claims : D → List (ι × List (Claim κ R))
  claims_spec : ∀ T x b, input T b = x ↔ ∃ cl, (b, cl) ∈ claims x ∧ Holds T cl
  /-- The coordinates that the label of a node is made of. -/
  outs : ι → List κ
  /-- The label of a node: the hash of its input. -/
  label : (∀ c, R c) → ι → Rng
  label_congr : ∀ T T' b, (∀ c ∈ outs b, T c = T' c) → label T b = label T' b
  /-- What the answer `y` to an input that is the input of no node must not be: each target is
  a list of claims. -/
  targets : D → Rng → List (List (Claim κ R))

/-! ## Programs -/

/-- Computations with the random-oracle world and access to the table. -/
abbrev Prog (D Rng κ : Type) (R : κ → Type) := OracleComp (World D Rng + Access κ R)

/-- A uniform sample. -/
def sample (n : ℕ) : Prog D Rng κ R (Fin (n + 1)) :=
  liftM ((World D Rng + Access κ R).query (.inl (.inl n)))

/-- A call to the random oracle. -/
def oracle (x : D) : Prog D Rng κ R Rng :=
  liftM ((World D Rng + Access κ R).query (.inl (.inr x)))

/-- Reveal the value at a coordinate. -/
def reveal (c : κ) : Prog D Rng κ R (R c) :=
  liftM ((World D Rng + Access κ R).query (.inr (.inl c)))

/-- Guess the value at a coordinate. -/
def guess (c : κ) (v : R c) : Prog D Rng κ R Bool :=
  liftM ((World D Rng + Access κ R).query (.inr (.inr ⟨c, v⟩)))

/-- Guess the claims one by one, up to the first wrong one. -/
def guessAll : List (Claim κ R) → Prog D Rng κ R Bool
  | [] => pure true
  | e :: es => do
    if ← guess e.1 e.2 then guessAll es else pure false

/-- The first node whose claims are all right. -/
def findNode : List (ι × List (Claim κ R)) → Prog D Rng κ R (Option ι)
  | [] => pure none
  | bc :: rest => do
    if ← guessAll bc.2 then pure (some bc.1) else findNode rest

/-- Whether the claims of some target are all right. -/
def anyTarget : List (List (Claim κ R)) → Prog D Rng κ R Bool
  | [] => pure false
  | target :: rest => do
    let first ← guessAll target
    let others ← anyTarget rest
    pure (first || others)

/-- Reveal the values at the coordinates and write them into `g`. -/
def readAll [DecidableEq κ] : List κ → (∀ c, R c) → Prog D Rng κ R (∀ c, R c)
  | [], g => pure g
  | c :: cs, g => do
    let r ← reveal c
    readAll cs (Function.update g c r)

/-! ## The simulator -/

/-- The state of the simulator: the hash inputs it answered, and whether an answer of the random
oracle met a target. -/
structure State (D Rng : Type) where
  log : D → Option Rng
  flag : Bool

/-- Nothing was answered. -/
def State.init : State D Rng := ⟨fun _ => none, false⟩

variable [DecidableEq κ] [DecidableEq D] [∀ c, Inhabited (R c)]

/-- A hash call to the simulator. -/
def simHash (G : Graph κ R ι D Rng) (x : D) : StateT (State D Rng) (Prog D Rng κ R) Rng :=
  StateT.mk fun s =>
    match s.log x with
    | some y => pure (y, s)
    | none => do
      match ← findNode (G.claims x) with
      | some b => do
        let g ← readAll (G.outs b) fun _ => default
        pure (G.label g b, { s with log := Function.update s.log x (some (G.label g b)) })
      | none => do
        let y ← oracle x
        let met ← anyTarget (G.targets x y)
        pure (y, { log := Function.update s.log x (some y), flag := s.flag || met })

/-- The simulator: hash calls go through `simHash`, everything else is passed on. -/
def handler (G : Graph κ R ι D Rng) :
    QueryImpl (World D Rng + Access κ R) (StateT (State D Rng) (Prog D Rng κ R))
  | .inl (.inl n) => StateT.lift (sample n)
  | .inl (.inr x) => simHash G x
  | .inr (.inl c) => StateT.lift (reveal c)
  | .inr (.inr ⟨c, v⟩) => StateT.lift (guess c v)

end leanXMSS.MultiUser.Sim

end
