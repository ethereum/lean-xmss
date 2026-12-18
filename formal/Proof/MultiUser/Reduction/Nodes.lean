module

public import Mathlib.Tactic.DeriveFintype
public import Proof.MultiUser.Reduction.Parts

@[expose] public section

/-!
# The nodes of the hidden table

One leanXMSS key has four kinds of internal hash nodes (`Ix`):

* `secrets e` — the SHAKE256 derivation of the `80` chain starts of leaf `e`;
* `chain e i s` — step `s` (`0, 1, 2`) of chain `i` of leaf `e`;
* `leaf e` — the leaf hash of the `80` chain ends of leaf `e`;
* `node l j` — Merkle node `j` at level `l + 1` (`l : Fin 32`, `j < 2 ^ (32 - (l + 1))`).

`N` users have the nodes `Node N`: per user, the key derivation (`keysNode u`), every node of the
key (`ixNode u i`), and every randomizer base `H(SK.prf || P || M || BE_32(e))` (`randNode u e m`).
The hidden table (`Table N`) holds a seed per user and every part (`Tag`) of the answer of every
node.
-/

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.HashSig.OverPermutation leanXMSS.Generic

/-- The internal hash nodes of one leanXMSS key. -/
inductive Ix where
  | secrets (e : LeafIndex)
  | chain (e : LeafIndex) (i : ChainIndex) (s : ChainStep)
  | leaf (e : LeafIndex)
  | node (l : Fin logLifetime) (j : Fin (2 ^ (logLifetime - (l.val + 1))))
deriving DecidableEq, Fintype

/-- The level of a key node at the position of node `1` of a level: leaf `1` at level `0`, Merkle
node `node l 1` at level `l + 1`; `none` at every other position. -/
def Ix.oneLevel : Ix → Option ℕ
  | .leaf e => if e.val = 1 then some 0 else none
  | .node l j => if j.val = 1 then some (l.val + 1) else none
  | _ => none

/-- The root node of a key (`l = 31, j = 0`). -/
def rootIx : Ix := .node ⟨logLifetime - 1, by decide⟩ ⟨0, by decide⟩

variable [Pruning]

/-- A key node at node `1` of a level from `b` up: the surrogate of that level, a SHAKE256
derivation of the seed that the pruned key holds in place of the subtree at that position. The
nodes below it are in no input of the key. -/
def Ix.isSurrogate (i : Ix) : Bool :=
  match i.oneLevel with
  | some z => decide (keptHeight ≤ z)
  | none => false

/-- The level of a surrogate. -/
def Ix.level (i : Ix) : ℕ := i.oneLevel.getD 0

/-- The kind of a node of a key: `secrets` and the surrogates are SHAKE256 derivations, the others
Keccak-256. -/
def Ix.kind (i : Ix) : Kind :=
  if i.isSurrogate then .secrets else
    match i with
    | .secrets _ => .secrets
    | _ => .keccak

/-- The part of a key node that is its value in the tree: a surrogate's first 20 bytes, the
truncated digest `.lo` of every other node. -/
def Ix.tag (i : Ix) : Tag := if i.isSurrogate then .sec ⟨0, by decide⟩ else .lo

omit [Pruning] in
theorem Ix.oneLevel_chain (e : LeafIndex) (c : ChainIndex) (s : ChainStep) :
    (Ix.chain e c s).oneLevel = none := rfl

theorem Ix.isSurrogate_secrets (e : LeafIndex) : (Ix.secrets e).isSurrogate = false := rfl

theorem Ix.isSurrogate_chain (e : LeafIndex) (c : ChainIndex) (s : ChainStep) :
    (Ix.chain e c s).isSurrogate = false := rfl

theorem Ix.tag_chain (e : LeafIndex) (c : ChainIndex) (s : ChainStep) :
    (Ix.chain e c s).tag = .lo := rfl

theorem Ix.tag_of_not {i : Ix} (h : i.isSurrogate = false) : i.tag = .lo := by
  simp [Ix.tag, h]

theorem Ix.tag_of_surrogate {i : Ix} (h : i.isSurrogate = true) : i.tag = .sec ⟨0, by decide⟩ := by
  simp [Ix.tag, h]

theorem Ix.kind_of_surrogate {i : Ix} (h : i.isSurrogate = true) : i.kind = .secrets := by
  simp [Ix.kind, h]

theorem Ix.isSurrogate_node_iff (l : Fin logLifetime) (j : Fin (2 ^ (logLifetime - (l.val + 1)))) :
    (Ix.node l j).isSurrogate = true ↔ j.val = 1 ∧ keptHeight ≤ l.val + 1 := by
  simp only [Ix.isSurrogate, Ix.oneLevel]
  split_ifs with h <;> simp [h]

theorem Ix.isSurrogate_leaf_iff (e : LeafIndex) :
    (Ix.leaf e).isSurrogate = true ↔ e.val = 1 ∧ keptHeight = 0 := by
  simp only [Ix.isSurrogate, Ix.oneLevel]
  split_ifs with h <;> simp [h]

theorem Ix.isSurrogate_rootIx : rootIx.isSurrogate = false := by
  simp [rootIx, Ix.isSurrogate, Ix.oneLevel]

theorem Ix.tag_rootIx : rootIx.tag = .lo := Ix.tag_of_not Ix.isSurrogate_rootIx

/-- The nodes of `N` users: per user, the key derivation (`.inl ()`), the key nodes, and the
randomizer base of every `(e, m)`. -/
abbrev Node (N : ℕ) := Fin N × (Unit ⊕ Ix ⊕ (LeafIndex × Message))

/-- The kind of a node. -/
def Node.kind {N : ℕ} : Node N → Kind
  | (_, .inl _) => .keys
  | (_, .inr (.inl i)) => i.kind
  | (_, .inr (.inr _)) => .keccak

/-- The width in bits of a part of the answer of a node. -/
def width {N : ℕ} (b : Node N) (t : Tag) : ℕ := kindWidth b.kind t

/-- The coordinates of the table: the seed of a user, and a part of the answer of a node. -/
abbrev Coord (N : ℕ) := Fin N ⊕ (Node N × Tag)

instance {N : ℕ} : DecidableEq (Node N) :=
  @instDecidableEqProd _ _ _ (@instDecidableEqSum _ _ _ (@instDecidableEqSum _ _ _ _))

instance {N : ℕ} : DecidableEq (Coord N) :=
  @instDecidableEqSum _ _ _ (@instDecidableEqProd _ _ _ _)

instance {N : ℕ} : Fintype (Node N) := instFintypeProd _ _

instance {N : ℕ} : Fintype (Coord N) := instFintypeSum _ _

/-- The values of the table: a seed, or a part of the answer of a node. -/
abbrev Val {N : ℕ} : Coord N → Type :=
  fun c => Sum.elim (fun _ => MasterSeed) (fun bt : Node N × Tag => BitVec (width bt.1 bt.2)) c

instance {N : ℕ} (c : Coord N) : DecidableEq (Val c) := by
  cases c <;> exact inferInstanceAs (DecidableEq (BitVec _))

instance {N : ℕ} (c : Coord N) : Fintype (Val c) := by
  cases c <;> exact inferInstanceAs (Fintype (BitVec _))

instance {N : ℕ} (c : Coord N) : Inhabited (Val c) := by
  cases c <;> exact inferInstanceAs (Inhabited (BitVec _))

instance {N : ℕ} (c : Coord N) : Nonempty (Val c) := ⟨default⟩

instance {N : ℕ} (c : Coord N) : SampleableType (Val c) := by
  cases c <;> exact inferInstanceAs (SampleableType (BitVec _))

/-- The hidden table of `N` users. -/
abbrev Table (N : ℕ) := ∀ c : Coord N, Val c

noncomputable instance {N : ℕ} : Fintype (Table N) := Pi.instFintype

/-! ## Addresses and targets of key nodes -/

/-- The address of the position of a key node: the tweakable-hash domain it is hashed at, or would
be if it were not a surrogate (`none` for `secrets`). -/
def Ix.address : Ix → Option HashDomain
  | .secrets _ => none
  | .chain e i s => some (.chain e i s)
  | .leaf e => some (.leaf e)
  | .node l j => some (.node (l.val + 1) j.val)

omit [Pruning] in
theorem Ix.address_inRange {i : Ix} {dom : HashDomain} (h : i.address = some dom) :
    hashDomainInRange dom := by
  cases i with
  | secrets _ => simp [Ix.address] at h
  | chain _ _ _ => simp [Ix.address] at h; subst h; trivial
  | leaf _ => simp [Ix.address] at h; subst h; trivial
  | node l j =>
    simp [Ix.address] at h; subst h
    refine ⟨?_, ?_⟩
    · have := l.isLt; simp [logLifetime] at this ⊢; omega
    · have hl : logLifetime = 32 := rfl
      exact j.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

omit [Pruning] in
theorem Ix.eq_of_address {i j : Ix} {dom : HashDomain}
    (hi : i.address = some dom) (hj : j.address = some dom) : i = j := by
  cases i <;> cases j <;> simp only [Ix.address, Option.some.injEq, reduceCtorEq] at hi hj
  · rw [← hi] at hj; cases hj; rfl
  · rw [← hi] at hj; cases hj
  · rw [← hi] at hj; cases hj
  · rw [← hi] at hj; cases hj
  · rw [← hi] at hj; cases hj; rfl
  · rw [← hi] at hj; cases hj
  · rw [← hi] at hj; cases hj
  · rw [← hi] at hj; cases hj
  · rename_i l₁ n₁ l₂ n₂
    rw [← hi] at hj
    obtain ⟨hl, hn⟩ := HashDomain.node.inj hj
    have hl' : l₁ = l₂ := Fin.ext (Nat.succ.inj hl.symm)
    subst hl'
    exact congrArg (Ix.node l₁) (Fin.ext hn.symm)

omit [Pruning] in
theorem Ix.eq_of_address_fields {i j : Ix} {dom₁ dom₂ : HashDomain}
    (hi : i.address = some dom₁) (hj : j.address = some dom₂)
    (hf : hashDomainFields dom₁ = hashDomainFields dom₂) : i = j := by
  have hd := hashDomainFields_inj (Ix.address_inRange hi) (Ix.address_inRange hj) hf
  subst hd
  exact Ix.eq_of_address hi hj

/-- The tweakable-hash domain of a Keccak-256 node of a key (`none` for `secrets` and the
surrogates). -/
def Ix.domain (i : Ix) : Option HashDomain := if i.isSurrogate then none else i.address

theorem Ix.domain_eq_some {i : Ix} {dom : HashDomain} :
    i.domain = some dom ↔ i.isSurrogate = false ∧ i.address = some dom := by
  unfold Ix.domain
  cases i.isSurrogate <;> simp

theorem Ix.domain_of_not {i : Ix} (h : i.isSurrogate = false) : i.domain = i.address := by
  simp [Ix.domain, h]

theorem Ix.not_surrogate_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    i.isSurrogate = false := (Ix.domain_eq_some.mp h).1

theorem Ix.address_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    i.address = some dom := (Ix.domain_eq_some.mp h).2

theorem Ix.isSurrogate_of_domain_none {i : Ix} (h : i.domain = none) (hi : ∀ e, i ≠ .secrets e) :
    i.isSurrogate = true := by
  cases hs : i.isSurrogate
  · rw [Ix.domain_of_not hs] at h
    cases i with
    | secrets e => exact absurd rfl (hi e)
    | _ => simp [Ix.address] at h
  · rfl

theorem Ix.domain_chain (e : LeafIndex) (c : ChainIndex) (s : ChainStep) :
    (Ix.chain e c s).domain = some (.chain e c s) := rfl

theorem Ix.domain_secrets (e : LeafIndex) : (Ix.secrets e).domain = none := rfl

theorem Ix.kind_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    i.kind = .keccak := by
  have hs := Ix.not_surrogate_of_domain h
  have ha := Ix.address_of_domain h
  simp only [Ix.kind, hs, Bool.false_eq_true, ↓reduceIte]
  cases i <;> simp [Ix.address] at ha ⊢

theorem Ix.domain_inRange {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    hashDomainInRange dom := Ix.address_inRange (Ix.address_of_domain h)

theorem Ix.eq_of_domain {i j : Ix} {dom : HashDomain}
    (hi : i.domain = some dom) (hj : j.domain = some dom) : i = j :=
  Ix.eq_of_address (Ix.address_of_domain hi) (Ix.address_of_domain hj)

theorem Ix.eq_of_fields {i j : Ix} {dom₁ dom₂ : HashDomain}
    (hi : i.domain = some dom₁) (hj : j.domain = some dom₂)
    (hf : hashDomainFields dom₁ = hashDomainFields dom₂) : i = j :=
  Ix.eq_of_address_fields (Ix.address_of_domain hi) (Ix.address_of_domain hj) hf

/-- Which `(Ix, Tag)` a `HashDomain` aims at: the node at its position and the part holding the
node's value (`.lo`, or the first 20 bytes of a surrogate). -/
def aim : HashDomain → Option (Ix × Tag)
  | .chain e i s => some (.chain e i s, .lo)
  | .leaf e => some (.leaf e, (Ix.leaf e).tag)
  | .node l j =>
    if h : 1 ≤ l ∧ l ≤ logLifetime ∧ j < 2 ^ (logLifetime - l) then
      some (.node ⟨l - 1, by omega⟩ ⟨j, by simpa [show l - 1 + 1 = l by omega] using h.2.2⟩,
        (Ix.node ⟨l - 1, by omega⟩ ⟨j, by simpa [show l - 1 + 1 = l by omega] using h.2.2⟩).tag)
    else none

theorem aim_of_address {i : Ix} {dom : HashDomain} (h : i.address = some dom) :
    aim dom = some (i, i.tag) := by
  cases i with
  | secrets _ => simp [Ix.address] at h
  | chain e i s => simp [Ix.address] at h; subst h; rfl
  | leaf e => simp [Ix.address] at h; subst h; rfl
  | node l j =>
    simp [Ix.address] at h; subst h
    have hcond : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ logLifetime ∧
        j.val < 2 ^ (logLifetime - (l.val + 1)) := ⟨by omega, l.isLt, j.isLt⟩
    simp only [aim, hcond]
    cases l; cases j; rfl

theorem aim_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    aim dom = some (i, .lo) := by
  rw [aim_of_address (Ix.address_of_domain h), Ix.tag_of_not (Ix.not_surrogate_of_domain h)]

theorem address_of_aim {dom : HashDomain} {i : Ix} {t : Tag} (h : aim dom = some (i, t)) :
    i.address = some dom ∧ t = i.tag := by
  cases dom with
  | chain e c s =>
    simp only [aim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | leaf e =>
    simp only [aim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | node l j =>
    simp only [aim] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl⟩
      simp [Ix.address, Nat.sub_add_cancel hc.1]
    · simp at h

theorem domain_of_aim {dom : HashDomain} {i : Ix} {t : Tag} (h : aim dom = some (i, t))
    (hs : i.isSurrogate = false) : i.domain = some dom ∧ t = .lo := by
  obtain ⟨ha, ht⟩ := address_of_aim h
  exact ⟨by rw [Ix.domain_of_not hs, ha], by rw [ht, Ix.tag_of_not hs]⟩

theorem aim_width {dom : HashDomain} {i : Ix} {t : Tag} (h : aim dom = some (i, t)) :
    kindWidth i.kind t = digestBits := by
  obtain ⟨ha, rfl⟩ := address_of_aim h
  cases hs : i.isSurrogate
  · rw [Ix.tag_of_not hs]
    have : i.kind = .keccak := Ix.kind_of_domain (by rw [Ix.domain_of_not hs, ha])
    rw [this]; rfl
  · rw [Ix.tag_of_surrogate hs, Ix.kind_of_surrogate hs]; rfl

/-- The last step of a chain (`chainLength - 2 = 2`). -/
def lastStep : ChainStep := ⟨chainLength - 2, by decide⟩

theorem two_mul_add_one_lt_lifetime {l : Fin logLifetime}
    {j : Fin (2 ^ (logLifetime - (l.val + 1)))} (hl : l.val = 0) :
    2 * j.val + 1 < lifetime := by
  have heq : logLifetime - (l.val + 1) = logLifetime - 1 := by omega
  have hj0 : j.val < 2 ^ (logLifetime - 1) := lt_of_lt_of_eq j.isLt (congrArg (2 ^ ·) heq)
  have hpow : 2 ^ (logLifetime - 1) * 2 = lifetime := by
    change 2 ^ 31 * 2 = 2 ^ 32; rw [← pow_succ]
  omega

theorem two_mul_add_one_lt_node {l : Fin logLifetime}
    {j : Fin (2 ^ (logLifetime - (l.val + 1)))} (hl : l.val ≠ 0) :
    2 * j.val + 1 < 2 ^ (logLifetime - (l.val - 1 + 1)) := by
  have hpow : 2 ^ (logLifetime - (l.val - 1 + 1)) = 2 ^ (logLifetime - (l.val + 1)) * 2 := by
    rw [← pow_succ]
    congr 1
    have := l.isLt; omega
  have hj := j.isLt
  omega

/-- The `(Ix, Tag)` parts read in the payload of a key node: a node's two children, each at the part
holding its value (`Ix.tag`: the right child at node `1` of a level from `b` up is a surrogate);
nothing for a surrogate or `secrets`. -/
def Ix.reads : Ix → List (Ix × Tag)
  | .secrets _ => []
  | .chain e i s =>
    if h : s.val = 0 then [(.secrets e, .sec i)]
    else [(.chain e i ⟨s.val - 1, by omega⟩, .lo)]
  | .leaf e =>
    if (Ix.leaf e).isSurrogate then [] else
    List.ofFn fun i : ChainIndex => (.chain e i lastStep, .lo)
  | .node l j =>
    if (Ix.node l j).isSurrogate then [] else
    if h : l.val = 0 then
      have hj := two_mul_add_one_lt_lifetime (j := j) h
      [(.leaf ⟨2 * j.val, by omega⟩, .lo),
       (.leaf ⟨2 * j.val + 1, hj⟩, (Ix.leaf ⟨2 * j.val + 1, hj⟩).tag)]
    else
      have hl : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) h
      have hj0 : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hj1 : 2 * j.val + 1 < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      [(.node ⟨l.val - 1, hl⟩ ⟨2 * j.val, hj0⟩, .lo),
       (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩,
        (Ix.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩).tag)]

/-- The Keccak-256 payload of a key node, built from a table's node parts `lab` (empty for a
surrogate and `secrets`). -/
def Ix.payload (lab : Ix → Tag → Digest) : Ix → HashInput
  | .secrets _ => []
  | .chain e i s =>
    littleEndianBytes 20 (if h : s.val = 0 then lab (.secrets e) (.sec i)
      else lab (.chain e i ⟨s.val - 1, by omega⟩) .lo)
  | .leaf e =>
    if (Ix.leaf e).isSurrogate then [] else
    digestsPayload fun i => lab (.chain e i lastStep) .lo
  | .node l j =>
    if (Ix.node l j).isSurrogate then [] else
    if h : l.val = 0 then
      have hj := two_mul_add_one_lt_lifetime (j := j) h
      nodePayload (lab (.leaf ⟨2 * j.val, by omega⟩) .lo)
        (lab (.leaf ⟨2 * j.val + 1, hj⟩) (Ix.leaf ⟨2 * j.val + 1, hj⟩).tag)
    else
      have hl : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) h
      have hj0 : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hj1 : 2 * j.val + 1 < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      nodePayload
        (lab (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val, hj0⟩) .lo)
        (lab (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩)
          (Ix.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩).tag)

/-- The left child of a node is never a surrogate: its index is even. -/
theorem Ix.leaf_even_tag (e : LeafIndex) (he : e.val % 2 = 0) : (Ix.leaf e).tag = .lo := by
  refine Ix.tag_of_not ?_
  cases h : (Ix.leaf e).isSurrogate
  · rfl
  · have := (Ix.isSurrogate_leaf_iff e).mp h; omega

theorem Ix.node_even_tag (l : Fin logLifetime) (j : Fin (2 ^ (logLifetime - (l.val + 1))))
    (hj : j.val % 2 = 0) : (Ix.node l j).tag = .lo := by
  refine Ix.tag_of_not ?_
  cases h : (Ix.node l j).isSurrogate
  · rfl
  · have := (Ix.isSurrogate_node_iff l j).mp h; omega

/-- A key node other than `secrets` has a value of `160` bits at its part `Ix.tag`. -/
theorem Ix.width_tag {i : Ix} (hi : ∀ e, i ≠ .secrets e) : kindWidth i.kind i.tag = digestBits := by
  cases hs : i.isSurrogate
  · rw [Ix.tag_of_not hs]
    simp only [Ix.kind, hs, Bool.false_eq_true, ↓reduceIte]
    cases i with
    | secrets e => exact absurd rfl (hi e)
    | _ => rfl
  · rw [Ix.tag_of_surrogate hs, Ix.kind_of_surrogate hs]; rfl

theorem Ix.reads_of_surrogate {i : Ix} (h : i.isSurrogate = true) : i.reads = [] := by
  cases i with
  | secrets _ => rfl
  | chain _ _ _ => simp [Ix.isSurrogate_chain] at h
  | leaf e => simp only [Ix.reads, h, ↓reduceIte]
  | node l j => simp only [Ix.reads, h, ↓reduceIte]

theorem Ix.payload_of_surrogate (lab : Ix → Tag → Digest) {i : Ix} (h : i.isSurrogate = true) :
    i.payload lab = [] := by
  cases i with
  | secrets _ => rfl
  | chain _ _ _ => simp [Ix.isSurrogate_chain] at h
  | leaf e => simp only [Ix.payload, h, ↓reduceIte]
  | node l j => simp only [Ix.payload, h, ↓reduceIte]

theorem Ix.payload_length (lab : Ix → Tag → Digest) {i : Ix} {dom : HashDomain}
    (hd : i.domain = some dom) : (i.payload lab).length = honestLength dom := by
  obtain ⟨hs, ha⟩ := Ix.domain_eq_some.mp hd
  cases i with
  | secrets _ => simp [Ix.address] at ha
  | chain e c s =>
    simp [Ix.address] at ha; subst ha
    exact littleEndianBytes20_length _
  | leaf e =>
    simp [Ix.address] at ha; subst ha
    simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte]
    rw [digestsPayload_length']; rfl
  | node l j =>
    simp [Ix.address] at ha; subst ha
    simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact nodePayload_length _ _

theorem Ix.payload_congr {lab₁ lab₂ : Ix → Tag → Digest} {i : Ix}
    (h : ∀ p ∈ i.reads, lab₁ p.1 p.2 = lab₂ p.1 p.2) : i.payload lab₁ = i.payload lab₂ := by
  cases i with
  | secrets _ => rfl
  | chain e c s =>
    dsimp only [Ix.payload]
    congr 1
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceDIte]
      exact h (.secrets e, .sec c) (by simp [Ix.reads, hs])
    · simp only [hs, ↓reduceDIte]
      exact h (.chain e c ⟨s.val - 1, by omega⟩, .lo) (by simp [Ix.reads, hs])
  | leaf e =>
    cases hsur : (Ix.leaf e).isSurrogate
    · simp only [Ix.payload, hsur, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext c
      exact h (.chain e c lastStep, .lo) (by simp [Ix.reads, hsur])
    · rw [Ix.payload_of_surrogate _ hsur, Ix.payload_of_surrogate _ hsur]
  | node l j =>
    cases hsur : (Ix.node l j).isSurrogate
    · have h' := h
      simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte] at h'
      simp only [Ix.payload, hsur, Bool.false_eq_true, ↓reduceIte]
      split_ifs at h' ⊢ with hl
      · congr 1
        · exact h' _ List.mem_cons_self
        · exact h' _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · congr 1
        · exact h' _ List.mem_cons_self
        · exact h' _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [Ix.payload_of_surrogate _ hsur, Ix.payload_of_surrogate _ hsur]

theorem Ix.payload_inj {lab₁ lab₂ : Ix → Tag → Digest} {i : Ix}
    (h : i.payload lab₁ = i.payload lab₂) : ∀ p ∈ i.reads, lab₁ p.1 p.2 = lab₂ p.1 p.2 := by
  cases i with
  | secrets _ => intro _ hp; simp [Ix.reads] at hp
  | chain e c s =>
    intro p hp
    dsimp only [Ix.payload] at h
    dsimp only [Ix.reads] at hp
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceDIte, List.mem_singleton] at h hp
      subst hp
      exact littleEndianBytes_inj 20 h
    · simp only [hs, ↓reduceDIte, List.mem_singleton] at h hp
      subst hp
      exact littleEndianBytes_inj 20 h
  | leaf e =>
    intro p hp
    cases hsur : (Ix.leaf e).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hp
      simp only [Ix.payload, hsur, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c, rfl⟩ := hp
      exact congrFun (digestsPayload_inj h) c
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp
  | node l j =>
    intro p hp
    cases hsur : (Ix.node l j).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte] at hp
      simp only [Ix.payload, hsur, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h hp
      · obtain ⟨h1, h2⟩ := nodePayload_inj h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
      · obtain ⟨h1, h2⟩ := nodePayload_inj h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp

/-- A part read in a payload: the part `.sec c` of `secrets`, or the value `Ix.tag` of another
node. -/
theorem Ix.mem_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) :
    (∃ e c, p = (.secrets e, .sec c)) ∨ ((∀ e, p.1 ≠ .secrets e) ∧ p.2 = p.1.tag) := by
  cases i with
  | secrets _ => simp [Ix.reads] at hp
  | chain e c s =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact Or.inl ⟨e, c, rfl⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact Or.inr ⟨fun _ ↦ by simp, rfl⟩
  | leaf e =>
    cases hsur : (Ix.leaf e).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hp
      obtain ⟨c, rfl⟩ := hp
      exact Or.inr ⟨fun _ ↦ by simp, rfl⟩
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp
  | node l j =>
    cases hsur : (Ix.node l j).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte] at hp
      split_ifs at hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inr ⟨fun _ ↦ by simp, (Ix.leaf_even_tag _ (by simp)).symm⟩
        · exact Or.inr ⟨fun _ ↦ by simp, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inr ⟨fun _ ↦ by simp, (Ix.node_even_tag _ _ (by simp)).symm⟩
        · exact Or.inr ⟨fun _ ↦ by simp, rfl⟩
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp

theorem Ix.width_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) :
    kindWidth p.1.kind p.2 = digestBits := by
  rcases Ix.mem_reads hp with ⟨e, c, rfl⟩ | ⟨hne, ht⟩
  · rfl
  · rw [ht]; exact Ix.width_tag hne

/-! ## Ranks -/

/-- The rank of a key node: `secrets` is 0, chains 1..3, leaves 4, Merkle nodes 5..36. -/
def Ix.rank : Ix → ℕ
  | .secrets _ => 0
  | .chain _ _ s => s.val + 1
  | .leaf _ => chainLength
  | .node l _ => chainLength + 1 + l.val

theorem Ix.rank_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) : p.1.rank < i.rank := by
  cases i with
  | secrets _ => simp [Ix.reads] at hp
  | chain e c s =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp; subst hp; simp [Ix.rank]
    · simp only [List.mem_singleton] at hp; subst hp; simp [Ix.rank]; omega
  | leaf e =>
    cases hsur : (Ix.leaf e).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hp
      obtain ⟨c, rfl⟩ := hp
      simp [Ix.rank, lastStep, chainLength, winternitzBits]
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp
  | node l j =>
    cases hsur : (Ix.node l j).isSurrogate
    · simp only [Ix.reads, hsur, Bool.false_eq_true, ↓reduceIte] at hp
      split_ifs at hp with hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (simp [Ix.rank]; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (simp [Ix.rank]; omega)
    · rw [Ix.reads_of_surrogate hsur] at hp; cases hp

/-! ## Separator parts `sep` -/

/-- Predicate for the 160-bit output parts of a key: every `(.secrets e, .sec i)`, and the value
`(i, i.tag)` of every other key node (its truncated digest `.lo`, or a surrogate's first 20 bytes). -/
def SepPart : Ix × Tag → Prop
  | (.secrets _, .sec _) => True
  | (.secrets _, _) => False
  | (i, t) => t = i.tag

instance (p : Ix × Tag) : Decidable (SepPart p) := by
  rcases p with ⟨i, t⟩
  cases i <;> cases t <;> (unfold SepPart; infer_instance)

/-- The finite set of separator parts of a key. -/
noncomputable def sep : Finset (Ix × Tag) :=
  Finset.univ.filter SepPart

theorem mem_sep {p : Ix × Tag} : p ∈ sep ↔ SepPart p := by
  simp [sep]

private theorem sum_pow_two_sub_le : ∀ n : ℕ, ∑ l : Fin n, 2 ^ (n - (l.val + 1)) ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_add, Nat.add_sub_cancel, Fin.val_succ,
      Nat.add_sub_add_right]
    have ih := sum_pow_two_sub_le n
    rw [pow_succ']
    omega

theorem sepPart_of_ne {i : Ix} {t : Tag} (hi : ∀ e, i ≠ .secrets e) : SepPart (i, t) ↔ t = i.tag := by
  cases i with
  | secrets e => exact absurd rfl (hi e)
  | _ => rfl

/-- Cardinality upper bound on `sep`: `≤ 322 * 2 ^ 32`. -/
theorem card_sep_le : sep.card ≤ 322 * 2 ^ 32 := by
  classical
  let T := (LeafIndex × ChainIndex) ⊕ (LeafIndex × ChainIndex × ChainStep) ⊕ LeafIndex ⊕
      ((l : Fin logLifetime) × Fin (2 ^ (logLifetime - (l.val + 1))))
  let g : { p : Ix × Tag // SepPart p } → T := fun ⟨⟨i, t⟩, _⟩ =>
    match i, t with
    | .secrets e, .sec c => .inl (e, c)
    | .secrets e, _ => .inl (e, ⟨0, by decide⟩)
    | .chain e c s, _ => .inr (.inl (e, c, s))
    | .leaf e, _ => .inr (.inr (.inl e))
    | .node l j, _ => .inr (.inr (.inr ⟨l, j⟩))
  let gInv : T → Ix × Tag
    | .inl (e, c) => (.secrets e, .sec c)
    | .inr (.inl (e, c, s)) => (.chain e c s, (Ix.chain e c s).tag)
    | .inr (.inr (.inl e)) => (.leaf e, (Ix.leaf e).tag)
    | .inr (.inr (.inr ⟨l, j⟩)) => (.node l j, (Ix.node l j).tag)
  have hgInv : ∀ a : { p : Ix × Tag // SepPart p }, gInv (g a) = a.1 := by
    rintro ⟨⟨i, t⟩, hp⟩
    cases i with
    | secrets e => cases t <;> first | rfl | exact False.elim hp
    | chain e c s => exact Prod.ext rfl ((sepPart_of_ne (by simp)).mp hp).symm
    | leaf e => exact Prod.ext rfl ((sepPart_of_ne (by simp)).mp hp).symm
    | node l j => exact Prod.ext rfl ((sepPart_of_ne (by simp)).mp hp).symm
  have hg : Function.Injective g := fun a b h => by
    apply Subtype.ext
    rw [← hgInv a, ← hgInv b, h]
  have hcard : sep.card = Fintype.card { p : Ix × Tag // SepPart p } := by
    rw [sep, Fintype.card_subtype]
  calc sep.card
      = Fintype.card { p : Ix × Tag // SepPart p } := hcard
    _ ≤ Fintype.card T := Fintype.card_le_of_injective g hg
    _ = lifetime * chainCount + (lifetime * (chainCount * (chainLength - 1)) +
          (lifetime + ∑ l : Fin logLifetime, 2 ^ (logLifetime - (l.val + 1)))) := by
        simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    _ ≤ 80 * 2 ^ 32 + (240 * 2 ^ 32 + (2 ^ 32 + 2 ^ 32)) := by
        have h1 : lifetime * chainCount = 80 * 2 ^ 32 := by
          change 2 ^ 32 * 80 = 80 * 2 ^ 32; rw [Nat.mul_comm]
        have h2 : lifetime * (chainCount * (chainLength - 1)) = 240 * 2 ^ 32 := by
          change 2 ^ 32 * (80 * 3) = 240 * 2 ^ 32; rw [Nat.mul_comm]
        have h3 : lifetime = 2 ^ 32 := rfl
        have h4 : ∑ l : Fin logLifetime, 2 ^ (logLifetime - (l.val + 1)) ≤ 2 ^ 32 :=
          sum_pow_two_sub_le logLifetime
        omega
    _ = 322 * 2 ^ 32 := by omega

attribute [irreducible] sep

theorem mem_sep_of_mem_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) : p ∈ sep := by
  rw [mem_sep]
  rcases Ix.mem_reads hp with ⟨e, c, rfl⟩ | ⟨hne, ht⟩
  · trivial
  · rcases p with ⟨q, t⟩
    exact (sepPart_of_ne hne).mpr ht

theorem rootIx_mem_sep : (rootIx, Tag.lo) ∈ sep :=
  mem_sep.mpr ((sepPart_of_ne (by simp [rootIx])).mpr Ix.tag_rootIx.symm)

theorem Ix.exists_sep (i : Ix) (hk : i.kind = .keccak) : ∃ p ∈ i.reads, p ∈ sep := by
  have hs : i.isSurrogate = false := by
    cases h : i.isSurrogate
    · rfl
    · rw [Ix.kind_of_surrogate h] at hk; cases hk
  cases i with
  | secrets _ => simp [Ix.kind] at hk
  | chain e c s =>
    by_cases hs0 : s.val = 0
    · have hmem : (Ix.secrets e, Tag.sec c) ∈ (Ix.chain e c s).reads := by simp [Ix.reads, hs0]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
    · have hmem : (Ix.chain e c ⟨s.val - 1, by omega⟩, Tag.lo) ∈ (Ix.chain e c s).reads := by
        simp [Ix.reads, hs0]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
  | leaf e =>
    have hmem : (Ix.chain e ⟨0, by decide⟩ lastStep, Tag.lo) ∈ (Ix.leaf e).reads := by
      simp [Ix.reads, hs]
    exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
  | node l j =>
    have hmem : ∃ p, p ∈ (Ix.node l j).reads := by
      simp only [Ix.reads, hs, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact ⟨_, List.mem_cons_self⟩
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, hp, mem_sep_of_mem_reads hp⟩

theorem width_of_mem_sep {p : Ix × Tag} (hp : p ∈ sep) : kindWidth p.1.kind p.2 = digestBits := by
  rw [mem_sep] at hp
  rcases p with ⟨i, t⟩
  cases i with
  | secrets e => cases t <;> first | rfl | exact False.elim hp
  | _ =>
    have ht := (sepPart_of_ne (by simp)).mp hp
    dsimp only
    rw [ht]
    exact Ix.width_tag (by simp)

end leanXMSS.MultiUser.Core

end
