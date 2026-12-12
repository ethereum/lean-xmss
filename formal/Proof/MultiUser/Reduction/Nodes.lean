module

public import Mathlib.Tactic.DeriveFintype
public import Proof.MultiUser.Reduction.Parts

@[expose] public section

/-!
# The nodes of the hidden table

One leanXMSS key has four kinds of internal hash nodes (`Ix`):

* `secrets e` — the SHAKE256 derivation of the `72` chain starts of leaf `e`;
* `chain e i s` — step `s` (`0, 1, 2`) of chain `i` of leaf `e`;
* `leaf e` — the leaf hash of the `72` chain ends of leaf `e`;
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

/-- The kind of a node of a key: `secrets` is a SHAKE256 derivation, the others are Keccak-256. -/
def Ix.kind : Ix → Kind
  | .secrets _ => .secrets
  | .chain .. => .keccak
  | .leaf _ => .keccak
  | .node .. => .keccak

/-- The root node of a key (`l = 31, j = 0`). -/
def rootIx : Ix := .node ⟨logLifetime - 1, by decide⟩ ⟨0, by decide⟩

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

/-- The tweakable-hash domain of a Keccak-256 node of a key (`none` for `secrets`). -/
def Ix.domain : Ix → Option HashDomain
  | .secrets _ => none
  | .chain e i s => some (.chain e i s)
  | .leaf e => some (.leaf e)
  | .node l j => some (.node (l.val + 1) j.val)

theorem Ix.kind_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    i.kind = .keccak := by
  cases i <;> simp [Ix.domain, Ix.kind] at h ⊢

theorem Ix.domain_inRange {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    hashDomainInRange dom := by
  cases i with
  | secrets _ => simp [Ix.domain] at h
  | chain _ _ _ => simp [Ix.domain] at h; subst h; trivial
  | leaf _ => simp [Ix.domain] at h; subst h; trivial
  | node l j =>
    simp [Ix.domain] at h; subst h
    refine ⟨?_, ?_⟩
    · have := l.isLt; simp [logLifetime] at this ⊢; omega
    · have hl : logLifetime = 32 := rfl
      exact j.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Ix.eq_of_domain {i j : Ix} {dom : HashDomain}
    (hi : i.domain = some dom) (hj : j.domain = some dom) : i = j := by
  cases i <;> cases j <;> simp only [Ix.domain, Option.some.injEq, reduceCtorEq] at hi hj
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

theorem Ix.eq_of_fields {i j : Ix} {dom₁ dom₂ : HashDomain}
    (hi : i.domain = some dom₁) (hj : j.domain = some dom₂)
    (hf : hashDomainFields dom₁ = hashDomainFields dom₂) : i = j := by
  have hd := hashDomainFields_inj (Ix.domain_inRange hi) (Ix.domain_inRange hj) hf
  subst hd
  exact Ix.eq_of_domain hi hj

/-- Which `(Ix, Tag)` a `HashDomain` aims at (always `.lo` for valid leanXMSS domains). -/
def aim : HashDomain → Option (Ix × Tag)
  | .chain e i s => some (.chain e i s, .lo)
  | .leaf e => some (.leaf e, .lo)
  | .node l j =>
    if h : 1 ≤ l ∧ l ≤ logLifetime ∧ j < 2 ^ (logLifetime - l) then
      some (.node ⟨l - 1, by omega⟩ ⟨j, by simpa [show l - 1 + 1 = l by omega] using h.2.2⟩, .lo)
    else none

theorem aim_of_domain {i : Ix} {dom : HashDomain} (h : i.domain = some dom) :
    aim dom = some (i, .lo) := by
  cases i with
  | secrets _ => simp [Ix.domain] at h
  | chain e i s => simp [Ix.domain] at h; subst h; rfl
  | leaf e => simp [Ix.domain] at h; subst h; rfl
  | node l j =>
    simp [Ix.domain] at h; subst h
    have hcond : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ logLifetime ∧
        j.val < 2 ^ (logLifetime - (l.val + 1)) := ⟨by omega, l.isLt, j.isLt⟩
    simp only [aim, hcond, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
    have hl : (⟨l.val + 1 - 1, by omega⟩ : Fin logLifetime) = l := Fin.ext (by simp)
    cases l; cases j; rfl

theorem domain_of_aim {dom : HashDomain} {i : Ix} {t : Tag} (h : aim dom = some (i, t)) :
    i.domain = some dom ∧ t = .lo := by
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
      simp [Ix.domain, Nat.sub_add_cancel hc.1]
    · simp at h

theorem aim_width {dom : HashDomain} {i : Ix} {t : Tag} (h : aim dom = some (i, t)) :
    kindWidth i.kind t = digestBits := by
  obtain ⟨hd, rfl⟩ := domain_of_aim h
  rw [Ix.kind_of_domain hd]; rfl

/-! ## Payloads and reads of Keccak-256 nodes -/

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

/-- The `(Ix, Tag)` parts read in the payload of a key node. -/
def Ix.reads : Ix → List (Ix × Tag)
  | .secrets _ => []
  | .chain e i s =>
    if h : s.val = 0 then [(.secrets e, .sec i)]
    else [(.chain e i ⟨s.val - 1, by omega⟩, .lo)]
  | .leaf e => List.ofFn fun i : ChainIndex => (.chain e i lastStep, .lo)
  | .node l j =>
    if h : l.val = 0 then
      have hj := two_mul_add_one_lt_lifetime (j := j) h
      [(.leaf ⟨2 * j.val, by omega⟩, .lo), (.leaf ⟨2 * j.val + 1, hj⟩, .lo)]
    else
      have hl : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) h
      have hj0 : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hj1 : 2 * j.val + 1 < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      [(.node ⟨l.val - 1, hl⟩ ⟨2 * j.val, hj0⟩, .lo),
       (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩, .lo)]

/-- The Keccak-256 payload of a key node, built from a table's node parts `lab`. -/
def Ix.payload (lab : Ix → Tag → Digest) : Ix → HashInput
  | .secrets _ => []
  | .chain e i s =>
    littleEndianBytes 18 (if h : s.val = 0 then lab (.secrets e) (.sec i)
      else lab (.chain e i ⟨s.val - 1, by omega⟩) .lo)
  | .leaf e => digestsPayload fun i => lab (.chain e i lastStep) .lo
  | .node l j =>
    if h : l.val = 0 then
      have hj := two_mul_add_one_lt_lifetime (j := j) h
      nodePayload (lab (.leaf ⟨2 * j.val, by omega⟩) .lo) (lab (.leaf ⟨2 * j.val + 1, hj⟩) .lo)
    else
      have hl : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) h
      have hj0 : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hj1 : 2 * j.val + 1 < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      nodePayload
        (lab (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val, hj0⟩) .lo)
        (lab (.node ⟨l.val - 1, hl⟩ ⟨2 * j.val + 1, hj1⟩) .lo)

theorem Ix.payload_length (lab : Ix → Tag → Digest) {i : Ix} {dom : HashDomain}
    (hd : i.domain = some dom) : (i.payload lab).length = honestLength dom := by
  cases i with
  | secrets _ => simp [Ix.domain] at hd
  | chain e c s =>
    simp [Ix.domain] at hd; subst hd
    exact littleEndianBytes18_length _
  | leaf e =>
    simp [Ix.domain] at hd; subst hd
    rw [Ix.payload, digestsPayload_length']; rfl
  | node l j =>
    simp [Ix.domain] at hd; subst hd
    dsimp only [Ix.payload]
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
    dsimp only [Ix.payload]
    congr 1; funext c
    exact h (.chain e c lastStep, .lo) (by simp [Ix.reads])
  | node l j =>
    dsimp only [Ix.payload]
    split_ifs with hl
    · have hj := two_mul_add_one_lt_lifetime (j := j) hl
      congr 1
      · exact h (.leaf ⟨2 * j.val, by omega⟩, .lo) (by simp [Ix.reads, hl])
      · exact h (.leaf ⟨2 * j.val + 1, hj⟩, .lo) (by simp [Ix.reads, hl])
    · have hl' : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) hl
      have hj0 : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl'⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hj1 : 2 * j.val + 1 < 2 ^ (logLifetime - ((⟨l.val - 1, hl'⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      congr 1
      · exact h (.node ⟨l.val - 1, hl'⟩ ⟨2 * j.val, hj0⟩, .lo) (by simp [Ix.reads, hl])
      · exact h (.node ⟨l.val - 1, hl'⟩ ⟨2 * j.val + 1, hj1⟩, .lo) (by simp [Ix.reads, hl])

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
      exact littleEndianBytes_inj 18 h
    · simp only [hs, ↓reduceDIte, List.mem_singleton] at h hp
      subst hp
      exact littleEndianBytes_inj 18 h
  | leaf e =>
    intro p hp
    simp only [Ix.reads, List.mem_ofFn] at hp
    obtain ⟨c, rfl⟩ := hp
    exact congrFun (digestsPayload_inj h) c
  | node l j =>
    intro p hp
    dsimp only [Ix.payload] at h
    dsimp only [Ix.reads] at hp
    split_ifs at h hp
    · obtain ⟨h1, h2⟩ := nodePayload_inj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
    · obtain ⟨h1, h2⟩ := nodePayload_inj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

theorem Ix.width_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) :
    kindWidth p.1.kind p.2 = digestBits := by
  cases i with
  | secrets _ => simp [Ix.reads] at hp
  | chain e c s =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp <;> (simp only [List.mem_singleton] at hp; subst hp; rfl)
  | leaf e =>
    simp only [Ix.reads, List.mem_ofFn] at hp
    obtain ⟨c, rfl⟩ := hp; rfl
  | node l j =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
       rcases hp with rfl | rfl <;> rfl)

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
    simp only [Ix.reads, List.mem_ofFn] at hp
    obtain ⟨c, rfl⟩ := hp
    simp [Ix.rank, lastStep, chainLength, winternitzBits]
  | node l j =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp with hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (simp [Ix.rank]; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (simp [Ix.rank]; omega)

/-! ## Separator parts `sep` -/

/-- Predicate for the 144-bit output parts of a key: every `(.secrets e, .sec i)` and every
`(i, .lo)` for Keccak-256 nodes `i`. -/
def SepPart : Ix × Tag → Prop
  | (.secrets _, .sec _) => True
  | (.chain .., .lo) => True
  | (.leaf _, .lo) => True
  | (.node .., .lo) => True
  | _ => False

instance (p : Ix × Tag) : Decidable (SepPart p) := by
  rcases p with ⟨i, t⟩
  cases i <;> cases t <;> first | exact isTrue trivial | exact isFalse id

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

/-- Cardinality upper bound on `sep`: `≤ 290 * 2 ^ 32`. -/
theorem card_sep_le : sep.card ≤ 290 * 2 ^ 32 := by
  classical
  let T := (LeafIndex × ChainIndex) ⊕ (LeafIndex × ChainIndex × ChainStep) ⊕ LeafIndex ⊕
      ((l : Fin logLifetime) × Fin (2 ^ (logLifetime - (l.val + 1))))
  let g : { p : Ix × Tag // SepPart p } → T := fun ⟨⟨i, t⟩, hp⟩ =>
    match i, t, hp with
    | .secrets e, .sec c, _ => .inl (e, c)
    | .chain e c s, .lo, _ => .inr (.inl (e, c, s))
    | .leaf e, .lo, _ => .inr (.inr (.inl e))
    | .node l j, .lo, _ => .inr (.inr (.inr ⟨l, j⟩))
  let gInv : T → Ix × Tag
    | .inl (e, c) => (.secrets e, .sec c)
    | .inr (.inl (e, c, s)) => (.chain e c s, .lo)
    | .inr (.inr (.inl e)) => (.leaf e, .lo)
    | .inr (.inr (.inr ⟨l, j⟩)) => (.node l j, .lo)
  have hgInv : ∀ a : { p : Ix × Tag // SepPart p }, gInv (g a) = a.1 := by
    rintro ⟨⟨i, t⟩, hp⟩
    cases i <;> cases t <;> first | rfl | exact False.elim hp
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
    _ ≤ 72 * 2 ^ 32 + (216 * 2 ^ 32 + (2 ^ 32 + 2 ^ 32)) := by
        have h1 : lifetime * chainCount = 72 * 2 ^ 32 := by
          change 2 ^ 32 * 72 = 72 * 2 ^ 32; rw [Nat.mul_comm]
        have h2 : lifetime * (chainCount * (chainLength - 1)) = 216 * 2 ^ 32 := by
          change 2 ^ 32 * (72 * 3) = 216 * 2 ^ 32; rw [Nat.mul_comm]
        have h3 : lifetime = 2 ^ 32 := rfl
        have h4 : ∑ l : Fin logLifetime, 2 ^ (logLifetime - (l.val + 1)) ≤ 2 ^ 32 :=
          sum_pow_two_sub_le logLifetime
        omega
    _ = 290 * 2 ^ 32 := by omega

attribute [irreducible] sep

theorem mem_sep_of_mem_reads {i : Ix} {p : Ix × Tag} (hp : p ∈ i.reads) : p ∈ sep := by
  rw [mem_sep]
  cases i with
  | secrets _ => simp [Ix.reads] at hp
  | chain e c s =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp <;> (simp only [List.mem_singleton] at hp; subst hp; trivial)
  | leaf e =>
    simp only [Ix.reads, List.mem_ofFn] at hp
    obtain ⟨c, rfl⟩ := hp; trivial
  | node l j =>
    dsimp only [Ix.reads] at hp
    split_ifs at hp <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
       rcases hp with rfl | rfl <;> trivial)

theorem rootIx_mem_sep : (rootIx, Tag.lo) ∈ sep := mem_sep.mpr trivial

theorem Ix.exists_sep (i : Ix) (hk : i.kind = .keccak) : ∃ p ∈ i.reads, p ∈ sep := by
  cases i with
  | secrets _ => simp [Ix.kind] at hk
  | chain e c s =>
    by_cases hs : s.val = 0
    · have hmem : (Ix.secrets e, Tag.sec c) ∈ (Ix.chain e c s).reads := by simp [Ix.reads, hs]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
    · have hmem : (Ix.chain e c ⟨s.val - 1, by omega⟩, Tag.lo) ∈ (Ix.chain e c s).reads := by
        simp [Ix.reads, hs]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
  | leaf e =>
    have hmem : (Ix.chain e ⟨0, by decide⟩ lastStep, Tag.lo) ∈ (Ix.leaf e).reads := by
      simp [Ix.reads]
    exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
  | node l j =>
    by_cases hl : l.val = 0
    · have hj := two_mul_add_one_lt_lifetime (j := j) hl
      have hmem : (Ix.leaf ⟨2 * j.val, by omega⟩, Tag.lo) ∈ (Ix.node l j).reads := by
        simp [Ix.reads, hl]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩
    · have hl' : l.val - 1 < logLifetime := by omega
      have hj := two_mul_add_one_lt_node (j := j) hl
      have hj' : 2 * j.val < 2 ^ (logLifetime - ((⟨l.val - 1, hl'⟩ : Fin logLifetime).val + 1)) := by
        dsimp; omega
      have hmem : (Ix.node ⟨l.val - 1, hl'⟩ ⟨2 * j.val, hj'⟩, Tag.lo) ∈ (Ix.node l j).reads := by
        simp [Ix.reads, hl]
      exact ⟨_, hmem, mem_sep_of_mem_reads hmem⟩

theorem width_of_mem_sep {p : Ix × Tag} (hp : p ∈ sep) : kindWidth p.1.kind p.2 = digestBits := by
  rw [mem_sep] at hp
  rcases p with ⟨i, t⟩
  cases i <;> cases t <;> first | rfl | exact False.elim hp

end leanXMSS.MultiUser.Core

end
