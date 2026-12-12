module

public import Proof.MultiUser.Reduction.Nodes
public import Proof.MultiUser.Simulator.Build

@[expose] public section

/-!
# The hash structure of `N` leanXMSS users

The hidden table (`Table N`) holds a seed per user and every part of the answer of every node.
A node's answer (`label`) is glued from its parts (`partsEquiv`), and its input (`build`) is made
of table values:

* `keysNode u`: `.inr (keysInput (seed T u))`;
* `ixNode u (.secrets e)`: `.inr (secretsInput (param T u) e (seed T u))`;
* `ixNode u i` (Keccak-256 node): `.inl (thInput (param T u) (hashDomainFields dom) (i.payload (lab T u)))`;
* `randNode u e m`: `.inl (randomizerInput (prf T u) (param T u) m e)`.

When `Good T` holds, `build T` is injective (`injective_build`), and user public keys
`pkOf T u = ⟨lab T u rootIx .lo, param T u⟩` are injective (`injective_pkOf`)!
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.MultiUser.Sim

variable {N : ℕ}

/-! ## Coordinates and values -/

/-- Every tag. -/
def Tag.all : List Tag := [.lo, .hi, .wide, .narrow, .param, .prf, .tail] ++ List.ofFn Tag.sec

theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by
  cases t <;> simp [Tag.all]

/-- The key derivation of a user. -/
abbrev keysNode (u : Fin N) : Node N := (u, .inl ())

/-- A node of the key of a user. -/
abbrev ixNode (u : Fin N) (i : Ix) : Node N := (u, .inr (.inl i))

/-- The randomizer base node of `(u, e, m)`. -/
abbrev randNode (u : Fin N) (e : LeafIndex) (m : Message) : Node N := (u, .inr (.inr (e, m)))

/-- The coordinate of the seed of a user. -/
abbrev seedC (u : Fin N) : Coord N := .inl u

/-- The coordinate of a part of the answer of a node. -/
abbrev partC (b : Node N) (t : Tag) : Coord N := .inr (b, t)

/-- The coordinate of the parameter `P` of a user. -/
abbrev paramC (u : Fin N) : Coord N := partC (keysNode u) .param

/-- The coordinate of the PRF key `SK.prf` of a user. -/
abbrev prfC (u : Fin N) : Coord N := partC (keysNode u) .prf

/-- The coordinate of the Merkle root of a user. -/
abbrev rootC (u : Fin N) : Coord N := partC (ixNode u rootIx) .lo

/-- The seed of a user. -/
def seed (T : Table N) (u : Fin N) : MasterSeed := T (seedC u)

/-- The parameter `P` of a user. -/
def param (T : Table N) (u : Fin N) : PublicParameter := T (paramC u)

/-- The PRF key `SK.prf` of a user. -/
def prf (T : Table N) (u : Fin N) : PrfKey := T (prfC u)

/-- A part of the answer of a node, as a 144-bit digest. -/
def part (T : Table N) (b : Node N) (t : Tag) : Digest := asDigest (T (partC b t))

/-- A part of the answer of a key node of user `u`. -/
def lab (T : Table N) (u : Fin N) (i : Ix) (t : Tag) : Digest := part T (ixNode u i) t

/-- The public key of user `u` in table `T`. -/
def pkOf (T : Table N) (u : Fin N) : PublicKey := ⟨lab T u rootIx .lo, param T u⟩

/-- The answer of a node is its parts. -/
noncomputable def partsEquiv (b : Node N) : (∀ t, BitVec (width b t)) ≃ Rng := kindEquiv b.kind

/-- The answer of a node, glued from its parts. -/
noncomputable def label (T : Table N) (b : Node N) : Rng := partsEquiv b fun t => T (partC b t)

/-- **A table is a seed per user and an answer per node.** -/
noncomputable def tableEquiv : Table N ≃ (Fin N → MasterSeed) × (Node N → Rng) where
  toFun T := (seed T, label T)
  invFun p := fun c => match c with
    | .inl u => p.1 u
    | .inr (b, t) => (partsEquiv b).symm (p.2 b) t
  left_inv T := by
    funext c
    rcases c with u | ⟨b, t⟩
    · rfl
    · exact congrFun ((partsEquiv b).symm_apply_apply fun t => T (partC b t)) t
  right_inv p := by
    refine Prod.ext rfl (funext fun b => ?_)
    exact (partsEquiv b).apply_symm_apply (p.2 b)

/-! ## What the scheme reads of a label -/

theorem truncateHash_label (T : Table N) {b : Node N} (hb : b.kind = .keccak) :
    truncateHash (label T b).1 = part T b .lo :=
  truncateHash_kindEquiv b.kind hb _

theorem randomizerOf_label (T : Table N) {b : Node N} (hb : b.kind = .keccak) :
    randomizerOf (label T b).1 = reverseBytes18 (part T b .lo) := by
  rw [randomizerOf_eq_reverseBytes18, truncateHash_label T hb]

theorem secretOf_label (T : Table N) {b : Node N} (hb : b.kind = .secrets) (i : ChainIndex) :
    secretOf i.val (label T b).2 = part T b (.sec i) :=
  secretOf_kindEquiv b.kind hb _ i

theorem keyParameter_label (T : Table N) (u : Fin N) :
    keyParameter (label T (keysNode u)).2 = param T u :=
  keyParameter_kindEquiv _

theorem keyPrf_label (T : Table N) (u : Fin N) :
    keyPrf (label T (keysNode u)).2 = prf T u :=
  keyPrf_kindEquiv _

theorem part_eq_iff {T T' : Table N} {b : Node N} {t : Tag} (hw : width b t = digestBits) :
    part T b t = part T' b t ↔ T (partC b t) = T' (partC b t) :=
  ⟨fun h => asDigest_injective hw.le h, fun h => by rw [part, part, h]⟩

/-! ## The inputs -/

/-- The input of a node, made of the values of the table. -/
def build (T : Table N) : Node N → D
  | (u, .inl _) => .inr (keysInput (seed T u))
  | (u, .inr (.inl (.secrets e))) => .inr (secretsInput (param T u) e (seed T u))
  | (u, .inr (.inl i)) =>
    match i.domain with
    | some dom => .inl (thInput (param T u) (hashDomainFields dom) (i.payload (lab T u)))
    | none => .inr [] -- unreachable (only `.secrets` has `domain = none`)
  | (u, .inr (.inr (e, m))) => .inl (randomizerInput (prf T u) (param T u) m e)

/-- The coordinates that the input of a node is made of. -/
def insOf : Node N → List (Coord N)
  | (u, .inl _) => [seedC u]
  | (u, .inr (.inl (.secrets _))) => [paramC u, seedC u]
  | (u, .inr (.inl i)) => paramC u :: i.reads.map fun jt => partC (ixNode u jt.1) jt.2
  | (u, .inr (.inr _)) => [paramC u, prfC u]

theorem build_keys (T : Table N) (u : Fin N) :
    build T (keysNode u) = .inr (keysInput (seed T u)) := rfl

theorem build_secrets (T : Table N) (u : Fin N) (e : LeafIndex) :
    build T (ixNode u (.secrets e)) = .inr (secretsInput (param T u) e (seed T u)) := rfl

theorem build_tweak (T : Table N) (u : Fin N) {i : Ix} {dom : HashDomain}
    (hd : i.domain = some dom) :
    build T (ixNode u i) = .inl (thInput (param T u) (hashDomainFields dom) (i.payload (lab T u))) := by
  cases i <;> simp [build, Ix.domain] at hd ⊢ <;> subst hd <;> rfl

theorem build_rand (T : Table N) (u : Fin N) (e : LeafIndex) (m : Message) :
    build T (randNode u e m) = .inl (randomizerInput (prf T u) (param T u) m e) := rfl

theorem insOf_tweak (u : Fin N) {i : Ix} {dom : HashDomain} (hd : i.domain = some dom) :
    insOf (ixNode u i) = paramC u :: i.reads.map fun jt => partC (ixNode u jt.1) jt.2 := by
  cases i <;> simp [insOf, Ix.domain] at hd ⊢

theorem build_congr (T T' : Table N) (b : Node N) (h : ∀ c ∈ insOf b, T c = T' c) :
    build T b = build T' b := by
  rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
  · have hs : seed T u = seed T' u := h _ (by simp [insOf])
    simp only [build, hs]
  · cases i with
    | secrets e =>
      have hP : param T u = param T' u := h _ (by simp [insOf])
      have hs : seed T u = seed T' u := h _ (by simp [insOf])
      simp only [build, hP, hs]
    | chain e c s =>
      have hd : (Ix.chain e c s).domain = some (.chain e c s) := rfl
      rw [build_tweak T u hd, build_tweak T' u hd]
      have hP : param T u = param T' u := h _ (by simp [insOf])
      rw [hP]
      congr 2
      refine Ix.payload_congr fun p hp => ?_
      have hc : partC (ixNode u p.1) p.2 ∈ insOf (ixNode u (.chain e c s)) := by
        rw [insOf_tweak u hd]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [lab, part, h _ hc]
    | leaf e =>
      have hd : (Ix.leaf e).domain = some (.leaf e) := rfl
      rw [build_tweak T u hd, build_tweak T' u hd]
      have hP : param T u = param T' u := h _ (by simp [insOf])
      rw [hP]
      congr 2
      refine Ix.payload_congr fun p hp => ?_
      have hc : partC (ixNode u p.1) p.2 ∈ insOf (ixNode u (.leaf e)) := by
        rw [insOf_tweak u hd]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [lab, part, h _ hc]
    | node l j =>
      have hd : (Ix.node l j).domain = some (.node (l.val + 1) j.val) := rfl
      rw [build_tweak T u hd, build_tweak T' u hd]
      have hP : param T u = param T' u := h _ (by simp [insOf])
      rw [hP]
      congr 2
      refine Ix.payload_congr fun p hp => ?_
      have hc : partC (ixNode u p.1) p.2 ∈ insOf (ixNode u (.node l j)) := by
        rw [insOf_tweak u hd]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [lab, part, h _ hc]
  · have hP : param T u = param T' u := h _ (by simp [insOf])
    have hf : prf T u = prf T' u := h _ (by simp [insOf])
    simp only [build, hP, hf]

theorem build_inj (T T' : Table N) (b : Node N) (h : build T b = build T' b) :
    ∀ c ∈ insOf b, T c = T' c := by
  rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
  · intro c hc
    simp only [insOf, List.mem_singleton] at hc; subst hc
    exact keysInput_inj (Sum.inr.inj h)
  · cases hdom : i.domain with
    | none =>
      cases i with
      | secrets e =>
        obtain ⟨hP, -, hs⟩ := secretsInput_inj (Sum.inr.inj h)
        intro c hc
        simp only [insOf, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> assumption
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    | some dom =>
      rw [build_tweak T u hdom, build_tweak T' u hdom] at h
      obtain ⟨hP, -, hpay⟩ := thInput_inj (Sum.inl.inj h)
      intro c hc
      rw [insOf_tweak u hdom] at hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨p, hp, rfl⟩
      · exact hP
      · exact asDigest_injective (Ix.width_reads hp).le (Ix.payload_inj hpay p hp)
  · obtain ⟨hf, hP, -, -⟩ := randomizerInput_inj (Sum.inl.inj h)
    intro c hc
    simp only [insOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption

/-! ## The targets -/

/-- A digest as a part of some width. -/
def ofDigest {w : ℕ} (d : Digest) : BitVec w := BitVec.ofNat w d.toNat

theorem asDigest_eq_iff {w : ℕ} (hw : w = digestBits) (x : BitVec w) (d : Digest) :
    asDigest x = d ↔ x = ofDigest d := by
  subst hw
  rw [asDigest_self]
  unfold ofDigest
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What a fresh answer `y` to an input `x` claims about a node of a user: if `x` is a tweakable
hash input with an honest-length payload at a valid domain that aims at `(i, t)`, then the user's
parameter is `P` and part `t` of `ixNode u i` is `truncateHash y.1`. -/
noncomputable def target : Node N → D → Rng → Option (List (Claim (Coord N) Val))
  | (u, .inr (.inl i)), .inl x, y =>
    open scoped Classical in
    if h : ∃ w : PublicParameter × HashDomain × HashInput × Tag,
        hashDomainInRange w.2.1 ∧ w.2.2.1.length = honestLength w.2.1 ∧
          x = thInput w.1 (hashDomainFields w.2.1) w.2.2.1 ∧ aim w.2.1 = some (i, w.2.2.2) then
      some [⟨paramC u, h.choose.1⟩,
            ⟨partC (ixNode u i) h.choose.2.2.2, ofDigest (truncateHash y.1)⟩]
    else none
  | _, _, _ => none

theorem target_eq_some {u : Fin N} {i : Ix} {x : HashInput} {y : Rng}
    {cl : List (Claim (Coord N) Val)} (h : target (ixNode u i) (.inl x) y = some cl) :
    ∃ (P : PublicParameter) (dom : HashDomain) (payload : HashInput) (t : Tag),
      hashDomainInRange dom ∧ payload.length = honestLength dom ∧
        x = thInput P (hashDomainFields dom) payload ∧ aim dom = some (i, t) ∧
        cl = [⟨paramC u, P⟩, ⟨partC (ixNode u i) t, ofDigest (truncateHash y.1)⟩] := by
  simp only [target, ixNode] at h
  split at h
  · rename_i hex
    obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
    exact ⟨_, _, _, _, h1, h2, h3, h4, (Option.some.inj h).symm⟩
  · simp at h

theorem target_eq_none {b : Node N} {x : D} {y : Rng}
    (h : ∀ u i x', b ≠ ixNode u i ∨ x ≠ .inl x') : target b x y = none := by
  rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
  · rfl
  · rcases x with x | x
    · exact absurd rfl ((h u i x).resolve_left fun hne => hne rfl)
    · rfl
  · rfl

/-! ## The hash structure (`Builder`) -/

variable (N) in
/-- **The hash structure of `N` leanXMSS users.** -/
noncomputable def builder : Builder (Coord N) (Val (N := N)) (Node N) D Rng where
  ins := fun _ => insOf
  build := build
  ins_congr := fun _ _ _ _ => rfl
  build_congr := build_congr
  build_inj := build_inj
  outs b := Tag.all.map (partC b)
  label := label
  label_congr := fun T T' b h => by
    have hparts : (fun t => T (partC b t)) = fun t => T' (partC b t) :=
      funext fun t => h _ (List.mem_map.mpr ⟨t, Tag.mem_all t, rfl⟩)
    simp only [label, hparts]
  target := target

/-! ## `Good`: different nodes hash different inputs, and public keys are distinct -/

/-- The users have distinct seeds, and two users with the same parameter `P` differ in `SK.prf`
and in every part of `sep` (which includes the Merkle root `rootIx.lo`). -/
def Good (T : Table N) : Prop :=
  Function.Injective (seed T) ∧ ∀ u v : Fin N, u ≠ v → param T u = param T v →
    prf T u ≠ prf T v ∧ ∀ c ∈ sep, lab T u c.1 c.2 ≠ lab T v c.1 c.2

noncomputable instance (T : Table N) : Decidable (Good T) :=
  inferInstanceAs (Decidable (Function.Injective (seed T) ∧ ∀ u v : Fin N, u ≠ v →
    param T u = param T v → prf T u ≠ prf T v ∧ ∀ c ∈ sep, lab T u c.1 c.2 ≠ lab T v c.1 c.2))

/-- **Different users have different public keys under a good table.** -/
theorem injective_pkOf {T : Table N} (hT : Good T) : Function.Injective (pkOf T) := by
  intro u v h
  by_contra huv
  have hP : param T u = param T v := congrArg PublicKey.parameter h
  have hR : lab T u rootIx .lo = lab T v rootIx .lo := congrArg PublicKey.root h
  exact (hT.2 u v huv hP).2 (rootIx, .lo) rootIx_mem_sep hR

/-- **Different nodes hash different inputs under a good table.** -/
theorem injective_build {T : Table N} (hT : Good T) : Function.Injective (build T) := by
  rintro ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩ ⟨u', ⟨⟩ | i' | ⟨e', m'⟩⟩ h
  · rw [hT.1 (keysInput_inj (Sum.inr.inj h))]
  · cases i' with
    | secrets e' => exact absurd (Sum.inr.inj h) (keysInput_ne_secretsInput _ _ _ _)
    | chain _ _ _ | leaf _ | node _ _ => simp [build, Ix.domain] at h
  · simp [build] at h
  · cases i with
    | secrets e => exact absurd (Sum.inr.inj h).symm (keysInput_ne_secretsInput _ _ _ _)
    | chain _ _ _ | leaf _ | node _ _ => simp [build, Ix.domain] at h
  · cases hdom : i.domain <;> cases hdom' : i'.domain
    · cases i with
      | secrets e =>
        cases i' with
        | secrets e' =>
          obtain ⟨-, rfl, hseed⟩ := secretsInput_inj (Sum.inr.inj h)
          rw [hT.1 hseed]
        | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom'
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    · cases i with
      | secrets e =>
        rw [build_secrets, build_tweak T u' hdom'] at h; simp at h
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    · cases i' with
      | secrets e' =>
        rw [build_tweak T u hdom, build_secrets] at h; simp at h
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom'
    · rename_i dom dom'
      rw [build_tweak T u hdom, build_tweak T u' hdom'] at h
      obtain ⟨hP, hf, hpay⟩ := thInput_inj (Sum.inl.inj h)
      obtain rfl : i = i' := Ix.eq_of_fields hdom hdom' hf
      by_cases hu : u = u'
      · rw [hu]
      · exfalso
        obtain ⟨p, hp, hsep⟩ := Ix.exists_sep i (Ix.kind_of_domain hdom)
        exact (hT.2 u u' hu hP).2 p hsep (Ix.payload_inj hpay p hp)
  · cases hdom : i.domain with
    | none =>
      cases i with
      | secrets e => simp [build] at h
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    | some dom =>
      rw [build_tweak T u hdom, build_rand] at h
      exact absurd (Sum.inl.inj h).symm
        (randomizer_ne_tweakable_honest _ _ _ _ _ _ _ (Ix.payload_length _ hdom))
  · simp [build] at h
  · cases hdom' : i'.domain with
    | none =>
      cases i' with
      | secrets e' => simp [build] at h
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom'
    | some dom' =>
      rw [build_rand, build_tweak T u' hdom'] at h
      exact absurd (Sum.inl.inj h)
        (randomizer_ne_tweakable_honest _ _ _ _ _ _ _ (Ix.payload_length _ hdom'))
  · obtain ⟨hf, hP, rfl, rfl⟩ := randomizerInput_inj (Sum.inl.inj h)
    by_cases hu : u = u'
    · rw [hu]
    · exact absurd hf (hT.2 u u' hu hP).1

/-- A digest input is the input of no node. -/
theorem build_ne_digestInput (T : Table N) (b : Node N) (r : Randomizer) (P : PublicParameter)
    (root : Digest) (m : Message) (e : LeafIndex) :
    build T b ≠ .inl (digestInput r P root m e) := by
  rcases b with ⟨u, ⟨⟩ | i | ⟨e', m'⟩⟩
  · simp [build]
  · cases hdom : i.domain with
    | none =>
      cases i with
      | secrets _ => simp [build]
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    | some dom =>
      rw [build_tweak T u hdom]
      intro h
      exact digest_ne_tweakable_honest _ _ _ _ _ _ _ _ (Ix.payload_length _ hdom) (Sum.inl.inj h).symm
  · intro h
    exact randomizer_ne_digest _ _ _ _ _ _ _ _ _ (Sum.inl.inj h)

/-! ## Ranks -/

/-- The rank of a node: key derivation is 0, `secrets` and `randNode` are 1, key nodes are `i.rank + 1`. -/
def nodeRank : Node N → ℕ
  | (_, .inl _) => 0
  | (_, .inr (.inl i)) => i.rank + 1
  | (_, .inr (.inr _)) => 1

/-- **An input is made of parts of the answers of nodes of smaller rank.** -/
theorem nodeRank_ins {b b' : Node N} {t : Tag} (h : partC b' t ∈ insOf b) :
    nodeRank b' < nodeRank b := by
  rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
  · simp [insOf, partC, seedC] at h
  · cases hdom : i.domain with
    | none =>
      cases i with
      | secrets _ =>
        simp only [insOf, paramC, partC, seedC, keysNode, List.mem_cons, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, List.not_mem_nil, or_false] at h
        obtain ⟨rfl, -⟩ := h
        simp [nodeRank]
      | chain _ _ _ | leaf _ | node _ _ => simp [Ix.domain] at hdom
    | some dom =>
      rw [insOf_tweak u hdom] at h
      simp only [paramC, partC, keysNode, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
        List.mem_map] at h
      rcases h with ⟨rfl, -⟩ | ⟨p, hp, hEq⟩
      · simp [nodeRank]
      · obtain ⟨rfl, rfl⟩ := hEq
        have := Ix.rank_reads hp
        simp only [nodeRank]; omega
  · simp only [insOf, paramC, prfC, partC, keysNode, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [nodeRank]

end leanXMSS.MultiUser.Core

end
