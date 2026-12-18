module

public import Proof.MultiUser.Reduction.Bridge
public import Proof.MultiUser.Reduction.Distinct
public import Proof.MultiUser.Simulator.Bound

@[expose] public section

/-!
# The table game and equivalence with `seededGame` under a good table

Under any function `H` that agrees with table `T` on user `u`'s nodes (`KeyLabelled T u H`),
every honest value of user `u`'s key (`otsSecretH`, `chainValueH`, `leafH`, `nodeH`, `pathH`,
`publicKeyOf`, `secretKeyOf`) equals the corresponding table coordinate.

`tableGame qH A` reveals the `N` public keys (`revealPublicKey`), returns `none` if two users
share a public key, and otherwise runs `play qH A pk` answering `KeySpec N` by revealing the exact
table coordinates needed (`revealBase`, `revealTail`). Under a good table `Good T`, running
`tableGame` under `refImpl (builder N).graph T` equals running `seededGame` from `seed T` under
`labelledImpl T` (`simulateQ_tableGame`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation
  leanXMSS.MultiUser leanXMSS.MultiUser.Sim leanXMSS.MultiUser.Hidden RandomOracleModel

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime

variable {N : ℕ}

/-! ## Table parts for chain values and authentication paths -/

/-- `(Node, Tag)` holding `chainValueH` at position `pos : Fin chainLength`. -/
def chainValPart (u : Fin N) (e : LeafIndex) (i : ChainIndex) (pos : Fin chainLength) :
    Node N × Tag :=
  if h : pos.val = 0 then (ixNode u (.secrets e), .sec i)
  else (ixNode u (.chain e i ⟨pos.val - 1, by have := pos.isLt; omega⟩), .lo)

/-- Table coordinate holding `chainValueH` at position `pos : Fin chainLength`. -/
abbrev chainValCoord (u : Fin N) (e : LeafIndex) (i : ChainIndex) (pos : Fin chainLength) :
    Coord N :=
  partC (chainValPart u e i pos).1 (chainValPart u e i pos).2

/-- Sibling index at level `l` of leaf `e` fits in `2 ^ (logLifetime - l)`. -/
theorem sibling_lt (e : LeafIndex) (l : Fin logLifetime) :
    Nat.xor (e.val / 2 ^ l.val) 1 < 2 ^ (logLifetime - l.val) := by
  have he : e.val < 2 ^ logLifetime := by
    have hlt := e.isLt; unfold lifetime at hlt; exact hlt
  have hdiv : e.val / 2 ^ l.val < 2 ^ (logLifetime - l.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel l.isLt.le]
    exact he
  have hpos : 0 < logLifetime - l.val := by have := l.isLt; omega
  have hpow : 2 ^ (logLifetime - l.val) = 2 * 2 ^ (logLifetime - l.val - 1) := by
    rw [← pow_succ', show logLifetime - l.val - 1 + 1 = logLifetime - l.val by omega]
  have hxor : ∀ k : ℕ, Nat.xor k 1 = if k % 2 = 0 then k + 1 else k - 1 := by
    intro k
    have hdm := Nat.div_add_mod k 2
    by_cases heven : k % 2 = 0
    · rw [ite_eq_left heven]
      have hk : k = 2 * (k / 2) := by omega
      rw [hk]
      apply Nat.eq_of_testBit_eq; intro n
      change ((2 * (k / 2)) ^^^ 1).testBit n = (2 * (k / 2) + 1).testBit n
      rw [Nat.testBit_xor]
      cases n with
      | zero => simp [Nat.testBit_zero]
      | succ n =>
        simp [Nat.testBit_succ, show (2 * (k / 2) + 1) / 2 = k / 2 by omega,
          show (2 * (k / 2)) / 2 = k / 2 by omega]
    · rw [ite_eq_right heven]
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk]
      apply Nat.eq_of_testBit_eq; intro n
      change ((2 * (k / 2) + 1) ^^^ 1).testBit n = (2 * (k / 2) + 1 - 1).testBit n
      rw [Nat.testBit_xor]
      cases n with
      | zero => simp [Nat.testBit_zero]
      | succ n =>
        simp [Nat.testBit_succ, show (2 * (k / 2) + 1) / 2 = k / 2 by omega,
          show (2 * (k / 2)) / 2 = k / 2 by omega]
  rw [hxor]
  rw [hpow] at hdiv ⊢
  generalize e.val / 2 ^ l.val = k at hdiv ⊢
  by_cases he : k % 2 = 0 <;> simp [he] <;> omega

/-- `(Node, Tag)` holding the level-`l` sibling on the authentication path of leaf `e`. -/
def pathPart (u : Fin N) (e : LeafIndex) (l : Fin logLifetime) : Node N × Tag :=
  let sib := Nat.xor (e.val / 2 ^ l.val) 1
  if h : l.val = 0 then
    have hsib : sib < lifetime := by
      have := sibling_lt e l
      have heq : logLifetime - l.val = logLifetime := by omega
      rw [heq] at this
      unfold lifetime; exact this
    (ixNode u (.leaf ⟨sib, hsib⟩), (Ix.leaf ⟨sib, hsib⟩).tag)
  else
    have hl : l.val - 1 < logLifetime := by have := l.isLt; omega
    have hsib : sib < 2 ^ (logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1)) := by
      have := sibling_lt e l
      have heq : logLifetime - ((⟨l.val - 1, hl⟩ : Fin logLifetime).val + 1) =
          logLifetime - l.val := by dsimp; omega
      rwa [heq]
    (ixNode u (.node ⟨l.val - 1, hl⟩ ⟨sib, hsib⟩), (Ix.node ⟨l.val - 1, hl⟩ ⟨sib, hsib⟩).tag)

/-- Table coordinate holding the level-`l` sibling on the authentication path of leaf `e`. -/
abbrev pathCoord (u : Fin N) (e : LeafIndex) (l : Fin logLifetime) : Coord N :=
  partC (pathPart u e l).1 (pathPart u e l).2

/-- The secret key of user `u` in table `T`. -/
def tableSecretKey (T : Table N) (u : Fin N) : SecretKey :=
  ⟨seed T u, param T u, prf T u, lab T u rootIx .lo⟩

theorem pkOfSecret_tableSecretKey (T : Table N) (u : Fin N) :
    pkOfSecret (tableSecretKey T u) = pkOf T u := rfl

/-! ## Programs in the simulator's key-reveal world -/

abbrev SimSpec (N : ℕ) := UWorld + Access (Coord N) (Val (N := N))
abbrev KeyProg (N : ℕ) (α : Type) := OracleComp (SimSpec N) α

def revealCoord (c : Coord N) : KeyProg N (Val c) :=
  liftM ((SimSpec N).query (.inr (.inl c)))

def revealPart (b : Node N) (t : Tag) : KeyProg N Digest :=
  asDigest <$> revealCoord (partC b t)

def revealPublicKey (u : Fin N) : KeyProg N PublicKey := do
  let root ← revealPart (ixNode u rootIx) .lo
  let P ← revealCoord (paramC u)
  return ⟨root, P⟩

def revealBase (u : Fin N) (e : LeafIndex) (m : Message) : KeyProg N Randomizer :=
  reverseBytes20 <$> revealPart (randNode u e m) .lo

def revealTail (u : Fin N) (e : LeafIndex) (w : Encoding) : KeyProg N SigTail := do
  let vals ← sequenceFin fun i : ChainIndex =>
    revealPart (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2
  let path ← sequenceFin fun l : Fin logLifetime =>
    revealPart (pathPart u e l).1 (pathPart u e l).2
  return (vals, path)

def keysImpl : QueryImpl (GameSpec N) (KeyProg N)
  | .inl t => liftM ((SimSpec N).query (.inl t))
  | .inr (.inl (u, e, m)) => revealBase u e m
  | .inr (.inr (u, e, w)) => revealTail u e w

theorem simulateQ_revealCoord {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl (SimSpec N) m) (c : Coord N) :
    simulateQ I (revealCoord c) = I (.inr (.inl c)) :=
  simulateQ_spec_query I (.inr (.inl c))

theorem simulateQ_revealPart {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl (SimSpec N) m) {T : Table N}
    (hI : ∀ c, I (.inr (.inl c)) = pure (T c)) (b : Node N) (t : Tag) :
    simulateQ I (revealPart b t) = pure (part T b t) := by
  have h1 := simulateQ_map I (revealCoord (partC b t)) (fun x : Val (partC b t) => asDigest x)
  rw [simulateQ_revealCoord, hI, map_pure] at h1
  exact h1

theorem simulateQ_revealPublicKey {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl (SimSpec N) m) {T : Table N}
    (hI : ∀ c, I (.inr (.inl c)) = pure (T c)) (u : Fin N) :
    simulateQ I (revealPublicKey u) = pure (pkOf T u) := by
  unfold revealPublicKey
  rw [simulateQ_bind, simulateQ_revealPart I hI, pure_bind, simulateQ_bind,
    simulateQ_revealCoord, hI, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_revealBase {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl (SimSpec N) m) {T : Table N}
    (hI : ∀ c, I (.inr (.inl c)) = pure (T c)) (u : Fin N) (e : LeafIndex) (msg : Message) :
    simulateQ I (revealBase u e msg) = pure (reverseBytes20 (part T (randNode u e msg) .lo)) := by
  unfold revealBase
  rw [simulateQ_map, simulateQ_revealPart I hI, map_pure]

theorem simulateQ_revealTail {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl (SimSpec N) m) {T : Table N}
    (hI : ∀ c, I (.inr (.inl c)) = pure (T c)) (u : Fin N) (e : LeafIndex) (w : Encoding) :
    simulateQ I (revealTail u e w) =
      pure (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2,
            fun l => part T (pathPart u e l).1 (pathPart u e l).2) := by
  have hseq : ∀ {n : ℕ} (f : Fin n → KeyProg N Digest) (g : Fin n → Digest),
      (∀ i, simulateQ I (f i) = pure (g i)) →
      simulateQ I (sequenceFin f) = pure g := by
    intro n f g hfg
    induction n with
    | zero =>
      rw [sequenceFin.eq_1, simulateQ_pure]
      exact congrArg pure (funext fun i => i.elim0)
    | succ n ih =>
      rw [sequenceFin.eq_2, simulateQ_bind, hfg 0, pure_bind, simulateQ_bind,
        ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hfg j.succ), pure_bind,
        simulateQ_pure]
      refine congrArg pure (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
  unfold revealTail
  rw [simulateQ_bind, hseq _ (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2)
        (fun i => simulateQ_revealPart I hI _ _), pure_bind,
      simulateQ_bind, hseq _ (fun l => part T (pathPart u e l).1 (pathPart u e l).2)
        (fun l => simulateQ_revealPart I hI _ _), pure_bind, simulateQ_pure]

/-! ## `KeyLabelled`: honest values of a key match the table -/

/-- `H` agrees with table `T` on all nodes of user `u`. -/
def KeyLabelled (T : Table N) (u : Fin N) (H : HashFun) : Prop :=
  ∀ b : Node N, b.1 = u → H (build T b) = label T b

theorem paramOf_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    paramOf H (seed T u) = param T u := by
  unfold paramOf
  rw [keyParameter_xofPrefix_keys, ← build_keys T u, h (keysNode u) rfl]
  exact keyParameter_label T u

theorem prfOf_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    prfOf H (seed T u) = prf T u := by
  unfold prfOf
  rw [keyPrf_xofPrefix_keys, ← build_keys T u, h (keysNode u) rfl]
  exact keyPrf_label T u

theorem otsSecretH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    (e : LeafIndex) (i : ChainIndex) :
    otsSecretH H (param T u) (seed T u) e i = lab T u (.secrets e) (.sec i) := by
  unfold otsSecretH otsSecretsWithHash
  rw [evalH_bind, evalH_xofWithHash, evalH_pure, xofPrefix_chains, ← build_secrets T u e,
    h (ixNode u (.secrets e)) rfl]
  exact secretOf_label T (b := ixNode u (.secrets e)) rfl i

theorem chainValueH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    (e : LeafIndex) (i : ChainIndex) :
    ∀ pos : Fin chainLength,
      chainValueH H (param T u) (seed T u) e i pos.val =
        part T (chainValPart u e i pos).1 (chainValPart u e i pos).2 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    unfold chainValueH chainWalkWithHash
    rw [evalH_walkChain]
    dsimp only
    rw [otsSecretH_table h e i]
    simp [chainValPart, lab]
  | succ k ih =>
    have hlt : k < chainLength - 1 := by omega
    have hprev := ih (by omega)
    rw [chainValueH_succ H (param T u) (seed T u) e i ⟨k, hlt⟩, hprev]
    have hpay : littleEndianBytes 20
        (part T (chainValPart u e i ⟨k, by omega⟩).1 (chainValPart u e i ⟨k, by omega⟩).2) =
        (Ix.chain e i ⟨k, hlt⟩).payload (lab T u) := by
      dsimp only [Ix.payload, chainValPart]
      by_cases hk0 : k = 0 <;> simp [hk0, lab]
    rw [hpay]
    have hb := build_tweak T u (i := .chain e i ⟨k, hlt⟩) (dom := .chain e i ⟨k, hlt⟩) rfl
    rw [← hb, h (ixNode u (.chain e i ⟨k, hlt⟩)) rfl,
      truncateHash_label T (b := ixNode u (.chain e i ⟨k, hlt⟩)) rfl]
    simp [chainValPart]

theorem leafH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    (e : LeafIndex) (hs : (Ix.leaf e).isSurrogate = false) :
    leafH H (param T u) (seed T u) e = lab T u (.leaf e) .lo := by
  unfold leafH leafHashWithHash
  rw [evalH_tweakableHashWithHash]
  have hpay : digestsPayload (fun i => chainValueH H (param T u) (seed T u) e i (chainLength - 1)) =
      (Ix.leaf e).payload (lab T u) := by
    simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext i
    have h1 := chainValueH_table h e i ⟨chainLength - 1, by decide⟩
    rw [h1]
    simp [chainValPart, lastStep, chainLength, winternitzBits, lab]
  rw [hpay]
  have hd : (Ix.leaf e).domain = some (.leaf e) := by rw [Ix.domain_of_not hs]; rfl
  have hb := build_tweak T u hd
  rw [← hb, h (ixNode u (.leaf e)) rfl]
  exact truncateHash_label T (b := ixNode u (.leaf e)) (Ix.kind_of_domain hd)

/-- The key node at position `(l, j)` of the tree: leaf `j` at level `0`, `node (l - 1) j` above. -/
def posIx (l : ℕ) (hl : l ≤ logLifetime) (j : ℕ) (hj : j < 2 ^ (logLifetime - l)) : Ix :=
  if h0 : l = 0 then
    have hj' : j < lifetime := by
      have heq : logLifetime - l = logLifetime := by omega
      rw [heq] at hj; unfold lifetime; exact hj
    .leaf ⟨j, hj'⟩
  else
    have hl' : l - 1 < logLifetime := by omega
    have hj' : j < 2 ^ (logLifetime - ((⟨l - 1, hl'⟩ : Fin logLifetime).val + 1)) := by
      dsimp; rwa [show l - 1 + 1 = l by omega]
    .node ⟨l - 1, hl'⟩ ⟨j, hj'⟩

theorem posIx_isSurrogate (l : ℕ) (hl : l ≤ logLifetime) (j : ℕ) (hj : j < 2 ^ (logLifetime - l)) :
    (posIx l hl j hj).isSurrogate = true ↔ keptHeight ≤ l ∧ j = 1 := by
  unfold posIx
  split_ifs with h0
  · subst h0
    rw [Ix.isSurrogate_leaf_iff]
    simp only
    omega
  · rw [Ix.isSurrogate_node_iff]
    simp only
    omega

theorem posIx_level (l : ℕ) (hl : l ≤ logLifetime) (hj : 1 < 2 ^ (logLifetime - l)) :
    (posIx l hl 1 hj).level = l := by
  unfold posIx
  split_ifs with h0
  · subst h0; simp [Ix.level, Ix.oneLevel]
  · simp [Ix.level, Ix.oneLevel]; omega

/-- The surrogate of level `z ≥ b` is the first 20 bytes of the answer of its node. -/
theorem surrogateH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    (z : ℕ) (hz : z ≤ logLifetime) (h1 : 1 < 2 ^ (logLifetime - z)) (hb : keptHeight ≤ z) :
    surrogateH H (param T u) (seed T u) z = lab T u (posIx z hz 1 h1) (posIx z hz 1 h1).tag := by
  have hs : (posIx z hz 1 h1).isSurrogate = true := (posIx_isSurrogate z hz 1 h1).mpr ⟨hb, rfl⟩
  rw [surrogateH_eq, Ix.tag_of_surrogate hs, secretOf_xofPrefix_surrogate]
  have hbuild := build_surrogate T u hs
  rw [posIx_level z hz h1] at hbuild
  rw [← hbuild, h (ixNode u (posIx z hz 1 h1)) rfl]
  exact secretOf_label T (b := ixNode u (posIx z hz 1 h1)) (Ix.kind_of_surrogate hs) ⟨0, by unfold chainCount; decide⟩

theorem nodeH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    ∀ l (hl : l ≤ logLifetime) j (hj : j < 2 ^ (logLifetime - l)),
      nodeH H (param T u) (seed T u) l j = lab T u (posIx l hl j hj) (posIx l hl j hj).tag
  | l, hl, j, hj => by
    by_cases hsur : keptHeight ≤ l ∧ j = 1
    · obtain ⟨hb, rfl⟩ := hsur
      rw [nodeH_surrogate _ _ _ _ hb, surrogateH_table h l hl hj hb]
    have hns : (posIx l hl j hj).isSurrogate = false := by
      cases hx : (posIx l hl j hj).isSurrogate
      · rfl
      · exact absurd ((posIx_isSurrogate l hl j hj).mp hx) hsur
    rw [Ix.tag_of_not hns]
    cases l with
    | zero =>
      have hj' : j < lifetime := by
        have : logLifetime - 0 = logLifetime := Nat.sub_zero _
        rw [this] at hj; unfold lifetime; exact hj
      have hleaf : posIx 0 hl j hj = .leaf ⟨j, hj'⟩ := by simp [posIx]
      rw [hleaf] at hns ⊢
      rw [nodeH_zero H (param T u) (seed T u) ⟨j, hj'⟩ (by simpa using hsur), leafH_table h _ hns]
    | succ l =>
      have hl_lt : l < logLifetime := by omega
      have hns' : ¬(keptHeight ≤ l + 1 ∧ j = 1) := hsur
      rw [nodeH_succ _ _ _ _ _ hns']
      have hpow : 2 ^ (logLifetime - l) = 2 ^ (logLifetime - (l + 1)) * 2 := by
        rw [← pow_succ, show logLifetime - (l + 1) + 1 = logLifetime - l by omega]
      have h2j : 2 * j < 2 ^ (logLifetime - l) := by rw [hpow]; omega
      have h2j1 : 2 * j + 1 < 2 ^ (logLifetime - l) := by rw [hpow]; omega
      rw [nodeH_table h l (by omega) (2 * j) h2j, nodeH_table h l (by omega) (2 * j + 1) h2j1]
      set l' : Fin logLifetime := ⟨l, hl_lt⟩
      set j' : Fin (2 ^ (logLifetime - (l'.val + 1))) := ⟨j, hj⟩
      have hnode : posIx (l + 1) hl j hj = .node l' j' := by simp [posIx, l', j']
      rw [hnode] at hns ⊢
      have hd : (Ix.node l' j').domain = some (.node (l + 1) j) := by
        rw [Ix.domain_of_not hns]; rfl
      have hb := build_tweak T u hd
      have hlab := h (ixNode u (.node l' j')) rfl
      have htr := truncateHash_label T (b := ixNode u (.node l' j')) (Ix.kind_of_domain hd)
      have hleft : (posIx l (by omega) (2 * j) h2j).tag = .lo := by
        refine Ix.tag_of_not ?_
        cases hx : (posIx l (by omega) (2 * j) h2j).isSurrogate
        · rfl
        · have := (posIx_isSurrogate l _ (2 * j) h2j).mp hx; omega
      have hpay : nodePayload (lab T u (posIx l (by omega) (2 * j) h2j)
            (posIx l (by omega) (2 * j) h2j).tag)
          (lab T u (posIx l (by omega) (2 * j + 1) h2j1) (posIx l (by omega) (2 * j + 1) h2j1).tag) =
          (Ix.node l' j').payload (lab T u) := by
        simp only [Ix.payload, hns, Bool.false_eq_true, ↓reduceIte, hleft]
        by_cases h0 : l = 0
        · subst h0; simp [posIx, l', j']
        · simp [posIx, h0, l', j']
      rw [hpay, ← hb, hlab, htr]
      rfl
  termination_by l => l
  decreasing_by all_goals omega

theorem pathH_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    (e : LeafIndex) (l : Fin logLifetime) :
    pathH H (param T u) (seed T u) e l = part T (pathPart u e l).1 (pathPart u e l).2 := by
  unfold pathH treePathWithHash
  rw [evalH_sequenceFin]
  change nodeH H (param T u) (seed T u) l.val (Nat.xor (e.val / 2 ^ l.val) 1) = _
  rw [nodeH_table h l.val l.isLt.le _ (sibling_lt e l)]
  dsimp only [pathPart, posIx]
  by_cases h0 : l.val = 0 <;> simp [h0, lab]

theorem posIx_root : posIx logLifetime le_rfl 0 (by simp) = rootIx := by
  have hne : logLifetime ≠ 0 := by unfold logLifetime; decide
  simp only [posIx, dite_eq_right hne, rootIx]

theorem nodeH_root {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    nodeH H (param T u) (seed T u) logLifetime 0 = lab T u rootIx .lo := by
  rw [nodeH_table h logLifetime le_rfl 0 (by simp), posIx_root, Ix.tag_rootIx]

theorem publicKeyOf_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    publicKeyOf H (seed T u) = pkOf T u := by
  unfold publicKeyOf pkOf
  rw [paramOf_table h, nodeH_root h]

theorem secretKeyOf_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H) :
    secretKeyOf H (seed T u) = tableSecretKey T u := by
  unfold secretKeyOf tableSecretKey
  rw [paramOf_table h, prfOf_table h, nodeH_root h]

theorem honestInput_table {T : Table N} {u : Fin N} {H : HashFun} (h : KeyLabelled T u H)
    {dom : HashDomain} {honest : HashSig.HashInput}
    (hh : HonestInput H (param T u) (seed T u) dom honest) :
    ∃ i : Ix, i.domain = some dom ∧ honest = i.payload (lab T u) ∧ aim dom = some (i, .lo) := by
  cases hh with
  | chain e c s =>
    refine ⟨.chain e c s, rfl, ?_, rfl⟩
    rw [chainValueH_table h e c ⟨s.val, by have := s.isLt; omega⟩]
    dsimp only [Ix.payload, chainValPart]
    by_cases hs : s.val = 0 <;> simp [hs, lab]
  | leaf e he =>
    have hs : (Ix.leaf e).isSurrogate = false := by
      cases hx : (Ix.leaf e).isSurrogate
      · rfl
      · exact absurd ((Ix.isSurrogate_leaf_iff e).mp hx).symm (by tauto)
    have hd : (Ix.leaf e).domain = some (.leaf e) := by rw [Ix.domain_of_not hs]; rfl
    refine ⟨.leaf e, hd, ?_, aim_of_domain hd⟩
    simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext c
    rw [chainValueH_table h e c ⟨chainLength - 1, by decide⟩]
    simp [chainValPart, lastStep, chainLength, winternitzBits, lab]
  | node l j hj =>
    have hs : (Ix.node l j).isSurrogate = false := by
      cases hx : (Ix.node l j).isSurrogate
      · rfl
      · exact absurd ((Ix.isSurrogate_node_iff l j).mp hx).symm (by tauto)
    have hd : (Ix.node l j).domain = some (.node (l.val + 1) j.val) := by
      rw [Ix.domain_of_not hs]; rfl
    refine ⟨.node l j, hd, ?_, aim_of_domain hd⟩
    have hl_lt : l.val < logLifetime := l.isLt
    have hpow : 2 ^ (logLifetime - l.val) = 2 ^ (logLifetime - (l.val + 1)) * 2 := by
      rw [← pow_succ, show logLifetime - (l.val + 1) + 1 = logLifetime - l.val by omega]
    have h2j : 2 * j.val < 2 ^ (logLifetime - l.val) := by rw [hpow]; have := j.isLt; omega
    have h2j1 : 2 * j.val + 1 < 2 ^ (logLifetime - l.val) := by rw [hpow]; have := j.isLt; omega
    rw [nodeH_table h l.val hl_lt.le (2 * j.val) h2j,
        nodeH_table h l.val hl_lt.le (2 * j.val + 1) h2j1]
    have hleft : (posIx l.val hl_lt.le (2 * j.val) h2j).tag = .lo := by
      refine Ix.tag_of_not ?_
      cases hx : (posIx l.val hl_lt.le (2 * j.val) h2j).isSurrogate
      · rfl
      · have := (posIx_isSurrogate _ _ _ h2j).mp hx; omega
    simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte, hleft]
    by_cases h0 : l.val = 0
    · simp [posIx, h0]
    · simp [posIx, h0]

/-! ## Evaluating pure table-node algorithms under any oracle agreeing on `build T` -/

theorem logH_query_single (H : HashFun) (q : SchemeHashSpec.Domain) :
    logH H (liftM (SchemeHashSpec.query q)) = [callInput q] := by
  show logH H (liftM (SchemeHashSpec.query q) >>= pure) = _
  rw [logH_query_bind, logH_pure]

theorem evalH_query_single (H : HashFun) (q : SchemeHashSpec.Domain) :
    evalH H (liftM (SchemeHashSpec.query q)) = callAnswer q (H (callInput q)) := by
  unfold evalH
  rw [simulateQ_spec_query]
  rfl

theorem logH_xofWithHash (H : HashFun) (input : HashSig.HashInput) (read : XofRead) :
    logH H (xofWithHash (m := OracleComp SchemeHashSpec) input read) = [.inr input] :=
  logH_query_single H (.inr (input, read))

theorem simulateQ_uHash_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl UWorld m) (H : HashFun) {α : Type} :
    ∀ (oa : OracleComp SchemeHashSpec α),
      (∀ x ∈ logH H oa, I (.inr x) = pure (H x)) →
      simulateQ I (simulateQ uHash oa) = pure (evalH H oa)
  | .pure a, _ => by
    change simulateQ I (simulateQ uHash (pure a)) = pure (evalH H (pure a))
    rw [simulateQ_pure, simulateQ_pure, evalH_pure]
  | .queryBind q oa, h => by
    have hlog : ∀ x, x ∈ logH H (.queryBind q oa) ↔
        x = callInput q ∨ x ∈ logH H (oa (callAnswer q (H (callInput q)))) := by
      intro x
      change x ∈ (logH H (liftM (SchemeHashSpec.query q) >>= oa)) ↔ _
      rw [logH_bind, logH_query_single, evalH_query_single, List.mem_append, List.mem_singleton]
    have h1 : I (.inr (callInput q)) = pure (H (callInput q)) := h _ ((hlog _).mpr (Or.inl rfl))
    have hstep : simulateQ I (uHash q) = pure (callAnswer q (H (callInput q))) := by
      unfold uHash
      rw [simulateQ_map, simulateQ_spec_query, h1, map_pure]
    change simulateQ I (simulateQ uHash (liftM (SchemeHashSpec.query q) >>= oa)) =
      pure (evalH H (liftM (SchemeHashSpec.query q) >>= oa))
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, hstep, pure_bind, evalH_bind,
      evalH_query_single]
    exact simulateQ_uHash_eq_pure I H (oa (callAnswer q (H (callInput q))))
      fun x hx => h x ((hlog x).mpr (Or.inr hx))

/-- Canonical hash function that agrees with `T` on all nodes under a good table. -/
noncomputable def tableFun (T : Table N) : HashFun :=
  fun x => open scoped Classical in
    if h : ∃ b, build T b = x then label T h.choose else default

theorem tableFun_build {T : Table N} (hT : Good T) (b : Node N) :
    tableFun T (build T b) = label T b := by
  classical
  have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
  unfold tableFun
  rw [dite_eq_left h, injective_build hT h.choose_spec]

theorem keyLabelled_tableFun {T : Table N} (hT : Good T) (u : Fin N) :
    KeyLabelled T u (tableFun T) := fun b _ => tableFun_build hT b

theorem logH_chainWalk_subset_build {T : Table N} (hT : Good T) (u : Fin N) (e : LeafIndex)
    (i : ChainIndex) :
    ∀ steps (_hs : steps ≤ chainLength - 1),
      ∀ x ∈ logH (tableFun T) (chainWalkWithHash (m := OracleComp SchemeHashSpec) (param T u) e i 0
        steps (otsSecretH (tableFun T) (param T u) (seed T u) e i)),
      ∃ b, build T b = x
  | 0, _, x, hx => by
    unfold chainWalkWithHash at hx
    rw [walkChain.eq_1, logH_pure] at hx
    simp at hx
  | k + 1, hs, x, hx => by
    have hlt : 0 + k < chainLength - 1 := by omega
    unfold chainWalkWithHash at hx
    rw [walkChain.eq_2, logH_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · exact logH_chainWalk_subset_build hT u e i k (by omega) x hx
    · rw [dite_eq_left hlt, logH_tweakableHashWithHash, List.mem_singleton] at hx
      subst hx
      refine ⟨ixNode u (.chain e i ⟨k, by omega⟩), ?_⟩
      rw [build_tweak T u (dom := .chain e i ⟨k, by omega⟩) rfl]
      have h0k : (⟨0 + k, hlt⟩ : ChainStep) = ⟨k, by omega⟩ := by ext; simp
      rw [h0k]
      congr 2
      have hcv : evalH (tableFun T) (walkChain _ 0 k (otsSecretH (tableFun T) (param T u) (seed T u) e i)) =
          chainValueH (tableFun T) (param T u) (seed T u) e i k := rfl
      rw [hcv, chainValueH_table (keyLabelled_tableFun hT u) e i ⟨k, by omega⟩]
      dsimp only [Ix.payload, chainValPart]
      by_cases hk0 : k = 0 <;> simp [hk0, lab]

theorem logH_surrogate_subset_build (T : Table N) (u : Fin N) (z : ℕ) (hz : z ≤ logLifetime)
    (h1 : 1 < 2 ^ (logLifetime - z)) (hb : keptHeight ≤ z) :
    ∀ x ∈ logH (tableFun T) (surrogateWithHash (m := OracleComp SchemeHashSpec)
      (param T u) (seed T u) z), ∃ b, build T b = x := by
  intro x hx
  unfold surrogateWithHash at hx
  rw [logH_bind, logH_xofWithHash, logH_pure, List.append_nil, List.mem_singleton] at hx
  subst hx
  have hs : (posIx z hz 1 h1).isSurrogate = true := (posIx_isSurrogate z hz 1 h1).mpr ⟨hb, rfl⟩
  refine ⟨ixNode u (posIx z hz 1 h1), ?_⟩
  rw [build_surrogate T u hs, posIx_level z hz h1]

theorem logH_treeNode_subset_build {T : Table N} (hT : Good T) (u : Fin N) :
    ∀ l (_hl : l ≤ logLifetime) j (_hj : j < 2 ^ (logLifetime - l)),
      ∀ x ∈ logH (tableFun T) (treeNodeWithHash (m := OracleComp SchemeHashSpec)
        (param T u) (seed T u) l j),
      ∃ b, build T b = x
  | 0, hl, j, hj, x, hx => by
    have hj' : j < lifetime := by
      have : logLifetime - 0 = logLifetime := Nat.sub_zero _
      rw [this] at hj; unfold lifetime; exact hj
    unfold treeNodeWithHash at hx
    rw [buildTree.eq_1] at hx
    split at hx
    · rename_i hsur
      obtain ⟨hb, rfl⟩ := hsur
      exact logH_surrogate_subset_build T u 0 hl hj (by omega) x hx
    rename_i hsur
    have hs : (Ix.leaf ⟨j, hj'⟩).isSurrogate = false := by
      cases hx : (Ix.leaf ⟨j, hj'⟩).isSurrogate
      · rfl
      · exact absurd ((Ix.isSurrogate_leaf_iff _).mp hx).symm (by simpa using hsur)
    have hd : (Ix.leaf ⟨j, hj'⟩).domain = some (.leaf ⟨j, hj'⟩) := by rw [Ix.domain_of_not hs]; rfl
    rw [logH_bind, List.mem_append] at hx
    have hlt : 0 < lifetime := by unfold lifetime; positivity
    have hmod : (⟨j % lifetime, Nat.mod_lt j hlt⟩ : LeafIndex) = ⟨j, hj'⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hj')
    rcases hx with hx | hx
    · unfold oneTimePublicKeyWithHash at hx
      rw [logH_bind, List.mem_append] at hx
      rcases hx with hx | hx
      · unfold otsSecretsWithHash at hx
        rw [logH_bind, logH_xofWithHash, logH_pure, List.append_nil, List.mem_singleton] at hx
        subst hx
        exact ⟨ixNode u (.secrets ⟨j, hj'⟩), by rw [build_secrets, hmod]⟩
      · have hmem_i : ∀ {n : ℕ} (c : Fin n → OracleComp SchemeHashSpec Digest) (y : D),
            y ∈ logH (tableFun T) (sequenceFin c) → ∃ i : Fin n, y ∈ logH (tableFun T) (c i) := by
          intro n c y hy
          induction n with
          | zero => rw [sequenceFin.eq_1, logH_pure] at hy; simp at hy
          | succ n ih =>
            rw [sequenceFin.eq_2, logH_bind, List.mem_append] at hy
            rcases hy with hy | hy
            · exact ⟨0, hy⟩
            · rw [logH_bind, logH_pure, List.append_nil] at hy
              obtain ⟨i, hi⟩ := ih (fun k => c k.succ) hy
              exact ⟨i.succ, hi⟩
        obtain ⟨c, hc⟩ := hmem_i _ x hx
        rw [hmod] at hc
        exact logH_chainWalk_subset_build hT u ⟨j, hj'⟩ c (chainLength - 1) le_rfl x hc
    · unfold leafHashWithHash at hx
      rw [logH_tweakableHashWithHash, List.mem_singleton] at hx
      subst hx
      refine ⟨ixNode u (.leaf ⟨j, hj'⟩), ?_⟩
      rw [build_tweak T u hd, hmod]
      congr 2
      simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext c
      have hev : evalH (tableFun T) (oneTimePublicKeyWithHash (m := OracleComp SchemeHashSpec)
          (param T u) ⟨j, hj'⟩ (seed T u)) c =
          chainValueH (tableFun T) (param T u) (seed T u) ⟨j, hj'⟩ c (chainLength - 1) := by
        unfold oneTimePublicKeyWithHash chainValueH otsSecretH
        rw [evalH_bind, evalH_sequenceFin]
      rw [hev, chainValueH_table (keyLabelled_tableFun hT u) ⟨j, hj'⟩ c ⟨chainLength - 1, by decide⟩]
      simp [chainValPart, lastStep, chainLength, winternitzBits, lab]
  | l + 1, hl, j, hj, x, hx => by
    have hl_lt : l < logLifetime := by omega
    have hpow : 2 ^ (logLifetime - l) = 2 ^ (logLifetime - (l + 1)) * 2 := by
      rw [← pow_succ, show logLifetime - (l + 1) + 1 = logLifetime - l by omega]
    have h2j : 2 * j < 2 ^ (logLifetime - l) := by rw [hpow]; omega
    have h2j1 : 2 * j + 1 < 2 ^ (logLifetime - l) := by rw [hpow]; omega
    unfold treeNodeWithHash at hx
    rw [buildTree.eq_2] at hx
    split at hx
    · rename_i hsur
      obtain ⟨hb, rfl⟩ := hsur
      exact logH_surrogate_subset_build T u (l + 1) hl hj hb x hx
    rename_i hsur
    rw [logH_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · exact logH_treeNode_subset_build hT u l (by omega) (2 * j) h2j x hx
    · rw [logH_bind, List.mem_append] at hx
      rcases hx with hx | hx
      · exact logH_treeNode_subset_build hT u l (by omega) (2 * j + 1) h2j1 x hx
      · rw [logH_tweakableHashWithHash, List.mem_singleton] at hx
        subst hx
        set l' : Fin logLifetime := ⟨l, hl_lt⟩
        set j' : Fin (2 ^ (logLifetime - (l'.val + 1))) := ⟨j, hj⟩
        have hs : (Ix.node l' j').isSurrogate = false := by
          cases hx : (Ix.node l' j').isSurrogate
          · rfl
          · exact absurd ((Ix.isSurrogate_node_iff _ _).mp hx).symm (by simpa [l', j'] using hsur)
        have hd : (Ix.node l' j').domain = some (.node (l + 1) j) := by
          rw [Ix.domain_of_not hs]; rfl
        refine ⟨ixNode u (.node l' j'), ?_⟩
        rw [build_tweak T u hd]
        congr 2
        have hL := nodeH_table (keyLabelled_tableFun hT u) l (by omega) (2 * j) h2j
        have hR := nodeH_table (keyLabelled_tableFun hT u) l (by omega) (2 * j + 1) h2j1
        change (Ix.node l' j').payload (lab T u) = nodePayload (nodeH _ _ _ l (2 * j))
          (nodeH _ _ _ l (2 * j + 1))
        rw [hL, hR]
        have hleft : (posIx l (by omega) (2 * j) h2j).tag = .lo := by
          refine Ix.tag_of_not ?_
          cases hx : (posIx l (by omega) (2 * j) h2j).isSurrogate
          · rfl
          · have := (posIx_isSurrogate _ _ _ h2j).mp hx; omega
        simp only [Ix.payload, hs, Bool.false_eq_true, ↓reduceIte, hleft]
        by_cases h0 : l = 0
        · subst h0; simp [posIx, l', j']
        · simp [posIx, h0, l', j']

theorem simulateQ_keygenFromSeed {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl UWorld m) {T : Table N} (hT : Good T)
    (hI : ∀ b : Node N, I (.inr (build T b)) = pure (label T b)) (u : Fin N) :
    simulateQ I (simulateQ uHash
        (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seed T u))) =
      pure (pkOf T u, tableSecretKey T u) := by
  have hlog : ∀ x ∈ logH (tableFun T)
      (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seed T u)),
      I (.inr x) = pure (tableFun T x) := by
    intro x hx
    unfold keygenFromSeedWithHash deriveKeysWithHash at hx
    rw [logH_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [logH_bind, logH_xofWithHash, logH_pure, List.append_nil, List.mem_singleton] at hx
      subst hx
      rw [← build_keys T u, hI (keysNode u), tableFun_build hT (keysNode u)]
    · have hder : evalH (tableFun T) (do
          let keys ← xofWithHash (m := OracleComp SchemeHashSpec) (keysInput (seed T u)) .keys
          pure (keyParameter keys, keyPrf keys)) = (param T u, prf T u) := by
        rw [evalH_bind, evalH_xofWithHash, evalH_pure]
        exact Prod.ext (paramOf_table (keyLabelled_tableFun hT u))
          (prfOf_table (keyLabelled_tableFun hT u))
      rw [hder] at hx
      dsimp only at hx
      rw [logH_bind, logH_pure, List.append_nil] at hx
      obtain ⟨b, rfl⟩ := logH_treeNode_subset_build hT u logLifetime le_rfl 0 (by simp) x hx
      rw [hI b, tableFun_build hT b]
  rw [simulateQ_uHash_eq_pure I (tableFun T) _ hlog]
  change pure (keyPairOf (tableFun T) (seed T u)) = _
  rw [keyPairOf_eq, publicKeyOf_table (keyLabelled_tableFun hT u),
    secretKeyOf_table (keyLabelled_tableFun hT u)]

theorem simulateQ_randomizerBase {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl UWorld m) {T : Table N} (hT : Good T)
    (hI : ∀ b : Node N, I (.inr (build T b)) = pure (label T b))
    (u : Fin N) (e : LeafIndex) (msg : Message) :
    simulateQ I (simulateQ uHash
        (randomizerBaseWithHash (m := OracleComp SchemeHashSpec) (prf T u) (param T u) msg e)) =
      pure (reverseBytes20 (part T (randNode u e msg) .lo)) := by
  have hlog : ∀ x ∈ logH (tableFun T) (randomizerBaseWithHash (m := OracleComp SchemeHashSpec)
      (prf T u) (param T u) msg e), I (.inr x) = pure (tableFun T x) := by
    intro x hx
    unfold randomizerBaseWithHash at hx
    rw [logH_bind, logH_oracleHashWithHash, logH_pure, List.append_nil, List.mem_singleton] at hx
    subst hx
    rw [← build_rand T u e msg, hI (randNode u e msg), tableFun_build hT (randNode u e msg)]
  rw [simulateQ_uHash_eq_pure I (tableFun T) _ hlog]
  unfold randomizerBaseWithHash
  rw [evalH_bind, evalH_oracleHashWithHash, evalH_pure, ← build_rand T u e msg,
    tableFun_build hT (randNode u e msg), randomizerOf_label T (b := randNode u e msg) rfl]

theorem simulateQ_signTail {m : Type → Type} [Monad m] [LawfulMonad m]
    (I : QueryImpl UWorld m) {T : Table N} (hT : Good T)
    (hI : ∀ b : Node N, I (.inr (build T b)) = pure (label T b))
    (u : Fin N) (e : LeafIndex) (w : Encoding) :
    simulateQ I (simulateQ uHash
        (signTail (m := OracleComp SchemeHashSpec) (tableSecretKey T u) e w)) =
      pure (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2,
            fun l => part T (pathPart u e l).1 (pathPart u e l).2) := by
  have hmem_seq : ∀ {n : ℕ} {α : Type} (c : Fin n → OracleComp SchemeHashSpec α) (y : D),
      y ∈ logH (tableFun T) (sequenceFin c) → ∃ i : Fin n, y ∈ logH (tableFun T) (c i) := by
    intro n α c y hy
    induction n with
    | zero => rw [sequenceFin.eq_1, logH_pure] at hy; simp at hy
    | succ n ih =>
      rw [sequenceFin.eq_2, logH_bind, List.mem_append] at hy
      rcases hy with hy | hy
      · exact ⟨0, hy⟩
      · rw [logH_bind, logH_pure, List.append_nil] at hy
        obtain ⟨i, hi⟩ := ih (fun k => c k.succ) hy
        exact ⟨i.succ, hi⟩
  have hlog : ∀ x ∈ logH (tableFun T)
      (signTail (m := OracleComp SchemeHashSpec) (tableSecretKey T u) e w),
      I (.inr x) = pure (tableFun T x) := by
    intro x hx
    unfold signTail tableSecretKey at hx
    dsimp only at hx
    rw [logH_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold otsSecretsWithHash at hx
      rw [logH_bind, logH_xofWithHash, logH_pure, List.append_nil, List.mem_singleton] at hx
      subst hx
      rw [← build_secrets T u e, hI (ixNode u (.secrets e)),
        tableFun_build hT (ixNode u (.secrets e))]
    · rw [logH_bind, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨c, hc⟩ := hmem_seq _ x hx
        obtain ⟨b, rfl⟩ := logH_chainWalk_subset_build hT u e c (w c).val
          (Nat.le_sub_one_of_lt (w c).isLt) x hc
        rw [hI b, tableFun_build hT b]
      · rw [logH_bind, logH_pure, List.append_nil] at hx
        unfold treePathWithHash at hx
        obtain ⟨l, hl⟩ := hmem_seq _ x hx
        obtain ⟨b, rfl⟩ := logH_treeNode_subset_build hT u l.val l.isLt.le _ (sibling_lt e l) x hl
        rw [hI b, tableFun_build hT b]
  rw [simulateQ_uHash_eq_pure I (tableFun T) _ hlog]
  unfold signTail tableSecretKey
  dsimp only
  rw [evalH_bind, evalH_bind, evalH_bind, evalH_pure]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
  · dsimp only
    rw [evalH_sequenceFin]
    exact chainValueH_table (keyLabelled_tableFun hT u) e i (w i)
  · dsimp only
    exact pathH_table (keyLabelled_tableFun hT u) e l

/-! ## `tableGame` and equivalence with `seededGame` -/

/-- The game with the keys of the table: `none` when two users have the same public key. -/
noncomputable def tableGame (qH : ℕ) (A : Main N) :
    KeyProg N (Option ((Fin N → PublicKey) × Outcome N)) := do
  let pk ← sequenceFin fun u : Fin N => revealPublicKey u
  if Function.Injective pk then
    (fun o => some (pk, o)) <$> simulateQ keysImpl (play qH A pk)
  else pure none

/-- The unified-oracle world when the input of every node is answered by its label in the table,
every other input lazily. -/
noncomputable def labelledImpl (T : Table N) :
    QueryImpl UWorld (StateT (Eager.Cache D Rng) ProbComp)
  | .inl n => Eager.sampleStep n
  | .inr x => @dite _ (∃ b, build T b = x) (Classical.propDecidable _)
    (fun h => pure (label T h.choose)) fun _ => Eager.hashStep x

theorem labelledImpl_build {T : Table N} (hT : Good T) (b : Node N) :
    labelledImpl T (.inr (build T b)) = pure (label T b) := by
  have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
  change @dite _ (∃ b', build T b' = build T b) (Classical.propDecidable _)
    (fun h => pure (label T h.choose)) (fun _ => Eager.hashStep (build T b)) = _
  rw [dite_eq_left h, injective_build hT h.choose_spec]

theorem refImpl_reveal (T : Table N) (c : Coord N) :
    refImpl (builder N).graph T (.inr (.inl c)) = pure (T c) := rfl

theorem simulateQ_keysImpl {T : Table N} (hT : Good T) {α : Type} (X : OracleComp (GameSpec N) α) :
    simulateQ (refImpl (builder N).graph T) (simulateQ keysImpl X) =
      simulateQ (labelledImpl T) (simulateQ (realImpl fun u => tableSecretKey T u) X) := by
  rw [simulateQ_comp, simulateQ_comp]
  refine congrArg (fun h => simulateQ h X) (funext fun t => ?_)
  rcases t with (n | x) | ⟨u, e, msg⟩ | ⟨u, e, w⟩
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl T) (.inl n)).symm
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl T) (.inr x)).symm
  · exact (simulateQ_revealBase _ (refImpl_reveal T) u e msg).trans
      (simulateQ_randomizerBase _ hT (labelledImpl_build hT) u e msg).symm
  · exact (simulateQ_revealTail _ (refImpl_reveal T) u e w).trans
      (simulateQ_signTail _ hT (labelledImpl_build hT) u e w).symm

/-- **The game of a table is the game from its seeds.** -/
theorem simulateQ_tableGame {T : Table N} (hT : Good T) (qH : ℕ) (A : Main N) :
    simulateQ (refImpl (builder N).graph T) (tableGame qH A) =
      (fun o => some (pkOf T, o)) <$> simulateQ (labelledImpl T) (seededGame qH A (seed T)) := by
  have hinj : Function.Injective (pkOf T) := injective_pkOf hT
  have hseq_pk : simulateQ (refImpl (builder N).graph T)
      (sequenceFin fun u : Fin N => revealPublicKey u) = pure (pkOf T) := by
    have h : ∀ {n : ℕ} (f : Fin n → KeyProg N PublicKey) (g : Fin n → PublicKey),
        (∀ i, simulateQ (refImpl (builder N).graph T) (f i) = pure (g i)) →
        simulateQ (refImpl (builder N).graph T) (sequenceFin f) = pure g := by
      intro n f g hfg
      induction n with
      | zero => rw [sequenceFin.eq_1, simulateQ_pure]; exact congrArg pure (funext fun i => i.elim0)
      | succ n ih =>
        rw [sequenceFin.eq_2, simulateQ_bind, hfg 0, pure_bind, simulateQ_bind,
          ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hfg j.succ), pure_bind,
          simulateQ_pure]
        refine congrArg pure (funext fun i => ?_)
        cases i using Fin.cases with | zero => simp | succ j => simp
    exact h _ _ fun u => simulateQ_revealPublicKey _ (refImpl_reveal T) u
  have hseq_kg : simulateQ (labelledImpl T) (Fin.mOfFn N fun u =>
      simulateQ uHash (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seed T u))) =
      pure (fun u => (pkOf T u, tableSecretKey T u)) := by
    rw [← sequenceFin_eq_mOfFn]
    have h : ∀ {n : ℕ} (f : Fin n → OracleComp UWorld (PublicKey × SecretKey))
        (g : Fin n → PublicKey × SecretKey),
        (∀ i, simulateQ (labelledImpl T) (f i) = pure (g i)) →
        simulateQ (labelledImpl T) (sequenceFin f) = pure g := by
      intro n f g hfg
      induction n with
      | zero => rw [sequenceFin.eq_1, simulateQ_pure]; exact congrArg pure (funext fun i => i.elim0)
      | succ n ih =>
        rw [sequenceFin.eq_2, simulateQ_bind, hfg 0, pure_bind, simulateQ_bind,
          ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hfg j.succ), pure_bind,
          simulateQ_pure]
        refine congrArg pure (funext fun i => ?_)
        cases i using Fin.cases with | zero => simp | succ j => simp
    exact h _ _ fun u => simulateQ_keygenFromSeed _ hT (labelledImpl_build hT) u
  unfold tableGame seededGame
  rw [simulateQ_bind, hseq_pk, pure_bind, ite_eq_left hinj, simulateQ_map, simulateQ_keysImpl hT,
    simulateQ_bind, hseq_kg, pure_bind]

end leanXMSS.MultiUser.Core

end
