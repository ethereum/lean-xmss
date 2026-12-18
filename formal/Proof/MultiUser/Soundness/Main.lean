module

public import Proof.MultiUser.Unified.Replay

@[expose] public section

/-!
# Soundness for one leanXMSS key under a unified oracle function

Under a fixed function `H : HashFun` in place of the unified oracle, a seed `seed` determines its
public key `publicKeyOf H seed`, secret key `secretKeyOf H seed`, honest chain values, honest
leaves, and honest Merkle nodes.

Given a list `signed` of `(SigningRequest × Signature)` entries returned by the signer under `H`
(`Signed H seed signed`), if a forgery `(e, m, sig)` verifies under `publicKeyOf H seed`, `signed`
never reused a leaf index (`NoLeafIndexReused`), `(e, m, sig)` is not in `signed`, and the verifier's
queries are in `log`, then `Breaks H seed signed log` holds (`soundness`):

* `hashed`: a Keccak-256 query in `log` at an honest `chain`, `leaf`, or `node` address of `seed`
  with a payload of the honest length distinct from the honest payload, whose 160-bit truncated output
  equals the honest output;
* `hiddenChain`: a Keccak-256 query in `log` at the honest input of a chain step `(e, i, s)` below
  what any listed signature at leaf `e` opens in chain `i` (or any step if leaf `e` was never
  signed);
* `digestCollision`: a listed signature at leaf `e` whose message-randomizer pair differs from
  `(m, sig.randomness)` yet hashes to the same 160-bit message digest;
* `surrogateHit`: a Keccak-256 query in `log` at the address of node `1` of a level `z ≥ b` (the
  pruned key holds the surrogate of that level there), with a payload of the honest length, whose
  160-bit truncated output equals the surrogate.

Also proves that `verifyWithHash` makes at most `114` hash queries (`verifyWithHash_logH_length`).
-/

open OracleComp OracleSpec

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash

/-! ## Evaluation and log helpers for combinators -/

theorem evalH_sequenceFin {α : Type} (H : HashFun) :
    ∀ {n : ℕ} (c : Fin n → OracleComp SchemeHashSpec α) (i : Fin n),
      evalH H (sequenceFin c) i = evalH H (c i)
  | 0, _, i => i.elim0
  | n + 1, c, i => by
    simp only [sequenceFin, evalH_bind, evalH_pure]
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst hi; simp
    · simp only [h0, ↓reduceDIte]
      rw [evalH_sequenceFin H (fun j : Fin n => c j.succ) ⟨i.val - 1, by omega⟩]
      exact congrArg (fun j => evalH H (c j)) (Fin.ext (show (i.val - 1) + 1 = i.val by omega))

theorem logH_sequenceFin_subset {α : Type} (H : HashFun) :
    ∀ {n : ℕ} (c : Fin n → OracleComp SchemeHashSpec α) (i : Fin n) {x : D},
      x ∈ logH H (c i) → x ∈ logH H (sequenceFin c)
  | 0, _, i, _, _ => i.elim0
  | n + 1, c, i, x, hx => by
    simp only [sequenceFin, logH_bind, logH_pure, List.append_nil, List.mem_append]
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst hi; exact Or.inl hx
    · refine Or.inr ?_
      have hi : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by ext; simp; omega
      exact logH_sequenceFin_subset H (fun j : Fin n => c j.succ) ⟨i.val - 1, by omega⟩
        (hi.symm ▸ hx)

theorem logH_sequenceFin_length {α : Type} (H : HashFun) :
    ∀ {n : ℕ} (c : Fin n → OracleComp SchemeHashSpec α),
      (logH H (sequenceFin c)).length = ∑ i : Fin n, (logH H (c i)).length
  | 0, _ => by simp [sequenceFin]
  | n + 1, c => by
    simp only [sequenceFin, logH_bind, logH_pure, List.append_nil, List.length_append,
      Fin.sum_univ_succ]
    rw [logH_sequenceFin_length H (fun j : Fin n => c j.succ)]

theorem evalH_oracleHashWithHash (H : HashFun) (input : HashInput) :
    evalH H (oracleHashWithHash (m := OracleComp SchemeHashSpec) input) = (H (.inl input)).1 := by
  show evalH H (liftM (SchemeHashSpec.query (.inl input)) >>= pure) = _
  rw [evalH_query_bind, evalH_pure]; rfl

theorem logH_oracleHashWithHash (H : HashFun) (input : HashInput) :
    logH H (oracleHashWithHash (m := OracleComp SchemeHashSpec) input) = [.inl input] := by
  show logH H (liftM (SchemeHashSpec.query (.inl input)) >>= pure) = _
  rw [logH_query_bind, logH_pure]; rfl

theorem evalH_tweakableHashWithHash (H : HashFun) (P : PublicParameter) (dom : HashDomain)
    (payload : HashInput) :
    evalH H (tweakableHashWithHash (m := OracleComp SchemeHashSpec) P dom payload) =
      truncateHash (H (.inl (thInput P (hashDomainFields dom) payload))).1 := by
  simp only [tweakableHashWithHash, thWithHash, evalH_bind, evalH_pure, evalH_oracleHashWithHash]

theorem logH_tweakableHashWithHash (H : HashFun) (P : PublicParameter) (dom : HashDomain)
    (payload : HashInput) :
    logH H (tweakableHashWithHash (m := OracleComp SchemeHashSpec) P dom payload) =
      [.inl (thInput P (hashDomainFields dom) payload)] := by
  simp only [tweakableHashWithHash, thWithHash, logH_bind, logH_pure, List.append_nil,
    logH_oracleHashWithHash]

theorem evalH_messageDigestWithHash (H : HashFun) (P : PublicParameter) (root : Digest)
    (e : LeafIndex) (m : Message) (r : Randomizer) :
    evalH H (messageDigestWithHash (m := OracleComp SchemeHashSpec) P root e m r) =
      truncateHash (H (.inl (digestInput r P root m e))).1 := by
  simp only [messageDigestWithHash, evalH_bind, evalH_pure, evalH_oracleHashWithHash]

theorem logH_messageDigestWithHash (H : HashFun) (P : PublicParameter) (root : Digest)
    (e : LeafIndex) (m : Message) (r : Randomizer) :
    logH H (messageDigestWithHash (m := OracleComp SchemeHashSpec) P root e m r) =
      [.inl (digestInput r P root m e)] := by
  simp only [messageDigestWithHash, logH_bind, logH_pure, List.append_nil, logH_oracleHashWithHash]

theorem evalH_xofWithHash (H : HashFun) (input : HashInput) (read : XofRead) :
    evalH H (xofWithHash (m := OracleComp SchemeHashSpec) input read) =
      xofPrefix read (H (.inr input)).2 := by
  show evalH H (liftM (SchemeHashSpec.query (.inr (input, read))) >>= pure) = _
  rw [evalH_query_bind, evalH_pure]; rfl

theorem evalH_walkChain {S : ℕ} (H : HashFun)
    (step : Fin S → Digest → OracleComp SchemeHashSpec Digest) (start : ℕ) :
    ∀ steps v,
      evalH H (walkChain step start steps v) =
        match steps with
        | 0 => v
        | k + 1 =>
          let prev := evalH H (walkChain step start k v)
          if h : start + k < S then evalH H (step ⟨start + k, h⟩ prev) else 0
  | 0, _ => by rw [walkChain]; simp
  | k + 1, v => by
    rw [walkChain, evalH_bind]
    dsimp only
    split <;> simp

/-! ## Honest key values under `H` -/

section Honest

variable [Pruning] (H : HashFun)

/-- The public parameter `P` of `seed` under `H`. -/
def paramOf (seed : MasterSeed) : PublicParameter :=
  keyParameter (xofPrefix .keys (H (.inr (keysInput seed))).2)

/-- The PRF key `SK.prf` of `seed` under `H`. -/
def prfOf (seed : MasterSeed) : PrfKey :=
  keyPrf (xofPrefix .keys (H (.inr (keysInput seed))).2)

variable (P : PublicParameter) (seed : MasterSeed)

/-- The chain starts of key `e` under `H`. -/
def otsSecretH (e : LeafIndex) : ChainIndex → Digest :=
  evalH H (otsSecretsWithHash (m := OracleComp SchemeHashSpec) P e seed)

/-- The honest value at position `pos` of chain `i` of key `e` under `H`. -/
def chainValueH (e : LeafIndex) (i : ChainIndex) (pos : ℕ) : Digest :=
  evalH H (chainWalkWithHash (m := OracleComp SchemeHashSpec) P e i 0 pos
    (otsSecretH H P seed e i))

/-- The honest leaf of key `e` under `H`. -/
def leafH (e : LeafIndex) : Digest :=
  evalH H (leafHashWithHash (m := OracleComp SchemeHashSpec) P e
    (fun i => chainValueH H P seed e i (chainLength - 1)))

/-- The surrogate of level `z` under `H`. -/
def surrogateH (z : ℕ) : Digest :=
  evalH H (surrogateWithHash (m := OracleComp SchemeHashSpec) P seed z)

/-- The honest Merkle node `(level, idx)` under `H`. -/
def nodeH (level idx : ℕ) : Digest :=
  evalH H (treeNodeWithHash (m := OracleComp SchemeHashSpec) P seed level idx)

/-- The honest authentication path of key `e` under `H`. -/
def pathH (e : LeafIndex) : Fin logLifetime → Digest :=
  evalH H (treePathWithHash (m := OracleComp SchemeHashSpec) P seed e)

end Honest

section KeyPair

variable [Pruning] (H : HashFun)

/-- The public key of `seed` under `H`. -/
def publicKeyOf (seed : MasterSeed) : PublicKey :=
  ⟨nodeH H (paramOf H seed) seed logLifetime 0, paramOf H seed⟩

/-- The secret key of `seed` under `H`. -/
def secretKeyOf (seed : MasterSeed) : SecretKey :=
  ⟨seed, paramOf H seed, prfOf H seed, nodeH H (paramOf H seed) seed logLifetime 0⟩

/-- The key pair generated from `seed` under `H`. -/
def keyPairOf (seed : MasterSeed) : PublicKey × SecretKey :=
  evalH H (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) seed)

/-- Every listed signature is the signature returned by the signer for its request under `H`. -/
def Signed (seed : MasterSeed) (signed : List (SigningRequest × Signature)) : Prop :=
  ∀ e ∈ signed,
    evalH H (signWithHash (m := OracleComp SchemeHashSpec) (secretKeyOf H seed)
      e.1.leafIndex e.1.message) = some e.2

/-- The message digest under `H`. -/
def digestOf (pk : PublicKey) (e : LeafIndex) (m : Message) (r : Randomizer) : Digest :=
  truncateHash (H (.inl (digestInput r pk.parameter pk.root m e))).1

theorem keyPairOf_eq (seed : MasterSeed) :
    keyPairOf H seed = (publicKeyOf H seed, secretKeyOf H seed) := by
  have hder : evalH H (deriveKeysWithHash (m := OracleComp SchemeHashSpec) seed) =
      (paramOf H seed, prfOf H seed) := by
    unfold deriveKeysWithHash paramOf prfOf
    rw [evalH_bind, evalH_xofWithHash, evalH_pure]
  unfold keyPairOf keygenFromSeedWithHash
  rw [evalH_bind, hder]
  dsimp only
  rw [evalH_bind, evalH_pure]
  rfl

end KeyPair

section TreeRec

variable [Pruning] (H : HashFun) (P : PublicParameter) (seed : MasterSeed)

theorem nodeH_zero (e : LeafIndex) (he : ¬(keptHeight = 0 ∧ e.val = 1)) :
    nodeH H P seed 0 e.val = leafH H P seed e := by
  unfold nodeH treeNodeWithHash
  rw [buildTree.eq_1, ite_eq_right he]
  simp only [evalH_bind, leafH, oneTimePublicKeyWithHash, chainValueH, otsSecretH]
  have hmod : (⟨e.val % lifetime, Nat.mod_lt _ (by unfold lifetime; positivity)⟩ : LeafIndex) = e :=
    Fin.ext (Nat.mod_eq_of_lt e.isLt)
  rw [hmod]
  refine congrArg (fun f => evalH H (leafHashWithHash (m := OracleComp SchemeHashSpec) P e f)) ?_
  funext i
  exact evalH_sequenceFin H _ i

theorem nodeH_succ (l j : ℕ) (hj : ¬(keptHeight ≤ l + 1 ∧ j = 1)) :
    nodeH H P seed (l + 1) j =
      truncateHash (H (.inl (thInput P (hashDomainFields (.node (l + 1) j))
        (nodePayload (nodeH H P seed l (2 * j)) (nodeH H P seed l (2 * j + 1)))))).1 := by
  unfold nodeH treeNodeWithHash
  rw [buildTree.eq_2, ite_eq_right hj]
  simp only [evalH_bind, evalH_tweakableHashWithHash]

/-- From level `b` up, node `1` is the surrogate. -/
theorem nodeH_surrogate (z : ℕ) (hz : keptHeight ≤ z) : nodeH H P seed z 1 = surrogateH H P seed z := by
  unfold nodeH surrogateH treeNodeWithHash
  cases z with
  | zero => rw [buildTree.eq_1, ite_eq_left ⟨by omega, rfl⟩]
  | succ z => rw [buildTree.eq_2, ite_eq_left ⟨hz, rfl⟩]

theorem surrogateH_eq (z : ℕ) :
    surrogateH H P seed z = secretOf 0 (xofPrefix .surrogate (H (.inr (surrogateInput P z seed))).2) := by
  unfold surrogateH surrogateWithHash
  rw [evalH_bind, evalH_xofWithHash, evalH_pure]

theorem chainValueH_succ (e : LeafIndex) (i : ChainIndex) (s : ChainStep) :
    chainValueH H P seed e i (s.val + 1) =
      truncateHash (H (.inl (thInput P (hashDomainFields (.chain e i s))
        (littleEndianBytes 20 (chainValueH H P seed e i s.val))))).1 := by
  unfold chainValueH chainWalkWithHash
  rw [evalH_walkChain]
  have hlt : 0 + s.val < chainLength - 1 := by omega
  simp only [hlt, ↓reduceDIte, evalH_tweakableHashWithHash]
  have hs : (⟨0 + s.val, hlt⟩ : ChainStep) = s := by ext; simp
  rw [hs]

/-- The honest Keccak-256 tweakable hash inputs of a key under `H`: at a position other than a
surrogate's. -/
inductive HonestInput : HashDomain → HashInput → Prop
  | chain (e : LeafIndex) (i : ChainIndex) (s : ChainStep) :
      HonestInput (.chain e i s) (littleEndianBytes 20 (chainValueH H P seed e i s.val))
  | leaf (e : LeafIndex) (he : ¬(keptHeight = 0 ∧ e.val = 1)) :
      HonestInput (.leaf e)
        (digestsPayload fun i => chainValueH H P seed e i (chainLength - 1))
  | node (l : Fin logLifetime) (j : Fin (2 ^ (logLifetime - (l.val + 1))))
      (hj : ¬(keptHeight ≤ l.val + 1 ∧ j.val = 1)) :
      HonestInput (.node (l.val + 1) j.val)
        (nodePayload (nodeH H P seed l.val (2 * j.val)) (nodeH H P seed l.val (2 * j.val + 1)))

/-- The address of node `1` of level `z ≥ b`, where the pruned key holds the surrogate of level `z`,
and the length of a payload hashed at that address: a Merkle node's two children from level `1` up,
a leaf's `80` chain ends at level `0`. -/
def SurrogateAt (z : ℕ) (dom : HashDomain) (len : ℕ) : Prop :=
  keptHeight ≤ z ∧ ((1 ≤ z ∧ z < logLifetime ∧ dom = .node z 1 ∧ len = 40) ∨
    (z = 0 ∧ dom = .leaf ⟨1, by unfold lifetime logLifetime; norm_num⟩ ∧ len = 1600))

end TreeRec

/-! ## Breaks of one key -/

section Breaks

variable [Pruning] (H : HashFun) (seed : MasterSeed) (signed : List (SigningRequest × Signature))

/-- Step `s` of chain `i` of leaf `e` is hidden: every listed signature at leaf `e` opens chain `i`
strictly above `s` (vacuously true when leaf `e` was never signed). -/
def ChainHidden (e : LeafIndex) (i : ChainIndex) (s : ChainStep) : Prop :=
  ∀ entry ∈ signed, entry.1.leafIndex = e →
    ∃ w, Codeword.decode (digestOf H (publicKeyOf H seed) e entry.1.message entry.2.randomizer) =
        some w ∧
      s.val < (w i).val

/-- A break of the key of `seed` under `H`, relative to the listed signatures `signed`, witnessed
by the query log `log`. -/
inductive Breaks (log : List D) : Prop
  | hashed (dom : HashDomain) (honest payload : HashInput)
      (hhonest : HonestInput H (publicKeyOf H seed).parameter seed dom honest)
      (hlength : payload.length = honest.length) (hne : payload ≠ honest)
      (hmem : Sum.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields dom) payload) ∈ log)
      (hout : truncateHash (H (.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields dom)
          payload))).1 =
        truncateHash (H (.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields dom)
          honest))).1)
  | hiddenChain (e : LeafIndex) (i : ChainIndex) (s : ChainStep)
      (hhidden : ChainHidden H seed signed e i s)
      (hmem : Sum.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields (.chain e i s))
        (littleEndianBytes 20 (chainValueH H (publicKeyOf H seed).parameter seed e i s.val))) ∈ log)
  | digestCollision (entry : SigningRequest × Signature) (hentry : entry ∈ signed)
      (m : Message) (r : Randomizer)
      (hne : (m, r) ≠ (entry.1.message, entry.2.randomizer))
      (hmem : Sum.inl (digestInput r (publicKeyOf H seed).parameter (publicKeyOf H seed).root
        m entry.1.leafIndex) ∈ log)
      (hout : digestOf H (publicKeyOf H seed) entry.1.leafIndex m r =
        digestOf H (publicKeyOf H seed) entry.1.leafIndex entry.1.message entry.2.randomizer)
  | surrogateHit (z : ℕ) (dom : HashDomain) (payload : HashInput)
      (hpos : SurrogateAt z dom payload.length)
      (hmem : Sum.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields dom) payload) ∈ log)
      (hout : truncateHash (H (.inl (thInput (publicKeyOf H seed).parameter (hashDomainFields dom)
          payload))).1 = surrogateH H (publicKeyOf H seed).parameter seed z)

end Breaks

/-! ## Helpers for digits, codewords, and `otsSignFrom` -/

theorem littleEndianBytes_length (n : ℕ) (x : BitVec (8 * n)) :
    (littleEndianBytes n x).length = n := by
  simp [littleEndianBytes]

theorem littleEndianBytes20_length (x : Digest) :
    (littleEndianBytes 20 x).length = 20 :=
  littleEndianBytes_length 20 x

theorem nodePayload_length (a b : Digest) : (nodePayload a b).length = 40 := by
  simp [nodePayload, littleEndianBytes]

theorem digestsPayload_length' {n : ℕ} (f : Fin n → Digest) : (digestsPayload f).length = 20 * n := by
  let f' : Fin n → BitVec (8 * 20) := f
  change ((List.ofFn f').flatMap (littleEndianBytes 20)).length = 20 * n
  have h : ∀ l : List (BitVec (8 * 20)), (l.flatMap (littleEndianBytes 20)).length = 20 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, littleEndianBytes_length, ih, List.length_cons]
      ring
  rw [h, List.length_ofFn]

theorem littleEndianBytes_inj (n : ℕ) {a b : BitVec (8 * n)}
    (h : littleEndianBytes n a = littleEndianBytes n b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi : k / 8 < n := Nat.div_lt_of_lt_mul (by omega)
  have hbyte := congrArg (fun l => l[k / 8]?) h
  simp only [littleEndianBytes, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hbyte
  have hbv : a.extractLsb' (8 * (k / 8)) 8 = b.extractLsb' (8 * (k / 8)) 8 := by
    have := congrArg UInt8.toBitVec hbyte
    simpa [UInt8.toBitVec_ofBitVec] using this
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (k % 8)) hbv
  have hmod : k % 8 < 8 := Nat.mod_lt k (by omega)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbit
  rwa [Nat.div_add_mod] at hbit

theorem nodePayload_inj {a b a' b' : Digest} (h : nodePayload a b = nodePayload a' b') :
    a = a' ∧ b = b' := by
  have hlen : (littleEndianBytes 20 a).length = (littleEndianBytes 20 a').length := by
    rw [littleEndianBytes20_length, littleEndianBytes20_length]
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨littleEndianBytes_inj 20 h1, littleEndianBytes_inj 20 h2⟩

theorem digestsPayload_inj {n : ℕ} {f g : Fin n → Digest}
    (h : digestsPayload f = digestsPayload g) : f = g := by
  let f' : Fin n → BitVec (8 * 20) := f
  let g' : Fin n → BitVec (8 * 20) := g
  have h' : (List.ofFn f').flatMap (littleEndianBytes 20) =
      (List.ofFn g').flatMap (littleEndianBytes 20) := h
  have hflat : ∀ (l₁ l₂ : List (BitVec (8 * 20))), l₁.length = l₂.length →
      l₁.flatMap (littleEndianBytes 20) = l₂.flatMap (littleEndianBytes 20) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro l₂ hl hf
      cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        rw [List.flatMap_cons, List.flatMap_cons] at hf
        have hab : (littleEndianBytes 20 a).length = (littleEndianBytes 20 b).length := by
          rw [littleEndianBytes_length, littleEndianBytes_length]
        obtain ⟨h1, h2⟩ := List.append_inj hf hab
        exact congrArg₂ List.cons (littleEndianBytes_inj 20 h1) (ih l₂ (by simpa using hl) h2)
  have hl : List.ofFn f' = List.ofFn g' :=
    hflat (List.ofFn f') (List.ofFn g') (by rw [List.length_ofFn, List.length_ofFn]) h'
  funext i
  have h1 := congrArg (fun l => l[i.val]?) hl
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at h1
  exact h1

theorem digestDigits_injective : Function.Injective (fun d : Digest => (digestDigits d : Encoding)) := by
  intro d₁ d₂ h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk' : k < 160 := hk
  let b := k / 8
  let r := k % 8
  let q := 3 - r / 2
  let i : ChainIndex := ⟨4 * b + q, by simp [chainCount]; omega⟩
  have hi := congrArg (fun f : Encoding => f i) h
  have hbv : d₁.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2 =
      d₂.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2 := by
    unfold digestDigits at hi
    exact BitVec.eq_of_toFin_eq hi
  have hbit := congrArg (fun x : BitVec 2 => x.getLsbD (r % 2)) hbv
  have hmod : r % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbit
  have hpos : 8 * (i.val / 4) + 6 - 2 * (i.val % 4) + r % 2 = k := by
    dsimp only [i, b, q, r]; omega
  rwa [hpos] at hbit

theorem exists_digit_lt_of_valid {w : Encoding} (hw : digitSum w = targetSum) :
    ∃ i : ChainIndex, (w i).val < chainLength - 1 := by
  by_contra hall
  push Not at hall
  have hge : ∑ i : ChainIndex, (chainLength - 1) ≤ ∑ i : ChainIndex, (w i).val :=
    Finset.sum_le_sum fun i _ => hall i
  have hsum : ∑ _i : ChainIndex, (chainLength - 1) = chainCount * (chainLength - 1) := by
    simp [chainCount]
  have hw' : ∑ i : ChainIndex, (w i).val = targetSum := by
    simpa [digitSum] using hw
  rw [hsum, hw'] at hge
  simp [chainCount, chainLength, winternitzBits, targetSum] at hge

theorem exists_digit_lt_of_ne_valid {w₁ w₂ : Encoding} (h₁ : digitSum w₁ = targetSum)
    (h₂ : digitSum w₂ = targetSum) (hne : w₁ ≠ w₂) :
    ∃ i : ChainIndex, (w₁ i).val < (w₂ i).val := by
  by_contra hall
  push Not at hall
  have heq : ∀ i : ChainIndex, (w₂ i).val = (w₁ i).val := by
    by_contra hne'
    push Not at hne'
    obtain ⟨j, hj⟩ := hne'
    have hlt : (w₂ j).val < (w₁ j).val := Nat.lt_of_le_of_ne (hall j) hj
    have hsumlt : ∑ i : ChainIndex, (w₂ i).val < ∑ i : ChainIndex, (w₁ i).val :=
      Finset.sum_lt_sum (fun i _ => hall i) ⟨j, Finset.mem_univ j, hlt⟩
    have e1 : ∑ i : ChainIndex, (w₁ i).val = targetSum := by simpa [digitSum] using h₁
    have e2 : ∑ i : ChainIndex, (w₂ i).val = targetSum := by simpa [digitSum] using h₂
    omega
  exact hne (funext fun i => Fin.ext (heq i).symm)

theorem otsSignFrom_spec (H : HashFun) (P : PublicParameter) (root : Digest) (e : LeafIndex)
    (seed : MasterSeed) (m : Message) (base : Randomizer) :
    ∀ attempts trial r vals,
      evalH H (otsSignFromWithHash (m := OracleComp SchemeHashSpec) P root e seed m base
        attempts trial) = some (r, vals) →
      ∃ w, Codeword.decode (truncateHash (H (.inl (digestInput r P root m e))).1) = some w ∧
        ∀ i : ChainIndex, vals i = chainValueH H P seed e i (w i).val
  | 0, _, _, _, h => by simp [otsSignFromWithHash] at h
  | attempts + 1, trial, r, vals, h => by
    simp only [otsSignFromWithHash, evalH_bind, evalH_messageDigestWithHash] at h
    split at h
    · rename_i w hw
      simp only [evalH_bind, evalH_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨w, hw, fun i => ?_⟩
      rw [evalH_sequenceFin]
      rfl
    · exact otsSignFrom_spec H P root e seed m base attempts (trial + 1) r vals h

section Pruned

variable [Pruning]

theorem signWithHash_spec (H : HashFun) (seed : MasterSeed) (e : LeafIndex) (m : Message)
    (sig : Signature)
    (h : evalH H (signWithHash (m := OracleComp SchemeHashSpec) (secretKeyOf H seed) e m) =
      some sig) :
    ∃ w, Codeword.decode (digestOf H (publicKeyOf H seed) e m sig.randomizer) = some w ∧
      (∀ i : ChainIndex, sig.chainValues i =
        chainValueH H (publicKeyOf H seed).parameter seed e i (w i).val) ∧
      sig.authenticationPath = pathH H (publicKeyOf H seed).parameter seed e ∧
      sig.leafIndex = e := by
  unfold signWithHash at h
  split at h
  · simp [evalH_pure] at h
  simp only [evalH_bind, otsSignWithHash] at h
  cases hots : evalH H (otsSignFromWithHash (m := OracleComp SchemeHashSpec)
      (secretKeyOf H seed).parameter (secretKeyOf H seed).root e (secretKeyOf H seed).seed m
      (evalH H (randomizerBaseWithHash (secretKeyOf H seed).prfKey (secretKeyOf H seed).parameter
        m e)) randomizerAttemptLimit 0) with
  | none => simp [hots] at h
  | some rv =>
    obtain ⟨r, vals⟩ := rv
    simp only [hots, evalH_bind, evalH_pure, Option.some.injEq] at h
    subst h
    obtain ⟨w, hw, hvals⟩ := otsSignFrom_spec H _ _ _ _ _ _ _ _ r vals hots
    exact ⟨w, hw, hvals, rfl, rfl⟩

/-! ## Tree walk, chain walk, and soundness -/

theorem treeFold_sound (H : HashFun) (seed : MasterSeed) (signed : List (SigningRequest × Signature))
    (log : List D) (e : LeafIndex) (path : Fin logLifetime → Digest) (leaf : Digest) :
    ∀ l (_hl : l ≤ logLifetime),
      (∀ x ∈ logH H (treeFoldWithHash (m := OracleComp SchemeHashSpec)
          (publicKeyOf H seed).parameter e path l leaf), x ∈ log) →
      evalH H (treeFoldWithHash (m := OracleComp SchemeHashSpec)
          (publicKeyOf H seed).parameter e path l leaf) =
        nodeH H (publicKeyOf H seed).parameter seed l (e.val / 2 ^ l) →
      Breaks H seed signed log ∨
        (keptHeight = 0 ∧ e.val = 1 ∧ leaf = surrogateH H (publicKeyOf H seed).parameter seed 0) ∨
        (¬(keptHeight = 0 ∧ e.val = 1) ∧ leaf = leafH H (publicKeyOf H seed).parameter seed e ∧
          ∀ j : Fin logLifetime, j.val < l →
            path j = pathH H (publicKeyOf H seed).parameter seed e j)
  | 0, _, _, hval => by
    simp only [treeFoldWithHash, foldPath, evalH_pure, pow_zero, Nat.div_one] at hval
    by_cases hs : keptHeight = 0 ∧ e.val = 1
    · rw [hs.2, nodeH_surrogate _ _ _ _ (by omega)] at hval
      exact Or.inr (Or.inl ⟨hs.1, hs.2, hval⟩)
    · rw [nodeH_zero _ _ _ _ hs] at hval
      exact Or.inr (Or.inr ⟨hs, hval, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
  | l + 1, hl, hlog, hval => by
    set P := (publicKeyOf H seed).parameter
    simp only [treeFoldWithHash, foldPath, evalH_bind, evalH_tweakableHashWithHash] at hval
    simp only [treeFoldWithHash, foldPath, logH_bind, logH_tweakableHashWithHash,
      List.mem_append, List.mem_singleton] at hlog
    set cur := evalH H (treeFoldWithHash (m := OracleComp SchemeHashSpec) P e path l leaf)
    set sib := if h : l < logLifetime then path ⟨l, h⟩ else 0
    set payload := if e.val.testBit l then nodePayload sib cur else nodePayload cur sib
    have hlt_e : e.val < 2 ^ logLifetime := by
      have := e.isLt; unfold lifetime at this; exact this
    have hjlt : e.val / 2 ^ (l + 1) < 2 ^ (logLifetime - (l + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hl]
      exact hlt_e
    by_cases hsur : keptHeight ≤ l + 1 ∧ e.val / 2 ^ (l + 1) = 1
    · -- the climb reaches node `1` of a level from `b` up: a hash output that is the surrogate
      have hz : l + 1 < logLifetime := by
        by_contra hc
        have : e.val / 2 ^ (l + 1) = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le hlt_e (Nat.pow_le_pow_right (by norm_num) (by omega)))
        omega
      have hplen : payload.length = 40 := by
        dsimp only [payload]
        split_ifs <;> simp [nodePayload_length]
      refine Or.inl (Breaks.surrogateHit (l + 1) (.node (l + 1) 1) payload
        ⟨hsur.1, Or.inl ⟨by omega, hz, rfl, hplen⟩⟩ ?_ ?_)
      · have h := hlog _ (Or.inr rfl)
        rwa [hsur.2] at h
      · rw [hsur.2, nodeH_surrogate _ _ _ _ hsur.1] at hval
        exact hval
    set honest := nodePayload
      (nodeH H P seed l (2 * (e.val / 2 ^ (l + 1))))
      (nodeH H P seed l (2 * (e.val / 2 ^ (l + 1)) + 1))
    by_cases hpay : payload = honest
    · have hbit : e.val / 2 ^ l = 2 * (e.val / 2 ^ (l + 1)) + if e.val.testBit l then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
        have hdm := Nat.div_add_mod (e.val / 2 ^ l) 2
        have hmod := Nat.mod_lt (e.val / 2 ^ l) (by omega : 0 < 2)
        split_ifs with h
        · have : (e.val / 2 ^ l) % 2 = 1 := of_decide_eq_true h
          omega
        · have : (e.val / 2 ^ l) % 2 ≠ 1 := fun hc => h (decide_eq_true hc)
          omega
      have hsibIdx : Nat.xor (e.val / 2 ^ l) 1 =
          2 * (e.val / 2 ^ (l + 1)) + if e.val.testBit l then 0 else 1 := by
        have hxor : ∀ k : ℕ, Nat.xor (2 * k) 1 = 2 * k + 1 ∧ Nat.xor (2 * k + 1) 1 = 2 * k := by
          intro k
          constructor
          · apply Nat.eq_of_testBit_eq; intro n
            change ((2 * k) ^^^ 1).testBit n = (2 * k + 1).testBit n
            rw [Nat.testBit_xor]
            cases n with
            | zero => simp [Nat.testBit_zero]
            | succ n =>
              simp [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega,
                show (2 * k) / 2 = k by omega]
          · apply Nat.eq_of_testBit_eq; intro n
            change ((2 * k + 1) ^^^ 1).testBit n = (2 * k).testBit n
            rw [Nat.testBit_xor]
            cases n with
            | zero => simp [Nat.testBit_zero]
            | succ n =>
              simp [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega,
                show (2 * k) / 2 = k by omega]
        rw [hbit]
        split_ifs
        · exact (hxor _).2
        · simpa using (hxor _).1
      have hcur_sib : cur = nodeH H P seed l (e.val / 2 ^ l) ∧
          sib = nodeH H P seed l (Nat.xor (e.val / 2 ^ l) 1) := by
        rw [hsibIdx, hbit]
        dsimp only [payload, honest] at hpay
        split_ifs at hpay ⊢
        · obtain ⟨h1, h2⟩ := nodePayload_inj hpay
          exact ⟨h2, h1⟩
        · obtain ⟨h1, h2⟩ := nodePayload_inj hpay
          exact ⟨h1, h2⟩
      rcases treeFold_sound H seed signed log e path leaf l (by omega)
          (fun x hx => hlog x (Or.inl hx)) hcur_sib.1 with hbrk | hsurr | ⟨hne0, hleaf, hprev⟩
      · exact Or.inl hbrk
      · exact Or.inr (Or.inl hsurr)
      · refine Or.inr (Or.inr ⟨hne0, hleaf, fun j hj => ?_⟩)
        by_cases hjl : j.val < l
        · exact hprev j hjl
        · have hjEq : j.val = l := by omega
          have hll : l < logLifetime := by omega
          have hsibEq : sib = path j := by
            have hfin : (⟨l, hll⟩ : Fin logLifetime) = j := Fin.ext hjEq.symm
            simp only [sib, hll, ↓reduceDIte, hfin]
          rw [← hsibEq, hcur_sib.2]
          unfold pathH treePathWithHash
          rw [evalH_sequenceFin]
          rw [hjEq]
          rfl
    · refine Or.inl (Breaks.hashed (.node (l + 1) (e.val / 2 ^ (l + 1))) honest payload
        (HonestInput.node ⟨l, by omega⟩ ⟨e.val / 2 ^ (l + 1), hjlt⟩ hsur) ?_ hpay
        (hlog _ (Or.inr rfl)) ?_)
      · dsimp only [payload, honest]
        split_ifs <;> simp [nodePayload_length]
      · rw [nodeH_succ _ _ _ _ _ hsur] at hval
        exact hval

theorem chainWalk_sound (H : HashFun) (seed : MasterSeed) (signed : List (SigningRequest × Signature))
    (log : List D) (e : LeafIndex) (i : ChainIndex) (start : ℕ) :
    ∀ steps (_hs : start + steps ≤ chainLength - 1) (v : Digest),
      (∀ x ∈ logH H (chainWalkWithHash (m := OracleComp SchemeHashSpec)
          (publicKeyOf H seed).parameter e i start steps v), x ∈ log) →
      evalH H (chainWalkWithHash (m := OracleComp SchemeHashSpec)
          (publicKeyOf H seed).parameter e i start steps v) =
        chainValueH H (publicKeyOf H seed).parameter seed e i (start + steps) →
      Breaks H seed signed log ∨
        v = chainValueH H (publicKeyOf H seed).parameter seed e i start
  | 0, _, v, _, hval => by
    simp only [chainWalkWithHash, walkChain, evalH_pure, Nat.add_zero] at hval
    exact Or.inr hval
  | steps + 1, hs, v, hlog, hval => by
    set P := (publicKeyOf H seed).parameter
    have hlt : start + steps < chainLength - 1 := by omega
    set st : ChainStep := ⟨start + steps, hlt⟩
    simp only [chainWalkWithHash, walkChain, evalH_bind, hlt, ↓reduceDIte,
      evalH_tweakableHashWithHash] at hval
    simp only [chainWalkWithHash, walkChain, logH_bind, hlt, ↓reduceDIte,
      logH_tweakableHashWithHash, List.mem_append, List.mem_singleton] at hlog
    set prev := evalH H (chainWalkWithHash (m := OracleComp SchemeHashSpec) P e i start steps v)
    by_cases hprev : prev = chainValueH H P seed e i (start + steps)
    · exact chainWalk_sound H seed signed log e i start steps (by omega) v
        (fun x hx => hlog x (Or.inl hx)) hprev
    · refine Or.inl (Breaks.hashed (.chain e i st)
        (littleEndianBytes 20 (chainValueH H P seed e i st.val))
        (littleEndianBytes 20 prev)
        (HonestInput.chain e i st)
        (by rw [littleEndianBytes20_length, littleEndianBytes20_length])
        (fun h => hprev (littleEndianBytes_inj 20 h))
        (hlog _ (Or.inr rfl)) ?_)
      have hsucc := chainValueH_succ H P seed e i st
      have hadd : start + (steps + 1) = st.val + 1 := by simp [st]; omega
      rw [hadd, hsucc] at hval
      exact hval

theorem chainWalk_first_query_mem (H : HashFun) (P : PublicParameter) (e : LeafIndex)
    (i : ChainIndex) (start : ℕ) :
    ∀ steps (_hpos : 0 < steps) (hlt : start < chainLength - 1) (v : Digest),
      Sum.inl (thInput P (hashDomainFields (.chain e i ⟨start, hlt⟩)) (littleEndianBytes 20 v)) ∈
        logH H (chainWalkWithHash (m := OracleComp SchemeHashSpec) P e i start steps v)
  | 0, hpos, _, _ => absurd hpos (Nat.lt_irrefl _)
  | 1, _, hlt, v => by
    simp only [chainWalkWithHash, walkChain, logH_bind, logH_pure, List.nil_append, Nat.add_zero,
      hlt, ↓reduceDIte, evalH_pure, logH_tweakableHashWithHash, List.mem_singleton]
  | steps + 2, _, hlt, v => by
    unfold chainWalkWithHash
    rw [walkChain.eq_2, logH_bind, List.mem_append]
    exact Or.inl (chainWalk_first_query_mem H P e i start (steps + 1) (by omega) hlt v)

/-- **Soundness for one key.** If a forgery `(e, m, sig)` verifies under `publicKeyOf H seed`, the
listed signatures are the signer's (`Signed`), no leaf index was requested twice in `signed`, the
forgery is not among `signed`, and the verifier's queries are in `log`, then `Breaks H seed signed
log` holds. -/
theorem soundness (H : HashFun) (seed : MasterSeed)
    (signed : List (SigningRequest × Signature)) (log : List D)
    (e : LeafIndex) (m : Message) (sig : Signature)
    (hsigned : Signed H seed signed)
    (hnodup : (signed.map fun entry => entry.1.leafIndex).Nodup)
    (hfresh : ¬∃ entry ∈ signed, entry.1 = ⟨e, m⟩ ∧ entry.2 = sig)
    (he : sig.leafIndex = e)
    (hlog : ∀ x ∈ logH H (verifyWithHash (m := OracleComp SchemeHashSpec)
      (publicKeyOf H seed) m sig), x ∈ log)
    (hver : evalH H (verifyWithHash (m := OracleComp SchemeHashSpec)
      (publicKeyOf H seed) m sig) = true) :
    Breaks H seed signed log := by
  set pk := publicKeyOf H seed
  have hrootEq : pk.root = nodeH H pk.parameter seed logLifetime 0 := rfl
  simp only [verifyWithHash, he, otsLeafWithHash, evalH_bind, evalH_messageDigestWithHash] at hver
  cases hdec : Codeword.decode (truncateHash (H (.inl (digestInput sig.randomizer pk.parameter
      pk.root m e))).1) with
  | none => simp [hdec] at hver
  | some w =>
    simp only [hdec, evalH_bind, evalH_pure, decide_eq_true_eq] at hver
    simp only [verifyWithHash, he, otsLeafWithHash, logH_bind, logH_messageDigestWithHash,
      evalH_messageDigestWithHash, hdec, evalH_bind, evalH_pure, logH_pure, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hlog
    set ends := evalH H (sequenceFin fun i : ChainIndex =>
      recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter e i (w i)
        (sig.chainValues i))
    set leaf := evalH H (leafHashWithHash (m := OracleComp SchemeHashSpec) pk.parameter e ends)
    have hdiv : e.val / 2 ^ logLifetime = 0 := by
      have := e.isLt; unfold lifetime at this; exact Nat.div_eq_of_lt this
    have hfoldVal : evalH H (treeFoldWithHash (m := OracleComp SchemeHashSpec) pk.parameter e
        sig.authenticationPath logLifetime leaf) =
        nodeH H pk.parameter seed logLifetime (e.val / 2 ^ logLifetime) := by
      rw [hdiv, ← hrootEq]; exact hver
    rcases treeFold_sound H seed signed log e sig.authenticationPath leaf logLifetime le_rfl
        (fun x hx => hlog x (Or.inr (Or.inr hx))) hfoldVal with
      hbrk | ⟨hb0, he1, hsurr⟩ | ⟨hne0, hleaf, hpath⟩
    · exact hbrk
    · -- the leaf at `1` of a key of `b = 0` is the surrogate of level `0`
      have he : e = ⟨1, by unfold lifetime logLifetime; norm_num⟩ := Fin.ext he1
      subst he
      refine Breaks.surrogateHit 0 (.leaf _) (digestsPayload ends)
        ⟨by omega, Or.inr ⟨rfl, rfl, by rw [digestsPayload_length']; unfold chainCount; rfl⟩⟩
        (hlog _ (Or.inr (Or.inl (Or.inr ?_)))) ?_
      · simp [leafHashWithHash, logH_tweakableHashWithHash, pk]
      · have hl : leaf = truncateHash (H (.inl (thInput pk.parameter
            (hashDomainFields (.leaf ⟨1, by unfold lifetime logLifetime; norm_num⟩))
            (digestsPayload ends)))).1 := by
          simp [leaf, leafHashWithHash, evalH_tweakableHashWithHash]
        rw [← hl, hsurr]
    · -- Leaf check
      set honestEnds := fun i : ChainIndex => chainValueH H pk.parameter seed e i (chainLength - 1)
      by_cases hends : ends = honestEnds
      · -- Chain check for each chain `i`
        have hchain_all : Breaks H seed signed log ∨
            ∀ i : ChainIndex, sig.chainValues i =
              chainValueH H pk.parameter seed e i (w i).val := by
          by_cases hex : ∃ i : ChainIndex, sig.chainValues i ≠
              chainValueH H pk.parameter seed e i (w i).val
          · obtain ⟨i, hi⟩ := hex
            have hsteps : (w i).val + (chainLength - 1 - (w i).val) = chainLength - 1 := by
              have := (w i).isLt; omega
            have hval_i : evalH H (recoverChainWithHash (m := OracleComp SchemeHashSpec)
                pk.parameter e i (w i) (sig.chainValues i)) =
                chainValueH H pk.parameter seed e i ((w i).val + (chainLength - 1 - (w i).val)) := by
              rw [hsteps]
              have h1 := congrFun hends i
              dsimp only [ends, honestEnds] at h1
              rw [evalH_sequenceFin] at h1
              exact h1
            have hlog_i : ∀ x ∈ logH H (recoverChainWithHash (m := OracleComp SchemeHashSpec)
                pk.parameter e i (w i) (sig.chainValues i)), x ∈ log := fun x hx =>
              hlog x (Or.inr (Or.inl (Or.inl (logH_sequenceFin_subset H _ i hx))))
            rcases chainWalk_sound H seed signed log e i (w i).val (chainLength - 1 - (w i).val)
                (by omega) (sig.chainValues i) hlog_i hval_i with hbrk | heq
            · exact Or.inl hbrk
            · exact absurd heq hi
          · push Not at hex; exact Or.inr hex
        rcases hchain_all with hbrk | hvals
        · exact hbrk
        · have hwValid : digitSum w = targetSum := by
            unfold Codeword.decode at hdec
            split at hdec
            · rename_i hv
              cases hdec; exact hv
            · cases hdec
          have hlog_chain : ∀ (i : ChainIndex) (hlt : (w i).val < chainLength - 1),
              Sum.inl (thInput pk.parameter (hashDomainFields (.chain e i ⟨(w i).val, hlt⟩))
                (littleEndianBytes 20 (chainValueH H pk.parameter seed e i (w i).val))) ∈ log := by
            intro i hlt
            rw [← hvals i]
            exact hlog _ (Or.inr (Or.inl (Or.inl (logH_sequenceFin_subset H _ i
              (chainWalk_first_query_mem H pk.parameter e i (w i).val
                (chainLength - 1 - (w i).val) (by omega) hlt (sig.chainValues i))))))
          by_cases hused : ∃ entry ∈ signed, entry.1.leafIndex = e
          · obtain ⟨entry, hentry, heEq⟩ := hused
            have huniq : ∀ entry' ∈ signed, entry'.1.leafIndex = e → entry' = entry := by
              have hnodup_inj : ∀ (l : List (SigningRequest × Signature)),
                  (l.map fun x => x.1.leafIndex).Nodup →
                  ∀ a ∈ l, ∀ b ∈ l, a.1.leafIndex = b.1.leafIndex → a = b := by
                intro l hl
                induction l with
                | nil => intro _ ha; cases ha
                | cons x l ih =>
                  rw [List.map_cons, List.nodup_cons] at hl
                  intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                  · rfl
                  · exact absurd (List.mem_map.mpr ⟨b, hb', hab.symm⟩) hl.1
                  · exact absurd (List.mem_map.mpr ⟨a, ha', hab⟩) hl.1
                  · exact ih hl.2 a ha' b hb' hab
              intro entry' hentry' heEq'
              exact hnodup_inj signed hnodup entry' hentry' entry hentry (heEq'.trans heEq.symm)
            obtain ⟨ws, hws, hvals_s, hpath_s, hidx_s⟩ :=
              signWithHash_spec H seed entry.1.leafIndex entry.1.message entry.2
                (hsigned entry hentry)
            have hwsValid : digitSum ws = targetSum := by
              unfold Codeword.decode at hws
              split at hws
              · rename_i hv; cases hws; exact hv
              · cases hws
            by_cases hwEq : w = ws
            · -- Same codeword ⇒ same digest ⇒ must differ in `(m, r)`
              have hdEq : digestOf H pk e m sig.randomizer =
                  digestOf H pk e entry.1.message entry.2.randomizer := by
                have h1 : digestDigits (digestOf H pk e m sig.randomizer) = w := by
                  unfold Codeword.decode at hdec; split at hdec
                  · cases hdec; rfl
                  · cases hdec
                have h2 : digestDigits (digestOf H pk e entry.1.message entry.2.randomizer) = ws := by
                  rw [← heEq]
                  unfold Codeword.decode at hws; split at hws
                  · cases hws; rfl
                  · cases hws
                exact digestDigits_injective (h1.trans (hwEq.trans h2.symm))
              have hne_mr : (m, sig.randomizer) ≠ (entry.1.message, entry.2.randomizer) := by
                intro hmr
                obtain ⟨hm, hr⟩ := Prod.mk.inj hmr
                apply hfresh
                refine ⟨entry, hentry, ?_, ?_⟩
                · rcases entry with ⟨⟨e', m'⟩, sig'⟩
                  simp only at heEq hm
                  subst heEq hm; rfl
                · rcases sig with ⟨i, r, cv, ap⟩
                  rcases entry with ⟨⟨e', m'⟩, ⟨i', r', cv', ap'⟩⟩
                  simp only at heEq hm hr hvals hvals_s hpath hpath_s hidx_s he
                  subst heEq hr he hidx_s
                  have hcv : cv = cv' := funext fun i => by rw [hvals i, hvals_s i, hwEq]
                  have hap : ap = ap' := funext fun j => by rw [hpath j j.isLt, hpath_s]
                  rw [hcv, hap]
              exact Breaks.digestCollision entry hentry m sig.randomizer hne_mr
                (heEq ▸ hlog _ (Or.inl rfl)) (heEq ▸ hdEq)
            · obtain ⟨i, hi⟩ := exists_digit_lt_of_ne_valid hwValid hwsValid hwEq
              have hlt : (w i).val < chainLength - 1 := by
                have := (ws i).isLt; omega
              refine Breaks.hiddenChain e i ⟨(w i).val, hlt⟩ ?_ (hlog_chain i hlt)
              intro entry' hentry' heEq'
              have := huniq entry' hentry' heEq'
              subst this
              exact ⟨ws, heEq ▸ hws, hi⟩
          · obtain ⟨i, hlt⟩ := exists_digit_lt_of_valid hwValid
            refine Breaks.hiddenChain e i ⟨(w i).val, hlt⟩
              (fun entry hentry heEq => absurd ⟨entry, hentry, heEq⟩ hused) (hlog_chain i hlt)
      · refine Breaks.hashed (.leaf e) (digestsPayload honestEnds) (digestsPayload ends)
          (HonestInput.leaf e hne0)
          (by rw [digestsPayload_length', digestsPayload_length'])
          (fun h => hends (digestsPayload_inj h))
          (hlog _ (Or.inr (Or.inl (Or.inr ?_))))
          ?_
        · simp [leafHashWithHash, logH_tweakableHashWithHash, pk]
        · have hl : leaf = truncateHash (H (.inl (thInput pk.parameter (hashDomainFields (.leaf e))
              (digestsPayload ends)))).1 := by
            simp [leaf, leafHashWithHash, evalH_tweakableHashWithHash]
          rw [← hl, hleaf]
          simp [leafH, leafHashWithHash, honestEnds, evalH_tweakableHashWithHash, pk]

end Pruned

/-! ## The verifier makes at most 114 hash calls -/

theorem logH_walkChain_length {S : ℕ} (H : HashFun)
    (step : Fin S → Digest → OracleComp SchemeHashSpec Digest)
    (hstep : ∀ t v, (logH H (step t v)).length = 1) (start : ℕ) :
    ∀ steps v, (logH H (walkChain step start steps v)).length ≤ steps
  | 0, _ => by simp [walkChain]
  | k + 1, v => by
    simp only [walkChain, logH_bind, List.length_append]
    have ih := logH_walkChain_length H step hstep start k v
    split
    · rw [hstep]; omega
    · simp only [logH_pure, List.length_nil]; omega

theorem logH_foldPath_length (H : HashFun)
    (node : ℕ → ℕ → HashInput → OracleComp SchemeHashSpec Digest)
    (hnode : ∀ l j x, (logH H (node l j x)).length = 1) (idx : ℕ) (sib : ℕ → Digest) :
    ∀ levels v, (logH H (foldPath node idx sib levels v)).length = levels
  | 0, _ => by simp [foldPath]
  | l + 1, v => by
    simp only [foldPath, logH_bind, List.length_append, hnode,
      logH_foldPath_length H node hnode idx sib l v]

/-- **The verifier makes at most `114` hash calls** (`1` digest + `80` chain steps + `1` leaf +
`32` Merkle nodes). -/
theorem verifyWithHash_logH_length (H : HashFun) (pk : PublicKey) (m : Message)
    (sig : Signature) :
    (logH H (verifyWithHash (m := OracleComp SchemeHashSpec) pk m sig)).length ≤ 114 := by
  simp only [verifyWithHash, otsLeafWithHash, logH_bind, logH_messageDigestWithHash,
    evalH_messageDigestWithHash]
  generalize sig.leafIndex = e
  cases hdec : Codeword.decode (truncateHash (H (.inl (digestInput sig.randomizer pk.parameter
      pk.root m e))).1) with
  | none =>
    simp only [evalH_bind, evalH_messageDigestWithHash, hdec, evalH_pure, logH_pure,
      List.append_nil, List.length_singleton]
    omega
  | some w =>
    have hwValid : ∑ i : ChainIndex, (w i).val = targetSum := by
      unfold Codeword.decode at hdec
      split at hdec
      · rename_i hv; cases hdec; simpa [Codeword.Valid, digitSum] using hv
      · cases hdec
    simp only [logH_bind, logH_pure, List.append_nil, List.length_append, List.length_singleton,
      evalH_bind, evalH_messageDigestWithHash, hdec, evalH_pure, logH_tweakableHashWithHash,
      leafHashWithHash]
    have hchains : (logH H (sequenceFin fun chainIdx : ChainIndex =>
        recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter e chainIdx (w chainIdx)
          (sig.chainValues chainIdx))).length ≤ 80 := by
      rw [logH_sequenceFin_length]
      have hle : ∑ i : ChainIndex, (logH H (recoverChainWithHash (m := OracleComp SchemeHashSpec)
          pk.parameter e i (w i) (sig.chainValues i))).length ≤
          ∑ i : ChainIndex, (chainLength - 1 - (w i).val) :=
        Finset.sum_le_sum fun i _ =>
          logH_walkChain_length H _ (fun _ _ => by rw [logH_tweakableHashWithHash]; rfl) _ _ _
      have hsum : ∑ i : ChainIndex, (chainLength - 1 - (w i).val) =
          chainCount * (chainLength - 1) - targetSum := by
        have hadd : (∑ i : ChainIndex, (chainLength - 1 - (w i).val)) +
            ∑ i : ChainIndex, (w i).val = ∑ _i : ChainIndex, (chainLength - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := (w i).isLt; omega
        rw [hwValid] at hadd
        have hconst : ∑ _i : ChainIndex, (chainLength - 1) = chainCount * (chainLength - 1) := by
          simp [chainCount]
        omega
      refine hle.trans (hsum.le.trans ?_)
      simp [chainCount, chainLength, winternitzBits, targetSum]
    have htree : (logH H (treeFoldWithHash (m := OracleComp SchemeHashSpec) pk.parameter e
        sig.authenticationPath logLifetime
          (evalH H (tweakableHashWithHash (m := OracleComp SchemeHashSpec) pk.parameter (.leaf e)
            (digestsPayload (evalH H (sequenceFin fun i : ChainIndex =>
              recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter e i (w i)
                (sig.chainValues i)))))))).length = logLifetime :=
      logH_foldPath_length H _ (fun _ _ _ => by rw [logH_tweakableHashWithHash]; rfl) _ _ _ _
    have hll : logLifetime = 32 := by unfold logLifetime; rfl
    rw [htree, hll]
    have hchains' : (logH H (sequenceFin fun chainIdx =>
        recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter e chainIdx (w chainIdx)
          (sig.chainValues chainIdx))).length ≤ 80 := hchains
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right hchains' 1) 1) (le_refl 32)

end leanXMSS.MultiUser.Core

end
