module

public import Proof.Spec.Decode
public import Proof.Spec.Transport
public import Proof.Pruned.Generic

@[expose] public section

/-!
# The spec is the proofs' scheme in the byte encoding

The scheme of `Scheme/Spec.lean` is the proofs' pruned scheme `Pruned.xmssScheme r` in the byte
encoding (`encoding`): under every fixed permutation key generation, signing and verification
compute the same values, encoded. So security carries over (`Rpm.stronglyUnforgeable_of_scaled`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig Generic Generic.Verification Generic.KeyGenerationAndSigning Transfer

theorem answers_permutationImpl (σ : Equiv.Perm KeccakState) : Answers σ (permutationImpl σ) :=
  fun _ ↦ rfl

/-- Under a fixed permutation the spec's verifier accepts a byte forgery against the encoding of a
proofs' public key exactly when the proofs' verifier accepts its decoding, and the decoding encodes
back to it. -/
theorem verify_decode (σ : Equiv.Perm KeccakState) (pk : PublicKey) (e : Fin (2 ^ H))
    (m : Vector UInt8 MSG_LEN) (sig : Bytes)
    (h : runFixed σ (verify (encPublicKey pk) e m.toList sig) = true) :
    Verification.verify (m := Id) (idπ σ) pk (decIndex e) (decMessage m) (decSignature sig) = true ∧
      encSignature (decSignature sig) = sig := by
  have hsig := encSignature_decSignature (verify_length σ _ _ _ _ h)
  refine ⟨?_, hsig⟩
  rw [← runFixed_verify_enc, encMessage_decMessage, hsig]
  exact h

/-! ## Fixed-permutation execution of `Pruned.keygenRange` and `Pruned.signRange` -/

theorem runFixed_deriveKeysRange (σ : Equiv.Perm KeccakState) (r : LeafRange) (s : MasterSeed) :
    runFixed σ (Pruned.deriveKeysRange queryPermutation r s) =
      Pruned.deriveKeysRange (m := Id) (idπ σ) r s := by
  simp only [Pruned.deriveKeysRange, runFixed_bind, runFixed_pure, runFixed_xofHash]
  rfl

theorem runFixed_surrogateNode (σ : Equiv.Perm KeccakState) (P : PublicParameter) (z j : ℕ)
    (s : MasterSeed) :
    runFixed σ (Pruned.surrogateNode queryPermutation P z j s) =
      Pruned.surrogateNode (m := Id) (idπ σ) P z j s := by
  simp only [Pruned.surrogateNode, runFixed_bind, runFixed_pure, runFixed_xofHash]
  rfl

theorem runFixed_treeNodeRange (σ : Equiv.Perm KeccakState) (r : LeafRange) (P : PublicParameter)
    (s : MasterSeed) :
    ∀ z j, runFixed σ (Pruned.treeNodeRange queryPermutation r P s z j) =
      Pruned.treeNodeRange (m := Id) (idπ σ) r P s z j
  | 0, j => by
      simp only [Pruned.treeNodeRange]
      split_ifs
      · simp only [runFixed_bind, runFixed_oneTimePublicKey, leafHash, tweakableHash, runFixed_th]
        rfl
      · exact runFixed_surrogateNode σ P 0 j s
  | z + 1, j => by
      simp only [Pruned.treeNodeRange]
      split_ifs
      · simp only [runFixed_bind, runFixed_treeNodeRange σ r P s z, tweakableHash, runFixed_th]
        rfl
      · exact runFixed_surrogateNode σ P (z + 1) j s

theorem runFixed_treePathRange (σ : Equiv.Perm KeccakState) (r : LeafRange) (P : PublicParameter)
    (s : MasterSeed) (key : LeafIndex) :
    runFixed σ (Pruned.treePathRange queryPermutation r P s key) =
      Pruned.treePathRange (m := Id) (idπ σ) r P s key := by
  simp only [Pruned.treePathRange, runFixed_sequenceFin, runFixed_treeNodeRange]

theorem runFixed_keygenRange (σ : Equiv.Perm KeccakState) (r : LeafRange) (s : MasterSeed) :
    runFixed σ (Pruned.keygenRange queryPermutation r s) =
      Pruned.keygenRange (m := Id) (idπ σ) r s := by
  simp only [Pruned.keygenRange, runFixed_bind, runFixed_pure, runFixed_deriveKeysRange,
    runFixed_treeNodeRange]
  rfl

theorem runFixed_signRange (σ : Equiv.Perm KeccakState) (r : LeafRange) (sk : Generic.SecretKey)
    (key : LeafIndex) (m : Message) :
    runFixed σ (Pruned.signRange queryPermutation r sk key m) =
      Pruned.signRange (m := Id) (idπ σ) r sk key m := by
  simp only [Pruned.signRange, runFixed_bind, runFixed_otsSign]
  rcases otsSign (m := Id) (idπ σ) sk.parameter sk.prfKey sk.root key sk.seed m with _ | ⟨rv, vals⟩
  · rfl
  · simp only [runFixed_bind, runFixed_pure, runFixed_treePathRange]
    rfl

theorem fixed_deriveKeysRange {σ : Equiv.Perm KeccakState}
    {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl) (r : LeafRange)
    (s : MasterSeed) :
    Fixed σ impl (Pruned.deriveKeysRange queryPermutation r s) :=
  .bind (fixed_xofHash h _ _) fun _ ↦ .pure _

theorem fixed_surrogateNode {σ : Equiv.Perm KeccakState}
    {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl) (P : PublicParameter)
    (z j : ℕ) (s : MasterSeed) :
    Fixed σ impl (Pruned.surrogateNode queryPermutation P z j s) :=
  .bind (fixed_xofHash h _ _) fun _ ↦ .pure _

theorem fixed_treeNodeRange {σ : Equiv.Perm KeccakState}
    {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl) (r : LeafRange)
    (P : PublicParameter) (s : MasterSeed) :
    ∀ z j, Fixed σ impl (Pruned.treeNodeRange queryPermutation r P s z j)
  | 0, j => by
      simp only [Pruned.treeNodeRange]
      split_ifs
      · exact .bind (.bind (fixed_otsSecrets h _ _ _) fun _ ↦
          .sequenceFin fun _ ↦ fixed_chainWalk h _ _ _ _ _ _) fun _ ↦ fixed_xth h _ _ _
      · exact fixed_surrogateNode h P 0 j s
  | z + 1, j => by
      simp only [Pruned.treeNodeRange]
      split_ifs
      · exact .bind (fixed_treeNodeRange h r P s z _) fun _ ↦
          .bind (fixed_treeNodeRange h r P s z _) fun _ ↦ fixed_xth h _ _ _
      · exact fixed_surrogateNode h P (z + 1) j s

theorem fixed_keygenRange {σ : Equiv.Perm KeccakState}
    {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl) (r : LeafRange)
    (s : MasterSeed) :
    Fixed σ impl (Pruned.keygenRange queryPermutation r s) :=
  .bind (fixed_deriveKeysRange h r s) fun kp ↦
    .bind (fixed_treeNodeRange h r kp.1 s _ _) fun _ ↦ .pure _

theorem fixed_signRange {σ : Equiv.Perm KeccakState}
    {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl) (r : LeafRange)
    (sk : Generic.SecretKey) (key : LeafIndex) (m : Message) :
    Fixed σ impl (Pruned.signRange queryPermutation r sk key m) := by
  refine .bind (.bind (.bind (fixed_keccakHash h _) fun _ ↦ .pure _) fun _ ↦
    fixed_otsSignFrom h _ _ _ _ _ _ _ _) fun opt ↦ ?_
  cases opt with
  | none => exact .pure _
  | some _ =>
      exact .bind (.sequenceFin fun l ↦ fixed_treeNodeRange h r _ _ l.val _) fun _ ↦ .pure _

/-- **The byte encoding**: `Scheme/Spec.lean`'s pruned leanXMSS is the proofs' pruned leanXMSS,
encoded. -/
noncomputable def encoding : Encoding Pruned.xmssScheme scheme where
  seed := decSeed
  range := id
  publicKey := encPublicKey
  index := decIndex
  message := decMessage
  response := Option.map encSignature
  signature := decSignature
  index_injective := decIndex_injective
  message_injective := decMessage_injective
  seed_uniform := decSeed_uniform
  keysOld σ s r :=
    let p := Pruned.keygenRange (m := Id) (idπ σ) r s
    (p.1, (r, p.2))
  signOld σ sk i m :=
    if Pruned.ActiveLeaf sk.1 i then Pruned.signRange (m := Id) (idπ σ) sk.1 sk.2 i m else none
  verifyOld σ pk i m s := Verification.verify (m := Id) (idπ σ) pk i m s
  keysNew σ s r := runFixed σ (keygen s.toList r.first r.last)
  signNew σ sk i m := runFixed σ (sign sk i.val m.toList)
  verifyNew σ pk i m s := runFixed σ (verify pk i.val m.toList s)
  keysOld_eq σ s r := by
    dsimp only [Pruned.xmssScheme]
    rw [simulateQ_map, fixed_keygenRange (answers_permutationImpl σ) r s, map_pure,
      runFixed_keygenRange]
  signOld_eq σ sk i m := by
    dsimp only [Pruned.xmssScheme]
    split_ifs
    · rw [← runFixed_signRange]
      exact fixed_signRange (answers_permutationImpl σ) sk.1 sk.2 i m
    · exact simulateQ_pure _ _
  verifyOld_eq σ pk i m s := by
    rw [← runFixed_verify]
    exact fixed_xverify (answers_permutationImpl σ) pk i m s
  keysNew_eq σ s r := fixed_keygen (answers_permutationImpl σ) _ _ _
  signNew_eq σ sk i m := fixed_sign (answers_permutationImpl σ) _ _ _
  verifyNew_eq σ pk i m s := fixed_verify (answers_permutationImpl σ) _ _ _ _
  publicKey_eq σ s r := by rw [runFixed_keygen]; rfl
  sign_eq σ s r i m := by
    dsimp only
    rw [runFixed_keygen, ← encMessage_decMessage m]
    split_ifs with hact
    · exact runFixed_sign_enc σ r _ ⟨decIndex i, hact⟩ (decMessage m)
    · dsimp only
      have hout : (encMessage (decMessage m)).length ≠ MSG_LEN ∨
          i.val < (encSecretKey σ r (Pruned.keygenRange (m := Id) (idπ σ) r (decSeed s)).2).first ∨
          (encSecretKey σ r (Pruned.keygenRange (m := Id) (idπ σ) r (decSeed s)).2).last < i.val ∨
          2 ^ H ≤ i.val := by
        simp only [Pruned.ActiveLeaf, not_and_or, not_le] at hact
        simp only [encSecretKey]
        rcases hact with hlt | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (Or.inl hgt))
      rw [sign, ite_eq_left hout, runFixed_pure]
      rfl
  verify_wins σ pk i m s h := by
    obtain ⟨hv, hsig⟩ := verify_decode σ pk i m s h
    exact ⟨hv, by rw [Option.map_some, hsig]⟩

/-- **Security transport**: a bound on the proofs' pruned scheme is a bound on the scheme of
`Scheme/Spec.lean`. -/
theorem stronglyUnforgeableOnPaths_of_xmss {slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths Pruned.xmssScheme slack securityBits) :
    StronglyUnforgeableOnPaths scheme slack securityBits :=
  encoding.stronglyUnforgeableOnPaths h

end leanXMSS.Spec
