module

public import Proof.Spec.BridgeSign

@[expose] public section

/-!
# Verification, spec and proofs

Under a fixed permutation the spec's verifier, on the encodings of a proofs' public key, message
and signature, returns what the proofs' verifier returns (`runFixed_verify_enc`); every string of
`SIG` bytes is the encoding of its decoding (`encSignature_decSignature`), and the spec's verifier
rejects every other length (`verify_length`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-! ## The layout of a signature -/

theorem flatMap_encDigest_length {n : ℕ} (f : Fin n → Digest) :
    ((List.ofFn f).flatMap encDigest).length = n * N := by
  simp [List.length_flatMap, encDigest_length, List.sum_ofFn]

theorem chunks_flatMap_encDigest {n : ℕ} (f : Fin n → Digest) :
    chunks ((List.ofFn f).flatMap encDigest) N = (List.ofFn f).map encDigest :=
  toChunks_flatMap N (by decide) encDigest encDigest_length _

theorem encSignature_length (sig : Generic.Signature) : (encSignature sig).length = SIG := by
  simp only [encSignature, List.length_append, le_length, encRandomizer_length,
    flatMap_encDigest_length]
  rfl

theorem take_encSignature (sig : Generic.Signature) : (encSignature sig).take 4 = be 4 sig.leafIndex.val := by
  simp only [encSignature, List.append_assoc]
  exact List.take_left' (be_length _ _)

theorem drop_encSignature (sig : Generic.Signature) :
    (encSignature sig).drop 4 = encRandomizer sig.randomizer ++
      ((List.ofFn sig.chainValues).flatMap encDigest ++
        (List.ofFn sig.authenticationPath).flatMap encDigest) := by
  simp only [encSignature, List.append_assoc]
  exact List.drop_left' (be_length _ _)

theorem randomizer_encSignature (sig : Generic.Signature) :
    ((encSignature sig).drop 4).take N = encRandomizer sig.randomizer := by
  rw [drop_encSignature]
  exact List.take_left' (encRandomizer_length _)

theorem values_encSignature (sig : Generic.Signature) :
    ((encSignature sig).drop (4 + N)).take (V * N) = (List.ofFn sig.chainValues).flatMap encDigest := by
  rw [← List.drop_drop, drop_encSignature, List.drop_left' (encRandomizer_length _)]
  exact List.take_left' (flatMap_encDigest_length _)

theorem path_encSignature (sig : Generic.Signature) :
    (encSignature sig).drop (4 + N + V * N) = (List.ofFn sig.authenticationPath).flatMap encDigest := by
  rw [← List.drop_drop, ← List.drop_drop, drop_encSignature,
    List.drop_left' (encRandomizer_length _)]
  exact List.drop_left' (flatMap_encDigest_length _)

theorem toNat_take_encSignature (sig : Generic.Signature) :
    toNat ((encSignature sig).take 4) = sig.leafIndex.val := by
  rw [take_encSignature, toNat_be, Nat.mod_eq_of_lt]
  exact sig.leafIndex.isLt.trans_le (by decide)

/-! ## Verification -/

theorem encDigest_beq (a b : Digest) : (encDigest a == encDigest b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact encDigest_injective.eq_iff

theorem runFixed_ends (P : Digest) (key : LeafIndex) (d : Digest) (cv : ChainIndex → Digest) :
    runFixed σ (((List.ofFn cv).map encDigest).zipIdx.mapM fun (value, i) ↦
        chain (encDigest P) key.val i value ((digitList d).getD i 0) (W - 1)) =
      (List.ofFn fun ci ↦ recoverChain (m := Id) (idπ σ) P key ci (digestDigits d ci) (cv ci)).map
        encDigest := by
  have hd : ∀ ci : ChainIndex, (digestDigits d ci : WinternitzDigit).val ≤ 3 := fun ci ↦ by
    have : (digestDigits d ci : WinternitzDigit).val < 4 := (digestDigits d ci).isLt
    omega
  exact runFixed_walks σ P key cv (fun i ↦ (digitList d).getD i 0) (fun _ ↦ W - 1)
    (fun ci ↦ chainLength - 1 - (digestDigits d ci : WinternitzDigit).val)
    (fun ci ↦ by rw [getD_digitList]; show 3 = _ + (3 - _); have := hd ci; omega)
    (fun _ ↦ le_rfl)

theorem runFixed_leaf (P : Digest) (key : LeafIndex) (f : ChainIndex → Digest) :
    runFixed σ (th (encDigest P) (adrs WOTS_PK key.val) ((List.ofFn f).map encDigest).flatten) =
      encDigest (leafHash (idπ σ) P key f) := by
  rw [adrs_eq, flatten_map_encDigest, runFixed_th_enc]
  rfl

theorem runFixed_climb_path (P : Digest) (key : LeafIndex) (path : Fin logLifetime → Digest)
    (v : Digest) :
    runFixed σ (climb (treeNode (encDigest P)) (encDigest v) key.val ((List.ofFn path).map encDigest)) =
      encDigest (treeFold (m := Id) (idπ σ) P key path logLifetime v) := by
  rw [ofFn_map_eq_range path encDigest 0]
  exact runFixed_climb σ P key.val _ v logLifetime

/-- **Verification**: under a fixed permutation the spec's verifier on encodings is the proofs'
verifier. -/
theorem runFixed_verify_enc (pk : PublicKey) (msg : Message) (sig : Generic.Signature) :
    runFixed σ (verify (encPublicKey pk) (encMessage msg) (encSignature sig)) =
      Verification.verify (m := Id) (idπ σ) pk msg sig := by
  have hcond : ¬((encPublicKey pk).length ≠ 2 * N ∨ (encMessage msg).length ≠ MSG_LEN ∨
      (encSignature sig).length ≠ SIG) := by
    simp only [encPublicKey, List.length_append, encDigest_length, encMessage, le_length,
      encSignature_length]
    decide
  have hP : (encPublicKey pk).take N = encDigest pk.parameter := List.take_left' (encDigest_length _)
  have hroot : (encPublicKey pk).drop N = encDigest pk.root := List.drop_left' (encDigest_length _)
  rw [verify, ite_eq_right hcond]
  simp only [runFixed_bind, hP, hroot, toNat_take_encSignature, randomizer_encSignature,
    values_encSignature, chunks_flatMap_encDigest, path_encSignature, wotsPkFromSig,
    runFixed_digits]
  simp only [Verification.verify, otsLeaf, id_bind]
  unfold Codeword.decode
  by_cases hv : Codeword.Valid (messageDigest (m := Id) (idπ σ) pk.parameter pk.root sig.leafIndex msg
    sig.randomizer)
  · have hv' : ¬(digitList (messageDigest (m := Id) (idπ σ) pk.parameter pk.root sig.leafIndex msg
        sig.randomizer)).sum ≠ T := fun h ↦ h ((valid_iff _).mpr hv)
    rw [ite_eq_right hv', ite_eq_left hv]
    simp only [runFixed_bind, runFixed_pure, runFixed_map, runFixed_ends, id_pure, sequenceFin_id]
    rw [runFixed_leaf, runFixed_climb_path, encDigest_beq]
  · have hv' : (digitList (messageDigest (m := Id) (idπ σ) pk.parameter pk.root sig.leafIndex msg
        sig.randomizer)).sum ≠ T := fun h ↦ hv ((valid_iff _).mp h)
    rw [ite_eq_left hv', ite_eq_right hv]
    simp
    rfl

end leanXMSS.Spec
