module

public import Proof.Spec.Decode
public import Proof.Spec.Transport
public import Proof.Generic.RpmScheme

@[expose] public section

/-!
# The spec is the proofs' scheme in the byte encoding

The scheme of `Scheme/Spec.lean` pruned to the leaf indices below `2^b` is the proofs' scheme
`Rpm.xmssScheme` of that pruning (`pruning b`) in the byte encoding (`encoding`): under every fixed permutation key generation, signing and verification compute the
same values, encoded. So security carries over (`stronglyUnforgeableOnPaths_of_xmss`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig Generic Generic.Verification Generic.KeyGenerationAndSigning Rpm Transfer

theorem answers_permutationImpl (σ : Equiv.Perm KeccakState) : Answers σ (permutationImpl σ) :=
  fun _ ↦ rfl

/-- Under a fixed permutation the spec's verifier accepts a byte forgery against the encoding of a
proofs' public key exactly when the proofs' verifier accepts its decoding, and the decoding encodes
back to it. -/
theorem verify_decode (σ : Equiv.Perm KeccakState) (pk : PublicKey) (m : Vector UInt8 MSG_LEN)
    (sig : Bytes) (h : runFixed σ (verify (encPublicKey pk) m.toList sig) = true) :
    Verification.verify (m := Id) (idπ σ) pk (decMessage m) (decSignature sig) = true ∧
      encSignature (decSignature sig) = sig := by
  have hsig := encSignature_decSignature (verify_length σ _ _ _ h)
  refine ⟨?_, hsig⟩
  rw [← runFixed_verify_enc, encMessage_decMessage, hsig]
  exact h

variable (b : Fin (H + 1))

/-- **The byte encoding**: `Scheme/Spec.lean`'s leanXMSS pruned to the leaf indices below `2^b` is
the proofs' leanXMSS of that pruning, encoded. -/
noncomputable def encoding : Encoding (@xmssScheme (pruning b)) (scheme b) :=
  letI := pruning b
  { seed := decSeed
    publicKey := encPublicKey
    index := decIndex
    message := decMessage
    response := Option.map encSignature
    forgery f := (decMessage f.1, decSignature f.2)
    index_injective := decIndex_injective
    seed_uniform := decSeed_uniform
    keysOld σ s := keygenFromSeed (m := Id) (idπ σ) s
    signOld σ sk i m := KeyGenerationAndSigning.sign (m := Id) (idπ σ) sk i m
    verifyOld σ pk m s := Verification.verify (m := Id) (idπ σ) pk m s
    keysNew σ s := runFixed σ (keygen s.toList b)
    signNew σ sk i m := runFixed σ (sign sk i m.toList)
    verifyNew σ pk m s := runFixed σ (verify pk m.toList s)
    keysOld_eq σ s := by
      rw [← runFixed_keygenFromSeed]
      exact fixed_keygenFromSeed (answers_permutationImpl σ) s
    signOld_eq σ sk i m := by
      rw [← runFixed_sign]
      exact fixed_xsign (answers_permutationImpl σ) sk i m
    verifyOld_eq σ pk m s := by
      rw [← runFixed_verify]
      exact fixed_xverify (answers_permutationImpl σ) pk m s
    keysNew_eq σ s := fixed_keygen (answers_permutationImpl σ) _ _
    signNew_eq σ sk i m := fixed_sign (answers_permutationImpl σ) _ _ _
    verifyNew_eq σ pk m s := fixed_verify (answers_permutationImpl σ) _ _ _
    publicKey_eq σ s := by
      rw [show runFixed σ (keygen s.toList b) = _ from runFixed_keygen σ s]
    sign_eq σ s i m := by
      rw [show runFixed σ (keygen s.toList b) = _ from runFixed_keygen σ s, ← encMessage_decMessage m]
      exact runFixed_sign_enc σ _ (decIndex i) (decMessage m)
    forgery_wins σ pk f h := by
      obtain ⟨hv, hsig⟩ := verify_decode σ pk f.1 f.2 h
      refine ⟨hv, fun m hm ↦ ⟨decMessage_injective hm, ?_⟩⟩
      rw [Option.map_some, hsig] }

/-- **Security transport**: a bound on the proofs' scheme is a bound on the scheme of
`Scheme/Spec.lean`. -/
theorem stronglyUnforgeableOnPaths_of_xmss {slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths (@xmssScheme (pruning b)) slack securityBits) :
    StronglyUnforgeableOnPaths (scheme b) slack securityBits :=
  (encoding b).stronglyUnforgeableOnPaths h

end leanXMSS.Spec
