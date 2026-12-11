module

public import Proof.Spec.Decode
public import Proof.Spec.Transport
public import Proof.Generic.RpmScheme

@[expose] public section

/-!
# The spec is the proofs' scheme in the byte encoding

The scheme of `Scheme/Spec.lean` is the proofs' scheme `Rpm.xmssScheme` in the byte encoding
(`encoding`): under every fixed permutation key generation, signing and verification compute the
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
theorem verify_decode (σ : Equiv.Perm KeccakState) (pk : PublicKey) (e : Fin (2 ^ H))
    (m : Vector UInt8 MSG_LEN) (sig : Bytes)
    (h : runFixed σ (verify (encPublicKey pk) e m.toList sig) = true) :
    Verification.verify (m := Id) (idπ σ) pk (decIndex e) (decMessage m) (decSignature sig) = true ∧
      encSignature (decSignature sig) = sig := by
  have hsig := encSignature_decSignature (verify_length σ _ _ _ _ h)
  refine ⟨?_, hsig⟩
  rw [← runFixed_verify_enc, encMessage_decMessage, hsig]
  exact h

/-- **The byte encoding**: `Scheme/Spec.lean`'s leanXMSS is the proofs' leanXMSS, encoded. -/
noncomputable def encoding : Encoding xmssScheme scheme where
  seed := decSeed
  publicKey := encPublicKey
  index := decIndex
  message := decMessage
  response := Option.map encSignature
  signature := decSignature
  index_injective := decIndex_injective
  message_injective := decMessage_injective
  seed_uniform := decSeed_uniform
  keysOld σ s := keygenFromSeed (m := Id) (idπ σ) s
  signOld σ sk i m := KeyGenerationAndSigning.sign (m := Id) (idπ σ) sk i m
  verifyOld σ pk i m s := Verification.verify (m := Id) (idπ σ) pk i m s
  keysNew σ s := runFixed σ (keygen s.toList)
  signNew σ sk i m := runFixed σ (sign sk i m.toList)
  verifyNew σ pk i m s := runFixed σ (verify pk i m.toList s)
  keysOld_eq σ s := by
    rw [← runFixed_keygenFromSeed]
    exact fixed_keygenFromSeed (answers_permutationImpl σ) s
  signOld_eq σ sk i m := by
    rw [← runFixed_sign]
    exact fixed_xsign (answers_permutationImpl σ) sk i m
  verifyOld_eq σ pk i m s := by
    rw [← runFixed_verify]
    exact fixed_xverify (answers_permutationImpl σ) pk i m s
  keysNew_eq σ s := fixed_keygen (answers_permutationImpl σ) _
  signNew_eq σ sk i m := fixed_sign (answers_permutationImpl σ) _ _ _
  verifyNew_eq σ pk i m s := fixed_verify (answers_permutationImpl σ) _ _ _ _
  publicKey_eq σ s := by rw [runFixed_keygen]
  sign_eq σ s i m := by
    rw [runFixed_keygen, ← encMessage_decMessage m]
    exact runFixed_sign_enc σ _ (decIndex i) (decMessage m)
  verify_wins σ pk i m s h := by
    obtain ⟨hv, hsig⟩ := verify_decode σ pk i m s h
    exact ⟨hv, by rw [Option.map_some, hsig]⟩

/-- **Security transport**: a bound on the proofs' scheme is a bound on the scheme of
`Scheme/Spec.lean`. -/
theorem stronglyUnforgeableOnPaths_of_xmss {slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths xmssScheme slack securityBits) :
    StronglyUnforgeableOnPaths scheme slack securityBits :=
  encoding.stronglyUnforgeableOnPaths h

end leanXMSS.Spec
