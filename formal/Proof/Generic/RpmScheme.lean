module

public import Proof.Transfer.StatementGame
public import Proof.Generic.Definitions

@[expose] public section

/-!
# leanXMSS's proof form as a scheme of the statement

The proofs' leanXMSS (`Proof/Generic/Definitions.lean`) as a stateful signature scheme of the model
(`xmssScheme`): structured keys, messages and signatures, the leaf index given to the signer and the
verifier. Its game is the proofs' game of `sufCmaScheme`, the requests and forgeries read as
structures, so a bound on the latter is a bound on the former (`advantageAtMost_xmssScheme`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic HashSig

/-- The proofs' leanXMSS over `π`, as a scheme of the statement. -/
noncomputable def xmssScheme :
    SignatureScheme MasterSeed PublicKey Generic.SecretKey LeafIndex Message Generic.Signature where
  sampleSeed := sampleMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk leafIndex message := KeyGenerationAndSigning.sign queryPermutation sk leafIndex message
  verify pk leafIndex message signature :=
    Verification.verify queryPermutation pk leafIndex message signature

/-- A bound on the proofs' game of `sufCmaScheme` is a bound on the game of `xmssScheme`. -/
theorem advantageAtMost_xmssScheme {N : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound) :
    SufCma.AdvantageAtMost xmssScheme.toSufCma N bound :=
  advantageAtMost_toSufCma xmssScheme RandomPermutationModel.sufCmaScheme
    (fun r ↦ ⟨r.1, r.2⟩) (fun f ↦ ⟨f.1, f.2.1, f.2.2⟩) rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun L f ↦ by
      rw [Bool.eq_iff_iff]
      simp [RandomPermutationModel.sufCmaScheme, SignatureScheme.toSufCma, NoIndexReused,
        SigningTranscript.NoLeafIndexReused, List.map_map, Function.comp_def])
    h

end leanXMSS.Rpm

end
