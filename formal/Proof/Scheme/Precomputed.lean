module

public import Proof.Game.Outcome
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# The model's scheme

`Concrete.scheme` is the scheme the model's game runs: `Concrete.precomputedKeygen` samples the
parameter and the secrets, computes the root through the oracle and
stores the logged cache in the secret key; `Concrete.precomputedCappedSign` draws a uniform base and
tries at most `signingAttemptLimit` randomizers `base + trial`, stopping at the first that encodes;
verification is `Concrete.verify`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

namespace Concrete

noncomputable local instance : SampleableType Randomness :=
  SampleableType.ofFintype Randomness

/-- `rho`, fresh per attempt. -/
noncomputable def signingRandomness : ProbComp Randomness :=
  kernelOpaque ($ᵗ Randomness)

/-- Underlying structurally recursive definition of `precomputedSignBoundedAttempts`. -/
def precomputedSignBoundedAttemptsAux (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) :
    Nat → Nat → OracleComp OracleWorld (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let result ← liftM
        (precomputedSignAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => precomputedSignBoundedAttemptsAux secretKey leafIndex message base attempts (trial + 1)

/-- At most `attempts` attempts with the randomizers `base + trial, base + trial + 1, ...`, stopping
at the first that encodes. -/
noncomputable def precomputedSignBoundedAttempts (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) :
    Nat → Nat → OracleComp OracleWorld (Option Signature) :=
  kernelOpaque (precomputedSignBoundedAttemptsAux secretKey leafIndex message base)

theorem precomputedSignBoundedAttempts_eq_aux (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) :
    precomputedSignBoundedAttempts secretKey leafIndex message base =
      precomputedSignBoundedAttemptsAux secretKey leafIndex message base :=
  kernelOpaque_eq _

theorem precomputedSignBoundedAttempts_zero_eq (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (trial : Nat) :
    precomputedSignBoundedAttempts secretKey leafIndex message base 0 trial = pure none := by
  rw [precomputedSignBoundedAttempts_eq_aux]; rfl

theorem precomputedSignBoundedAttempts_succ_eq (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (attempts trial : Nat) :
    precomputedSignBoundedAttempts secretKey leafIndex message base (attempts + 1) trial = (do
      let result ← liftM
        (precomputedSignAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => precomputedSignBoundedAttempts secretKey leafIndex message base attempts (trial + 1)) := by
  simp only [precomputedSignBoundedAttempts_eq_aux]; rfl

/-- `Sig(sk, idx, m)`: a uniform randomizer base `R0`, then at most `A_max` trials `R0 + c`. The
once-per-leaf-index discipline is the game's, in `SigningTranscript.Valid`. -/
noncomputable def precomputedCappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    OracleComp OracleWorld (Option Signature) := do
  let base ← liftM signingRandomness
  precomputedSignBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0

attribute [irreducible] signingRandomness precomputedCappedSign

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

noncomputable local instance : SampleableType PublicParameter :=
  SampleableType.ofFintype PublicParameter

noncomputable local instance : SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

noncomputable def samplePublicParameter : ProbComp PublicParameter :=
  kernelOpaque ($ᵗ PublicParameter)

noncomputable def sampleSecret : ProbComp (LeafIndex → ChainIndex → Digest) :=
  kernelOpaque ($ᵗ (LeafIndex → ChainIndex → Digest))

/-- `Gen`: sample the parameter and the secrets, compute the root through the oracle, and store every chain value and node as the replay of that computation. -/
noncomputable def precomputedKeygen :
    OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let result ← liftM
    (honestKeygen parameter secret : OracleComp HashSpec _).withQueryLog
  let cache := hashCacheOfLog result.2
  return (⟨result.1, parameter⟩, precomputedSecretKey parameter result.1 secret cache)

attribute [irreducible] samplePublicParameter sampleSecret precomputedKeygen

end Concrete

/-- The concrete XMSS scheme: the precomputed key generation, the capped retry signer, and the ordinary verifier defined above. -/
noncomputable def Concrete.scheme : Scheme SecretKey where
  keygen := Concrete.precomputedKeygen
  sign := Concrete.precomputedCappedSign
  verify := fun publicKey leafIndex message signature =>
    liftM (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool)

end leanXMSS.Security
end

end
