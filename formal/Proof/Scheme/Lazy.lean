module

public import Proof.Scheme.Precomputed
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# The scheme without precomputation

`Concrete.keygen` keeps only the parameter and the chain starts
(`SecretKey.withoutPrecomputation`), and `Concrete.cappedSign` recomputes the chain values and the
authentication path through the oracle at each signing. Erasing the stored
values of the precomputed key generation gives the lazy one (`erasePrecomputedKeygen_eq_keygen`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

/-- A key with its secrets but no stored chain values or nodes. -/
def SecretKey.withoutPrecomputation
    (parameter : PublicParameter) (root : Digest) (chainStart : LeafIndex → ChainIndex → Digest) :
    SecretKey :=
  ⟨parameter, root, chainStart, fun _ _ _ => 0, fun _ _ => 0⟩

namespace Concrete

noncomputable def keygen : OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let result ← liftM
    (honestKeygen parameter secret : OracleComp HashSpec _)
  return (⟨result, parameter⟩,
    SecretKey.withoutPrecomputation parameter result secret)

attribute [irreducible] keygen

def signedChainValues {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (encoding : Encoding) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk secretKey.parameter leafIndex chain 0 (encoding chain).val
      (secretKey.chainStart leafIndex chain)

noncomputable def authenticationPath {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) : m (Fin treeHeight → Digest) :=
  sequenceFin fun level =>
    treeNode secretKey.parameter secretKey.chainStart level.val
      (authenticationPathNode leafIndex level)

noncomputable def signWithEncoding {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) : m Signature := do
  let chainValue ← signedChainValues secretKey leafIndex encoding
  let authPath ← authenticationPath secretKey leafIndex
  return ⟨randomness, chainValue, authPath⟩

noncomputable def signAttempt {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter secretKey.root leafIndex message randomness
  match TargetSum.decodeDigest digest with
  | none => pure none
  | some encoding => some <$> signWithEncoding secretKey leafIndex randomness encoding

noncomputable def signBoundedAttemptsAux (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) : Nat → Nat → OracleComp OracleWorld (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let result ← liftM (signAttempt secretKey leafIndex message
        (base + BitVec.ofNat randomnessBits trial) : OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => signBoundedAttemptsAux secretKey leafIndex message base attempts (trial + 1)

noncomputable def signBoundedAttempts (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) : Nat → Nat → OracleComp OracleWorld (Option Signature) :=
  kernelOpaque (signBoundedAttemptsAux secretKey leafIndex message base)

theorem signBoundedAttempts_eq_aux (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) :
    signBoundedAttempts secretKey leafIndex message base =
      signBoundedAttemptsAux secretKey leafIndex message base :=
  kernelOpaque_eq _

theorem signBoundedAttempts_zero_eq (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (trial : Nat) :
    signBoundedAttempts secretKey leafIndex message base 0 trial = pure none := by
  rw [signBoundedAttempts_eq_aux]; rfl

theorem signBoundedAttempts_succ_eq (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (attempts trial : Nat) :
    signBoundedAttempts secretKey leafIndex message base (attempts + 1) trial = (do
      let result ← liftM (signAttempt secretKey leafIndex message
        (base + BitVec.ofNat randomnessBits trial) : OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => signBoundedAttempts secretKey leafIndex message base attempts (trial + 1)) := by
  simp only [signBoundedAttempts_eq_aux]; rfl

noncomputable def cappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) : OracleComp OracleWorld (Option Signature) := do
  let base ← liftM signingRandomness
  signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0

theorem cappedSign_eq (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    cappedSign secretKey leafIndex message = (do
      let base ← liftM signingRandomness
      signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0) := rfl

attribute [irreducible] cappedSign

def erasePrecomputation (secretKey : SecretKey) : SecretKey :=
  SecretKey.withoutPrecomputation secretKey.parameter secretKey.root secretKey.chainStart

def erasePrecomputedKeyResult (result : PublicKey × SecretKey) :
    PublicKey × SecretKey :=
  (result.1, erasePrecomputation result.2)

theorem erasePrecomputedKeygen_eq_keygen :
    erasePrecomputedKeyResult <$> precomputedKeygen = keygen := by
  unfold precomputedKeygen keygen
  simp only [erasePrecomputedKeyResult, erasePrecomputation,
    precomputedSecretKey, map_bind, map_pure]
  refine bind_congr fun parameter => bind_congr fun secret => ?_
  rw [bind_pure_comp, bind_pure_comp, ← liftM_map, ← liftM_map]
  apply congrArg (fun computation : OracleComp HashSpec (PublicKey × SecretKey) =>
    (liftM computation : OracleComp OracleWorld (PublicKey × SecretKey)))
  have hlog := loggingOracle.fst_map_run_simulateQ
    (honestKeygen parameter secret : OracleComp HashSpec Digest)
  conv_rhs => rw [← hlog, Functor.map_map]
  rfl

end Concrete

end leanXMSS.Security
end

end
