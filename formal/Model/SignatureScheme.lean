module

public import Model.RandomPermutationModel

/-!
# A signature scheme

The syntax of a stateful signature scheme with range-parametrized key generation in the random
permutation model: its algorithms are computations over the model's oracles (coins, `π` and `π⁻¹`).
Key generation takes a seed and a range of active indices (`inRange`); the signer is stateful, so
the caller gives it the index of the one-time key to sign with and must never give one index twice.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanXMSS.Model

/-- A stateful signature scheme over the model's oracles: a seed sampler, a membership predicate
`inRange` specifying which indices belong to a range, key generation from a seed and a range, the
signer of a message at an index, which returns a signature or nothing (it may give up), and the
verifier of a signature at an index for a message. -/
structure SignatureScheme (Seed Range PublicKey SecretKey Index Message Signature : Type) where
  sampleSeed : ProbComp Seed
  inRange : Range → Index → Prop
  generateKeys : Seed → Range → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → Index → Message → OracleComp RandomPermutationOracles (Option Signature)
  verify : PublicKey → Index → Message → Signature → OracleComp RandomPermutationOracles Bool

/-- The signing oracle: a request is an index and a message, answered by a signature or nothing. -/
abbrev SigningOracle (Index Message Signature : Type) := (Index × Message) →ₒ Option Signature

variable {Index Message Signature : Type}

/-- No two requests of the transcript are at one index. -/
abbrev NoIndexReused [DecidableEq Index] (log : QueryLog (SigningOracle Index Message Signature)) :
    Prop :=
  (log.map fun entry ↦ entry.1.1).Nodup

end leanXMSS.Model

end
