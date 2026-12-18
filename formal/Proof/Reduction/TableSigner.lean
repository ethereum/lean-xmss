module

public import Proof.Classification.ForgeryCases
public import Proof.Base.QueryBound
public import Proof.Game.EncodingTraced
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import Proof.SeedGame.Naturality
public import Proof.SeedGame.Translate

section

@[expose] public section

/-!
# The signer with a table of randomizer bases

`tableSign` reads a request's randomizer base from a table of hash outputs (`RandomizerOutputs`,
read as the signer reads its derivation, `randomizerBase`) instead of deriving it, then tries `signingAttemptLimit` consecutive randomizers from that base
against the precomputed key (`tableSignFrom`). `tableScheme` is the scheme with this signer, key
generation and verification unchanged.
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Seeded

noncomputable def signRequestEquiv : SignRequest ≃ (LeafIndex × Message) where
  toFun request := (request.leafIndex, request.message)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype SignRequest := Fintype.ofEquiv (LeafIndex × Message) signRequestEquiv.symm

/-- The randomizer bases `R0(idx, m)`, one full derivation answer per request. -/
abbrev RandomizerOutputs := SignRequest → HashOutput

noncomputable opaque randomizerOutputsSampleableType : SampleableType RandomizerOutputs :=
  SampleableType.ofFintype RandomizerOutputs

noncomputable local instance : SampleableType RandomizerOutputs := randomizerOutputsSampleableType

noncomputable def sampleRandomizerOutputs : ProbComp RandomizerOutputs := $ᵗ RandomizerOutputs

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The trials `base + trial, base + trial + 1, ...` against the precomputed key, stopping at the first
admissible encoding. -/
def tableSignFrom (base : Randomness) (secretKey : leanXMSS.Security.SecretKey)
    (leafIndex : LeafIndex) (message : Message) : Nat → Nat → m (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat randomnessBits trial
      match ← Concrete.precomputedSignAttempt secretKey leafIndex message randomness with
      | some signature => return some signature
      | none => tableSignFrom base secretKey leafIndex message attempts (trial + 1)

/-- The randomizer base a derivation's answer gives: the first 20 bytes of Keccak-256's answer, read
big-endian. -/
def randomizerBase (output : HashOutput) : Randomness :=
  leanXMSS.Generic.randomizerOf (Bridge.keccakAnswer output)

/-- The signer with its randomizer base read from a table of the derivations' answers. -/
def tableSign (randomizers : RandomizerOutputs) (secretKey : leanXMSS.Security.SecretKey)
    (leafIndex : LeafIndex) (message : Message) : m (Option Signature) :=
  tableSignFrom (randomizerBase (randomizers ⟨leafIndex, message⟩))
    secretKey leafIndex message signingAttemptLimit 0

noncomputable def tableScheme (randomizers : RandomizerOutputs) : Scheme leanXMSS.Security.SecretKey where
  keygen := Concrete.scheme.keygen
  sign := fun sk leafIndex message => liftM (tableSign randomizers sk leafIndex message : OracleComp HashSpec _)
  verify := Concrete.scheme.verify

end leanXMSS.Security.Seeded
end

end
