module

public import Proof.MultiUser.Infrastructure.RandomOracleModel
public import Proof.Generic.WithHash

@[expose] public section

/-!
# One random oracle for both hashes

The multi-user proof works with one lazily sampled oracle `H : D → Rng`. Its inputs are the
Keccak-256 inputs (`.inl`) and the SHAKE256 inputs (`.inr`), and each answer is a pair of a
Keccak-256 output and a SHAKE256 output. A Keccak-256 call on `x` reads the first component of
`H (.inl x)`; a SHAKE256 call on `x` read to `read` reads the second component of `H (.inr x)`,
cut to its first `read.bytes` bytes (`xofPrefix`). The unused component of each answer is never
read.

`uHash` runs the scheme's hash calls against this oracle; `evalH H` and `logH H` evaluate a scheme
algorithm under a fixed function `H` and list the oracle inputs it queries, in order.
-/

open OracleComp OracleSpec

namespace leanXMSS.MultiUser

open leanXMSS.HashSig leanXMSS.Generic

/-- The inputs of the unified oracle: Keccak-256 inputs on the left, SHAKE256 inputs on the right. -/
abbrev D := HashInput ⊕ HashInput

/-- The answers of the unified oracle: a Keccak-256 output and a SHAKE256 output. -/
abbrev Rng := HashOutput × XofOutput

/-- Private uniform sampling and the unified oracle. -/
abbrev UWorld := RandomOracleModel.World D Rng

/-- A function in place of the unified oracle. -/
abbrev HashFun := D → Rng

/-- The oracle input of a hash call of the scheme. A SHAKE256 call forgets what it is read to. -/
def callInput : SchemeHashSpec.Domain → D
  | .inl x => .inl x
  | .inr call => .inr call.1

/-- The answer of a hash call of the scheme, read from an answer of the unified oracle. -/
def callAnswer : (call : SchemeHashSpec.Domain) → Rng → SchemeHashSpec.Range call
  | .inl _, y => y.1
  | .inr call, y => xofPrefix call.2 y.2

/-- The scheme's hash calls in the unified world: one query of the unified oracle at the call's
input. -/
def uHash : QueryImpl SchemeHashSpec (OracleComp UWorld) := fun call =>
  callAnswer call <$> (liftM ((UWorld).query (.inr (callInput call))) : OracleComp UWorld Rng)

/-- The scheme's hash calls answered by a function `H` of the unified oracle. -/
def hImpl (H : HashFun) : QueryImpl SchemeHashSpec Id := fun call =>
  callAnswer call (H (callInput call))

/-- The value of a scheme algorithm when the unified oracle is the function `H`. -/
def evalH {α : Type} (H : HashFun) (oa : OracleComp SchemeHashSpec α) : α :=
  simulateQ (hImpl H) oa

/-- The unified-oracle inputs that a scheme algorithm queries when the oracle is the function `H`,
in order, repeats included. -/
def logH {α : Type} (H : HashFun) (oa : OracleComp SchemeHashSpec α) : List D :=
  ((simulateQ (hImpl H).withLogging oa).run).2.map fun entry => callInput entry.1

end leanXMSS.MultiUser

end
