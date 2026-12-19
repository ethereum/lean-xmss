module

public import Scheme.Spec

@[expose] public section

/-!
# The scheme over Keccak-f[1600]

The model's oracles answered by Keccak-f[1600], and the scheme run over them: the test vectors of
`Tests/` and the proof of the EVM verifier in `evm/formal/` take the scheme this way.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model

/-- The model's oracles answered by Keccak-f[1600]. The scheme asks for no coin and makes no
inverse query, so those two answers are never read. -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

end leanXMSS.Spec
