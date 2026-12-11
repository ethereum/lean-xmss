module

public import Proof.SeedGame.Basic

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The programmed derivation cache

Answering every derivation of a seed up front is one uniform draw of a derivation table, recorded in
`progCache`: the keys' answer, which gives `P` and `SK.prf`, the chain starts of every one-time key
and the randomizer base of every request. The cache holds only inputs naming `S` or `SK.prf`, and
no tweakable input.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-! ## Reading the keys and the chain starts -/

set_option exponentiation.threshold 20000 in
theorem xofPrefix_chains (x : leanXMSS.HashSig.XofOutput) :
    leanXMSS.HashSig.xofPrefix .chains x = x :=
  BitVec.eq_of_toNat_eq (by rw [leanXMSS.Generic.xofPrefix_toNat]; exact Nat.mod_eq_of_lt (x.isLt))

theorem secretOf_chains (w : HashOutput) (i : Nat) :
    leanXMSS.HashSig.secretOf i (leanXMSS.HashSig.xofPrefix .chains (xofAnswer w)) =
      w.extractLsb' (144 * i) 144 := by
  rw [xofPrefix_chains]
  apply BitVec.eq_of_toNat_eq
  simp [leanXMSS.HashSig.secretOf, xofAnswer, BitVec.extractLsb'_toNat, leanXMSS.HashSig.digestBits]

theorem keyParameter_keys (w : HashOutput) :
    leanXMSS.Generic.keyParameter (leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)) = truncateHash w := by
  apply BitVec.eq_of_toNat_eq
  show ((leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)).extractLsb' 0 144).toNat =
    (w.extractLsb' 0 144).toNat
  simp only [BitVec.extractLsb'_toNat,
    leanXMSS.Generic.xofPrefix_toNat, xofAnswer, BitVec.toNat_cast, Nat.shiftRight_zero]
  rw [show 8 * leanXMSS.HashSig.XofRead.keys.bytes = 144 + 256 from rfl, pow_add,
    Nat.mod_mul_right_mod]

theorem keyPrf_keys (w : HashOutput) :
    leanXMSS.Generic.keyPrf (leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)) = w.extractLsb' 144 256 := by
  apply BitVec.eq_of_toNat_eq
  simp only [leanXMSS.Generic.keyPrf, BitVec.extractLsb'_toNat,
    leanXMSS.Generic.xofPrefix_toNat, xofAnswer, BitVec.toNat_cast, Nat.shiftRight_eq_div_pow]
  rw [show 8 * leanXMSS.HashSig.XofRead.keys.bytes = leanXMSS.HashSig.digestBits + 256 from rfl, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod]
  rfl

noncomputable opaque otsSampleable : SampleableType (LeafIndex → HashOutput) :=
  SampleableType.ofFintype (LeafIndex → HashOutput)

noncomputable def sampleOts : ProbComp (LeafIndex → HashOutput) :=
  @uniformSample _ otsSampleable

/-- `P`, the first 18 bytes of a keys' answer. -/
def keysParameter (param : HashOutput) : PublicParameter := truncateHash param

/-- `SK.prf`, its next 32 bytes. -/
def keysPrf (param : HashOutput) : PrfKey := param.extractLsb' 144 256

theorem evalDist_run_bind_of {α β σ : Type} {c : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} {sampler : ProbComp σ} {g : σ → α × QueryCache HashSpec}
    (h : ((simulateQ randomOracle c).run cache) =ᵈ (g <$> sampler))
    (k : α → OracleComp HashSpec β) :
    ((simulateQ randomOracle (c >>= k)).run cache) =ᵈ
      (sampler >>= fun s => (simulateQ randomOracle (k (g s).1)).run (g s).2) := by
  rw [simulateQ_bind, StateT.run_bind]
  exact (h.bind_left _).trans (.of_eq (bind_map_left _ _ _))

end leanXMSS.Security.Bridge
end

end
