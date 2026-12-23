import Proof.Transfer.AdvBudget
import Proof.Transfer.VerifierMode
import Proof.Transfer.OneUser
import Proof.Transfer.StatementGame
import Proof.Generic.OverPermutation
import Proof.Spec.Costs

/-!
# The interface, instantiated

The main theorems of the transfer (`Proof/Transfer/`), applied first to any scheme with two hashes,
Keccak-256 read as a little-endian number and SHAKE256 read through any `XofReading`, then to
leanXMSS: from the random-oracle model to the random-permutation model, from the proofs' game to the
statement's counting modes, and from one encoding of a scheme to another. The examples show the
hypotheses a scheme provides; they prove nothing new.
-/

open OracleComp OracleSpec leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma
open scoped ENNReal

namespace Tests

/-! ## Any scheme with two hashes -/

section WithHash

variable {R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₂] {nb n₂ : ℕ}
  (R : XofReading R₂ K 136 nb n₂)
  (S : SchemeWithTwoHashes (BitVec 256) R₂ K Seed PK SK Req Resp F)

/-- The RPM game on byte states against the ROM game: an adversary whose game makes at most `Q`
permutation calls loses at most `Q² / 2^509` against the simulator. -/
example (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (rpmGameB digestBytesEquivBitVec R.len R.rd S main) permCallsB Q) :
    Pr{let b ← rpmExperimentB digestBytesEquivBitVec R.len R.rd S main}[b = true] ≤
      Pr{let r ← romExperiment R.cut S (romAdv digestBytesEquivBitVec R main)}[r.1 = true] +
        (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  (rpm_le_romB digestBytesEquivBitVec R S main Q hQ).1

/-- A random-oracle bound in the total number of hash calls, in the statement's model. -/
example (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World (BitVec 256) R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment R.cut S main), r.2 ≤ q) →
        Pr{let r ← romExperiment R.cut S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost
      (forgeryGame (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)
      permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame
        (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  rpm_bound digestBytesEquivBitVec R S ε hrom main Q hQ

/-- A random-oracle bound at the adversary's own count, and bounds on the permutation calls of key
generation (`Kg`), of the signer on one request (`s`) and of the verifier (`V`): the advantage over
`π` at the adversary's own count, plus `Q² / 2^509` for the game's `Q = Kg + (q + s · N) + V`
calls. -/
example {bound : ℕ → ℝ≥0∞} {N Kg s V : ℕ} (hrom : RomBoundAdv R.cut S bound N)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).generateKeys seed)
      permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).verify pk f)
      permutationCallCost V) :
    AdvantageAtMost (S.overPermutation digestBytesEquivBitVec R.len R.rd) N fun q ↦
      bound q + ((Kg + (q + s * N) + V : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
  advantageAtMost_of_romBoundAdv digestBytesEquivBitVec R S hrom hK hs hV

/-- One Keccak-256 call on 124 bytes and one SHAKE256 call on 74 bytes read to 1600 bytes (twelve
blocks) make thirteen permutation calls. -/
example (a b : List UInt8) (ha : a.length = 124) (hb : b.length = 74) (k : K)
    (hk : R.len k = 1600) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation digestBytesEquivBitVec R.len R.rd)
      (do
        let x ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inl a)) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) (BitVec 256))
        let y ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inr (b, k))) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) R₂)
        pure (x, y))) permutationCallCost 13 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  refine ((isWeightBound_query (hashPermutationCost R.len) (.inl a)).bind fun _ ↦
    (isWeightBound_query (hashPermutationCost R.len) (.inr (b, k))).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, ha, hb, hk]

end WithHash

/-! ## Any scheme of the statement -/

section Statement

variable {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
  (scheme : SignatureScheme Seed PK SK Index M Sig)

/-- A bound on the proofs' game for at least as many signing requests as indices, at most
`(q + slack) · 2^-bits` below `2^bits` calls: security on every path. -/
example [Fintype Index] {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : AdvantageAtMost scheme.toSufCma N bound) (hN : Fintype.card Index ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    StronglyUnforgeableOnPaths scheme slack bits :=
  stronglyUnforgeableOnPaths_of_advantageAtMost scheme h hN hbound

/-- Security on every path with a slack of at most the calls of an accepting verification:
security for one user, under every bound on its signing requests, in the mode that counts the
adversary's own calls and the verification. -/
example {slack bits V maxSignings : ℕ} (h : StronglyUnforgeableOnPaths scheme slack bits)
    (hV : AcceptCost scheme V) (hslack : slack ≤ V) :
    StronglyUnforgeable scheme 1 maxSignings {.direct, .verifier} bits :=
  stronglyUnforgeable_one scheme (stronglyUnforgeable_directVerifier h hV hslack)

/-- Security in a mode gives security in every larger mode, the one that counts everything
included. -/
example {maxUsers maxSignings bits : ℕ}
    (h : StronglyUnforgeable scheme maxUsers maxSignings {.direct, .verifier} bits) :
    StronglyUnforgeable scheme maxUsers maxSignings
      {.signingRequests, .targetSigningRequests, .direct, .keygen, .signer, .verifier} bits :=
  h.mono_mode (by decide)

/-- Security for up to `maxUsers` users gives security for fewer users. -/
example {maxUsers maxUsers' maxSignings bits : ℕ} {mode : Finset QueryKind}
    (h : StronglyUnforgeable scheme maxUsers maxSignings mode bits) (hle : maxUsers' ≤ maxUsers) :
    StronglyUnforgeable scheme maxUsers' maxSignings mode bits :=
  h.mono_users hle

/-- Security carries over to a scheme that computes the same values in another encoding. -/
example {Seed' PK' SK' Index' M' Sig' : Type} [DecidableEq Index'] [DecidableEq M']
    [DecidableEq Sig'] {new : SignatureScheme Seed' PK' SK' Index' M' Sig'}
    (e : Encoding scheme new) {slack bits : ℕ} (h : StronglyUnforgeableOnPaths scheme slack bits) :
    StronglyUnforgeableOnPaths new slack bits :=
  e.stronglyUnforgeableOnPaths h

end Statement

/-! ## leanXMSS -/

section LeanXMSS

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.RandomPermutationModel

variable [Pruning]

/-- A random-oracle bound for the two-hash scheme, for `2^32` signing requests, with bounds on the
permutation calls of key generation, of the signer and of the verifier of the proofs' leanXMSS: the
advantage of the proofs' leanXMSS over `π`, through its readings of Keccak-256 (`keccakReading`)
and SHAKE256 (`xofReadingOf`). -/
example {bound : ℕ → ℝ≥0∞} {Kg s V : ℕ}
    (hrom : RomBoundAdv xofReadingOf.cut schemeWithHash bound lifetime)
    (hK : ∀ seed, QueryCostAtMost (sufCmaScheme.generateKeys seed) permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost (sufCmaScheme.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (sufCmaScheme.verify pk f) permutationCallCost V) :
    AdvantageAtMost sufCmaScheme lifetime fun q ↦
      bound q + ((Kg + (q + s * lifetime) + V : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
  advantageAtMost_of_overPermutation <| advantageAtMost_of_romBoundAdv keccakReading xofReadingOf
    schemeWithHash hrom (fun seed ↦ scheme_eq ▸ hK seed) (fun sk r ↦ scheme_eq ▸ hs sk r)
    (fun pk f ↦ scheme_eq ▸ hV pk f)

/-- A Keccak-256 call on 124 bytes (the message digest's input) and a SHAKE256 call on 74 bytes
read to a one-time key's 1600 bytes of chain starts make thirteen calls of `π`. -/
example (a b : List UInt8) (ha : a.length = 124) (hb : b.length = 74) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (do
        let x ← (liftM ((TwoHashSpec HashOutput XofOutput XofRead).query (.inl a)) :
          OracleComp (TwoHashSpec HashOutput XofOutput XofRead) HashOutput)
        let y ← (liftM ((TwoHashSpec HashOutput XofOutput XofRead).query (.inr (b, .chains))) :
          OracleComp (TwoHashSpec HashOutput XofOutput XofRead) XofOutput)
        pure (x, y))) permutationCallCost 13 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  refine ((isWeightBound_query (hashPermutationCost xofReadingOf.len) (.inl a)).bind fun _ ↦
    (isWeightBound_query (hashPermutationCost xofReadingOf.len) (.inr (b, .chains))).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, xofReadingOf, XofRead.bytes, xofBytes, ha, hb]

/-- The honest parties of `Scheme/Spec.lean`, for keys pruned to the leaf indices below `2^b`: key
generation and a verification make at most `266 · 2^b + 2 · (32 - b)` and 126 calls of `π`. -/
example (b : Fin (leanXMSS.Spec.H + 1)) :
    CostsAtMost (leanXMSS.Spec.scheme b) (leanXMSS.Spec.keygenCalls b) 126 :=
  leanXMSS.Spec.costsAtMost b

/-- For the whole tree, `266 · 2^32`. -/
example : leanXMSS.Spec.keygenCalls leanXMSS.Spec.H = 1_142_461_300_736 :=
  leanXMSS.Spec.keygenCalls_H

/-- An accepting verification of `Scheme/Spec.lean` makes at least 126 calls of `π`, so security on
every path with a slack of at most 126 is security for one user in the mode `{direct, verifier}`. -/
example (b : Fin (leanXMSS.Spec.H + 1)) {slack bits maxSignings : ℕ}
    (h : StronglyUnforgeableOnPaths (leanXMSS.Spec.scheme b) slack bits) (hslack : slack ≤ 126) :
    StronglyUnforgeable (leanXMSS.Spec.scheme b) 1 maxSignings {.direct, .verifier} bits :=
  stronglyUnforgeable_one _ (stronglyUnforgeable_directVerifier h
    (fun σ pk m s ↦ leanXMSS.Spec.verify_accept_calls b (permutationImpl σ) pk m s) hslack)

end LeanXMSS

end Tests
