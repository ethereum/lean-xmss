import Proof.Transfer.AdvBudget
import Proof.Transfer.VerifierMode
import Proof.Transfer.StatementGame
import Proof.Transfer.OneUser
import Proof.Transfer.Users
import Proof.MultiUser.Transfer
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

/-- One Keccak-256 call on 122 bytes and one SHAKE256 call on 72 bytes read to 1296 bytes (ten
blocks) make eleven permutation calls. -/
example (a b : List UInt8) (ha : a.length = 122) (hb : b.length = 72) (k : K)
    (hk : R.len k = 1296) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation digestBytesEquivBitVec R.len R.rd)
      (do
        let x ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inl a)) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) (BitVec 256))
        let y ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inr (b, k))) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) R₂)
        pure (x, y))) permutationCallCost 11 := by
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
security for one user in the mode that counts the adversary's own calls and the verification. -/
example {slack bits V : ℕ} (h : StronglyUnforgeableOnPaths scheme slack bits)
    (hV : AcceptCost scheme V) (hslack : slack ≤ V) :
    StronglyUnforgeable scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_one scheme (stronglyUnforgeable_directVerifier h hV hslack)

/-- Security in a mode gives security in every larger mode, the one that counts everything
included. -/
example {maxUsers bits : ℕ} (h : StronglyUnforgeable scheme maxUsers {.direct, .verifier} bits) :
    StronglyUnforgeable scheme maxUsers {.sign, .direct, .keygen, .signer, .verifier} bits :=
  h.mono_mode (by decide)

/-- Security for up to `maxUsers` users gives security for every smaller user cap. -/
example {maxUsers maxUsers' bits : ℕ} {mode : Finset QueryKind}
    (h : StronglyUnforgeable scheme maxUsers mode bits) (hle : maxUsers' ≤ maxUsers) :
    StronglyUnforgeable scheme maxUsers' mode bits :=
  h.mono_users hle

/-- One-key security in a mode charging `keygen` and `signer` alongside `direct` lifts to up to
`2^k` users at `bits - k` bits by guessing the target user. -/
example {bits k : ℕ}
    (h : SingleUser.StronglyUnforgeable scheme {.direct, .keygen, .signer, .verifier} bits) :
    StronglyUnforgeable scheme (2 ^ k) {.direct, .keygen, .signer, .verifier} (bits - k) :=
  stronglyUnforgeable_users scheme (by decide) h k (2 ^ k) le_rfl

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

/-- A Keccak-256 call on 122 bytes (the message digest's input) and a SHAKE256 call on 72 bytes
read to a one-time key's 1296 bytes of chain starts make eleven calls of `π`. -/
example (a b : List UInt8) (ha : a.length = 122) (hb : b.length = 72) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (do
        let x ← (liftM ((TwoHashSpec HashOutput XofOutput XofRead).query (.inl a)) :
          OracleComp (TwoHashSpec HashOutput XofOutput XofRead) HashOutput)
        let y ← (liftM ((TwoHashSpec HashOutput XofOutput XofRead).query (.inr (b, .chains))) :
          OracleComp (TwoHashSpec HashOutput XofOutput XofRead) XofOutput)
        pure (x, y))) permutationCallCost 11 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  refine ((isWeightBound_query (hashPermutationCost xofReadingOf.len) (.inl a)).bind fun _ ↦
    (isWeightBound_query (hashPermutationCost xofReadingOf.len) (.inr (b, .chains))).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, xofReadingOf, XofRead.bytes, xofBytes, ha, hb]

/-- The honest parties of `Scheme/Spec.lean`: key generation and a verification make at most
`237 · 2^32` and 112 calls of `π`. -/
example : CostsAtMost leanXMSS.Spec.scheme 1_017_907_249_152 112 :=
  leanXMSS.Spec.costsAtMost

/-- An accepting verification of `Scheme/Spec.lean` makes at least 112 calls of `π`, so security on
every path with a slack of at most 112 is security for one user in the mode `{direct, verifier}`. -/
example {slack bits : ℕ} (h : StronglyUnforgeableOnPaths leanXMSS.Spec.scheme slack bits)
    (hslack : slack ≤ 112) :
    StronglyUnforgeable leanXMSS.Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_one leanXMSS.Spec.scheme <|
    stronglyUnforgeable_directVerifier h
      (fun σ pk e m s ↦ leanXMSS.Spec.verify_accept_calls (permutationImpl σ) pk e m s) hslack

/-- A multi-user random-oracle bound for `schemeWithHash` transfers to multi-user SUF-CMA of
`Scheme/Spec.lean` in `{direct, sign, verifier}`, subtracting the 112 calls of an accepting
verification from the adversary's budget. -/
example {maxUsers bits : ℕ} (ε : ℕ → ℕ → ℝ≥0∞)
    (hrom : ∀ n, 1 ≤ n → n ≤ maxUsers →
      leanXMSS.MultiUser.MuRomBound xofReadingOf.cut schemeWithHash n (ε n))
    (harith : ∀ n, 1 ≤ n → n ≤ maxUsers → ∀ q, 112 ≤ q →
      min 1 (ε n (q - 112) +
        ((leanXMSS.MultiUser.usersCalls n (q - 112) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    StronglyUnforgeable leanXMSS.Spec.scheme maxUsers {.direct, .sign, .verifier} bits :=
  leanXMSS.MultiUser.stronglyUnforgeable_signMode_of_muRom_accept ε hrom harith

end LeanXMSS

end Tests
