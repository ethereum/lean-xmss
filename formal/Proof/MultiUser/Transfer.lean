module

public import Proof.MultiUser.Plain
public import Proof.Spec.Main
public import Proof.Generic.OverPermutation
public import Proof.Rpm.Cost
public import Proof.Rpm.Headline

@[expose] public section

/-!
# Multi-user security from a multi-user random-oracle bound

A random-oracle bound for `n` users of the two-hash scheme `schemeWithHash` (`MuRomBound`, in the
adversary's own hash calls) gives multi-user strong unforgeability of the scheme of
`Scheme/Spec.lean` in the counting mode `{direct, sign, verifier}`
(`stronglyUnforgeable_signMode_of_muRom_accept`).

The adversary is cut to `q - 112` own calls of `π` and `π⁻¹` and `q - 112` signing requests (an
accepting verification makes at least 112 calls of `π`): a run that it wins with work at most `q`
in the mode has at most that many of each, so the cut adversary wins it too, in the game without
counts (`prEvent_forgeryGame_le_plain`). `Spec.scheme` is `Rpm.xmssScheme` in a byte encoding
(`Spec.encoding`), user by user (`Encoding.prEvent_users_le`), and `n` users of `xmssScheme` are
`n` users of `schemeWithHash` over `π` (`usersSufCma_xmssScheme`). The game of these makes at most
`usersCalls` calls of `π` and `π⁻¹` on every path, so the transfer to the random-oracle model loses
at most `usersCalls² / 2^509` (`forgeryGame_le_rom`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

open Model Transfer Generic Generic.RandomPermutationModel Rpm
  Generic.Cost Generic.Cost.KeyGenerationAndSigning Generic.Cost.Verification

/-- A bound on the calls of `π` and `π⁻¹` of the game of `n` users, on every path, with an
adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at most `q` signing requests:
key generation for each user (`n · keygenCost`), the adversary's calls (`q`), the signer for each
request (`signCost · q`) and the verification of the forgery (`verifyCost`). -/
def usersCalls (n q : ℕ) : ℕ :=
  n * keygenCost + (q + signCost * q) + verifyCost

/-- Pack a request of `n` users of `xmssScheme` as a request of `n` users of `schemeWithHash`. -/
def packRequest {n : ℕ} (r : Fin n × LeafIndex × HashSig.Message) : Fin n × SigningRequest :=
  (r.1, ⟨r.2.1, r.2.2⟩)

/-- Pack a forgery of `n` users of `xmssScheme` as a forgery of `n` users of `schemeWithHash`. -/
def packForgery {n : ℕ} (f : Fin n × LeafIndex × HashSig.Message × Generic.Signature) :
    Fin n × Forgery :=
  (f.1, ⟨f.2.1, f.2.2.1, f.2.2.2⟩)

/-- The game of `n` users of `schemeWithHash` over `π`, with an adversary that itself makes at most
`q` calls of `π` and `π⁻¹` and at most `q` signing requests on every path, makes at most
`usersCalls n q` calls of `π` and `π⁻¹` on every path. -/
theorem usersGame_cost (n q : ℕ)
    (main : (Fin n → HashSig.PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin n × SigningRequest) →ₒ Option Generic.Signature))
        (Fin n × Forgery))
    (hq : ∀ pks, QueryCostAtMost (main pks) SufCma.adversaryPermutationCost q)
    (hn : ∀ pks, QueryCostAtMost (main pks) SufCma.signingRequestCost q) :
    QueryCostAtMost (SufCma.forgeryGame ((schemeWithHash.users n).overPermutation keccakReading
      xofReadingOf.len xofReadingOf.rd) main) permutationCallCost (usersCalls n q) := by
  refine forgeryGame_cost _ main (fun seeds ↦ ?_) (fun secretKeys request ↦ ?_)
    (fun publicKeys forgery ↦ ?_) hq hn
  · show QueryCostAtMost (simulateQ _ (splitKeys <$> Fin.mOfFn n _)) _ _
    rw [simulateQ_map, simulateQ_mOfFn]
    refine isWeightBound_map _ (queryCostAtMost_mOfFn _ _ n _ fun u ↦ ?_)
    exact KeyGenerationAndSigning.simulateQ_keygenFromSeedWithHash (seeds u) ▸
      keygenFromSeed_cost (seeds u)
  · change QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading HashSig.XofRead.bytes
        (fun _ ↦ HashSig.xofReading)) (KeyGenerationAndSigning.signWithHash (secretKeys request.1)
          request.2.leafIndex request.2.message)) _ _
    rw [KeyGenerationAndSigning.simulateQ_signWithHash]
    exact sign_cost (secretKeys request.1) request.2.leafIndex request.2.message
  · change QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading HashSig.XofRead.bytes
        (fun _ ↦ HashSig.xofReading)) (Verification.verifyWithHash (publicKeys forgery.1)
          forgery.2.leafIndex forgery.2.message forgery.2.signature)) _ _
    rw [Verification.simulateQ_verifyWithHash]
    exact verify_cost (publicKeys forgery.1) forgery.2.leafIndex forgery.2.message forgery.2.signature

/-- Relabelling a multi-user adversary's requests and forgery from tuples to structures. -/
theorem usersSufCma_xmssScheme_eq (n : ℕ)
    (adversary : Adversary n HashSig.PublicKey LeafIndex HashSig.Message Generic.Signature) :
    SufCma.forgeryGame (usersSufCma xmssScheme n) adversary =
      SufCma.forgeryGame ((schemeWithHash.users n).overPermutation keccakReading
        xofReadingOf.len xofReadingOf.rd)
        (fun pks ↦ packForgery <$> simulateQ (translate packRequest id) (adversary pks)) := by
  rw [Model.forgeryGame_eq, Model.forgeryGame_eq]
  simp only [usersSufCma, SchemeWithTwoHashes.overPermutation, SchemeWithTwoHashes.users,
    schemeWithHash, xmssScheme]
  refine bind_congr fun seeds ↦ ?_
  have hkeys : (splitKeys <$> Fin.mOfFn n fun u ↦
        KeyGenerationAndSigning.keygenFromSeed queryPermutation (seeds u)) =
      simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
        (splitKeys <$> Fin.mOfFn n fun u ↦
          KeyGenerationAndSigning.keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u)) := by
    rw [simulateQ_map, simulateQ_mOfFn]
    congr 2; funext u
    exact (KeyGenerationAndSigning.simulateQ_keygenFromSeedWithHash (seeds u)).symm
  rw [← hkeys]
  refine bind_congr fun keys ↦ ?_
  rw [phase_map, phase_translate packRequest
    (fun req ↦ simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (KeyGenerationAndSigning.signWithHash (m := OracleComp SchemeHashSpec)
        (keys.2 req.1) req.2.leafIndex req.2.message))
    (fun req ↦ KeyGenerationAndSigning.sign queryPermutation (keys.2 req.1) req.2.1 req.2.2)
    (fun req ↦ KeyGenerationAndSigning.simulateQ_signWithHash (keys.2 req.1) req.2.1 req.2.2),
    Functor.map_map, bind_map_left]
  refine bind_congr fun z ↦ ?_
  have hver : simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (Verification.verifyWithHash (m := OracleComp SchemeHashSpec) (keys.1 z.1.1)
        z.1.2.1 z.1.2.2.1 z.1.2.2.2) =
      Verification.verify queryPermutation (keys.1 z.1.1) z.1.2.1 z.1.2.2.1 z.1.2.2.2 :=
    Verification.simulateQ_verifyWithHash (keys.1 z.1.1) z.1.2.1 z.1.2.2.1 z.1.2.2.2
  change Verification.verify queryPermutation (keys.1 z.1.1) z.1.2.1 z.1.2.2.1 z.1.2.2.2 >>= _ =
    simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (Verification.verifyWithHash (m := OracleComp SchemeHashSpec) (keys.1 z.1.1)
        z.1.2.1 z.1.2.2.1 z.1.2.2.2) >>= _
  rw [hver]
  refine bind_congr fun v ↦ congrArg pure (congrArg (· && v) ?_)
  have hlog : ∀ (L : QueryLog (MultiUserSigningOracle n LeafIndex HashSig.Message Generic.Signature))
      (u : Fin n),
      userLog (L.map fun e ↦ (⟨packRequest e.1, e.2⟩ : (_ : Fin n × SigningRequest) × _)) u =
        (userLog L u).map fun e ↦ (⟨⟨e.1.1, e.1.2⟩, e.2⟩ : (_ : SigningRequest) × _) := by
    intro L u
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x.1.1 = u
      · simp only [List.map_cons, userLog, List.filterMap_cons, packRequest, hx, ↓reduceIte]
        exact congrArg _ ih
      · simp only [List.map_cons, userLog, List.filterMap_cons, packRequest, hx, ↓reduceIte]
        exact ih
  change usersWinning z.2 z.1 =
    decide (SigningTranscript.NoLeafIndexReused
        (userLog (z.2.map fun e ↦ (⟨packRequest e.1, e.2⟩ : (_ : Fin n × SigningRequest) × _)) z.1.1) ∧
      ¬SufCma.SignerReturnedForgery
        (userLog (z.2.map fun e ↦ (⟨packRequest e.1, e.2⟩ : (_ : Fin n × SigningRequest) × _)) z.1.1)
        ⟨z.1.2.1, z.1.2.2.1⟩ z.1.2.2.2)
  rw [usersWinning, hlog, decide_eq_decide]
  simp only [SigningTranscript.NoLeafIndexReused, NoIndexReused, SufCma.SignerReturnedForgery,
    List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨hnodup, hfresh⟩
    refine ⟨hnodup, ?_⟩
    rintro ⟨_, ⟨e, he, rfl⟩, hreq, hsig⟩
    exact hfresh ⟨e, he, Prod.ext (congrArg SigningRequest.leafIndex hreq)
      (congrArg SigningRequest.message hreq), hsig⟩
  · rintro ⟨hnodup, hfresh⟩
    refine ⟨hnodup, ?_⟩
    rintro ⟨e, he, hreq, hsig⟩
    exact hfresh ⟨_, ⟨e, he, rfl⟩, by rw [Prod.ext_iff] at hreq; simp [hreq.1, hreq.2], hsig⟩

/-- From the random-oracle bound of `n` users: an adversary against `n` users of `xmssScheme` that
itself makes at most `q` calls of `π` and `π⁻¹` and at most `q` signing requests on every path wins
the game of `usersSufCma` with probability at most `ε q + usersCalls² / 2^509`. -/
theorem usersSufCma_xmssScheme_le (n q : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound xofReadingOf.cut schemeWithHash n ε)
    (adversary : Adversary n HashSig.PublicKey LeafIndex HashSig.Message Generic.Signature)
    (hq : ∀ pks, QueryCostAtMost (adversary pks) SufCma.adversaryPermutationCost q)
    (hn : ∀ pks, QueryCostAtMost (adversary pks) SufCma.signingRequestCost q) :
    Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (usersSufCma xmssScheme n) adversary)}[
        b = true] ≤
      ε q + ((usersCalls n q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let main := fun pks ↦ packForgery <$> simulateQ (translate packRequest id) (adversary pks)
  have hq' : ∀ pks, QueryCostAtMost (main pks) SufCma.adversaryPermutationCost q := fun pks ↦
    isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost packRequest id) (hq pks))
  have hn' : ∀ pks, QueryCostAtMost (main pks) SufCma.signingRequestCost q := fun pks ↦
    isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_signingRequestCost packRequest id) (hn pks))
  obtain ⟨h1, -⟩ := forgeryGame_le_rom keccakReading xofReadingOf (schemeWithHash.users n) main _
    (usersGame_cost n q main hq' hn')
  rw [usersSufCma_xmssScheme_eq]
  refine h1.trans (add_le_add ?_ le_rfl)
  exact hrom q _ fun pks ↦ romAdvOf_advHashCalls keccakReading xofReadingOf main q pks (hq' pks)

/-! ## The scheme of `Scheme/Spec.lean` -/

/-- For `Spec.scheme` and `n` users, from the random-oracle bound of `n` users of `schemeWithHash`:
the adversary cut to `c` own calls of `π` and `π⁻¹` and `c` signing requests wins the game without
counts with probability at most `ε c + usersCalls² / 2^509`. -/
theorem plainUsersGame_spec_le (n c : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound xofReadingOf.cut schemeWithHash n ε)
    (adversary : Adversary n Spec.Bytes (Fin (2 ^ Spec.H)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes) :
    Pr{let b ← runWithRandomPermutation
        (plainUsersGame Spec.scheme n fun pks ↦ truncateTwo (adversary pks) c c)}[b = true] ≤
      ε c + ((usersCalls n c : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let B : Adversary n Spec.Bytes (Fin (2 ^ Spec.H)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes :=
    fun pks ↦ truncateTwo (adversary pks) c c
  have hrpm := usersSufCma_xmssScheme_le n c ε hrom (Spec.encoding.usersAdversary B)
    (fun pks ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost _ _) (truncateTwo_permutationCost _ _ _)))
    (fun pks ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_signingRequestCost _ _) (truncateTwo_signingCost _ _ _)))
  exact (prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
    Spec.encoding.prEvent_users_le σ B).trans hrpm

/-- The work in the mode `{direct, sign, verifier}`. -/
theorem sum_signMode (c : QueryCounts) :
    ∑ kind ∈ ({.direct, .sign, .verifier} : Finset QueryKind), c kind =
      c .direct + (c .sign + c .verifier) := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

/-- Multi-user strong unforgeability of `Spec.scheme` in the counting mode
`{direct, sign, verifier}`, from a random-oracle bound for `n` users of `schemeWithHash`, with the
112 calls of an accepting verification taken off the budget. -/
theorem stronglyUnforgeable_signMode_of_muRom_accept {maxUsers bits : ℕ}
    (ε : ℕ → ℕ → ℝ≥0∞)
    (hrom : ∀ n, 1 ≤ n → n ≤ maxUsers →
      MuRomBound xofReadingOf.cut schemeWithHash n (ε n))
    (harith : ∀ n, 1 ≤ n → n ≤ maxUsers → ∀ q, 112 ≤ q →
      min 1 (ε n (q - 112) + ((usersCalls n (q - 112) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    Model.StronglyUnforgeable Spec.scheme maxUsers {.direct, .sign, .verifier} bits := by
  intro n hn1 hn2 q _ adversary
  unfold advantage
  by_cases hq : 112 ≤ q
  · refine (le_min (prEvent_le_one _) ?_).trans (harith n hn1 hn2 q hq)
    refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ (fun b ↦ b = true) fun σ ↦
      (prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans
        (prEvent_forgeryGame_le_plain Spec.scheme adversary (q - 112) (q - 112) σ))
      (plainUsersGame_spec_le n (q - 112) (ε n) (hrom n hn1 hn2) adversary)
    have := le_verifier_of_users_win spec_acceptCost σ adversary r hr hw.1
    obtain ⟨hwon, hs⟩ := hw
    simp only [QueryCounts.work] at hs
    rw [sum_signMode] at hs
    exact ⟨hwon, by omega, by omega⟩
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame Spec.scheme adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_) (le_trans ?_ bot_le)
    · have := le_verifier_of_users_win spec_acceptCost σ adversary r hr hw.1
      have hs := hw.2
      simp only [QueryCounts.work] at hs
      rw [sum_signMode] at hs
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

end leanXMSS.MultiUser

end
