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
`Scheme/Spec.lean` in the counting mode `{direct, signingRequests, verifier}`
(`stronglyUnforgeable_signMode_of_muRom_accept`).

The adversary is cut to `q - 126` own calls of `π` and `π⁻¹` and `q - 126` signing requests (an
accepting verification makes at least 126 calls of `π`): a run that it wins with work at most `q`
in the mode has at most that many of each, so the cut adversary wins it too, in the game without
counts (`prEvent_forgeryGame_le_plain`). `Spec.scheme b` is `Rpm.xmssScheme` of the pruning `b` in a byte encoding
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
adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at most `r` signing requests:
key generation for each user (`n · keygenCost`), the adversary's calls (`q`), the signer for each
request (`signCost · r`) and the verification of the forgery (`verifyCost`). -/
def usersCallsCut (n q r : ℕ) : ℕ :=
  n * keygenCost + (q + signCost * r) + verifyCost

/-- `usersCallsCut` with as many signing requests as own calls. -/
def usersCalls (n q : ℕ) : ℕ := usersCallsCut n q q

/-- Pack a request of `n` users of `xmssScheme` as a request of `n` users of `schemeWithHash`. -/
def packRequest {n : ℕ} (r : Fin n × LeafIndex × HashSig.Message) : Fin n × SigningRequest :=
  (r.1, ⟨r.2.1, r.2.2⟩)

/-- Pack a forgery of `n` users of `xmssScheme` as a forgery of `n` users of `schemeWithHash`. -/
def packForgery {n : ℕ} (f : Fin n × HashSig.Message × Generic.Signature) : Fin n × Forgery :=
  (f.1, ⟨f.2.1, f.2.2⟩)

section Pruned

variable [Pruning]

/-- The game of `n` users of `schemeWithHash` over `π`, with an adversary that itself makes at most
`q` calls of `π` and `π⁻¹` and at most `r` signing requests on every path, makes at most
`usersCallsCut n q r` calls of `π` and `π⁻¹` on every path. -/
theorem usersGame_cost (n q r : ℕ)
    (main : (Fin n → HashSig.PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin n × SigningRequest) →ₒ Option Generic.Signature))
        (Fin n × Forgery))
    (hq : ∀ pks, QueryCostAtMost (main pks) SufCma.adversaryPermutationCost q)
    (hn : ∀ pks, QueryCostAtMost (main pks) SufCma.signingRequestCost r) :
    QueryCostAtMost (SufCma.forgeryGame ((schemeWithHash.users n).overPermutation keccakReading
      xofReadingOf.len xofReadingOf.rd) main) permutationCallCost (usersCallsCut n q r) := by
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
          forgery.2.message forgery.2.signature)) _ _
    rw [Verification.simulateQ_verifyWithHash]
    exact verify_cost (publicKeys forgery.1) forgery.2.message forgery.2.signature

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
        z.1.2.1 z.1.2.2) =
      Verification.verify queryPermutation (keys.1 z.1.1) z.1.2.1 z.1.2.2 :=
    Verification.simulateQ_verifyWithHash (keys.1 z.1.1) z.1.2.1 z.1.2.2
  change Verification.verify queryPermutation (keys.1 z.1.1) z.1.2.1 z.1.2.2 >>= _ =
    simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
      (Verification.verifyWithHash (m := OracleComp SchemeHashSpec) (keys.1 z.1.1)
        z.1.2.1 z.1.2.2) >>= _
  rw [hver]
  refine bind_congr fun v ↦ congrArg pure (congrArg (· && v) ?_)
  have hlog : ∀ (L : QueryLog (SigningOracle n LeafIndex HashSig.Message Generic.Signature))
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
      ¬SufCma.SignerReturnedForgery SigningRequest.message
        (userLog (z.2.map fun e ↦ (⟨packRequest e.1, e.2⟩ : (_ : Fin n × SigningRequest) × _)) z.1.1)
        z.1.2.1 z.1.2.2)
  rw [usersWinning, hlog, decide_eq_decide]
  simp only [SigningTranscript.NoLeafIndexReused, SingleUser.NoIndexReused,
    SufCma.SignerReturnedForgery, List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨hnodup, hfresh⟩
    refine ⟨hnodup, ?_⟩
    rintro ⟨_, ⟨e, he, rfl⟩, hm, hsig⟩
    exact hfresh ⟨e, he, hm, hsig⟩
  · rintro ⟨hnodup, hfresh⟩
    refine ⟨hnodup, ?_⟩
    rintro ⟨e, he, hm, hsig⟩
    exact hfresh ⟨_, ⟨e, he, rfl⟩, hm, hsig⟩

/-- From the random-oracle bound of `n` users: an adversary against `n` users of `xmssScheme` that
itself makes at most `q` calls of `π` and `π⁻¹` and at most `r` signing requests on every path wins
the game of `usersSufCma` with probability at most `ε q + usersCallsCut² / 2^509`. -/
theorem usersSufCma_xmssScheme_le (n q r : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound xofReadingOf.cut schemeWithHash n ε)
    (adversary : Adversary n HashSig.PublicKey LeafIndex HashSig.Message Generic.Signature)
    (hq : ∀ pks, QueryCostAtMost (adversary pks) SufCma.adversaryPermutationCost q)
    (hn : ∀ pks, QueryCostAtMost (adversary pks) SufCma.signingRequestCost r) :
    Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (usersSufCma xmssScheme n) adversary)}[
        b = true] ≤
      ε q + ((usersCallsCut n q r : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let main := fun pks ↦ packForgery <$> simulateQ (translate packRequest id) (adversary pks)
  have hq' : ∀ pks, QueryCostAtMost (main pks) SufCma.adversaryPermutationCost q := fun pks ↦
    isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost packRequest id) (hq pks))
  have hn' : ∀ pks, QueryCostAtMost (main pks) SufCma.signingRequestCost r := fun pks ↦
    isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_signingRequestCost packRequest id) (hn pks))
  obtain ⟨h1, -⟩ := forgeryGame_le_rom keccakReading xofReadingOf (schemeWithHash.users n) main _
    (usersGame_cost n q r main hq' hn')
  rw [usersSufCma_xmssScheme_eq]
  refine h1.trans (add_le_add ?_ le_rfl)
  exact hrom q _ fun pks ↦ romAdvOf_advHashCalls keccakReading xofReadingOf main q pks (hq' pks)

end Pruned

/-! ## The scheme of `Scheme/Spec.lean` -/

variable (b : Fin (Spec.H + 1))

/-- For `Spec.scheme b` and `n` users, from the random-oracle bound of `n` users of
`schemeWithHash` of the pruning `b`: the adversary cut to `c` own calls of `π` and `π⁻¹` and `r`
signing requests wins the game without counts with probability at most
`ε c + usersCallsCut² / 2^509`. -/
theorem plainUsersGame_spec_le (n c r : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound xofReadingOf.cut (@schemeWithHash (Spec.pruning b)) n ε)
    (adversary : Adversary n Spec.Bytes (Fin (2 ^ b.val)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes) :
    Pr{let w ← runWithRandomPermutation
        (plainUsersGame (Spec.scheme b) n fun pks ↦ truncateTwo (adversary pks) c r)}[w = true] ≤
      ε c + ((usersCallsCut n c r : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let := Spec.pruning b
  let B : Adversary n Spec.Bytes (Fin (2 ^ b.val)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes :=
    fun pks ↦ truncateTwo (adversary pks) c r
  have hrpm := usersSufCma_xmssScheme_le n c r ε hrom ((Spec.encoding b).usersAdversary B)
    (fun pks ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost _ _) (truncateTwo_permutationCost _ _ _)))
    (fun pks ↦ isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_signingRequestCost _ _) (truncateTwo_signingCost _ _ _)))
  exact (prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
    (Spec.encoding b).prEvent_users_le σ B).trans hrpm

/-- The work in the mode `{direct, signingRequests, verifier}`. -/
theorem sum_signMode (c : QueryCounts) :
    ∑ kind ∈ ({.direct, .signingRequests, .verifier} : Finset QueryKind), c kind =
      c .direct + (c .signingRequests + c .verifier) := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

/-- Multi-user strong unforgeability of `Spec.scheme b` in the counting mode
`{direct, signingRequests, verifier}`, from a random-oracle bound for `n` users of `schemeWithHash` of the
pruning `b`, with the
126 calls of an accepting verification taken off the budget, for every bound `maxSignings` on the
signing requests for the user of the forgery. -/
theorem stronglyUnforgeable_signMode_of_muRom_accept {maxUsers maxSignings bits : ℕ}
    (ε : ℕ → ℕ → ℝ≥0∞)
    (hrom : ∀ n, 1 ≤ n → n ≤ maxUsers →
      MuRomBound xofReadingOf.cut (@schemeWithHash (Spec.pruning b)) n (ε n))
    (harith : ∀ n, 1 ≤ n → n ≤ maxUsers → ∀ q, 126 ≤ q →
      min 1 (ε n (q - 126) + ((usersCalls n (q - 126) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    Model.StronglyUnforgeable (Spec.scheme b) maxUsers maxSignings {.direct, .signingRequests, .verifier} bits := by
  intro n hn1 hn2 q _ adversary
  unfold advantage
  by_cases hq : 126 ≤ q
  · refine (le_min (prEvent_le_one _) ?_).trans (harith n hn1 hn2 q hq)
    refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ (fun b ↦ b = true) fun σ ↦
      (prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans
        (prEvent_forgeryGame_le_plain (Spec.scheme b) adversary (q - 126) (q - 126) σ))
      (plainUsersGame_spec_le b n (q - 126) (q - 126) (ε n) (hrom n hn1 hn2) adversary)
    have := le_verifier_of_users_win (spec_acceptCost b) σ adversary r hr hw.1
    obtain ⟨hwon, hs, -⟩ := hw
    simp only [QueryCounts.work] at hs
    rw [sum_signMode] at hs
    exact ⟨hwon, by omega, by omega⟩
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame (Spec.scheme b) adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_) (le_trans ?_ bot_le)
    · have := le_verifier_of_users_win (spec_acceptCost b) σ adversary r hr hw.1
      have hs := hw.2.1
      simp only [QueryCounts.work] at hs
      rw [sum_signMode] at hs
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

/-! ## One user, in the counting mode `{direct, verifier}` -/

/-- The work in the mode `{direct, verifier}`. -/
theorem sum_directVerifier (c : QueryCounts) :
    ∑ kind ∈ ({.direct, .verifier} : Finset QueryKind), c kind = c .direct + c .verifier :=
  Finset.sum_pair (by decide)

section OneUser

variable {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- The counted run adds one `signingRequests` for each entry it adds to the transcript, and no
`targetSigningRequests`. -/
theorem usersRun_sign_add_length (scheme : SignatureScheme Seed PK SK Index M Sig) {n : ℕ}
    (secretKeys : Fin n → SK) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + SigningOracle n Index M Sig) α)
    (L : QueryLog (SigningOracle n Index M Sig)) (C : QueryCounts)
    (z : α × (QueryLog (SigningOracle n Index M Sig) × QueryCounts))
    (hz : z ∈ support ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C))) :
    z.2.2 .signingRequests + L.length = C .signingRequests + z.2.1.length ∧ z.2.2 .targetSigningRequests = C .targetSigningRequests := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  | query_bind t k ih =>
    rcases t with t | ⟨u, idx, m⟩
    · rw [usersRun_query_bind_inl, mem_support_bind_iff] at hz
      obtain ⟨a, -, hz⟩ := hz
      obtain ⟨h1, h2⟩ := ih a _ _ hz
      rw [counts_direct_signingRequests] at h1
      refine ⟨h1, h2.trans ?_⟩
      simp [QueryCounts.single]
    · rw [usersRun_query_bind_inr, mem_support_bind_iff] at hz
      obtain ⟨a, -, hz⟩ := hz
      obtain ⟨h1, h2⟩ := ih a.1 _ _ hz
      rw [counts_sign_signingRequests, List.length_append, List.length_singleton] at h1
      refine ⟨by omega, h2.trans ?_⟩
      simp [QueryCounts.single]

/-- With one user, every signing request is for the user of the forgery: a run of the statement's
game counts as many of each. -/
theorem signingRequests_eq_targetSigningRequests_one (scheme : SignatureScheme Seed PK SK Index M Sig)
    (σ : Equiv.Perm KeccakState) (adversary : Adversary 1 PK Index M Sig) (r : GameResult)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (forgeryGame scheme adversary))) :
    r.counts .signingRequests = r.counts .targetSigningRequests := by
  have hr' := support_simulateQ_subset _ _ hr
  rw [forgeryGame_eq_users, support_map] at hr'
  obtain ⟨r, hr', rfl⟩ := hr'
  simp only [usersGame, usersTail, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hr'
  obtain ⟨keys, -, z, hz, v, -, rfl⟩ := hr'
  obtain ⟨h, h'⟩ := usersRun_sign_add_length scheme _ _ [] 0 z hz
  have hall : z.2.1.countP (fun entry ↦ entry.1.1 = z.1.1) = z.2.1.length :=
    List.countP_eq_length.mpr fun entry _ ↦ by simp [Fin.fin_one_eq_zero entry.1.1,
      Fin.fin_one_eq_zero z.1.1]
  simp only [QueryCounts.single, Pi.add_apply, Pi.single_eq_same, List.length_nil, add_zero,
    Pi.zero_apply, zero_add] at h h' ⊢
  simp [hall, h, h']

end OneUser

/-- Strong unforgeability of `Spec.scheme b` for one user in the counting mode `{direct, verifier}`,
from a random-oracle bound for one user of `schemeWithHash` of the pruning `b`, with the 126 calls
of an accepting verification taken off the budget: the adversary is cut to `q - 126` own calls and
`maxSignings` signing requests, every one of them for the user of the forgery. -/
theorem stronglyUnforgeable_one_of_muRom_accept {maxSignings bits : ℕ} (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound xofReadingOf.cut (@schemeWithHash (Spec.pruning b)) 1 ε)
    (harith : ∀ q, 126 ≤ q →
      min 1 (ε (q - 126) + ((usersCallsCut 1 (q - 126) maxSignings : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    Model.StronglyUnforgeable (Spec.scheme b) 1 maxSignings {.direct, .verifier} bits := by
  intro n hn1 hn2 q _ adversary
  obtain rfl : n = 1 := le_antisymm hn2 hn1
  unfold advantage
  by_cases hq : 126 ≤ q
  · refine (le_min (prEvent_le_one _) ?_).trans (harith q hq)
    refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ (fun b ↦ b = true) fun σ ↦
      (prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans
        (prEvent_forgeryGame_le_plain (Spec.scheme b) adversary (q - 126) maxSignings σ))
      (plainUsersGame_spec_le b 1 (q - 126) maxSignings ε hrom adversary)
    have := le_verifier_of_users_win (spec_acceptCost b) σ adversary r hr hw.1
    have hst := signingRequests_eq_targetSigningRequests_one (Spec.scheme b) σ adversary r hr
    obtain ⟨hwon, hs, ht⟩ := hw
    simp only [QueryCounts.work] at hs
    rw [sum_directVerifier] at hs
    exact ⟨hwon, by omega, by omega⟩
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame (Spec.scheme b) adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_) (le_trans ?_ bot_le)
    · have := le_verifier_of_users_win (spec_acceptCost b) σ adversary r hr hw.1
      have hs := hw.2.1
      simp only [QueryCounts.work] at hs
      rw [sum_directVerifier] at hs
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

end leanXMSS.MultiUser

end
