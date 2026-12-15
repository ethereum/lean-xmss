module

public import Proof.Selected.Events

section

@[expose] public section

/-!
# A win is a selected first-lane or second-lane event

A winning forgery at leaf index `l` recovers the honest WOTS public key at `l`, or has a leaf or a
Merkle event (`winning_leafEvent_or_merkleEvent_or_honestEndpoints`). With the honest endpoints,
every forged value is honest at its digit, or the first dishonest chain's forged and honest walks
meet at one step (`honest_or_firstDishonestChain_hasStepCollision`). When every forged value is
honest, a coordinate is uncovered by the returned signatures, or the forgery repeats a returned
signature's codeword, chain values and path, so its encoding input differs and collides
(`winning_implies_encoding_or_selectedChainValueGuessed_or_selectedStructural`).

Splitting the encoding event on a cached selection, every win of the capped game with the encoding
trace is a `SelectedFirstLaneEvent` or a `SelectedSecondLaneEvent`
(`capped_winning_implies_selectedFirstLane_or_selectedSecondLane`), so the forging advantage is at
most the sum of their probabilities
(`capped_forgeAdvantage_le_selectedFirstLane_add_selectedSecondLane`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Selected

/-- Forged values recovering the honest endpoints at the forgery's leaf index are all honest at
their digits, or the first dishonest chain's forged and honest walks meet at one step. -/
theorem honest_or_firstDishonestChain_hasStepCollision
    (cache : QueryCache HashSpec) (outcome : GameOutcome) (encoding : Encoding)
    (hendpoints : recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
          outcome.forgery.leafIndex chain)
        encoding outcome.forgery.signature.chainValue =
      Concrete.CacheReplay.oneTimePublicKey cache outcome.secretKey.parameter
        outcome.secretKey.chainStart outcome.forgery.leafIndex) :
    (∀ chain, outcome.forgery.signature.chainValue chain =
        honestChainValue cache outcome chain (encoding chain)) ∨
      ∃ chain, IsFirstDishonestChain cache outcome encoding chain ∧
        Wots.HasStepCollision
          (Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain)
          (encoding chain).val (chainLength - 1 - (encoding chain).val)
          (outcome.forgery.signature.chainValue chain)
          (honestChainValue cache outcome chain (encoding chain)) := by
  by_cases hall : ∀ chain, outcome.forgery.signature.chainValue chain =
      honestChainValue cache outcome chain (encoding chain)
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨chain, hchain, hmin⟩ := WellFounded.has_min wellFounded_lt
      {chain | outcome.forgery.signature.chainValue chain ≠
        honestChainValue cache outcome chain (encoding chain)} hall
    refine ⟨chain, ⟨hchain, fun earlier hearlier => ?_⟩, ?_⟩
    · by_contra hne
      exact hmin earlier hne hearlier
    · have hend : Wots.recoverChain
            (Concrete.CacheView.chainStep cache outcome.secretKey.parameter
              outcome.forgery.leafIndex chain)
            (encoding chain) (outcome.forgery.signature.chainValue chain) =
          Wots.recoverChain
            (Concrete.CacheView.chainStep cache outcome.secretKey.parameter
              outcome.forgery.leafIndex chain)
            (encoding chain) (honestChainValue cache outcome chain (encoding chain)) := by
        rw [honestChainValue, Wots.recover_signChain_eq_publicChain]
        exact congrFun hendpoints chain
      rcases Wots.eq_or_hasStepCollision _ (encoding chain).val
          (chainLength - 1 - (encoding chain).val) _ _ hend with heq | hcollision
      · exact (hchain heq).elim
      · exact hcollision

/-- A returned signature at the forgery's leaf index is the honest signature at its codeword. -/
theorem returned_eq_signWithEncoding
    {cache : QueryCache HashSpec} {outcome : GameOutcome}
    (hconsistent : ConcreteOutcomeConsistent cache outcome)
    {message : Message} {signature : Signature}
    (hreturned : SigningTranscript.Returned outcome.signingLog
      ⟨outcome.forgery.leafIndex, message⟩ signature) :
    ∃ encoding, TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root
          outcome.forgery.leafIndex (message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
        outcome.forgery.leafIndex signature.randomness encoding := by
  obtain ⟨encoding, hdecode, hsignature⟩ :=
    hconsistent.signing ⟨outcome.forgery.leafIndex, message⟩ signature hreturned
  exact ⟨encoding, hdecode, hsignature⟩

/-- A leaf collision of the forged recovered endpoints with the honest WOTS public key, at a
decoded forged digest, is a winning leaf event. -/
theorem winningLeafEvent_of_hasLeafCollision
    {cache : QueryCache HashSpec} {outcome : GameOutcome}
    (hconsistent : ConcreteOutcomeConsistent cache outcome) (hwin : outcome.won = true)
    {encoding : Encoding}
    (hdecode : forgedEncoding? cache outcome = some encoding)
    (hcollision : Wots.HasLeafCollision
      (Concrete.CacheView.leafHash cache outcome.secretKey.parameter outcome.forgery.leafIndex)
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
          outcome.forgery.leafIndex chain)
        encoding outcome.forgery.signature.chainValue)
      (Concrete.CacheReplay.oneTimePublicKey cache outcome.secretKey.parameter
        outcome.secretKey.chainStart outcome.forgery.leafIndex)) :
    WinningGlobalBadEventOccurs cache outcome .leaf := by
  have hverified := ((GameOutcome.won_eq_true_iff outcome).mp hwin).2.2
  have hvalid := (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
  refine ⟨hwin, hverified, ?_⟩
  by_cases hsigned : ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex
  · obtain ⟨⟨requestLeafIndex, message⟩, signature, hreturned, hleafIndex⟩ := hsigned
    dsimp only at hleafIndex
    subst hleafIndex
    obtain ⟨signedEncoding, hsignedDecode, hsignature⟩ :=
      returned_eq_signWithEncoding hconsistent hreturned
    refine Or.inl ⟨⟨outcome.forgery.leafIndex, message⟩, signature, signedEncoding, encoding,
      hsignedDecode, hdecode, hreturned, rfl, ?_⟩
    have hsignedEndpoints : recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain)
          signedEncoding signature.chainValue =
        Concrete.CacheReplay.oneTimePublicKey cache outcome.secretKey.parameter
          outcome.secretKey.chainStart outcome.forgery.leafIndex := by
      rw [hsignature]
      exact Concrete.CacheReplay.recoveredEndpoints_signWithEncoding cache outcome.secretKey
        outcome.forgery.leafIndex signature.randomness signedEncoding
    show Wots.HasLeafCollision _ _ (recoveredEndpoints _ signedEncoding signature.chainValue)
    rw [hsignedEndpoints]
    exact hcollision
  · exact Or.inr ⟨encoding, hvalid, hsigned, hdecode, hcollision⟩

/-- A Merkle path collision of the forgery with the honest authentication path, at a decoded
forged digest, is a winning Merkle event. -/
theorem winningMerkleEvent_of_isXmssPathCollisionAt
    {cache : QueryCache HashSpec} {outcome : GameOutcome}
    (hconsistent : ConcreteOutcomeConsistent cache outcome) (hwin : outcome.won = true)
    {encoding : Encoding}
    (hdecode : forgedEncoding? cache outcome = some encoding) {level : Fin treeHeight}
    (hcollision : Merkle.IsXmssPathCollisionAt
      (Concrete.CacheView.nodeHash cache outcome.secretKey.parameter outcome.forgery.leafIndex)
      (Concrete.signaturePath outcome.forgery.signature)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
          outcome.forgery.leafIndex outcome.forgery.signature.randomness encoding))
      (Concrete.CacheView.leafHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain)
          encoding outcome.forgery.signature.chainValue))
      (Concrete.CacheReplay.leafAt cache outcome.secretKey.parameter
        outcome.secretKey.chainStart outcome.forgery.leafIndex) level) :
    WinningGlobalBadEventOccurs cache outcome .merkle := by
  have hverified := ((GameOutcome.won_eq_true_iff outcome).mp hwin).2.2
  have hvalid := (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
  refine ⟨hwin, level, hverified, ?_⟩
  by_cases hsigned : ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex
  · obtain ⟨⟨requestLeafIndex, message⟩, signature, hreturned, hleafIndex⟩ := hsigned
    dsimp only at hleafIndex
    subst hleafIndex
    obtain ⟨signedEncoding, hsignedDecode, hsignature⟩ :=
      returned_eq_signWithEncoding hconsistent hreturned
    refine Or.inl ⟨⟨outcome.forgery.leafIndex, message⟩, signature, signedEncoding, encoding,
      hsignedDecode, hdecode, hreturned, rfl, ?_⟩
    have hsignedPath : Concrete.signaturePath signature =
        Concrete.signaturePath
          (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
            outcome.forgery.leafIndex outcome.forgery.signature.randomness encoding) := by
      rw [hsignature]
      rfl
    have hsignedLeaf : Concrete.CacheView.leafHash cache outcome.secretKey.parameter
          outcome.forgery.leafIndex
          (recoveredEndpoints
            (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
              outcome.forgery.leafIndex chain)
            signedEncoding signature.chainValue) =
        Concrete.CacheReplay.leafAt cache outcome.secretKey.parameter
          outcome.secretKey.chainStart outcome.forgery.leafIndex := by
      rw [hsignature]
      exact Concrete.CacheReplay.leafHash_recovered_signWithEncoding cache outcome.secretKey
        outcome.forgery.leafIndex signature.randomness signedEncoding
    show Merkle.IsXmssPathCollisionAt _ _ (Concrete.signaturePath signature) _
      (Concrete.CacheView.leafHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain)
          signedEncoding signature.chainValue)) level
    rw [hsignedPath, hsignedLeaf]
    exact hcollision
  · exact Or.inr ⟨encoding, hvalid, hsigned, hdecode, hcollision⟩

/-- A winning forgery has a leaf or a Merkle event, or its forged digest decodes to an encoding
whose recovered endpoints are the honest WOTS public key at its leaf index, along the honest
authentication path. -/
theorem winning_leafEvent_or_merkleEvent_or_honestEndpoints
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (hconsistent : ConcreteOutcomeConsistent cache outcome) (hwin : outcome.won = true) :
    WinningGlobalBadEventOccurs cache outcome .leaf ∨
      WinningGlobalBadEventOccurs cache outcome .merkle ∨
        ∃ encoding, forgedEncoding? cache outcome = some encoding ∧
          recoveredEndpoints
              (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
                outcome.forgery.leafIndex chain)
              encoding outcome.forgery.signature.chainValue =
            Concrete.CacheReplay.oneTimePublicKey cache outcome.secretKey.parameter
              outcome.secretKey.chainStart outcome.forgery.leafIndex ∧
          Merkle.SamePathSegment (Concrete.signaturePath outcome.forgery.signature)
            (Concrete.signaturePath
              (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
                outcome.forgery.leafIndex outcome.forgery.signature.randomness encoding))
            0 treeHeight := by
  have hverified := ((GameOutcome.won_eq_true_iff outcome).mp hwin).2.2
  have hforgedVerify :
      Concrete.verifyFromCache cache outcome.publicKey outcome.forgery.leafIndex
        outcome.forgery.message outcome.forgery.signature = true := by
    rw [← hconsistent.verification]
    exact hverified
  rw [hconsistent.key] at hforgedVerify
  have hparam : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).parameter =
      outcome.secretKey.parameter := by
    rw [Concrete.CacheReplay.publicKeyFromCache]
  have hpkRoot : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).root =
      outcome.secretKey.root := by
    rw [hconsistent.secretRoot, hconsistent.key]
  have hpublicRoot : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).root =
      Concrete.CacheReplay.treeNode cache outcome.secretKey.parameter
        outcome.secretKey.chainStart treeHeight Concrete.rootNode := by
    rw [Concrete.CacheReplay.publicKeyFromCache]
  obtain ⟨encoding, hdecode, hroot⟩ :=
    (Concrete.verifyFromCache_eq_true_iff cache
      (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey)
      outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature).mp
      hforgedVerify
  rw [hparam, hpublicRoot] at hroot
  rw [hparam, hpkRoot] at hdecode
  have hhonestRoot := Concrete.CacheReplay.authenticationPath_ascends_to_root cache
    outcome.secretKey outcome.forgery.leafIndex outcome.forgery.signature.randomness encoding
  rcases Merkle.sameXmssPath_or_hasCollision _ _ _ _ _ (hroot.trans hhonestRoot.symm) with
    ⟨hleaf, hpath⟩ | ⟨level, hlevel⟩
  · rcases Wots.eq_or_hasLeafCollision _ _ _ hleaf with hendpoints | hcollision
    · exact Or.inr (Or.inr ⟨encoding, hdecode, hendpoints, hpath⟩)
    · exact Or.inl (winningLeafEvent_of_hasLeafCollision hconsistent hwin hdecode hcollision)
  · exact Or.inr (Or.inl
      (winningMerkleEvent_of_isXmssPathCollisionAt hconsistent hwin hdecode hlevel))

/-- A coordinate at an unsigned leaf index is not covered by the returned signatures. -/
theorem not_mem_returnedChainValueCovered_of_unsigned
    {cache : QueryCache HashSpec} {outcome : GameOutcome}
    (hunsigned : ¬∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex)
    (chain : ChainIndex) (digit : Digit) :
    (outcome.forgery.leafIndex, digit) ∉
      CappedChain.ReturnedChainValueCovered cache outcome.secretKey outcome.signingLog chain := by
  intro hmem
  rw [CappedChain.returnedChainValueCovered_iff] at hmem
  obtain ⟨request, signature, _encoding, hreturned, _hdecode, hleafIndex, _hdigit⟩ := hmem
  exact hunsigned ⟨request, signature, hreturned, hleafIndex.symm⟩

/-- At a signed leaf index, a forged digit below the returned codeword's digit is not covered by
the returned signatures. -/
theorem not_mem_returnedChainValueCovered_of_lt_signed
    {cache : QueryCache HashSpec} {outcome : GameOutcome}
    (hvalid : SigningTranscript.Valid outcome.signingLog)
    {message : Message} {signature : Signature} {signedEncoding : Encoding}
    (hreturned : SigningTranscript.Returned outcome.signingLog
      ⟨outcome.forgery.leafIndex, message⟩ signature)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root
        outcome.forgery.leafIndex (message, signature.randomness)) = some signedEncoding)
    (chain : ChainIndex) (digit : Digit) (hlt : digit < signedEncoding chain) :
    (outcome.forgery.leafIndex, digit) ∉
      CappedChain.ReturnedChainValueCovered cache outcome.secretKey outcome.signingLog chain := by
  intro hmem
  rw [CappedChain.returnedChainValueCovered_iff] at hmem
  obtain ⟨request, otherSignature, otherEncoding, hotherReturned, hotherDecode, hleafIndex,
    hdigit⟩ := hmem
  obtain ⟨hrequest, hsignature⟩ := SigningTranscript.returned_eq_of_same_leafIndex hvalid
    hreturned hotherReturned hleafIndex
  subst hrequest
  subst hsignature
  rw [hsignedDecode] at hotherDecode
  cases hotherDecode
  exact absurd hdigit (not_le_of_gt hlt)

/-- A winning forgery that sends the honest values of a returned signature's codeword at its leaf
index, along the honest authentication path, differs from that signature in its encoding input,
which collides with it: a winning encoding event. -/
theorem winningEncodingEvent_of_honest_at_signedEncoding
    {cache : QueryCache HashSpec} {outcome : GameOutcome} (hwin : outcome.won = true)
    {message : Message} {signature : Signature} {encoding : Encoding}
    (hreturned : SigningTranscript.Returned outcome.signingLog
      ⟨outcome.forgery.leafIndex, message⟩ signature)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root
        outcome.forgery.leafIndex (message, signature.randomness)) = some encoding)
    (hsignature : signature = Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
      outcome.forgery.leafIndex signature.randomness encoding)
    (hdecode : forgedEncoding? cache outcome = some encoding)
    (hhonest : ∀ chain, outcome.forgery.signature.chainValue chain =
      honestChainValue cache outcome chain (encoding chain))
    (hpath : Merkle.SamePathSegment (Concrete.signaturePath outcome.forgery.signature)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
          outcome.forgery.leafIndex outcome.forgery.signature.randomness encoding))
      0 treeHeight) :
    WinningOutcomeBadEventOccurs cache outcome .encoding := by
  obtain ⟨_hvalid, hnotContains, hverified⟩ := (GameOutcome.won_eq_true_iff outcome).mp hwin
  have hinput : (message, signature.randomness) ≠
      (outcome.forgery.message, outcome.forgery.signature.randomness) := by
    intro hinput
    have hmessage : message = outcome.forgery.message := congrArg Prod.fst hinput
    have hrandomness : signature.randomness = outcome.forgery.signature.randomness :=
      congrArg Prod.snd hinput
    have hchainValue : signature.chainValue = outcome.forgery.signature.chainValue := by
      funext chain
      rw [hhonest chain, hsignature]
      rfl
    have hauthPath : signature.authPath = outcome.forgery.signature.authPath := by
      rw [Concrete.same_signaturePath_iff.mp hpath, hsignature]
      rfl
    apply hnotContains
    obtain ⟨entry, hmem, hrequest, hentrySignature⟩ := hreturned
    refine ⟨entry, hmem, ?_, ?_⟩
    · rw [hrequest, hmessage]
      rfl
    · rw [hentrySignature]
      congr 1
      cases hforged : outcome.forgery.signature
      cases signature
      simp_all
  exact ⟨hwin, hverified, Or.inl ⟨⟨outcome.forgery.leafIndex, message⟩, signature,
    encoding, encoding, hsignedDecode, hdecode, hreturned, rfl,
    TargetSum.hash_collision_of_same_decodedEncoding _ hinput hsignedDecode hdecode⟩⟩

/-- Every consistent winning outcome has an encoding event, a guessed chain value, or a selected
structural collision. -/
theorem winning_implies_encoding_or_selectedChainValueGuessed_or_selectedStructural
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (hconsistent : ConcreteOutcomeConsistent cache outcome) (hwin : outcome.won = true) :
    WinningOutcomeBadEventOccurs cache outcome .encoding ∨
      SelectedChainValueGuessed cache outcome ∨
        SelectedStructuralCollision cache outcome := by
  have hvalid := ((GameOutcome.won_eq_true_iff outcome).mp hwin).1
  rcases winning_leafEvent_or_merkleEvent_or_honestEndpoints cache outcome hconsistent hwin with
    hleaf | hmerkle | ⟨encoding, hdecode, hendpoints, hpath⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl hleaf)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hmerkle)))
  rcases honest_or_firstDishonestChain_hasStepCollision cache outcome encoding hendpoints with
    hhonest | ⟨chain, hfirst, hcollision⟩
  · by_cases hsigned : ∃ request signature,
        SigningTranscript.Returned outcome.signingLog request signature ∧
          request.leafIndex = outcome.forgery.leafIndex
    · obtain ⟨⟨requestLeafIndex, message⟩, signature, hreturned, hleafIndex⟩ := hsigned
      dsimp only at hleafIndex
      subst hleafIndex
      obtain ⟨signedEncoding, hsignedDecode, hsignature⟩ :=
        returned_eq_signWithEncoding hconsistent hreturned
      by_cases hencoding : signedEncoding = encoding
      · subst hencoding
        exact Or.inl (winningEncodingEvent_of_honest_at_signedEncoding hwin hreturned
          hsignedDecode hsignature hdecode hhonest hpath)
      · obtain ⟨chain, hlt⟩ := TargetSum.exists_forged_lt_signed
          (TargetSum.decodeDigest_eq_some_iff.mp hsignedDecode).2
          (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2 hencoding
        exact Or.inr (Or.inl ⟨hwin, encoding, hdecode, hhonest, chain,
          not_mem_returnedChainValueCovered_of_lt_signed hvalid hreturned hsignedDecode
            chain _ hlt⟩)
    · exact Or.inr (Or.inl ⟨hwin, encoding, hdecode, hhonest, ⟨0, by decide⟩,
        not_mem_returnedChainValueCovered_of_unsigned hsigned _ _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hwin, encoding, hdecode, chain, hfirst, hcollision⟩))

/-- Every winning execution of the capped game with the encoding trace is a selected first-lane
or a selected second-lane event. -/
theorem capped_winning_implies_selectedFirstLane_or_selectedSecondLane
    (adversary : Adversary) (execution : CappedEncodingTraceExecution)
    (hmem : execution ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hwin : execution.1.won = true) :
    SelectedFirstLaneEvent execution ∨ SelectedSecondLaneEvent execution := by
  have hcache : (execution.1, execution.2.1.1) ∈ support
      (detailedGameWithCache Concrete.scheme adversary) := by
    rw [← cappedDetailedGameWithEncodingTrace_cache_projection, support_map]
    exact ⟨execution, hmem, rfl⟩
  rcases winning_implies_encoding_or_selectedChainValueGuessed_or_selectedStructural
      execution.2.1.1 execution.1 (capped_detailed_execution_consistent adversary _ hcache)
      hwin with hencoding | hguessed | hstructural
  · by_cases hcachedSelection : WinningCachedSelectionOccurs execution
    · exact Or.inr (Or.inl hcachedSelection)
    · exact Or.inl (Or.inl ⟨hencoding, hcachedSelection⟩)
  · exact Or.inl (Or.inr hguessed)
  · exact Or.inr (Or.inr hstructural)

/-- The forging advantage is at most the selected first lane's probability plus the selected
second lane's. -/
theorem capped_forgeAdvantage_le_selectedFirstLane_add_selectedSecondLane
    (adversary : Adversary) :
    forgeAdvantage Concrete.scheme adversary ≤
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedFirstLaneEvent x] +
        Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedSecondLaneEvent x] := by
  calc
    forgeAdvantage Concrete.scheme adversary =
        Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[execution.1.won = true] := by
      rw [forgeAdvantage_eq_detailedGameWithCache,
        ← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]
    _ ≤ Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[
          SelectedFirstLaneEvent execution ∨ SelectedSecondLaneEvent execution] := by
      apply prEvent_mono_of_support
      intro execution hmem hwin
      exact capped_winning_implies_selectedFirstLane_or_selectedSecondLane
        adversary execution hmem hwin
    _ ≤ _ := prEvent_or_le _ _ _

end leanXMSS.Security.Selected
end

end
