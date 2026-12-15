module

public import Proof.SecondLane.Merkle

section

@[expose] public section

/-!
# The global Merkle bad event as a fresh collision

After a supported key generation, a global Merkle bad event of the detailed game is an adaptive
fresh digest collision against key generation's Merkle targets
(`globalMerkle_event_afterKeygen_orientation`, from
`CappedMerkle.merkle_event_afterKeygen_orientation` at the event's level).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

theorem globalMerkle_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hevent : GlobalOutcomeBadEventOccurs execution.2 execution.1 .merkle) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (CappedMerkle.keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨level, hlevel⟩ := hevent
  exact CappedMerkle.merkle_event_afterKeygen_orientation adversary keyResult
    hkeygen execution hafter level hlevel

end leanXMSS.Security
end

end
