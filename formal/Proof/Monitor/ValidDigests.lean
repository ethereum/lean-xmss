module

public import Proof.Chains.TreeCaches
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# Valid digests exist

`TargetSum.ValidDigest` holds the digests that decode to an encoding (`TargetSum.decodeDigest`), the
only ones the capped signer installs, and `TargetSum.validDigests` collects them. They are not empty
(`TargetSum.validDigests_card_pos`): `TargetSum.digestEncoding` is onto and
`TargetSum.exampleValidEncoding` meets the target sum. `CappedEncodingMonitor` charges each pending
digest one over their number.
-/

open OracleComp ENNReal

namespace leanXMSS.Security

namespace TargetSum

def ValidDigest (digest : Digest) : Prop :=
  ∃ encoding, decodeDigest digest = some encoding

noncomputable instance : DecidablePred ValidDigest :=
  Classical.decPred _

noncomputable def validDigests : Finset Digest :=
  Finset.univ.filter ValidDigest

def exampleValidEncoding : Encoding := fun chain =>
  if chain.val < 53 then ⟨3, by decide⟩ else if chain.val = 53 then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem exampleValidEncoding_valid : Valid exampleValidEncoding := by
  unfold Valid sum
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [exampleValidEncoding, targetSum, numChains, chainLength,
    Finset.sum_range_succ]

theorem card_digest_eq_card_encoding :
    Fintype.card Digest = Fintype.card Encoding := by
  simp [Encoding]
  norm_num [digestBits, chainLength, winternitzBits, numChains]

theorem digestEncoding_surjective : Function.Surjective digestEncoding :=
  ((Fintype.bijective_iff_injective_and_card digestEncoding).2
    ⟨digestEncoding_injective, card_digest_eq_card_encoding⟩).2

theorem validDigests_nonempty : validDigests.Nonempty := by
  obtain ⟨digest, hdigest⟩ := digestEncoding_surjective exampleValidEncoding
  refine ⟨digest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine ⟨exampleValidEncoding, decodeDigest_eq_some_iff.mpr ?_⟩
  exact ⟨hdigest, exampleValidEncoding_valid⟩

theorem validDigests_card_pos : 0 < validDigests.card :=
  Finset.card_pos.mpr validDigests_nonempty

end TargetSum

end leanXMSS.Security
end

end
