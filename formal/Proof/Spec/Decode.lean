module

public import Proof.Spec.BridgeVerify
public import Proof.Generic.Definitions

@[expose] public section

/-!
# Decoding

Every 32-byte seed and message is the encoding of one of the proofs' seeds and messages, a uniform
seed decodes to a uniform seed, and every string of `SIG` bytes is the encoding of its decoding as a
signature; the spec's verifier accepts no other length.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig Generic

theorem decSeed_bijective : Function.Bijective decSeed := by
  refine ⟨fun a b h ↦ ?_, fun v ↦ ⟨⟨(littleEndianBytes 32 v).toArray, by simp [littleEndianBytes]⟩,
    ?_⟩⟩
  · have h' := congrArg (fun s : MasterSeed ↦ littleEndianBytes 32 s) h
    simp only [← seed_toList] at h'
    exact Vector.toList_inj.mp h'
  · rw [decSeed, Vector.toList_mk, List.toList_toArray, le32_eq]
    exact ofBytes_le 32 v

/-- A uniform 32-byte seed decodes to a uniform seed of the proofs. -/
theorem decSeed_uniform :
    decSeed <$> ($ᵗ Vector UInt8 32 : ProbComp _) =ᵈ sampleMasterSeed := by
  let := SampleableType.ofFintype MasterSeed
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective decSeed_bijective

theorem decMessage_injective : Function.Injective decMessage := fun a b h ↦ by
  have h' := congrArg encMessage h
  rw [encMessage_decMessage, encMessage_decMessage] at h'
  exact Vector.toList_inj.mp h'

theorem decIndex_injective {b : Fin (H + 1)} : Function.Injective (decIndex (b := b)) :=
  fun _ _ h ↦ Fin.ext (by simpa [decIndex] using congrArg Fin.val h)

/-- `c` hash values of `c * N` bytes, encoded again, are these bytes. -/
theorem flatMap_decDigest {c : ℕ} {l : Bytes} (hl : l.length = c * N) :
    (List.ofFn fun i : Fin c ↦ decDigest ((chunks l N).getD i.val [])).flatMap encDigest = l := by
  have hlen := toChunks_length N (by decide) c l hl
  rw [List.flatMap_def, List.map_ofFn]
  have hfun : (encDigest ∘ fun i : Fin c ↦ decDigest ((chunks l N).getD i.val [])) =
      fun i : Fin c ↦ (chunks l N).getD i.val [] :=
    funext fun i ↦ encDigest_decDigest (toChunks_getD_length N (by decide) c l hl i.isLt)
  unfold chunks at hfun ⊢
  rw [hfun, ofFn_getD _ _ hlen]
  exact flatten_toChunks N (by decide) _ l le_rfl

/-- Every string of `SIG` bytes is the encoding of its decoding. -/
theorem encSignature_decSignature {b : Bytes} (h : b.length = SIG) :
    encSignature (decSignature b) = b := by
  have hS : SIG = 4 + N + V * N + H * N := rfl
  have h1 : be 4 (toNat (b.take 4) % 2 ^ 32) = b.take 4 := by
    rw [show (2 : ℕ) ^ 32 = 256 ^ 4 by norm_num, be_mod]
    have hl : (b.take 4).length = 4 := by rw [List.length_take]; omega
    simpa only [hl] using be_toNat (b.take 4)
  have h2 : encRandomizer (decRandomizer ((b.drop 4).take N)) = (b.drop 4).take N :=
    encRandomizer_decRandomizer (by rw [List.length_take, List.length_drop]; omega)
  have h3 := flatMap_decDigest (c := V) (l := (b.drop (4 + N)).take (V * N))
    (by rw [List.length_take, List.length_drop]; omega)
  have h4 := flatMap_decDigest (c := H) (l := b.drop (4 + N + V * N))
    (by rw [List.length_drop]; omega)
  simp only [encSignature, decSignature]
  rw [h1, h2]
  erw [h3, h4]
  simp only [← List.drop_drop, List.append_assoc, List.take_append_drop]

/-- The spec's verifier accepts only signatures of `SIG` bytes. -/
theorem verify_length (σ : Equiv.Perm KeccakState) (pk m sig : Bytes)
    (h : runFixed σ (verify pk m sig) = true) : sig.length = SIG := by
  unfold verify at h
  split at h
  · simp at h
  · next hlen => exact by_contra fun h' ↦ hlen (.inr (.inr h'))

end leanXMSS.Spec
