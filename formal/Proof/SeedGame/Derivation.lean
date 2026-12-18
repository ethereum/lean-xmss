module

public import Proof.Reduction.TrialSampling
public import Proof.Own.SecondLane

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The seed derivations of the real scheme

Every input of the real scheme that contains a secret, in the model's tagged oracle: the keys'
derivation `P || SK.prf` and the chain starts of each one-time key, SHAKE256 inputs of 75 bytes that
end with the seed `S` (`SeedHit`); the randomizer base `R0(idx, m)` of every request, a Keccak-256
input of 117 bytes that starts with `SK.prf` (`PrfHit`). Their answers are presampled into a
programmed cache; no input of the model's tweakable hash is one of them, by its length.
-/

open OracleComp OracleSpec ENNReal

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded

/-- `SK.prf`, the randomizer's secret. -/
abbrev PrfKey := leanXMSS.HashSig.PrfKey

/-- Every derivation answer: the keys' (`P` and `SK.prf` its first 52 bytes), the chain starts of
each one-time key, the randomizer base of each request. -/
structure Derivations where
  param : HashOutput
  ots : LeafIndex → HashOutput
  rnd : RandomizerOutputs

/-- The keys' derivation of `S`, tagged. -/
def keysInput (seed : MasterSeed) : HashInput :=
  xofTag ++ leanXMSS.Generic.keysInput seed

/-- The chain starts' derivation of key `idx`, tagged. -/
def otsInput (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) : HashInput :=
  xofTag ++ leanXMSS.Generic.secretsInput parameter key seed

/-- The randomizer base's derivation of a request, tagged. -/
def rndInput (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest) : HashInput :=
  keccakTag ++ leanXMSS.Generic.randomizerInput prf parameter request.message request.leafIndex

/-! ## Input layout -/

/-- A statement address as the model's fields. -/
def toTweakFields (fields : leanXMSS.Generic.AddressFields) : TweakFields :=
  ⟨fields.type, fields.keyPair, fields.word2, fields.word3⟩

theorem addressBytes_eq (fields : leanXMSS.Generic.AddressFields) :
    leanXMSS.Generic.addressBytes fields = fieldBytes (toTweakFields fields) := rfl

theorem length_addressBytes (fields : leanXMSS.Generic.AddressFields) :
    (leanXMSS.Generic.addressBytes fields).length = 22 := by
  rw [addressBytes_eq, length_fieldBytes]

theorem length_keysTag : leanXMSS.Generic.keysTag.length = 20 := rfl

theorem keysInput_eq (seed : MasterSeed) :
    keysInput seed = (xofTag ++ leanXMSS.Generic.keysTag ++
      leanXMSS.Generic.addressBytes (leanXMSS.Generic.addressFields 9 0 0 0)) ++ bytesLE 32 seed := by
  simp only [keysInput, leanXMSS.Generic.keysInput, List.append_assoc]
  rfl

theorem otsInput_eq (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    otsInput parameter seed key = (xofTag ++ bytesLE 20 parameter ++
      leanXMSS.Generic.addressBytes (leanXMSS.Generic.addressFields 5 key 0 0)) ++
        bytesLE 32 seed := by
  simp only [otsInput, leanXMSS.Generic.secretsInput, leanXMSS.Generic.thInput,
    leanXMSS.HashSig.hasherInput, List.append_assoc]
  rfl

theorem rndInput_eq (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest) :
    rndInput parameter prf request = keccakTag ++ (bytesLE 32 prf ++ (bytesLE 20 parameter ++
      leanXMSS.Generic.frame ++ bytesLE 40 request.message) ++
        bytesBE 4 (BitVec.ofNat 32 request.leafIndex.val)) := by
  simp only [rndInput, leanXMSS.Generic.randomizerInput, List.append_assoc]
  rfl

theorem length_keysInput (seed : MasterSeed) : (keysInput seed).length = 75 := by
  rw [keysInput_eq]
  simp only [List.length_append, length_addressBytes, length_keysTag, length_bytesLE]
  rfl

theorem length_otsInput (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    (otsInput parameter seed key).length = 75 := by
  rw [otsInput_eq]
  simp only [List.length_append, length_addressBytes, length_bytesLE_parameter, length_bytesLE]
  rfl

theorem length_frame : leanXMSS.Generic.frame.length = 20 := rfl

theorem length_rndInput (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest) :
    (rndInput parameter prf request).length = 117 := by
  rw [rndInput_eq]
  simp only [List.length_append, length_bytesLE, length_bytesLE_parameter, length_frame,
    length_bytesLE_message, length_bytesBE_leafIndex, length_keccakTag]

theorem ofNat_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem leaf_lt (index : LeafIndex) : index.val < 2 ^ 32 := index.isLt

/-! ## Distinct inputs -/

/-- An input of the model's tweakable hash with an honest payload: a chain step, a leaf or a node. -/
def Tweakable (input : HashInput) : Prop :=
  ∃ parameter domain payload, HonestPayloadLength payload.length ∧
    input = tweakableHashInput parameter domain payload

theorem tweakable_length {input : HashInput} (h : Tweakable input) :
    input.length = 63 ∨ input.length = 83 ∨ input.length = 1643 := by
  obtain ⟨parameter, domain, payload, hlen, rfl⟩ := h
  rw [length_tweakableHashInput]
  rcases hlen with h | h | h <;> rw [h] <;> simp

theorem not_tweakable_of_length {input : HashInput} (h : input.length = 75 ∨ input.length = 117) :
    ¬Tweakable input := fun ht => by
  rcases tweakable_length ht with h' | h' | h' <;> rcases h with h | h <;> rw [h] at h' <;>
    exact absurd h' (by decide)

theorem keysInput_not_tweakable (seed : MasterSeed) : ¬Tweakable (keysInput seed) :=
  not_tweakable_of_length (.inl (length_keysInput seed))

theorem otsInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    ¬Tweakable (otsInput parameter seed key) :=
  not_tweakable_of_length (.inl (length_otsInput parameter seed key))

theorem rndInput_not_tweakable (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest) :
    ¬Tweakable (rndInput parameter prf request) :=
  not_tweakable_of_length (.inr (length_rndInput parameter prf request))

theorem otsInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (otsInput parameter seed) := by
  intro left right h
  rw [otsInput_eq, otsInput_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have h3 := congrArg TweakFields.keyPair (fieldBytes_injective h2)
  exact Fin.ext (ofNat_inj (leaf_lt left) (leaf_lt right) h3)

theorem rndInput_injective (parameter : PublicParameter) (prf : PrfKey) :
    Function.Injective (rndInput parameter prf) := by
  intro left right h
  rw [rndInput_eq, rndInput_eq] at h
  have h0 := List.append_cancel_left h
  have h1 := List.append_inj' h0 (by simp)
  have h2 := List.append_inj' (List.append_cancel_left h1.1) (by simp [length_bytesLE_message])
  have hm := bytesLE_injective 40 h2.2
  have he := ofNat_inj (leaf_lt left.leafIndex) (leaf_lt right.leafIndex)
    (bytesBE_injective 4 h1.2)
  cases left
  cases right
  simp only [SignRequest.mk.injEq]
  exact ⟨Fin.ext he, hm⟩

theorem otsInput_ne_keys (parameter : PublicParameter) (seed seed' : MasterSeed) (key : LeafIndex) :
    otsInput parameter seed key ≠ keysInput seed' := by
  intro h
  rw [otsInput_eq, keysInput_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes, length_keysTag])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have h3 : BitVec.ofNat 8 5 = BitVec.ofNat 8 9 := congrArg TweakFields.type (fieldBytes_injective h2)
  exact absurd h3 (by decide)

theorem rndInput_ne_xof (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest)
    (rest : HashInput) : rndInput parameter prf request ≠ xofTag ++ rest := by
  rw [rndInput]
  simp [keccakTag, xofTag]

theorem rnd_ne_ots (parameter parameter' : PublicParameter) (prf : PrfKey) (seed : MasterSeed)
    (request : SignRequest) (key : LeafIndex) :
    rndInput parameter prf request ≠ otsInput parameter' seed key :=
  rndInput_ne_xof _ _ _ _

theorem rnd_ne_keys (parameter : PublicParameter) (prf : PrfKey) (seed : MasterSeed)
    (request : SignRequest) : rndInput parameter prf request ≠ keysInput seed :=
  rndInput_ne_xof _ _ _ _

/-! ## Secret hits -/

/-- The input names the seed `S`: 75 bytes ending with `S`, as the keys' and the chain starts'
derivations are. -/
def SeedHit (input : HashInput) (seed : MasterSeed) : Prop :=
  input.length = 75 ∧ input.drop 43 = bytesLE 32 seed

/-- The input names `SK.prf`: 117 bytes with `SK.prf` after the tag, as a randomizer base's
derivation is. -/
def PrfHit (input : HashInput) (prf : PrfKey) : Prop :=
  input.length = 117 ∧ (input.drop 1).take 32 = bytesLE 32 prf

theorem seedHit_of_eq {prefix_ : HashInput} (hprefix : prefix_.length = 43) (seed : MasterSeed) :
    SeedHit (prefix_ ++ bytesLE 32 seed) seed := by
  refine ⟨by simp [hprefix, length_bytesLE], ?_⟩
  rw [← hprefix, List.drop_left]

theorem keysInput_seedHit (seed : MasterSeed) : SeedHit (keysInput seed) seed := by
  rw [keysInput_eq]
  exact seedHit_of_eq (by simp only [List.length_append, length_addressBytes, length_keysTag]; rfl)
    seed

theorem otsInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    SeedHit (otsInput parameter seed key) seed := by
  rw [otsInput_eq]
  exact seedHit_of_eq (by
    simp only [List.length_append, length_addressBytes, length_bytesLE_parameter]; rfl) seed

theorem rndInput_prfHit (parameter : PublicParameter) (prf : PrfKey) (request : SignRequest) :
    PrfHit (rndInput parameter prf request) prf := by
  refine ⟨length_rndInput parameter prf request, ?_⟩
  rw [rndInput_eq]
  simp [keccakTag, length_bytesLE]

theorem seedHit_unique {input : HashInput} {left right : MasterSeed} (hl : SeedHit input left)
    (hr : SeedHit input right) : left = right :=
  bytesLE_injective 32 (hl.2.symm.trans hr.2)

theorem prfHit_unique {input : HashInput} {left right : PrfKey} (hl : PrfHit input left)
    (hr : PrfHit input right) : left = right :=
  bytesLE_injective 32 (hl.2.symm.trans hr.2)

theorem not_prfHit_of_seedHit {input : HashInput} {seed : MasterSeed} {prf : PrfKey}
    (h : SeedHit input seed) : ¬PrfHit input prf := fun hp => by
  have := h.1.symm.trans hp.1
  omega

/-- A uniform seed is named by a fixed input with probability at most `2^-256`. -/
theorem probEvent_seedHit_le (input : HashInput) :
    Pr{let x ← sampleMasterSeed}[SeedHit input x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  by_cases hexists : ∃ seed, SeedHit input seed
  · obtain ⟨seed, hseed⟩ := hexists
    have hevent : SeedHit input = fun other => other = seed := by
      funext other
      exact propext ⟨fun h => seedHit_unique h hseed, fun h => h ▸ hseed⟩
    rw [hevent]
    simp [sampleMasterSeed, MasterSeed, SampleableType.prEvent_uniformSample_eq_singleton]
  · have hempty : SeedHit input = fun _ => False := by
      funext seed
      exact propext ⟨fun h => hexists ⟨seed, h⟩, False.elim⟩
    simp [hempty]

end leanXMSS.Security.Bridge
end

end
