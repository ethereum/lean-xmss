module

public import Proof.MultiUser.Soundness.Main

@[expose] public section

/-!
# Formats and injectivity of leanXMSS hash inputs

Every hash input of leanXMSS parses uniquely into its fields, and all five Keccak-256 input
formats (`chain` = 62 B, `node` = 82 B, `randomizer` = 116 B, `digest` = 124 B, `leaf` = 1642 B)
and both SHAKE256 input formats (`keys` = 74 B type 9, `secrets` = 74 B type 5) are pairwise
disjoint.
-/

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic

/-! ## Byte-order injectivity -/

theorem bigEndianBytes_length (n : ℕ) (x : BitVec (8 * n)) :
    (bigEndianBytes n x).length = n := by
  simp [bigEndianBytes]

theorem bigEndianBytes_inj (n : ℕ) {a b : BitVec (8 * n)}
    (h : bigEndianBytes n a = bigEndianBytes n b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi : k / 8 < n := Nat.div_lt_of_lt_mul (by omega)
  let j := n - 1 - k / 8
  have hj : j < n := by omega
  have hbyte := congrArg (fun l => l[j]?) h
  simp only [bigEndianBytes, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at hbyte
  have hidx : n - 1 - j = k / 8 := by dsimp [j]; omega
  rw [hidx] at hbyte
  have hbv : a.extractLsb' (8 * (k / 8)) 8 = b.extractLsb' (8 * (k / 8)) 8 := by
    have := congrArg UInt8.toBitVec hbyte
    simpa [UInt8.toBitVec_ofBitVec] using this
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (k % 8)) hbv
  have hmod : k % 8 < 8 := Nat.mod_lt k (by omega)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbit
  rwa [Nat.div_add_mod] at hbit

theorem bigEndianBytes20_length (x : Digest) : (bigEndianBytes 20 x).length = 20 :=
  bigEndianBytes_length 20 x

theorem addressBytes_length (f : AddressFields) : (addressBytes f).length = 22 := by
  simp [addressBytes, bigEndianBytes_length]

theorem addressBytes_inj {f₁ f₂ : AddressFields} (h : addressBytes f₁ = addressBytes f₂) :
    f₁ = f₂ := by
  unfold addressBytes at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h (by simp [bigEndianBytes_length])).2
  have h2 := (List.append_inj h1 (by simp [bigEndianBytes_length])).2
  obtain ⟨ht, h3⟩ := List.append_inj h2 (by simp [bigEndianBytes_length])
  obtain ⟨hk, h4⟩ := List.append_inj h3 (by simp [bigEndianBytes_length])
  obtain ⟨hw2, hw3⟩ := List.append_inj h4 (by simp [bigEndianBytes_length])
  cases f₁; cases f₂
  simp only [AddressFields.mk.injEq]
  exact ⟨bigEndianBytes_inj 1 ht, bigEndianBytes_inj 4 hk,
    bigEndianBytes_inj 4 hw2, bigEndianBytes_inj 4 hw3⟩

theorem thInput_length' (P : PublicParameter) (f : AddressFields) (payload : HashInput) :
    (thInput P f payload).length = 42 + payload.length := by
  simp [thInput, hasherInput, littleEndianBytes20_length, addressBytes_length]; omega

theorem thInput_inj {P₁ P₂ : PublicParameter} {f₁ f₂ : AddressFields} {x₁ x₂ : HashInput}
    (h : thInput P₁ f₁ x₁ = thInput P₂ f₂ x₂) : P₁ = P₂ ∧ f₁ = f₂ ∧ x₁ = x₂ := by
  unfold thInput hasherInput at h
  simp only [List.append_assoc] at h
  obtain ⟨hP, hrest⟩ := List.append_inj h (by rw [littleEndianBytes20_length, littleEndianBytes20_length])
  obtain ⟨hf, hx⟩ := List.append_inj hrest (by simp [addressBytes_length])
  exact ⟨littleEndianBytes_inj 20 hP, addressBytes_inj hf, hx⟩

/-! ## `HashDomain` address injectivity (in range) -/

/-- A `HashDomain` whose Merkle level and index fit in 32 bits. -/
def hashDomainInRange : HashDomain → Prop
  | .chain _ _ _ => True
  | .leaf _ => True
  | .node l j => l < 2 ^ 32 ∧ j < 2 ^ 32

theorem bitVec_ofNat_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem hashDomainFields_inj {d₁ d₂ : HashDomain} (h₁ : hashDomainInRange d₁) (h₂ : hashDomainInRange d₂)
    (h : hashDomainFields d₁ = hashDomainFields d₂) : d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> simp only [hashDomainFields, addressFields, AddressFields.mk.injEq] at h
  · rename_i e₁ i₁ s₁ e₂ i₂ s₂
    obtain ⟨_, he, hi, hs⟩ := h
    have he' : e₁ = e₂ := Fin.ext (bitVec_ofNat_inj e₁.isLt e₂.isLt he)
    have hi' : i₁ = i₂ := Fin.ext (bitVec_ofNat_inj (lt_trans i₁.isLt (by norm_num [chainCount]))
      (lt_trans i₂.isLt (by norm_num [chainCount])) hi)
    have hs' : s₁ = s₂ := Fin.ext (bitVec_ofNat_inj (lt_trans s₁.isLt (by norm_num [chainLength, winternitzBits]))
      (lt_trans s₂.isLt (by norm_num [chainLength, winternitzBits])) hs)
    subst he' hi' hs'; rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rename_i e₁ e₂
    exact congrArg HashDomain.leaf (Fin.ext (bitVec_ofNat_inj e₁.isLt e₂.isLt h.2.1))
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rename_i l₁ j₁ l₂ j₂
    exact congrArg₂ HashDomain.node
      (bitVec_ofNat_inj h₁.1 h₂.1 h.2.2.1) (bitVec_ofNat_inj h₁.2 h₂.2 h.2.2.2)

/-! ## Honest payload lengths and format separation -/

/-- The length of an honest payload at a `HashDomain`. -/
def honestLength : HashDomain → ℕ
  | .chain .. => 20
  | .leaf .. => 1600
  | .node .. => 40

theorem keysInput_length [Pruning] (seed : MasterSeed) : (keysInput seed).length = 74 := by
  simp [keysInput, keysTag, addressBytes_length, littleEndianBytes_length, bigEndianBytes_length]

theorem secretsInput_length (P : PublicParameter) (e : LeafIndex) (seed : MasterSeed) :
    (secretsInput P e seed).length = 74 := by
  simp [secretsInput, thInput_length', littleEndianBytes_length]

theorem randomizerInput_length (prf : PrfKey) (P : PublicParameter) (m : Message) (e : LeafIndex) :
    (randomizerInput prf P m e).length = 116 := by
  simp [randomizerInput, frame, context, littleEndianBytes_length, littleEndianBytes20_length,
    bigEndianBytes_length]

theorem digestInput_length (r : Randomizer) (P : PublicParameter) (root : Digest)
    (m : Message) (e : LeafIndex) : (digestInput r P root m e).length = 124 := by
  simp [digestInput, frame, context, littleEndianBytes_length, littleEndianBytes20_length,
    bigEndianBytes_length, bigEndianBytes20_length]

theorem keysInput_inj [Pruning] {s₁ s₂ : MasterSeed} (h : keysInput s₁ = keysInput s₂) :
    s₁ = s₂ := by
  unfold keysInput at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h (by simp [keysTag, bigEndianBytes_length])).2
  have h2 := (List.append_inj h1 (by simp [addressBytes_length])).2
  exact littleEndianBytes_inj 32 h2

theorem secretsInput_inj {P₁ P₂ : PublicParameter} {e₁ e₂ : LeafIndex} {s₁ s₂ : MasterSeed}
    (h : secretsInput P₁ e₁ s₁ = secretsInput P₂ e₂ s₂) : P₁ = P₂ ∧ e₁ = e₂ ∧ s₁ = s₂ := by
  obtain ⟨hP, hf, hs⟩ := thInput_inj h
  simp only [keygenDomainFields, addressFields, AddressFields.mk.injEq] at hf
  exact ⟨hP, Fin.ext (bitVec_ofNat_inj e₁.isLt e₂.isLt hf.2.1), littleEndianBytes_inj 32 hs⟩

theorem keysInput_ne_secretsInput [Pruning] (s₁ : MasterSeed) (P : PublicParameter) (e : LeafIndex)
    (s₂ : MasterSeed) : keysInput s₁ ≠ secretsInput P e s₂ := by
  intro h
  unfold keysInput secretsInput thInput hasherInput at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h (by simp [keysTag, bigEndianBytes_length, littleEndianBytes20_length])).2
  have hf := (List.append_inj h1 (by simp [addressBytes_length])).1
  have htype := congrArg AddressFields.type (addressBytes_inj hf)
  simp [keygenDomainFields, addressFields] at htype

theorem surrogateInput_length (P : PublicParameter) (z : ℕ) (seed : MasterSeed) :
    (surrogateInput P z seed).length = 74 := by
  simp [surrogateInput, thInput_length', littleEndianBytes_length]

theorem surrogateInput_inj {P₁ P₂ : PublicParameter} {z₁ z₂ : ℕ} {s₁ s₂ : MasterSeed}
    (hz₁ : z₁ < 2 ^ 32) (hz₂ : z₂ < 2 ^ 32)
    (h : surrogateInput P₁ z₁ s₁ = surrogateInput P₂ z₂ s₂) : P₁ = P₂ ∧ z₁ = z₂ ∧ s₁ = s₂ := by
  obtain ⟨hP, hf, hs⟩ := thInput_inj h
  simp only [keygenDomainFields, addressFields, AddressFields.mk.injEq] at hf
  exact ⟨hP, bitVec_ofNat_inj hz₁ hz₂ hf.2.2.1, littleEndianBytes_inj 32 hs⟩

theorem keysInput_ne_surrogateInput [Pruning] (s₁ : MasterSeed) (P : PublicParameter) (z : ℕ)
    (s₂ : MasterSeed) : keysInput s₁ ≠ surrogateInput P z s₂ := by
  intro h
  unfold keysInput surrogateInput thInput hasherInput at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h (by simp [keysTag, bigEndianBytes_length, littleEndianBytes20_length])).2
  have hf := (List.append_inj h1 (by simp [addressBytes_length])).1
  have htype := congrArg AddressFields.type (addressBytes_inj hf)
  simp [keygenDomainFields, addressFields] at htype

theorem secretsInput_ne_surrogateInput (P : PublicParameter) (e : LeafIndex) (s₁ : MasterSeed)
    (P' : PublicParameter) (z : ℕ) (s₂ : MasterSeed) :
    secretsInput P e s₁ ≠ surrogateInput P' z s₂ := by
  intro h
  obtain ⟨-, hf, -⟩ := thInput_inj h
  have htype := congrArg AddressFields.type hf
  simp [keygenDomainFields, addressFields] at htype

theorem randomizerInput_inj {prf₁ prf₂ : PrfKey} {P₁ P₂ : PublicParameter} {m₁ m₂ : Message}
    {e₁ e₂ : LeafIndex} (h : randomizerInput prf₁ P₁ m₁ e₁ = randomizerInput prf₂ P₂ m₂ e₂) :
    prf₁ = prf₂ ∧ P₁ = P₂ ∧ m₁ = m₂ ∧ e₁ = e₂ := by
  unfold randomizerInput at h
  simp only [List.append_assoc] at h
  obtain ⟨hprf, h1⟩ := List.append_inj h (by simp [littleEndianBytes_length])
  obtain ⟨hP, h2⟩ := List.append_inj h1 (by rw [littleEndianBytes20_length, littleEndianBytes20_length])
  have h3 := (List.append_inj h2 (by simp [frame, context])).2
  obtain ⟨hm, he⟩ := List.append_inj h3 (by simp [littleEndianBytes_length])
  exact ⟨littleEndianBytes_inj 32 hprf, littleEndianBytes_inj 20 hP, littleEndianBytes_inj 40 hm,
    Fin.ext (bitVec_ofNat_inj e₁.isLt e₂.isLt (bigEndianBytes_inj 4 he))⟩

theorem digestInput_inj {r₁ r₂ : Randomizer} {P₁ P₂ : PublicParameter} {root₁ root₂ : Digest}
    {m₁ m₂ : Message} {e₁ e₂ : LeafIndex}
    (h : digestInput r₁ P₁ root₁ m₁ e₁ = digestInput r₂ P₂ root₂ m₂ e₂) :
    r₁ = r₂ ∧ P₁ = P₂ ∧ root₁ = root₂ ∧ m₁ = m₂ ∧ e₁ = e₂ := by
  unfold digestInput at h
  simp only [List.append_assoc] at h
  obtain ⟨hr, h1⟩ := List.append_inj h (by rw [bigEndianBytes20_length, bigEndianBytes20_length])
  obtain ⟨hP, h2⟩ := List.append_inj h1 (by rw [littleEndianBytes20_length, littleEndianBytes20_length])
  obtain ⟨hroot, h3⟩ := List.append_inj h2 (by rw [littleEndianBytes20_length, littleEndianBytes20_length])
  have h4 := (List.append_inj h3 (by simp [frame, context])).2
  obtain ⟨hm, he⟩ := List.append_inj h4 (by simp [littleEndianBytes_length])
  exact ⟨bigEndianBytes_inj 20 hr, littleEndianBytes_inj 20 hP, littleEndianBytes_inj 20 hroot,
    littleEndianBytes_inj 40 hm,
    Fin.ext (bitVec_ofNat_inj e₁.isLt e₂.isLt (bigEndianBytes_inj 4 he))⟩

theorem randomizer_ne_tweakable_honest (prf : PrfKey) (P P' : PublicParameter) (m : Message)
    (e : LeafIndex) (dom : HashDomain) (payload : HashInput)
    (hlen : payload.length = honestLength dom) :
    randomizerInput prf P m e ≠ thInput P' (hashDomainFields dom) payload := by
  intro h
  have := congrArg List.length h
  rw [randomizerInput_length, thInput_length', hlen] at this
  cases dom <;> simp [honestLength] at this

theorem digest_ne_tweakable_honest (r : Randomizer) (P P' : PublicParameter) (root : Digest)
    (m : Message) (e : LeafIndex) (dom : HashDomain) (payload : HashInput)
    (hlen : payload.length = honestLength dom) :
    digestInput r P root m e ≠ thInput P' (hashDomainFields dom) payload := by
  intro h
  have := congrArg List.length h
  rw [digestInput_length, thInput_length', hlen] at this
  cases dom <;> simp [honestLength] at this

theorem randomizer_ne_digest (prf : PrfKey) (P P' : PublicParameter) (root : Digest)
    (m m' : Message) (e e' : LeafIndex) (r : Randomizer) :
    randomizerInput prf P m e ≠ digestInput r P' root m' e' := by
  intro h
  have := congrArg List.length h
  rw [randomizerInput_length, digestInput_length] at this
  omega

end leanXMSS.MultiUser.Core

end
