module

public import Proof.SeedGame.Reduction
public import Proof.Seed.ExpectedGuessing

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The inputs that name a secret

The seed `S` is named only by an input of 75 bytes, `SK.prf` only by one of 125 bytes
(`SeedShape`). An input of the model's tweakable hash with an honest payload has 63, 83 or 1643
bytes, and the digest's input 133, so neither names a secret (`not_seedShape_tweakableHashInput`,
`not_seedShape_encodingHashInput`).

The keys' answer is its first 20 bytes `P` above a residual (`Rom.hashOutputEquivDigestPair`), and
`SK.prf` is the residual's low 32 bytes (`Derivations.withResidual`). The seed and the residual are
drawn independently of `P` (`sampleSeeds`), and an input names them with probability at most
`2^-256` (`shapedGuessBound_seeds`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Bridge

open Seeded

/-! ## Shapes -/

/-- An input that may name the seed `S` or `SK.prf`: 75 or 125 bytes. -/
def SeedShape (input : HashInput) : Prop :=
  input.length = 75 ∨ input.length = 125

noncomputable instance : DecidablePred SeedShape := Classical.decPred _

/-- An input of the model's tweakable hash with an honest payload names no secret. -/
theorem not_seedShape_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (hpayload : HonestPayloadLength payload.length) :
    ¬SeedShape (tweakableHashInput parameter domain payload) := by
  unfold SeedShape
  rw [length_tweakableHashInput]
  rcases hpayload with h | h | h <;> rw [h] <;> decide

theorem not_seedShape_of_tweakable {input : HashInput} (h : Tweakable input) : ¬SeedShape input := by
  obtain ⟨parameter, domain, payload, hpayload, rfl⟩ := h
  exact not_seedShape_tweakableHashInput parameter domain payload hpayload

/-- The digest's input names no secret. -/
theorem not_seedShape_encodingHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    ¬SeedShape (Concrete.encodingHashInput parameter root leafIndex message randomness) := by
  unfold SeedShape
  rw [length_encodingHashInput]
  decide

theorem seedHit_shape {input : HashInput} {seed : MasterSeed} (h : SeedHit input seed) :
    SeedShape input :=
  .inl h.1

theorem prfHit_shape {input : HashInput} {prf : PrfKey} (h : PrfHit input prf) : SeedShape input :=
  .inr h.1

/-! ## The keys' residual -/

theorem keysBits_le : 256 ≤ residualBits := by
  unfold residualBits
  decide

/-- `SK.prf` from the keys' residual: its low 32 bytes. -/
def prfOfResidual (residual : Residual) : PrfKey :=
  residual.extractLsb' 0 256

/-- A derivation table with the keys' answer `P` above the residual. -/
def Derivations.withResidual (d : Derivations) (residual : Residual) : Derivations :=
  { d with param := Rom.joinDigest residual d.parameter }

@[simp] theorem withResidual_parameter (d : Derivations) (residual : Residual) :
    (d.withResidual residual).parameter = d.parameter :=
  congrArg Prod.snd (Rom.hashOutputEquivDigestPair.apply_symm_apply (residual, d.parameter))

@[simp] theorem withResidual_ots (d : Derivations) (residual : Residual) :
    (d.withResidual residual).ots = d.ots := rfl

@[simp] theorem withResidual_rnd (d : Derivations) (residual : Residual) :
    (d.withResidual residual).rnd = d.rnd := rfl

@[simp] theorem withResidual_secret (d : Derivations) (residual : Residual) :
    (d.withResidual residual).secret = d.secret := rfl

theorem keysPrf_join (residual : Residual) (P : Digest) :
    keysPrf (Rom.joinDigest residual P) = residual.extractLsb' 0 256 := by
  apply BitVec.eq_of_toNat_eq
  simp only [keysPrf, Rom.joinDigest, BitVec.extractLsb'_toNat, BitVec.toNat_cast, BitVec.toNat_append,
    Nat.shiftRight_zero]
  rw [← Nat.shiftLeft_add_eq_or_of_lt P.isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hP : BitVec.toNat P < 2 ^ 160 := P.isLt
  have h160 : (2 : Nat) ^ digestBits = 2 ^ 160 := rfl
  rw [h160, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hP, Nat.add_zero]

theorem withResidual_prf (d : Derivations) (residual : Residual) :
    (d.withResidual residual).prf = prfOfResidual residual :=
  keysPrf_join residual d.parameter

/-- A uniform keys' answer is a uniform `P` above an independent uniform residual. -/
theorem evalDist_drawDerivations_residual {α : Type} (k : Derivations → ProbComp α) :
    (drawDerivations >>= k) =ᵈ
      (drawDerivations >>= fun d => ($ᵗ Residual) >>= fun residual => k (d.withResidual residual)) := by
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ param : HashOutput,
      (sampleOts >>= fun ots => sampleRandomizerOutputs >>= fun rnd =>
        ($ᵗ Residual) >>= fun residual =>
          k ((⟨param, ots, rnd⟩ : Derivations).withResidual residual)) =ᵈ
      (($ᵗ Residual) >>= fun residual => sampleOts >>= fun ots => sampleRandomizerOutputs >>= fun rnd =>
          k ⟨Rom.joinDigest residual (truncateHash param), ots, rnd⟩) := by
    intro param
    refine (EvalDistEq.bind_right _ fun ots => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ hswap).symm
  set K : HashOutput → ProbComp α := fun param =>
    sampleOts >>= fun ots => sampleRandomizerOutputs >>= fun rnd => k ⟨param, ots, rnd⟩
  change (($ᵗ HashOutput) >>= K) =ᵈ
    (($ᵗ HashOutput) >>= fun param => ($ᵗ Residual) >>= fun residual =>
      K (Rom.joinDigest residual (truncateHash param)))
  have h1 := Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind (fun p => K p.2)
  refine h1.symm.trans ?_
  unfold Rom.sampledHashOutputWithDigest Rom.sampleHashOutputWithDigest
  simp only [bind_assoc, pure_bind, bind_map_left]
  have h2 : (($ᵗ Digest) >>= fun low => ($ᵗ Residual) >>= fun high =>
      K (Rom.hashOutputEquivDigestPair.symm (high, low))) =ᵈ
      ((truncateHash <$> ($ᵗ HashOutput)) >>= fun low => ($ᵗ Residual) >>= fun high =>
        K (Rom.hashOutputEquivDigestPair.symm (high, low))) :=
    EvalDistEq.bind_left Rom.evalDist_truncate_uniformHashOutput.symm _
  refine h2.trans (.of_eq ?_)
  rw [bind_map_left]
  rfl

/-! ## The two secrets -/

/-- The seed `S` and the keys' residual, drawn independently. -/
noncomputable def sampleSeeds : ProbComp (MasterSeed × Residual) := do
  let seed ← sampleMasterSeed
  let residual ← $ᵗ Residual
  pure (seed, residual)

/-- The input names `S` or the residual's `SK.prf`. -/
def SeedsHit (input : HashInput) (seeds : MasterSeed × Residual) : Prop :=
  SeedHit input seeds.1 ∨ PrfHit input (prfOfResidual seeds.2)

theorem prEvent_sampleSeeds_fst (p : MasterSeed → Prop) :
    Pr{let s ← sampleSeeds}[p s.1] = Pr{let s ← sampleMasterSeed}[p s] := by
  have h : Prod.fst <$> sampleSeeds = sampleMasterSeed >>= fun seed =>
      ($ᵗ Residual) >>= fun _ => (pure seed : ProbComp MasterSeed) := by
    simp [sampleSeeds]
  rw [← prEvent_map sampleSeeds Prod.fst p, h]
  exact (EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_const _ _).trans
    (.of_eq (bind_pure _)) |>.prEvent_eq p

theorem prEvent_sampleSeeds_snd (p : Residual → Prop) :
    Pr{let s ← sampleSeeds}[p s.2] = Pr{let s ← ($ᵗ Residual : ProbComp Residual)}[p s] := by
  have h : Prod.snd <$> sampleSeeds = sampleMasterSeed >>= fun _ => ($ᵗ Residual) := by
    simp [sampleSeeds]
  rw [← prEvent_map sampleSeeds Prod.snd p, h]
  exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq p

/-- A uniform residual's `SK.prf` is named by a fixed input with probability at most `2^-256`. -/
theorem probEvent_prfHit_le (input : HashInput) :
    Pr{let r ← ($ᵗ Residual : ProbComp Residual)}[PrfHit input (prfOfResidual r)] ≤
      1 / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  rw [← prEvent_map _ prfOfResidual (PrfHit input)]
  rw [show (prfOfResidual <$> ($ᵗ Residual : ProbComp Residual)) =
    ((fun w : BitVec residualBits => w.extractLsb' 0 256) <$> ($ᵗ BitVec residualBits)) from rfl,
    (evalDist_lowBits residualBits 256 keysBits_le).prEvent_eq]
  by_cases hexists : ∃ prf, PrfHit input prf
  · obtain ⟨prf, hprf⟩ := hexists
    have hevent : PrfHit input = fun other => other = prf := by
      funext other
      exact propext ⟨fun h => prfHit_unique h hprf, fun h => h ▸ hprf⟩
    rw [hevent, SampleableType.prEvent_uniformSample_eq_singleton]
    simp
  · have hempty : PrfHit input = fun _ => False := by
      funext prf
      exact propext ⟨fun h => hexists ⟨prf, h⟩, False.elim⟩
    simp [hempty]

/-- An input names the two secrets with probability at most `2^-256`, and only a seed-shaped
one. -/
theorem shapedGuessBound_seeds :
    ShapedGuessBound sampleSeeds SeedsHit SeedShape (1 / ((2 ^ 256 : Nat) : ℝ≥0∞)) where
  guess input := by
    by_cases hseed : ∃ seed, SeedHit input seed
    · obtain ⟨seed, hs⟩ := hseed
      calc _ = Pr{let s ← sampleSeeds}[SeedHit input s.1] :=
            prEvent_congr_of_support _ _ _ fun s _ => or_iff_left (not_prfHit_of_seedHit hs)
        _ ≤ _ := (prEvent_sampleSeeds_fst _).trans_le (probEvent_seedHit_le input)
    · calc _ = Pr{let s ← sampleSeeds}[PrfHit input (prfOfResidual s.2)] :=
            prEvent_congr_of_support _ _ _ fun s _ => or_iff_right fun h => hseed ⟨_, h⟩
        _ ≤ _ := (prEvent_sampleSeeds_snd _).trans_le (probEvent_prfHit_le input)
  shaped input seeds h := h.elim seedHit_shape prfHit_shape

end leanXMSS.Security.Bridge
end

end
