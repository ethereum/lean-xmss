module

public import Proof.Scheme.Model

section

@[expose] public section

/-!
# An oracle answer as a residual and a digest

A random-oracle answer is `hashOutputBits = 12,800` bits (the longest SHAKE256 read; Keccak-256's answer
is its low 256 bits), and the scheme keeps its low 160 bits (`truncateHash`).
`hashOutputEquivDigestPair` splits an answer into its 12,640 high bits (a `Residual`) and that digest:
a uniform answer gives an independent uniform residual and digest
(`evalDist_split_uniformHashOutput_eq_independent`) and a uniform digest
(`evalDist_truncate_uniformHashOutput`). Choosing the digest first and then a uniform residual
(`sampledHashOutputWithDigest`) is distributed as a uniform answer with its truncation
(`evalDist_sampledHashOutputWithDigest_eq_uniform`), which lets a proof program a digest in place
of an oracle answer. Exactly `2^12640` answers truncate to a given digest (`card_matchingOutputs`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

theorem hashOutputBits_eq : hashOutputBits = residualBits + digestBits := by
  unfold hashOutputBits residualBits digestBits
  rfl

/-- An oracle output viewed as a residual above a digest; `truncateHash` keeps the digest. -/
def splitHashOutput (output : HashOutput) : BitVec (residualBits + digestBits) :=
  output.cast hashOutputBits_eq

end leanXMSS.Security

namespace leanXMSS.Security.Rom

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ hashOutputBits := by
  simp

def joinDigest (high : Residual) (low : Digest) : HashOutput :=
  (high ++ low).cast hashOutputBits_eq.symm

/-- The residual of an output: its bits above the digest. -/
def highDigest (output : HashOutput) : Residual :=
  (splitHashOutput output).extractLsb' digestBits residualBits

def digestFiberEquiv (target : Digest) :
    Residual ≃ {output : HashOutput // truncateHash output = target} where
  toFun high := ⟨joinDigest high target, by
    change BitVec.extractLsb' 0 digestBits (high ++ target) = target
    exact BitVec.extractLsb'_append_eq_right⟩
  invFun output := highDigest output.val
  left_inv high := by
    change BitVec.extractLsb' digestBits residualBits (high ++ target) = high
    exact BitVec.extractLsb'_append_eq_left
  right_inv output := by
    apply Subtype.ext
    calc
      joinDigest (highDigest output.val) target =
          joinDigest (highDigest output.val) (truncateHash output.val) := by
        rw [output.property]
      _ = (splitHashOutput output.val).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output.val))
      _ = output.val := by simp [splitHashOutput]

/-- A random-oracle answer is equivalently an independent 12,640-bit residual and the 160-bit digest used by XMSS. -/
def hashOutputEquivDigestPair : HashOutput ≃ Residual × Digest where
  toFun output := (highDigest output, truncateHash output)
  invFun halves := joinDigest halves.1 halves.2
  left_inv output := by
    calc
      joinDigest (highDigest output) (truncateHash output) =
          (splitHashOutput output).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output))
      _ = output := by simp [splitHashOutput]
  right_inv halves := by
    apply Prod.ext
    · change BitVec.extractLsb' digestBits residualBits (halves.1 ++ halves.2) = halves.1
      exact BitVec.extractLsb'_append_eq_left
    · change BitVec.extractLsb' 0 digestBits (halves.1 ++ halves.2) = halves.2
      exact BitVec.extractLsb'_append_eq_right

noncomputable def independentDigestHalves : ProbComp (Residual × Digest) := do
  let high ← $ᵗ Residual
  let low ← $ᵗ Digest
  return (high, low)

/-- Splitting a uniform answer gives an independent uniform residual and digest. -/
theorem evalDist_split_uniformHashOutput_eq_independent :
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ independentDigestHalves := by
  calc
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ (Residual × Digest)) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        hashOutputEquivDigestPair.bijective
    _ =ᵈ independentDigestHalves := by
      unfold independentDigestHalves
      rw [SampleableType.uniformSample_prod_eq_bind]

/-- Truncating a uniform answer gives a uniform XMSS digest. -/
theorem evalDist_truncate_uniformHashOutput :
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ Digest) := by
  calc
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ
        (Prod.snd <$> (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) := by
      simp [Functor.map_map, hashOutputEquivDigestPair]
    _ =ᵈ (Prod.snd <$> independentDigestHalves) :=
      evalDist_split_uniformHashOutput_eq_independent.map _
    _ =ᵈ ($ᵗ Digest) := by
      unfold independentDigestHalves
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply, bind_pure]
      exact OracleComp.EvalDistEq.bind_const _ _

/-- Sample an oracle answer whose low XMSS digest is fixed while its residual remains uniform. -/
noncomputable def sampleHashOutputWithDigest (target : Digest) :
    ProbComp HashOutput :=
  (fun high => hashOutputEquivDigestPair.symm (high, target)) <$>
    ($ᵗ Residual)

@[simp]
noncomputable def sampledHashOutputWithDigest :
    ProbComp (Digest × HashOutput) := do
  let low ← $ᵗ Digest
  let output ← sampleHashOutputWithDigest low
  return (low, output)

/-- A programmed answer together with its chosen low digest has the same joint distribution as a uniform answer together with its truncation. -/
theorem evalDist_sampledHashOutputWithDigest_eq_uniform :
    sampledHashOutputWithDigest =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
  calc
    (sampledHashOutputWithDigest) =ᵈ
        ($ᵗ Residual >>= fun high =>
          $ᵗ Digest >>= fun low =>
            pure (low, hashOutputEquivDigestPair.symm (high, low))) := by
      unfold sampledHashOutputWithDigest sampleHashOutputWithDigest
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ ((fun halves : Residual × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        independentDigestHalves) := by
      simp [independentDigestHalves, map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ ((fun halves : Residual × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) :=
      evalDist_split_uniformHashOutput_eq_independent.symm.map _
    _ =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
      have hfunction :
          (fun halves : Residual × Digest =>
            (halves.2, hashOutputEquivDigestPair.symm halves)) ∘
              hashOutputEquivDigestPair =
            (fun output : HashOutput => (truncateHash output, output)) := by
        funext output
        apply Prod.ext
        · rfl
        · exact hashOutputEquivDigestPair.symm_apply_apply output
      rw [Functor.map_map]
      exact .of_eq (congrArg (· <$> ($ᵗ HashOutput)) hfunction)


/-- A programmed low digest and its independent residual may be replaced by one ordinary random-oracle output inside any continuation. -/
theorem evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind {α : Type _}
    (continuation : Digest × HashOutput → ProbComp α) :
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
      ($ᵗ HashOutput >>= fun output =>
        continuation (truncateHash output, output)) := by
  calc
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
        (((fun output : HashOutput => (truncateHash output, output)) <$>
          ($ᵗ HashOutput)) >>= continuation) :=
      evalDist_sampledHashOutputWithDigest_eq_uniform.bind_left _

    _ =ᵈ ($ᵗ HashOutput >>= fun output =>
          continuation (truncateHash output, output)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]

def matchingOutputs (target : Digest) : Finset HashOutput :=
  Finset.univ.filter (truncateHash · = target)

theorem card_matchingOutputs (target : Digest) :
    (matchingOutputs target).card = 2 ^ residualBits := by
  rw [show matchingOutputs target = Finset.univ.filter (truncateHash · = target) from rfl]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (digestFiberEquiv target)).symm.trans (by simp)

/-- A uniform oracle output has any fixed 160-bit truncation with probability exactly `2^-160`. -/
theorem uniform_truncate_probability (target : Digest) :
    Pr{let output ← $ᵗ HashOutput}[truncateHash output = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  change ((matchingOutputs target).card : ℝ≥0∞) /
      (Fintype.card HashOutput : ℝ≥0∞) = _
  rw [card_matchingOutputs, card_hashOutput, hashOutputBits_eq, Nat.pow_add,
    Nat.cast_mul, div_eq_mul_inv]
  have hzero : ((2 ^ residualBits : Nat) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have htop : ((2 ^ residualBits : Nat) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hzero htop, one_mul]

end leanXMSS.Security.Rom
end

end
