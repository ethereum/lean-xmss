module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of key generation

Key generation makes `1 + 2^H · 265 + (2^H − 1) = 266 · 2^32` calls of `π`, whatever `π` answers:
the SHAKE256 call of `P` and the randomizer's secret, the `2^H` one-time public keys, and the
`2^H − 1` nodes of the tree. Its secret key has a seed and a randomizer's secret of 32 bytes, a
parameter of `N` and a root of at most `N`.
-/

namespace leanXMSS.Spec

open Model Calls

/-- The calls of `π` of key generation. -/
def keygenCalls : ℕ := 1 + 2 ^ H * 265 + (2 ^ H - 1)

theorem keygenCalls_eq : keygenCalls = 1_142_461_300_736 := by decide

/-- The lengths that the signer's calls depend on. -/
structure SecretKey.WellFormed (sk : SecretKey) : Prop where
  S : sk.S.length = 32
  P : sk.P.length = N
  prf : sk.prf.length = 32
  root : sk.root.length ≤ N

namespace Calls

theorem merkleCalls_H : merkleCalls (2 ^ H) H = 2 ^ H - 1 := by decide +kernel

/-- Key generation from a 32-byte seed: `keygenCalls` calls, a well-formed secret key. -/
theorem runs_keygen (S : Bytes) (hS : S.length = 32) :
    Runs (keygen S) fun out n ↦ out.2.WellFormed ∧ n = keygenCalls := by
  unfold keygen
  refine (runs_shake256 _ _).bind fun o n ho ↦ ?_
  have hP : (o.take N).length = N := by rw [List.length_take, ho.1]; rfl
  have hprf : (o.drop N).length = 32 := by rw [List.length_drop, ho.1]; rfl
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 265) _ fun e _ ↦
    runs_wotsPk e hP hS).bind fun leaves m hl ↦
      (runs_merkle 0 hP H leaves fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun levels k hk ↦
        Runs.pure _ ⟨⟨hS, hP, hprf, ?_⟩, ?_⟩
  · rcases getD_mem_or (levels.getD H []) 0 [] with h | h
    · rcases getD_mem_or levels H [] with h' | h'
      · exact hk.1 _ h' _ h
      · rw [h'] at h
        cases h
    · rw [h]
      exact Nat.zero_le _
  · rw [ho.2, hl.2, hk.2.2, ← hl.1.length_eq, List.length_range, merkleCalls_H, sum_map_const,
      List.length_range, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, TAG_length, List.length_replicate, be_length,
      be_length, adrs_length, hS]
    unfold keygenCalls
    generalize 2 ^ H = M
    simp only [N]
    omega

end Calls

end leanXMSS.Spec
