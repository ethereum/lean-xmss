module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of key generation

Key generation pruned to the leaf indices below `2^b` makes
`1 + 2^b · 265 + (2^b − 1) + 2 (H − b)` calls of `π`, whatever `π` answers: the SHAKE256 call of `P`
and the randomizer's secret, the `2^b` one-time public keys, the `2^b − 1` nodes above them, and a
surrogate and a node at each of the `H − b` levels from `b` up. With `b = H` this is `266 · 2^32`.
Its secret key has a seed and a randomizer's secret of 32 bytes, a parameter of `N` and a root of at
most `N`.
-/

namespace leanXMSS.Spec

open Model Calls

/-- The calls of `π` of key generation pruned to the leaf indices below `2^b`. -/
def keygenCalls (b : ℕ) : ℕ := 1 + 2 ^ b * 265 + (2 ^ b - 1) + 2 * (H - b)

theorem keygenCalls_H : keygenCalls H = 1_142_461_300_736 := by decide

/-- `266` calls per kept leaf (its 265 and the parent node above it, the last leaf's parent
being the key derivation) and `2` per pruned level (its surrogate and the spine node above it). -/
theorem keygenCalls_eq (b : ℕ) : keygenCalls b = 266 * 2 ^ b + 2 * (32 - b) := by
  unfold keygenCalls
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hH : H = 32 := rfl
  rw [hH]
  omega

/-- A key pruned to the leaf indices below `2^b` makes at most the calls of the whole tree. -/
theorem keygenCalls_le {b : ℕ} (hb : b ≤ H) : keygenCalls b ≤ keygenCalls H := by
  unfold keygenCalls
  rcases Nat.lt_or_eq_of_le hb with h | rfl
  · have hH : H = 32 := rfl
    rw [hH] at h ⊢
    have h2 : 2 ^ b * 2 ≤ 2 ^ 32 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    generalize 2 ^ b = x at h1 h2 ⊢
    norm_num at h2 ⊢
    omega
  · exact le_rfl

/-- The lengths that the signer's calls depend on. -/
structure SecretKey.WellFormed (sk : SecretKey) : Prop where
  S : sk.S.length = 32
  P : sk.P.length = N
  prf : sk.prf.length = 32
  root : sk.root.length ≤ N

namespace Calls

/-- Key generation from a 32-byte seed, pruned to the leaf indices below `2^b`: `keygenCalls b`
calls, a well-formed secret key. -/
theorem runs_keygen (S : Bytes) (b : Fin (H + 1)) (hS : S.length = 32) :
    Runs (keygen S b) fun out n ↦ out.2.WellFormed ∧ n = keygenCalls b := by
  obtain ⟨b, -⟩ := b
  simp only [keygen]
  refine (runs_shake256 _ _).bind fun o n ho ↦ ?_
  have hP : (o.take N).length = N := by rw [List.length_take, ho.1]; rfl
  have hprf : (o.drop N).length = 32 := by rw [List.length_drop, ho.1]; rfl
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 265) _ fun e _ ↦
    runs_wotsPk e hP hS).bind fun leaves m hl ↦
      (runs_merkle 0 hP b leaves fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun kept k hk ↦ ?_
  have htop : ((kept.getD b []).getD 0 []).length ≤ N := by
    rcases getD_mem_or (kept.getD b []) 0 [] with h | h
    · rcases getD_mem_or kept b [] with h' | h'
      · exact hk.1 _ h' _ h
      · rw [h'] at h
        cases h
    · rw [h]
      exact Nat.zero_le _
  refine (runs_spine hP hS (H - b) b _ htop).bind fun spineLevels l hs ↦
    Runs.pure _ ⟨⟨hS, hP, hprf, ?_⟩, ?_⟩
  · have hall : ∀ lvl ∈ kept.dropLast ++ spineLevels, ∀ v ∈ lvl, v.length ≤ N := by
      intro lvl hlvl v hv
      rcases List.mem_append.mp hlvl with hlvl | hlvl
      · exact hk.1 lvl (List.dropLast_subset _ hlvl) v hv
      · exact hs.1 lvl hlvl v hv
    show (((kept.dropLast ++ spineLevels).getD H []).getD 0 []).length ≤ N
    rcases getD_mem_or ((kept.dropLast ++ spineLevels).getD H []) 0 [] with h | h
    · rcases getD_mem_or (kept.dropLast ++ spineLevels) H [] with h' | h'
      · exact hall _ h' _ h
      · rw [h'] at h
        cases h
    · rw [h]
      exact Nat.zero_le _
  · rw [ho.2, hl.2, hk.2.2, hs.2, ← hl.1.length_eq, List.length_range,
      merkleCalls_pow b b le_rfl, sum_map_const,
      List.length_range, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, TAG_length, List.length_replicate, be_length,
      be_length, adrs_length, hS, Nat.sub_self, pow_zero]
    unfold keygenCalls
    simp only [N]
    omega

end Calls

end leanXMSS.Spec
