module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of key generation

Key generation for a leaf range `r : LeafRange` makes `keygenCalls r` calls of `π`, whatever `π`
answers: the SHAKE256 call of `P` and `SK.prf`, `236` calls per active one-time public key, and the
active internal nodes and left/right surrogate calls at each level. For `LeafRange.full` this is
`237 · 2^32 = 1,017,907,249,152`, and every range makes at most that many calls (`keygenCalls_le_full`).
-/

namespace leanXMSS.Spec

open Model Calls

theorem keygenCalls_full_eq : keygenCalls LeafRange.full = 1_017_907_249_152 := by decide +kernel

/-- The lengths and range bounds that the signer's calls depend on. -/
structure SecretKey.WellFormed (sk : SecretKey) : Prop where
  S : sk.S.length = 32
  P : sk.P.length = N
  prf : sk.prf.length = 32
  root : sk.root.length ≤ N
  first_le_last : sk.first ≤ sk.last
  last_lt : sk.last < 2 ^ H

namespace Calls

theorem merkleCallsRange_le_of_bound {a b h : ℕ} (_hab : a ≤ b) (hb : b < a / 2 ^ h * 2 ^ h + 2 ^ h) :
    merkleCallsRange a b h ≤ (2 ^ h - 1) + 2 * h := by
  cases h with
  | zero => simp [merkleCallsRange]
  | succ h =>
    have ha_div : a / 2 ^ (h + 1) * 2 ^ (h + 1) ≤ a := Nat.div_mul_le_self a _
    rw [merkleCallsRange_eq_sum]
    have hterm : ∀ z ∈ List.range (h + 1),
        (b / 2 ^ (z + 1) + 1 - a / 2 ^ (z + 1)) +
          (if a / 2 ^ z % 2 = 1 then 1 else 0) +
          (if b / 2 ^ z % 2 = 0 then 1 else 0) ≤ 2 ^ (h - z) + 2 := by
      intro z hz
      rw [List.mem_range] at hz
      have hpow : 2 ^ (h + 1) = 2 ^ (h - z) * 2 ^ (z + 1) := by
        rw [← Nat.pow_add, show h - z + (z + 1) = h + 1 by omega]
      have hpos : 0 < 2 ^ (z + 1) := by positivity
      have ha1 : a / 2 ^ (h + 1) * 2 ^ (h - z) ≤ a / 2 ^ (z + 1) := by
        rw [Nat.le_div_iff_mul_le hpos, Nat.mul_assoc, ← hpow]
        exact ha_div
      have hb1 : b / 2 ^ (z + 1) < (a / 2 ^ (h + 1) + 1) * 2 ^ (h - z) := by
        rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_assoc, ← hpow, Nat.add_mul, Nat.one_mul]
        exact hb
      have : 1 ≤ 2 ^ (h - z) := Nat.one_le_two_pow
      rw [Nat.add_mul, Nat.one_mul] at hb1
      have h1 : (if a / 2 ^ z % 2 = 1 then 1 else 0) ≤ 1 := by split <;> omega
      have h2 : (if b / 2 ^ z % 2 = 0 then 1 else 0) ≤ 1 := by split <;> omega
      omega
    calc _ ≤ ((List.range (h + 1)).map fun z ↦ 2 ^ (h - z) + 2).sum := sum_map_le _ _ _ hterm
      _ = ((List.range (h + 1)).map fun z ↦ 2 ^ (h - z)).sum +
            ((List.range (h + 1)).map fun _ ↦ 2).sum := sum_map_add _ _ _
      _ = (2 ^ (h + 1) - 1) + 2 * (h + 1) := by
          rw [sum_range_pow_sub h, sum_map_const, List.length_range, Nat.mul_comm]

theorem keygenCalls_le_full (r : LeafRange) : keygenCalls r ≤ 1_017_907_249_152 := by
  by_cases hfull : r = LeafRange.full
  · rw [hfull, keygenCalls_full_eq]
  · have hlt : r.last + 1 - r.first ≤ 2 ^ H - 1 := by
      have hf := r.first_le_last
      have hl := r.last_lt
      by_contra h
      apply hfull
      cases r
      simp only [LeafRange.full, LeafRange.mk.injEq] at h ⊢
      omega
    have hm : merkleCallsRange r.first r.last H ≤ (2 ^ H - 1) + 2 * H :=
      merkleCallsRange_le_of_bound r.first_le_last (by
        have := r.last_lt
        have : r.first / 2 ^ H = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt r.first_le_last r.last_lt)
        rw [this]
        omega)
    rw [keygenCalls, ← merkleCallsRange_eq_sum]
    have hH : 2 ^ H = 4_294_967_296 := by decide
    have hH' : H = 32 := rfl
    omega

/-- Key generation from a 32-byte seed over `r`: `keygenCalls r` calls, a well-formed secret key. -/
theorem runs_keygen (r : LeafRange) (S : Bytes) (hS : S.length = 32) :
    Runs (keygen S r.first r.last) fun out n ↦
      out.2.WellFormed ∧ out.2.first = r.first ∧ out.2.last = r.last ∧ n = keygenCalls r := by
  unfold keygen
  refine (runs_shake256 _ _).bind fun o n ho ↦ ?_
  have hP : (o.take N).length = N := by rw [List.length_take, ho.1]; rfl
  have hprf : (o.drop N).length = 32 := by rw [List.length_drop, ho.1]; rfl
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 236) _ fun e _ ↦
    runs_wotsPk e hP hS).bind fun leaves m hl ↦
      (runs_merkle r.first_le_last hP hS H leaves (by rw [← hl.1.length_eq, List.length_range'])
        fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun levels k hk ↦
          Runs.pure _ ⟨⟨hS, hP, hprf, ?_, r.first_le_last, r.last_lt⟩, rfl, rfl, ?_⟩
  · rcases getD_mem_or (levels.getD H []) 0 [] with h | h
    · rcases getD_mem_or levels H [] with h' | h'
      · exact hk.1 _ h' _ h
      · rw [h'] at h
        cases h
    · rw [h]
      exact Nat.zero_le _
  · rw [ho.2, hl.2, hk.2.2, sum_map_const, List.length_range',
      List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, TAG_length, List.length_replicate, be_length,
      be_length, adrs_length, hS, keygenCalls, ← merkleCallsRange_eq_sum]
    simp only [N]
    omega

end Calls

end leanXMSS.Spec
