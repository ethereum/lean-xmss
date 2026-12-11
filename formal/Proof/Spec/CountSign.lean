module

public import Proof.Spec.CountKeygen

@[expose] public section

/-!
# The calls of the signer

The signer under a well-formed secret key makes at most `signFixed = 242,867` calls of `π` plus one
per attempt of its search, whatever `π` answers: `R0`, the secrets, the chain steps up to the digits
(which sum to `T`), and the path's active one-time public keys, subtree and surrogate siblings.
`signTries` is the signer with the number of attempts of its search.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model Calls

/-- `randomizer`, with the number of digits it hashed. -/
def randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → Perm (Option (Bytes × List ℕ) × ℕ)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits P root e m R
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> randomizerTries P root e m R0 attempts (c + 1)

/-- `sign`, with the number of attempts of its search. -/
def signTries (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes × ℕ) := do
  if m.length ≠ MSG_LEN ∨ e < sk.first ∨ sk.last < e ∨ 2 ^ H ≤ e then pure (none, 0) else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)
    let r ← randomizerTries sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let starts ← wotsSecrets sk.P sk.S e
      let values ← starts.zipIdx.mapM fun (start, i) ↦ chain sk.P e i start 0 (x.getD i 0)
      let path ← path sk e
      pure (some (le 4 e ++ R ++ values.flatten ++ path.flatten), tries)

/-- The signer's calls of `π` outside its search (worst case across all leaf ranges): `R0`, the 10
calls of the secrets, the `T` chain steps up to the digits, the `2^CACHED` one-time public keys and
`2^CACHED − 1` nodes of the lower block, and up to `H − CACHED` surrogate siblings above `CACHED`. -/
def signFixed : ℕ := 1 + 10 + T + (2 ^ CACHED * 236 + (2 ^ CACHED - 1) + (H - CACHED))

theorem signFixed_eq : signFixed = 242_867 := by decide

/-- The most calls of `π` of one signature: the search to its limit. -/
def signCalls : ℕ := signFixed + ATTEMPTS

theorem signCalls_eq : signCalls = 4_295_210_163 := by decide

theorem randomizerTries_fst (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    Prod.fst <$> randomizerTries P root e m R0 attempts c = randomizer P root e m R0 attempts c
  | 0, _ => by simp [randomizerTries, randomizer]
  | attempts + 1, c => by
    rw [randomizerTries, randomizer, map_bind]
    refine bind_congr fun x ↦ ?_
    split
    · simp
    · rw [Functor.map_map]
      exact randomizerTries_fst P root e m R0 attempts (c + 1)

/-- Forgetting the attempts gives the signer back. -/
theorem signTries_fst (sk : SecretKey) (e : ℕ) (m : Bytes) :
    Prod.fst <$> signTries sk e m = sign sk e m := by
  rw [signTries, sign]
  split
  · simp
  · rw [map_bind]
    refine bind_congr fun o ↦ ?_
    rw [← randomizerTries_fst, bind_map_left, map_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · simp
    · simp only [map_bind, map_pure]

namespace Calls

/-- The search: one call per attempt, and a found randomizer's digits have `V` digits of sum `T`. -/
theorem runs_randomizerTries {P root m : Bytes} (e : ℕ) (R0 : ℕ) (hP : P.length = N)
    (hroot : root.length ≤ N) (hm : m.length = MSG_LEN) : ∀ attempts c,
    Runs (randomizerTries P root e m R0 attempts c) fun r n ↦ n = r.2 ∧ r.2 ≤ attempts ∧
      ∀ R x, r.1 = some (R, x) → x.sum = T ∧ x.length = V
  | 0, _ => Runs.pure _ ⟨rfl, le_rfl, fun _ _ h ↦ by cases h⟩
  | attempts + 1, c => by
    rw [randomizerTries]
    refine (runs_digits e hP hroot hm (be_length _ _)).bind fun x n hx ↦ ?_
    split
    · next hsum =>
      exact Runs.pure _ ⟨by rw [hx.2.2], by omega, fun R x' h ↦ by
        cases h
        exact ⟨hsum, hx.1⟩⟩
    · exact Runs.map ((runs_randomizerTries e R0 hP hroot hm attempts (c + 1)).mono fun r k hk ↦
        ⟨by rw [hx.2.2, hk.1]; omega, by dsimp only; omega, hk.2.2⟩)

private theorem merkleCallsRange_aligned_block (q h : ℕ) :
    merkleCallsRange (q * 2 ^ h) (q * 2 ^ h + 2 ^ h - 1) h = 2 ^ h - 1 := by
  induction h generalizing q with
  | zero => simp [merkleCallsRange]
  | succ h ih =>
    have hpos : 0 < 2 ^ h := by positivity
    have hpos1 : 0 < 2 ^ (h + 1) := by positivity
    rw [merkleCallsRange_eq_sum]
    have hterm : ∀ z ∈ List.range (h + 1),
        ((q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1) / 2 ^ (z + 1) + 1 -
          (q * 2 ^ (h + 1)) / 2 ^ (z + 1)) +
        (if (q * 2 ^ (h + 1)) / 2 ^ z % 2 = 1 then 1 else 0) +
        (if (q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1) / 2 ^ z % 2 = 0 then 1 else 0) =
        2 ^ (h - z) := by
      intro z hz
      rw [List.mem_range] at hz
      have hsplit : 2 ^ (h + 1) = 2 ^ (h - z) * 2 ^ (z + 1) := by
        rw [← Nat.pow_add, show h - z + (z + 1) = h + 1 by omega]
      have hsplit0 : 2 ^ (h + 1) = (2 * 2 ^ (h - z)) * 2 ^ z := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show h - z + z = h by omega, Nat.pow_succ, Nat.mul_comm]
      have h1 : (q * 2 ^ (h + 1)) / 2 ^ (z + 1) = q * 2 ^ (h - z) := by
        rw [hsplit, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      have h2 : (q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1) / 2 ^ (z + 1) = q * 2 ^ (h - z) + 2 ^ (h - z) - 1 := by
        have hlt : 2 ^ (z + 1) - 1 < 2 ^ (z + 1) := by
          have : 0 < 2 ^ (z + 1) := by positivity
          omega
        have hrew : q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1 =
            (2 ^ (z + 1) - 1) + (q * 2 ^ (h - z) + 2 ^ (h - z) - 1) * 2 ^ (z + 1) := by
          have h1' : 1 ≤ 2 ^ (h - z) := Nat.one_le_two_pow
          have h2' : 1 ≤ 2 ^ (z + 1) := Nat.one_le_two_pow
          have hmul1 : (q * 2 ^ (h - z) + 2 ^ (h - z) - 1) * 2 ^ (z + 1) =
              q * 2 ^ (h + 1) + 2 ^ (h + 1) - 2 ^ (z + 1) := by
            rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hsplit]
          have hle1 : 2 ^ (z + 1) ≤ q * 2 ^ (h + 1) + 2 ^ (h + 1) := by
            have : 2 ^ (z + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          omega
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have h3 : (q * 2 ^ (h + 1)) / 2 ^ z % 2 = 0 := by
        rw [hsplit0, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
        have : q * (2 * 2 ^ (h - z)) = 2 * (q * 2 ^ (h - z)) := by ring
        rw [this]
        omega
      have h4 : (q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1) / 2 ^ z % 2 = 1 := by
        have hlt : 2 ^ z - 1 < 2 ^ z := by
          have : 0 < 2 ^ z := by positivity
          omega
        have hrew : q * 2 ^ (h + 1) + 2 ^ (h + 1) - 1 =
            (2 ^ z - 1) + (q * (2 * 2 ^ (h - z)) + 2 * 2 ^ (h - z) - 1) * 2 ^ z := by
          have h1' : 1 ≤ 2 ^ (h - z) := Nat.one_le_two_pow
          have h2' : 1 ≤ 2 ^ z := Nat.one_le_two_pow
          have hmul1 : (q * (2 * 2 ^ (h - z)) + 2 * 2 ^ (h - z) - 1) * 2 ^ z =
              q * 2 ^ (h + 1) + 2 ^ (h + 1) - 2 ^ z := by
            rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hsplit0]
          have hle1 : 2 ^ z ≤ q * 2 ^ (h + 1) + 2 ^ (h + 1) := by
            have : 2 ^ z ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          omega
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
        have h1' : 1 ≤ 2 ^ (h - z) := Nat.one_le_two_pow
        have hfac : q * (2 * 2 ^ (h - z)) + 2 * 2 ^ (h - z) = 2 * ((q + 1) * 2 ^ (h - z)) := by ring
        have hposK : 1 ≤ (q + 1) * 2 ^ (h - z) := Nat.mul_pos (Nat.succ_pos q) h1'
        rw [hfac]
        omega
      rw [h1, h2, h3, h4]
      have : 1 ≤ 2 ^ (h - z) := Nat.one_le_two_pow
      simp only [show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      omega
    rw [List.map_congr_left hterm]
    have hpow_sum : ∀ m : ℕ, ((List.range (m + 1)).map fun z ↦ 2 ^ (m - z)).sum = 2 ^ (m + 1) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ihn =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hshift : ((List.range (k + 1)).map fun z ↦ 2 ^ (k + 1 - z)) =
            ((List.range (k + 1)).map fun z ↦ 2 * 2 ^ (k - z)) := by
          refine List.map_congr_left fun z hz ↦ ?_
          rw [List.mem_range] at hz
          rw [show k + 1 - z = (k - z) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hmul : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map fun z ↦ 2 * f z).sum = 2 * (l.map f).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons x l ihl => simp [ihl, Nat.mul_add]
        rw [hshift, hmul, ihn]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [Nat.sub_self, Nat.pow_zero, Nat.pow_succ]
        omega
    exact hpow_sum h

/-- The path: at most `2^CACHED * 236 + (2^CACHED - 1) + (H - CACHED) = 242,709` calls. -/
theorem runs_path (sk : SecretKey) (hsk : sk.WellFormed) {e : ℕ}
    (he : sk.first ≤ e ∧ e ≤ sk.last) :
    Runs (path sk e) fun _ n ↦ n ≤ 242_709 := by
  unfold path
  dsimp only
  set block := e / 2 ^ CACHED * 2 ^ CACHED
  set bFirst := max sk.first block
  set bLast := min sk.last (block + 2 ^ CACHED - 1)
  have hbe_lo : block ≤ e := Nat.div_mul_le_self e _
  have hbe_hi : e ≤ block + 2 ^ CACHED - 1 := by
    have : e < block + 2 ^ CACHED := by
      have hpos : 0 < 2 ^ CACHED := by positivity
      have hdm := Nat.div_add_mod e (2 ^ CACHED)
      rw [Nat.mul_comm] at hdm
      have := Nat.mod_lt e hpos
      dsimp only [block]
      omega
    omega
  have hbfl : bFirst ≤ bLast := by omega
  have hble : bLast + 1 - bFirst ≤ 2 ^ CACHED := by
    have hpos : 0 < 2 ^ CACHED := by positivity
    have h1 : block ≤ bFirst := le_max_right _ _
    have h2 : bLast ≤ block + 2 ^ CACHED - 1 := min_le_right _ _
    omega
  have hb_div : bFirst / 2 ^ CACHED = e / 2 ^ CACHED := by
    have hpos : 0 < 2 ^ CACHED := by positivity
    have hlo : e / 2 ^ CACHED ≤ bFirst / 2 ^ CACHED := by
      rw [Nat.le_div_iff_mul_le hpos]
      exact le_max_right _ _
    have hhi : bFirst / 2 ^ CACHED ≤ e / 2 ^ CACHED := Nat.div_le_div_right (by omega)
    omega
  let sibCost (z : ℕ) : ℕ :=
    if sk.first / 2 ^ z ≤ (e / 2 ^ z).xor 1 ∧ (e / 2 ^ z).xor 1 ≤ sk.last / 2 ^ z then 0 else 1
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 236) _ fun idx _ ↦
    runs_wotsPk idx hsk.P hsk.S).bind fun leaves m hl ↦
      (runs_merkle hbfl hsk.P hsk.S CACHED leaves
        (by rw [← hl.1.length_eq, List.length_range'])
        fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun lower k hk ↦
          (Runs.mapM (Q := fun _ _ ↦ True) sibCost _ fun z _ ↦ by
            dsimp only [sibCost]
            split
            · split <;> exact Runs.pure _ ⟨trivial, rfl⟩
            · exact (runs_surrogate z _ hsk.P hsk.S).mono fun _ _ h ↦ ⟨trivial, h.2⟩).mono
            fun _ s hs ↦ ?_
  rw [hl.2, hk.2.2, hs.2, sum_map_const, List.length_range']
  have hsum_le : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ z ∈ l, f z ≤ g z) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hfg
    induction l with
    | nil => simp
    | cons x l ihl =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hfg x List.mem_cons_self) (ihl fun z hz ↦ hfg z (List.mem_cons_of_mem _ hz))
  by_cases hfull : bLast + 1 - bFirst = 2 ^ CACHED
  · have hbf : bFirst = block := by omega
    have hbl : bLast = block + 2 ^ CACHED - 1 := by omega
    have hm : merkleCallsRange bFirst bLast CACHED = 2 ^ CACHED - 1 := by
      rw [hbf, hbl]
      exact merkleCallsRange_aligned_block (e / 2 ^ CACHED) CACHED
    have hsk_lo : sk.first ≤ block := by omega
    have hsk_hi : block + 2 ^ CACHED - 1 ≤ sk.last := by omega
    have hsib_low : ∀ z ∈ List.range H, sibCost z ≤ if z < CACHED then 0 else 1 := by
      intro z _
      dsimp only [sibCost]
      by_cases hz : z < CACHED
      · rw [ite_eq_left hz]
        have hpow : 2 ^ CACHED = 2 ^ (CACHED - z) * 2 ^ z := by
          rw [← Nat.pow_add, show CACHED - z + z = CACHED by omega]
        have hposz : 0 < 2 ^ z := by positivity
        have hposc : 0 < 2 ^ CACHED := by positivity
        have hq_lo : block / 2 ^ z = (e / 2 ^ CACHED) * 2 ^ (CACHED - z) := by
          dsimp only [block]
          rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ hposz]
        have hq_hi : (block + 2 ^ CACHED - 1) / 2 ^ z =
            (e / 2 ^ CACHED) * 2 ^ (CACHED - z) + 2 ^ (CACHED - z) - 1 := by
          dsimp only [block]
          have h1 : 1 ≤ 2 ^ (CACHED - z) := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
          have hmul1 : (e / 2 ^ CACHED * 2 ^ (CACHED - z) + 2 ^ (CACHED - z) - 1) * 2 ^ z =
              e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED - 2 ^ z := by
            rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow]
          have hle1 : 2 ^ z ≤ e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED := by
            have : 2 ^ z ≤ 2 ^ CACHED := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hrew : e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED - 1 =
              (2 ^ z - 1) + (e / 2 ^ CACHED * 2 ^ (CACHED - z) + 2 ^ (CACHED - z) - 1) * 2 ^ z := by
            omega
          rw [hrew, Nat.add_mul_div_right _ _ hposz, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hez_lo : (e / 2 ^ CACHED) * 2 ^ (CACHED - z) ≤ e / 2 ^ z := by
          rw [← hq_lo]
          exact Nat.div_le_div_right hbe_lo
        have hez_hi : e / 2 ^ z ≤ (e / 2 ^ CACHED) * 2 ^ (CACHED - z) + 2 ^ (CACHED - z) - 1 := by
          rw [← hq_hi]
          exact Nat.div_le_div_right hbe_hi
        have heven : 2 ∣ 2 ^ (CACHED - z) := by
          have : CACHED - z = (CACHED - z - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          exact dvd_mul_left 2 _
        have hxor_in : (e / 2 ^ CACHED) * 2 ^ (CACHED - z) ≤ (e / 2 ^ z).xor 1 ∧
            (e / 2 ^ z).xor 1 ≤ (e / 2 ^ CACHED) * 2 ^ (CACHED - z) + 2 ^ (CACHED - z) - 1 := by
          have hxor_even : ∀ k : ℕ, (2 * k).xor 1 = 2 * k + 1 := fun k ↦ by
            apply Nat.eq_of_testBit_eq; intro i
            change ((2 * k) ^^^ 1).testBit i = (2 * k + 1).testBit i
            rw [Nat.testBit_xor]
            cases i with
            | zero => simp [Nat.testBit_zero]
            | succ i => simp [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
          have hxor_odd : ∀ k : ℕ, (2 * k + 1).xor 1 = 2 * k := fun k ↦ by
            apply Nat.eq_of_testBit_eq; intro i
            change ((2 * k + 1) ^^^ 1).testBit i = (2 * k).testBit i
            rw [Nat.testBit_xor]
            cases i with
            | zero => simp [Nat.testBit_zero]
            | succ i => simp [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
          have hxor_eq : (e / 2 ^ z).xor 1 = if (e / 2 ^ z) % 2 = 0 then e / 2 ^ z + 1 else e / 2 ^ z - 1 := by
            by_cases hm2 : (e / 2 ^ z) % 2 = 0
            · rw [ite_eq_left hm2]
              have hd := Nat.div_add_mod (e / 2 ^ z) 2
              have h2 : e / 2 ^ z = 2 * (e / 2 ^ z / 2) := by omega
              rw [h2, hxor_even]
            · rw [ite_eq_right hm2]
              have hd := Nat.div_add_mod (e / 2 ^ z) 2
              have h2 : e / 2 ^ z = 2 * (e / 2 ^ z / 2) + 1 := by omega
              rw [h2, hxor_odd]
              omega
          obtain ⟨t, ht⟩ := heven
          have ht_pos : 1 ≤ t := by
            have : 1 ≤ 2 ^ (CACHED - z) := Nat.one_le_two_pow
            omega
          rw [hxor_eq]
          rw [ht] at hez_lo hez_hi ⊢
          have hq2 : (e / 2 ^ CACHED) * (2 * t) = 2 * (e / 2 ^ CACHED * t) := by ring
          rw [hq2] at hez_lo hez_hi ⊢
          split <;> omega
        have hcond : sk.first / 2 ^ z ≤ (e / 2 ^ z).xor 1 ∧ (e / 2 ^ z).xor 1 ≤ sk.last / 2 ^ z :=
          ⟨(Nat.div_le_div_right hsk_lo).trans (hq_lo ▸ hxor_in.1),
            (hq_hi ▸ hxor_in.2).trans (Nat.div_le_div_right hsk_hi)⟩
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hz]
        split <;> omega
    have hs_le : ((List.range H).map sibCost).sum ≤ H - CACHED := by
      calc _ ≤ ((List.range H).map fun z ↦ if z < CACHED then 0 else 1).sum := hsum_le _ _ _ hsib_low
        _ = H - CACHED := by decide
    rw [hfull, hm]
    have hC : 2 ^ CACHED = 1024 := by decide
    have hHC : H - CACHED = 22 := by decide
    omega
  · have hlt : bLast + 1 - bFirst ≤ 2 ^ CACHED - 1 := by omega
    have hm : merkleCallsRange bFirst bLast CACHED ≤ (2 ^ CACHED - 1) + 2 * CACHED :=
      merkleCallsRange_le_of_bound hbfl (by
        rw [hb_div]
        have : 1 ≤ 2 ^ CACHED := Nat.one_le_two_pow
        omega)
    have hs_le : ((List.range H).map sibCost).sum ≤ H := by
      calc _ ≤ ((List.range H).map fun _ ↦ 1).sum := hsum_le _ _ _ fun _ _ ↦ by
              dsimp only [sibCost]; split <;> omega
        _ = H := by rw [sum_map_const, List.length_range, Nat.mul_one]
    have hC : 2 ^ CACHED = 1024 := by decide
    have hC' : CACHED = 10 := rfl
    have hH : H = 32 := rfl
    omega

/-- The signer under a well-formed secret key: at most `signFixed` calls plus one per attempt,
and at most `ATTEMPTS` attempts. -/
theorem runs_signTries (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) :
    Runs (signTries sk e m) fun r n ↦ r.2 ≤ ATTEMPTS ∧ n ≤ signFixed + r.2 := by
  unfold signTries
  split
  · exact Runs.pure _ ⟨Nat.zero_le _, Nat.zero_le _⟩
  · next hcond =>
    push Not at hcond
    obtain ⟨hm, hlo, hhi, _⟩ := hcond
    refine (runs_keccak256 _).bind fun o n₀ ho ↦ ?_
    have hn₀ : n₀ = 1 := by
      rw [ho.2, List.length_append, List.length_append, List.length_append, List.length_append,
        hsk.prf, hsk.P, FRAME_length, hm, be_length]
      rfl
    refine (runs_randomizerTries e (toNat (o.take N)) hsk.P hsk.root hm ATTEMPTS 0).bind
      fun r n₁ hr ↦ ?_
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · refine Runs.pure _ ⟨hr.2.1, ?_⟩
      dsimp only at hr ⊢
      rw [hn₀, hr.1]
      unfold signFixed
      omega
    · obtain ⟨hsum, hlen⟩ := hr.2.2 R x rfl
      refine (runs_wotsSecrets e hsk.P hsk.S).bind fun starts n₂ hs ↦ ?_
      refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun p ↦ x.getD p.2 0) _ ?_).bind
        fun values n₃ hv ↦ ?_
      · rintro ⟨s, i⟩ hp
        exact (runs_chain e i 0 (x.getD i 0) hsk.P (hs.2.1 _ (List.fst_mem_of_mem_zipIdx hp))).mono
          fun v n h ↦ ⟨h.1, by rw [h.2, Nat.sub_zero]⟩
      refine (runs_path sk hsk ⟨hlo, hhi⟩).bind fun p n₄ hp ↦ Runs.pure _ ⟨hr.2.1, ?_⟩
      have hsteps : n₃ = T := by
        rw [hv.2, sum_map_zipIdx _ (x.getD · 0), hs.1, ← hlen]
        have hmap := map_range_getD_map x 0 id
        rw [List.map_id] at hmap
        exact (congrArg List.sum hmap).trans hsum
      dsimp only at hr ⊢
      rw [hn₀, hr.1, hs.2.2, hsteps]
      have hsf : signFixed = 242_867 := signFixed_eq
      have hT : T = 147 := rfl
      omega

end Calls

end leanXMSS.Spec
