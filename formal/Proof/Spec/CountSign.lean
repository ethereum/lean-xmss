module

public import Proof.Spec.CountKeygen

@[expose] public section

/-!
# The calls of the signer

Under a well-formed secret key the signer makes at most `signFixed = 242,845` calls of `π` plus
one per search attempt (`runs_signTries`), and exactly that many when it returns a signature. On
invalid inputs (`m.length ≠ MSG_LEN` or `2^H ≤ e`) it returns `(none, 0)` with no calls; if the
search exhausts its attempts, the only call outside the search is for `R0`, and the signer returns
`none` before deriving the secrets, walking the chains or building the path. `signTries` also
returns the number of attempts.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model Calls

/-- `randomizer`, with the number of randomizers it tried. -/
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
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then pure (none, 0) else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)
    let r ← randomizerTries sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let starts ← wotsSecrets sk.P sk.S e
      let values ← starts.zipIdx.mapM fun (start, i) ↦ chain sk.P e i start 0 (x.getD i 0)
      let path ← path sk e
      pure (some (R ++ values.flatten ++ path.flatten), tries)

/-- The signer's calls of `π` outside its search: `R0`, the 10 calls of the secrets, the `T` chain
steps up to the digits, and the `2^CACHED` one-time public keys and the `2^CACHED − 1` nodes of the
path. -/
def signFixed : ℕ := 1 + 10 + T + (2 ^ CACHED * 236 + (2 ^ CACHED - 1))

theorem signFixed_eq : signFixed = 242_845 := by decide

/-- The most calls of `π` of one signature: the search to its limit. -/
def signCalls : ℕ := signFixed + ATTEMPTS

theorem signCalls_eq : signCalls = 4_295_210_141 := by decide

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

/-- The path: the `2^CACHED` one-time public keys and the `2^CACHED − 1` nodes of the subtree. -/
theorem runs_path (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) :
    Runs (path sk e) fun _ n ↦ n = 242_687 := by
  unfold path
  dsimp only
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 236) _ fun j _ ↦
    runs_wotsPk _ hsk.P hsk.S).bind fun leaves m hl ↦
      (runs_merkle _ hsk.P CACHED leaves fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun _ k hk ↦
        Runs.pure _ ?_
  rw [hl.2, hk.2.2, ← hl.1.length_eq, sum_map_const, List.length_range]
  decide +kernel

/-- The signer under a well-formed secret key: at most `signFixed` calls plus one per attempt,
exactly that many when it signs, and at most `ATTEMPTS` attempts. -/
theorem runs_signTries (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) :
    Runs (signTries sk e m) fun r n ↦ r.2 ≤ ATTEMPTS ∧ n ≤ signFixed + r.2 ∧
      (r.1.isSome → n = signFixed + r.2) := by
  unfold signTries
  split
  · exact Runs.pure _ ⟨Nat.zero_le _, Nat.zero_le _, fun h ↦ by cases h⟩
  · next hv =>
    have hm : m.length = MSG_LEN := by
      by_contra h
      exact hv (Or.inl h)
    refine ((runs_keccak256 _).mono (Q := fun _ n ↦ n = 1) fun _ _ h ↦ by
        rw [h.2]
        simp only [List.length_append, hsk.prf, hsk.P, FRAME_length, hm, be_length]
        rfl).bind fun o n hn ↦
      (runs_randomizerTries e _ hsk.P hsk.root hm ATTEMPTS 0).bind fun r k hr ↦ ?_
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · refine Runs.pure _ ⟨hr.2.1, ?_, fun h ↦ by cases h⟩
      dsimp only at hr ⊢
      rw [hn, hr.1, signFixed_eq]
      clear hr
      omega
    · obtain ⟨hsum, hlen⟩ := hr.2.2 R x rfl
      dsimp only at hr ⊢
      refine (runs_wotsSecrets e hsk.P hsk.S).bind fun starts s hs ↦
        (Runs.mapM (Q := fun _ _ ↦ True) (fun p ↦ x.getD p.2 0) _ fun p hp ↦
          (runs_chain e p.2 0 _ hsk.P (hs.2.1 _ (List.fst_mem_of_mem_zipIdx hp))).mono
            fun _ _ h ↦ ⟨trivial, by rw [h.2, Nat.sub_zero]⟩).bind
        fun _ v hvalues ↦ (runs_path sk hsk e).bind fun _ p hp ↦
          Runs.pure _ ⟨hr.2.1, ?_, fun _ ↦ ?_⟩ <;>
      · rw [hn, hr.1, hs.2.2, hvalues.2, sum_map_zipIdx starts fun i ↦ x.getD i 0, hs.1, ← hlen, map_range_getD, hsum, hp,
          signFixed_eq, show T = 147 from rfl]
        clear hr
        omega

end Calls

end leanXMSS.Spec
