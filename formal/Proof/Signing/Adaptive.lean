module

public import Proof.Signing.Rom

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# The signer at a leaf index and a message an adversary chooses, with two random oracles

The search of a signature at leaf index `e` for message `M` hashes points of one line: the digest
inputs `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE32 e` of the randomizers `R` (`linePoint`), distinct for
distinct lines and randomizers (`linePoint_inj`). Key generation hashes no point of any line, and a
signature at leaf index `e` only points of lines at `e` (`allQ_signTries`).

The chance that the signer of a line fails or makes more than `X` attempts, from a cache
(`slowChance`), is a martingale of the random oracles: running any computation first leaves its mean
(`tsum_slowChance`). It is at most `rho ^ X` when no point of the line is cached
(`slowChance_le_of_not_touched`), whatever else the cache holds, the answer of the randomizer `R0`
included. The potential of a cache (`slowPotential`) is the sum of these chances over the lines with
a cached point, at leaf indices not yet requested: in the mean it grows by at most `rho ^ X` at a
hash query of the adversary, which touches at most one new line, and not at a signing request, whose
new points lie on lines at the requested index (`tsum_slowPotential_query_le`,
`tsum_slowPotential_sign_le`). The adversary's choice of a line at an unused leaf index then fails
with probability at most `rho ^ X` plus the potential: after `q` hash queries of the adversary, at
most `(q + 1) · rho ^ X` (`romBoundAdv_adaptive`), whatever the adversary knows (the secret key
included) and however many signatures it asks for.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Spec.Gen

open Model Transfer HashSig Generic Calls

/-! ### Lines of digest inputs -/

/-- A line for leaf range `r`: an active leaf index and a message. -/
abbrev Line (r : LeafRange) := ActiveIndex r × Vector UInt8 MSG_LEN

/-- Point `x` of a line under a parameter and a root: the digest input of the randomizer `x`. -/
def linePoint (P root : Bytes) {r : LeafRange} (L : Line r) (x : ℕ) : Bytes :=
  digestInput P root L.1.val L.2.toList (be N x)

theorem dIn_eq_linePoint (P root : Bytes) {r : LeafRange} (L : Line r) (R0 c : ℕ) :
    dIn P root L.1.val L.2.toList R0 c = linePoint P root L ((R0 + c) % 2 ^ (8 * N)) := rfl

theorem isSearchInput_linePoint {P root : Bytes} (hP : P.length = N)
    (hroot : root.length = 0 ∨ root.length = N) {r : LeafRange} (L : Line r) (x : ℕ) :
    IsSearchInput (linePoint P root L x) := by
  unfold IsSearchInput linePoint digestInput
  simp only [List.length_append, Calls.be_length, hP, Vector.length_toList, FRAME_length]
  simp only [N, MSG_LEN] at hroot ⊢
  omega

/-- Digest inputs of messages of one length, leaf indices below `2^32` and randomizers below
`2^144` are distinct. -/
theorem digestInput_inj {P root : Bytes} {e e' : ℕ} {m m' : Bytes} {x x' : ℕ}
    (he : e < 2 ^ H) (he' : e' < 2 ^ H) (hm : m.length = m'.length) (hx : x < 2 ^ (8 * N))
    (hx' : x' < 2 ^ (8 * N))
    (h : digestInput P root e m (be N x) = digestInput P root e' m' (be N x')) :
    e = e' ∧ m = m' ∧ x = x' := by
  unfold digestInput at h
  simp only [List.append_assoc] at h
  obtain ⟨hR, h2⟩ := List.append_inj h (by rw [Calls.be_length, Calls.be_length])
  have h3 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h2))
  obtain ⟨hmm, hee⟩ := List.append_inj h3 hm
  rw [pow256] at hx hx'
  refine ⟨Spec.be_inj (n := 4) ?_ ?_ hee, hmm, Spec.be_inj hx hx' hR⟩
  · norm_num [H] at he ⊢
    omega
  · norm_num [H] at he' ⊢
    omega

theorem linePoint_inj {P root : Bytes} {r : LeafRange} {L L' : Line r} {x x' : ℕ}
    (hx : x < 2 ^ (8 * N)) (hx' : x' < 2 ^ (8 * N))
    (h : linePoint P root L x = linePoint P root L' x') :
    L = L' ∧ x = x' := by
  obtain ⟨he, hm, hxx⟩ := digestInput_inj L.1.val.isLt L'.1.val.isLt (by simp) hx hx' h
  exact ⟨Prod.ext (Subtype.ext (Fin.ext he)) (Vector.toList_inj.mp hm), hxx⟩

/-- The cache holds a point of the line. -/
def LineTouched (P root : Bytes) (c : Cache) {r : LeafRange} (L : Line r) : Prop :=
  ∃ x < 2 ^ (8 * N), c (.inl (linePoint P root L x)) ≠ none

/-! ### The queries of a signature -/

/-- A query that is no point of a line at a leaf index other than `e`. -/
def OffLines (r : LeafRange) (P root : Bytes) (e : ℕ) (t : Hashes.Domain) : Prop :=
  ∀ L : Line r, (L.1.val : ℕ) ≠ e → ∀ x < 2 ^ (8 * N), t ≠ .inl (linePoint P root L x)

theorem offLines_of_notSearch (r : LeafRange) {P root : Bytes} (hP : P.length = N)
    (hroot : root.length = 0 ∨ root.length = N) (e : ℕ) {t : Hashes.Domain} (ht : NotSearch t) :
    OffLines r P root e t := by
  rintro L - x - rfl
  exact ht (isSearchInput_linePoint hP hroot L x)

theorem allQ_randomizerTries (r : LeafRange) (P root : Bytes) {e : ℕ} (he : e < 2 ^ H) {m : Bytes}
    (hm : m.length = MSG_LEN) (R0 : ℕ) :
    ∀ a c₀, AllQueriesSatisfy (randomizerTries khH P root e m R0 a c₀) (OffLines r P root e)
  | 0, _ => allQueriesSatisfy_pure _ _
  | a + 1, c₀ => by
    rw [randomizerTries, digits_khH, bind_assoc]
    refine allQueriesSatisfy_bind
      (allQ_map _ ((allQueriesSatisfy_query_iff (spec := Hashes) (Sum.inl _) _).mpr ?_))
      fun d ↦ ?_
    · intro L hL x hx h
      have h' : digestInput P root e m (be N ((R0 + c₀) % 2 ^ (8 * N))) =
          digestInput P root L.1.val L.2.toList (be N x) := Sum.inl.inj h
      exact hL (digestInput_inj he L.1.val.isLt (by simp [hm])
        (Nat.mod_lt _ (by positivity)) hx h').1.symm
    · rw [pure_bind]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQ_map _ (allQ_randomizerTries r P root he hm R0 a (c₀ + 1))

/-- The path of a signature hashes no search input. -/
theorem allQ_pathWith {sk : SecretKey} (hP : sk.P.length = N) (c h : ℕ) (e : ℕ) :
    NoSearch (pathWith khH shH c h sk e) := by
  unfold pathWith
  dsimp only
  have hleaves := allQ_mapM (List.range' (max sk.first (e / 2 ^ c * 2 ^ c))
    (min sk.last (e / 2 ^ c * 2 ^ c + 2 ^ c - 1) + 1 - max sk.first (e / 2 ^ c * 2 ^ c))) fun idx _ ↦
    allQ_wotsPk hP sk.S idx
  refine allQ_bind_support hleaves.1 fun leaves hl ↦ allQueriesSatisfy_bind
    (allQ_merkle hP sk.S _ c leaves (hleaves.2 leaves hl)).1 fun lower ↦ ?_
  exact (allQ_mapM (R := fun _ ↦ True) (List.range h) fun z _ ↦ by
    split_ifs
    · exact ⟨allQueriesSatisfy_pure _ _, fun _ _ ↦ trivial⟩
    · exact ⟨allQueriesSatisfy_pure _ _, fun _ _ ↦ trivial⟩
    · exact ⟨(allQ_surrogate hP sk.S z _).1, fun _ _ ↦ trivial⟩).1

/-- **A signature at leaf index `e` hashes points of lines at `e` only.** -/
theorem allQ_signTries (r : LeafRange) (sk : SecretKey) (hP : sk.P.length = N) (hprf : sk.prf.length = 32)
    (hroot : sk.root.length = 0 ∨ sk.root.length = N) (e : ℕ) (m : Bytes) :
    AllQueriesSatisfy (signTries khH shH sk e m) (OffLines r sk.P sk.root e) := by
  have hoff : ∀ {α : Type} {Y : OracleComp Hashes α}, NoSearch Y →
      AllQueriesSatisfy Y (OffLines r sk.P sk.root e) :=
    fun hY ↦ hY.mono fun _ ht ↦ offLines_of_notSearch r hP hroot e ht
  unfold signTries signTriesWith
  split_ifs with h
  · exact allQueriesSatisfy_pure _ _
  · push Not at h
    obtain ⟨hm, -, -, he⟩ := h
    refine allQueriesSatisfy_bind (hoff (allQ_khH (not_isSearchInput_prfInput hP hprf e hm)))
      fun o ↦ allQueriesSatisfy_bind (allQ_randomizerTries r _ _ he hm _ _ _) fun res ↦ ?_
    rcases res with ⟨_ | ⟨R, x⟩, tries⟩
    · exact allQueriesSatisfy_pure _ _
    · refine hoff ?_
      have hs := allQ_wotsSecrets hP sk.S e
      refine allQ_bind_support hs.1 fun starts hst ↦ ?_
      have hvals := allQ_mapM (f := fun (p : Bytes × ℕ) ↦ chain khH sk.P e p.2 p.1 0 (x.getD p.2 0))
        starts.zipIdx fun p hp ↦
          allQ_chain hP e p.2 (hs.2 starts hst _ (List.fst_mem_of_mem_zipIdx hp)) _ _
      exact allQueriesSatisfy_bind hvals.1 fun _ ↦ allQueriesSatisfy_bind (allQ_pathWith hP _ _ e)
        fun _ ↦ allQueriesSatisfy_pure _ _

/-- A cache after a signature at leaf index `e` touches no other line than before. -/
theorem lineTouched_of_signTries {r : LeafRange} {sk : SecretKey} (hP : sk.P.length = N)
    (hprf : sk.prf.length = 32) (hroot : sk.root.length = 0 ∨ sk.root.length = N) {e : ℕ}
    {m : Bytes} {α : Type} {f : Option Bytes × ℕ → α} {c : Cache} {o : α × Cache}
    (ho : o ∈ support (roRun (f <$> signTries khH shH sk e m) c)) {L : Line r}
    (hL : (L.1.val : ℕ) ≠ e) (ht : LineTouched sk.P sk.root o.2 L) :
    LineTouched sk.P sk.root c L := by
  obtain ⟨x, hx, hne⟩ := ht
  refine ⟨x, hx, ?_⟩
  rcases cached_roRun (allQ_map f (allQ_signTries r sk hP hprf hroot e m)) c o ho _ hne with h | h
  · exact h
  · exact absurd rfl (h L hL x hx)

/-! ### The chance of a slow signature -/

/-- The chance that the signer of the line `L` under `sk` fails or makes more than `X` attempts,
from the cache `c`. -/
noncomputable def slowChance (X : ℕ) (sk : SecretKey) (c : Cache) {r : LeafRange} (L : Line r) :
    ℝ≥0∞ :=
  Pr{let o ← roRun (signTries khH shH sk L.1.val L.2.toList) c}[o.1.1 = none ∨ X < o.1.2]

/-- **The chance is a martingale**: running any computation first leaves its mean. -/
theorem tsum_slowChance {β : Type} (X : ℕ) (sk : SecretKey)
    (D : OracleComp (World HashOutput XofOutput) β) (c : Cache) {r : LeafRange} (L : Line r) :
    ∑' w, Pr{let y ← (simulateQ (RoSpec HashOutput XofOutput).romImpl D).run c}[y = w] *
      slowChance X sk w.2 L = slowChance X sk c L := by
  have hZ : ∀ c', slowChance X sk c' L = Pr{let o ← (simulateQ (RoSpec HashOutput XofOutput).romImpl
      (simulateQ (hashW xofPrefix) (signTries khH shH sk L.1.val L.2.toList))).run' c'}[
        o.1 = none ∨ X < o.2] := fun c' ↦ by
    rw [slowChance, roRun, StateT.run'_eq, prEvent_map]
  rw [hZ, ← (run'_bind_discard D _ c).prEvent_eq]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [prEvent_bind_eq_tsum_prEvent]
  refine tsum_congr fun w ↦ ?_
  rw [hZ, StateT.run'_eq]

/-- **A line without a cached point**: its signer fails or makes more than `X` attempts with
probability at most `rho ^ X`. -/
theorem slowChance_le_of_not_touched {r : LeafRange} {X : ℕ} (hX : X ≤ ATTEMPTS) {sk : SecretKey}
    (hP : sk.P.length = N) (hprf : sk.prf.length = 32)
    (hroot : sk.root.length = 0 ∨ sk.root.length = N)
    (hfirst : sk.first = r.first) (hlast : sk.last = r.last)
    {c : Cache} {L : Line r}
    (hL : ¬ LineTouched sk.P sk.root c L) : slowChance X sk c L ≤ rho ^ X := by
  refine signTriesWith_rom sk hP hprf hroot (by rw [hfirst]; exact L.1.property.1)
    (by rw [hlast]; exact L.1.property.2)
    L.1.val.isLt (by simp) (by norm_num [ATTEMPTS, N]) hX c fun R0 j ↦ ?_
  by_contra hne
  exact hL ⟨_, Nat.mod_lt _ (by positivity), hne⟩

/-! ### The potential -/

open Classical in
/-- The potential of a cache: the chances of the lines with a cached point, at leaf indices outside
`U`. -/
noncomputable def slowPotential (r : LeafRange) (X : ℕ) (sk : SecretKey) (U : List (ActiveIndex r))
    (c : Cache) : ℝ≥0∞ :=
  ∑' L : Line r, if LineTouched sk.P sk.root c L ∧ L.1 ∉ U then slowChance X sk c L else 0

theorem tsum_mul_le_of_support {β : Type} (oa : ProbComp β) {f g : β → ℝ≥0∞}
    (h : ∀ w ∈ support oa, f w ≤ g w) :
    ∑' w, Pr{let y ← oa}[y = w] * f w ≤ ∑' w, Pr{let y ← oa}[y = w] * g w := by
  refine tsum_le_tsum fun w ↦ ?_
  by_cases hw : w ∈ support oa
  · exact mul_le_mul' le_rfl (h w hw)
  · rw [prEvent_eq_zero_of_not_mem_support _ hw, zero_mul, zero_mul]

open Classical in
/-- The mean of the potential after a computation whose run touches, at leaf indices outside `U'`,
only lines touched before at leaf indices outside `U`, or lines of `New`. -/
theorem tsum_slowPotential_le {β : Type} (r : LeafRange) (X : ℕ) (sk : SecretKey)
    (D : OracleComp (World HashOutput XofOutput) β) (c : Cache) (U U' : List (ActiveIndex r))
    (New : Line r → Prop)
    (h : ∀ w ∈ support ((simulateQ (RoSpec HashOutput XofOutput).romImpl D).run c), ∀ L : Line r,
      LineTouched sk.P sk.root w.2 L ∧ L.1 ∉ U' →
        (LineTouched sk.P sk.root c L ∧ L.1 ∉ U) ∨ New L) :
    ∑' w, Pr{let y ← (simulateQ (RoSpec HashOutput XofOutput).romImpl D).run c}[y = w] *
        slowPotential r X sk U' w.2 ≤
      slowPotential r X sk U c + ∑' L, if New L then slowChance X sk c L else 0 := by
  set oa := (simulateQ (RoSpec HashOutput XofOutput).romImpl D).run c
  have hpt : ∀ w ∈ support oa, slowPotential r X sk U' w.2 ≤
      ∑' L, ((if LineTouched sk.P sk.root c L ∧ L.1 ∉ U then slowChance X sk w.2 L else 0) +
        if New L then slowChance X sk w.2 L else 0) := fun w hw ↦ by
    refine tsum_le_tsum fun L ↦ ?_
    by_cases h1 : LineTouched sk.P sk.root w.2 L ∧ L.1 ∉ U'
    · rw [ite_eq_left h1]
      rcases h w hw L h1 with h' | h' <;> simp [h']
    · rw [ite_eq_right h1]
      exact zero_le
  refine (tsum_mul_le_of_support oa hpt).trans (le_of_eq ?_)
  simp only [mul_add, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  simp only [tsum_add]
  unfold slowPotential
  congr 1 <;> refine tsum_congr fun L ↦ ?_ <;> split_ifs
  · exact tsum_slowChance X sk D c L
  · simp only [mul_zero, tsum_zero]
  · exact tsum_slowChance X sk D c L
  · simp only [mul_zero, tsum_zero]

/-- At most one line holds a given input, and the chance of an untouched line is at most
`rho ^ X`. -/
theorem tsum_new_le {r : LeafRange} {X : ℕ} (hX : X ≤ ATTEMPTS) {sk : SecretKey}
    (hP : sk.P.length = N) (hprf : sk.prf.length = 32)
    (hroot : sk.root.length = 0 ∨ sk.root.length = N)
    (hfirst : sk.first = r.first) (hlast : sk.last = r.last) (c : Cache)
    (s : Bytes ⊕ Bytes) [∀ L : Line r, Decidable (¬ LineTouched sk.P sk.root c L ∧
      ∃ x < 2 ^ (8 * N), s = .inl (linePoint sk.P sk.root L x))] :
    ∑' L : Line r, (if ¬ LineTouched sk.P sk.root c L ∧
        ∃ x < 2 ^ (8 * N), s = .inl (linePoint sk.P sk.root L x) then slowChance X sk c L else 0) ≤
      rho ^ X := by
  by_cases hex : ∃ L₀ : Line r, ¬ LineTouched sk.P sk.root c L₀ ∧
      ∃ x < 2 ^ (8 * N), s = .inl (linePoint sk.P sk.root L₀ x)
  · obtain ⟨L₀, hL₀, x₀, hx₀, hs⟩ := hex
    rw [tsum_eq_single L₀ fun L hL ↦ ?_]
    · rw [ite_eq_left ⟨hL₀, x₀, hx₀, hs⟩]
      exact slowChance_le_of_not_touched hX hP hprf hroot hfirst hlast hL₀
    · rw [ite_eq_right]
      rintro ⟨-, x, hx, hs'⟩
      rw [hs] at hs'
      exact hL (linePoint_inj hx hx₀ (Sum.inl.inj hs').symm).1
  · rw [tsum_eq_zero_iff.mpr fun L ↦ ite_eq_right fun h ↦ hex ⟨L, h⟩]
    exact zero_le

/-- The mean of the potential after a query of the adversary: it grows by at most `rho ^ X` at a
hash query and not at a coin. -/
theorem tsum_slowPotential_query_le {r : LeafRange} {X : ℕ} (hX : X ≤ ATTEMPTS) {sk : SecretKey}
    (hP : sk.P.length = N) (hprf : sk.prf.length = 32)
    (hroot : sk.root.length = 0 ∨ sk.root.length = N)
    (hfirst : sk.first = r.first) (hlast : sk.last = r.last) (U : List (ActiveIndex r))
    (t : (World HashOutput XofOutput).Domain) (c : Cache) :
    ∑' w, Pr{let y ← ((RoSpec HashOutput XofOutput).romImpl t).run c}[y = w] *
        slowPotential r X sk U w.2 ≤
      slowPotential r X sk U c + (advHashCalls (Sum.inl t : _ ⊕ Line r) : ℝ≥0∞) * rho ^ X := by
  classical
  have hrun : ((RoSpec HashOutput XofOutput).romImpl t).run c =
      (simulateQ (RoSpec HashOutput XofOutput).romImpl
        (liftM ((World HashOutput XofOutput).query t))).run c := by
    rw [simulateQ_spec_query]
  rw [hrun]
  rcases t with n | s
  · refine (tsum_slowPotential_le r X sk _ c U U (fun _ ↦ False) fun w hw L hL ↦ Or.inl ?_).trans ?_
    · rw [← hrun, roSim.run_apply_inl, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact hL
    · simp [advHashCalls]
  · refine (tsum_slowPotential_le r X sk _ c U U (fun L ↦ ¬ LineTouched sk.P sk.root c L ∧
      ∃ x < 2 ^ (8 * N), s = .inl (linePoint sk.P sk.root L x)) fun w hw L hL ↦ ?_).trans ?_
    · rw [← hrun, romImpl_inr_run] at hw
      have hs := roStep_support _ c hw
      by_cases hc : LineTouched sk.P sk.root c L
      · exact Or.inl ⟨hc, hL.2⟩
      · obtain ⟨x, hx, hne⟩ := hL.1
        refine Or.inr ⟨hc, x, hx, ?_⟩
        by_contra hrs
        exact hc ⟨x, hx, by rwa [hs.2.2 _ (Ne.symm hrs)] at hne⟩
    · simp only [advHashCalls, Nat.cast_one, one_mul]
      refine add_le_add le_rfl ?_
      convert tsum_new_le hX hP hprf hroot hfirst hlast c s

/-- The mean of the potential after a signing request at a leaf index, added to the requested ones:
it does not grow. -/
theorem tsum_slowPotential_sign_le {r : LeafRange} (X : ℕ) {sk : SecretKey} (hP : sk.P.length = N)
    (hprf : sk.prf.length = 32) (hroot : sk.root.length = 0 ∨ sk.root.length = N)
    (U : List (ActiveIndex r)) (req : Line r) (c : Cache) :
    ∑' w, Pr{let y ← roRun (Prod.fst <$> signTries khH shH sk req.1.val req.2.toList) c}[y = w] *
        slowPotential r X sk (U ++ [req.1]) w.2 ≤ slowPotential r X sk U c := by
  classical
  refine (tsum_slowPotential_le r X sk _ c U (U ++ [req.1]) (fun _ ↦ False) fun w hw L hL ↦
    Or.inl ?_).trans ?_
  · have hne : L.1 ≠ req.1 := fun h ↦ hL.2 (by simp [h])
    exact ⟨lineTouched_of_signTries hP hprf hroot hw (fun h ↦ hne (Subtype.ext (Fin.ext h))) hL.1,
      fun h ↦ hL.2 (List.mem_append_left _ h)⟩
  · simp

/-! ### The game -/

/-- The shape of a secret key from key generation for leaf range `r`: a seed and a randomizer's
secret of 32 bytes, a parameter of `N`, a root of none or `N`, and range `r.first..=r.last`. -/
def Shaped (r : LeafRange) (sk : SecretKey) : Prop :=
  sk.S.length = 32 ∧ sk.P.length = N ∧ sk.prf.length = 32 ∧
    (sk.root.length = 0 ∨ sk.root.length = N) ∧ sk.first = r.first ∧ sk.last = r.last

instance (r : LeafRange) : DecidablePred (Shaped r) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem fields_of_mem_support_keygenWith {first last h c : ℕ} {S : Bytes}
    {keys : Bytes × SecretKey} (hk : keys ∈ support (keygenWith khH shH first last h c S)) :
    keys.2.S = S ∧ keys.2.first = first ∧ keys.2.last = last := by
  unfold keygenWith at hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨_, -, hk⟩ := hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨_, -, hk⟩ := hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨_, -, hk⟩ := hk
  rw [support_pure, Set.mem_singleton_iff] at hk
  rw [hk]
  exact ⟨rfl, rfl, rfl⟩

/-- Key generation from a 32-byte seed gives a shaped secret key. -/
theorem shaped_of_mem_support_keygenWith {r : LeafRange} {h c : ℕ} {S : Bytes} (hS : S.length = 32)
    {keys : Bytes × SecretKey} (hk : keys ∈ support (keygenWith khH shH r.first r.last h c S)) :
    Shaped r keys.2 := by
  obtain ⟨hP, hprf, hroot⟩ := (allQ_keygenWith r.first r.last h c S).2 keys hk
  obtain ⟨hS', hf, hl⟩ := fields_of_mem_support_keygenWith hk
  exact ⟨hS' ▸ hS, hP, hprf, hroot, hf, hl⟩

/-- The flag of a failed signature or of one of more than `X` attempts. -/
def slowFlag (X : ℕ) (res : Option Bytes × ℕ) : Bool := decide (res.1 = none ∨ X < res.2)

theorem slowFlag_eq_true (X : ℕ) (res : Option Bytes × ℕ) :
    slowFlag X res = true ↔ (res.1 = none ∨ X < res.2) := by
  simp [slowFlag]

/-- A signing request is a line, answered by the signer; the public key is the secret key with the
public bytes, so that the adversary may know it; the forgery is a line, which "verifies" when its
signer fails or makes more than `X` attempts, and wins when no leaf index was requested twice, its
own included. The signer and the verifier run under a shaped secret key only (key generation's), so
that their costs are bounded under every key. -/
noncomputable def adaptiveScheme (r : LeafRange) (X : ℕ) :
    SchemeWithTwoHashes HashOutput XofOutput XofRead (Vector UInt8 32) (Bytes × SecretKey)
      SecretKey (Line r) (Option Bytes) (Line r) where
  sample := $ᵗ Vector UInt8 32
  keygen seed := (fun keys ↦ (keys, keys.2)) <$> keygen khH shH r.first r.last seed.toList
  sign sk req :=
    if Shaped r sk then Prod.fst <$> signTries khH shH sk req.1.val req.2.toList else pure none
  verify pk f :=
    if Shaped r pk.2 then slowFlag X <$> signTries khH shH pk.2 f.1.val f.2.toList else pure false
  win log f := decide (NoIndexReused (log ++ [⟨f, none⟩]))

theorem adaptiveScheme_sign (r : LeafRange) (X : ℕ) {sk : SecretKey} (h : Shaped r sk)
    (req : Line r) :
    (adaptiveScheme r X).sign sk req = Prod.fst <$> signTries khH shH sk req.1.val req.2.toList := by
  simp only [adaptiveScheme, ite_eq_left h]

theorem adaptiveScheme_verify (r : LeafRange) (X : ℕ) {pk : Bytes × SecretKey} (h : Shaped r pk.2)
    (f : Line r) :
    (adaptiveScheme r X).verify pk f = slowFlag X <$> signTries khH shH pk.2 f.1.val f.2.toList := by
  simp only [adaptiveScheme, ite_eq_left h]

/-- The transcript of the signing requests. -/
abbrev SignLog (r : LeafRange) := QueryLog (Line r →ₒ Option Bytes)

/-- The adversary with the random oracles and the logged signer. -/
noncomputable abbrev romPhase (r : LeafRange) (X : ℕ) (sk : SecretKey) {α : Type}
    (oa : OracleComp (World HashOutput XofOutput + (Line r →ₒ Option Bytes)) α) :
    OracleComp (World HashOutput XofOutput) (α × SignLog r) :=
  (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
      (WriterT (SignLog r) (OracleComp (World HashOutput XofOutput))) +
    signingOracle xofReadingOf.cut (adaptiveScheme r X) sk) oa).run

theorem romPhase_pure (r : LeafRange) (X : ℕ) (sk : SecretKey) {α : Type} (a : α) :
    romPhase r X sk (pure a) = pure (a, []) := by
  simp [romPhase]

theorem romPhase_query_bind_inl (r : LeafRange) (X : ℕ) (sk : SecretKey) {α : Type}
    (t : (World HashOutput XofOutput).Domain)
    (k : (World HashOutput XofOutput).Range t →
      OracleComp (World HashOutput XofOutput + (Line r →ₒ Option Bytes)) α) :
    romPhase r X sk
        (liftM ((World HashOutput XofOutput + (Line r →ₒ Option Bytes)).query (.inl t)) >>= k) =
      liftM ((World HashOutput XofOutput).query t) >>= fun u ↦ romPhase r X sk (k u) := by
  have h : (liftM ((World HashOutput XofOutput).query t) :
      WriterT (SignLog r) (OracleComp (World HashOutput XofOutput)) _).run =
      (fun u ↦ (u, [])) <$> (liftM ((World HashOutput XofOutput).query t) :
        OracleComp (World HashOutput XofOutput) _) := rfl
  simp [romPhase, h]

theorem romPhase_query_bind_inr (r : LeafRange) (X : ℕ) (sk : SecretKey) {α : Type} (req : Line r)
    (k : Option Bytes → OracleComp (World HashOutput XofOutput + (Line r →ₒ Option Bytes)) α) :
    romPhase r X sk
        (liftM ((World HashOutput XofOutput + (Line r →ₒ Option Bytes)).query (.inr req)) >>= k) =
      simulateQ (hashW xofReadingOf.cut) ((adaptiveScheme r X).sign sk req) >>= fun u ↦
        (fun z ↦ (z.1, (⟨req, u⟩ : (_ : Line r) × Option Bytes) :: z.2)) <$> romPhase r X sk (k u) := by
  simp [romPhase, signingOracle]

/-- After the adversary: the signer of its line, and whether it wins. -/
noncomputable abbrev romTail (r : LeafRange) (X : ℕ) (pk : Bytes × SecretKey)
    (z : Line r × SignLog r) :
    OracleComp (World HashOutput XofOutput) Bool :=
  simulateQ (hashW xofReadingOf.cut) ((adaptiveScheme r X).verify pk z.1) >>= fun v ↦
    pure ((adaptiveScheme r X).win z.2 z.1 && v)

/-- The adversary's line wins only at a leaf index not requested, and then when its signer is
slow. -/
theorem prEvent_romTail_le (r : LeafRange) (X : ℕ) {pk : Bytes × SecretKey} (hsh : Shaped r pk.2)
    (f : Line r) (log : SignLog r) (c : Cache) :
    Pr{let b ← (simulateQ (RoSpec HashOutput XofOutput).romImpl (romTail r X pk (f, log))).run' c}[
      b = true] ≤ if f.1 ∉ log.map (fun e ↦ e.1.1) then slowChance X pk.2 c f else 0 := by
  have h : (simulateQ (RoSpec HashOutput XofOutput).romImpl (romTail r X pk (f, log))).run' c =
      (fun o ↦ (adaptiveScheme r X).win log f && slowFlag X o.1) <$>
        roRun (signTries khH shH pk.2 f.1.val f.2.toList) c := by
    simp only [romTail, adaptiveScheme_verify r X hsh, simulateQ_map, bind_map_left, simulateQ_bind,
      simulateQ_pure, roRun, StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
    exact bind_pure_comp _ _
  rw [h, prEvent_map]
  by_cases hf : f.1 ∈ log.map (fun e ↦ e.1.1)
  · rw [ite_eq_right (not_not_intro hf)]
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun o _ ho ↦ ?_)
    rw [Bool.and_eq_true] at ho
    have hw := of_decide_eq_true ho.1
    simp only [NoIndexReused, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      at hw
    exact hw.2.2 _ hf _ (List.mem_singleton_self _) rfl
  · rw [ite_eq_left hf, slowChance]
    refine prEvent_mono_of_support _ _ _ fun o _ ho ↦ ?_
    rw [Bool.and_eq_true, slowFlag_eq_true] at ho
    exact ho.2

/-- A mean of a constant plus a function is the constant plus the mean. -/
theorem tsum_mul_const_add {β : Type} (oa : ProbComp β) (a : ℝ≥0∞) (f : β → ℝ≥0∞) :
    ∑' w, Pr{let y ← oa}[y = w] * (a + f w) = a + ∑' w, Pr{let y ← oa}[y = w] * f w := by
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **The adversary's line, by induction on the adversary**: from a cache and a transcript, an
adversary of at most `q` hash queries picks a slow line at an unused leaf index with probability at
most `q · rho ^ X + rho ^ X` plus the potential. -/
theorem prEvent_romPhase_le {r : LeafRange} {X : ℕ} (hX : X ≤ ATTEMPTS) (pk : Bytes × SecretKey)
    (hsh : Shaped r pk.2)
    (oa : OracleComp (World HashOutput XofOutput + (Line r →ₒ Option Bytes)) (Line r)) :
    ∀ (q : ℕ) (c : Cache) (log : SignLog r), QueryCostAtMost oa advHashCalls q →
      Pr{let b ← (simulateQ (RoSpec HashOutput XofOutput).romImpl
          (romPhase r X pk.2 oa >>= fun z ↦ romTail r X pk (z.1, log ++ z.2))).run' c}[b = true] ≤
        q * rho ^ X + rho ^ X + slowPotential r X pk.2 (log.map fun e ↦ e.1.1) c := by
  classical
  obtain ⟨-, hP, hprf, hroot, hfirst, hlast⟩ := id hsh
  induction oa using OracleComp.inductionOn with
  | pure f =>
    intro q c log _
    rw [romPhase_pure, pure_bind, List.append_nil]
    refine (prEvent_romTail_le r X hsh f log c).trans ?_
    by_cases hf : f.1 ∈ log.map fun e ↦ e.1.1
    · rw [ite_eq_right (not_not_intro hf)]
      exact zero_le
    · rw [ite_eq_left hf]
      by_cases ht : LineTouched pk.2.P pk.2.root c f
      · refine le_add_left (le_of_eq_of_le ?_ (le_tsum _ f))
        rw [ite_eq_left ⟨ht, hf⟩]
      · exact (slowChance_le_of_not_touched hX hP hprf hroot hfirst hlast ht).trans
          (le_add_right (le_add_left le_rfl))
  | query_bind t k ih =>
    intro q c log hq
    rw [isWeightBound_query_bind_iff] at hq
    set Ψ := slowPotential r X pk.2
    rcases t with t | req
    · set n := advHashCalls (Sum.inl t : _ ⊕ Line r)
      rw [romPhase_query_bind_inl, bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
        simulateQ_spec_query, map_bind, prEvent_bind_eq_tsum]
      set T := ((RoSpec HashOutput XofOutput).romImpl t).run c
      refine (tsum_le_tsum (g := fun w ↦ Pr{let y ← T}[y = w] *
          (((q - n : ℕ) * rho ^ X + rho ^ X) + Ψ (log.map fun e ↦ e.1.1) w.2))
        fun w ↦ mul_le_mul' le_rfl (ih w.1 _ w.2 log (hq.2 w.1))).trans ?_
      rw [tsum_mul_const_add]
      refine (add_le_add le_rfl
        (tsum_slowPotential_query_le hX hP hprf hroot hfirst hlast _ t c)).trans (le_of_eq ?_)
      rw [show (q : ℝ≥0∞) = ((q - n : ℕ) : ℝ≥0∞) + (n : ℝ≥0∞) by
        rw [← Nat.cast_add, Nat.sub_add_cancel hq.1]]
      ring
    · rw [romPhase_query_bind_inr, adaptiveScheme_sign r X hsh, bind_assoc]
      simp only [bind_map_left]
      rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, prEvent_bind_eq_tsum]
      set S := roRun (Prod.fst <$> signTries khH shH pk.2 req.1.val req.2.toList) c
      refine (tsum_le_tsum (g := fun w ↦ Pr{let y ← S}[y = w] * ((q * rho ^ X + rho ^ X) +
            Ψ ((log.map fun e ↦ e.1.1) ++ [req.1]) w.2)) fun w ↦ mul_le_mul' le_rfl ?_).trans ?_
      · have := ih w.1 q w.2 (log ++ [⟨req, w.1⟩]) (hq.2 w.1)
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] at this
        exact this
      · rw [tsum_mul_const_add]
        exact add_le_add le_rfl (tsum_slowPotential_sign_le X hP hprf hroot _ req c)

/-- The random-oracle game, its steps named. -/
theorem romGame_eq {R₁ R₂ K Seed PK SK Req Resp F : Type} (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) :
    romGame cut S main =
      liftM S.sample >>= fun seed ↦ simulateQ (hashW cut) (S.keygen seed) >>= fun keys ↦
        (simulateQ (QueryImpl.ofLift (World R₁ R₂)
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) +
          signingOracle cut S keys.2) (main keys.1)).run >>= fun z ↦
            simulateQ (hashW cut) (S.verify keys.1 z.1) >>= fun v ↦ pure (S.win z.2 z.1 && v) :=
  rfl

theorem run_hashW_cut {α : Type} (Y : OracleComp Hashes α) (c : Cache) :
    (simulateQ (RoSpec HashOutput XofOutput).romImpl
      (simulateQ (hashW xofReadingOf.cut) Y)).run c = roRun Y c := rfl

theorem adaptiveScheme_keygen (r : LeafRange) (X : ℕ) (seed : Vector UInt8 32) :
    (adaptiveScheme r X).keygen seed =
      (fun keys ↦ (keys, keys.2)) <$> keygen khH shH r.first r.last seed.toList := by
  simp only [adaptiveScheme]

set_option exponentiation.threshold 20000 in
/-- From key generation on: after it the potential is zero, so the adversary's line is slow at an
unused leaf index with probability at most `(q + 1) · rho ^ X`. -/
theorem prEvent_keygen_le {r : LeafRange} {X : ℕ} (hX : X ≤ ATTEMPTS) (q : ℕ)
    (main : Bytes × SecretKey →
      OracleComp (World HashOutput XofOutput + (Line r →ₒ Option Bytes)) (Line r))
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q) (S : Bytes) (hS : S.length = 32)
    (c₀ : Cache) (hc₀ : KeysIn c₀) :
    Pr{let b ← (roRun ((fun keys : Bytes × SecretKey ↦ (keys, keys.2)) <$>
        keygen khH shH r.first r.last S) c₀ >>=
      fun a ↦ (fun x ↦ x.1) <$> (simulateQ (RoSpec HashOutput XofOutput).romImpl do
        let z ← (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
            (WriterT (SignLog r) (OracleComp (World HashOutput XofOutput))) +
          signingOracle xofReadingOf.cut (adaptiveScheme r X) a.1.2) (main a.1.1)).run
        let v ← simulateQ (hashW xofReadingOf.cut) ((adaptiveScheme r X).verify a.1.1 z.1)
        pure ((adaptiveScheme r X).win z.2 z.1 && v)).run a.2)}[b = true] ≤
      ((q : ℝ≥0∞) + 1) * rho ^ X := by
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a ha ↦ ?_
  rw [roRun_map, support_map] at ha
  obtain ⟨o, ho, rfl⟩ := ha
  have hkg : NoSearch (keygen khH shH r.first r.last S) ∧
      ∀ keys ∈ support (keygen khH shH r.first r.last S),
        keys.2.P.length = N ∧ keys.2.prf.length = 32 ∧
          (keys.2.root.length = 0 ∨ keys.2.root.length = N) :=
    allQ_keygenWith r.first r.last H CACHED S
  have hsh : Shaped r o.1.2 := shaped_of_mem_support_keygenWith (h := H) (c := CACHED) hS
    (mem_support_of_roRun ho)
  obtain ⟨-, hP, -, hroot, -, -⟩ := id hsh
  have hk : KeysIn o.2 := keysIn_roRun hkg.1 _ hc₀ o ho
  have h0 : slowPotential r X o.1.2 (([] : SignLog r).map fun e ↦ e.1.1) o.2 = 0 := by
    refine tsum_eq_zero_iff.mpr fun L ↦ ite_eq_right fun h ↦ ?_
    obtain ⟨x, -, hne⟩ := h.1
    exact hk _ hne (isSearchInput_linePoint hP hroot L x)
  have h := prEvent_romPhase_le hX o.1 hsh (main o.1) q o.2 [] (hq o.1)
  simp only [h0, add_zero, List.nil_append] at h
  rw [← StateT.run'_eq]
  exact h.trans (le_of_eq (by ring))

set_option exponentiation.threshold 20000 in
/-- **The adversary's line with the random oracles**: an adversary that itself makes at most `q`
hash queries picks a line at a leaf index it never requested whose signer fails or makes more than
`X` attempts with probability at most `(q + 1) · rho ^ X`, however many signatures it requests. -/
theorem romBoundAdv_adaptive (r : LeafRange) {X : ℕ} (hX : X ≤ ATTEMPTS) (n : ℕ) :
    RomBoundAdv xofReadingOf.cut (adaptiveScheme r X) (fun q ↦ ((q : ℝ≥0∞) + 1) * rho ^ X) n := by
  intro q main hq _
  rw [prob_romExperiment, romGame_eq, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun seed ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, run_hashW_cut, adaptiveScheme_keygen, map_bind]
  exact prEvent_keygen_le hX q main hq _ (by simp) _ fun x hx ↦ by simp at hx

end leanXMSS.Spec.Gen
