module

public import Proof.MultiUser.Reduction.DigestScan

@[expose] public section

/-!
# Bounding `DigestColl` under the lazy simulator

Adds a read-only ghost observer `DigestGhost N` to `lazyImpl qH pk` and `lazyWorld qH` via
`QueryImpl.extendState` (so the distribution of `(g, z)` is unchanged by
`OracleComp.extendState_run_proj_eq`).

Under `GInv pk`:
* Every `DigestColl` implies `preBad = true ∨ freshBad = true ∨ postBad = true`.
* `preBad` (a first signing query selects a cached partnered input) is bounded by
  `(1 / 2^160) * E_adv[openStep]` using the multi-user lifting of `Security.Ghost`'s three
  potentials `f1, f2, f3` for `qH < 2^159`.
* `freshBad` (a first signing query selects a fresh input whose digest collides with an
  already-cached valid digest at that `(u, e)`) is bounded by `(1 / 2^160) * E_adv[openStep]`
  using the potential `1{freshBad} + openV / |ValidDigests|`.
* `postBad` (a post-signing fresh digest query collides with a signed leaf's chosen digest) is
  bounded by `(1 / 2^160) * (E_adv[signedStep] + E_ver[signedStep])`.

Since `openStep + signedStep ≤ digestStep qH`, combining gives
`Pr[DigestColl] ≤ (2 / 2^160) * playExpectedCost qH A pk (digestStep qH) z0`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation
  leanXMSS.MultiUser leanXMSS.MultiUser.Sim leanXMSS.MultiUser.Hidden
  leanXMSS.MultiUser.Cover leanXMSS.Security.Partner leanXMSS.Security.Ghost
  RandomOracleModel

open leanXMSS.Security (keccakTag expectedFinal expectedSimulatedCost
  expectedFinal_le expectedFinal_ge expectedSimulatedCost_query_bind
  expectedSimulatedCost_add expectedSimulatedCost_mono expectedSimulatedCost_const_mul)
open leanXMSS.Transfer.LoopWalk (reach)

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash
  cachedValidDigests

variable {N : ℕ}

local notation "N₂" => ((2 ^ Security.digestBits : ℕ) : ℝ≥0∞)

/-! ## Generic `extendState` helper for `expectedSimulatedCost` -/

theorem expectedSimulatedCost_extendState {ι : Type} {spec : OracleSpec ι} {α σ Q : Type}
    (so : QueryImpl spec (StateT σ ProbComp))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (cost : spec.Domain → σ → ℝ≥0∞) (oa : OracleComp spec α) (s : σ) (q : Q) :
    expectedSimulatedCost (so.extendState aux) (fun t p => cost t p.1) oa (s, q) =
      expectedSimulatedCost so cost oa s := by
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [expectedSimulatedCost_query_bind, QueryImpl.extendState_apply]
    have hmap : (do let (u, s') ← (so t).run s; pure (u, (s', aux t s u s' q))) =
        (fun r : spec.Range t × σ => (r.1, (r.2, aux t s r.1 r.2 q))) <$> (so t).run s := by
      simp [map_eq_bind_pure_comp]
    rw [hmap, OracleComp.tsum_prEvent_map_mul]
    congr 1
    exact tsum_congr fun r => congrArg _ (ih r.1 r.2 _)

/-! ## Ghost observer state and handlers -/

/-- Ghost observer state tracking frozen pre-signing caches, chosen digests, and the three bad
events `preBad`, `freshBad`, `postBad`. -/
structure DigestGhost (N : ℕ) where
  frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)
  chosen : Fin N → LeafIndex → Option (Message × Randomizer × Security.Digest)
  preBad : Bool
  freshBad : Bool
  postBad : Bool

def DigestGhost.init : DigestGhost N where
  frozen := fun _ _ => none
  chosen := fun _ _ => none
  preBad := false
  freshBad := false
  postBad := false

/-- Cache read for `(u, e)`: frozen snapshot once `(u, e)` has been signed, else the live cache. -/
def frozenCache (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec))
    (u : Fin N) (e : LeafIndex) : QueryCache Security.HashSpec :=
  (frozen u e).getD (toHashCache log)

theorem frozenCache_none (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec))
    {u : Fin N} {e : LeafIndex} (h : frozen u e = none) :
    frozenCache log frozen u e = toHashCache log := by
  simp [frozenCache, h]

theorem frozenCache_some (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec))
    {u : Fin N} {e : LeafIndex} {C : QueryCache Security.HashSpec} (h : frozen u e = some C) :
    frozenCache log frozen u e = C := by
  simp [frozenCache, h]

open Classical in
/-- Ghost state update on a world query. Only a budgeted fresh digest query at a signed `(u, e)`
can flip `postBad`. -/
noncomputable def ghostWorldUpdate (qH : ℕ) (pk : Fin N → PublicKey) :
    (w : UWorld.Domain) → GameState N × SimState N → UWorld.Range w →
      GameState N × SimState N → DigestGhost N → DigestGhost N
  | .inl _, _, _, _, gs => gs
  | .inr x, s_old, out, _, gs =>
    if s_old.1.hashes < qH ∧ s_old.2.1.log x = none then
      match decodeKey pk x with
      | some (u, e, _, _) =>
        match gs.chosen u e with
        | some (_, _, d) =>
          if toSecDigest (truncateHash out.1) = d then { gs with postBad := true } else gs
        | none => gs
      | none => gs
    else gs

open Classical in
/-- Ghost state update on a signing query `(u, req)`. On the first signing query at `(u, req.leafIndex)`,
freezes the pre-signing cache, records the chosen digest (if any), and updates `preBad`/`freshBad`. -/
noncomputable def ghostSignUpdate (pk : Fin N → PublicKey)
    (request : SignSpec N |>.Domain) (s_old : GameState N × SimState N)
    (ans : Option Signature) (s_new : GameState N × SimState N) (gs : DigestGhost N) : DigestGhost N :=
  let u := request.1
  let e := request.2.leafIndex
  let m := request.2.message
  match gs.frozen u e with
  | some _ => gs
  | none =>
    let C_init := toHashCache s_old.2.1.log
    let frozen' : Fin N → LeafIndex → Option (QueryCache Security.HashSpec) :=
      fun u' e' => if u' = u ∧ e' = e then some C_init else gs.frozen u' e'
    match ans with
    | none => { gs with frozen := frozen' }
    | some sig =>
      let x_sel : D := .inl (digestInput sig.randomizer (pk u).parameter (pk u).root m e)
      let d_sel : Security.Digest :=
        ((s_new.2.1.log x_sel).map fun o => toSecDigest (truncateHash o.1)).getD 0
      let chosen' : Fin N → LeafIndex → Option (Message × Randomizer × Security.Digest) :=
        fun u' e' => if u' = u ∧ e' = e then some (m, sig.randomizer, d_sel) else gs.chosen u' e'
      let isPre : Bool := decide (IsPartnered C_init (toSecParam (pk u).parameter)
        (toSecDigest (pk u).root) (toSecLeaf e) (toSecMsg m, toSecRand sig.randomizer))
      let isFresh : Bool := decide (s_old.2.1.log x_sel = none ∧
        d_sel ∈ cachedValidDigests C_init (pk u).parameter (pk u).root e)
      { frozen := frozen'
        chosen := chosen'
        preBad := gs.preBad || isPre
        freshBad := gs.freshBad || isFresh
        postBad := gs.postBad }

open Classical in
/-- Combined ghost update for `lazyImpl qH pk`. -/
noncomputable def ghostImplUpdate (qH : ℕ) (pk : Fin N → PublicKey) :
    (t : (UWorld + SignSpec N).Domain) → GameState N × SimState N →
      (UWorld + SignSpec N).Range t → GameState N × SimState N → DigestGhost N → DigestGhost N
  | .inl w => ghostWorldUpdate qH pk w
  | .inr req => ghostSignUpdate pk req

/-- Ghost-observed verification-phase handler. -/
noncomputable def ghostWorld (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl UWorld (StateT ((GameState N × SimState N) × DigestGhost N) ProbComp) :=
  (lazyWorld qH).extendState (ghostWorldUpdate qH pk)

/-- Ghost-observed adversary-phase handler. -/
noncomputable def ghostImpl (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (UWorld + SignSpec N) (StateT ((GameState N × SimState N) × DigestGhost N) ProbComp) :=
  (lazyImpl qH pk).extendState (ghostImplUpdate qH pk)

/-- Two-phase ghost-observed run of `play qH A pk`. -/
noncomputable def ghostPlay (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z0 : SimState N) :
    ProbComp (Outcome N × SimState N × DigestGhost N) := do
  let r1 ← (simulateQ (ghostImpl qH pk) (A pk)).run (({}, z0), DigestGhost.init)
  let r2 ← (simulateQ (ghostWorld qH pk)
    (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2
  pure (((r1.1, r2.1), r2.2.1.1), r2.2.1.2, r2.2.2)

theorem expectedValue_play_eq_ghostPlay (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey)
    (z0 : SimState N) (f : Outcome N × SimState N → ℝ≥0∞) :
    expectedValue ((simulateQ (gameLazy (N := N)) (play qH A pk)).run z0) f =
      expectedValue (ghostPlay qH A pk z0) (fun r => f (r.1, r.2.1)) := by
  rw [expectedValue_play_gameLazy]
  unfold ghostPlay
  rw [expectedValue_bind]
  have h1 : Prod.map id Prod.fst <$>
      (simulateQ (ghostImpl qH pk) (A pk)).run (({}, z0), DigestGhost.init) =
      (simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0) :=
    OracleComp.extendState_run_proj_eq (lazyImpl qH pk) (ghostImplUpdate qH pk) (A pk)
      ({}, z0) DigestGhost.init
  rw [← h1, expectedValue_map]
  refine expectedValue_congr_of_support fun r1 _ => ?_
  dsimp only [Prod.map, id]
  have h2 : Prod.map id Prod.fst <$>
      (simulateQ (ghostWorld qH pk) (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2 =
      (simulateQ (lazyWorld qH) (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2.1 :=
    OracleComp.extendState_run_proj_eq (lazyWorld qH) (ghostWorldUpdate qH pk)
      (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2.1 r1.2.2
  rw [← h2, expectedValue_map, expectedValue_bind]
  refine expectedValue_congr_of_support fun r2 _ => ?_
  rw [expectedValue_pure]
  rfl

/-! ## Multi-user potentials and per-query costs -/

open Classical in
noncomputable def muN (pk : Fin N → PublicKey) (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)) : ℕ :=
  ∑ u : Fin N, ∑ e : LeafIndex,
    C (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
      (toSecLeaf e)

open Classical in
noncomputable def muV (pk : Fin N → PublicKey) (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)) : ℕ :=
  ∑ u : Fin N, ∑ e : LeafIndex,
    V (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
      (toSecLeaf e)

open Classical in
noncomputable def muHV (pk : Fin N → PublicKey) (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)) : ℝ≥0∞ :=
  ∑ u : Fin N, ∑ e : LeafIndex,
    (V (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) : ℝ≥0∞) *
      H (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e)

open Classical in
noncomputable def muOpenΦ (pk : Fin N → PublicKey) (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)) : ℝ≥0∞ :=
  ∑ u : Fin N, ∑ e : LeafIndex,
    if frozen u e = none then
      Φ (toHashCache log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e)
    else 0

open Classical in
noncomputable def muOpenV (pk : Fin N → PublicKey) (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec)) : ℕ :=
  ∑ u : Fin N, ∑ e : LeafIndex,
    if frozen u e = none then
      V (toHashCache log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e)
    else 0

open Classical in
/-- Partner step cost `V * W + H` for a budgeted fresh digest query at an open `(u, e)`. -/
noncomputable def muACost (qH : ℕ) (pk : Fin N → PublicKey) :
    UWorld.Domain → (GameState N × SimState N) × DigestGhost N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr x, ((g, z), gs) =>
    if g.hashes < qH ∧ z.1.log x = none then
      match decodeKey pk x with
      | some (u, e, m, r) =>
        if gs.frozen u e = none then
          (V (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
              (toSecLeaf e) : ℝ≥0∞) *
            W (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
              (toSecLeaf e) (toSecMsg m, toSecRand r) +
          H (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
            (toSecLeaf e)
        else 0
      | none => 0
    else 0

open Classical in
/-- Indicator of a budgeted fresh digest query at an open `(u, e)`. -/
noncomputable def openCost (qH : ℕ) (pk : Fin N → PublicKey) :
    UWorld.Domain → (GameState N × SimState N) × DigestGhost N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr x, ((g, z), gs) =>
    if g.hashes < qH ∧ z.1.log x = none then
      match decodeKey pk x with
      | some (u, e, _, _) => if gs.frozen u e = none then 1 else 0
      | none => 0
    else 0

open Classical in
/-- Indicator of a budgeted fresh digest query at a signed `(u, e)`. -/
noncomputable def signedCost (qH : ℕ) (pk : Fin N → PublicKey) :
    UWorld.Domain → (GameState N × SimState N) × DigestGhost N → ℝ≥0∞
  | .inl _, _ => 0
  | .inr x, ((g, z), gs) =>
    if g.hashes < qH ∧ z.1.log x = none then
      match decodeKey pk x with
      | some (u, e, _, _) => if gs.frozen u e = none then 0 else 1
      | none => 0
    else 0

theorem openCost_add_signedCost_le (qH : ℕ) (pk : Fin N → PublicKey)
    (w : UWorld.Domain) (s : (GameState N × SimState N) × DigestGhost N) :
    openCost qH pk w s + signedCost qH pk w s ≤ digestStep qH w s.1 := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases w with n | x
  · simp [openCost, signedCost, digestStep]
  · simp only [openCost, signedCost, digestStep]
    by_cases hc : g.hashes < qH ∧ z.1.log x = none
    · rw [ite_eq_left hc, ite_eq_left hc]
      cases hdec : decodeKey pk x with
      | none => simp
      | some p =>
        obtain ⟨u, e, m, r⟩ := p
        have hx := decodeKey_eq_some hdec
        have hdig : IsAnyDigestInput x := ⟨r, (pk u).parameter, (pk u).root, m, e, hx⟩
        rw [ite_eq_left ⟨hc.1, hdig⟩]
        by_cases hfr : gs.frozen u e = none <;> simp [hfr]
    · rw [ite_eq_right hc, ite_eq_right hc, add_zero]
      exact zero_le

theorem signedCost_le (qH : ℕ) (pk : Fin N → PublicKey)
    (w : UWorld.Domain) (s : (GameState N × SimState N) × DigestGhost N) :
    signedCost qH pk w s ≤ digestStep qH w s.1 :=
  le_trans le_add_self (openCost_add_signedCost_le qH pk w s)

/-! ## Ghost invariant `GInv` and collision implication -/

/-- Ghost invariant maintained across both phases of `ghostPlay qH A pk z0`. -/
structure GInv (qH : ℕ) (pk : Fin N → PublicKey)
    (s : (GameState N × SimState N) × DigestGhost N) : Prop where
  linv : LInv pk s.1
  hashes_le : s.1.1.hashes ≤ qH
  nCount_le : muN pk s.1.2.1.log s.2.frozen ≤ s.1.1.hashes
  frozen_none_iff : ∀ u e, s.2.frozen u e = none ↔
    ∀ req optSig, ((u, req), optSig) ∈ s.1.1.signed → req.leafIndex ≠ e
  chosen_none_of_frozen_none : ∀ u e, s.2.frozen u e = none → s.2.chosen u e = none
  signed_record : ∀ u req sig, u ∉ s.1.1.reused → ((u, req), some sig) ∈ s.1.1.signed →
    ∃ d y_sig,
      s.2.chosen u req.leafIndex = some (req.message, sig.randomizer, d) ∧
      s.1.2.1.log (.inl (digestInput sig.randomizer (pk u).parameter (pk u).root
        req.message req.leafIndex)) = some y_sig ∧
      toSecDigest (truncateHash y_sig.1) = d ∧
      Security.TargetSum.ValidDigest d ∧
      ∀ m r y₁, (m, r) ≠ (req.message, sig.randomizer) →
        s.1.2.1.log (.inl (digestInput r (pk u).parameter (pk u).root m req.leafIndex)) = some y₁ →
        toSecDigest (truncateHash y₁.1) = d →
        s.2.preBad = true ∨ s.2.freshBad = true ∨ s.2.postBad = true

theorem GInv.digestColl_imp {qH : ℕ} {pk : Fin N → PublicKey}
    {s : (GameState N × SimState N) × DigestGhost N} (h : GInv qH pk s)
    (hcoll : DigestColl pk s.1.2.1 s.1.1) :
    s.2.preBad = true ∨ s.2.freshBad = true ∨ s.2.postBad = true := by
  obtain ⟨u, ⟨req, sig⟩, hnu, hmem, m, r, y₁, y₂, hne, hy₁, hy₂, hdig⟩ := hcoll
  have hmem' : ((u, req), some sig) ∈ s.1.1.signed := by
    unfold sigsOf at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨⟨u', rq⟩, opt⟩, hsm, heq⟩ := hmem
    dsimp only at heq
    by_cases hu : u' = u
    · subst hu
      rw [ite_eq_left rfl] at heq
      cases opt with
      | none => simp at heq
      | some sg =>
        simp only [Option.map_some, Option.some.injEq] at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hsm
    · rw [ite_eq_right hu] at heq; cases heq
  obtain ⟨d, y_sig, _, hy_sig, rfl, _, hbad⟩ := h.signed_record u req sig hnu hmem'
  rw [hy₂] at hy_sig
  obtain rfl := Option.some.inj hy_sig
  exact hbad m r y₁ hne hy₁ (congrArg toSecDigest hdig)

theorem C_empty (P : Security.PublicParameter) (root : Security.Digest) (e : Security.LeafIndex) :
    C (∅ : QueryCache Security.HashSpec) P root e = 0 := by
  unfold C; simp

theorem V_empty (P : Security.PublicParameter) (root : Security.Digest) (e : Security.LeafIndex) :
    V (∅ : QueryCache Security.HashSpec) P root e = 0 := by
  unfold V IsHit; simp

theorem Φ_empty (P : Security.PublicParameter) (root : Security.Digest) (e : Security.LeafIndex) :
    Φ (∅ : QueryCache Security.HashSpec) P root e = 0 := by
  unfold Φ IsPartnered; simp

theorem ginv_init (qH : ℕ) {pk : Fin N → PublicKey} {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hlog0 : z0.1.log = fun _ => none) :
    GInv qH pk (({}, z0), DigestGhost.init) where
  linv := h0
  hashes_le := Nat.zero_le qH
  nCount_le := by
    have hzero : muN pk z0.1.log (DigestGhost.init (N := N)).frozen = 0 := by
      unfold muN
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun e _ => ?_
      rw [frozenCache_none _ _ rfl, hlog0, toHashCache_empty]
      exact C_empty _ _ _
    rw [hzero]
  frozen_none_iff := fun _ _ => ⟨fun _ _ _ h => by simp at h, fun _ => rfl⟩
  chosen_none_of_frozen_none := fun _ _ _ => rfl
  signed_record := fun _ _ _ _ h => by simp at h

/-! ## Helper lemmas on how potentials change under `Function.update` and `otsScan` -/

theorem mu_update_non_digest {pk : Fin N → PublicKey} (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec))
    {x : D} (hx : decodeKey pk x = none) (y : Rng) :
    (∀ u e,
      C (frozenCache (Function.update log x (some y)) frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      C (frozenCache log frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
      V (frozenCache (Function.update log x (some y)) frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      V (frozenCache log frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
      H (frozenCache (Function.update log x (some y)) frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      H (frozenCache log frozen u e)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
      Φ (toHashCache (Function.update log x (some y)))
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      Φ (toHashCache log)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
      V (toHashCache (Function.update log x (some y)))
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      V (toHashCache log)
        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e)) := by
  intro u e
  rcases x with raw | raw
  · have hupd := toHashCache_update_keccak log raw y
    have hnot : ∀ p : Position, keccakTag ++ raw ≠
        input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p :=
      decodeKey_eq_none_not_partnerInput hx u e
    obtain ⟨hΦ, hH, hC, hV⟩ := potentials_cacheQuery_of_not_input hnot (toSecOut y)
    rw [hupd]
    cases hf : frozen u e with
    | none =>
      rw [frozenCache_none _ _ hf, frozenCache_none _ _ hf, hupd]
      exact ⟨hC, hV, hH, hΦ, hV⟩
    | some C0 =>
      rw [frozenCache_some _ _ hf, frozenCache_some _ _ hf]
      exact ⟨rfl, rfl, rfl, hΦ, hV⟩
  · have hupd := toHashCache_update_inr log raw y
    rw [hupd]
    cases hf : frozen u e with
    | none =>
      rw [frozenCache_none _ _ hf, frozenCache_none _ _ hf, hupd]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some C0 =>
      rw [frozenCache_some _ _ hf, frozenCache_some _ _ hf]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mu_update_other_ue {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (log : D → Option Rng)
    (frozen : Fin N → LeafIndex → Option (QueryCache Security.HashSpec))
    {u₀ : Fin N} {e₀ : LeafIndex} {m₀ : Message} {r₀ : Randomizer}
    {u : Fin N} {e : LeafIndex} (hne : (u, e) ≠ (u₀, e₀)) (y : Rng) :
    let log' := Function.update log (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀))
      (some y)
    C (frozenCache log' frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) =
      C (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) ∧
    V (frozenCache log' frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) =
      V (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) ∧
    H (frozenCache log' frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) =
      H (frozenCache log frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) ∧
    Φ (toHashCache log') (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      Φ (toHashCache log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
    V (toHashCache log') (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
      V (toHashCache log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) := by
  dsimp only
  have hupd := toHashCache_update_partnerInput log (pk u₀).parameter (pk u₀).root e₀ m₀ r₀ y
  have hnot : ∀ p : Position,
      input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
        (toSecMsg m₀, toSecRand r₀) ≠
      input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p :=
    decodeKey_other_ue_not_partnerInput hinj hne
  obtain ⟨hΦ, hH, hC, hV⟩ := potentials_cacheQuery_of_not_input hnot (toSecOut y)
  rw [hupd]
  cases hf : frozen u e with
  | none =>
    rw [frozenCache_none _ _ hf, frozenCache_none _ _ hf, hupd]
    exact ⟨hC, hV, hH, hΦ, hV⟩
  | some C0 =>
    rw [frozenCache_some _ _ hf, frozenCache_some _ _ hf]
    exact ⟨rfl, rfl, rfl, hΦ, hV⟩

/-- Potentials for `(u, e)` depend only on `cache` evaluated on `input ... (u, e)` positions. -/
theorem potentials_of_agree_ue {c₁ c₂ : QueryCache Security.HashSpec}
    {P : Security.PublicParameter} {root : Security.Digest} {e : Security.LeafIndex}
    (h : ∀ p : Position, c₁ (input P root e p) = c₂ (input P root e p)) :
    C c₁ P root e = C c₂ P root e ∧
    V c₁ P root e = V c₂ P root e ∧
    H c₁ P root e = H c₂ P root e ∧
    Φ c₁ P root e = Φ c₂ P root e :=
  ⟨C_congr h, V_congr h, H_congr h, Φ_congr h⟩

/-- Double-sum split isolating `(u₀, e₀)`. -/
theorem double_sum_eq_add_rest {M : Type*} [AddCommMonoid M]
    (f : Fin N → LeafIndex → M) (u₀ : Fin N) (e₀ : LeafIndex) :
    (∑ u : Fin N, ∑ e : LeafIndex, f u e) =
      f u₀ e₀ +
      ((∑ e ∈ Finset.univ.erase e₀, f u₀ e) +
       ∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, f u e) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), add_assoc]

/-! ## Unfolding `lazyImpl` on a fresh signing query -/

/-- Support and log facts for a single `signHandler` step under `gameLazy`. -/
theorem lazyImpl_sign_support {qH : ℕ} {pk : Fin N → PublicKey} (_hinj : Function.Injective pk)
    (req : SignSpec N |>.Domain) {g : GameState N} {z : SimState N}
    (hl : LInv pk (g, z))
    {r : Option Signature × GameState N × SimState N}
    (hr : r ∈ support ((lazyImpl qH pk (.inr req)).run (g, z))) :
    r.2.1.hashes = g.hashes ∧
    (∀ u', u' ∈ g.reused → u' ∈ r.2.1.reused) ∧
    (g.leafUsed req.1 req.2.leafIndex → req.1 ∈ r.2.1.reused) ∧
    (∀ x y, z.1.log x = some y → r.2.2.1.log x = some y) ∧
    (∀ x y, z.1.log x = none → r.2.2.1.log x = some y →
      ∃ rho, x = .inl (digestInput rho (pk req.1).parameter (pk req.1).root req.2.message
        req.2.leafIndex) ∧
        (r.1.map Signature.randomizer = some rho ∧
            Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)) ∨
         ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)))) ∧
    (g.answer req = none →
      r.2.1.signed = g.signed ++ [(req, r.1)] ∧
      (∀ sig, r.1 = some sig →
        ∃ o, r.2.2.1.log (.inl (digestInput sig.randomizer (pk req.1).parameter (pk req.1).root
          req.2.message req.2.leafIndex)) = some o ∧
          Security.TargetSum.ValidDigest (toSecDigest (truncateHash o.1)))) ∧
    (g.answer req ≠ none → r.2.1.signed = g.signed ∧ r.2.2.1.log = z.1.log) := by
  obtain ⟨u, rq⟩ := req
  dsimp only [lazyImpl, stack, QueryImpl.add_apply, signHandler, StateT.run_mk] at hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨⟨⟨opt, g'⟩, z'⟩, hr, heq⟩ := hr
  subst heq
  dsimp only
  cases hans : g.answer (u, rq) with
  | some ans =>
    rw [hans, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    refine ⟨rfl, fun u' hu' => by split_ifs <;> simp [hu'],
      fun hlu => by simp [hlu],
      fun _ _ h => h, fun _ _ h1 h2 => absurd h2 (by rw [h1]; simp),
      fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
  | none =>
    rw [hans, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hr
    obtain ⟨⟨found, z3⟩, hsign, hpair⟩ := hr
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    dsimp only
    unfold signVia at hsign
    split at hsign
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsign
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsign
      exact ⟨rfl, fun u' hu' => by split_ifs <;> simp [hu'],
        fun hlu => by simp [hlu],
        fun _ _ h => h, fun _ _ h1 h2 => absurd h2 (by rw [h1]; simp),
        fun _ => ⟨rfl, fun _ h => by simp at h⟩, fun h => absurd rfl h⟩
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsign
    obtain ⟨⟨base, z1⟩, hbase, hsign⟩ := hsign
    rw [simulateQ_gameLazy_askBase] at hbase
    obtain ⟨hz1_1, _, _, _, _⟩ := lazy_reveals_preserves
      (lazyAsTable_revealBase u rq.leafIndex rq.message)
      (fun T => ⟨_, revealsT_revealBase T u rq.leafIndex rq.message⟩) hbase
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsign
    obtain ⟨⟨scanRes, z2⟩, hscan, hsign⟩ := hsign
    obtain ⟨hmono, hnew, hret⟩ := otsScan_support_facts (pk u).parameter (pk u).root
      rq.leafIndex rq.message base randomizerAttemptLimit 0 hscan
    have hlog_z1 : z1.1.log = z.1.log := congrArg Sim.State.log hz1_1
    cases scanRes with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsign
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsign
      refine ⟨rfl, fun u' hu' => by split_ifs <;> simp [hu'],
        fun hlu => by simp [hlu],
        fun x y hxy => hmono x y (by rw [hlog_z1]; exact hxy),
        fun x y hnone hsome => ?_,
        fun _ => ⟨rfl, fun _ h => by simp at h⟩, fun h => absurd rfl h⟩
      obtain ⟨rho, hx, hor⟩ := hnew x y (by rw [hlog_z1]; exact hnone) hsome
      refine ⟨rho, hx, ?_⟩
      rcases hor with ⟨hm, _⟩ | hnv
      · simp at hm
      · exact Or.inr hnv
    | some rw_ =>
      obtain ⟨rho, w⟩ := rw_
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsign
      obtain ⟨⟨tail, z3'⟩, htail, hsign⟩ := hsign
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsign
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsign
      rw [simulateQ_gameLazy_askTail] at htail
      obtain ⟨hz3_1, _, _, _, _⟩ := lazy_reveals_preserves
        (lazyAsTable_revealTail u rq.leafIndex w)
        (fun T => ⟨_, revealsT_revealTail T u rq.leafIndex w⟩) htail
      have hlog_z3 : z3.1.log = z2.1.log := congrArg Sim.State.log hz3_1
      refine ⟨rfl, fun u' hu' => by split_ifs <;> simp [hu'],
        fun hlu => by simp [hlu],
        fun x y hxy => by rw [hlog_z3]; exact hmono x y (by rw [hlog_z1]; exact hxy),
        fun x y hnone hsome => ?_,
        fun _ => ⟨rfl, fun sig hsig => ?_⟩, fun h => absurd rfl h⟩
      · obtain ⟨rho', hx, hor⟩ := hnew x y (by rw [hlog_z1]; exact hnone) (by rwa [hlog_z3] at hsome)
        refine ⟨rho', hx, ?_⟩
        rcases hor with ⟨hm, hv⟩ | hnv
        · simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          exact Or.inl ⟨rfl, hv⟩
        · exact Or.inr hnv
      · simp only [Option.map_some, Option.some.injEq] at hsig
        subst hsig
        obtain ⟨o, ho, hv⟩ := hret rho w rfl
        exact ⟨o, by rw [hlog_z3]; exact ho, hv⟩

/-- When `g.answer (u, rq) = none`, running `lazyImpl qH pk (.inr (u, rq))` and testing any predicate
of `(optSig.map Signature.randomizer, z'.1.log)` that fails on no signature is bounded by running
`askBase` + `otsScan` (with equality below the kept range). -/
theorem prEvent_lazyImpl_sign_le_otsScan {qH : ℕ} {pk : Fin N → PublicKey}
    {u : Fin N} {rq : SigningRequest} {g : GameState N} {z : SimState N}
    (hans : g.answer (u, rq) = none)
    (P : Option Randomizer → (D → Option Rng) → Prop) [DecidablePred (fun p : Option Randomizer × (D → Option Rng) => P p.1 p.2)]
    (hP : ∀ l, ¬ P none l) :
    Pr{let r ← (lazyImpl qH pk (.inr (u, rq))).run (g, z)}[
        P (r.1.map Signature.randomizer) r.2.2.1.log] ≤
      Pr{let r ← (simulateQ (gameLazy (N := N)) (do
          let base ← askBase u rq.leafIndex rq.message
          liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) (pk u).parameter (pk u).root
              rq.leafIndex rq.message base randomizerAttemptLimit 0)))).run z}[
        P (r.1.map Prod.fst) r.2.1.log] := by
  dsimp only [lazyImpl, stack, QueryImpl.add_apply, signHandler, StateT.run_mk]
  rw [hans, simulateQ_map, StateT.run_map, Functor.map_map, prEvent_map]
  unfold signVia
  by_cases hlt : 2 ^ keptHeight ≤ rq.leafIndex.val
  · rw [ite_eq_left hlt]
    simp [hP]
  rw [ite_eq_right hlt]
  refine le_of_eq ?_
  classical
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  rw [← expectedValue_ite_one, ← expectedValue_ite_one,
    expectedValue_bind, expectedValue_bind]
  refine expectedValue_congr_of_support fun r1 _ => ?_
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine expectedValue_congr_of_support fun r2 _ => ?_
  cases h2 : r2.1 with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
    rfl
  | some rw_ =>
    obtain ⟨rho, w⟩ := rw_
    rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
    have hconst : ∀ r3 ∈ support ((simulateQ (gameLazy (N := N)) (askTail u rq.leafIndex w)).run r2.2),
        expectedValue ((simulateQ (gameLazy (N := N))
          (pure (some (⟨rq.leafIndex, rho, r3.1.1, r3.1.2⟩, w)) :
            OracleComp (GameSpec N) (Option (Signature × Encoding)))).run r3.2)
          (fun x => if P ((x.1.map Prod.fst).map Signature.randomizer) x.2.1.log
            then (1 : ℝ≥0∞) else 0) =
        if P (some rho) r2.2.1.log then (1 : ℝ≥0∞) else 0 := by
      intro r3 hr3
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure, Option.map_some]
      rw [simulateQ_gameLazy_askTail] at hr3
      obtain ⟨hz3_1, _, _, _, _⟩ := lazy_reveals_preserves
        (lazyAsTable_revealTail u rq.leafIndex w)
        (fun T => ⟨_, revealsT_revealTail T u rq.leafIndex w⟩) hr3
      rw [congrArg Sim.State.log hz3_1]
    exact (expectedValue_congr_of_support hconst).trans (expectedValue_const _ _)

/-! ## Preservation of `GInv` under `ghostWorld` and `ghostImpl` -/

theorem GInv.worldStep {qH : ℕ} {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (w : UWorld.Domain) (s : (GameState N × SimState N) × DigestGhost N) (h : GInv qH pk s)
    (r : UWorld.Range w × (GameState N × SimState N) × DigestGhost N)
    (hr : r ∈ support ((ghostWorld qH pk w).run s)) : GInv qH pk r.2 := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  dsimp only [ghostWorld, QueryImpl.extendState_apply] at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  have hlinv' := LInv.worldStep qH w (g, z) h.linv (ans, (g', z')) hlazy
  rcases w with n | x
  · dsimp only [lazyWorld, stack, worldHandler, StateT.run_mk, StateT.run_lift] at hlazy
    rw [support_map, Set.mem_image] at hlazy
    obtain ⟨⟨⟨a, g1⟩, z1⟩, hq, heq⟩ := hlazy
    obtain ⟨_, hgz⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨⟨_, z2⟩, hsamp, hq⟩ := hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
    obtain ⟨_, rfl⟩ := Prod.mk.inj h1
    have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
        lazySample (builder N).graph n := by
      rw [simulateQ_spec_query]; exact gameLazy_sample n
    rw [hq', lazySample_run, support_map, Set.mem_image] at hsamp
    obtain ⟨_, _, hz2⟩ := hsamp
    obtain ⟨_, rfl⟩ := Prod.mk.inj hz2
    exact ⟨hlinv', h.hashes_le, h.nCount_le, h.frozen_none_iff, h.chosen_none_of_frozen_none,
      h.signed_record⟩
  · dsimp only [lazyWorld, stack, worldHandler, StateT.run_mk] at hlazy
    rw [support_map, Set.mem_image] at hlazy
    obtain ⟨⟨⟨a, g1⟩, z1⟩, hq, heq⟩ := hlazy
    obtain ⟨rfl, hgz⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
    by_cases hlt : g.hashes < qH
    · rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hq
      obtain ⟨⟨out, z2⟩, hhash, hpair⟩ := hq
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
          lazyHash (builder N).graph x := by
        rw [simulateQ_spec_query]; exact gameLazy_hash x
      rw [hq'] at hhash
      have hlog_step := log_of_mem_lazyHash (builder N).graph hhash
      cases hxl : z.1.log x with
      | some prev =>
        rw [lazyHash_run_logged (builder N).graph hxl, support_pure, Set.mem_singleton_iff] at hhash
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhash
        have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) out
            ({ g with hashes := g.hashes + 1 }, z) gs = gs := by
          simp [ghostWorldUpdate, hxl]
        rw [hgs]
        exact ⟨hlinv', by dsimp; omega, h.nCount_le.trans (Nat.le_succ _),
          h.frozen_none_iff, h.chosen_none_of_frozen_none, h.signed_record⟩
      | none =>
        have hz2_log : z2.1.log = Function.update z.1.log x (some out) := by
          obtain ⟨s_, hs_⟩ := z
          dsimp only at hxl
          rw [lazyHash_run, hxl] at hhash
          cases hfind : findL hs_.known ((builder N).graph.claims x) with
          | none =>
            rw [hfind, support_map, Set.mem_image] at hhash
            obtain ⟨y, _, hy⟩ := hhash
            cases hy; rfl
          | some b =>
            rw [hfind, support_map, Set.mem_image] at hhash
            obtain ⟨y, _, hy⟩ := hhash
            cases hy; rfl
        have hgs_frozen : (ghostWorldUpdate qH pk (.inr x) (g, z) out
            ({ g with hashes := g.hashes + 1 }, z2) gs).frozen = gs.frozen := by
          dsimp only [ghostWorldUpdate]
          split_ifs <;> try rfl
          cases decodeKey pk x with
          | none => rfl
          | some p =>
            obtain ⟨u, e, _, _⟩ := p; dsimp only
            cases gs.chosen u e with
            | none => rfl
            | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> rfl
        have hgs_chosen : (ghostWorldUpdate qH pk (.inr x) (g, z) out
            ({ g with hashes := g.hashes + 1 }, z2) gs).chosen = gs.chosen := by
          dsimp only [ghostWorldUpdate]
          split_ifs <;> try rfl
          cases decodeKey pk x with
          | none => rfl
          | some p =>
            obtain ⟨u, e, _, _⟩ := p; dsimp only
            cases gs.chosen u e with
            | none => rfl
            | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> rfl
        have hgs_mono : ∀ b : Bool, (gs.preBad = true ∨ gs.freshBad = true ∨ gs.postBad = true) →
            (ghostWorldUpdate qH pk (.inr x) (g, z) out
              ({ g with hashes := g.hashes + 1 }, z2) gs).preBad = true ∨
            (ghostWorldUpdate qH pk (.inr x) (g, z) out
              ({ g with hashes := g.hashes + 1 }, z2) gs).freshBad = true ∨
            (ghostWorldUpdate qH pk (.inr x) (g, z) out
              ({ g with hashes := g.hashes + 1 }, z2) gs).postBad = true := by
          intro _ hor
          dsimp only [ghostWorldUpdate]
          split_ifs
          · cases decodeKey pk x with
            | none => exact hor
            | some p =>
              obtain ⟨u, e, _, _⟩ := p; dsimp only
              cases gs.chosen u e with
              | none => exact hor
              | some c =>
                obtain ⟨_, _, d⟩ := c; dsimp only
                split_ifs
                · exact Or.inr (Or.inr rfl)
                · exact hor
          · exact hor
        have hn_le : muN pk z2.1.log gs.frozen ≤ muN pk z.1.log gs.frozen + 1 := by
          rw [hz2_log]
          cases hdec : decodeKey pk x with
          | none =>
            have heq : muN pk (Function.update z.1.log x (some out)) gs.frozen =
                muN pk z.1.log gs.frozen := by
              unfold muN
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              exact (mu_update_non_digest z.1.log gs.frozen hdec out u e).1
            omega
          | some p =>
            obtain ⟨u₀, e₀, m₀, r₀⟩ := p
            have hx_eq := decodeKey_eq_some hdec
            subst hx_eq
            unfold muN
            rw [double_sum_eq_add_rest _ u₀ e₀, double_sum_eq_add_rest _ u₀ e₀]
            have hrest :
                (∑ e ∈ Finset.univ.erase e₀,
                  C (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u₀ e) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                    (toSecLeaf e)) +
                (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                  C (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                    (toSecLeaf e)) =
                (∑ e ∈ Finset.univ.erase e₀,
                  C (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf e)) +
                (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                  C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                    (toSecDigest (pk u).root) (toSecLeaf e)) := by
              refine congrArg₂ (· + ·) ?_ ?_
              · refine Finset.sum_congr rfl fun e he => ?_
                exact (mu_update_other_ue hinj z.1.log gs.frozen
                  (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out).1
              · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                exact (mu_update_other_ue hinj z.1.log gs.frozen
                  (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out).1
            rw [hrest]
            cases hf0 : gs.frozen u₀ e₀ with
            | some C0 =>
              rw [frozenCache_some _ _ hf0, frozenCache_some _ _ hf0]
              omega
            | none =>
              rw [frozenCache_none _ _ hf0, frozenCache_none _ _ hf0,
                toHashCache_update_partnerInput]
              have hnone_c : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) = none := by
                rw [toHashCache_partnerInput, hxl]; rfl
              rw [C_cacheQuery hnone_c (toSecOut out)]
              omega
        refine ⟨hlinv', by dsimp; omega, by dsimp; rw [hgs_frozen]; exact hn_le.trans (Nat.succ_le_succ h.nCount_le),
          by intro u e; dsimp; rw [hgs_frozen]; exact h.frozen_none_iff u e,
          by intro u e hf; dsimp at hf ⊢; rw [hgs_frozen] at hf; rw [hgs_chosen]; exact h.chosen_none_of_frozen_none u e hf, ?_⟩
        intro u req sig hnu hmem
        obtain ⟨d, y_sig, hch, hys, hdy, hvd, hbad⟩ := h.signed_record u req sig hnu hmem
        refine ⟨d, y_sig, ?_, hlog_step.1 _ _ hys, hdy, hvd, ?_⟩
        · dsimp only; rw [hgs_chosen]; exact hch
        · intro m r y₁ hne hy₁ hdy₁
          by_cases hxx : (Sum.inl (digestInput r (pk u).parameter (pk u).root m req.leafIndex) : D) = x
          · subst hxx
            rw [hz2_log, Function.update_self, Option.some.injEq] at hy₁
            subst hy₁
            dsimp only [ghostWorldUpdate]
            rw [ite_eq_left ⟨hlt, hxl⟩, decodeKey_digest hinj]; dsimp only
            rw [hch]; dsimp only
            rw [ite_eq_left hdy₁]
            exact Or.inr (Or.inr rfl)
          · rw [hz2_log, Function.update_of_ne hxx] at hy₁
            exact hgs_mono false (hbad m r y₁ hne hy₁ hdy₁)
    · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hq
      subst z1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) default ({ g with over := true }, z) gs = gs := by
        simp [ghostWorldUpdate, hlt]
      rw [hgs]
      exact ⟨hlinv', h.hashes_le, h.nCount_le, h.frozen_none_iff, h.chosen_none_of_frozen_none,
        h.signed_record⟩

open Classical in
theorem GInv.implStep {qH : ℕ} {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (t : (UWorld + SignSpec N).Domain) (s : (GameState N × SimState N) × DigestGhost N) (h : GInv qH pk s)
    (r : (UWorld + SignSpec N).Range t × (GameState N × SimState N) × DigestGhost N)
    (hr : r ∈ support ((ghostImpl qH pk t).run s)) : GInv qH pk r.2 := by
  rcases t with w | req
  · exact GInv.worldStep hinj w s h r hr
  · obtain ⟨⟨g, z⟩, gs⟩ := s
    dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨optSig, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    have hlinv' := LInv.implStep qH (.inr req) (g, z) h.linv (optSig, (g', z')) hlazy
    obtain ⟨hhashes, hreused_sub, hreused_hit, hlog_mono, hlog_new, hfresh_sig, hmemo_sig⟩ :=
      lazyImpl_sign_support hinj req h.linv hlazy
    obtain ⟨u₀, rq₀⟩ := req
    cases hf0 : gs.frozen u₀ rq₀.leafIndex with
    | some C0 =>
      -- `(u₀, rq₀.leafIndex)` was already signed before, so `ghostSignUpdate` leaves `gs` unchanged,
      -- and `u₀` is marked in `g'.reused`.
      have hgs_eq : ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs = gs := by
        unfold ghostSignUpdate; dsimp only; rw [hf0]
      dsimp only [ghostImplUpdate]
      rw [hgs_eq]
      have hlu : g.leafUsed u₀ rq₀.leafIndex := by
        have hnot : ¬(∀ rq opt, ((u₀, rq), opt) ∈ g.signed → rq.leafIndex ≠ rq₀.leafIndex) := by
          intro hall
          have := (h.frozen_none_iff u₀ rq₀.leafIndex).mpr hall
          rw [hf0] at this; cases this
        push Not at hnot
        obtain ⟨rq1, opt1, hmem1, he1⟩ := hnot
        unfold GameState.leafUsed
        rw [List.any_eq_true]
        exact ⟨((u₀, rq1), opt1), hmem1, by simp [he1]⟩
      have hu₀_reused : u₀ ∈ g'.reused := hreused_hit hlu
      have hagree_other : ∀ u e, (u, e) ≠ (u₀, rq₀.leafIndex) →
          ∀ p : Position, toHashCache z'.1.log
            (input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p) =
          toHashCache z.1.log
            (input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p) := by
        intro u e hne p
        rcases p with ⟨m, r⟩
        have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
        have hr_eq : r = toSecRand (ofSecRand r) := (toSecRand_ofSecRand r).symm
        rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
        cases hl0 : z.1.log (.inl (digestInput (ofSecRand r) (pk u).parameter (pk u).root
            (ofSecMsg m) e)) with
        | some y => rw [hlog_mono _ _ hl0]
        | none =>
          cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r) (pk u).parameter (pk u).root
              (ofSecMsg m) e)) with
          | none => rfl
          | some y =>
            exfalso
            obtain ⟨rho, hx, _⟩ := hlog_new _ _ hl0 hl1
            obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
            exact hne (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
      have hn_eq : muN pk z'.1.log gs.frozen = muN pk z.1.log gs.frozen := by
        unfold muN
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
          rw [frozenCache_some _ _ hf0, frozenCache_some _ _ hf0]
        · cases hf : gs.frozen u e with
          | some C1 => rw [frozenCache_some _ _ hf, frozenCache_some _ _ hf]
          | none =>
            rw [frozenCache_none _ _ hf, frozenCache_none _ _ hf]
            exact (potentials_of_agree_ue (hagree_other u e hue)).1
      refine ⟨hlinv', hhashes ▸ h.hashes_le, by rw [hn_eq, hhashes]; exact h.nCount_le, ?_,
        h.chosen_none_of_frozen_none, ?_⟩
      · intro u e
        rw [h.frozen_none_iff u e]
        by_cases hans : g.answer (u₀, rq₀) = none
        · rw [(hfresh_sig hans).1]
          constructor
          · intro hall rq opt hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hall rq opt h1
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2
              obtain ⟨⟨hu_eq, hrq_eq⟩, _⟩ := h2
              subst u; subst rq
              intro heq; subst heq
              have := (h.frozen_none_iff u₀ rq₀.leafIndex).mpr hall
              rw [hf0] at this; cases this
          · intro hall rq opt hmem
            exact hall rq opt (List.mem_append_left _ hmem)
        · rw [(hmemo_sig hans).1]
      · intro u req sig hnu hmem
        have hnu_old : u ∉ g.reused := fun hu => hnu (hreused_sub u hu)
        have hu_ne : u ≠ u₀ := fun hu => hnu (hu ▸ hu₀_reused)
        have hmem_old : ((u, req), some sig) ∈ g.signed := by
          by_cases hans : g.answer (u₀, rq₀) = none
          · rw [(hfresh_sig hans).1] at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact h1
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2
              exact absurd h2.1.1 hu_ne
          · rwa [(hmemo_sig hans).1] at hmem
        obtain ⟨d, y_sig, hch, hys, hdy, hvd, hbad⟩ := h.signed_record u req sig hnu_old hmem_old
        refine ⟨d, y_sig, hch, hlog_mono _ _ hys, hdy, hvd, ?_⟩
        intro m r y₁ hne hy₁ hdy₁
        have hlog_old : z.1.log (.inl (digestInput r (pk u).parameter (pk u).root m
            req.leafIndex)) = some y₁ := by
          cases hl0 : z.1.log (.inl (digestInput r (pk u).parameter (pk u).root m req.leafIndex)) with
          | some y0 =>
            have := hlog_mono _ _ hl0
            rw [hy₁] at this; exact this.symm
          | none =>
            exfalso
            obtain ⟨rho, hx, _⟩ := hlog_new _ _ hl0 hy₁
            obtain ⟨_, hP, hrt, _, _⟩ := digestInput_inj (Sum.inl.inj hx)
            exact hu_ne (hinj (publicKey_ext hrt hP))
        exact hbad m r y₁ hne hlog_old hdy₁
    | none =>
      -- First signing query at `(u₀, rq₀.leafIndex)`.
      have hnot_signed : ∀ rq opt, ((u₀, rq), opt) ∈ g.signed → rq.leafIndex ≠ rq₀.leafIndex :=
        (h.frozen_none_iff u₀ rq₀.leafIndex).mp hf0
      have hans_none : g.answer (u₀, rq₀) = none := by
        unfold GameState.answer
        cases hfind : g.signed.find? (fun entry => decide (entry.1 = (u₀, rq₀))) with
        | none => rfl
        | some entry =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨⟨u1, rq1⟩, opt1⟩ := entry
          dsimp only at hpred
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpred
          exact hnot_signed rq1 opt1 hmem rfl
      obtain ⟨hsigned', hret_sig⟩ := hfresh_sig hans_none
      set gs' := ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs
      have hfrozen' : gs'.frozen = fun u' e' =>
          if u' = u₀ ∧ e' = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u' e' := by
        unfold gs' ghostSignUpdate; dsimp only; rw [hf0]
        cases optSig <;> rfl
      have hagree_other : ∀ u e, (u, e) ≠ (u₀, rq₀.leafIndex) →
          ∀ p : Position, toHashCache z'.1.log
            (input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p) =
          toHashCache z.1.log
            (input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) p) := by
        intro u e hne p
        rcases p with ⟨m, r⟩
        have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
        have hr_eq : r = toSecRand (ofSecRand r) := (toSecRand_ofSecRand r).symm
        rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
        cases hl0 : z.1.log (.inl (digestInput (ofSecRand r) (pk u).parameter (pk u).root
            (ofSecMsg m) e)) with
        | some y => rw [hlog_mono _ _ hl0]
        | none =>
          cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r) (pk u).parameter (pk u).root
              (ofSecMsg m) e)) with
          | none => rfl
          | some y =>
            exfalso
            obtain ⟨rho, hx, _⟩ := hlog_new _ _ hl0 hl1
            obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
            exact hne (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
      have hn_eq : muN pk z'.1.log gs'.frozen = muN pk z.1.log gs.frozen := by
        unfold muN
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
        · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj hue
          subst u; subst e
          have hf1 : gs'.frozen u₀ rq₀.leafIndex = some (toHashCache z.1.log) := by
            rw [hfrozen']; simp
          rw [frozenCache_some _ _ hf1, frozenCache_none _ _ hf0]
        · have hf1 : gs'.frozen u e = gs.frozen u e := by
            rw [hfrozen']
            exact ite_eq_right (fun h => hue (Prod.ext h.1 h.2))
          unfold frozenCache
          rw [hf1]
          cases hf : gs.frozen u e with
          | some C1 => rfl
          | none =>
            dsimp only [Option.getD]
            exact (potentials_of_agree_ue (hagree_other u e hue)).1
      have hbad_mono : gs.preBad = true ∨ gs.freshBad = true ∨ gs.postBad = true →
          gs'.preBad = true ∨ gs'.freshBad = true ∨ gs'.postBad = true := by
        intro hor
        unfold gs' ghostSignUpdate; dsimp only; rw [hf0]
        cases optSig with
        | none => exact hor
        | some sig =>
          rcases hor with hp | hf | hpo
          · exact Or.inl (by simp [hp])
          · exact Or.inr (Or.inl (by simp [hf]))
          · exact Or.inr (Or.inr hpo)
      refine ⟨hlinv', hhashes ▸ h.hashes_le, ?_, ?_, ?_, ?_⟩
      · dsimp only [ghostImplUpdate]; change muN pk z'.1.log gs'.frozen ≤ g'.hashes
        rw [hn_eq, hhashes]; exact h.nCount_le
      · intro u e
        dsimp only [ghostImplUpdate]; change gs'.frozen u e = none ↔ _
        rw [hfrozen', hsigned']
        dsimp only
        by_cases hue : u = u₀ ∧ e = rq₀.leafIndex
        · obtain ⟨hu_eq, he_eq⟩ := hue
          subst u; subst e
          rw [ite_eq_left ⟨rfl, rfl⟩]
          constructor
          · intro h1; cases h1
          · intro hall
            exact absurd rfl (hall rq₀ optSig (List.mem_append_right _ (List.mem_singleton_self _)))
        · simp only [hue, ↓reduceIte]
          rw [h.frozen_none_iff u e]
          constructor
          · intro hall rq opt hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hall rq opt h1
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
              exact fun he => hue ⟨rfl, he.symm⟩
          · intro hall rq opt hmem
            exact hall rq opt (List.mem_append_left _ hmem)
      · intro u e hf_none
        dsimp only [ghostImplUpdate] at hf_none ⊢
        change gs'.frozen u e = none at hf_none
        change gs'.chosen u e = none
        rw [hfrozen'] at hf_none
        dsimp only at hf_none
        by_cases hue : u = u₀ ∧ e = rq₀.leafIndex
        · rw [ite_eq_left hue] at hf_none; cases hf_none
        · rw [ite_eq_right hue] at hf_none
          have hch_eq : gs'.chosen u e = gs.chosen u e := by
            unfold gs' ghostSignUpdate; dsimp only; rw [hf0]
            cases optSig with
            | none => rfl
            | some _ => dsimp only; exact ite_eq_right hue
          rw [hch_eq]
          exact h.chosen_none_of_frozen_none u e hf_none
      · intro u req sig hnu hmem
        dsimp only [ghostImplUpdate]
        change ∃ d y_sig, gs'.chosen u req.leafIndex = _ ∧ _
        rw [hsigned'] at hmem
        rcases List.mem_append.mp hmem with h_old | h_new
        · have hnu_old : u ∉ g.reused := fun hu => hnu (hreused_sub u hu)
          obtain ⟨d, y_sig, hch, hys, hdy, hvd, hbad⟩ := h.signed_record u req sig hnu_old h_old
          have hue : (u, req.leafIndex) ≠ (u₀, rq₀.leafIndex) := by
            intro heq
            obtain ⟨rfl, he⟩ := Prod.mk.inj heq
            exact hnot_signed req (some sig) h_old he
          have hch' : gs'.chosen u req.leafIndex = gs.chosen u req.leafIndex := by
            unfold gs' ghostSignUpdate; dsimp only; rw [hf0]
            cases optSig with
            | none => rfl
            | some _ => dsimp only; rw [ite_eq_right (fun h => hue (Prod.ext h.1 h.2))]
          refine ⟨d, y_sig, hch' ▸ hch, hlog_mono _ _ hys, hdy, hvd, ?_⟩
          intro m r y₁ hne hy₁ hdy₁
          have hlog_old : z.1.log (.inl (digestInput r (pk u).parameter (pk u).root m
              req.leafIndex)) = some y₁ := by
            cases hl0 : z.1.log (.inl (digestInput r (pk u).parameter (pk u).root m req.leafIndex)) with
            | some y0 =>
              have := hlog_mono _ _ hl0
              rw [hy₁] at this; exact this.symm
            | none =>
              exfalso
              obtain ⟨rho, hx, _⟩ := hlog_new _ _ hl0 hy₁
              obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
              exact hue (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
          exact hbad_mono (hbad m r y₁ hne hlog_old hdy₁)
        · simp only [List.mem_singleton, Prod.mk.injEq] at h_new
          obtain ⟨⟨hu_eq, hrq_eq⟩, hopt⟩ := h_new
          subst u; subst req; subst optSig
          obtain ⟨y_sig, hys, hvd⟩ := hret_sig sig rfl
          set d := toSecDigest (truncateHash y_sig.1)
          have hch' : gs'.chosen u₀ rq₀.leafIndex = some (rq₀.message, sig.randomizer, d) := by
            unfold gs' ghostSignUpdate; dsimp only; rw [hf0]; dsimp only
            rw [ite_eq_left ⟨rfl, rfl⟩, hys]
            rfl
          refine ⟨d, y_sig, hch', hys, rfl, hvd, ?_⟩
          intro m r y₁ hne hy₁ hdy₁
          cases hl1 : z.1.log (.inl (digestInput r (pk u₀).parameter (pk u₀).root m rq₀.leafIndex)) with
          | none =>
            exfalso
            obtain ⟨rho, hx, hor⟩ := hlog_new _ _ hl1 hy₁
            obtain ⟨hr_eq, _, _, hm_eq, _⟩ := digestInput_inj (Sum.inl.inj hx)
            rcases hor with ⟨hsel, _⟩ | hnv
            · simp only [Option.map_some, Option.some.injEq] at hsel
              exact hne (Prod.ext hm_eq (hr_eq.trans hsel.symm))
            · exact hnv (hdy₁ ▸ hvd)
          | some y1_old =>
            have hy1_eq : y1_old = y₁ := by
              have := hlog_mono _ _ hl1; rw [hy₁] at this; exact (Option.some.inj this).symm
            subst hy1_eq
            cases hl2 : z.1.log (.inl (digestInput sig.randomizer (pk u₀).parameter (pk u₀).root
                rq₀.message rq₀.leafIndex)) with
            | some y2_old =>
              have hy2_eq : y2_old = y_sig := by
                have := hlog_mono _ _ hl2; rw [hys] at this; exact (Option.some.inj this).symm
              subst hy2_eq
              have hpart : IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex)
                  (toSecMsg rq₀.message, toSecRand sig.randomizer) := by
                refine ⟨toSecOut y2_old, ?_, ?_, (toSecMsg m, toSecRand r), ?_, toSecOut y1_old,
                  ?_, ?_⟩
                · rw [toHashCache_partnerInput, hl2]; rfl
                · rw [secTruncate_toSecOut]; exact hvd
                · intro hpair
                  obtain ⟨hm, hr_eq⟩ := Prod.mk.inj hpair
                  exact hne (Prod.ext (by simpa using congrArg ofSecMsg hm)
                    (toSecRand_injective hr_eq))
                · rw [toHashCache_partnerInput, hl1]; rfl
                · rw [secTruncate_toSecOut, secTruncate_toSecOut]; exact hdy₁
              refine Or.inl ?_
              dsimp only [gs', ghostSignUpdate]; rw [hf0]; dsimp only
              rw [decide_eq_true hpart, Bool.or_true]
            | none =>
              have hmem_cached : d ∈ cachedValidDigests (toHashCache z.1.log)
                  (pk u₀).parameter (pk u₀).root rq₀.leafIndex := by
                have hc1 : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg m, toSecRand r)) =
                    some (toSecOut y1_old) := by
                  rw [toHashCache_partnerInput, hl1]; rfl
                have hmem1 := mem_cachedValidDigests_of_cached hc1
                  (by rw [secTruncate_toSecOut, hdy₁]; exact hvd)
                rw [secTruncate_toSecOut, hdy₁] at hmem1
                exact hmem1
              refine Or.inr (Or.inl ?_)
              dsimp only [gs', ghostSignUpdate]; rw [hf0]; dsimp only
              have hcond : z.1.log (.inl (digestInput sig.randomizer (pk u₀).parameter
                  (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
                  ((z'.1.log (.inl (digestInput sig.randomizer (pk u₀).parameter
                    (pk u₀).root rq₀.message rq₀.leafIndex))).map fun o =>
                    toSecDigest (truncateHash o.1)).getD 0 ∈
                    cachedValidDigests (toHashCache z.1.log) (pk u₀).parameter (pk u₀).root
                      rq₀.leafIndex := by
                refine ⟨hl2, ?_⟩
                rw [hys]; exact hmem_cached
              rw [decide_eq_true hcond, Bool.or_true]

/-! ## Step bounds for `lazyWorld` / `ghostWorld` -/

/-- Helper to evaluate `∑' r, Pr[(ghostWorld qH pk (.inr x)).run ((g, z), gs) = r] * F r.2`
on a budgeted fresh hash query `g.hashes < qH ∧ z.1.log x = none` where `x` is a digest input. -/
theorem expect_ghostWorld_fresh_digest {qH : ℕ} {pk : Fin N → PublicKey}
    {g : GameState N} {z : SimState N} {gs : DigestGhost N} {x : D}
    (hfr : Fresh z) (hlt : g.hashes < qH) (hlog : z.1.log x = none) (hdig : IsAnyDigestInput x)
    (F : ((GameState N × SimState N) × DigestGhost N) → ℝ≥0∞) :
    ∑' r, Pr{let a ← (ghostWorld qH pk (.inr x)).run ((g, z), gs)}[a = r] * F r.2 =
      average fun out : Rng =>
        let z' : SimState N :=
          ({ z.1 with log := Function.update z.1.log x (some out) },
           { z.2 with base := z.2.base.cacheQuery x out })
        F (({ g with hashes := g.hashes + 1 }, z'),
           ghostWorldUpdate qH pk (.inr x) (g, z) out ({ g with hashes := g.hashes + 1 }, z') gs) := by
  change expectedValue ((ghostWorld qH pk (.inr x)).run ((g, z), gs)) (fun r => F r.2) = _
  dsimp only [ghostWorld, QueryImpl.extendState_apply, lazyWorld, stack, worldHandler, StateT.run_mk]
  rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, Functor.map_map]
  have hq : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
      lazyHash (builder N).graph x := by
    rw [simulateQ_spec_query]; exact gameLazy_hash x
  rw [hq]
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_digest_run_fresh hdig hlog hfr, Functor.map_map, bind_map_left,
    expectedValue_bind, expectedValue_uniformSample]
  refine congrArg average (funext fun out => ?_)
  rw [expectedValue_pure]

/-! ## Potential 1: `preBad` via `(f1, f2, f3)` -/

open Classical in
noncomputable def muF1 (pk : Fin N → PublicKey) (s : (GameState N × SimState N) × DigestGhost N) : ℝ≥0∞ :=
  N₂ * N₂ * (if s.2.preBad = true then 1 else 0) + N₂ * muOpenΦ pk s.1.2.1.log s.2.frozen

open Classical in
noncomputable def muF2 (pk : Fin N → PublicKey) (s : (GameState N × SimState N) × DigestGhost N) : ℝ≥0∞ :=
  muHV pk s.1.2.1.log s.2.frozen

open Classical in
noncomputable def muF3 (qH : ℕ) (pk : Fin N → PublicKey)
    (s : (GameState N × SimState N) × DigestGhost N) : ℝ≥0∞ :=
  F3 pReal qH (muN pk s.1.2.1.log s.2.frozen) (muV pk s.1.2.1.log s.2.frozen) s.1.1.hashes

open Classical in
theorem muF1_step {qH : ℕ} {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (t : (UWorld + SignSpec N).Domain) (s : (GameState N × SimState N) × DigestGhost N)
    (h : GInv qH pk s) :
    ∑' r, Pr{let a ← (ghostImpl qH pk t).run s}[a = r] * muF1 pk r.2 ≤
      muF1 pk s + Sum.elim (muACost qH pk) (fun _ _ => 0) t s := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases t with w | req
  · -- World query: `preBad` and `frozen` are unchanged; only `muOpenΦ` can change on fresh digest query.
    rcases w with n | x
    · refine le_trans (le_of_eq ?_) le_self_add
      refine tsum_eq_of_support _ _ _ fun r hr => ?_
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk,
        StateT.run_lift] at hlazy
      rw [support_map, Set.mem_image] at hlazy
      obtain ⟨⟨⟨a, g1⟩, z1⟩, hq, heq⟩ := hlazy
      obtain ⟨_, hgz⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨_, z2⟩, hsamp, hq⟩ := hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          lazySample (builder N).graph n := by
        rw [simulateQ_spec_query]; exact gameLazy_sample n
      rw [hq', lazySample_run, support_map, Set.mem_image] at hsamp
      obtain ⟨_, _, hz2⟩ := hsamp
      obtain ⟨_, rfl⟩ := Prod.mk.inj hz2
      rfl
    · by_cases hc : g.hashes < qH ∧ z.1.log x = none
      · cases hdec : decodeKey pk x with
        | none =>
          refine le_trans (le_of_eq ?_) le_self_add
          refine tsum_eq_of_support _ _ _ fun r hr => ?_
          dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
          rw [mem_support_bind_iff] at hr
          obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
          rw [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
            simp [ghostWorldUpdate, hdec]
          dsimp only [ghostImplUpdate]
          rw [hgs]
          dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
          rw [ite_eq_left hc.1, simulateQ_map, StateT.run_map, Functor.map_map, support_map,
            Set.mem_image] at hlazy
          obtain ⟨⟨out, z2⟩, hhash, heq⟩ := hlazy
          obtain ⟨_, hgz⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq'] at hhash
          have hz2_log : z2.1.log = Function.update z.1.log x (some out) := by
            obtain ⟨s_, hs_⟩ := z
            dsimp only at hc
            rw [lazyHash_run, hc.2] at hhash
            cases hfind : findL hs_.known ((builder N).graph.claims x) with
            | none =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
            | some b =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
          unfold muF1 muOpenΦ
          dsimp only
          rw [hz2_log]
          refine congrArg (N₂ * N₂ * (if gs.preBad = true then 1 else 0) + N₂ * ·) ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
          by_cases hfr : gs.frozen u e = none
          · rw [ite_eq_left hfr, ite_eq_left hfr]
            exact (mu_update_non_digest z.1.log gs.frozen hdec out u e).2.2.2.1
          · rw [ite_eq_right hfr, ite_eq_right hfr]
        | some p =>
          obtain ⟨u₀, e₀, m₀, r₀⟩ := p
          have hx_eq := decodeKey_eq_some hdec
          have hdig : IsAnyDigestInput x := ⟨r₀, (pk u₀).parameter, (pk u₀).root, m₀, e₀, hx_eq⟩
          change ∑' r, Pr{let a ← (ghostWorld qH pk (.inr x)).run ((g, z), gs)}[a = r] *
            muF1 pk r.2 ≤ _
          rw [expect_ghostWorld_fresh_digest h.linv.fresh hc.1 hc.2 hdig]
          have hpre_eq : ∀ out : Rng,
              (ghostWorldUpdate qH pk (.inr x) (g, z) out
                ({ g with hashes := g.hashes + 1 },
                 ({ z.1 with log := Function.update z.1.log x (some out) },
                  { z.2 with base := z.2.base.cacheQuery x out })) gs).preBad = gs.preBad ∧
              (ghostWorldUpdate qH pk (.inr x) (g, z) out
                ({ g with hashes := g.hashes + 1 },
                 ({ z.1 with log := Function.update z.1.log x (some out) },
                  { z.2 with base := z.2.base.cacheQuery x out })) gs).frozen = gs.frozen := by
            intro out
            dsimp only [ghostWorldUpdate]
            rw [ite_eq_left hc, hdec]; dsimp only
            cases gs.chosen u₀ e₀ with
            | none => exact ⟨rfl, rfl⟩
            | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
          have hstep : ∀ out : Rng,
              muF1 pk (({ g with hashes := g.hashes + 1 },
                ({ z.1 with log := Function.update z.1.log x (some out) },
                 { z.2 with base := z.2.base.cacheQuery x out })),
                ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs) =
              N₂ * N₂ * (if gs.preBad = true then 1 else 0) +
                N₂ * muOpenΦ pk (Function.update z.1.log x (some out)) gs.frozen := by
            intro out
            unfold muF1
            dsimp only
            rw [(hpre_eq out).1, (hpre_eq out).2]
          simp_rw [hstep]
          rw [average_add, average_const, average_const_mul]
          dsimp only [Sum.elim, muACost]
          rw [ite_eq_left hc, hdec]; dsimp only
          subst hx_eq
          by_cases hf0 : gs.frozen u₀ e₀ = none
          · rw [ite_eq_left hf0]
            have hΦ_split : ∀ out : Rng,
                muOpenΦ pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)) gs.frozen =
                Φ ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) (toSecOut out))
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀) +
                ((∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                    Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                      (toSecLeaf e) else 0) +
                 ∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                    Φ (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                      (toSecLeaf e) else 0) := by
              intro out
              unfold muOpenΦ
              rw [double_sum_eq_add_rest _ u₀ e₀, ite_eq_left hf0]
              have hs1 : (∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                  Φ (toHashCache (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)))
                    (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) =
                  (∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                  Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                    (toSecLeaf e) else 0) := by
                refine Finset.sum_congr rfl fun e he => ?_
                by_cases hf : gs.frozen u₀ e = none
                · rw [ite_eq_left hf, ite_eq_left hf]
                  exact (mu_update_other_ue hinj z.1.log gs.frozen
                    (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out).2.2.2.1
                · rw [ite_eq_right hf, ite_eq_right hf]
              have hs2 : (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                  Φ (toHashCache (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)))
                    (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) else 0) =
                  (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                  Φ (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                    (toSecLeaf e) else 0) := by
                refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                by_cases hf : gs.frozen u e = none
                · rw [ite_eq_left hf, ite_eq_left hf]
                  exact (mu_update_other_ue hinj z.1.log gs.frozen
                    (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out).2.2.2.1
                · rw [ite_eq_right hf, ite_eq_right hf]
              rw [hs1, hs2, toHashCache_update_partnerInput]
            simp_rw [hΦ_split]
            rw [average_add, average_const,
              average_toSecOut_eq_ex (fun u_out =>
                Φ ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) u_out)
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀))]
            have hnone_c : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) = none := by
              rw [toHashCache_partnerInput, hc.2]; rfl
            have hΦ_le := ex_Φ_le hnone_c
            have hΦ_old : muOpenΦ pk z.1.log gs.frozen =
                Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                  (toSecLeaf e₀) +
                ((∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                    Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                      (toSecLeaf e) else 0) +
                 ∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                    Φ (toHashCache z.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                      (toSecLeaf e) else 0) := by
              unfold muOpenΦ
              rw [double_sum_eq_add_rest _ u₀ e₀, ite_eq_left hf0]
            unfold muF1
            rw [add_assoc, hΦ_old]
            refine add_le_add le_rfl ?_
            calc N₂ * ((ex fun u_out =>
                    Φ ((toHashCache z.1.log).cacheQuery
                        (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                          (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) u_out)
                      (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)) +
                    _)
                ≤ N₂ * ((Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                      (toSecDigest (pk u₀).root) (toSecLeaf e₀) +
                    ((V (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀) : ℝ≥0∞) *
                      W (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀) +
                      H (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀)) * N₂⁻¹) + _) :=
                  mul_le_mul' le_rfl (add_le_add hΦ_le le_rfl)
              _ = N₂ * (Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                      (toSecDigest (pk u₀).root) (toSecLeaf e₀) + _) +
                    ((V (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀) : ℝ≥0∞) *
                      W (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀) +
                      H (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e₀)) := by
                  rw [add_right_comm, mul_add, mul_comm _ N₂⁻¹, ← mul_assoc, N_mul_inv, one_mul]
          · rw [ite_eq_right hf0, add_zero]
            have hΦ_eq : ∀ out : Rng,
                muOpenΦ pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)) gs.frozen =
                muOpenΦ pk z.1.log gs.frozen := by
              intro out
              unfold muOpenΦ
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              by_cases hue : (u, e) = (u₀, e₀)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
                rw [ite_eq_right hf0, ite_eq_right hf0]
              · by_cases hf : gs.frozen u e = none
                · rw [ite_eq_left hf, ite_eq_left hf]
                  exact (mu_update_other_ue hinj z.1.log gs.frozen hue out).2.2.2.1
                · rw [ite_eq_right hf, ite_eq_right hf]
            simp_rw [hΦ_eq]
            rw [average_const]
            rfl
      · -- Over budget or already cached: log, `preBad`, `frozen` all unchanged!
        refine le_trans (le_of_eq ?_) le_self_add
        refine tsum_eq_of_support _ _ _ fun r hr => ?_
        dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
          simp [ghostWorldUpdate, hc]
        dsimp only [ghostImplUpdate]
        rw [hgs]
        dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
        rw [support_map, Set.mem_image] at hlazy
        obtain ⟨⟨⟨a, g1⟩, z1⟩, hq, heq⟩ := hlazy
        obtain ⟨_, hgz⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
        by_cases hlt : g.hashes < qH
        · have hsome : z.1.log x ≠ none := fun hnone => hc ⟨hlt, hnone⟩
          obtain ⟨prev, hprev⟩ := Option.ne_none_iff_exists'.mp hsome
          rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hq
          obtain ⟨⟨_, z2⟩, hhash, hpair⟩ := hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq', lazyHash_run_logged (builder N).graph hprev, support_pure,
            Set.mem_singleton_iff] at hhash
          obtain ⟨_, rfl⟩ := Prod.mk.inj hhash
          rfl
        · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hq
          rfl
  · -- Signing query `(u₀, rq₀)`:
    simp only [Sum.elim_inr, add_zero]
    obtain ⟨u₀, rq₀⟩ := req
    cases hf0 : gs.frozen u₀ rq₀.leafIndex with
    | some C0 =>
      -- Already signed: `gs` unchanged, and `muOpenΦ` unchanged (all open `(u, e)` are `≠ (u₀, rq₀.leafIndex)`).
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨optSig, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      have hgs : ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs = gs := by
        unfold ghostSignUpdate; dsimp only; rw [hf0]
      dsimp only [ghostImplUpdate]
      rw [hgs]
      obtain ⟨_, _, _, hmono, hnew, _, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hlazy
      unfold muF1 muOpenΦ
      dsimp only
      refine congrArg (N₂ * N₂ * (if gs.preBad = true then 1 else 0) + N₂ * ·) ?_
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
      · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj hue
        subst u; subst e
        have hf0_ne : gs.frozen u₀ rq₀.leafIndex ≠ none := by rw [hf0]; simp
        rw [ite_eq_right hf0_ne, ite_eq_right hf0_ne]
      · by_cases hf : gs.frozen u e = none
        · rw [ite_eq_left hf, ite_eq_left hf]
          refine (potentials_of_agree_ue fun p => ?_).2.2.2
          rcases p with ⟨m, r_⟩
          have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
          have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
          rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
          cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
              (ofSecMsg m) e)) with
          | some y => rw [hmono _ _ hl0]
          | none =>
            cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                (ofSecMsg m) e)) with
            | none => rfl
            | some y =>
              exfalso
              obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
              obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
              exact hue (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
        · rw [ite_eq_right hf, ite_eq_right hf]
    | none =>
      have hnot_signed : ∀ rq opt, ((u₀, rq), opt) ∈ g.signed → rq.leafIndex ≠ rq₀.leafIndex :=
        (h.frozen_none_iff u₀ rq₀.leafIndex).mp hf0
      have hans_none : g.answer (u₀, rq₀) = none := by
        unfold GameState.answer
        cases hfind : g.signed.find? (fun entry => decide (entry.1 = (u₀, rq₀))) with
        | none => rfl
        | some entry =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨⟨u1, rq1⟩, opt1⟩ := entry
          dsimp only at hpred
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpred
          exact hnot_signed rq1 opt1 hmem rfl
      have hrand_none : z.2.known (partC (randNode u₀ rq₀.leafIndex rq₀.message) .lo) = none :=
        h.linv.noRand u₀ rq₀.leafIndex rq₀.message hans_none
      set U : ℝ≥0∞ := Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
        (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex)
      have hU_le : U ≤ muOpenΦ pk z.1.log gs.frozen := by
        unfold muOpenΦ
        rw [double_sum_eq_add_rest _ u₀ rq₀.leafIndex, ite_eq_left hf0]
        exact le_self_add
      have hU_top : U ≠ ⊤ := Φ_ne_top _ _ _ _
      dsimp only [ghostImpl, QueryImpl.extendState_apply]
      have hmap : ((lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) >>= fun x =>
          pure (x.1, (x.2, ghostImplUpdate qH pk (.inr (u₀, rq₀)) (g, z) x.1 x.2 gs))) =
          (fun r : Option Signature × GameState N × SimState N =>
            (r.1, (r.2, ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs))) <$>
          (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) := by
        simp [map_eq_bind_pure_comp, ghostImplUpdate]
      change ∑' r, Pr{let a ← ((lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) >>= fun x =>
          pure (x.1, (x.2, ghostImplUpdate qH pk (.inr (u₀, rq₀)) (g, z) x.1 x.2 gs)))}[a = r] * _ ≤ _
      rw [hmap, OracleComp.tsum_prEvent_map_mul]
      refine (tsum_le_add_mul_probEvent _ _
        (N₂ * N₂ * (if gs.preBad = true then 1 else 0) + N₂ * (muOpenΦ pk z.1.log gs.frozen - U))
        (N₂ * N₂)
        (fun r => ∃ rho, r.1.map Signature.randomizer = some rho ∧
          IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
            (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand rho))
        fun r hr => ?_).trans ?_
      · obtain ⟨_, _, _, hmono, hnew, _, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hr
        have hΦ_drop : muOpenΦ pk r.2.2.1.log
            (ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs).frozen =
            muOpenΦ pk z.1.log gs.frozen - U := by
          refine ENNReal.eq_sub_of_add_eq hU_top ?_
          have hfr' : (ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs).frozen =
              fun u' e' => if u' = u₀ ∧ e' = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u' e' := by
            unfold ghostSignUpdate; dsimp only; rw [hf0]; cases r.1 <;> rfl
          unfold muOpenΦ
          rw [hfr', double_sum_eq_add_rest _ u₀ rq₀.leafIndex,
            double_sum_eq_add_rest _ u₀ rq₀.leafIndex, ite_eq_left hf0,
            ite_eq_right (by simp), zero_add, add_comm]
          have hs1 : (∑ e ∈ Finset.univ.erase rq₀.leafIndex,
              if (if u₀ = u₀ ∧ e = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u₀ e) = none then
                Φ (toHashCache r.2.2.1.log) (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) =
              (∑ e ∈ Finset.univ.erase rq₀.leafIndex, if gs.frozen u₀ e = none then
                Φ (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : ¬(u₀ = u₀ ∧ e = rq₀.leafIndex) := fun h => (Finset.mem_erase.mp he).1 h.2
            rw [ite_eq_right hne]
            by_cases hf : gs.frozen u₀ e = none
            · rw [ite_eq_left hf, ite_eq_left hf]
              refine (potentials_of_agree_ue fun p => ?_).2.2.2
              rcases p with ⟨m, r_⟩
              have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
              have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
              rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
              cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u₀).parameter
                  (pk u₀).root (ofSecMsg m) e)) with
              | some y => rw [hmono _ _ hl0]
              | none =>
                cases hl1 : r.2.2.1.log (.inl (digestInput (ofSecRand r_) (pk u₀).parameter
                    (pk u₀).root (ofSecMsg m) e)) with
                | none => rfl
                | some y =>
                  exfalso
                  obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                  obtain ⟨_, _, _, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
                  exact (Finset.mem_erase.mp he).1 he_eq
            · rw [ite_eq_right hf, ite_eq_right hf]
          have hs2 : (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
              if (if u = u₀ ∧ e = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u e) = none then
                Φ (toHashCache r.2.2.1.log) (toSecParam (pk u).parameter)
                  (toSecDigest (pk u).root) (toSecLeaf e) else 0) =
              (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                Φ (toHashCache z.1.log) (toSecParam (pk u).parameter)
                  (toSecDigest (pk u).root) (toSecLeaf e) else 0) := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
            have hne : ¬(u = u₀ ∧ e = rq₀.leafIndex) := fun h => (Finset.mem_erase.mp hu).1 h.1
            rw [ite_eq_right hne]
            by_cases hf : gs.frozen u e = none
            · rw [ite_eq_left hf, ite_eq_left hf]
              refine (potentials_of_agree_ue fun p => ?_).2.2.2
              rcases p with ⟨m, r_⟩
              have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
              have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
              rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
              cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter
                  (pk u).root (ofSecMsg m) e)) with
              | some y => rw [hmono _ _ hl0]
              | none =>
                cases hl1 : r.2.2.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter
                    (pk u).root (ofSecMsg m) e)) with
                | none => rfl
                | some y =>
                  exfalso
                  obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                  obtain ⟨_, hP, hrt, _, _⟩ := digestInput_inj (Sum.inl.inj hx)
                  exact (Finset.mem_erase.mp hu).1 (hinj (publicKey_ext hrt hP))
            · rw [ite_eq_right hf, ite_eq_right hf]
          rw [hs1, hs2]
        unfold muF1
        dsimp only
        rw [hΦ_drop, add_right_comm]
        refine add_le_add ?_ le_rfl
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        simp only [ghostSignUpdate, hf0]
        cases hopt : r.1 with
        | none =>
          dsimp only
          exact le_self_add
        | some sig =>
          dsimp only
          by_cases hp : IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
              (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand sig.randomizer)
          · have hex : ∃ rho, (some sig).map Signature.randomizer = some rho ∧
                IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand rho) :=
              ⟨sig.randomizer, rfl, hp⟩
            rw [ite_eq_left hex]
            simp only [hp, decide_true, Bool.or_true, ↓reduceIte]
            cases gs.preBad <;> simp
          · simp only [hp, decide_false, Bool.or_false]
            exact le_self_add
      · have hpr : Pr{let r ← (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z)}[
            ∃ rho, r.1.map Signature.randomizer = some rho ∧
              IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand rho)] ≤
            U * N₂⁻¹ := by
          refine (prEvent_lazyImpl_sign_le_otsScan hans_none
            (fun opt _ => ∃ rho, opt = some rho ∧
              IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand rho))
            (by simp)).trans
            ((prEvent_mono_of_support _ _ _ fun r _ hr => ?_).trans
              (prEvent_askBase_otsScan_partnered_le hrand_none h.linv.fresh))
          obtain ⟨rho, hopt, hp⟩ := hr
          cases hr1 : r.1 with
          | none => rw [hr1] at hopt; simp at hopt
          | some rw_ =>
            rw [hr1] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt
            exact ⟨rho, rw_.2, by rw [← hopt], hp⟩
        unfold muF1
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        calc N₂ * (muOpenΦ pk z.1.log gs.frozen - U) + N₂ * N₂ *
              Pr{let r ← (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z)}[
                ∃ rho, r.1.map Signature.randomizer = some rho ∧
                  IsPartnered (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex) (toSecMsg rq₀.message, toSecRand rho)]
            ≤ N₂ * (muOpenΦ pk z.1.log gs.frozen - U) + N₂ * N₂ * (U * N₂⁻¹) :=
              add_le_add le_rfl (mul_le_mul' le_rfl hpr)
          _ = N₂ * (muOpenΦ pk z.1.log gs.frozen - U) + N₂ * U := by
              rw [N_mul_N_mul_inv]
          _ = N₂ * muOpenΦ pk z.1.log gs.frozen := by
              rw [← mul_add, tsub_add_cancel_of_le hU_le]

open Classical in
theorem muF2_step {qH : ℕ} {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (t : (UWorld + SignSpec N).Domain) (s : (GameState N × SimState N) × DigestGhost N)
    (h : GInv qH pk s) :
    muF2 pk s + landing * Sum.elim (muACost qH pk) (fun _ _ => 0) t s ≤
      ∑' r, Pr{let a ← (ghostImpl qH pk t).run s}[a = r] * muF2 pk r.2 := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases t with w | req
  · rcases w with n | x
    · simp only [Sum.elim_inl, muACost, mul_zero, add_zero]
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_).symm
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨_, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk,
        StateT.run_lift] at hlazy
      rw [support_map, Set.mem_image] at hlazy
      obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
      obtain ⟨_, hgz⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨_, z2⟩, hsamp, hq⟩ := hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          lazySample (builder N).graph n := by
        rw [simulateQ_spec_query]; exact gameLazy_sample n
      rw [hq', lazySample_run, support_map, Set.mem_image] at hsamp
      obtain ⟨_, _, hz2⟩ := hsamp
      obtain ⟨_, rfl⟩ := Prod.mk.inj hz2
      rfl
    · by_cases hc : g.hashes < qH ∧ z.1.log x = none
      · cases hdec : decodeKey pk x with
        | none =>
          simp only [Sum.elim_inl, muACost, ite_eq_left hc, hdec, mul_zero, add_zero]
          refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_).symm
          dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
          rw [mem_support_bind_iff] at hr
          obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
          rw [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
            simp [ghostWorldUpdate, hdec]
          dsimp only [ghostImplUpdate]; rw [hgs]
          dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
          rw [ite_eq_left hc.1, simulateQ_map, StateT.run_map, Functor.map_map, support_map,
            Set.mem_image] at hlazy
          obtain ⟨⟨out, z2⟩, hhash, heq⟩ := hlazy
          obtain ⟨_, hgz⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq'] at hhash
          have hz2_log : z2.1.log = Function.update z.1.log x (some out) := by
            obtain ⟨s_, hs_⟩ := z
            dsimp only at hc
            rw [lazyHash_run, hc.2] at hhash
            cases hfind : findL hs_.known ((builder N).graph.claims x) with
            | none =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
            | some b =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
          unfold muF2 muHV; dsimp only; rw [hz2_log]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
          have hne := mu_update_non_digest z.1.log gs.frozen hdec out u e
          rw [hne.2.1, hne.2.2.1]
        | some p =>
          obtain ⟨u₀, e₀, m₀, r₀⟩ := p
          have hx_eq := decodeKey_eq_some hdec
          have hdig : IsAnyDigestInput x := ⟨r₀, (pk u₀).parameter, (pk u₀).root, m₀, e₀, hx_eq⟩
          change _ ≤ ∑' r, Pr{let a ← (ghostWorld qH pk (.inr x)).run ((g, z), gs)}[a = r] *
            muF2 pk r.2
          rw [expect_ghostWorld_fresh_digest h.linv.fresh hc.1 hc.2 hdig]
          have hfr_eq : ∀ out : Rng,
              (ghostWorldUpdate qH pk (.inr x) (g, z) out
                ({ g with hashes := g.hashes + 1 },
                 ({ z.1 with log := Function.update z.1.log x (some out) },
                  { z.2 with base := z.2.base.cacheQuery x out })) gs).frozen = gs.frozen := by
            intro out
            dsimp only [ghostWorldUpdate]
            rw [ite_eq_left hc, hdec]; dsimp only
            cases gs.chosen u₀ e₀ with
            | none => rfl
            | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> rfl
          have hstep : ∀ out : Rng,
              muF2 pk (({ g with hashes := g.hashes + 1 },
                ({ z.1 with log := Function.update z.1.log x (some out) },
                 { z.2 with base := z.2.base.cacheQuery x out })),
                ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs) =
              muHV pk (Function.update z.1.log x (some out)) gs.frozen := by
            intro out; unfold muF2; dsimp only; rw [hfr_eq out]
          simp_rw [hstep]
          dsimp only [Sum.elim, muACost]
          rw [ite_eq_left hc, hdec]; dsimp only
          subst hx_eq
          by_cases hf0 : gs.frozen u₀ e₀ = none
          · rw [ite_eq_left hf0]
            have hHV_split : ∀ out : Rng,
                muHV pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)) gs.frozen =
                (V ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) (toSecOut out))
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀) : ℝ≥0∞) *
                H ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) (toSecOut out))
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀) +
                ((∑ e ∈ Finset.univ.erase e₀,
                    (V (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e) : ℝ≥0∞) *
                      H (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e)) +
                 ∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                    (V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                        (toSecDigest (pk u).root) (toSecLeaf e) : ℝ≥0∞) *
                      H (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                        (toSecDigest (pk u).root) (toSecLeaf e)) := by
              intro out
              unfold muHV
              rw [double_sum_eq_add_rest _ u₀ e₀, frozenCache_none _ _ hf0,
                toHashCache_update_partnerInput]
              have hs1 : (∑ e ∈ Finset.univ.erase e₀,
                  (V (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u₀ e) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                    (toSecLeaf e) : ℝ≥0∞) *
                  H (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u₀ e) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                    (toSecLeaf e)) =
                  (∑ e ∈ Finset.univ.erase e₀,
                  (V (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf e) : ℝ≥0∞) *
                  H (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf e)) := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hoth := mu_update_other_ue hinj z.1.log gs.frozen
                  (u₀ := u₀) (e₀ := e₀) (m₀ := m₀) (r₀ := r₀) (u := u₀) (e := e)
                  (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out
                rw [hoth.2.1, hoth.2.2.1]
              have hs2 : (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                  (V (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                    (toSecLeaf e) : ℝ≥0∞) *
                  H (frozenCache (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                    (toSecLeaf e)) =
                  (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                  (V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                    (toSecDigest (pk u).root) (toSecLeaf e) : ℝ≥0∞) *
                  H (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                    (toSecDigest (pk u).root) (toSecLeaf e)) := by
                refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                have hoth := mu_update_other_ue hinj z.1.log gs.frozen
                  (u₀ := u₀) (e₀ := e₀) (m₀ := m₀) (r₀ := r₀) (u := u) (e := e)
                  (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out
                rw [hoth.2.1, hoth.2.2.1]
              rw [hs1, hs2]
            simp_rw [hHV_split]
            rw [average_add, average_const,
              average_toSecOut_eq_ex (fun u_out =>
                (V ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) u_out)
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀) : ℝ≥0∞) *
                H ((toHashCache z.1.log).cacheQuery
                    (input (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀)
                      (toSecMsg m₀, toSecRand r₀)) u_out)
                  (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e₀))]
            have hnone_c : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) = none := by
              rw [toHashCache_partnerInput, hc.2]; rfl
            have hex_ge := ex_V_mul_H hnone_c
            unfold muF2 muHV
            rw [double_sum_eq_add_rest _ u₀ e₀, frozenCache_none _ _ hf0, add_right_comm]
            refine add_le_add ?_ le_rfl
            rw [add_comm (H _ _ _ _)] at hex_ge
            exact hex_ge
          · rw [ite_eq_right hf0, mul_zero, add_zero]
            have hHV_eq : ∀ out : Rng,
                muHV pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)) gs.frozen =
                muHV pk z.1.log gs.frozen := by
              intro out
              unfold muHV
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              by_cases hue : (u, e) = (u₀, e₀)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
                obtain ⟨C0, hC0⟩ := Option.ne_none_iff_exists'.mp hf0
                rw [frozenCache_some _ _ hC0, frozenCache_some _ _ hC0]
              · have hoth := mu_update_other_ue hinj z.1.log gs.frozen (m₀ := m₀) (r₀ := r₀) hue out
                rw [hoth.2.1, hoth.2.2.1]
            simp_rw [hHV_eq]
            rw [average_const]
            rfl
      · simp only [Sum.elim_inl, muACost, ite_eq_right hc, mul_zero, add_zero]
        refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_).symm
        dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
          simp [ghostWorldUpdate, hc]
        dsimp only [ghostImplUpdate]; rw [hgs]
        dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
        rw [support_map, Set.mem_image] at hlazy
        obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
        obtain ⟨_, hgz⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
        by_cases hlt : g.hashes < qH
        · have hsome : z.1.log x ≠ none := fun hnone => hc ⟨hlt, hnone⟩
          obtain ⟨prev, hprev⟩ := Option.ne_none_iff_exists'.mp hsome
          rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hq
          obtain ⟨⟨_, _⟩, hhash, hpair⟩ := hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq', lazyHash_run_logged (builder N).graph hprev, support_pure,
            Set.mem_singleton_iff] at hhash
          obtain ⟨_, rfl⟩ := Prod.mk.inj hhash
          rfl
        · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hq
          rfl
  · -- Signing query: `muHV` is completely invariant (frozen at `(u₀, e₀)`, untouched elsewhere).
    simp only [Sum.elim_inr, mul_zero, add_zero]
    obtain ⟨u₀, rq₀⟩ := req
    refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_).symm
    dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨optSig, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨_, _, _, hmono, hnew, _, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hlazy
    unfold muF2 muHV; dsimp only [ghostImplUpdate]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
    · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj hue
      subst u; subst e
      cases hf0 : gs.frozen u₀ rq₀.leafIndex with
      | some C0 =>
        have hgs : ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs = gs := by
          unfold ghostSignUpdate; dsimp only; rw [hf0]
        rw [hgs, frozenCache_some _ _ hf0, frozenCache_some _ _ hf0]
      | none =>
        have hf1 : (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u₀ rq₀.leafIndex =
            some (toHashCache z.1.log) := by
          unfold ghostSignUpdate; dsimp only; rw [hf0]; cases optSig <;> simp
        rw [frozenCache_some _ _ hf1, frozenCache_none _ _ hf0]
    · have hf1 : (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u e =
          gs.frozen u e := by
        unfold ghostSignUpdate; dsimp only
        cases gs.frozen u₀ rq₀.leafIndex with
        | some _ => rfl
        | none =>
          cases optSig <;> dsimp only <;> exact ite_eq_right (fun h => hue (Prod.ext h.1 h.2))
      unfold frozenCache
      rw [hf1]
      cases hf : gs.frozen u e with
      | some C1 => rfl
      | none =>
        dsimp only [Option.getD]
        have hag := potentials_of_agree_ue (P := toSecParam (pk u).parameter)
          (root := toSecDigest (pk u).root) (e := toSecLeaf e)
          (c₁ := toHashCache z'.1.log) (c₂ := toHashCache z.1.log) fun p => by
            rcases p with ⟨m, r_⟩
            have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
            have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
            rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
            cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                (ofSecMsg m) e)) with
            | some y => rw [hmono _ _ hl0]
            | none =>
              cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                  (ofSecMsg m) e)) with
              | none => rfl
              | some y =>
                exfalso
                obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
                exact hue (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
        rw [hag.2.1, hag.2.2.1]

open Classical in
theorem muF3_step {qH : ℕ} (hqH : qH ≤ 2 ^ 159) {pk : Fin N → PublicKey}
    (hinj : Function.Injective pk) (t : (UWorld + SignSpec N).Domain)
    (s : (GameState N × SimState N) × DigestGhost N) (h : GInv qH pk s) :
    ∑' r, Pr{let a ← (ghostImpl qH pk t).run s}[a = r] * muF3 qH pk r.2 ≤
      muF3 qH pk s +
        ENNReal.ofReal (momentA pReal qH) * Sum.elim (openCost qH pk) (fun _ _ => 0) t s := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases t with w | req
  · rcases w with n | x
    · simp only [Sum.elim_inl, openCost, mul_zero, add_zero]
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨_, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk,
        StateT.run_lift] at hlazy
      rw [support_map, Set.mem_image] at hlazy
      obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
      obtain ⟨_, hgz⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨_, z2⟩, hsamp, hq⟩ := hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          lazySample (builder N).graph n := by
        rw [simulateQ_spec_query]; exact gameLazy_sample n
      rw [hq', lazySample_run, support_map, Set.mem_image] at hsamp
      obtain ⟨_, _, hz2⟩ := hsamp
      obtain ⟨_, rfl⟩ := Prod.mk.inj hz2
      rfl
    · by_cases hlt : g.hashes < qH
      · cases hxl : z.1.log x with
        | some prev =>
          have hopen0 : openCost qH pk (.inr x) ((g, z), gs) = 0 := by simp [openCost, hxl]
          simp only [Sum.elim_inl, hopen0, mul_zero, add_zero]
          refine tsum_le_of_support _ _ _ fun r hr => ?_
          dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
          rw [mem_support_bind_iff] at hr
          obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
          rw [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
            simp [ghostWorldUpdate, hxl]
          dsimp only [ghostImplUpdate]; rw [hgs]
          dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
          rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, Functor.map_map, support_map,
            Set.mem_image] at hlazy
          obtain ⟨⟨_, z2⟩, hhash, heq⟩ := hlazy
          obtain ⟨_, hgz⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq', lazyHash_run_logged (builder N).graph hxl, support_pure,
            Set.mem_singleton_iff] at hhash
          obtain ⟨_, rfl⟩ := Prod.mk.inj hhash
          unfold muF3; dsimp only
          exact F3_budget hlt
        | none =>
          cases hdec : decodeKey pk x with
          | none =>
            have hopen0 : openCost qH pk (.inr x) ((g, z), gs) = 0 := by
              simp only [openCost, hlt, hxl, hdec, and_self, ↓reduceIte]
            simp only [Sum.elim_inl, hopen0, mul_zero, add_zero]
            refine tsum_le_of_support _ _ _ fun r hr => ?_
            dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
            rw [mem_support_bind_iff] at hr
            obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
            rw [support_pure, Set.mem_singleton_iff] at hr
            subst hr
            have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
              simp [ghostWorldUpdate, hdec]
            dsimp only [ghostImplUpdate]; rw [hgs]
            dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
            rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, Functor.map_map, support_map,
              Set.mem_image] at hlazy
            obtain ⟨⟨out, z2⟩, hhash, heq⟩ := hlazy
            obtain ⟨_, hgz⟩ := Prod.mk.inj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
            have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
                lazyHash (builder N).graph x := by
              rw [simulateQ_spec_query]; exact gameLazy_hash x
            rw [hq'] at hhash
            have hz2_log : z2.1.log = Function.update z.1.log x (some out) := by
              obtain ⟨s_, hs_⟩ := z
              dsimp only at hxl
              rw [lazyHash_run, hxl] at hhash
              cases hfind : findL hs_.known ((builder N).graph.claims x) with
              | none =>
                rw [hfind, support_map, Set.mem_image] at hhash
                obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
              | some b =>
                rw [hfind, support_map, Set.mem_image] at hhash
                obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
            unfold muF3; dsimp only; rw [hz2_log]
            have hn_eq : muN pk (Function.update z.1.log x (some out)) gs.frozen =
                muN pk z.1.log gs.frozen := by
              unfold muN; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              exact (mu_update_non_digest z.1.log gs.frozen hdec out u e).1
            have hv_eq : muV pk (Function.update z.1.log x (some out)) gs.frozen =
                muV pk z.1.log gs.frozen := by
              unfold muV; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              exact (mu_update_non_digest z.1.log gs.frozen hdec out u e).2.1
            rw [hn_eq, hv_eq]
            exact F3_budget hlt
          | some p =>
            obtain ⟨u₀, e₀, m₀, r₀⟩ := p
            have hx_eq := decodeKey_eq_some hdec
            have hdig : IsAnyDigestInput x := ⟨r₀, (pk u₀).parameter, (pk u₀).root, m₀, e₀, hx_eq⟩
            change ∑' r, Pr{let a ← (ghostWorld qH pk (.inr x)).run ((g, z), gs)}[a = r] *
              muF3 qH pk r.2 ≤ _
            rw [expect_ghostWorld_fresh_digest h.linv.fresh hlt hxl hdig]
            have hfr_eq : ∀ out : Rng,
                (ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs).frozen = gs.frozen := by
              intro out; dsimp only [ghostWorldUpdate]
              rw [ite_eq_left ⟨hlt, hxl⟩, hdec]; dsimp only
              cases gs.chosen u₀ e₀ with
              | none => rfl
              | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> rfl
            have hstep : ∀ out : Rng,
                muF3 qH pk (({ g with hashes := g.hashes + 1 },
                  ({ z.1 with log := Function.update z.1.log x (some out) },
                   { z.2 with base := z.2.base.cacheQuery x out })),
                  ghostWorldUpdate qH pk (.inr x) (g, z) out
                    ({ g with hashes := g.hashes + 1 },
                     ({ z.1 with log := Function.update z.1.log x (some out) },
                      { z.2 with base := z.2.base.cacheQuery x out })) gs) =
                F3 pReal qH (muN pk (Function.update z.1.log x (some out)) gs.frozen)
                  (muV pk (Function.update z.1.log x (some out)) gs.frozen) (g.hashes + 1) := by
              intro out; unfold muF3; dsimp only; rw [hfr_eq out]
            simp_rw [hstep]
            dsimp only [Sum.elim, openCost]
            rw [ite_eq_left ⟨hlt, hxl⟩, hdec]; dsimp only
            subst hx_eq
            by_cases hf0 : gs.frozen u₀ e₀ = none
            · rw [ite_eq_left hf0, mul_one]
              have hnone_c : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                  (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) = none := by
                rw [toHashCache_partnerInput, hxl]; rfl
              have hNV : ∀ out : Rng,
                  muN pk (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen = muN pk z.1.log gs.frozen + 1 ∧
                  muV pk (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen = muV pk z.1.log gs.frozen +
                      if outcome (toSecOut out) = .hit then 1 else 0 := by
                intro out
                constructor
                · unfold muN
                  rw [double_sum_eq_add_rest _ u₀ e₀, double_sum_eq_add_rest _ u₀ e₀,
                    frozenCache_none _ _ hf0, frozenCache_none _ _ hf0,
                    toHashCache_update_partnerInput, C_cacheQuery hnone_c (toSecOut out)]
                  have hrest :
                      (∑ e ∈ Finset.univ.erase e₀,
                        C (frozenCache (Function.update z.1.log
                            (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                          gs.frozen u₀ e) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                          (toSecLeaf e)) +
                      (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                        C (frozenCache (Function.update z.1.log
                            (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                          gs.frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                          (toSecLeaf e)) =
                      (∑ e ∈ Finset.univ.erase e₀,
                        C (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                          (toSecDigest (pk u₀).root) (toSecLeaf e)) +
                      (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                        C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                          (toSecDigest (pk u).root) (toSecLeaf e)) := by
                    refine congrArg₂ (· + ·) ?_ ?_
                    · refine Finset.sum_congr rfl fun e he => ?_
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out).1
                    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out).1
                  rw [hrest]; omega
                · unfold muV
                  rw [double_sum_eq_add_rest _ u₀ e₀, double_sum_eq_add_rest _ u₀ e₀,
                    frozenCache_none _ _ hf0, frozenCache_none _ _ hf0,
                    toHashCache_update_partnerInput, V_cacheQuery_nat hnone_c (toSecOut out)]
                  have hrest :
                      (∑ e ∈ Finset.univ.erase e₀,
                        V (frozenCache (Function.update z.1.log
                            (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                          gs.frozen u₀ e) (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root)
                          (toSecLeaf e)) +
                      (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                        V (frozenCache (Function.update z.1.log
                            (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                          gs.frozen u e) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
                          (toSecLeaf e)) =
                      (∑ e ∈ Finset.univ.erase e₀,
                        V (frozenCache z.1.log gs.frozen u₀ e) (toSecParam (pk u₀).parameter)
                          (toSecDigest (pk u₀).root) (toSecLeaf e)) +
                      (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
                          (toSecDigest (pk u).root) (toSecLeaf e)) := by
                    refine congrArg₂ (· + ·) ?_ ?_
                    · refine Finset.sum_congr rfl fun e he => ?_
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out).2.1
                    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out).2.1
                  rw [hrest]; omega
              have hfun : (fun out : Rng =>
                  F3 pReal qH (muN pk (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                      gs.frozen)
                    (muV pk (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                      gs.frozen) (g.hashes + 1)) =
                  fun out : Rng =>
                    (fun st : leanXMSS.Transfer.LoopWalk.St =>
                      F3 pReal qH (muN pk z.1.log gs.frozen + 1)
                        (muV pk z.1.log gs.frozen + if st = .hit then 1 else 0) (g.hashes + 1))
                      (outcome (toSecOut out)) :=
                funext fun out => by rw [(hNV out).1, (hNV out).2]
              rw [hfun,
                average_toSecOut_eq_ex (fun u_out =>
                  (fun st : leanXMSS.Transfer.LoopWalk.St =>
                    F3 pReal qH (muN pk z.1.log gs.frozen + 1)
                      (muV pk z.1.log gs.frozen + if st = .hit then 1 else 0) (g.hashes + 1))
                    (outcome u_out)),
                ex_outcome (fun st : leanXMSS.Transfer.LoopWalk.St =>
                  F3 pReal qH (muN pk z.1.log gs.frozen + 1)
                    (muV pk z.1.log gs.frozen + if st = .hit then 1 else 0) (g.hashes + 1)),
                ite_eq_left (rfl : leanXMSS.Transfer.LoopWalk.St.hit = .hit),
                ite_eq_right (show ¬leanXMSS.Transfer.LoopWalk.St.miss = .hit by decide),
                add_zero, one_sub_landing, landing_eq_ofReal]
              exact F3_encoding pReal_ge pReal_le hqH h.nCount_le hlt
            · rw [ite_eq_right hf0, mul_zero, add_zero]
              have hNV_eq : ∀ out : Rng,
                  muN pk (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen = muN pk z.1.log gs.frozen ∧
                  muV pk (Function.update z.1.log
                    (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                    gs.frozen = muV pk z.1.log gs.frozen := by
                intro out
                obtain ⟨C0, hC0⟩ := Option.ne_none_iff_exists'.mp hf0
                constructor
                · unfold muN; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
                  by_cases hue : (u, e) = (u₀, e₀)
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
                    rw [frozenCache_some _ _ hC0, frozenCache_some _ _ hC0]
                  · exact (mu_update_other_ue hinj z.1.log gs.frozen hue out).1
                · unfold muV; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
                  by_cases hue : (u, e) = (u₀, e₀)
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
                    rw [frozenCache_some _ _ hC0, frozenCache_some _ _ hC0]
                  · exact (mu_update_other_ue hinj z.1.log gs.frozen hue out).2.1
              have hfun : (fun out : Rng =>
                  F3 pReal qH (muN pk (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                      gs.frozen)
                    (muV pk (Function.update z.1.log
                      (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                      gs.frozen) (g.hashes + 1)) =
                  fun _ => F3 pReal qH (muN pk z.1.log gs.frozen) (muV pk z.1.log gs.frozen)
                    (g.hashes + 1) :=
                funext fun out => by rw [(hNV_eq out).1, (hNV_eq out).2]
              rw [hfun, average_const]
              exact F3_budget hlt
      · -- Over budget: `g.hashes`, `z.1.log`, `gs` all unchanged.
        simp only [Sum.elim_inl, openCost, hlt, false_and, ↓reduceIte, mul_zero, add_zero]
        refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
        dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
          simp [ghostWorldUpdate, hlt]
        dsimp only [ghostImplUpdate]; rw [hgs]
        dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
        rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_map, Set.mem_image] at hlazy
        obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
        rw [support_pure, Set.mem_singleton_iff] at hq
        obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨_, hgz⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
        rfl
  · -- Signing query: `muN`, `muV`, and `g.hashes` are all invariant.
    simp only [Sum.elim_inr, mul_zero, add_zero]
    obtain ⟨u₀, rq₀⟩ := req
    refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
    dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨optSig, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨hhashes, _, _, hmono, hnew, _, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hlazy
    have hagree : ∀ u e,
        C (frozenCache z'.1.log (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u e)
          (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
        C (frozenCache z.1.log gs.frozen u e)
          (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) ∧
        V (frozenCache z'.1.log (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u e)
          (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) =
        V (frozenCache z.1.log gs.frozen u e)
          (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e) := by
      intro u e
      by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
      · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj hue
        subst u; subst e
        cases hf0 : gs.frozen u₀ rq₀.leafIndex with
        | some C0 =>
          have hgs : ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs = gs := by
            unfold ghostSignUpdate; dsimp only; rw [hf0]
          rw [hgs, frozenCache_some _ _ hf0, frozenCache_some _ _ hf0]
          exact ⟨rfl, rfl⟩
        | none =>
          have hf1 : (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u₀ rq₀.leafIndex =
              some (toHashCache z.1.log) := by
            unfold ghostSignUpdate; dsimp only; rw [hf0]; cases optSig <;> simp
          rw [frozenCache_some _ _ hf1, frozenCache_none _ _ hf0]
          exact ⟨rfl, rfl⟩
      · have hf1 : (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen u e =
            gs.frozen u e := by
          unfold ghostSignUpdate; dsimp only
          cases gs.frozen u₀ rq₀.leafIndex with
          | some _ => rfl
          | none =>
            cases optSig <;> dsimp only <;> exact ite_eq_right (fun h => hue (Prod.ext h.1 h.2))
        unfold frozenCache
        rw [hf1]
        cases hf : gs.frozen u e with
        | some C1 => exact ⟨rfl, rfl⟩
        | none =>
          dsimp only [Option.getD]
          have hag := potentials_of_agree_ue (P := toSecParam (pk u).parameter)
            (root := toSecDigest (pk u).root) (e := toSecLeaf e)
            (c₁ := toHashCache z'.1.log) (c₂ := toHashCache z.1.log) fun p => by
              rcases p with ⟨m, r_⟩
              have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
              have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
              rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
              cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                  (ofSecMsg m) e)) with
              | some y => rw [hmono _ _ hl0]
              | none =>
                cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                    (ofSecMsg m) e)) with
                | none => rfl
                | some y =>
                  exfalso
                  obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                  obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
                  exact hue (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
          exact ⟨hag.1, hag.2.1⟩
    unfold muF3; dsimp only [ghostImplUpdate]
    rw [hhashes]
    have hn_eq : muN pk z'.1.log (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen =
        muN pk z.1.log gs.frozen :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => (hagree u e).1
    have hv_eq : muV pk z'.1.log (ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs).frozen =
        muV pk z.1.log gs.frozen :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => (hagree u e).2
    rw [hn_eq, hv_eq]

/-- Multi-user mass bound: `landing * muHV ≤ landing² * muF3`. -/
theorem landing_mul_muHV_le (qH : ℕ) (pk : Fin N → PublicKey)
    (s : (GameState N × SimState N) × DigestGhost N) :
    landing * muF2 pk s ≤ landing ^ 2 * muF3 qH pk s := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  set n := muN pk z.1.log gs.frozen
  set v := muV pk z.1.log gs.frozen
  have h1 : landing * muHV pk z.1.log gs.frozen ≤
      landing * ((∑ u : Fin N, ∑ e : LeafIndex,
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) *
        C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) : ℕ) : ℝ≥0∞) +
      (1 - landing) * ((∑ u : Fin N, ∑ e : LeafIndex,
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) *
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) : ℕ) : ℝ≥0∞) := by
    unfold muHV
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    calc landing * ((V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) : ℝ≥0∞) *
          H (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e))
        = (V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) : ℝ≥0∞) *
          (landing * H (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e)) := by ring
      _ ≤ (V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) : ℝ≥0∞) *
          (landing * C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) +
           V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) * (1 - landing)) :=
          mul_le_mul' le_rfl landing_mul_H_le
      _ = _ := by ring
  have hVC : (∑ u : Fin N, ∑ e : LeafIndex,
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) *
        C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e)) ≤ v * n := by
    have hC_le : ∀ u e, C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
        (toSecDigest (pk u).root) (toSecLeaf e) ≤ n := fun u e => by
      refine le_trans (Finset.single_le_sum (f := fun e' : LeafIndex =>
          C (frozenCache z.1.log gs.frozen u e') (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
        (Finset.single_le_sum (f := fun u' => ∑ e' : LeafIndex,
          C (frozenCache z.1.log gs.frozen u' e') (toSecParam (pk u').parameter)
            (toSecDigest (pk u').root) (toSecLeaf e')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
    calc ∑ u : Fin N, ∑ e : LeafIndex,
            V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e) *
            C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e)
        ≤ ∑ u : Fin N, ∑ e : LeafIndex,
            V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e) * n :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun e _ =>
            Nat.mul_le_mul_left _ (hC_le u e)
      _ = v * n := by simp_rw [← Finset.sum_mul]; rfl
  have hVV : (∑ u : Fin N, ∑ e : LeafIndex,
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e) *
        V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
          (toSecDigest (pk u).root) (toSecLeaf e)) ≤ v * v := by
    have hV_le : ∀ u e, V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
        (toSecDigest (pk u).root) (toSecLeaf e) ≤ v := fun u e => by
      refine le_trans (Finset.single_le_sum (f := fun e' : LeafIndex =>
          V (frozenCache z.1.log gs.frozen u e') (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
        (Finset.single_le_sum (f := fun u' => ∑ e' : LeafIndex,
          V (frozenCache z.1.log gs.frozen u' e') (toSecParam (pk u').parameter)
            (toSecDigest (pk u').root) (toSecLeaf e')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
    calc ∑ u : Fin N, ∑ e : LeafIndex,
            V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e) *
            V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e)
        ≤ ∑ u : Fin N, ∑ e : LeafIndex,
            V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
              (toSecDigest (pk u).root) (toSecLeaf e) * v :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun e _ =>
            Nat.mul_le_mul_left _ (hV_le u e)
      _ = v * v := by simp_rw [← Finset.sum_mul]; rfl
  unfold muF2 muF3
  refine h1.trans ?_
  calc landing * ((∑ u : Fin N, ∑ e : LeafIndex,
          V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) *
          C (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) : ℕ) : ℝ≥0∞) +
        (1 - landing) * ((∑ u : Fin N, ∑ e : LeafIndex,
          V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) *
          V (frozenCache z.1.log gs.frozen u e) (toSecParam (pk u).parameter)
            (toSecDigest (pk u).root) (toSecLeaf e) : ℕ) : ℝ≥0∞)
      ≤ landing * ((v * n : ℕ) : ℝ≥0∞) + (1 - landing) * ((v * v : ℕ) : ℝ≥0∞) := by gcongr
    _ = ENNReal.ofReal (pReal * v * n + (1 - pReal) * v ^ 2) := by
        rw [one_sub_landing, landing_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul pReal_pos.le, ← ENNReal.ofReal_mul (by linarith [pReal_le_one]),
          ← ENNReal.ofReal_add (mul_nonneg pReal_pos.le (Nat.cast_nonneg _))
            (mul_nonneg (by linarith [pReal_le_one]) (Nat.cast_nonneg _))]
        congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (pReal ^ 2) * F3 pReal qH n v g.hashes :=
        ofReal_le_F3 pReal_pos pReal_le_one n v g.hashes
    _ = landing ^ 2 * F3 pReal qH n v g.hashes := by
        rw [landing_eq_ofReal, ENNReal.ofReal_pow pReal_pos.le]

theorem preBad_adv_le {qH : ℕ} (hqH : qH < 2 ^ 159) (A : Main N) {pk : Fin N → PublicKey}
    (hinj : Function.Injective pk) {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hlog0 : z0.1.log = fun _ => none) :
    Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run (({}, z0), DigestGhost.init)}[
        r.2.2.preBad = true] ≤
      N₂⁻¹ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
        (A pk) (({}, z0), DigestGhost.init) := by
  set s0 : (GameState N × SimState N) × DigestGhost N := (({}, z0), DigestGhost.init)
  have hg0 : GInv qH pk s0 := ginv_init qH h0 hlog0
  have h1_0 : muF1 pk s0 = 0 := by
    unfold muF1 muOpenΦ
    simp only [s0, DigestGhost.init, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    have hΦ0 : (∑ u : Fin N, ∑ e : LeafIndex,
        Φ (toHashCache z0.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
          (toSecLeaf e)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun e _ => ?_
      rw [hlog0, toHashCache_empty]
      exact Φ_empty _ _ _
    rw [hΦ0, mul_zero]
  have h3_0 : muF3 qH pk s0 = 0 := by
    unfold muF3
    have hn0 : muN pk z0.1.log (DigestGhost.init (N := N)).frozen = 0 := by
      unfold muN; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun e _ => ?_
      rw [frozenCache_none _ _ rfl, hlog0, toHashCache_empty]
      exact C_empty _ _ _
    have hv0 : muV pk z0.1.log (DigestGhost.init (N := N)).frozen = 0 := by
      unfold muV; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun e _ => ?_
      rw [frozenCache_none _ _ rfl, hlog0, toHashCache_empty]
      exact V_empty _ _ _
    dsimp only [s0]
    rw [hn0, hv0]
    exact F3_zero pReal qH
  have hf1 := expectedFinal_le (ghostImpl qH pk) (GInv.implStep hinj) (muF1 pk)
    (Sum.elim (muACost qH pk) fun _ _ => 0) (muF1_step hinj) (A pk) s0 hg0
  rw [h1_0, zero_add] at hf1
  have hf2 := expectedFinal_ge (ghostImpl qH pk) (GInv.implStep hinj) (muF2 pk)
    (fun t s => landing * Sum.elim (muACost qH pk) (fun _ _ => 0) t s) (muF2_step hinj) (A pk) s0 hg0
  rw [expectedSimulatedCost_const_mul] at hf2
  have hf3 := expectedFinal_le (ghostImpl qH pk) (GInv.implStep hinj) (muF3 qH pk)
    (fun t s => ENNReal.ofReal (momentA pReal qH) * Sum.elim (openCost qH pk) (fun _ _ => 0) t s)
    (muF3_step (Nat.le_of_lt hqH) hinj) (A pk) s0 hg0
  rw [h3_0, zero_add, expectedSimulatedCost_const_mul] at hf3
  have hcost_le : expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (muACost qH pk) fun _ _ => 0)
      (A pk) s0 ≤
      ENNReal.ofReal (momentA pReal qH) *
        expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
          (A pk) s0 := by
    have hmul : landing ^ 2 * expectedSimulatedCost (ghostImpl qH pk)
        (Sum.elim (muACost qH pk) fun _ _ => 0) (A pk) s0 ≤
        landing ^ 2 * (ENNReal.ofReal (momentA pReal qH) *
          expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
            (A pk) s0) := by
      calc landing ^ 2 * expectedSimulatedCost (ghostImpl qH pk)
              (Sum.elim (muACost qH pk) fun _ _ => 0) (A pk) s0
          = landing * (landing * expectedSimulatedCost (ghostImpl qH pk)
              (Sum.elim (muACost qH pk) fun _ _ => 0) (A pk) s0) := by rw [sq, mul_assoc]
        _ ≤ landing * expectedFinal (ghostImpl qH pk) (muF2 pk) (A pk) s0 :=
            mul_le_mul' le_rfl (le_trans le_add_self hf2)
        _ = ∑' r, Pr{let a ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[a = r] *
              (landing * muF2 pk r.2) := by
            unfold expectedFinal
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun r => (mul_left_comm _ _ _).symm
        _ ≤ ∑' r, Pr{let a ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[a = r] *
              (landing ^ 2 * muF3 qH pk r.2) :=
            tsum_le_tsum fun r => mul_le_mul' le_rfl (landing_mul_muHV_le qH pk r.2)
        _ = landing ^ 2 * expectedFinal (ghostImpl qH pk) (muF3 qH pk) (A pk) s0 := by
            unfold expectedFinal
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun r => mul_left_comm _ _ _
        _ ≤ landing ^ 2 * (ENNReal.ofReal (momentA pReal qH) *
              expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
                (A pk) s0) :=
            mul_le_mul' le_rfl hf3
    have hl2_ne0 : landing ^ 2 ≠ 0 := pow_ne_zero 2 landing_ne_zero
    have hl2_top : landing ^ 2 ≠ ⊤ := ENNReal.pow_ne_top landing_ne_top
    have hinv_l2 : (landing ^ 2)⁻¹ * landing ^ 2 = 1 := by
      rw [mul_comm, ENNReal.mul_inv_cancel hl2_ne0 hl2_top]
    calc expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (muACost qH pk) fun _ _ => 0) (A pk) s0
        = (landing ^ 2)⁻¹ * (landing ^ 2 * expectedSimulatedCost (ghostImpl qH pk)
            (Sum.elim (muACost qH pk) fun _ _ => 0) (A pk) s0) := by
          rw [← mul_assoc, hinv_l2, one_mul]
      _ ≤ (landing ^ 2)⁻¹ * (landing ^ 2 * (ENNReal.ofReal (momentA pReal qH) *
            expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
              (A pk) s0)) := mul_le_mul' le_rfl hmul
      _ = ENNReal.ofReal (momentA pReal qH) *
            expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
              (A pk) s0 := by
          rw [← mul_assoc, hinv_l2, one_mul]
  have hprob_N2 : N₂ * N₂ *
      Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true] ≤
      N₂ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
        (A pk) s0 := by
    calc N₂ * N₂ * Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true]
        = ∑' r, Pr{let a ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[a = r] *
            (N₂ * N₂ * if r.2.2.preBad = true then 1 else 0) := by
          rw [OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun r => ?_
          by_cases hpb : r.2.2.preBad = true <;> simp [hpb]
          ring
      _ ≤ expectedFinal (ghostImpl qH pk) (muF1 pk) (A pk) s0 := by
          unfold expectedFinal muF1
          exact tsum_le_tsum fun r => mul_le_mul' le_rfl le_self_add
      _ ≤ expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (muACost qH pk) fun _ _ => 0)
            (A pk) s0 := hf1
      _ ≤ ENNReal.ofReal (momentA pReal qH) *
            expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
              (A pk) s0 := hcost_le
      _ ≤ N₂ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
            (A pk) s0 := mul_le_mul' (momentA_le_N hqH) le_rfl
  have hinv_N2 : N₂⁻¹ * N₂ = 1 := by rw [mul_comm, N_mul_inv]
  have hinv_N2_sq : N₂⁻¹ * N₂⁻¹ * (N₂ * N₂) = 1 := by
    rw [← mul_assoc, mul_assoc N₂⁻¹ N₂⁻¹ N₂, hinv_N2, mul_one, hinv_N2]
  calc Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true]
      = N₂⁻¹ * N₂⁻¹ * (N₂ * N₂ *
          Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true]) := by
        rw [← mul_assoc (N₂⁻¹ * N₂⁻¹) (N₂ * N₂), hinv_N2_sq, one_mul]
    _ ≤ N₂⁻¹ * N₂⁻¹ * (N₂ * expectedSimulatedCost (ghostImpl qH pk)
          (Sum.elim (openCost qH pk) fun _ _ => 0) (A pk) s0) :=
        mul_le_mul' le_rfl hprob_N2
    _ = N₂⁻¹ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
          (A pk) s0 := by
        rw [← mul_assoc (N₂⁻¹ * N₂⁻¹) N₂, mul_assoc N₂⁻¹ N₂⁻¹ N₂, hinv_N2, mul_one]

/-! ## Potential 2: `freshBad` via `1{freshBad} + muOpenV / |ValidDigests|` -/

open Classical in
noncomputable def muFFresh (pk : Fin N → PublicKey)
    (s : (GameState N × SimState N) × DigestGhost N) : ℝ≥0∞ :=
  (if s.2.freshBad = true then 1 else 0) +
    (muOpenV pk s.1.2.1.log s.2.frozen : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞)

theorem landing_div_validDigests_eq :
    landing / (Security.TargetSum.validDigests.card : ℝ≥0∞) = N₂⁻¹ := by
  have hv_pos : (0 : ℝ≥0∞) < Security.TargetSum.validDigests.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity)
      Security.TargetSum.two_pow_143_le_validDigests_card)
  have hv_ne0 : (Security.TargetSum.validDigests.card : ℝ≥0∞) ≠ 0 := hv_pos.ne'
  have hv_top : (Security.TargetSum.validDigests.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold landing
  rw [div_eq_mul_inv, mul_comm _ N₂⁻¹, mul_assoc, ENNReal.mul_inv_cancel hv_ne0 hv_top, mul_one]

open Classical in
theorem muFFresh_step {qH : ℕ} {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (t : (UWorld + SignSpec N).Domain) (s : (GameState N × SimState N) × DigestGhost N)
    (h : GInv qH pk s) :
    ∑' r, Pr{let a ← (ghostImpl qH pk t).run s}[a = r] * muFFresh pk r.2 ≤
      muFFresh pk s + N₂⁻¹ * Sum.elim (openCost qH pk) (fun _ _ => 0) t s := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases t with w | req
  · rcases w with n | x
    · simp only [Sum.elim_inl, openCost, mul_zero, add_zero]
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨_, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk,
        StateT.run_lift] at hlazy
      rw [support_map, Set.mem_image] at hlazy
      obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
      obtain ⟨_, hgz⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨_, z2⟩, hsamp, hq⟩ := hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hq
      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          lazySample (builder N).graph n := by
        rw [simulateQ_spec_query]; exact gameLazy_sample n
      rw [hq', lazySample_run, support_map, Set.mem_image] at hsamp
      obtain ⟨_, _, hz2⟩ := hsamp
      obtain ⟨_, rfl⟩ := Prod.mk.inj hz2
      rfl
    · by_cases hc : g.hashes < qH ∧ z.1.log x = none
      · cases hdec : decodeKey pk x with
        | none =>
          simp only [Sum.elim_inl, openCost, ite_eq_left hc, hdec, mul_zero, add_zero]
          refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
          dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
          rw [mem_support_bind_iff] at hr
          obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
          rw [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
            simp [ghostWorldUpdate, hdec]
          dsimp only [ghostImplUpdate]; rw [hgs]
          dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
          rw [ite_eq_left hc.1, simulateQ_map, StateT.run_map, Functor.map_map, support_map,
            Set.mem_image] at hlazy
          obtain ⟨⟨out, z2⟩, hhash, heq⟩ := hlazy
          obtain ⟨_, hgz⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq'] at hhash
          have hz2_log : z2.1.log = Function.update z.1.log x (some out) := by
            obtain ⟨s_, hs_⟩ := z
            dsimp only at hc
            rw [lazyHash_run, hc.2] at hhash
            cases hfind : findL hs_.known ((builder N).graph.claims x) with
            | none =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
            | some b =>
              rw [hfind, support_map, Set.mem_image] at hhash
              obtain ⟨_, _, hy⟩ := hhash; cases hy; rfl
          unfold muFFresh muOpenV; dsimp only; rw [hz2_log]
          refine congrArg (fun k : ℕ => (if gs.freshBad = true then (1 : ℝ≥0∞) else 0) +
            (k : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞)) ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
          by_cases hf : gs.frozen u e = none
          · rw [ite_eq_left hf, ite_eq_left hf]
            exact (mu_update_non_digest z.1.log gs.frozen hdec out u e).2.2.2.2
          · rw [ite_eq_right hf, ite_eq_right hf]
        | some p =>
          obtain ⟨u₀, e₀, m₀, r₀⟩ := p
          have hx_eq := decodeKey_eq_some hdec
          have hdig : IsAnyDigestInput x := ⟨r₀, (pk u₀).parameter, (pk u₀).root, m₀, e₀, hx_eq⟩
          change ∑' r, Pr{let a ← (ghostWorld qH pk (.inr x)).run ((g, z), gs)}[a = r] *
            muFFresh pk r.2 ≤ _
          rw [expect_ghostWorld_fresh_digest h.linv.fresh hc.1 hc.2 hdig]
          have hfr_eq : ∀ out : Rng,
              (ghostWorldUpdate qH pk (.inr x) (g, z) out
                ({ g with hashes := g.hashes + 1 },
                 ({ z.1 with log := Function.update z.1.log x (some out) },
                  { z.2 with base := z.2.base.cacheQuery x out })) gs).freshBad = gs.freshBad ∧
              (ghostWorldUpdate qH pk (.inr x) (g, z) out
                ({ g with hashes := g.hashes + 1 },
                 ({ z.1 with log := Function.update z.1.log x (some out) },
                  { z.2 with base := z.2.base.cacheQuery x out })) gs).frozen = gs.frozen := by
            intro out; dsimp only [ghostWorldUpdate]
            rw [ite_eq_left hc, hdec]; dsimp only
            cases gs.chosen u₀ e₀ with
            | none => exact ⟨rfl, rfl⟩
            | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
          have hstep : ∀ out : Rng,
              muFFresh pk (({ g with hashes := g.hashes + 1 },
                ({ z.1 with log := Function.update z.1.log x (some out) },
                 { z.2 with base := z.2.base.cacheQuery x out })),
                ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs) =
              (if gs.freshBad = true then 1 else 0) +
                (muOpenV pk (Function.update z.1.log x (some out)) gs.frozen : ℝ≥0∞) /
                  (Security.TargetSum.validDigests.card : ℝ≥0∞) := by
            intro out; unfold muFFresh; dsimp only; rw [(hfr_eq out).1, (hfr_eq out).2]
          simp_rw [hstep]
          rw [average_add, average_const]
          dsimp only [Sum.elim, openCost]
          rw [ite_eq_left hc, hdec]; dsimp only
          subst hx_eq
          by_cases hf0 : gs.frozen u₀ e₀ = none
          · rw [ite_eq_left hf0, mul_one]
            have hnone_c : toHashCache z.1.log (input (toSecParam (pk u₀).parameter)
                (toSecDigest (pk u₀).root) (toSecLeaf e₀) (toSecMsg m₀, toSecRand r₀)) = none := by
              rw [toHashCache_partnerInput, hc.2]; rfl
            have hopenV_step : ∀ out : Rng,
                (muOpenV pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                  gs.frozen : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞) =
                (muOpenV pk z.1.log gs.frozen : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞) +
                (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                  then (1 : ℝ≥0∞) else 0) / (Security.TargetSum.validDigests.card : ℝ≥0∞) := by
              intro out
              have hnat : muOpenV pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                  gs.frozen =
                  muOpenV pk z.1.log gs.frozen +
                    if outcome (toSecOut out) = .hit then 1 else 0 := by
                unfold muOpenV
                rw [double_sum_eq_add_rest _ u₀ e₀, double_sum_eq_add_rest _ u₀ e₀,
                  ite_eq_left hf0, ite_eq_left hf0]
                have hrest :
                    (∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                      V (toHashCache (Function.update z.1.log
                          (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)))
                        (toSecParam (pk u₀).parameter) (toSecDigest (pk u₀).root) (toSecLeaf e)
                      else 0) +
                    (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                      V (toHashCache (Function.update z.1.log
                          (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out)))
                        (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e)
                      else 0) =
                    (∑ e ∈ Finset.univ.erase e₀, if gs.frozen u₀ e = none then
                      V (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                        (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) +
                    (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                      V (toHashCache z.1.log) (toSecParam (pk u).parameter)
                        (toSecDigest (pk u).root) (toSecLeaf e) else 0) := by
                  refine congrArg₂ (· + ·) ?_ ?_
                  · refine Finset.sum_congr rfl fun e he => ?_
                    by_cases hf : gs.frozen u₀ e = none
                    · rw [ite_eq_left hf, ite_eq_left hf]
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp he).1 (Prod.mk.inj h).2) out).2.2.2.2
                    · rw [ite_eq_right hf, ite_eq_right hf]
                  · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
                    by_cases hf : gs.frozen u e = none
                    · rw [ite_eq_left hf, ite_eq_left hf]
                      exact (mu_update_other_ue hinj z.1.log gs.frozen
                        (fun h => (Finset.mem_erase.mp hu).1 (Prod.mk.inj h).1) out).2.2.2.2
                    · rw [ite_eq_right hf, ite_eq_right hf]
                rw [hrest, toHashCache_update_partnerInput, V_cacheQuery_nat hnone_c (toSecOut out)]
                omega
              rw [hnat, Nat.cast_add, ENNReal.add_div]
              refine congrArg (fun x : ℝ≥0∞ =>
                (muOpenV pk z.1.log gs.frozen : ℝ≥0∞) /
                  (Security.TargetSum.validDigests.card : ℝ≥0∞) +
                x / (Security.TargetSum.validDigests.card : ℝ≥0∞)) ?_
              unfold outcome
              rw [secTruncate_toSecOut]
              by_cases hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              · rw [ite_eq_left hv, ite_eq_left (rfl : leanXMSS.Transfer.LoopWalk.St.hit = .hit),
                  ite_eq_left hv]; simp
              · rw [ite_eq_right hv,
                  ite_eq_right (show ¬leanXMSS.Transfer.LoopWalk.St.miss = .hit by decide),
                  ite_eq_right hv]; simp
            simp_rw [hopenV_step]
            rw [average_add, average_const,
              show (fun out : Rng =>
                  (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                    then (1 : ℝ≥0∞) else 0) / (Security.TargetSum.validDigests.card : ℝ≥0∞)) =
                fun out => (Security.TargetSum.validDigests.card : ℝ≥0∞)⁻¹ *
                  if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                    then (1 : ℝ≥0∞) else 0 from funext fun _ => by rw [div_eq_mul_inv, mul_comm],
              average_const_mul, average_valid_eq_landing, mul_comm, ← div_eq_mul_inv,
              landing_div_validDigests_eq]
            unfold muFFresh; rw [add_assoc]
          · rw [ite_eq_right hf0, mul_zero, add_zero]
            have hopenV_eq : ∀ out : Rng,
                muOpenV pk (Function.update z.1.log
                  (.inl (digestInput r₀ (pk u₀).parameter (pk u₀).root m₀ e₀)) (some out))
                  gs.frozen = muOpenV pk z.1.log gs.frozen := by
              intro out; unfold muOpenV
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
              by_cases hue : (u, e) = (u₀, e₀)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
                rw [ite_eq_right hf0, ite_eq_right hf0]
              · by_cases hf : gs.frozen u e = none
                · rw [ite_eq_left hf, ite_eq_left hf]
                  exact (mu_update_other_ue hinj z.1.log gs.frozen hue out).2.2.2.2
                · rw [ite_eq_right hf, ite_eq_right hf]
            simp_rw [hopenV_eq]; rw [average_const]; rfl
      · simp only [Sum.elim_inl, openCost, ite_eq_right hc, mul_zero, add_zero]
        refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
        dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨⟨ans, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        have hgs : ghostWorldUpdate qH pk (.inr x) (g, z) ans (g', z') gs = gs := by
          simp [ghostWorldUpdate, hc]
        dsimp only [ghostImplUpdate]; rw [hgs]
        dsimp only [lazyImpl, stack, QueryImpl.add_apply, worldHandler, StateT.run_mk] at hlazy
        rw [support_map, Set.mem_image] at hlazy
        obtain ⟨⟨⟨_, _⟩, _⟩, hq, heq⟩ := hlazy
        obtain ⟨_, hgz⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgz
        by_cases hlt : g.hashes < qH
        · have hsome : z.1.log x ≠ none := fun hnone => hc ⟨hlt, hnone⟩
          obtain ⟨prev, hprev⟩ := Option.ne_none_iff_exists'.mp hsome
          rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hq
          obtain ⟨⟨_, _⟩, hhash, hpair⟩ := hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          have hq' : simulateQ (gameLazy (N := N)) (liftM ((GameSpec N).query (.inl (.inr x)))) =
              lazyHash (builder N).graph x := by
            rw [simulateQ_spec_query]; exact gameLazy_hash x
          rw [hq', lazyHash_run_logged (builder N).graph hprev, support_pure,
            Set.mem_singleton_iff] at hhash
          obtain ⟨_, rfl⟩ := Prod.mk.inj hhash
          rfl
        · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hq
          obtain ⟨_, rfl⟩ := Prod.mk.inj hq
          rfl
  · -- Signing query `(u₀, rq₀)`:
    simp only [Sum.elim_inr, mul_zero, add_zero]
    obtain ⟨u₀, rq₀⟩ := req
    cases hf0 : gs.frozen u₀ rq₀.leafIndex with
    | some C0 =>
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
      dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨⟨optSig, ⟨g', z'⟩⟩, hlazy, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      have hgs : ghostSignUpdate pk (u₀, rq₀) (g, z) optSig (g', z') gs = gs := by
        unfold ghostSignUpdate; dsimp only; rw [hf0]
      dsimp only [ghostImplUpdate]; rw [hgs]
      obtain ⟨_, _, _, hmono, hnew, _, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hlazy
      unfold muFFresh muOpenV; dsimp only
      refine congrArg (fun k : ℕ => (if gs.freshBad = true then (1 : ℝ≥0∞) else 0) +
        (k : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞)) ?_
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hue : (u, e) = (u₀, rq₀.leafIndex)
      · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj hue
        subst u; subst e
        have hf0_ne : gs.frozen u₀ rq₀.leafIndex ≠ none := by rw [hf0]; simp
        rw [ite_eq_right hf0_ne, ite_eq_right hf0_ne]
      · by_cases hf : gs.frozen u e = none
        · rw [ite_eq_left hf, ite_eq_left hf]
          refine (potentials_of_agree_ue fun p => ?_).2.1
          rcases p with ⟨m, r_⟩
          have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
          have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
          rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
          cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
              (ofSecMsg m) e)) with
          | some y => rw [hmono _ _ hl0]
          | none =>
            cases hl1 : z'.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter (pk u).root
                (ofSecMsg m) e)) with
            | none => rfl
            | some y =>
              exfalso
              obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
              obtain ⟨_, hP, hrt, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
              exact hue (Prod.ext (hinj (publicKey_ext hrt hP)) he_eq)
        · rw [ite_eq_right hf, ite_eq_right hf]
    | none =>
      have hnot_signed : ∀ rq opt, ((u₀, rq), opt) ∈ g.signed → rq.leafIndex ≠ rq₀.leafIndex :=
        (h.frozen_none_iff u₀ rq₀.leafIndex).mp hf0
      have hans_none : g.answer (u₀, rq₀) = none := by
        unfold GameState.answer
        cases hfind : g.signed.find? (fun entry => decide (entry.1 = (u₀, rq₀))) with
        | none => rfl
        | some entry =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨⟨u1, rq1⟩, opt1⟩ := entry
          dsimp only at hpred
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpred
          exact hnot_signed rq1 opt1 hmem rfl
      have hrand_none : z.2.known (partC (randNode u₀ rq₀.leafIndex rq₀.message) .lo) = none :=
        h.linv.noRand u₀ rq₀.leafIndex rq₀.message hans_none
      set V0 : ℕ := V (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
        (toSecDigest (pk u₀).root) (toSecLeaf rq₀.leafIndex)
      have hV0_le : V0 ≤ muOpenV pk z.1.log gs.frozen := by
        unfold muOpenV
        rw [double_sum_eq_add_rest _ u₀ rq₀.leafIndex, ite_eq_left hf0]
        exact Nat.le_add_right _ _
      dsimp only [ghostImpl, QueryImpl.extendState_apply]
      have hmap : ((lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) >>= fun x =>
          pure (x.1, (x.2, ghostImplUpdate qH pk (.inr (u₀, rq₀)) (g, z) x.1 x.2 gs))) =
          (fun r : Option Signature × GameState N × SimState N =>
            (r.1, (r.2, ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs))) <$>
          (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) := by
        simp [map_eq_bind_pure_comp, ghostImplUpdate]
      change ∑' r, Pr{let a ← ((lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z) >>= fun x =>
          pure (x.1, (x.2, ghostImplUpdate qH pk (.inr (u₀, rq₀)) (g, z) x.1 x.2 gs)))}[a = r] * _ ≤ _
      rw [hmap, OracleComp.tsum_prEvent_map_mul]
      refine (tsum_le_add_mul_probEvent _ _
        ((if gs.freshBad = true then 1 else 0) +
          ((muOpenV pk z.1.log gs.frozen - V0 : ℕ) : ℝ≥0∞) /
            (Security.TargetSum.validDigests.card : ℝ≥0∞))
        1
        (fun r => ∃ rho o, r.1.map Signature.randomizer = some rho ∧
          z.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
          r.2.2.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = some o ∧
          toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log)
            (pk u₀).parameter (pk u₀).root rq₀.leafIndex)
        fun r hr => ?_).trans ?_
      · obtain ⟨_, _, _, hmono, hnew, hfresh_sig, _⟩ := lazyImpl_sign_support hinj (u₀, rq₀) h.linv hr
        have hV_drop : muOpenV pk r.2.2.1.log
            (ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs).frozen =
            muOpenV pk z.1.log gs.frozen - V0 := by
          have hfr' : (ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs).frozen =
              fun u' e' => if u' = u₀ ∧ e' = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u' e' := by
            unfold ghostSignUpdate; dsimp only; rw [hf0]; cases r.1 <;> rfl
          have hadd : muOpenV pk r.2.2.1.log
              (ghostSignUpdate pk (u₀, rq₀) (g, z) r.1 r.2 gs).frozen + V0 =
              muOpenV pk z.1.log gs.frozen := by
            unfold muOpenV
            rw [hfr', double_sum_eq_add_rest _ u₀ rq₀.leafIndex,
              double_sum_eq_add_rest _ u₀ rq₀.leafIndex, ite_eq_left hf0,
              ite_eq_right (by simp), zero_add, add_comm]
            have hs1 : (∑ e ∈ Finset.univ.erase rq₀.leafIndex,
                if (if u₀ = u₀ ∧ e = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u₀ e) = none then
                  V (toHashCache r.2.2.1.log) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) =
                (∑ e ∈ Finset.univ.erase rq₀.leafIndex, if gs.frozen u₀ e = none then
                  V (toHashCache z.1.log) (toSecParam (pk u₀).parameter)
                    (toSecDigest (pk u₀).root) (toSecLeaf e) else 0) := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hne : ¬(u₀ = u₀ ∧ e = rq₀.leafIndex) := fun h => (Finset.mem_erase.mp he).1 h.2
              rw [ite_eq_right hne]
              by_cases hf : gs.frozen u₀ e = none
              · rw [ite_eq_left hf, ite_eq_left hf]
                refine (potentials_of_agree_ue fun p => ?_).2.1
                rcases p with ⟨m, r_⟩
                have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
                have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
                rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
                cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u₀).parameter
                    (pk u₀).root (ofSecMsg m) e)) with
                | some y => rw [hmono _ _ hl0]
                | none =>
                  cases hl1 : r.2.2.1.log (.inl (digestInput (ofSecRand r_) (pk u₀).parameter
                      (pk u₀).root (ofSecMsg m) e)) with
                  | none => rfl
                  | some y =>
                    exfalso
                    obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                    obtain ⟨_, _, _, _, he_eq⟩ := digestInput_inj (Sum.inl.inj hx)
                    exact (Finset.mem_erase.mp he).1 he_eq
              · rw [ite_eq_right hf, ite_eq_right hf]
            have hs2 : (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex,
                if (if u = u₀ ∧ e = rq₀.leafIndex then some (toHashCache z.1.log) else gs.frozen u e) = none then
                  V (toHashCache r.2.2.1.log) (toSecParam (pk u).parameter)
                    (toSecDigest (pk u).root) (toSecLeaf e) else 0) =
                (∑ u ∈ Finset.univ.erase u₀, ∑ e : LeafIndex, if gs.frozen u e = none then
                  V (toHashCache z.1.log) (toSecParam (pk u).parameter)
                    (toSecDigest (pk u).root) (toSecLeaf e) else 0) := by
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e _ => ?_
              have hne : ¬(u = u₀ ∧ e = rq₀.leafIndex) := fun h => (Finset.mem_erase.mp hu).1 h.1
              rw [ite_eq_right hne]
              by_cases hf : gs.frozen u e = none
              · rw [ite_eq_left hf, ite_eq_left hf]
                refine (potentials_of_agree_ue fun p => ?_).2.1
                rcases p with ⟨m, r_⟩
                have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
                have hr_eq : r_ = toSecRand (ofSecRand r_) := (toSecRand_ofSecRand r_).symm
                rw [hm, hr_eq, toHashCache_partnerInput, toHashCache_partnerInput]
                cases hl0 : z.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter
                    (pk u).root (ofSecMsg m) e)) with
                | some y => rw [hmono _ _ hl0]
                | none =>
                  cases hl1 : r.2.2.1.log (.inl (digestInput (ofSecRand r_) (pk u).parameter
                      (pk u).root (ofSecMsg m) e)) with
                  | none => rfl
                  | some y =>
                    exfalso
                    obtain ⟨rho, hx, _⟩ := hnew _ _ hl0 hl1
                    obtain ⟨_, hP, hrt, _, _⟩ := digestInput_inj (Sum.inl.inj hx)
                    exact (Finset.mem_erase.mp hu).1 (hinj (publicKey_ext hrt hP))
              · rw [ite_eq_right hf, ite_eq_right hf]
            rw [hs1, hs2]
          omega
        unfold muFFresh; dsimp only
        rw [hV_drop, one_mul, add_right_comm]
        refine add_le_add ?_ le_rfl
        simp only [ghostSignUpdate, hf0]
        have hfs := (hfresh_sig hans_none).2
        clear hV_drop hfresh_sig hmono hnew
        rcases r with ⟨opt_r, r2⟩
        dsimp only at hfs ⊢
        cases opt_r with
        | none => dsimp only; exact le_self_add
        | some sig =>
          dsimp only
          obtain ⟨o, ho, _⟩ := hfs sig rfl
          have hd_eq : ((r2.2.1.log (.inl (digestInput sig.randomizer (pk u₀).parameter
              (pk u₀).root rq₀.message rq₀.leafIndex))).map fun x =>
              toSecDigest (truncateHash x.1)).getD 0 =
              toSecDigest (truncateHash o.1) := by rw [ho]; rfl
          by_cases hcond : z.1.log (.inl (digestInput sig.randomizer (pk u₀).parameter
              (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
              toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log)
                (pk u₀).parameter (pk u₀).root rq₀.leafIndex
          · have hex : ∃ rho o', (some sig).map Signature.randomizer = some rho ∧
                z.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
                r2.2.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = some o' ∧
                toSecDigest (truncateHash o'.1) ∈ cachedValidDigests (toHashCache z.1.log)
                  (pk u₀).parameter (pk u₀).root rq₀.leafIndex :=
              ⟨sig.randomizer, o, rfl, hcond.1, ho, hcond.2⟩
            rw [ite_eq_left hex]
            cases gs.freshBad
            · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
              split_ifs <;> simp
            · simp only [Bool.true_or, ↓reduceIte]
              exact le_self_add
          · cases gs.freshBad
            · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact fun h => hcond ⟨h.1, hd_eq ▸ h.2⟩)]
              exact bot_le
            · simp only [Bool.true_or, ↓reduceIte]
              exact le_self_add
      · have hpr : Pr{let r ← (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z)}[
            ∃ rho o, r.1.map Signature.randomizer = some rho ∧
              z.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
              r.2.2.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = some o ∧
              toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log)
                (pk u₀).parameter (pk u₀).root rq₀.leafIndex] ≤
            (V0 : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞) := by
          refine (prEvent_lazyImpl_sign_le_otsScan hans_none
            (fun opt log' => ∃ rho o, opt = some rho ∧
              z.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
              log' (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = some o ∧
              toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log)
                (pk u₀).parameter (pk u₀).root rq₀.leafIndex)
            (by simp)).trans
            ((prEvent_mono_of_support _ _ _ fun r _ hr => ?_).trans
              (prEvent_askBase_otsScan_fresh_coll_le hrand_none h.linv.fresh))
          obtain ⟨rho, o, hopt, h1, h2, h3⟩ := hr
          cases hr1 : r.1 with
          | none => rw [hr1] at hopt; simp at hopt
          | some rw_ =>
            rw [hr1] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt
            exact ⟨rho, rw_.2, o, by rw [← hopt], h1, h2, h3⟩
        unfold muFFresh
        rw [one_mul, add_assoc]
        refine add_le_add le_rfl ?_
        calc ((muOpenV pk z.1.log gs.frozen - V0 : ℕ) : ℝ≥0∞) /
              (Security.TargetSum.validDigests.card : ℝ≥0∞) +
            Pr{let r ← (lazyImpl qH pk (.inr (u₀, rq₀))).run (g, z)}[
              ∃ rho o, r.1.map Signature.randomizer = some rho ∧
                z.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = none ∧
                r.2.2.1.log (.inl (digestInput rho (pk u₀).parameter (pk u₀).root rq₀.message rq₀.leafIndex)) = some o ∧
                toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log)
                  (pk u₀).parameter (pk u₀).root rq₀.leafIndex]
            ≤ ((muOpenV pk z.1.log gs.frozen - V0 : ℕ) : ℝ≥0∞) /
                (Security.TargetSum.validDigests.card : ℝ≥0∞) +
              (V0 : ℝ≥0∞) / (Security.TargetSum.validDigests.card : ℝ≥0∞) :=
              add_le_add le_rfl hpr
          _ = (muOpenV pk z.1.log gs.frozen : ℝ≥0∞) /
                (Security.TargetSum.validDigests.card : ℝ≥0∞) := by
              rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hV0_le]

theorem freshBad_adv_le {qH : ℕ} (A : Main N) {pk : Fin N → PublicKey}
    (hinj : Function.Injective pk) {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hlog0 : z0.1.log = fun _ => none) :
    Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run (({}, z0), DigestGhost.init)}[
        r.2.2.freshBad = true] ≤
      N₂⁻¹ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
        (A pk) (({}, z0), DigestGhost.init) := by
  set s0 : (GameState N × SimState N) × DigestGhost N := (({}, z0), DigestGhost.init)
  have hg0 : GInv qH pk s0 := ginv_init qH h0 hlog0
  have hfr0 : muFFresh pk s0 = 0 := by
    unfold muFFresh muOpenV
    simp only [s0, DigestGhost.init, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hV0 : (∑ u : Fin N, ∑ e : LeafIndex,
        V (toHashCache z0.1.log) (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
          (toSecLeaf e)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun e _ => ?_
      rw [hlog0, toHashCache_empty]
      exact V_empty _ _ _
    rw [hV0, Nat.cast_zero, ENNReal.zero_div]
  have hle := expectedFinal_le (ghostImpl qH pk) (GInv.implStep hinj) (muFFresh pk)
    (fun t s => N₂⁻¹ * Sum.elim (openCost qH pk) (fun _ _ => 0) t s)
    (muFFresh_step hinj) (A pk) s0 hg0
  rw [hfr0, zero_add, expectedSimulatedCost_const_mul] at hle
  refine le_trans ?_ hle
  rw [OracleComp.prEvent_eq_tsum_ite]
  unfold expectedFinal muFFresh
  refine tsum_le_tsum fun r => ?_
  by_cases hfb : r.2.2.freshBad = true
  · rw [ite_eq_left hfb, ite_eq_left hfb]
    exact (mul_one _).symm.le.trans (mul_le_mul' le_rfl le_self_add)
  · rw [ite_eq_right hfb]; exact zero_le

/-! ## Potential 3: `postBad` across BOTH phases -/

noncomputable def muFPost (s : (GameState N × SimState N) × DigestGhost N) : ℝ≥0∞ :=
  if s.2.postBad = true then 1 else 0

open Classical in
theorem muFPost_worldStep {qH : ℕ} {pk : Fin N → PublicKey} (w : UWorld.Domain)
    (s : (GameState N × SimState N) × DigestGhost N) (h : GInv qH pk s) :
    ∑' r, Pr{let a ← (ghostWorld qH pk w).run s}[a = r] * muFPost r.2 ≤
      muFPost s + N₂⁻¹ * signedCost qH pk w s := by
  obtain ⟨⟨g, z⟩, gs⟩ := s
  rcases w with n | x
  · simp only [signedCost, mul_zero, add_zero]
    refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
    dsimp only [ghostWorld, QueryImpl.extendState_apply] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  · by_cases hc : g.hashes < qH ∧ z.1.log x = none
    · cases hdec : decodeKey pk x with
      | none =>
        simp only [signedCost, ite_eq_left hc, hdec, mul_zero, add_zero]
        refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
        dsimp only [ghostWorld, QueryImpl.extendState_apply] at hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨_, _, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        unfold muFPost ghostWorldUpdate; simp [hc, hdec]
      | some p =>
        obtain ⟨u₀, e₀, m₀, r₀⟩ := p
        have hx_eq := decodeKey_eq_some hdec
        have hdig : IsAnyDigestInput x := ⟨r₀, (pk u₀).parameter, (pk u₀).root, m₀, e₀, hx_eq⟩
        rw [expect_ghostWorld_fresh_digest h.linv.fresh hc.1 hc.2 hdig]
        dsimp only [signedCost]
        rw [ite_eq_left hc, hdec]; dsimp only
        cases hch : gs.chosen u₀ e₀ with
        | none =>
          have hconst : ∀ out : Rng,
              muFPost (({ g with hashes := g.hashes + 1 },
                ({ z.1 with log := Function.update z.1.log x (some out) },
                 { z.2 with base := z.2.base.cacheQuery x out })),
                ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs) =
              muFPost ((g, z), gs) := fun out => by
            unfold muFPost ghostWorldUpdate
            simp only [hc, hdec, hch, and_self, ↓reduceIte]
          simp_rw [hconst]
          rw [average_const]
          exact le_self_add
        | some ch =>
          obtain ⟨m_c, r_c, d_c⟩ := ch
          have hstep : ∀ out : Rng,
              muFPost (({ g with hashes := g.hashes + 1 },
                ({ z.1 with log := Function.update z.1.log x (some out) },
                 { z.2 with base := z.2.base.cacheQuery x out })),
                ghostWorldUpdate qH pk (.inr x) (g, z) out
                  ({ g with hashes := g.hashes + 1 },
                   ({ z.1 with log := Function.update z.1.log x (some out) },
                    { z.2 with base := z.2.base.cacheQuery x out })) gs) ≤
              muFPost ((g, z), gs) +
                if Security.truncateHash (toSecOut out) = d_c then (1 : ℝ≥0∞) else 0 := by
            intro out
            unfold muFPost ghostWorldUpdate
            simp only [hc, hdec, hch, and_self, ↓reduceIte, secTruncate_toSecOut]
            by_cases hd : toSecDigest (truncateHash out.1) = d_c
            · rw [ite_eq_left hd, ite_eq_left hd]
              exact le_add_self
            · rw [ite_eq_right hd, ite_eq_right hd, add_zero]
          refine (average_mono hstep).trans ?_
          rw [average_add, average_const,
            average_toSecOut_eq_ex (fun u_out =>
              if Security.truncateHash u_out = d_c then (1 : ℝ≥0∞) else 0),
            ex_digest d_c]
          have hfr_ne : gs.frozen u₀ e₀ ≠ none := fun hnone => by
            have := h.chosen_none_of_frozen_none u₀ e₀ hnone
            rw [hch] at this; cases this
          rw [ite_eq_right (c := gs.frozen u₀ e₀ = none) hfr_ne, mul_one]
    · simp only [signedCost, ite_eq_right hc, mul_zero, add_zero]
      refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
      dsimp only [ghostWorld, QueryImpl.extendState_apply] at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      unfold muFPost ghostWorldUpdate; simp [hc]

theorem muFPost_implStep {qH : ℕ} {pk : Fin N → PublicKey}
    (t : (UWorld + SignSpec N).Domain) (s : (GameState N × SimState N) × DigestGhost N)
    (h : GInv qH pk s) :
    ∑' r, Pr{let a ← (ghostImpl qH pk t).run s}[a = r] * muFPost r.2 ≤
      muFPost s + N₂⁻¹ * Sum.elim (signedCost qH pk) (fun _ _ => 0) t s := by
  rcases t with w | req
  · exact muFPost_worldStep w s h
  · simp only [Sum.elim_inr, mul_zero, add_zero]
    refine le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_)
    dsimp only [ghostImpl, QueryImpl.extendState_apply] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨optSig, ⟨g', z'⟩⟩, _, hr⟩ := hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    dsimp only [muFPost, ghostImplUpdate, ghostSignUpdate]
    cases s.2.frozen req.1 req.2.leafIndex with
    | some _ => rfl
    | none => cases optSig <;> rfl

theorem ghostWorld_preserves_preFresh {qH : ℕ} {pk : Fin N → PublicKey}
    {w : UWorld.Domain} {s : (GameState N × SimState N) × DigestGhost N}
    {r : UWorld.Range w × (GameState N × SimState N) × DigestGhost N}
    (hr : r ∈ support ((ghostWorld qH pk w).run s)) :
    r.2.2.preBad = s.2.preBad ∧ r.2.2.freshBad = s.2.freshBad := by
  dsimp only [ghostWorld, QueryImpl.extendState_apply] at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨⟨ans, s'⟩, _, hr⟩ := hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  rcases w with n | x
  · exact ⟨rfl, rfl⟩
  · dsimp only [ghostWorldUpdate]
    split_ifs
    · cases decodeKey pk x with
      | none => exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨u, e, m, r_⟩ := p
        dsimp only
        cases s.2.chosen u e with
        | none => exact ⟨rfl, rfl⟩
        | some c => obtain ⟨_, _, d⟩ := c; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem simulateQ_ghostWorld_preserves_preFresh {qH : ℕ} {pk : Fin N → PublicKey}
    {α : Type} (comp : OracleComp UWorld α) {s : (GameState N × SimState N) × DigestGhost N}
    {r : α × (GameState N × SimState N) × DigestGhost N}
    (hr : r ∈ support ((simulateQ (ghostWorld qH pk) comp).run s)) :
    r.2.2.preBad = s.2.preBad ∧ r.2.2.freshBad = s.2.freshBad := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, rfl⟩ := Prod.mk.inj hr
    exact ⟨rfl, rfl⟩
  | query_bind w next ih =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_query] at hr
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr2⟩ := hr
    have h1 := ghostWorld_preserves_preFresh hr1
    have h2 := ih r1.1 hr2
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem postBad_play_le {qH : ℕ} (A : Main N) {pk : Fin N → PublicKey}
    (hinj : Function.Injective pk) {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hlog0 : z0.1.log = fun _ => none) :
    Pr{let r ← ghostPlay qH A pk z0}[r.2.2.postBad = true] ≤
      N₂⁻¹ * (expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (signedCost qH pk) fun _ _ => 0)
          (A pk) (({}, z0), DigestGhost.init) +
        expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run (({}, z0), DigestGhost.init)) fun r1 =>
          expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) := by
  set s0 : (GameState N × SimState N) × DigestGhost N := (({}, z0), DigestGhost.init)
  have hg0 : GInv qH pk s0 := ginv_init qH h0 hlog0
  have h1 := expectedFinal_le (ghostImpl qH pk) (GInv.implStep hinj) muFPost
    (fun t s => N₂⁻¹ * Sum.elim (signedCost qH pk) (fun _ _ => 0) t s)
    muFPost_implStep (A pk) s0 hg0
  have h0_eq : muFPost s0 = 0 := by simp [muFPost, s0, DigestGhost.init]
  rw [h0_eq, zero_add, expectedSimulatedCost_const_mul] at h1
  have h2 : ∀ r1 ∈ support ((simulateQ (ghostImpl qH pk) (A pk)).run s0),
      expectedValue ((simulateQ (ghostWorld qH pk)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2)
          (fun r2 => muFPost r2.2) ≤
        muFPost r1.2 + N₂⁻¹ * expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 := by
    intro r1 hr1
    have hinv1 := OracleComp.simulateQ_run_preservesInv _ _ (GInv.implStep hinj) _ _ hg0 r1 hr1
    have hle := expectedFinal_le (ghostWorld qH pk) (GInv.worldStep hinj) muFPost
      (fun w s => N₂⁻¹ * signedCost qH pk w s) muFPost_worldStep
      (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 hinv1
    rwa [expectedSimulatedCost_const_mul] at hle
  rw [← expectedValue_ite_one]
  unfold ghostPlay
  rw [expectedValue_bind]
  calc expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) (fun r1 =>
          expectedValue ((simulateQ (ghostWorld qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2 >>= fun r2 =>
              pure (((r1.1, r2.1), r2.2.1.1), r2.2.1.2, r2.2.2))
            (fun r => if r.2.2.postBad = true then (1 : ℝ≥0∞) else 0))
      = expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) (fun r1 =>
          expectedValue ((simulateQ (ghostWorld qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2))).run r1.2)
            (fun r2 => muFPost r2.2)) := by
          refine expectedValue_congr_of_support fun r1 _ => ?_
          rw [expectedValue_bind]
          refine expectedValue_congr_of_support fun r2 _ => ?_
          rw [expectedValue_pure]; rfl
    _ ≤ expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) (fun r1 =>
          muFPost r1.2 + N₂⁻¹ * expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) :=
          expectedValue_mono_of_support fun r1 hr1 => h2 r1 hr1
    _ = expectedFinal (ghostImpl qH pk) muFPost (A pk) s0 +
        N₂⁻¹ * expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) (fun r1 =>
          expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) := by
          rw [expectedValue_add]
          congr 1
          unfold expectedValue
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun r1 => (mul_left_comm _ _ _).symm
    _ ≤ N₂⁻¹ * expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (signedCost qH pk) fun _ _ => 0)
          (A pk) s0 +
        N₂⁻¹ * expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) (fun r1 =>
          expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
            (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2) :=
          add_le_add h1 le_rfl
    _ = _ := (mul_add _ _ _).symm

/-! ## Main theorem: `digestColl_play_le` -/

/-- **Main digest-collision bound across `play qH A pk` under `gameLazy`.** -/
theorem digestColl_play_le {qH : ℕ} (hqH : qH < 2 ^ 159) (A : Main N)
    {pk : Fin N → PublicKey} (hinj : Function.Injective pk) {z0 : SimState N}
    (h0 : LInv pk ({}, z0)) (hlog0 : z0.1.log = fun _ => none) :
    Pr{let r ← (simulateQ (gameLazy (N := N)) (play qH A pk)).run z0}[
        DigestColl pk r.2.1 r.1.2] ≤
      (2 / 2 ^ digestBits) * playExpectedCost qH A pk (digestStep qH) z0 := by
  classical
  set s0 : (GameState N × SimState N) × DigestGhost N := (({}, z0), DigestGhost.init)
  have hg0 : GInv qH pk s0 := ginv_init qH h0 hlog0
  have hmove : Pr{let r ← (simulateQ (gameLazy (N := N)) (play qH A pk)).run z0}[
      DigestColl pk r.2.1 r.1.2] =
      Pr{let r ← ghostPlay qH A pk z0}[DigestColl pk r.2.1.1 r.1.2] := by
    rw [← expectedValue_ite_one, ← expectedValue_ite_one, expectedValue_play_eq_ghostPlay]
  rw [hmove]
  have hsub : Pr{let r ← ghostPlay qH A pk z0}[DigestColl pk r.2.1.1 r.1.2] ≤
      Pr{let r ← ghostPlay qH A pk z0}[r.2.2.preBad = true] +
      Pr{let r ← ghostPlay qH A pk z0}[r.2.2.freshBad = true] +
      Pr{let r ← ghostPlay qH A pk z0}[r.2.2.postBad = true] := by
    have h1 : Pr{let r ← ghostPlay qH A pk z0}[DigestColl pk r.2.1.1 r.1.2] ≤
        Pr{let r ← ghostPlay qH A pk z0}[
          r.2.2.preBad = true ∨ r.2.2.freshBad = true ∨ r.2.2.postBad = true] := by
      refine prEvent_mono_of_support _ _ _ fun r hr hcoll => ?_
      unfold ghostPlay at hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨r1, hr1, hr⟩ := hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨r2, hr2, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      have hinv1 := OracleComp.simulateQ_run_preservesInv _ _ (GInv.implStep hinj) _ _ hg0 r1 hr1
      have hinv2 := OracleComp.simulateQ_run_preservesInv _ _ (GInv.worldStep hinj) _ _ hinv1 r2 hr2
      exact hinv2.digestColl_imp hcoll
    refine h1.trans ?_
    calc Pr{let r ← ghostPlay qH A pk z0}[
            r.2.2.preBad = true ∨ r.2.2.freshBad = true ∨ r.2.2.postBad = true]
        ≤ Pr{let r ← ghostPlay qH A pk z0}[r.2.2.preBad = true] +
          Pr{let r ← ghostPlay qH A pk z0}[r.2.2.freshBad = true ∨ r.2.2.postBad = true] :=
          prEvent_or_le _ _ _
      _ ≤ Pr{let r ← ghostPlay qH A pk z0}[r.2.2.preBad = true] +
          (Pr{let r ← ghostPlay qH A pk z0}[r.2.2.freshBad = true] +
           Pr{let r ← ghostPlay qH A pk z0}[r.2.2.postBad = true]) :=
          add_le_add le_rfl (prEvent_or_le _ _ _)
      _ = _ := (add_assoc _ _ _).symm
  have hpre_eq : Pr{let r ← ghostPlay qH A pk z0}[r.2.2.preBad = true] =
      Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true] := by
    rw [← expectedValue_ite_one, ← expectedValue_ite_one]
    unfold ghostPlay
    rw [expectedValue_bind]
    refine expectedValue_congr_of_support fun r1 _ => ?_
    rw [expectedValue_bind]
    refine (expectedValue_congr_of_support fun r2 hr2 => ?_).trans (expectedValue_const _ _)
    rw [expectedValue_pure]
    dsimp only
    rw [(simulateQ_ghostWorld_preserves_preFresh _ hr2).1]
  have hfresh_eq : Pr{let r ← ghostPlay qH A pk z0}[r.2.2.freshBad = true] =
      Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.freshBad = true] := by
    rw [← expectedValue_ite_one, ← expectedValue_ite_one]
    unfold ghostPlay
    rw [expectedValue_bind]
    refine expectedValue_congr_of_support fun r1 _ => ?_
    rw [expectedValue_bind]
    refine (expectedValue_congr_of_support fun r2 hr2 => ?_).trans (expectedValue_const _ _)
    rw [expectedValue_pure]
    dsimp only
    rw [(simulateQ_ghostWorld_preserves_preFresh _ hr2).2]
  set E_open := expectedSimulatedCost (ghostImpl qH pk) (Sum.elim (openCost qH pk) fun _ _ => 0)
    (A pk) s0
  set E_signed_adv := expectedSimulatedCost (ghostImpl qH pk)
    (Sum.elim (signedCost qH pk) fun _ _ => 0) (A pk) s0
  set E_signed_ver := expectedValue ((simulateQ (ghostImpl qH pk) (A pk)).run s0) fun r1 =>
    expectedSimulatedCost (ghostWorld qH pk) (signedCost qH pk)
      (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2
  have hadv_le : E_open + E_signed_adv ≤
      expectedSimulatedCost (lazyImpl qH pk) (Sum.elim (digestStep qH) fun _ _ => 0)
        (A pk) ({}, z0) := by
    rw [← expectedSimulatedCost_add]
    have hproj := expectedSimulatedCost_extendState (lazyImpl qH pk) (ghostImplUpdate qH pk)
      (Sum.elim (digestStep qH) fun _ _ => 0) (A pk) ({}, z0) DigestGhost.init
    rw [← hproj]
    refine expectedSimulatedCost_mono _ (fun t s => ?_) (A pk) s0
    rcases t with w | req
    · exact openCost_add_signedCost_le qH pk w s
    · simp
  have hver_le : E_signed_ver ≤
      expectedValue ((simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0)) fun r1 =>
        expectedSimulatedCost (lazyWorld qH) (digestStep qH)
          (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2 := by
    have hproj1 : Prod.map id Prod.fst <$> (simulateQ (ghostImpl qH pk) (A pk)).run s0 =
        (simulateQ (lazyImpl qH pk) (A pk)).run ({}, z0) :=
      OracleComp.extendState_run_proj_eq (lazyImpl qH pk) (ghostImplUpdate qH pk) (A pk)
        ({}, z0) DigestGhost.init
    rw [← hproj1, expectedValue_map]
    refine expectedValue_mono _ fun r1 => ?_
    dsimp only [Prod.map, id]
    have hproj2 := expectedSimulatedCost_extendState (lazyWorld qH) (ghostWorldUpdate qH pk)
      (digestStep qH) (simulateQ uHash (verifyProg (pk r1.1.1) r1.1.2)) r1.2.1 r1.2.2
    rw [← hproj2]
    exact expectedSimulatedCost_mono _ (signedCost_le qH pk) _ r1.2
  have h2div : (2 : ℝ≥0∞) * N₂⁻¹ = 2 / 2 ^ digestBits := by
    rw [div_eq_mul_inv, ← digestBits_eq, Nat.cast_pow, Nat.cast_ofNat]
  calc Pr{let r ← ghostPlay qH A pk z0}[DigestColl pk r.2.1.1 r.1.2]
      ≤ Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.preBad = true] +
        Pr{let r ← (simulateQ (ghostImpl qH pk) (A pk)).run s0}[r.2.2.freshBad = true] +
        Pr{let r ← ghostPlay qH A pk z0}[r.2.2.postBad = true] := by
        rw [← hpre_eq, ← hfresh_eq]; exact hsub
    _ ≤ N₂⁻¹ * E_open + N₂⁻¹ * E_open + N₂⁻¹ * (E_signed_adv + E_signed_ver) :=
        add_le_add (add_le_add (preBad_adv_le hqH A hinj h0 hlog0) (freshBad_adv_le A hinj h0 hlog0))
          (postBad_play_le A hinj h0 hlog0)
    _ ≤ (2 * N₂⁻¹) * (E_open + E_signed_adv) + (2 * N₂⁻¹) * E_signed_ver := by
        have h1_le_2 : N₂⁻¹ ≤ 2 * N₂⁻¹ := by
          calc N₂⁻¹ = 1 * N₂⁻¹ := (one_mul _).symm
            _ ≤ 2 * N₂⁻¹ := mul_le_mul' (by norm_num) le_rfl
        have h2a : N₂⁻¹ * E_open + N₂⁻¹ * E_open = (2 * N₂⁻¹) * E_open := by
          rw [← add_mul, two_mul, add_mul]
        calc N₂⁻¹ * E_open + N₂⁻¹ * E_open + N₂⁻¹ * (E_signed_adv + E_signed_ver)
            = (2 * N₂⁻¹) * E_open + N₂⁻¹ * E_signed_adv + N₂⁻¹ * E_signed_ver := by
              rw [h2a, mul_add, add_assoc]
          _ ≤ (2 * N₂⁻¹) * E_open + (2 * N₂⁻¹) * E_signed_adv + (2 * N₂⁻¹) * E_signed_ver :=
              add_le_add (add_le_add le_rfl (mul_le_mul' h1_le_2 le_rfl))
                (mul_le_mul' h1_le_2 le_rfl)
          _ = (2 * N₂⁻¹) * (E_open + E_signed_adv) + (2 * N₂⁻¹) * E_signed_ver := by
              rw [mul_add]
    _ = (2 * N₂⁻¹) * ((E_open + E_signed_adv) + E_signed_ver) := (mul_add _ _ _).symm
    _ ≤ (2 / 2 ^ digestBits) * playExpectedCost qH A pk (digestStep qH) z0 := by
        rw [h2div]
        exact mul_le_mul' le_rfl (add_le_add hadv_le hver_le)

end leanXMSS.MultiUser.Core
