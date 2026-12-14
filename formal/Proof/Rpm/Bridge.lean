module

public import Proof.Rom.Security
public import Proof.Rpm.Cost
public import Proof.Pruned.Adaptive
public import Proof.Spec.Main

section

@[expose] public section

/-!
# Pruned leanXMSS in the random-permutation model (with adaptive range choice)

For every leaf range `r : Spec.LeafRange`, the pruned ROM theorem (`Pruned.pruned_rom_security r`)
gives `RomBoundAdv` for the pruned hash-query scheme (`romBoundAdv r`) and, filtering inactive
requests locally, for the full-index pruned hash-query scheme (`romBoundAdv_xmssSchemeWithHash r`).

Because every SHAKE256 query of `keygen`, `sign`, and `verify` carries the 32-byte master seed at
bytes `40..71` and every Keccak-256 query carries the 18-byte public parameter `P` at an
input-length-determined offset (`adaptFamily_xmss`), `Adaptive.romBoundAdv_adaptScheme` lifts the
static-`r` ROM bound to the adaptive-range wrapper `Adaptive.adaptScheme xmssSchemeWithHash` with
the exact same ROM bound `romAdversaryBound`. Lifting through sponge indifferentiability
(`Transfer.advantageAtMost_of_romBoundAdv`) and equating the wrapper game with the two-phase
adaptive-range RPM game (`Adaptive.prEvent_twoPhase_eq_adapt`) yields `adaptive_rpm_security` with
worst-case permutation calls `Q ≤ q + 2^100`, preserving the exact 143-bit security level
(`rpmBoundAdapt_le_two`).
-/

open OracleComp OracleSpec ENNReal
open leanXMSS.Spec (LeafRange)
open leanXMSS.Security (ownModelSlack verifyHashCalls verifyHashCalls_eq)

namespace leanXMSS.Pruned

open leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma
open leanXMSS.HashSig leanXMSS.HashSig.OverPermutation
open leanXMSS.Generic leanXMSS.Generic.Verification leanXMSS.Generic.KeyGenerationAndSigning
open leanXMSS.Pruned.Adaptive

private local instance : Inhabited LeafIndex := ⟨⟨0, by decide⟩⟩
private local instance : Inhabited PublicKey := ⟨⟨0, 0⟩⟩
private local instance : Inhabited Generic.Signature := ⟨⟨0, fun _ ↦ 0, fun _ ↦ 0⟩⟩

/-! ## Static-`r` ROM bound (active requests and full-index requests) -/

/-- **The pruned ROM theorem in the form of `RomBoundAdv`**. -/
theorem romBoundAdv (r : LeafRange) :
    leanXMSS.Transfer.RomBoundAdv leanXMSS.Generic.xofReadingOf.cut (schemeWithHash r)
      romAdversaryBound leanXMSS.Generic.lifetime :=
  fun q main hq _ ↦ pruned_rom_security r q main hq

/-- The full-index pruned scheme over the two hash oracles: signing is active on `ActiveLeaf r` and
returns `none` outside it; verification accepts any leaf index. -/
noncomputable def xmssSchemeWithHash (r : LeafRange) :
    SchemeWithTwoHashes HashOutput XofOutput XofRead MasterSeed PublicKey Generic.SecretKey
      (LeafIndex × Message) (Option Generic.Signature) (LeafIndex × Message × Generic.Signature) where
  sample := sampleMasterSeed
  keygen seed := keygenRangeWithHash (m := OracleComp SchemeHashSpec) r seed
  sign sk req :=
    if ActiveLeaf r req.1 then signRangeWithHash (m := OracleComp SchemeHashSpec) r sk req.1 req.2
    else pure none
  verify pk f := verifyWithHash (m := OracleComp SchemeHashSpec) pk f.1 f.2.1 f.2.2
  win log f :=
    decide (NoIndexReused log ∧ ¬SignerReturnedForgery log (f.1, f.2.1) f.2.2)

/-- Filter a full-index ROM adversary's signing queries to active leaves of range `r`, answering
inactive signing requests locally with `none`. -/
private def filterActiveRoImpl (r : LeafRange) :
    QueryImpl (World HashOutput XofOutput + (LeafIndex × Message →ₒ Option Generic.Signature))
      (OracleComp (World HashOutput XofOutput + (ActiveSigningRequest r →ₒ Option Generic.Signature)))
  | .inl t => liftM ((World HashOutput XofOutput +
      (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inl t))
  | .inr req =>
      if h : ActiveLeaf r req.1 then
        liftM ((World HashOutput XofOutput +
          (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inr ⟨⟨req.1, h⟩, req.2⟩))
      else pure none

private theorem filterActiveLog_sublist' (r : LeafRange)
    (L : QueryLog (LeafIndex × Message →ₒ Option Generic.Signature)) :
    ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val).Sublist (L.map fun e ↦ e.1.1) := by
  induction L with
  | nil => simp [filterActiveLog]
  | cons hd tl ih =>
      obtain ⟨req, ans⟩ := hd
      simp only [filterActiveLog, List.map_cons]
      split_ifs
      · exact ih.cons_cons _
      · exact ih.cons _

private theorem mem_of_mem_filterActiveLog' (r : LeafRange)
    {L : QueryLog (LeafIndex × Message →ₒ Option Generic.Signature)}
    {e : (_ : ActiveSigningRequest r) × Option Generic.Signature}
    (he : e ∈ filterActiveLog r L) :
    ⟨(e.1.leafIndex.val, e.1.message), e.2⟩ ∈ L := by
  induction L with
  | nil => simp [filterActiveLog] at he
  | cons hd tl ih =>
      obtain ⟨req, ans⟩ := hd
      simp only [filterActiveLog] at he
      split_ifs at he
      · rcases List.mem_cons.mp he with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih htl)
      · exact List.mem_cons_of_mem _ (ih he)

private theorem filterActiveLog_win_hash (r : LeafRange)
    (L : QueryLog (LeafIndex × Message →ₒ Option Generic.Signature))
    (f : LeafIndex × Message × Generic.Signature)
    (h : (xmssSchemeWithHash r).win L f = true) :
    (schemeWithHash r).win (filterActiveLog r L) ⟨f.1, f.2.1, f.2.2⟩ = true := by
  simp only [xmssSchemeWithHash, NoIndexReused, decide_eq_true_eq] at h
  simp only [schemeWithHash, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have hnodup : ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val).Nodup :=
      h.1.sublist (filterActiveLog_sublist' r L)
    rw [show ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val) =
        ((filterActiveLog r L).map fun e ↦ e.1.leafIndex).map Subtype.val by
      rw [List.map_map]; rfl] at hnodup
    exact List.Nodup.of_map Subtype.val hnodup
  · rintro ⟨entry, hentry, hidx, hmsg, hsig⟩
    exact h.2 ⟨_, mem_of_mem_filterActiveLog' r hentry, Prod.ext hidx hmsg, hsig⟩

private theorem romPhase_filterActive (r : LeafRange) (sk : Generic.SecretKey) {α : Type}
    (oa : OracleComp (World HashOutput XofOutput + (LeafIndex × Message →ₒ Option Generic.Signature)) α) :
    (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
        (WriterT (QueryLog (ActiveSigningRequest r →ₒ Option Generic.Signature))
          (OracleComp (World HashOutput XofOutput))) +
        signingOracle xofReadingOf.cut (schemeWithHash r) sk)
      (simulateQ (filterActiveRoImpl r) oa)).run =
    (fun z ↦ (z.1, filterActiveLog r z.2)) <$>
      (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
          (WriterT (QueryLog (LeafIndex × Message →ₒ Option Generic.Signature))
            (OracleComp (World HashOutput XofOutput))) +
          signingOracle xofReadingOf.cut (xmssSchemeWithHash r) sk) oa).run := by
  have hmap_inl : ∀ {Req' Resp' β : Type}
      (S : SchemeWithTwoHashes HashOutput XofOutput XofRead MasterSeed PublicKey Generic.SecretKey
        Req' Resp' β)
      (t : (World HashOutput XofOutput).Domain)
      (k : (World HashOutput XofOutput).Range t →
        OracleComp (World HashOutput XofOutput + (Req' →ₒ Resp')) α),
      (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
          (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World HashOutput XofOutput))) +
          signingOracle xofReadingOf.cut S sk)
        (liftM ((World HashOutput XofOutput + (Req' →ₒ Resp')).query (.inl t)) >>= k)).run =
      liftM ((World HashOutput XofOutput).query t) >>= fun u ↦
        (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
            (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World HashOutput XofOutput))) +
            signingOracle xofReadingOf.cut S sk) (k u)).run := by
    intro Req' Resp' β S t k
    have h1 : (liftM ((World HashOutput XofOutput).query t) :
        WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World HashOutput XofOutput)) _).run =
        (fun u ↦ (u, [])) <$> (liftM ((World HashOutput XofOutput).query t) :
          OracleComp (World HashOutput XofOutput) _) := rfl
    simp [simulateQ_bind, h1]
  have hmap_inr : ∀ {Req' Resp' β : Type}
      (S : SchemeWithTwoHashes HashOutput XofOutput XofRead MasterSeed PublicKey Generic.SecretKey
        Req' Resp' β)
      (req : Req')
      (k : Resp' → OracleComp (World HashOutput XofOutput + (Req' →ₒ Resp')) α),
      (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
          (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World HashOutput XofOutput))) +
          signingOracle xofReadingOf.cut S sk)
        (liftM ((World HashOutput XofOutput + (Req' →ₒ Resp')).query (.inr req)) >>= k)).run =
      simulateQ (hashW xofReadingOf.cut) (S.sign sk req) >>= fun u ↦
        (fun z ↦ (z.1, (⟨req, u⟩ : (_ : Req') × Resp') :: z.2)) <$>
          (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
              (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World HashOutput XofOutput))) +
              signingOracle xofReadingOf.cut S sk) (k u)).run := by
    intro Req' Resp' β S req k
    simp [simulateQ_bind, signingOracle]
  induction oa using OracleComp.inductionOn with
  | pure a => simp [filterActiveLog]
  | query_bind t k ih =>
      rcases t with t | req
      · have hR : simulateQ (filterActiveRoImpl r)
            (liftM ((World HashOutput XofOutput +
              (LeafIndex × Message →ₒ Option Generic.Signature)).query (.inl t)) >>= k) =
            liftM ((World HashOutput XofOutput +
              (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inl t)) >>= fun u ↦
              simulateQ (filterActiveRoImpl r) (k u) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        rw [hR, hmap_inl, hmap_inl, map_bind]
        exact bind_congr fun u ↦ ih u
      · rw [simulateQ_bind, simulateQ_spec_query, hmap_inr]
        by_cases hact : ActiveLeaf r req.1
        · have hR : ((filterActiveRoImpl r (.inr req)) >>= fun u ↦
              simulateQ (filterActiveRoImpl r) (k u)) =
              liftM ((World HashOutput XofOutput +
                (ActiveSigningRequest r →ₒ Option Generic.Signature)).query
                (.inr ⟨⟨req.1, hact⟩, req.2⟩)) >>= fun u ↦
                  simulateQ (filterActiveRoImpl r) (k u) := by
            simp [filterActiveRoImpl, hact]
          rw [hR, hmap_inr, map_bind]
          have hsign : (xmssSchemeWithHash r).sign sk req =
              (schemeWithHash r).sign sk ⟨⟨req.1, hact⟩, req.2⟩ := by
            simp [xmssSchemeWithHash, schemeWithHash, hact]
          rw [hsign]
          refine bind_congr fun u ↦ ?_
          rw [ih u, Functor.map_map, Functor.map_map]
          congr 1; funext z
          simp [filterActiveLog, hact]
        · have hR : ((filterActiveRoImpl r (.inr req)) >>= fun u ↦
              simulateQ (filterActiveRoImpl r) (k u)) =
              simulateQ (filterActiveRoImpl r) (k none) := by
            simp [filterActiveRoImpl, hact]
          have hsign : (xmssSchemeWithHash r).sign sk req = pure none := by
            simp [xmssSchemeWithHash, hact]
          rw [hR, hsign, simulateQ_pure, pure_bind, Functor.map_map, ih none]
          congr 1; funext z
          simp [filterActiveLog, hact]

/-- **Static-`r` ROM bound for `xmssSchemeWithHash r`** (full `2^32` leaf index interface). -/
theorem romBoundAdv_xmssSchemeWithHash (r : LeafRange) :
    RomBoundAdv xofReadingOf.cut (xmssSchemeWithHash r) romAdversaryBound lifetime := by
  intro q main hq hm
  let liftMain : PublicKey →
      OracleComp (World HashOutput XofOutput + (ActiveSigningRequest r →ₒ Option Generic.Signature))
        Generic.Forgery :=
    fun pk ↦ (fun f ↦ ⟨f.1, f.2.1, f.2.2⟩) <$> simulateQ (filterActiveRoImpl r) (main pk)
  have hle : Pr{let res ← romExperiment xofReadingOf.cut (xmssSchemeWithHash r) main}[res.1 = true] ≤
      Pr{let res ← romExperiment xofReadingOf.cut (schemeWithHash r) liftMain}[res.1 = true] := by
    rw [prob_romExperiment, prob_romExperiment]
    unfold romGame
    rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map]
    simp only [simulateQ_bind, StateT.run_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
    dsimp only [liftMain]
    have hmap : (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
          (WriterT (QueryLog (ActiveSigningRequest r →ₒ Option Generic.Signature))
            (OracleComp (World HashOutput XofOutput))) +
          signingOracle xofReadingOf.cut (schemeWithHash r) keys.1.2)
        ((fun f : LeafIndex × Message × Generic.Signature ↦ (⟨f.1, f.2.1, f.2.2⟩ : Generic.Forgery)) <$>
          simulateQ (filterActiveRoImpl r) (main keys.1.1))).run =
        (fun z ↦ (⟨z.1.1, z.1.2.1, z.1.2.2⟩, filterActiveLog r z.2)) <$>
          (simulateQ (QueryImpl.ofLift (World HashOutput XofOutput)
            (WriterT (QueryLog (LeafIndex × Message →ₒ Option Generic.Signature))
              (OracleComp (World HashOutput XofOutput))) +
            signingOracle xofReadingOf.cut (xmssSchemeWithHash r) keys.1.2)
            (main keys.1.1)).run := by
      rw [simulateQ_map, WriterT.run_map, romPhase_filterActive, Functor.map_map]
    rw [hmap, simulateQ_map, StateT.run_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
    simp only [simulateQ_pure, StateT.run_pure, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun v ↦ mul_le_mul' le_rfl ?_
    simp only [prEvent_pure, Bool.and_eq_true]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨filterActiveLog_win_hash r z.1.2 z.1.1 h1.1, h1.2⟩).elim
    · exact zero_le
    · exact le_rfl
  refine hle.trans (romBoundAdv r q liftMain ?_ ?_)
  · intro pk
    refine isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _ (fun t ↦ ?_) (hq pk))
    rcases t with t | req
    · dsimp only [filterActiveRoImpl]
      exact (isWeightBound_query advHashCalls (.inl t)).mono (by cases t <;> simp [advHashCalls])
    · dsimp only [filterActiveRoImpl, advHashCalls]
      split_ifs
      · exact isWeightBound_query advHashCalls (.inr _)
      · exact isWeightBound_pure _ _ 0
  · intro pk
    refine isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _ (fun t ↦ ?_) (hm pk))
    rcases t with t | req
    · dsimp only [filterActiveRoImpl]
      exact (isWeightBound_query requestCalls (.inl t)).mono (by simp [requestCalls])
    · dsimp only [filterActiveRoImpl, requestCalls]
      split_ifs
      · exact isWeightBound_query requestCalls (.inr _)
      · exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le _)

/-! ## `UsesSeedParam` verification for `xmssSchemeWithHash` -/

private theorem allQueriesSatisfy_sequenceFin {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α : Type} {Q : ι → Prop} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α),
      (∀ i, AllQueriesSatisfy (f i) Q) → AllQueriesSatisfy (sequenceFin f) Q
  | 0, _, _ => by
      simp [sequenceFin]
  | n + 1, f, hf => by
      rw [sequenceFin]
      exact allQueriesSatisfy_bind (hf 0) fun _ ↦
        allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin (fun i ↦ f i.succ)
          (fun i ↦ hf i.succ)) fun _ ↦ allQueriesSatisfy_pure _ _

private theorem allQueriesSatisfy_walkChain {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {stepFunctionCount : ℕ} {Q : ι → Prop}
    (step : Fin stepFunctionCount → Digest → OracleComp spec Digest)
    (hstep : ∀ s x, AllQueriesSatisfy (step s x) Q) :
    ∀ (start steps : ℕ) (init : Digest), AllQueriesSatisfy (walkChain step start steps init) Q
  | _, 0, _ => by simp [walkChain]
  | start, steps + 1, init => by
      simp only [walkChain]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_walkChain step hstep start steps init)
        fun next ↦ ?_
      split_ifs
      · exact hstep _ next
      · exact allQueriesSatisfy_pure _ _

private theorem allQueriesSatisfy_foldPath {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {Q : ι → Prop} (combine : ℕ → ℕ → HashSig.HashInput → OracleComp spec Digest)
    (hcomb : ∀ l n x, x.length = 36 → AllQueriesSatisfy (combine l n x) Q)
    (idx : ℕ) (sibling : ℕ → Digest) :
    ∀ (depth : ℕ) (leaf : Digest),
      AllQueriesSatisfy (foldPath combine idx sibling depth leaf) Q
  | 0, _ => by simp [foldPath]
  | depth + 1, leaf => by
      simp only [foldPath]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_foldPath combine hcomb idx sibling depth leaf)
        fun cur ↦ ?_
      split_ifs
      · exact hcomb depth _ _ (by simp [nodePayload, littleEndianBytes])
      · exact hcomb depth _ _ (by simp [nodePayload, littleEndianBytes])

private theorem length_addressBytes (f : AddressFields) : (addressBytes f).length = 22 := by
  simp [addressBytes, bigEndianBytes]

theorem extractSeedBytes_keysInputRange (r : LeafRange) (seed : MasterSeed) :
    extractSeedBytes (keysInputRange r seed) = some (littleEndianBytes 32 seed) := by
  unfold keysInputRange
  exact extractSeedBytes_append
    (by simp [length_keysTagRange, length_addressBytes]) (by simp [littleEndianBytes])

private theorem extractSeedBytes_secretsInput (P : PublicParameter) (key : LeafIndex)
    (seed : MasterSeed) :
    extractSeedBytes (secretsInput P key seed) = some (littleEndianBytes 32 seed) := by
  unfold secretsInput thInput hasherInput
  exact extractSeedBytes_append
    (by simp [littleEndianBytes, length_addressBytes]) (by simp [littleEndianBytes])

private theorem extractSeedBytes_surrogateInput (P : PublicParameter) (level node : ℕ)
    (seed : MasterSeed) :
    extractSeedBytes (surrogateInput P level node seed) = some (littleEndianBytes 32 seed) := by
  unfold surrogateInput thInput hasherInput
  exact extractSeedBytes_append
    (by simp [littleEndianBytes, length_addressBytes]) (by simp [littleEndianBytes])

private theorem extractParamBytes_thInput (P : PublicParameter) (fields : AddressFields)
    (payload : HashSig.HashInput)
    (hlen : payload.length = 18 ∨ payload.length = 36 ∨ payload.length = 1296) :
    extractParamBytes (thInput P fields payload) = some (littleEndianBytes 18 P) := by
  unfold thInput hasherInput
  refine extractParamBytes_th (by simp [littleEndianBytes]) ?_
  have h1 : (littleEndianBytes 18 P).length = 18 := by simp [littleEndianBytes]
  have h2 : (addressBytes fields).length = 22 := length_addressBytes fields
  rcases hlen with h | h | h
  · left; simp [h1, h2, h]
  · right; left; simp [h1, h2, h]
  · right; right; simp [h1, h2, h]

private theorem extractParamBytes_digestInput (R : Randomizer) (P : PublicParameter)
    (root : Digest) (m : Message) (key : LeafIndex) :
    extractParamBytes (digestInput R P root m key) = some (littleEndianBytes 18 P) := by
  unfold digestInput
  have hassoc : bigEndianBytes 18 R ++ littleEndianBytes 18 P ++ littleEndianBytes 18 root ++
      frame ++ littleEndianBytes 36 m ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val) =
      bigEndianBytes 18 R ++ littleEndianBytes 18 P ++
        (littleEndianBytes 18 root ++ frame ++ littleEndianBytes 36 m ++
          bigEndianBytes 4 (BitVec.ofNat 32 key.val)) := by
    simp [List.append_assoc]
  rw [hassoc]
  refine extractParamBytes_digest (by simp [bigEndianBytes]) (by simp [littleEndianBytes]) ?_
  right
  simp [bigEndianBytes, littleEndianBytes, frame, context]

private theorem extractParamBytes_randomizerInput (prfKey : PrfKey) (P : PublicParameter)
    (m : Message) (key : LeafIndex) :
    extractParamBytes (randomizerInput prfKey P m key) = some (littleEndianBytes 18 P) := by
  unfold randomizerInput
  have hassoc : littleEndianBytes 32 prfKey ++ littleEndianBytes 18 P ++ frame ++
      littleEndianBytes 36 m ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val) =
      littleEndianBytes 32 prfKey ++ littleEndianBytes 18 P ++
        (frame ++ littleEndianBytes 36 m ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val)) := by
    simp [List.append_assoc]
  rw [hassoc]
  refine extractParamBytes_prf (by simp [littleEndianBytes]) (by simp [littleEndianBytes]) ?_
  simp [littleEndianBytes, bigEndianBytes, frame, context]

private theorem allQ_hash {P : SchemeHashSpec.Domain → Prop} (x : HashSig.HashInput)
    (hx : P (.inl x)) :
    AllQueriesSatisfy (oracleHashWithHash (m := OracleComp SchemeHashSpec) x) P := by
  change AllQueriesSatisfy (liftM (SchemeHashSpec.query (.inl x))) P
  rw [allQueriesSatisfy_query_iff]
  exact hx

private theorem allQ_xof {P : SchemeHashSpec.Domain → Prop} (x : HashSig.HashInput) (rd : XofRead)
    (hx : P (.inr (x, rd))) :
    AllQueriesSatisfy (xofWithHash (m := OracleComp SchemeHashSpec) x rd) P := by
  change AllQueriesSatisfy (liftM (SchemeHashSpec.query (.inr (x, rd)))) P
  rw [allQueriesSatisfy_query_iff]
  exact hx

private theorem uses_thWithHash (seed : MasterSeed) (P : PublicParameter) (fields : AddressFields)
    (payload : HashSig.HashInput)
    (hlen : payload.length = 18 ∨ payload.length = 36 ∨ payload.length = 1296) :
    AllQueriesSatisfy (thWithHash (m := OracleComp SchemeHashSpec) P fields payload)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) :=
  allQueriesSatisfy_bind (allQ_hash _ (extractParamBytes_thInput P fields payload hlen))
    fun _ ↦ allQueriesSatisfy_pure _ _

private theorem uses_chainWalkWithHash (seed : MasterSeed) (P : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (start steps : ℕ) (init : Digest) :
    AllQueriesSatisfy
      (chainWalkWithHash (m := OracleComp SchemeHashSpec) P key chainIdx start steps init)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) :=
  allQueriesSatisfy_walkChain _
    (fun s v ↦ uses_thWithHash seed P _ _ (Or.inl (by simp [littleEndianBytes]))) start steps init

private theorem uses_otsSecretsWithHash (seed : MasterSeed) (P : PublicParameter) (key : LeafIndex) :
    AllQueriesSatisfy (otsSecretsWithHash (m := OracleComp SchemeHashSpec) P key seed)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) :=
  allQueriesSatisfy_bind (allQ_xof _ _ (extractSeedBytes_secretsInput P key seed))
    fun _ ↦ allQueriesSatisfy_pure _ _

private theorem uses_oneTimePublicKeyWithHash (seed : MasterSeed) (P : PublicParameter)
    (key : LeafIndex) :
    AllQueriesSatisfy (oneTimePublicKeyWithHash (m := OracleComp SchemeHashSpec) P key seed)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) := by
  unfold oneTimePublicKeyWithHash
  exact allQueriesSatisfy_bind (uses_otsSecretsWithHash seed P key) fun _ ↦
    allQueriesSatisfy_sequenceFin _ fun c ↦ uses_chainWalkWithHash seed P key c _ _ _

private theorem uses_leafHashWithHash (seed : MasterSeed) (P : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    AllQueriesSatisfy (leafHashWithHash (m := OracleComp SchemeHashSpec) P key endpoints)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) :=
  uses_thWithHash seed P _ _ (Or.inr (Or.inr (by
    rw [digestsPayload]
    exact (List.length_flatMap (f := fun d : Digest ↦ littleEndianBytes 18 d)
      (l := List.ofFn endpoints)).trans (by
        simp only [littleEndianBytes, List.length_ofFn, List.map_const', List.sum_replicate,
          smul_eq_mul]
        rfl))))

private theorem uses_surrogateNodeWithHash (seed : MasterSeed) (P : PublicParameter)
    (level node : ℕ) :
    AllQueriesSatisfy (surrogateNodeWithHash (m := OracleComp SchemeHashSpec) P level node seed)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P)) :=
  allQueriesSatisfy_bind (allQ_xof _ _ (extractSeedBytes_surrogateInput P level node seed))
    fun _ ↦ allQueriesSatisfy_pure _ _

private theorem uses_treeNodeRangeWithHash (r : LeafRange) (seed : MasterSeed) (P : PublicParameter) :
    ∀ level node,
      AllQueriesSatisfy (treeNodeRangeWithHash (m := OracleComp SchemeHashSpec) r P seed level node)
        (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P))
  | 0, node => by
      simp only [treeNodeRangeWithHash]
      split_ifs
      · exact allQueriesSatisfy_bind (uses_oneTimePublicKeyWithHash seed P _) fun eps ↦
          uses_leafHashWithHash seed P _ eps
      · exact uses_surrogateNodeWithHash seed P 0 node
  | level + 1, node => by
      simp only [treeNodeRangeWithHash]
      split_ifs
      · exact allQueriesSatisfy_bind (uses_treeNodeRangeWithHash r seed P level _) fun _ ↦
          allQueriesSatisfy_bind (uses_treeNodeRangeWithHash r seed P level _) fun _ ↦
            uses_thWithHash seed P _ _ (Or.inr (Or.inl (by simp [nodePayload, littleEndianBytes])))
      · exact uses_surrogateNodeWithHash seed P (level + 1) node

private theorem uses_otsSignFromWithHash (seed : MasterSeed) (P : PublicParameter) (root : Digest)
    (key : LeafIndex) (m : Message) (base : Randomizer) :
    ∀ attempts trial,
      AllQueriesSatisfy
        (otsSignFromWithHash (m := OracleComp SchemeHashSpec) P root key seed m base attempts trial)
        (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 P))
  | 0, _ => by simp [otsSignFromWithHash]
  | attempts + 1, trial => by
      simp only [otsSignFromWithHash]
      refine allQueriesSatisfy_bind ?_ fun d ↦ ?_
      · exact allQueriesSatisfy_bind (allQ_hash _ (extractParamBytes_digestInput _ P root m key))
          fun _ ↦ allQueriesSatisfy_pure _ _
      · cases Codeword.decode d with
        | none => exact uses_otsSignFromWithHash seed P root key m base attempts (trial + 1)
        | some enc =>
          exact allQueriesSatisfy_bind (uses_otsSecretsWithHash seed P key) fun _ ↦
            allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun c ↦
              uses_chainWalkWithHash seed P key c _ _ _) fun _ ↦ allQueriesSatisfy_pure _ _

private theorem uses_signRangeWithHash (r : LeafRange) (sk : Generic.SecretKey)
    (key : LeafIndex) (m : Message) :
    AllQueriesSatisfy (signRangeWithHash (m := OracleComp SchemeHashSpec) r sk key m)
      (UsesSeedParam (littleEndianBytes 32 sk.seed) (littleEndianBytes 18 sk.parameter)) := by
  unfold signRangeWithHash otsSignWithHash randomizerBaseWithHash
  refine allQueriesSatisfy_bind ?_ fun opt ↦ ?_
  · exact allQueriesSatisfy_bind
      (allQueriesSatisfy_bind
        (allQ_hash _ (extractParamBytes_randomizerInput sk.prfKey sk.parameter m key))
        fun _ ↦ allQueriesSatisfy_pure _ _) fun base ↦
        uses_otsSignFromWithHash sk.seed sk.parameter sk.root key m base _ _
  · cases opt with
    | none => exact allQueriesSatisfy_pure _ _
    | some _ =>
      exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun l ↦
        uses_treeNodeRangeWithHash r sk.seed sk.parameter l.val _) fun _ ↦
        allQueriesSatisfy_pure _ _

private theorem uses_verifyWithHash (seed : MasterSeed) (pk : PublicKey) (key : LeafIndex)
    (m : Message) (sig : Generic.Signature) :
    AllQueriesSatisfy (verifyWithHash (m := OracleComp SchemeHashSpec) pk key m sig)
      (UsesSeedParam (littleEndianBytes 32 seed) (littleEndianBytes 18 pk.parameter)) := by
  unfold verifyWithHash otsLeafWithHash messageDigestWithHash
  refine allQueriesSatisfy_bind ?_ fun opt ↦ ?_
  · refine allQueriesSatisfy_bind
      (allQueriesSatisfy_bind
        (allQ_hash _ (extractParamBytes_digestInput sig.randomizer pk.parameter pk.root m key))
        fun _ ↦ allQueriesSatisfy_pure _ _) fun d ↦ ?_
    cases Codeword.decode d with
    | none => exact allQueriesSatisfy_pure _ _
    | some enc =>
      exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun c ↦
        uses_chainWalkWithHash seed pk.parameter key c _ _ _) fun eps ↦
          allQueriesSatisfy_bind (uses_leafHashWithHash seed pk.parameter key eps) fun _ ↦
            allQueriesSatisfy_pure _ _
  · cases opt with
    | none => exact allQueriesSatisfy_pure _ _
    | some leaf =>
      exact allQueriesSatisfy_bind (allQueriesSatisfy_foldPath _
        (fun _ _ _ hlen ↦ uses_thWithHash seed pk.parameter _ _ (Or.inr (Or.inl hlen)))
        _ _ _ leaf) fun _ ↦ allQueriesSatisfy_pure _ _

/-- `xmssSchemeWithHash` satisfies the adaptive-range ROM lifting hypotheses. -/
noncomputable def adaptFamily_xmss :
    @AdaptFamily MasterSeed PublicKey Generic.SecretKey (LeafIndex × Message)
      (Option Generic.Signature) (LeafIndex × Message × Generic.Signature)
      xmssSchemeWithHash inferInstance inferInstance (SampleableType.ofFintype MasterSeed) :=
  letI : SampleableType MasterSeed := SampleableType.ofFintype MasterSeed
  { hcard := Fintype.card_bitVec 256
    seedBytes := littleEndianBytes 32
    seedBytes_inj := littleEndianBytes_inj 32
    hsample := fun _ ↦ rfl
    keysIn := keysInputRange
    hkeysIn := extractSeedBytes_keysInputRange
    keygenRest := fun r seed out ↦ do
      let root ← treeNodeRangeWithHash (m := OracleComp SchemeHashSpec) r (keyParameter out) seed
        logLifetime 0
      pure (⟨root, keyParameter out⟩, ⟨seed, keyParameter out, keyPrf out, root⟩)
    hkeygen := fun r seed ↦ by
      simp only [xmssSchemeWithHash, keygenRangeWithHash, deriveKeysRangeWithHash, xofWithHash,
        bind_assoc, pure_bind]
      rfl
    hrest_q := fun r seed out ↦ by
      have hparam : paramOfOut out = littleEndianBytes 18 (keyParameter out) := by
        simp [paramOfOut, keyParameter_xofPrefix_keys]
      rw [hparam]
      exact allQueriesSatisfy_bind (uses_treeNodeRangeWithHash r seed (keyParameter out) logLifetime 0)
        fun _ ↦ allQueriesSatisfy_pure _ _
    hsign_q := fun r seed out pk sk hsup req ↦ by
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsup
      obtain ⟨root, -, hEq⟩ := hsup
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hparam : paramOfOut out = littleEndianBytes 18 (keyParameter out) := by
        simp [paramOfOut, keyParameter_xofPrefix_keys]
      rw [hparam]
      dsimp only [xmssSchemeWithHash]
      split_ifs
      · exact uses_signRangeWithHash r _ req.1 req.2
      · exact allQueriesSatisfy_pure _ _
    hverify_q := fun r seed out pk sk hsup f ↦ by
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsup
      obtain ⟨root, -, hEq⟩ := hsup
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hparam : paramOfOut out = littleEndianBytes 18 (keyParameter out) := by
        simp [paramOfOut, keyParameter_xofPrefix_keys]
      rw [hparam]
      exact uses_verifyWithHash seed _ f.1 f.2.1 f.2.2 }

/-! ## Adaptive-range ROM and RPM bounds -/

private theorem romAdversaryBound_step (n : ℕ) :
    (1 : ℝ≥0∞) / 2 ^ 144 + romAdversaryBound n ≤ romAdversaryBound (n + 1) := by
  unfold romAdversaryBound
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (1 : ℝ≥0∞) / 2 ^ 144 + ((2 * n + ownModelSlack : ℕ) : ℝ≥0∞) / 2 ^ 144 ≤
      ((2 * (n + 1) + ownModelSlack : ℕ) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have hnat : 1 + (2 * n + ownModelSlack) ≤ 2 * (n + 1) + ownModelSlack := by omega
    exact_mod_cast hnat
  have h2 : ((n + verifyHashCalls : ℕ) : ℝ≥0∞) / 2 ^ 288 ≤
      ((n + 1 + verifyHashCalls : ℕ) : ℝ≥0∞) / 2 ^ 288 :=
    ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ _) _
  calc (1 : ℝ≥0∞) / 2 ^ 144 +
        (((2 * n + ownModelSlack : ℕ) : ℝ≥0∞) / 2 ^ 144 +
          (verifyHashCalls : ℝ≥0∞) / 2 ^ 256 +
          ((n + verifyHashCalls : ℕ) : ℝ≥0∞) / 2 ^ 288)
      = ((1 : ℝ≥0∞) / 2 ^ 144 + ((2 * n + ownModelSlack : ℕ) : ℝ≥0∞) / 2 ^ 144) +
          (verifyHashCalls : ℝ≥0∞) / 2 ^ 256 +
          ((n + verifyHashCalls : ℕ) : ℝ≥0∞) / 2 ^ 288 := by ring
    _ ≤ ((2 * (n + 1) + ownModelSlack : ℕ) : ℝ≥0∞) / 2 ^ 144 +
          (verifyHashCalls : ℝ≥0∞) / 2 ^ 256 +
          ((n + 1 + verifyHashCalls : ℕ) : ℝ≥0∞) / 2 ^ 288 :=
        add_le_add (add_le_add h1 le_rfl) h2

open leanXMSS.Generic.Cost.KeyGenerationAndSigning leanXMSS.Generic.Cost.Verification in
/-- **The adaptive-range pruned RPM bound** at `q` total adversary calls of `π`/`π⁻¹` and at most
`lifetime` signing requests in phase 2. -/
noncomputable def rpmBoundAdapt (q : ℕ) : ℝ≥0∞ :=
  romAdversaryBound q +
    ((0 + (q + (keygenCost + signCost) * (leanXMSS.Generic.lifetime + 1)) + verifyCost : ℕ) : ℝ≥0∞) ^ 2 /
      2 ^ 509

/-- **Adaptive-range pruned leanXMSS in the random-permutation model**: any two-phase adversary
making at most `q` total calls of `π`/`π⁻¹` across both phases and at most `lifetime` signing
requests in phase 2 wins `plainTwoPhaseGame xmssScheme` with probability at most `rpmBoundAdapt q`. -/
theorem adaptive_rpm_security (q : ℕ)
    (adversary : ForgeryAdversary LeafRange PublicKey LeafIndex Message Generic.Signature)
    (hq : TwoPhaseQueryCostAtMost adversary q)
    (hm : ∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
      ∀ pk, QueryCostAtMost (p.2 pk) signingRequestCost lifetime) :
    Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame xmssScheme adversary)}[b = true] ≤
      rpmBoundAdapt q := by
  have hrom : RomBoundAdv xofReadingOf.cut (adaptScheme xmssSchemeWithHash sampleMasterSeed)
      romAdversaryBound (lifetime + 1) :=
    @romBoundAdv_adaptScheme MasterSeed PublicKey Generic.SecretKey (LeafIndex × Message)
      (Option Generic.Signature) (LeafIndex × Message × Generic.Signature)
      inferInstance inferInstance (SampleableType.ofFintype MasterSeed)
      inferInstance inferInstance xmssSchemeWithHash adaptFamily_xmss
      lifetime romAdversaryBound romAdversaryBound_step romBoundAdv_xmssSchemeWithHash
  have hrpm : AdvantageAtMost
      ((adaptScheme xmssSchemeWithHash sampleMasterSeed).overPermutation
        keccakReading xofReadingOf.len xofReadingOf.rd)
      (lifetime + 1) rpmBoundAdapt := by
    refine advantageAtMost_of_romBoundAdv keccakReading xofReadingOf
      (adaptScheme xmssSchemeWithHash sampleMasterSeed) hrom
      (fun _ ↦ isWeightBound_pure _ _ 0)
      (fun seed req ↦ ?_)
      (fun _ f ↦ by
        change QueryCostAtMost (simulateQ permImpl (verifyWithHash f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2)) _ _
        rw [Verification.simulateQ_verifyWithHash]
        exact Generic.Cost.Verification.verify_cost _ _ _ _)
    cases req with
    | inl r =>
      change QueryCostAtMost (simulateQ permImpl ((fun ks ↦ Sum.inl ks.1) <$> keygenRangeWithHash r seed)) _ _
      rw [simulateQ_map, simulateQ_keygenRange]
      exact (isWeightBound_map _ (sufCmaScheme_generateKeys_cost r seed)).mono (Nat.le_add_right _ _)
    | inr rr =>
      rcases rr with ⟨r, req⟩
      change QueryCostAtMost (simulateQ permImpl (keygenRangeWithHash r seed >>= fun ks ↦
        Sum.inr <$> (if ActiveLeaf r req.1 then signRangeWithHash r ks.2 req.1 req.2 else pure none))) _ _
      rw [simulateQ_bind, simulateQ_keygenRange]
      refine (sufCmaScheme_generateKeys_cost r seed).bind fun ks ↦ ?_
      rw [simulateQ_map]
      split_ifs with hact
      · rw [simulateQ_signRange]
        exact isWeightBound_map _ (sufCmaScheme_sign_cost r ks.2 ⟨⟨req.1, hact⟩, req.2⟩)
      · exact (isWeightBound_map _ (isWeightBound_pure _ _ 0)).mono (Nat.zero_le _)
  have hgame : Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame xmssScheme adversary)}[b = true] ≤
      Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame
        ((adaptScheme xmssSchemeWithHash sampleMasterSeed).overPermutation
          keccakReading xofReadingOf.len xofReadingOf.rd)
        (wrapTwoPhase adversary))}[b = true] := by
    refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
    have htwo : plainTwoPhaseGame xmssScheme adversary =
        (do let (r, cont) ← adversary
            let seed ← liftM sampleMasterSeed
            let (pk, sk) ← simulateQ permImpl ((xmssSchemeWithHash r).keygen seed)
            let (f, log) ← phase (fun req ↦ simulateQ permImpl ((xmssSchemeWithHash r).sign sk req))
              (cont pk)
            let v ← simulateQ permImpl ((xmssSchemeWithHash r).verify pk f)
            pure ((xmssSchemeWithHash r).win log f && v)) := by
      unfold plainTwoPhaseGame
      refine bind_congr fun pair ↦ bind_congr fun seed ↦ ?_
      dsimp only [xmssScheme, xmssSchemeWithHash, SignatureScheme.toSufCma]
      rw [simulateQ_keygenRange, bind_map_left]
      refine bind_congr fun keys ↦ ?_
      have hsign : (fun req : LeafIndex × Message ↦
            if ActiveLeaf pair.1 req.1 then signRange queryPermutation pair.1 keys.2 req.1 req.2
            else pure none) =
          (fun req : LeafIndex × Message ↦
            simulateQ permImpl (if ActiveLeaf pair.1 req.1 then
              signRangeWithHash (m := OracleComp SchemeHashSpec) pair.1 keys.2 req.1 req.2
            else pure none)) := by
        funext req
        split_ifs
        · rw [simulateQ_signRange]
        · rw [simulateQ_pure]
      rw [hsign]
      refine bind_congr fun z ↦ ?_
      rw [Verification.simulateQ_verifyWithHash]
    rw [htwo]
    refine (prEvent_twoPhase_eq_adapt xmssSchemeWithHash sampleMasterSeed σ (fun r seed ↦ ?_)
      adversary).le
    refine ⟨Spec.runFixed σ (keygenRange queryPermutation r seed), ?_⟩
    change simulateQ (permutationImpl σ) (simulateQ permImpl (keygenRangeWithHash r seed)) = _
    rw [simulateQ_keygenRange]
    exact Spec.fixed_keygenRange (Spec.answers_permutationImpl σ) r seed
  refine hgame.trans (hrpm q (wrapTwoPhase adversary) (fun _ ↦ wrapTwoPhase_permCost adversary q ?_)
    (fun _ ↦ wrapTwoPhase_reqCost adversary lifetime hm))
  have hown : ∀ (oa : ForgeryAdversary LeafRange PublicKey LeafIndex Message Generic.Signature)
      (rem : ℕ), TwoPhaseQueryCostAtMost oa rem →
      OracleComp.construct
        (fun out rem ↦ ∀ pk, QueryCostAtMost (out.2 pk) adversaryPermutationCost rem)
        (fun t _ next rem ↦ permutationCallCost t ≤ rem ∧ ∀ u, next u (rem - permutationCallCost t))
        oa rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure p =>
      intro rem hrem
      rw [twoPhaseQueryCostAtMost_pure] at hrem
      rw [OracleComp.construct_pure]
      intro pk
      rw [← ownCalls_eq_adversaryPermutationCost]
      exact hrem pk
    | query_bind t k ih =>
      intro rem hrem
      rw [twoPhaseQueryCostAtMost_query_bind] at hrem
      rw [OracleComp.construct_query_bind]
      exact ⟨hrem.1, fun u ↦ ih u _ (hrem.2 u)⟩
  exact hown adversary q hq

open leanXMSS.Generic.Cost leanXMSS.Generic.Cost.KeyGenerationAndSigning
  leanXMSS.Generic.Cost.Verification in
private theorem permutationCallsAdapt_le (q : ℕ) :
    0 + (q + (keygenCost + signCost) * (leanXMSS.Generic.lifetime + 1)) + verifyCost ≤
      q + 2 ^ 100 := by
  have : (keygenCost + signCost) * (leanXMSS.Generic.lifetime + 1) + verifyCost ≤ 2 ^ 100 := by
    simp only [keygenCost, signCost, verifyCost, otsLeafCost, otsSignCost, openCost,
      otsSecretsCost, oneTimePublicKeyCost, treeNodeCost, treePathCost, thCost,
      leanXMSS.Generic.chainCount, leanXMSS.Generic.logLifetime, leanXMSS.Generic.lifetime,
      leanXMSS.Generic.randomizerAttemptLimit]
    norm_num
  omega

private theorem div_two_pow_eq (n k N : ℕ) (hk : k ≤ N) :
    (n : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
      ((n * 2 ^ (N - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, show k + j - k = j by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

set_option exponentiation.threshold 600 in
/-- **The adaptive-range pruned RPM bound below `2^143` calls**: at most
`(2q + ownModelSlack + 1) · 2^-144`, matching the exact 143-bit security level. -/
theorem rpmBoundAdapt_le_two (q : ℕ) (hq : q < 2 ^ 143) :
    rpmBoundAdapt q ≤ ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  set Q := 0 + (q + (leanXMSS.Generic.Cost.KeyGenerationAndSigning.keygenCost +
    leanXMSS.Generic.Cost.KeyGenerationAndSigning.signCost) * (leanXMSS.Generic.lifetime + 1)) +
    leanXMSS.Generic.Cost.Verification.verifyCost with hQdef
  have hQ : Q ≤ 2 ^ 143 + 2 ^ 100 := (permutationCallsAdapt_le q).trans (by omega)
  have hnat : (2 * q + ownModelSlack) * 2 ^ 365 + verifyHashCalls * 2 ^ 253 +
      (q + verifyHashCalls) * 2 ^ 221 + Q ^ 2 ≤
      (2 * q + (ownModelSlack + 1)) * 2 ^ 365 := by
    have hQ2 : Q ^ 2 ≤ (2 ^ 143 + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hnum : 103 * 2 ^ 253 + (2 ^ 143 + 103) * 2 ^ 221 + (2 ^ 143 + 2 ^ 100) ^ 2 ≤ 2 ^ 365 := by
      norm_num
    rw [verifyHashCalls_eq]
    clear_value Q
    nlinarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 =
      (((2 * q + (ownModelSlack + 1)) * 2 ^ (509 - 144) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 144 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBoundAdapt romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 144 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), div_two_pow_eq _ 288 509 (by norm_num),
    ← add_mul, ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

end leanXMSS.Pruned
end

end
