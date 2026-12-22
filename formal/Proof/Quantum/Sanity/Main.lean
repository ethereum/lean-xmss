module

public import Proof.Quantum.Sanity.Game
public import Proof.Spec.Eager

/-! # The quantum game on a classical adversary

An adversary of the classical game (`Model/SufCma.lean`) is embedded as an adversary of the
quantum game (`Model/Quantum/SufCma.lean`) by `ofClassical`: each permutation call becomes one
round of the superposition port on a basis input, and each signing request a classical request.
When the index type is finite with `Fintype.card Index ≤ maxSignings` (in particular for
`Spec.scheme b` with `maxSignings = 2^32`, since `NoIndexReused` caps target signings at
`2^b ≤ 2^32`), the embedded adversary has the exact same advantage in the quantum game as in the
classical game, with the quantum kinds of work read as the classical kinds of the same names
(`advantage_ofClassical`). Consequently, quantum strong unforgeability bounds the advantage of
every classical adversary (`StronglyUnforgeable.classical_advantage_le`). -/

@[expose] public section

namespace leanXMSS.QuantumSanity

open _root_.Quantum OracleComp OracleSpec Model.Quantum ENNReal MeasureTheory

variable {width : ℕ} {α : Type} {σ : Equiv.Perm Model.KeccakState}

/-- A program that runs as a classical sampler at `σ` gives each event the sampler's probability. -/
theorem Agrees.evalDist₂_apply {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : ProbComp α} (h : Agrees σ x p) (E : Set α) :
    letI : MeasurableSpace α := ⊤
    (permutationRuntime width σ).evalDist₂ .instruments x (SubState.basis ()) E =
      Pr{let a ← p}[a ∈ E] := by
  let : MeasurableSpace α := ⊤
  change ((permutationRuntime width σ).run₂ .instruments x).outcomeMeasure _ E = _
  rw [h]
  erw [outcomeMeasure_run₂_toQuantumAt_coinImpl]
  have htrace : ((SubState.basis ()).prod (permutationRuntime width σ).init).matrix.trace.re = 1 := by
    rw [SubState.trace_re_prod]
    simp [permutationRuntime, Matrix.trace]
    rfl
  rw [smul_apply, htrace, ENNReal.ofReal_one, one_smul]
  exact (prEvent_eq_evalDist p (· ∈ E) measurable_from_top).symm

/-- A program that runs as the classical sampler `p σ` at every permutation `σ` gives each event,
over a uniform random permutation, the probability of the samplers over a uniform permutation. -/
theorem runWithRandomPermutation_eq_of_agrees
    {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : Equiv.Perm Model.KeccakState → ProbComp α} (h : ∀ σ, Agrees σ x (p σ)) (E : Set α) :
    runWithRandomPermutation width x E =
      Pr{let a ← Model.uniformPermutation >>= p}[a ∈ E] := by
  let := SampleableType.ofFintype (Equiv.Perm Model.KeccakState)
  rw [runWithRandomPermutation, prEvent_bind_eq_sum_fintype, Model.uniformPermutation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, (h τ).evalDist₂_apply]

/-- The quantum kinds of work as the classical kinds of the same names. -/
def classicalKind : QueryKind ↪ Model.QueryKind where
  toFun
    | .signingRequests => .signingRequests
    | .direct => .direct
  inj' a b h := by cases a <;> cases b <;> first | rfl | cases h

@[simp] theorem classicalKind_signingRequests : classicalKind .signingRequests = .signingRequests := rfl
@[simp] theorem classicalKind_direct : classicalKind .direct = .direct := rfl

section game

variable {numUsers : ℕ} {Seed PublicKey SecretKey Index Message Signature : Type}
  [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
  (scheme : Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature)

/-- On a run whose adversary's phase counted every signing request as `signingRequests`, the quantum and
classical readings agree on the win and on each quantum kind. -/
theorem quantumResult_eq_classicalResult
    (run : (Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
      ((Fin numUsers × Message × Signature) ×
        QueryLog (Model.SigningOracle numUsers Index Message Signature) × Model.QueryCounts) ×
      (Bool × ℕ))
    (hsign : run.2.1.2.2 .signingRequests = run.2.1.2.1.length) :
    (quantumResult (adversaryView run.2.1) run.2.2.1).won = (classicalResult run).won ∧
      ∀ kind, (quantumResult (adversaryView run.2.1) run.2.2.1).counts kind =
        (classicalResult run).counts (classicalKind kind) := by
  obtain ⟨keys, ⟨⟨user, msg, sig⟩, log, counts⟩, verified, calls⟩ := run
  refine ⟨?_, fun kind ↦ ?_⟩
  · have hnodup : NoTargetIndexReused user (toSigningLog log) ↔ Model.NoIndexReused user log := by
      simp [NoTargetIndexReused, Model.NoIndexReused, toSigningLog, List.filter_map,
        Function.comp_def, List.map_map]
    have hfresh :
        (∃ entry ∈ toSigningLog log, entry.1.1 = user ∧ entry.1.2.2 = msg ∧ entry.2 = some sig) ↔
          (∃ entry ∈ log, entry.1.1 = user ∧ entry.1.2.2 = msg ∧ entry.2 = some sig) := by
      simp [toSigningLog]
    simp only [quantumResult, classicalResult, adversaryView]
    congr 1
    · congr 1
      exact decide_eq_decide.mpr hnodup
    · exact decide_eq_decide.mpr (not_congr hfresh)
  · cases kind <;>
      simp_all [quantumResult, classicalResult, adversaryView, toSigningLog,
        Model.QueryCounts.single]

/-- On a winning run whose adversary's phase never counted `targetSigningRequests`, `NoIndexReused` caps
`targetSigningRequests` at the cardinality of `Index`. -/
theorem targetSigningRequests_le_card_of_won [Fintype Index]
    (run : (Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
      ((Fin numUsers × Message × Signature) ×
        QueryLog (Model.SigningOracle numUsers Index Message Signature) × Model.QueryCounts) ×
      (Bool × ℕ))
    (htarget : run.2.1.2.2 .targetSigningRequests = 0) (hwon : (classicalResult run).won = true) :
    (classicalResult run).counts .targetSigningRequests ≤ Fintype.card Index := by
  obtain ⟨keys, ⟨⟨user, msg, sig⟩, log, counts⟩, verified, calls⟩ := run
  simp only [classicalResult, Bool.and_eq_true, decide_eq_true_eq] at hwon
  have hnodup : Model.NoIndexReused user log := hwon.1.2
  have hlen : (log.countP fun entry ↦ decide (entry.1.1 = user)) ≤ Fintype.card Index := by
    rw [List.countP_eq_length_filter]
    have hmap : ((log.filter fun entry ↦ decide (entry.1.1 = user)).map fun entry ↦ entry.1.2.1).length ≤
        Fintype.card Index := hnodup.length_le_card
    simpa [List.length_map] using hmap
  dsimp only at htarget
  simpa [classicalResult, Model.QueryCounts.single, htarget] using hlen

omit [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature] in
/-- Every run of the classical game counts every signing request as `signingRequests` and none as
`targetSigningRequests` in the adversary's phase. -/
theorem counts_of_mem_support_classicalRun
    (adversary : Model.Adversary numUsers PublicKey Index Message Signature)
    {run} (hrun : run ∈ support (classicalRun scheme adversary)) :
    run.2.1.2.2 .signingRequests = run.2.1.2.1.length ∧ run.2.1.2.2 .targetSigningRequests = 0 := by
  simp only [classicalRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrun
  obtain ⟨keys, -, z, hz, v, -, rfl⟩ := hrun
  exact ⟨signingRequests_eq_length_of_mem_support scheme _ _ [] 0 rfl z hz,
    targetSigningRequests_eq_zero_of_mem_support scheme _ _ [] 0 rfl z hz⟩

/-- **The classical advantage is at most the quantum advantage of the embedded adversary**, for
every `maxSignings` (without assuming `Index` is finite). -/
theorem classical_advantage_le_ofClassical {width : ℕ} (hw : 0 < width) (maxSignings : ℕ)
    (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Model.Adversary numUsers PublicKey Index Message Signature) :
    Model.advantage scheme maxSignings (countingMode.map classicalKind) q adversary ≤
      advantage scheme width countingMode q (ofClassical hw adversary) := by
  rw [advantage, runWithRandomPermutation_eq_of_agrees
      (fun σ ↦ agrees_forgeryGame scheme hw adversary),
    Model.advantage, (Model.runWithRandomPermutation_evalDistEq _).prEvent_eq,
    forgeryGame_eq_map_classicalRun]
  simp only [simulateQ_map, ← map_bind, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun run hrun ⟨hwon_c, hwork_c, _⟩ ↦ ?_
  simp only [mem_support_bind_iff] at hrun
  obtain ⟨σ, -, hrun⟩ := hrun
  obtain ⟨hsign, -⟩ := counts_of_mem_support_classicalRun scheme adversary
    (support_simulateQ_subset _ _ hrun)
  obtain ⟨hwon, hcounts⟩ := quantumResult_eq_classicalResult run hsign
  simp only [Set.mem_ofPred_eq, hwon, QueryCounts.work, Model.QueryCounts.work,
    Finset.sum_map, hcounts] at hwork_c ⊢
  exact ⟨hwon_c, hwork_c⟩

/-- **The quantum game on an embedded classical adversary.** For `width ≥ 1`, whenever `Index` is
finite with `Fintype.card Index ≤ maxSignings` (for instance `Spec.scheme b` with
`maxSignings = 2^32`), the classical adversary `adversary`, run as the quantum adversary
`ofClassical hw adversary`, has in the quantum game the exact same advantage as in the classical
game, with the counting mode read as the classical kinds of the same names. -/
theorem advantage_ofClassical [Fintype Index] {width : ℕ} (hw : 0 < width) {maxSignings : ℕ}
    (hmax : Fintype.card Index ≤ maxSignings)
    (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Model.Adversary numUsers PublicKey Index Message Signature) :
    advantage scheme width countingMode q (ofClassical hw adversary) =
      Model.advantage scheme maxSignings (countingMode.map classicalKind) q adversary := by
  rw [advantage, runWithRandomPermutation_eq_of_agrees
      (fun σ ↦ agrees_forgeryGame scheme hw adversary),
    Model.advantage, (Model.runWithRandomPermutation_evalDistEq _).prEvent_eq,
    forgeryGame_eq_map_classicalRun]
  simp only [simulateQ_map, ← map_bind, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun run hrun ↦ ?_
  simp only [mem_support_bind_iff] at hrun
  obtain ⟨σ, -, hrun⟩ := hrun
  obtain ⟨hsign, htarget⟩ := counts_of_mem_support_classicalRun scheme adversary
    (support_simulateQ_subset _ _ hrun)
  obtain ⟨hwon, hcounts⟩ := quantumResult_eq_classicalResult run hsign
  simp only [Set.mem_ofPred_eq, hwon, QueryCounts.work, Model.QueryCounts.work,
    Finset.sum_map, hcounts]
  exact ⟨fun ⟨hw', hwk⟩ ↦ ⟨hw', hwk, (targetSigningRequests_le_card_of_won run htarget hw').trans hmax⟩,
    fun ⟨hw', hwk, _⟩ ↦ ⟨hw', hwk⟩⟩

/-- **Quantum strong unforgeability bounds every classical adversary.** For `width ≥ 1`, if the
scheme is strongly unforgeable in the quantum game, then for every number of users from `1` to
`maxUsers`, every `maxSignings`, and every counting mode containing the classical kinds of
`countingMode`, every classical adversary has advantage at most `bound` in the classical game. -/
theorem StronglyUnforgeable.classical_advantage_le {maxUsers width maxSignings : ℕ}
    {countingMode : Finset QueryKind} {q : ℕ} {bound : ℝ≥0∞} (hw : 0 < width)
    (h : StronglyUnforgeable scheme maxUsers width countingMode q bound)
    (h₁ : 1 ≤ numUsers) (h₂ : numUsers ≤ maxUsers)
    {classicalMode : Finset Model.QueryKind} (hmode : countingMode.map classicalKind ⊆ classicalMode)
    (adversary : Model.Adversary numUsers PublicKey Index Message Signature) :
    Model.advantage scheme maxSignings classicalMode q adversary ≤ bound := by
  refine le_trans ?_ ((classical_advantage_le_ofClassical scheme hw maxSignings countingMode q
    adversary).trans (h numUsers h₁ h₂ (ofClassical hw adversary)))
  refine prEvent_mono _ _ _ fun result ⟨hwon, hwork, htarget⟩ ↦ ⟨hwon, le_trans ?_ hwork, htarget⟩
  exact Finset.sum_le_sum_of_subset hmode

end game

end leanXMSS.QuantumSanity
