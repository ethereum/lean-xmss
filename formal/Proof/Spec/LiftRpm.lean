module

public import Proof.Spec.Fixed
public import Proof.Generic.Definitions

@[expose] public section

/-!
# The proofs' scheme under a fixed permutation

The algorithms of `Proof/Generic/Definitions.lean` over `π` (`queryPermutation`) draw no coin: under an
implementation that answers `π` by a fixed permutation `σ` they return with certainty their values
in `Id` over `σ`.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-- `σ` as a permutation in `Id`. -/
abbrev idπ : KeccakState → Id KeccakState := fun s ↦ σ s

/-! ## The combinators -/

section Combinators

variable {σ} {impl : QueryImpl RandomPermutationOracles ProbComp}

theorem runFixed_sequenceFin {α : Type} :
    ∀ {n : ℕ} {c : Fin n → OracleComp RandomPermutationOracles α} {c' : Fin n → Id α},
      (∀ i, runFixed σ (c i) = c' i) → runFixed σ (sequenceFin c) = sequenceFin (m := Id) c'
  | 0, _, _, _ => by simp [sequenceFin]; rfl
  | n + 1, c, c', h => by
    simp only [sequenceFin, runFixed_bind, runFixed_pure]
    rw [runFixed_sequenceFin (c' := fun i : Fin n ↦ c' i.succ) fun i ↦ h _, h]
    rfl

theorem Fixed.sequenceFin {α : Type} :
    ∀ {n : ℕ} {c : Fin n → OracleComp RandomPermutationOracles α},
      (∀ i, Fixed σ impl (c i)) → Fixed σ impl (OverPermutation.sequenceFin c)
  | 0, _, _ => .pure _
  | _ + 1, _, h => .bind (h 0) fun _ ↦ .bind (Fixed.sequenceFin fun _ ↦ h _) fun _ ↦ .pure _

theorem runFixed_walkChain {top : ℕ}
    {step : Fin top → Digest → OracleComp RandomPermutationOracles Digest}
    {step' : Fin top → Digest → Id Digest} (h : ∀ t v, runFixed σ (step t v) = step' t v) :
    ∀ (start steps : ℕ) (value : Digest),
      runFixed σ (walkChain step start steps value) = walkChain (m := Id) step' start steps value
  | _, 0, _ => by simp [walkChain]; rfl
  | start, steps + 1, value => by
    simp only [walkChain, runFixed_bind]
    rw [runFixed_walkChain h]
    split
    · exact h _ _
    · simp only [runFixed_pure]; rfl

theorem Fixed.walkChain {top : ℕ} {step : Fin top → Digest → OracleComp RandomPermutationOracles Digest}
    (h : ∀ t v, Fixed σ impl (step t v)) :
    ∀ (start steps : ℕ) (value : Digest), Fixed σ impl (OverPermutation.walkChain step start steps value)
  | _, 0, _ => .pure _
  | start, steps + 1, value => .bind (Fixed.walkChain h start steps value) fun _ ↦
      .dite _ (fun _ ↦ h _ _) fun _ ↦ .pure _

theorem runFixed_foldPath {node : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest}
    {node' : ℕ → ℕ → HashInput → Id Digest} (h : ∀ l i x, runFixed σ (node l i x) = node' l i x)
    (idx : ℕ) (sib : ℕ → Digest) :
    ∀ (levels : ℕ) (value : Digest),
      runFixed σ (foldPath node idx sib levels value) = foldPath (m := Id) node' idx sib levels value
  | 0, _ => by simp [foldPath]; rfl
  | l + 1, value => by
    simp only [foldPath, runFixed_bind]
    rw [runFixed_foldPath h, h]
    rfl

theorem Fixed.foldPath {node : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest}
    (h : ∀ l i x, Fixed σ impl (node l i x)) (idx : ℕ) (sib : ℕ → Digest) :
    ∀ (levels : ℕ) (value : Digest), Fixed σ impl (OverPermutation.foldPath node idx sib levels value)
  | 0, _ => .pure _
  | l + 1, value => .bind (Fixed.foldPath h idx sib l value) fun _ ↦ h _ _ _

theorem runFixed_buildTree {kept : ℕ} {surrogate : ℕ → OracleComp RandomPermutationOracles Digest}
    {leaf : ℕ → OracleComp RandomPermutationOracles Digest}
    {node : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest}
    {surrogate' : ℕ → Id Digest} {leaf' : ℕ → Id Digest} {node' : ℕ → ℕ → HashInput → Id Digest}
    (hs : ∀ l, runFixed σ (surrogate l) = surrogate' l)
    (hl : ∀ i, runFixed σ (leaf i) = leaf' i) (hn : ∀ l i x, runFixed σ (node l i x) = node' l i x) :
    ∀ (level index : ℕ),
      runFixed σ (buildTree kept surrogate leaf node level index) =
        buildTree (m := Id) kept surrogate' leaf' node' level index
  | 0, _ => by
    simp only [buildTree]
    split
    · exact hs _
    · exact hl _
  | l + 1, index => by
    simp only [buildTree]
    split
    · exact hs _
    · simp only [runFixed_bind]
      rw [runFixed_buildTree hs hl hn, runFixed_buildTree hs hl hn, hn]
      rfl

theorem Fixed.buildTree {kept : ℕ} {surrogate : ℕ → OracleComp RandomPermutationOracles Digest}
    {leaf : ℕ → OracleComp RandomPermutationOracles Digest}
    {node : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest}
    (hs : ∀ l, Fixed σ impl (surrogate l))
    (hl : ∀ i, Fixed σ impl (leaf i)) (hn : ∀ l i x, Fixed σ impl (node l i x)) :
    ∀ (level index : ℕ), Fixed σ impl (OverPermutation.buildTree kept surrogate leaf node level index)
  | 0, _ => .ite _ (fun _ ↦ hs _) (fun _ ↦ hl _)
  | l + 1, _ => .ite _ (fun _ ↦ hs _) fun _ ↦ .bind (Fixed.buildTree hs hl hn l _) fun _ ↦
      .bind (Fixed.buildTree hs hl hn l _) fun _ ↦ hn _ _ _

end Combinators

/-! ## The algorithms: values -/

variable [Pruning]

theorem runFixed_keccakHash (input : HashInput) :
    runFixed σ (keccakHash queryPermutation input) = keccakHash (m := Id) (idπ σ) input := by
  simp only [keccakHash, runFixed_map, runFixed_keccak256With]
  rfl

theorem runFixed_xofHash (input : HashInput) (read : XofRead) :
    runFixed σ (xofHash queryPermutation input read) = xofHash (m := Id) (idπ σ) input read := by
  simp only [xofHash, runFixed_map, runFixed_shake256With]
  rfl

theorem runFixed_th (P : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    runFixed σ (Generic.th queryPermutation P fields payload) =
      Generic.th (m := Id) (idπ σ) P fields payload := by
  simp only [Generic.th, runFixed_bind, runFixed_pure, runFixed_keccakHash, id_bind, id_pure]

theorem runFixed_deriveKeys (s : MasterSeed) :
    runFixed σ (deriveKeys queryPermutation s) = deriveKeys (m := Id) (idπ σ) s := by
  simp only [deriveKeys, runFixed_bind, runFixed_pure, runFixed_xofHash, id_bind, id_pure]

theorem runFixed_chainWalk (P : PublicParameter) (key : LeafIndex) (i : ChainIndex)
    (start steps : ℕ) (value : Digest) :
    runFixed σ (chainWalk queryPermutation P key i start steps value) =
      chainWalk (m := Id) (idπ σ) P key i start steps value :=
  runFixed_walkChain (fun _ _ ↦ runFixed_th σ _ _ _) _ _ _

theorem runFixed_recoverChain (P : PublicParameter) (key : LeafIndex) (i : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) :
    runFixed σ (recoverChain queryPermutation P key i digit value) =
      recoverChain (m := Id) (idπ σ) P key i digit value :=
  runFixed_chainWalk σ _ _ _ _ _ _

theorem runFixed_messageDigest (P : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (R : Randomizer) :
    runFixed σ (messageDigest queryPermutation P root key message R) =
      messageDigest (m := Id) (idπ σ) P root key message R := by
  simp only [messageDigest, runFixed_bind, runFixed_pure, runFixed_keccakHash, id_bind, id_pure]

theorem runFixed_otsLeaf (P : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (R : Randomizer) (values : ChainIndex → Digest) :
    runFixed σ (otsLeaf queryPermutation P root key message R values) =
      otsLeaf (m := Id) (idπ σ) P root key message R values := by
  simp only [otsLeaf, runFixed_bind, runFixed_messageDigest, id_bind]
  split
  · simp only [runFixed_bind, runFixed_pure, leafHash, tweakableHash, runFixed_th, id_pure]
    rw [runFixed_sequenceFin fun i ↦ runFixed_recoverChain σ _ _ _ _ _]
  · simp only [runFixed_pure, id_pure]

theorem runFixed_treeFold (P : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest)
    (levels : ℕ) (value : Digest) :
    runFixed σ (treeFold queryPermutation P key path levels value) =
      treeFold (m := Id) (idπ σ) P key path levels value :=
  runFixed_foldPath (fun _ _ _ ↦ runFixed_th σ _ _ _) _ _ _ _

theorem runFixed_verify (pk : PublicKey) (message : Message) (signature : Generic.Signature) :
    runFixed σ (Verification.verify queryPermutation pk message signature) =
      Verification.verify (m := Id) (idπ σ) pk message signature := by
  simp only [Verification.verify, runFixed_bind, runFixed_otsLeaf, id_bind]
  split
  · simp only [runFixed_bind, runFixed_pure, runFixed_treeFold, id_pure]
  · simp only [runFixed_pure, id_pure]

theorem runFixed_otsSecrets (P : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    runFixed σ (otsSecrets queryPermutation P key seed) = otsSecrets (m := Id) (idπ σ) P key seed := by
  simp only [otsSecrets, runFixed_bind, runFixed_pure, runFixed_xofHash, id_bind, id_pure]

theorem runFixed_oneTimePublicKey (P : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    runFixed σ (oneTimePublicKey queryPermutation P key seed) =
      oneTimePublicKey (m := Id) (idπ σ) P key seed := by
  simp only [oneTimePublicKey, runFixed_bind, runFixed_otsSecrets, id_bind]
  exact runFixed_sequenceFin fun _ ↦ runFixed_chainWalk σ _ _ _ _ _ _

theorem runFixed_otsSignFrom (P : PublicParameter) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      runFixed σ (otsSignFrom queryPermutation P root key seed message base attempts trial) =
        otsSignFrom (m := Id) (idπ σ) P root key seed message base attempts trial
  | 0, _ => by simp [otsSignFrom]; rfl
  | attempts + 1, trial => by
    simp only [otsSignFrom, runFixed_bind, runFixed_messageDigest, id_bind]
    split
    · simp only [runFixed_bind, runFixed_pure, runFixed_otsSecrets, id_pure]
      rw [runFixed_sequenceFin fun _ ↦ runFixed_chainWalk σ _ _ _ _ _ _]
    · exact runFixed_otsSignFrom P root key seed message base attempts _

theorem runFixed_randomizerBaseOf (prfKey : PrfKey) (P : PublicParameter) (message : Message)
    (key : LeafIndex) :
    runFixed σ (randomizerBaseOf queryPermutation prfKey P message key) =
      randomizerBaseOf (m := Id) (idπ σ) prfKey P message key := by
  simp only [randomizerBaseOf, runFixed_bind, runFixed_pure, runFixed_keccakHash, id_bind, id_pure]

theorem runFixed_otsSign (P : PublicParameter) (prfKey : PrfKey) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) :
    runFixed σ (otsSign queryPermutation P prfKey root key seed message) =
      otsSign (m := Id) (idπ σ) P prfKey root key seed message := by
  simp only [otsSign, runFixed_bind, runFixed_randomizerBaseOf, runFixed_otsSignFrom, id_bind]

theorem runFixed_surrogate (P : PublicParameter) (seed : MasterSeed) (level : ℕ) :
    runFixed σ (surrogate queryPermutation P seed level) = surrogate (m := Id) (idπ σ) P seed level := by
  simp only [surrogate, runFixed_bind, runFixed_pure, runFixed_xofHash, id_bind, id_pure]

theorem runFixed_treeNode (P : PublicParameter) (seed : MasterSeed) (level index : ℕ) :
    runFixed σ (treeNode queryPermutation P seed level index) =
      treeNode (m := Id) (idπ σ) P seed level index :=
  runFixed_buildTree (fun _ ↦ runFixed_surrogate σ _ _ _) (fun _ ↦ by
      simp only [runFixed_bind, runFixed_oneTimePublicKey, leafHash, tweakableHash, runFixed_th]
      rfl)
    (fun _ _ _ ↦ runFixed_th σ _ _ _) _ _

theorem runFixed_treePath (P : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    runFixed σ (treePath queryPermutation P seed key) = treePath (m := Id) (idπ σ) P seed key :=
  runFixed_sequenceFin fun _ ↦ runFixed_treeNode σ _ _ _ _

theorem runFixed_keygenFromSeed (s : MasterSeed) :
    runFixed σ (keygenFromSeed queryPermutation s) = keygenFromSeed (m := Id) (idπ σ) s := by
  simp only [keygenFromSeed, runFixed_bind, runFixed_pure, runFixed_deriveKeys, runFixed_treeNode,
    id_bind, id_pure]

theorem runFixed_sign (sk : Generic.SecretKey) (key : LeafIndex) (message : Message) :
    runFixed σ (KeyGenerationAndSigning.sign queryPermutation sk key message) =
      KeyGenerationAndSigning.sign (m := Id) (idπ σ) sk key message := by
  simp only [KeyGenerationAndSigning.sign]
  split
  · simp only [runFixed_pure]; rfl
  simp only [runFixed_bind, runFixed_otsSign, id_bind]
  split
  · simp only [runFixed_bind, runFixed_pure, runFixed_treePath, id_pure]
  · simp only [runFixed_pure, id_pure]

/-! ## The algorithms: certain -/

variable {σ} {impl : QueryImpl RandomPermutationOracles ProbComp} (h : Answers σ impl)
include h

theorem fixed_keccakHash (input : HashInput) : Fixed σ impl (keccakHash queryPermutation input) :=
  .map _ (fixed_keccak256With h _)

theorem fixed_xofHash (input : HashInput) (read : XofRead) :
    Fixed σ impl (xofHash queryPermutation input read) :=
  .map _ (fixed_shake256With h _ _)

theorem fixed_xth (P : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    Fixed σ impl (Generic.th queryPermutation P fields payload) :=
  .bind (fixed_keccakHash h _) fun _ ↦ .pure _

theorem fixed_chainWalk (P : PublicParameter) (key : LeafIndex) (i : ChainIndex)
    (start steps : ℕ) (value : Digest) :
    Fixed σ impl (chainWalk queryPermutation P key i start steps value) :=
  Fixed.walkChain (fun _ _ ↦ fixed_xth h _ _ _) _ _ _

theorem fixed_xverify (pk : PublicKey) (message : Message) (signature : Generic.Signature) :
    Fixed σ impl (Verification.verify queryPermutation pk message signature) := by
  refine .bind (.bind (.bind (fixed_keccakHash h _) fun _ ↦ .pure _) fun d ↦ ?_) fun leaf ↦ ?_
  · split
    · exact .bind (.sequenceFin fun _ ↦ fixed_chainWalk h _ _ _ _ _ _) fun _ ↦
        .bind (fixed_xth h _ _ _) fun _ ↦ .pure _
    · exact .pure _
  · split
    · exact .bind (Fixed.foldPath (fun _ _ _ ↦ fixed_xth h _ _ _) _ _ _ _) fun _ ↦ .pure _
    · exact .pure _

theorem fixed_otsSecrets (P : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    Fixed σ impl (otsSecrets queryPermutation P key seed) :=
  .bind (fixed_xofHash h _ _) fun _ ↦ .pure _

theorem fixed_otsSignFrom (P : PublicParameter) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      Fixed σ impl (otsSignFrom queryPermutation P root key seed message base attempts trial)
  | 0, _ => .pure _
  | attempts + 1, trial => by
    refine .bind (.bind (fixed_keccakHash h _) fun _ ↦ .pure _) fun d ↦ ?_
    split
    · exact .bind (fixed_otsSecrets h _ _ _) fun _ ↦
        .bind (.sequenceFin fun _ ↦ fixed_chainWalk h _ _ _ _ _ _) fun _ ↦ .pure _
    · exact fixed_otsSignFrom P root key seed message base attempts _

theorem fixed_xsurrogate (P : PublicParameter) (seed : MasterSeed) (level : ℕ) :
    Fixed σ impl (surrogate queryPermutation P seed level) :=
  .bind (fixed_xofHash h _ _) fun _ ↦ .pure _

theorem fixed_treeNode (P : PublicParameter) (seed : MasterSeed) (level index : ℕ) :
    Fixed σ impl (treeNode queryPermutation P seed level index) :=
  Fixed.buildTree (fun _ ↦ fixed_xsurrogate h _ _ _) (fun _ ↦ .bind (.bind (fixed_otsSecrets h _ _ _) fun _ ↦
      .sequenceFin fun _ ↦ fixed_chainWalk h _ _ _ _ _ _) fun _ ↦ fixed_xth h _ _ _)
    (fun _ _ _ ↦ fixed_xth h _ _ _) _ _

theorem fixed_keygenFromSeed (s : MasterSeed) :
    Fixed σ impl (keygenFromSeed queryPermutation s) :=
  .bind (.bind (fixed_xofHash h _ _) fun _ ↦ .pure _) fun _ ↦
    .bind (fixed_treeNode h _ _ _ _) fun _ ↦ .pure _

theorem fixed_xsign (sk : Generic.SecretKey) (key : LeafIndex) (message : Message) :
    Fixed σ impl (KeyGenerationAndSigning.sign queryPermutation sk key message) := by
  unfold KeyGenerationAndSigning.sign
  split
  · exact .pure _
  refine .bind (.bind (.bind (fixed_keccakHash h _) fun _ ↦ .pure _) fun _ ↦
    fixed_otsSignFrom h _ _ _ _ _ _ _ _) fun r ↦ ?_
  rcases r with _ | ⟨R, values⟩
  · exact .pure _
  · exact .bind (.sequenceFin fun _ ↦ fixed_treeNode h _ _ _ _) fun _ ↦ .pure _

end leanXMSS.Spec
