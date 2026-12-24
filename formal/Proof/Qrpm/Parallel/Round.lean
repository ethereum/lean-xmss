module

public import Proof.Quantum.Parallel.Graded

@[expose] public section

/-!
# Mixed sublayers of the parallel sponge simulation

A synchronized sublayer of the parallel QRPM simulation queries the three sponge functions at
once: lane `j` calls port `b j`, with the vector `b : Fin P → SpongePort` mixing `h`, `k` and `k'`
freely. Its register is the tuple of addresses and the tuple of responses with dependent factors
(`Lane`). The grouped signature `mixSpec` adds the variable-width quantum ports (`layerSpec`, result `Unit`)
to runtime 2 with record ports; the old ports are kept unchanged.

* **Grouped runtimes** (`mixR`, `mix1R`): `runtimeR` and `runtime1R`, extended by the layer port.
  Every lane reads the **same** decompressed databases: the layer operator is the port of the
  vector read `layerRead read b` (`hwPort`), with the hardwired read `read2` in runtime 2 and the
  view over `L` (`read1`) in runtime 1.
* **Labels** (`mixCls`, `mixLabMap`, `mixHidSet`): the hardwired cells, moved along `hwLabMap`
  on the old ports and kept by the layer port, which is quantum; the classical mass of the labels
  is the read mass extended by `0` (`clsMass_mixHidSet`).
* **Lane masses** (`hidAt`, `laneSet`, `laneMass`, `mixLaneMass`): lane `j` of a sublayer has its
  address in the hidden set of its own port `b j`, at a cell that is not hardwired.
-/

open Matrix
open scoped Kronecker ENNReal

namespace leanXMSS.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

/-! ## Addresses and responses of the sponge ports -/

variable (X Z : Type)

/-- The address type of a sponge port. -/
def Addr : SpongePort → Type
  | .h => Z
  | .k => X
  | .k' => X

/-- The response type of a sponge port. -/
def Resp : SpongePort → Type
  | .h => X
  | .k => Z
  | .k' => Z

variable {X Z}

section inst

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

instance instFintypeAddr : (i : SpongePort) → Fintype (Addr X Z i)
  | .h => inferInstanceAs (Fintype Z)
  | .k => inferInstanceAs (Fintype X)
  | .k' => inferInstanceAs (Fintype X)

instance instDecidableEqAddr : (i : SpongePort) → DecidableEq (Addr X Z i)
  | .h => inferInstanceAs (DecidableEq Z)
  | .k => inferInstanceAs (DecidableEq X)
  | .k' => inferInstanceAs (DecidableEq X)

instance instFintypeResp : (i : SpongePort) → Fintype (Resp X Z i)
  | .h => inferInstanceAs (Fintype X)
  | .k => inferInstanceAs (Fintype Z)
  | .k' => inferInstanceAs (Fintype Z)

instance instDecidableEqResp : (i : SpongePort) → DecidableEq (Resp X Z i)
  | .h => inferInstanceAs (DecidableEq X)
  | .k => inferInstanceAs (DecidableEq Z)
  | .k' => inferInstanceAs (DecidableEq Z)

end inst

instance instAddCommGroupResp [AddCommGroup X] [AddCommGroup Z] :
    (i : SpongePort) → AddCommGroup (Resp X Z i)
  | .h => inferInstanceAs (AddCommGroup X)
  | .k => inferInstanceAs (AddCommGroup Z)
  | .k' => inferInstanceAs (AddCommGroup Z)

variable (X Z) in
/-- The register of a sublayer with ports `b`: the address tuple and the response tuple. -/
abbrev Lane {P : ℕ} (b : Fin P → SpongePort) : Type :=
  ((j : Fin P) → Addr X Z (b j)) × ((j : Fin P) → Resp X Z (b j))

/-! ## Reads -/

section reads

/-- The vector read of a sublayer: lane `j` reads port `b j` at its own address. -/
def layerRead {T : Type} (read : (i : SpongePort) → T → Addr X Z i → Resp X Z i) {P : ℕ}
    (b : Fin P → SpongePort) : T → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j) :=
  fun t a j ↦ read (b j) t (a j)

variable [AddCommGroup X] [AddCommGroup Z] {M : Type}

/-- The read of runtime 2 at a sponge port: the hardwired value, else the database. -/
def read2 : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i
  | .h => fun s z ↦ (s.2.1.1 z).getD (s.1.1.lookup z)
  | .k => fun s x ↦ (s.2.1.2.1 x).getD (s.1.2.1.lookup x)
  | .k' => fun s x ↦ (s.2.1.2.2 x).getD (s.1.2.2.lookup x)

/-- The read of runtime 1 at a sponge port: the view over `L`, else the database. -/
def read1 (L : Hw X Z) : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i
  | .h => fun s z ↦ ((hwView s.2.1 L).1 z).getD (s.1.1.lookup z)
  | .k => fun s x ↦ ((hwView s.2.1 L).2.1 x).getD (s.1.2.1.lookup x)
  | .k' => fun s x ↦ ((hwView s.2.1 L).2.2 x).getD (s.1.2.2.lookup x)

end reads

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## The grouped signature -/

variable (X Z) in
/-- **The sublayer port**: a width and one sponge port per lane. -/
@[reducible]
def layerSpec : QuantumOracleSpec.{0, 0} where
  Port := Σ width : ℕ, Fin width → SpongePort
  In b := QReg.of (Lane X Z b.2)
  Out b := QReg.of (Lane X Z b.2)
  Result _ := Unit

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

variable (X Z S M') in
/-- **The grouped signature**: runtime 2's ports with record ports, then the sublayer port. -/
@[reducible]
def mixSpec : QuantumOracleSpec.{0, 0} :=
  (recHwSpec X Z S M').sum (layerSpec X Z)

variable [AddCommGroup X] [AddCommGroup Z]

section kraus

variable {M : Type} [Fintype M] [DecidableEq M]

variable (X Z M) in
/-- The sublayer operator of runtime 2. -/
noncomputable def layerKraus2 : ∀ b : (layerSpec X Z).Port, (layerSpec X Z).Result b →
    Matrix ((layerSpec X Z).Out b × QReg.of (HwReg X Z M))
      ((layerSpec X Z).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b _ ↦ hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b.2)

variable (X Z M) in
/-- The sublayer operator of runtime 1. -/
noncomputable def layerKraus1 (L : Hw X Z) :
    ∀ b : (layerSpec X Z).Port, (layerSpec X Z).Result b →
      Matrix ((layerSpec X Z).Out b × QReg.of (HwReg X Z M))
        ((layerSpec X Z).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b _ ↦ hwPort (layerRead (read1 (X := X) (Z := Z) (M := M) L) b.2)

variable (X Z M) in
/-- The sublayer step of runtime 2. -/
noncomputable def layerStep2 : ∀ b : (layerSpec X Z).Port,
    SubInstrument ((layerSpec X Z).In b × QReg.of (HwReg X Z M))
      ((layerSpec X Z).Out b × QReg.of (HwReg X Z M)) ((layerSpec X Z).Result b) :=
  fun b ↦ unitaryStep (hwPort_mem_unitaryGroup (layerRead (read2 (X := X) (Z := Z) (M := M)) b.2))

variable (X Z M) in
/-- The sublayer step of runtime 1. -/
noncomputable def layerStep1 (L : Hw X Z) : ∀ b : (layerSpec X Z).Port,
    SubInstrument ((layerSpec X Z).In b × QReg.of (HwReg X Z M))
      ((layerSpec X Z).Out b × QReg.of (HwReg X Z M)) ((layerSpec X Z).Result b) :=
  fun b ↦ unitaryStep
    (hwPort_mem_unitaryGroup (layerRead (read1 (X := X) (Z := Z) (M := M) L) b.2))

theorem layerStep2_branch (b : (layerSpec X Z).Port) (r : Unit) :
    (layerStep2 X Z M b).branch r = MatrixMap.conj (layerKraus2 X Z M b r) :=
  rfl

theorem layerStep1_branch (L : Hw X Z) (b : (layerSpec X Z).Port) (r : Unit) :
    (layerStep1 X Z M L b).branch r = MatrixMap.conj (layerKraus1 X Z M L b r) :=
  rfl

end kraus

section runtimes

variable [Nonempty X] [Nonempty Z]

variable (X Z) in
/-- **The grouped runtime 2**: `runtimeR` with the sublayer port. -/
@[reducible]
noncomputable def mixR (m₀ : Finset S × M') : QuantumRuntime (mixSpec X Z S M') :=
  (runtimeR (X := X) (Z := Z) m₀).extend (t := layerSpec X Z)
    (layerStep2 X Z (Finset S × M'))

variable (X Z) in
/-- **The grouped runtime 1**: `runtime1R` with the sublayer port of the view over `L`. -/
@[reducible]
noncomputable def mix1R (L : Hw X Z) (m₀ : Finset S × M') :
    QuantumRuntime (mixSpec X Z S M') :=
  (runtime1R X Z L m₀).extend (t := layerSpec X Z) (layerStep1 X Z (Finset S × M') L)

variable (X Z S M') in
/-- The Kraus operators of the grouped runtime 2. -/
noncomputable abbrev mixKraus2 (m₀ : Finset S × M') :
    ∀ i : (mixSpec X Z S M').Port, (mixSpec X Z S M').Result i →
      Matrix ((mixSpec X Z S M').Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((mixSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus2 X Z m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (layerKraus2 X Z (Finset S × M'))

variable (X Z S M') in
/-- The Kraus operators of the grouped runtime 1. -/
noncomputable abbrev mixKraus1 (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i : (mixSpec X Z S M').Port, (mixSpec X Z S M').Result i →
      Matrix ((mixSpec X Z S M').Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((mixSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus1 X Z L m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (layerKraus1 X Z (Finset S × M') L)

theorem mixR_branch (m₀ : Finset S × M') :
    ∀ i r, ((mixR X Z m₀).step i).branch r = MatrixMap.conj (mixKraus2 X Z S M' m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime2 X Z m₀) recStep (runtime2_branch m₀)
      fun T r ↦ recStep_branch T r)
    layerStep2_branch

theorem mix1R_branch (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i r, ((mix1R X Z L m₀).step i).branch r =
      MatrixMap.conj (mixKraus1 X Z S M' L m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime1 X Z L m₀) recStep (runtime1_branch L m₀)
      fun T r ↦ recStep_branch T r)
    (layerStep1_branch L)

end runtimes

/-! ## The labels -/

variable (X Z S M') in
/-- The classical ports of the grouped runtime: those of `extCls`; the sublayer is quantum. -/
def mixCls : (mixSpec X Z S M').Port → Bool
  | .inl i => extCls X Z (Finset S × M') (recSpec S M') i
  | .inr _ => false

variable (S M') in
/-- The label map: `hwLabMap` on the old ports; the sublayer keeps the hardwired cells. -/
def mixLabMap :
    ∀ i : (mixSpec X Z S M').Port, (mixSpec X Z S M').Result i → Hw X Z → Hw X Z
  | .inl i, r => hwLabMap i r
  | .inr _, _ => id

variable (S M') in
/-- The classical difference sets: `readHidSet` on the old ports, empty on the sublayer. -/
def mixHidSet (Hh : Set Z) (Hk Hk' : Set X) : (mixSpec X Z S M').Port → Set (Hw X Z)
  | .inl i => readHidSet Hh Hk Hk' i
  | .inr _ => ∅

theorem hwLab_mixKraus2 (m₀ : Finset S × M') (i : (mixSpec X Z S M').Port)
    (r : (mixSpec X Z S M').Result i) (o : (mixSpec X Z S M').Out i)
    (d' : HwReg X Z (Finset S × M')) (j : (mixSpec X Z S M').In i)
    (d : HwReg X Z (Finset S × M')) (h : mixKraus2 X Z S M' m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = mixLabMap S M' i r (hwLab d) := by
  rcases i with i | b
  · exact hwLab_sumKraus2 m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

theorem hwLab_mixKraus1 (L : Hw X Z) (m₀ : Finset S × M')
    (i : (mixSpec X Z S M').Port) (r : (mixSpec X Z S M').Result i)
    (o : (mixSpec X Z S M').Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (mixSpec X Z S M').In i) (d : HwReg X Z (Finset S × M'))
    (h : mixKraus1 X Z S M' L m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = mixLabMap S M' i r (hwLab d) := by
  rcases i with i | b
  · exact hwLab_sumKraus1 L m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

/-- At a classical port, the grouped runtimes agree outside the difference sets. -/
theorem mixKraus_eq_of_not_mem_mixHidSet {Hh : Set Z} {Hk Hk' : Set X} (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (mixSpec X Z S M').Port)
    (hi : mixCls X Z S M' i = true) (r : (mixSpec X Z S M').Result i)
    (o : (mixSpec X Z S M').Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (mixSpec X Z S M').In i) (d : HwReg X Z (Finset S × M'))
    (hd : hwLab d ∉ mixHidSet S M' Hh Hk Hk' i) :
    mixKraus2 X Z S M' m₀ i r (o, d') (j, d) = mixKraus1 X Z S M' L m₀ i r (o, d') (j, d) := by
  rcases i with i | b
  · exact sumKraus_eq_of_not_mem_readHidSet L m₀ hL i hi r o d' j d hd
  · exact absurd hi (by simp [mixCls])

/-- The read mass, extended by `0` on the sublayer. -/
noncomputable def mixReadMass (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (t := layerSpec X Z) (D := QReg.of (HwReg X Z (Finset S × M')))
    (readMass (S := S) (M' := M') Hh Hk Hk') fun _ _ ↦ 0

/-- **The classical mass of the grouped labels** is the read mass, extended by `0`. -/
theorem clsMass_mixHidSet (Hh : Set Z) (Hk Hk' : Set X) :
    clsMass (D := QReg.of (HwReg X Z (Finset S × M'))) (mixCls X Z S M') hwLab
      (mixHidSet S M' Hh Hk Hk') = mixReadMass (S := S) (M' := M') Hh Hk Hk' := by
  funext i σ
  rcases i with i | b
  · exact congrFun (congrFun (clsMass_readHidSet (S := S) (M' := M') Hh Hk Hk') i) σ
  · simp [clsMass, mixCls, mixReadMass, sumWeight]

/-! ## Lane masses -/

section lanes

variable {M : Type} [Fintype M] [DecidableEq M]

/-- An address of port `i` is in the hidden set of that port at a cell not hardwired in `W`. -/
def hidAt (Hh : Set Z) (Hk Hk' : Set X) : (i : SpongePort) → Addr X Z i → Hw X Z → Prop
  | .h => fun z W ↦ z ∈ Hh ∧ W.1 z = none
  | .k => fun x W ↦ x ∈ Hk ∧ W.2.1 x = none
  | .k' => fun x W ↦ x ∈ Hk' ∧ W.2.2 x = none

/-- Lane `j` of a sublayer queries a hidden cell of its port that is not hardwired. -/
def laneSet (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) (j : Fin P) :
    Set (Lane X Z b × HwReg X Z M) :=
  {p | hidAt Hh Hk Hk' (b j) (p.1.1 j) p.2.2.1}

/-- Some lane of a sublayer queries a hidden cell of its port that is not hardwired. -/
def layerSet (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) :
    Set (Lane X Z b × HwReg X Z M) :=
  {p | ∃ j, hidAt Hh Hk Hk' (b j) (p.1.1 j) p.2.2.1}

/-- The mass of the inputs of a sublayer with lane `j` at a hidden cell not hardwired. -/
noncomputable def laneMass (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P) (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (laneSet Hh Hk Hk' b j) σ

/-- The mass of the inputs of a sublayer with some lane at a hidden cell not hardwired. -/
noncomputable def layerMass (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (layerSet Hh Hk Hk' b) σ

end lanes

variable (S M') in
/-- **The lane masses of the quantum calls**: the hidden mass at the scalar sponge ports, the sum
of the lane masses at a sublayer, `0` at the classical ports. -/
noncomputable def mixLaneMass (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b σ ↦ ∑ j, laneMass Hh Hk Hk' b.2 j σ

variable (S M') in
/-- The weights of the grouped hybrid: the hidden mass at the ports of runtime 2 and the layer
mass at a sublayer. -/
noncomputable def mixWeight (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (extWeight (t := recSpec S M') (hiddenMass Hh Hk Hk')) fun b ↦ layerMass Hh Hk Hk' b.2

variable (S M') in
/-- The weights of the quantum calls: the hidden mass at the scalar sponge ports, the layer mass
at a sublayer, `0` at the classical ports. -/
noncomputable def mixQMass (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b ↦ layerMass Hh Hk Hk' b.2

variable (X Z S M') in
/-- The clock of the grouped program: one unit per scalar sponge call and per sublayer, nothing for
the classical and record ports. -/
def mixClock (i : (mixSpec X Z S M').Port) : ℕ :=
  if mixCls X Z S M' i then 0 else 1

variable (X Z S M') in
/-- Count all lanes of each sublayer. The compiler emits no scalar sponge calls. -/
def mixSlots : (mixSpec X Z S M').Port → ℕ
  | .inl _ => 0
  | .inr b => b.1

variable (X Z S M') in
/-- Count the lanes of each sublayer whose port is in the class `g`. -/
def mixSlotsOn (g : SpongePort → Bool) : (mixSpec X Z S M').Port → ℕ
  | .inl _ => 0
  | .inr b => (Finset.univ.filter fun j ↦ g (b.2 j) = true).card

variable (S M') in
/-- `mixLaneMass` restricted to the lanes whose port is in the class `g`. -/
noncomputable def mixLaneMassOn (g : SpongePort → Bool) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := layerSpec X Z)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b σ ↦
      ∑ j, if g (b.2 j) then laneMass Hh Hk Hk' b.2 j σ else 0

/-- Splitting the lanes into a class and its complement. -/
theorem mixLaneMass_le_on_add (g : SpongePort → Bool) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (mixSpec X Z S M').Port) (σ) :
    mixLaneMass S M' Hh Hk Hk' i σ ≤
      mixLaneMassOn S M' g Hh Hk Hk' i σ + mixLaneMassOn S M' (fun p ↦ !g p) Hh Hk Hk' i σ := by
  rcases i with i | b
  · exact le_self_add
  · simp only [mixLaneMass, mixLaneMassOn, sumWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hg : g (b.2 j) = true <;> simp [hg]

end leanXMSS.QuantumGame.Parallel.Qrpm.Round

end
