module

public import Proof.MultiUser.Reduction.Uniform
public import Proof.MultiUser.Simulator.Known
public import Proof.MultiUser.Infrastructure.Handlers

@[expose] public section

/-!
# A won game ends in the event

Under the simulator with a good table `T`, if `tableGame` is won (`TableWon`), then either a guess
at a hidden value was right (`hs.hit = true`), or the simulator's flag was set (`s.flag = true`), or
a signed leaf of a non-reused user has a digest collision in the log (`DigestColl`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation
  leanXMSS.MultiUser leanXMSS.MultiUser.Sim leanXMSS.MultiUser.Hidden
  leanXMSS.MultiUser.Cover RandomOracleModel

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash

variable {N : ℕ}

/-! ## Public coordinates and closure -/

/-- Coordinates considered public once the encodings in `O` have been opened.
`seedC u`, `prfC u`, and every chain value below all opened encodings at `(u, e)` are hidden. -/
def PubT (O : List (Fin N × LeafIndex × Encoding)) : Coord N → Prop
  | .inl _ => False
  | .inr (⟨_, .inl ()⟩, t) => t = .param
  | .inr (⟨_, .inr (.inr _)⟩, t) => t = .lo
  | .inr (⟨u, .inr (.inl (.secrets e))⟩, t) =>
      ∃ (c : ChainIndex) (w : Encoding), t = .sec c ∧ (u, e, w) ∈ O ∧ (w c).val = 0
  | .inr (⟨u, .inr (.inl (.chain e c s))⟩, t) =>
      ∃ w : Encoding, (u, e, w) ∈ O ∧ ((t = .lo ∧ (w c).val ≤ s.val + 1) ∨ (w c).val ≤ s.val)
  | .inr (⟨_, .inr (.inl (.leaf _))⟩, _) => True
  | .inr (⟨_, .inr (.inl (.node _ _))⟩, _) => True

theorem PubT.mono {O O' : List (Fin N × LeafIndex × Encoding)} (h : ∀ x ∈ O, x ∈ O')
    {c : Coord N} (hc : PubT O c) : PubT O' c := by
  rcases c with u | ⟨⟨u, ⟨⟩ | i | ⟨e, m⟩⟩, t⟩
  · exact hc
  · exact hc
  · cases i with
    | secrets e =>
      obtain ⟨c, w, rfl, hw, h0⟩ := hc
      exact ⟨c, w, rfl, h _ hw, h0⟩
    | chain e c s =>
      obtain ⟨w, hw, hle⟩ := hc
      exact ⟨w, h _ hw, hle⟩
    | leaf e => trivial
    | node l j => trivial
  · exact hc

/-- `PubT O` is closed under the hash graph: any node whose inputs are all public has all its
outputs public. -/
theorem closed_pubT (O : List (Fin N × LeafIndex × Encoding)) :
    Closed (builder N).graph (PubT O) := by
  refine (builder N).closed_graph fun T' b hins c hc => ?_
  rcases b with ⟨u, ⟨⟩ | i | ⟨e, m⟩⟩
  · exact absurd (hins (seedC u) (by simp [builder, insOf])) (by simp [PubT])
  · cases i with
    | secrets e =>
      exact absurd (hins (seedC u) (by simp [builder, insOf])) (by simp [PubT])
    | chain e ch s =>
      have hc' : ∃ t, c = partC (ixNode u (.chain e ch s)) t := by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
        exact ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := hc'
      by_cases hs0 : s.val = 0
      · have hmem : partC (ixNode u (.secrets e)) (.sec ch) ∈
            (builder N).ins T' (ixNode u (.chain e ch s)) := by
          simp [builder, insOf, Ix.reads, hs0, Ix.isSurrogate_chain]
        obtain ⟨ch', w, htag, hw, hw0⟩ := hins _ hmem
        have hch : ch' = ch := by cases htag; rfl
        subst hch
        exact ⟨w, hw, Or.inr (by omega)⟩
      · have hmem : partC (ixNode u (.chain e ch ⟨s.val - 1, by omega⟩)) .lo ∈
            (builder N).ins T' (ixNode u (.chain e ch s)) := by
          simp [builder, insOf, Ix.reads, hs0, Ix.isSurrogate_chain]
        obtain ⟨w, hw, hle⟩ := hins _ hmem
        dsimp only at hle
        refine ⟨w, hw, Or.inr ?_⟩
        rcases hle with ⟨_, hle⟩ | hle <;> omega
    | leaf e =>
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      trivial
    | node l j =>
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      trivial
  · exact absurd (hins (prfC u) (by simp [builder, insOf])) (by simp [PubT])

theorem pub_paramC (O : List (Fin N × LeafIndex × Encoding)) (u : Fin N) :
    PubT O (paramC u) := rfl

theorem pub_rootC (O : List (Fin N × LeafIndex × Encoding)) (u : Fin N) :
    PubT O (partC (ixNode u rootIx) .lo) := trivial

theorem pub_randC (O : List (Fin N × LeafIndex × Encoding)) (u : Fin N) (e : LeafIndex) (m : Message) :
    PubT O (partC (randNode u e m) .lo) := rfl

theorem pub_chainValCoord {O : List (Fin N × LeafIndex × Encoding)} {u : Fin N} {e : LeafIndex}
    {w : Encoding} (hw : (u, e, w) ∈ O) (c : ChainIndex) :
    PubT O (chainValCoord u e c (w c)) := by
  unfold chainValCoord chainValPart
  by_cases h0 : (w c).val = 0
  · simp only [h0, ↓reduceDIte]
    exact ⟨c, w, rfl, hw, h0⟩
  · simp only [h0, ↓reduceDIte]
    refine ⟨w, hw, Or.inl ⟨rfl, ?_⟩⟩
    dsimp only; omega

theorem pub_pathCoord (O : List (Fin N × LeafIndex × Encoding)) (u : Fin N) (e : LeafIndex)
    (l : Fin logLifetime) : PubT O (pathCoord u e l) := by
  unfold pathCoord pathPart
  by_cases h0 : l.val = 0 <;> simp [h0, PubT]

/-! ## Simulator state, `gameSim`, `RevealsT` helpers -/

variable (N) in
/-- State of the simulator for `N` users. -/
abbrev SimState : Type := State D Rng × HState (Coord N) (Val (N := N)) D Rng

/-- `GameSpec N` answered by `tableSim` via `keysImpl`. -/
noncomputable def gameSim (T : Table N) : QueryImpl (GameSpec N) (StateT (SimState N) ProbComp) :=
  fun t => simulateQ (tableSim (builder N).graph T) (keysImpl t)

theorem simulateQ_gameSim {T : Table N} {α : Type} (X : OracleComp (GameSpec N) α) :
    simulateQ (tableSim (builder N).graph T) (simulateQ keysImpl X) = simulateQ (gameSim T) X := by
  rw [simulateQ_comp]; rfl

theorem gameSim_sample (T : Table N) (n : ℕ) :
    gameSim T (.inl (.inl n)) = sampleSim (builder N).graph T n :=
  simulateQ_spec_query _ _

theorem gameSim_hash (T : Table N) (x : D) :
    gameSim T (.inl (.inr x)) = hashSim (builder N).graph T x :=
  simulateQ_spec_query _ _

theorem simulateQ_gameSim_askBase (T : Table N) (u : Fin N) (e : LeafIndex) (m : Message) :
    simulateQ (gameSim T) (askBase u e m) =
      simulateQ (tableSim (builder N).graph T) (revealBase u e m) :=
  simulateQ_spec_query _ _

theorem simulateQ_gameSim_askTail (T : Table N) (u : Fin N) (e : LeafIndex) (w : Encoding) :
    simulateQ (gameSim T) (askTail u e w) =
      simulateQ (tableSim (builder N).graph T) (revealTail u e w) :=
  simulateQ_spec_query _ _

theorem revealsT_sequenceFin {T : Table N} {α : Type} :
    ∀ {n : ℕ} (f : Fin n → KeyProg N α) (v : Fin n → α) (cs : Fin n → List (Coord N)),
      (∀ i, RevealsT (builder N).graph T (f i) (v i) (cs i)) →
      RevealsT (builder N).graph T (sequenceFin f) v (List.ofFn cs).flatten
  | 0, _, v, _, _ => by
    have hv : (fun i : Fin 0 => i.elim0) = v := funext fun i => i.elim0
    rw [sequenceFin.eq_1, List.ofFn_zero, List.flatten_nil]
    exact (RevealsT.pure _).congr hv rfl
  | n + 1, f, v, cs, h => by
    rw [sequenceFin.eq_2, List.ofFn_succ, List.flatten_cons]
    have hcons : (fun i : Fin (n + 1) =>
        if h0 : i.val = 0 then v 0 else v (⟨i.val - 1, by omega⟩ : Fin n).succ) = v := by
      funext i
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]; exact congrArg v (Fin.ext h0.symm)
      · rw [dite_eq_right h0]; exact congrArg v (Fin.ext (by simp; omega))
    have htail : RevealsT (builder N).graph T
        (do
          let tail ← sequenceFin fun index : Fin n => f index.succ
          pure fun i : Fin (n + 1) => if h0 : i.val = 0 then v 0 else tail ⟨i.val - 1, by omega⟩)
        v (List.ofFn fun j : Fin n => cs j.succ).flatten := by
      have hb := (revealsT_sequenceFin (fun j => f j.succ) (fun j => v j.succ)
        (fun j => cs j.succ) (fun j => h j.succ)).bind
        (f := fun tail => pure fun i : Fin (n + 1) =>
          if h0 : i.val = 0 then v 0 else tail ⟨i.val - 1, by omega⟩)
        ((RevealsT.pure _).congr hcons rfl)
      exact hb.congr rfl (List.append_nil _)
    exact (h 0).bind (f := fun head => do
      let tail ← sequenceFin fun index : Fin n => f index.succ
      pure fun i : Fin (n + 1) => if h0 : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩) htail

theorem revealsT_revealCoord (T : Table N) (c : Coord N) :
    RevealsT (builder N).graph T (revealCoord c) (T c) [c] :=
  RevealsT.reveal c

theorem revealsT_revealPart (T : Table N) (b : Node N) (t : Tag) :
    RevealsT (builder N).graph T (revealPart b t) (part T b t) [partC b t] :=
  (revealsT_revealCoord T (partC b t)).map (fun x : Val (partC b t) => asDigest x)

def pkCoords (u : Fin N) : List (Coord N) :=
  [partC (ixNode u rootIx) .lo, paramC u]

theorem revealsT_revealPublicKey (T : Table N) (u : Fin N) :
    RevealsT (builder N).graph T (revealPublicKey u) (pkOf T u) (pkCoords u) := by
  unfold revealPublicKey pkCoords
  have h1 := (revealsT_revealCoord T (paramC u)).bind
    (f := fun P => pure (PublicKey.mk (part T (ixNode u rootIx) .lo) P))
    (RevealsT.pure (pkOf T u))
  exact (revealsT_revealPart T (ixNode u rootIx) .lo).bind
    (f := fun root => do let P ← revealCoord (paramC u); pure (PublicKey.mk root P))
    (h1.congr rfl (List.append_nil _))

theorem revealsT_revealBase (T : Table N) (u : Fin N) (e : LeafIndex) (m : Message) :
    RevealsT (builder N).graph T (revealBase u e m)
      (reverseBytes20 (part T (randNode u e m) .lo)) [partC (randNode u e m) .lo] :=
  (revealsT_revealPart T (randNode u e m) .lo).map reverseBytes20

def tailCoords (u : Fin N) (e : LeafIndex) (w : Encoding) : List (Coord N) :=
  (List.ofFn fun i : ChainIndex => [chainValCoord u e i (w i)]).flatten ++
  (List.ofFn fun l : Fin logLifetime => [pathCoord u e l]).flatten

theorem revealsT_revealTail (T : Table N) (u : Fin N) (e : LeafIndex) (w : Encoding) :
    RevealsT (builder N).graph T (revealTail u e w)
      (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2,
       fun l => part T (pathPart u e l).1 (pathPart u e l).2)
      (tailCoords u e w) := by
  unfold revealTail tailCoords
  have h2 := (revealsT_sequenceFin (T := T) _ _ _ fun l => revealsT_revealPart T
    (pathPart u e l).1 (pathPart u e l).2).bind
    (f := fun path => pure (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2, path))
    (RevealsT.pure (fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2,
      fun l => part T (pathPart u e l).1 (pathPart u e l).2))
  exact (revealsT_sequenceFin (T := T) _ _ _ fun i => revealsT_revealPart T
    (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2).bind
    (f := fun vals => do
      let path ← sequenceFin fun l : Fin logLifetime => revealPart (pathPart u e l).1 (pathPart u e l).2
      pure (vals, path))
    (h2.congr rfl (List.append_nil _))

theorem pub_pkCoords (O : List (Fin N × LeafIndex × Encoding)) (u : Fin N) :
    ∀ c ∈ pkCoords u, PubT O c := by
  intro c hc
  simp only [pkCoords, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact pub_rootC O u
  · exact pub_paramC O u

theorem pub_tailCoords {O : List (Fin N × LeafIndex × Encoding)} {u : Fin N} {e : LeafIndex}
    {w : Encoding} (hw : (u, e, w) ∈ O) : ∀ c ∈ tailCoords u e w, PubT O c := by
  intro c hc
  unfold tailCoords at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
    simp only [List.mem_singleton] at hc
    subst hc
    exact pub_chainValCoord hw i
  · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hcs
    simp only [List.mem_singleton] at hc
    subst hc
    exact pub_pathCoord O u e l

/-! ## `Compatible`, `sigsOf`, and `EInv` -/

/-- Default-extended function of a partial query log. -/
def logFun (log : D → Option Rng) (x : D) : Rng :=
  (log x).getD default

theorem logFun_of_some {log : D → Option Rng} {x : D} {y : Rng} (h : log x = some y) :
    logFun log x = y := by
  simp [logFun, h]

/-- A hash function that agrees with table `T` on all nodes and extends simulator log `s.log`. -/
def Compatible (T : Table N) (s : State D Rng) (H : HashFun) : Prop :=
  (∀ b, H (build T b) = label T b) ∧ ∀ x y, s.log x = some y → H x = y

theorem Compatible.mono {T : Table N} {s s' : State D Rng} {H : HashFun} (h : Compatible T s' H)
    (hlog : ∀ x y, s.log x = some y → s'.log x = some y) : Compatible T s H :=
  ⟨h.1, fun x y hxy => h.2 x y (hlog x y hxy)⟩

theorem Compatible.keyLabelled {T : Table N} {s : State D Rng} {H : HashFun} (h : Compatible T s H)
    (u : Fin N) : KeyLabelled T u H := fun b _ => h.1 b

/-- Signatures returned by the game for user `u`. -/
def sigsOf (g : GameState N) (u : Fin N) : List (SigningRequest × Signature) :=
  g.signed.filterMap fun entry =>
    if entry.1.1 = u then entry.2.map fun sig => (entry.1.2, sig) else none

theorem mem_sigsOf {g : GameState N} {u : Fin N} {e : SigningRequest × Signature} :
    e ∈ sigsOf g u ↔ ∃ entry ∈ g.signed, entry.1 = (u, e.1) ∧ entry.2 = some e.2 := by
  unfold sigsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨entry, hentry, h⟩
    by_cases hu : entry.1.1 = u
    · rw [ite_eq_left hu] at h
      obtain ⟨sig, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨entry, hentry, Prod.ext hu rfl, hs⟩
    · rw [ite_eq_right hu] at h
      exact absurd h (by simp)
  · rintro ⟨entry, hentry, h1, h2⟩
    refine ⟨entry, hentry, ?_⟩
    rw [h1, h2]; simp

theorem sigsOf_append (g : GameState N) (entry : (Fin N × SigningRequest) × Option Signature)
    (u : Fin N) :
    sigsOf { g with signed := g.signed ++ [entry] } u =
      sigsOf g u ++
        (if entry.1.1 = u then (entry.2.map fun sig => (entry.1.2, sig)).toList else []) := by
  unfold sigsOf
  rw [List.filterMap_append]
  congr 1
  dsimp only [List.filterMap]
  split_ifs with hu
  · cases entry.2 <;> rfl
  · rfl

/-- Invariant maintained by `play qH A (pkOf T)` under `tableSim (builder N).graph T`. -/
structure EInv (T : Table N) (w : GameState N × SimState N) : Prop where
  inv : Inv (builder N).graph T (PubT w.1.opened) w.2
  knownT : KnownT T w.2.2.known
  revealed : Revealed (builder N).graph T w.2.1 w.2.2.known
  signed : ∀ H, Compatible T w.2.1 H → ∀ entry ∈ w.1.signed,
    entry.2 = evalH H (signWithHash (m := OracleComp SchemeHashSpec)
      (tableSecretKey T entry.1.1) entry.1.2.leafIndex entry.1.2.message)
  signed_logged : ∀ entry ∈ w.1.signed, ∀ sig, entry.2 = some sig →
    (w.2.1.log (.inl (digestInput sig.randomizer (pkOf T entry.1.1).parameter
      (pkOf T entry.1.1).root entry.1.2.message entry.1.2.leafIndex))).isSome = true
  signed_of_opened : ∀ H, Compatible T w.2.1 H → ∀ o ∈ w.1.opened,
    ∃ entry ∈ w.1.signed, entry.1.1 = o.1 ∧ entry.1.2.leafIndex = o.2.1 ∧
      ∃ sig, entry.2 = some sig ∧
        Codeword.decode (digestOf H (pkOf T o.1) o.2.1 entry.1.2.message sig.randomizer) =
          some o.2.2
  noReuse : ∀ u : Fin N, u ∉ w.1.reused → ((sigsOf w.1 u).map fun e => e.1.leafIndex).Nodup

variable {T : Table N}

theorem EInv.of_step {g g' : GameState N} {z z' : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hreused : ∀ u, u ∈ g.reused → u ∈ g'.reused)
    (hinv : Inv (builder N).graph T (PubT g.opened) z') (hknownT : KnownT T z'.2.known)
    (hrev : Revealed (builder N).graph T z'.1 z'.2.known)
    (hlog : ∀ x y, z.1.log x = some y → z'.1.log x = some y) : EInv T (g', z') where
  inv := by change Inv _ T (PubT g'.opened) z'; rw [hopened]; exact hinv
  knownT := hknownT
  revealed := hrev
  signed := fun H hH entry hentry => h.signed H (hH.mono hlog) entry (by
    change entry ∈ g'.signed at hentry; rwa [hsigned] at hentry)
  signed_logged := fun entry hentry sig hsig => by
    change entry ∈ g'.signed at hentry; rw [hsigned] at hentry
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.signed_logged entry hentry sig hsig)
    rw [hlog _ y hy]; rfl
  signed_of_opened := fun H hH o ho => by
    change o ∈ g'.opened at ho; rw [hopened] at ho
    obtain ⟨entry, hentry, rest⟩ := h.signed_of_opened H (hH.mono hlog) o ho
    exact ⟨entry, by change entry ∈ g'.signed; rw [hsigned]; exact hentry, rest⟩
  noReuse := fun u hu => by
    have hu' : u ∉ g.reused := fun hmem => hu (hreused u hmem)
    have hs : sigsOf g' u = sigsOf g u := by unfold sigsOf; rw [hsigned]
    rw [hs]
    exact h.noReuse u hu'

theorem EInv.sample {g g' : GameState N} {z : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hreused : ∀ u, u ∈ g.reused → u ∈ g'.reused) {n : ℕ}
    {w : Fin (n + 1) × SimState N}
    (hw : w ∈ support ((sampleSim (builder N).graph T n).run z)) : EInv T (g', w.2) := by
  obtain ⟨hlog, hknown⟩ := known_of_mem_sampleSim hw
  exact h.of_step hsigned hopened hreused (inv_of_mem_sampleSim h.inv hw)
    (by rw [hknown]; exact h.knownT) (by rw [hknown, hlog]; exact h.revealed)
    (by rw [hlog]; exact fun _ _ hxy => hxy)

theorem EInv.hash (hT : Good T) {g g' : GameState N} {z : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hreused : ∀ u, u ∈ g.reused → u ∈ g'.reused) {x : D}
    {w : Rng × SimState N} (hw : w ∈ support ((hashSim (builder N).graph T x).run z)) :
    EInv T (g', w.2) := by
  have hinj : Function.Injective ((builder N).graph.input T) := injective_build hT
  obtain ⟨hknownT, _, hrev⟩ := known_of_mem_hashSim hinj h.knownT h.revealed hw
  exact h.of_step hsigned hopened hreused
    (inv_of_mem_hashSim hinj (closed_pubT g.opened) h.inv hw)
    hknownT hrev (log_of_mem_hashSim hw).2

theorem EInv.trace (hT : Good T) {g : GameState N} {z : SimState N} (h : EInv T (g, z)) {α : Type}
    (x : OracleComp SchemeHashSpec α) {r : α × SimState N}
    (hr : r ∈ support ((simulateQ (gameSim T) (liftWorld (simulateQ uHash x))).run z)) :
    EInv T (g, r.2) ∧ (∀ x' y', z.1.log x' = some y' → r.2.1.log x' = some y') ∧
      ∀ H : HashFun, (∀ x' y', r.2.1.log x' = some y' → H x' = y') →
        r.1 = evalH H x ∧ ∀ input ∈ logH H x, (r.2.1.log input).isSome = true := by
  rw [simulateQ_liftWorld] at hr
  obtain ⟨hI, hmono, hok⟩ := run_uHash_trace x (fun t => gameSim T (.inl t))
    (fun z' : SimState N => EInv T (g, z')) (fun z' => z'.1.log) (fun _ => True)
    (fun input s hs r hr => by
      have hr' : r ∈ support ((hashSim (builder N).graph T input).run s) := by
        rw [← gameSim_hash (T := T)]
        exact hr
      exact ⟨hs.hash hT rfl rfl (fun _ hu => hu) hr', (log_of_mem_hashSim hr').2,
        fun _ => ⟨trivial, (log_of_mem_hashSim hr').1⟩⟩) h hr
  exact ⟨hI, hmono, (hok trivial).2⟩

/-! ## `otsScan` evaluation properties -/

theorem evalH_otsScan_some (H : HashFun) (P : PublicParameter) (root : Digest)
    (e : LeafIndex) (m : Message) (base : Randomizer) :
    ∀ (attempts offset : ℕ) {r : Randomizer} {w : Encoding},
      evalH H (otsScan (m := OracleComp SchemeHashSpec) P root e m base attempts offset) =
        some (r, w) →
      Codeword.decode (digestOf H ⟨root, P⟩ e m r) = some w ∧
        Sum.inl (digestInput r P root m e) ∈
          logH H (otsScan (m := OracleComp SchemeHashSpec) P root e m base attempts offset)
  | 0, _, _, _, h => by simp [otsScan] at h
  | attempts + 1, offset, r, w, h => by
    unfold otsScan at h ⊢
    rw [evalH_bind, evalH_messageDigestWithHash] at h
    rw [logH_bind, logH_messageDigestWithHash, evalH_messageDigestWithHash]
    set cur := base + BitVec.ofNat digestBits offset
    cases hdec : Codeword.decode (truncateHash (H (.inl (digestInput cur P root m e))).1) with
    | some w' =>
      rw [hdec, evalH_pure] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hdec, List.mem_append_left _ (List.mem_singleton_self _)⟩
    | none =>
      rw [hdec] at h
      obtain ⟨hd, hl⟩ := evalH_otsScan_some H P root e m base attempts (offset + 1) h
      exact ⟨hd, List.mem_append_right _ hl⟩

theorem evalH_signWithHash_eq_scan (H : HashFun) (T : Table N) (u : Fin N) (e : LeafIndex)
    (m : Message) (hKL : KeyLabelled T u H) :
    evalH H (signWithHash (m := OracleComp SchemeHashSpec) (tableSecretKey T u) e m) =
      if 2 ^ keptHeight ≤ e.val then none else
      match evalH H (otsScan (m := OracleComp SchemeHashSpec) (pkOf T u).parameter (pkOf T u).root
          e m (reverseBytes20 (part T (randNode u e m) .lo)) randomizerAttemptLimit 0) with
      | none => none
      | some (r, w) =>
        some ⟨e, r,
          fun i => part T (chainValPart u e i (w i)).1 (chainValPart u e i (w i)).2,
          fun l => part T (pathPart u e l).1 (pathPart u e l).2⟩ := by
  rw [signWithHash_eq_tail]
  split
  · rfl
  rw [evalH_bind]
  have hbase : evalH H (randomizerBaseWithHash (m := OracleComp SchemeHashSpec)
      (tableSecretKey T u).prfKey (tableSecretKey T u).parameter m e) =
      reverseBytes20 (part T (randNode u e m) .lo) := by
    unfold randomizerBaseWithHash tableSecretKey
    dsimp only
    rw [evalH_bind, evalH_oracleHashWithHash, evalH_pure, ← build_rand T u e m,
      hKL (randNode u e m) rfl, randomizerOf_label T (b := randNode u e m) rfl]
  rw [hbase]
  dsimp only [tableSecretKey, pkOf]
  rw [evalH_bind]
  cases evalH H (otsScan (m := OracleComp SchemeHashSpec) (param T u) (lab T u rootIx .lo)
      e m (reverseBytes20 (part T (randNode u e m) .lo)) randomizerAttemptLimit 0) with
  | none => rw [evalH_pure]
  | some rw_ =>
    obtain ⟨r, w⟩ := rw_
    rw [evalH_bind, evalH_pure]
    unfold signTail
    dsimp only
    rw [evalH_bind, evalH_bind, evalH_bind, evalH_pure]
    refine congrArg some (congrArg₂ (Signature.mk e r) (funext fun i => ?_) (funext fun l => ?_))
    · dsimp only
      rw [evalH_sequenceFin]
      exact chainValueH_table hKL e i (w i)
    · dsimp only
      exact pathH_table hKL e l

/-! ## Preservation of `EInv` by `worldHandler` and `signHandler` -/

theorem EInv.worldHash (hT : Good T) (qH : ℕ) {g : GameState N} {z : SimState N}
    (h : EInv T (g, z)) (x : D) {r : Rng × GameState N × SimState N}
    (hr : r ∈ support ((stack (worldHandler (N := N) qH) (gameSim T) (.inr x)).run (g, z))) :
    EInv T r.2 ∧ (∀ x' y', z.1.log x' = some y' → r.2.2.1.log x' = some y') ∧
      (r.2.1.over = false → g.over = false ∧ r.2.2.1.log x = some r.1) := by
  simp only [stack, StateT.run_mk, worldHandler, support_map, Set.mem_image] at hr
  obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
  by_cases hlt : g.hashes < qH
  · rw [ite_eq_left hlt, simulateQ_map, StateT.run_map, support_map] at hr
    obtain ⟨⟨y', z''⟩, hr, heq⟩ := hr
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    have hr' : (y', z'') ∈ support ((hashSim (builder N).graph T x).run z) := by
      have : simulateQ (gameSim T) (liftM ((GameSpec N).query (.inl (.inr x)))) =
          hashSim (builder N).graph T x := by
        rw [simulateQ_spec_query]; exact gameSim_hash T x
      rwa [← this]
    dsimp only
    refine ⟨h.hash hT (g' := { g with hashes := g.hashes + 1 }) rfl rfl (fun _ hu => hu) hr',
      (log_of_mem_hashSim hr').2, fun hover => ⟨hover, (log_of_mem_hashSim hr').1⟩⟩
  · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    obtain ⟨heq, rfl⟩ := Prod.mk.inj hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨h.of_step rfl rfl (fun _ hu => hu) h.inv h.knownT h.revealed (fun _ _ hxy => hxy),
      fun _ _ hxy => hxy, fun hover => by simp at hover⟩

theorem EInv.signStep (hT : Good T) {g : GameState N} {z : SimState N} (h : EInv T (g, z))
    (request : Fin N × SigningRequest) {r : Option Signature × GameState N × SimState N}
    (hr : r ∈ support ((stack (signHandler (pkOf T)) (gameSim T) request).run (g, z))) :
    EInv T r.2 := by
  obtain ⟨u, req⟩ := request
  simp only [stack, StateT.run_mk, signHandler, support_map, Set.mem_image] at hr
  obtain ⟨⟨⟨ans, g'⟩, z'⟩, hr, rfl⟩ := hr
  set reused' := if g.leafUsed u req.leafIndex then u :: g.reused else g.reused
  have hreused_sub : ∀ u', u' ∈ g.reused → u' ∈ reused' := fun u' hu' => by
    dsimp only [reused']; split_ifs <;> simp [hu']
  cases hans : g.answer (u, req) with
  | some prev =>
    rw [hans, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨heq, rfl⟩ := Prod.mk.inj hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h.of_step rfl rfl hreused_sub h.inv h.knownT h.revealed (fun _ _ hxy => hxy)
  | none =>
    rw [hans, simulateQ_map, StateT.run_map, support_map] at hr
    obtain ⟨⟨found, z''⟩, hr, heq⟩ := hr
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    have hnoReuse_app : ∀ (optSig : Option Signature) (O' : List (Fin N × LeafIndex × Encoding))
        (u' : Fin N), u' ∉ reused' →
        ((sigsOf (GameState.mk (g.signed ++ [((u, req), optSig)]) reused' O' g.hashes g.over) u').map
            fun e => e.1.leafIndex).Nodup := by
      intro optSig O' u' hu'
      have hs_eq : sigsOf (GameState.mk (g.signed ++ [((u, req), optSig)]) reused' O' g.hashes g.over) u' =
          sigsOf { g with signed := g.signed ++ [((u, req), optSig)] } u' := rfl
      rw [hs_eq, sigsOf_append]
      by_cases huu : u = u'
      · subst huu
        have hunused : g.leafUsed u req.leafIndex = false := by
          by_contra htrue
          have hused : g.leafUsed u req.leafIndex = true := by
            cases hb : g.leafUsed u req.leafIndex <;> simp_all
          apply hu'
          simp [reused', hused]
        cases optSig with
        | none =>
          simp only [↓reduceIte, Option.map_none, Option.toList_none, List.append_nil]
          exact h.noReuse u (fun hm => hu' (hreused_sub u hm))
        | some sig =>
          simp only [↓reduceIte, Option.map_some, Option.toList_some]
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨h.noReuse u (fun hm => hu' (hreused_sub u hm)), List.nodup_singleton _, ?_⟩
          intro l hl l' hl' hll
          simp only [List.mem_singleton] at hl'
          subst hl'; subst hll
          obtain ⟨⟨req', sig'⟩, hmem, hli⟩ := List.mem_map.mp hl
          obtain ⟨entry, hentry, h1, _⟩ := mem_sigsOf.mp hmem
          have hany : g.leafUsed u req.leafIndex = true := by
            unfold GameState.leafUsed
            rw [List.any_eq_true]
            exact ⟨entry, hentry, by rw [h1]; simpa using hli⟩
          rw [hunused] at hany
          exact absurd hany (by decide)
      · rw [ite_eq_right huu, List.append_nil]
        exact h.noReuse u' (fun hm => hu' (hreused_sub u' hm))
    unfold signVia at hr
    split at hr
    · rename_i hguard
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      dsimp only [Option.map_none, Option.toList_none]
      rw [List.append_nil]
      refine
        { inv := h.inv
          knownT := h.knownT
          revealed := h.revealed
          signed := fun H hH entry hentry => ?_
          signed_logged := fun entry hentry sig hsig => ?_
          signed_of_opened := fun H hH o ho => ?_
          noReuse := hnoReuse_app none g.opened }
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact h.signed H hH entry hentry
        · simp only [List.mem_singleton] at hentry
          subst hentry
          rw [evalH_signWithHash_eq_scan H T u req.leafIndex req.message (hH.keyLabelled u),
            ite_eq_left hguard]
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact h.signed_logged entry hentry sig hsig
        · simp only [List.mem_singleton] at hentry
          subst hentry; simp at hsig
      · obtain ⟨entry, hentry, rest⟩ := h.signed_of_opened H hH o ho
        exact ⟨entry, List.mem_append_left _ hentry, rest⟩
    rename_i hguard
    rw [simulateQ_bind, StateT.run_bind, simulateQ_gameSim_askBase,
      revealsT_revealBase T u req.leafIndex req.message z, pure_bind] at hr
    set z1 : SimState N := (z.1, revealAllT T [partC (randNode u req.leafIndex req.message) .lo] z.2)
    have hz1 : EInv T (g, z1) :=
      h.of_step rfl rfl (fun _ hu => hu)
        ((revealsT_revealBase T u req.leafIndex req.message).inv
          (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact pub_randC _ _ _ _)
          h.inv)
        (knownT_revealAllT h.knownT)
        (h.revealed.mono (knownLE_revealAllT T _ z.2))
        (fun _ _ hxy => hxy)
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨scanRes, z2⟩, hscan, hr⟩ := hr
    obtain ⟨hz2, _, htrace2⟩ := hz1.trace hT _ hscan
    cases scanRes with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      dsimp only [Option.map_none, Option.toList_none]
      rw [List.append_nil]
      refine
        { inv := hz2.inv
          knownT := hz2.knownT
          revealed := hz2.revealed
          signed := fun H hH entry hentry => ?_
          signed_logged := fun entry hentry sig hsig => ?_
          signed_of_opened := fun H hH o ho => ?_
          noReuse := hnoReuse_app none g.opened }
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact hz2.signed H hH entry hentry
        · simp only [List.mem_singleton] at hentry
          subst hentry
          rw [evalH_signWithHash_eq_scan H T u req.leafIndex req.message (hH.keyLabelled u),
            ite_eq_right hguard]
          obtain ⟨hval, _⟩ := htrace2 H hH.2
          rw [← hval]
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact hz2.signed_logged entry hentry sig hsig
        · simp only [List.mem_singleton] at hentry
          subst hentry; simp at hsig
      · obtain ⟨entry, hentry, rest⟩ := hz2.signed_of_opened H hH o ho
        exact ⟨entry, List.mem_append_left _ hentry, rest⟩
    | some rw_ =>
      obtain ⟨r_, w⟩ := rw_
      dsimp only at hr
      rw [simulateQ_bind, StateT.run_bind, simulateQ_gameSim_askTail,
        revealsT_revealTail T u req.leafIndex w z2, pure_bind, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      dsimp only [Option.map_some, Option.toList_some]
      set sig : Signature := ⟨req.leafIndex, r_,
        fun i => part T (chainValPart u req.leafIndex i (w i)).1 (chainValPart u req.leafIndex i (w i)).2,
        fun l => part T (pathPart u req.leafIndex l).1 (pathPart u req.leafIndex l).2⟩
      set O' := g.opened ++ [(u, req.leafIndex, w)]
      have hOsub : ∀ o ∈ g.opened, o ∈ O' := fun o ho => List.mem_append_left _ ho
      have hinv_mono : Inv (builder N).graph T (PubT O') z2 :=
        ⟨hz2.inv.consistent, hz2.inv.sound.mono fun _ hc => PubT.mono hOsub hc, hz2.inv.flagged⟩
      have hinv3 : Inv (builder N).graph T (PubT O')
          (z2.1, revealAllT T (tailCoords u req.leafIndex w) z2.2) :=
        (revealsT_revealTail T u req.leafIndex w).inv
          (pub_tailCoords (List.mem_append_right _ (List.mem_singleton_self _))) hinv_mono
      refine
        { inv := hinv3
          knownT := knownT_revealAllT hz2.knownT
          revealed := hz2.revealed.mono (knownLE_revealAllT T _ z2.2)
          signed := fun H hH entry hentry => ?_
          signed_logged := fun entry hentry sig' hsig' => ?_
          signed_of_opened := fun H hH o ho => ?_
          noReuse := hnoReuse_app (some sig) O' }
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact hz2.signed H hH entry hentry
        · simp only [List.mem_singleton] at hentry
          subst hentry
          rw [evalH_signWithHash_eq_scan H T u req.leafIndex req.message (hH.keyLabelled u),
            ite_eq_right hguard]
          obtain ⟨hval, _⟩ := htrace2 H hH.2
          rw [← hval]
      · rcases List.mem_append.mp hentry with hentry | hentry
        · exact hz2.signed_logged entry hentry sig' hsig'
        · simp only [List.mem_singleton] at hentry
          subst hentry
          obtain rfl := Option.some.inj hsig'
          obtain ⟨hval, hlogs⟩ := htrace2 (logFun z2.1.log) (fun _ _ hxy => logFun_of_some hxy)
          have hmem := (evalH_otsScan_some (logFun z2.1.log) (pkOf T u).parameter (pkOf T u).root
            req.leafIndex req.message (reverseBytes20 (part T (randNode u req.leafIndex req.message) .lo))
            randomizerAttemptLimit 0 hval.symm).2
          exact hlogs _ hmem
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨entry, hentry, rest⟩ := hz2.signed_of_opened H hH o ho
          exact ⟨entry, List.mem_append_left _ hentry, rest⟩
        · simp only [List.mem_singleton] at ho
          subst ho
          obtain ⟨hval, _⟩ := htrace2 H hH.2
          have hdec := (evalH_otsScan_some H (pkOf T u).parameter (pkOf T u).root
            req.leafIndex req.message (reverseBytes20 (part T (randNode u req.leafIndex req.message) .lo))
            randomizerAttemptLimit 0 hval.symm).1
          exact ⟨((u, req), some sig), List.mem_append_right _ (List.mem_singleton_self _),
            rfl, rfl, sig, rfl, hdec⟩

theorem preservesInv_game (hT : Good T) (qH : ℕ) :
    QueryImpl.PreservesInv (stack (worldHandler (N := N) qH + signHandler (pkOf T)) (gameSim T))
      (EInv T) := by
  intro t ⟨g, z⟩ h r hr
  rcases t with (n | x) | request
  · simp only [stack, StateT.run_mk, QueryImpl.add_apply, worldHandler, StateT.run_lift,
      simulateQ_bind, StateT.run_bind, support_map, Set.mem_image] at hr
    obtain ⟨⟨⟨y, g'⟩, z'⟩, hr, rfl⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨⟨y', z''⟩, hr, hr2⟩ := hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr2
    obtain ⟨heq1, rfl⟩ := Prod.mk.inj hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    have hr' : (y, z') ∈ support ((sampleSim (builder N).graph T n).run z) := by
      have : simulateQ (gameSim T) (liftM ((GameSpec N).query (.inl (.inl n)))) =
          sampleSim (builder N).graph T n := by
        rw [simulateQ_spec_query]; exact gameSim_sample T n
      rwa [← this]
    dsimp only
    exact h.sample rfl rfl (fun _ hu => hu) hr'
  · exact (h.worldHash hT qH x hr).1
  · exact h.signStep hT request hr

/-! ## Answered inputs, flags, and `DigestColl` -/

theorem node_or_fresh {O : List (Fin N × LeafIndex × Encoding)} {s : State D Rng}
    {hs : HState (Coord N) (Val (N := N)) D Rng}
    (hsound : Sound (builder N).graph T (PubT O) s hs) (u : Fin N) {dom : HashDomain}
    (hrange : hashDomainInRange dom) {payload : HashInput} {y : Rng}
    (hlog : s.log (.inl (thInput (param T u) (hashDomainFields dom) payload)) = some y) :
    hs.hit = true ∨
      (∃ (u' : Fin N) (i : Ix), param T u' = param T u ∧ i.domain = some dom ∧
        i.payload (lab T u') = payload ∧
        build T (ixNode u' i) = .inl (thInput (param T u) (hashDomainFields dom) payload)) ∨
      ∀ b, build T b ≠ .inl (thInput (param T u) (hashDomainFields dom) payload) := by
  by_cases hb : ∃ b, build T b = .inl (thInput (param T u) (hashDomainFields dom) payload)
  · obtain ⟨⟨u', ⟨⟩ | i | ⟨e, m⟩⟩, hb⟩ := hb
    · rw [build_keys] at hb; exact absurd hb (by simp)
    · rcases build_ix T u' i with ⟨e, rfl, hb', -⟩ | ⟨-, hb', -⟩ | ⟨dom', hd', hb', -⟩ <;>
        rw [hb'] at hb
      · exact absurd hb (by simp)
      · exact absurd hb (by simp)
      · obtain ⟨hP, hf, hpay⟩ := thInput_inj (Sum.inl.inj hb)
        obtain rfl := hashDomainFields_inj (Ix.domain_inRange hd') hrange hf
        exact Or.inr (Or.inl ⟨u', i, hP, hd', hpay, hb'.trans hb⟩)
    · rw [← hb] at hlog
      rcases (builder N).public_of_sound hsound (b := randNode u' e m) hlog with hhit | hpub
      · exact Or.inl hhit
      · exact absurd (hpub (prfC u') (by simp [builder, insOf])) (by simp [PubT])
  · exact Or.inr (Or.inr fun b hb' => hb ⟨b, hb'⟩)

theorem flag_of_aimed {s : State D Rng} (hflag : Flagged (builder N).graph T s) (u : Fin N)
    {dom : HashDomain} (hrange : hashDomainInRange dom) {payload : HashInput}
    (hlen : payload.length = honestLength dom) {y : Rng}
    (hlog : s.log (.inl (thInput (param T u) (hashDomainFields dom) payload)) = some y)
    (hno : ∀ b, build T b ≠ .inl (thInput (param T u) (hashDomainFields dom) payload))
    {i : Ix} {t : Tag} (haim : aim dom = some (i, t)) (hy : truncateHash y.1 = lab T u i t) :
    s.flag = true := by
  have hex : ∃ w : PublicParameter × HashDomain × HashInput × Tag,
      hashDomainInRange w.2.1 ∧ w.2.2.1.length = honestLength w.2.1 ∧
        thInput (param T u) (hashDomainFields dom) payload =
          thInput w.1 (hashDomainFields w.2.1) w.2.2.1 ∧
        aim w.2.1 = some (i, w.2.2.2) :=
    ⟨(param T u, dom, payload, t), hrange, hlen, rfl, haim⟩
  rcases hcl : target (ixNode u i) (.inl (thInput (param T u) (hashDomainFields dom) payload)) y with
    _ | cl
  · exfalso
    simp only [target, ixNode] at hcl
    split at hcl
    · exact absurd hcl (by simp)
    · rename_i hnot; exact hnot hex
  · obtain ⟨P', dom', payload', t', hrange', -, heq, haim', rfl⟩ := target_eq_some hcl
    obtain ⟨hP, hf, -⟩ := thInput_inj heq
    obtain rfl := hashDomainFields_inj hrange hrange' hf
    rw [haim] at haim'
    obtain rfl : t = t' := (Prod.mk.inj (Option.some.inj haim')).2
    refine (builder N).flag_of_flagged hflag hlog hno (b := ixNode u i) hcl ?_
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hP
    · have hw : width (ixNode u i) t = digestBits := aim_width haim
      exact (asDigest_eq_iff hw _ _).mp (by dsimp only; exact hy.symm)

/-- Canonical function at the end of a game: labels on nodes, log elsewhere. -/
noncomputable def endFun (T : Table N) (s : State D Rng) : HashFun :=
  fun x => @dite _ (∃ b, build T b = x) (Classical.propDecidable _)
    (fun h => label T h.choose) fun _ => logFun s.log x

theorem compatible_endFun (hT : Good T) {s : State D Rng}
    {hs : HState (Coord N) (Val (N := N)) D Rng} (hc : Consistent (builder N).graph T s hs) :
    Compatible T s (endFun T s) := by
  refine ⟨fun b => ?_, fun x y hxy => ?_⟩
  · have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
    unfold endFun
    rw [dite_eq_left h, injective_build hT h.choose_spec]
  · unfold endFun
    by_cases h : ∃ b, build T b = x
    · rw [dite_eq_left h]
      exact ((hc x y hxy).1 h.choose h.choose_spec).symm
    · rw [dite_eq_right h]
      exact logFun_of_some hxy

/-- Digest collision against a signed leaf of a non-reused user, witnessed in `s.log`. -/
def DigestColl (pk : Fin N → PublicKey) (s : State D Rng) (g : GameState N) : Prop :=
  ∃ (u : Fin N) (entry : SigningRequest × Signature),
    u ∉ g.reused ∧ entry ∈ sigsOf g u ∧
    ∃ (m : Message) (r : Randomizer) (y₁ y₂ : Rng),
      (m, r) ≠ (entry.1.message, entry.2.randomizer) ∧
      s.log (.inl (digestInput r (pk u).parameter (pk u).root m entry.1.leafIndex)) = some y₁ ∧
      s.log (.inl (digestInput entry.2.randomizer (pk u).parameter (pk u).root
        entry.1.message entry.1.leafIndex)) = some y₂ ∧
      truncateHash y₁.1 = truncateHash y₂.1

/-- The bad event of `tableGame`: simulator flag set or a digest collision. -/
def Event (w : (Option ((Fin N → PublicKey) × Outcome N) × State D Rng) ×
    HState (Coord N) (Val (N := N)) D Rng) : Prop :=
  w.1.2.flag = true ∨ ∃ pk o, w.1.1 = some (pk, o) ∧ DigestColl pk w.1.2 o.2

theorem EInv.event_of_forgery (hT : Good T) {g : GameState N} {z : SimState N}
    (h : EInv T (g, z)) (forgery : Fin N × Forgery)
    (hverify : ∀ H : HashFun, (∀ x y, z.1.log x = some y → H x = y) →
      evalH H (verifyProg (pkOf T forgery.1) forgery.2) = true ∧
      ∀ input ∈ logH H (verifyProg (pkOf T forgery.1) forgery.2), (z.1.log input).isSome = true)
    (hreuse : forgery.1 ∉ g.reused)
    (hfresh : ¬∃ e ∈ g.signed,
      e.1 = (forgery.1, ⟨forgery.2.signature.leafIndex, forgery.2.message⟩) ∧ e.2 = some forgery.2.signature) :
    z.2.hit = true ∨ z.1.flag = true ∨ DigestColl (pkOf T) z.1 g := by
  obtain ⟨u, f⟩ := forgery
  have hH : Compatible T z.1 (endFun T z.1) := compatible_endFun hT h.inv.consistent
  generalize endFun T z.1 = H at hH
  have hKL := hH.keyLabelled u
  have hpk := publicKeyOf_table hKL
  obtain ⟨hv, hlogged⟩ := hverify H hH.2
  have hin : ∀ x ∈ logH H (verifyWithHash (m := OracleComp SchemeHashSpec)
      (publicKeyOf H (seed T u)) f.message f.signature),
      z.1.log x = some (H x) := by
    intro x hx
    rw [hpk] at hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hlogged x hx)
    rw [hy, hH.2 x y hy]
  have hfresh' : ¬∃ e ∈ sigsOf g u,
      e.1 = ⟨f.signature.leafIndex, f.message⟩ ∧ e.2 = f.signature := by
    rintro ⟨e, he, h1, h2⟩
    obtain ⟨entry, hentry, h3, h4⟩ := mem_sigsOf.mp he
    exact hfresh ⟨entry, hentry, by rw [h3, h1], by rw [h4, h2]⟩
  have hS : Signed H (seed T u) (sigsOf g u) := by
    intro e he
    obtain ⟨entry, hentry, h1, h2⟩ := mem_sigsOf.mp he
    have hs := h.signed H hH entry hentry
    rw [h1, h2] at hs
    rw [secretKeyOf_table hKL]
    exact hs.symm
  have hv' : evalH H (verifyWithHash (m := OracleComp SchemeHashSpec)
      (publicKeyOf H (seed T u)) f.message f.signature) = true := by
    rw [hpk]; exact hv
  have hbreak := soundness H (seed T u) (sigsOf g u)
    (logH H (verifyWithHash (m := OracleComp SchemeHashSpec) (publicKeyOf H (seed T u))
      f.message f.signature))
    f.signature.leafIndex f.message f.signature hS (h.noReuse u hreuse) hfresh' rfl (fun _ hx => hx) hv'
  cases hbreak with
  | hashed dom honest payload hhonest hlength hne hmem hout =>
    have hl := hin _ hmem
    rw [hpk] at hl hhonest hout
    dsimp only [pkOf] at hl hhonest hout
    obtain ⟨i, hdom, hpay, haim⟩ := honestInput_table hKL hhonest
    have hrange := Ix.domain_inRange hdom
    have hlen : payload.length = honestLength dom := by
      rw [hlength, hpay, Ix.payload_length (lab T u) hdom]
    have hy : truncateHash (H (.inl (thInput (param T u) (hashDomainFields dom) payload))).1 =
        lab T u i .lo := by
      rw [hout, hpay, ← build_tweak T u hdom, hH.1]
      exact truncateHash_label T (b := ixNode u i) (Ix.kind_of_domain hdom)
    rcases node_or_fresh h.inv.sound u hrange hl with
      hhit | ⟨u', i', hP', hdom', hpay', hbuild⟩ | hno
    · exact Or.inl hhit
    · exfalso
      obtain rfl : i' = i := Ix.eq_of_domain hdom' hdom
      by_cases hu : u' = u
      · subst hu
        exact hne (hpay'.symm.trans hpay.symm)
      · have h1 : truncateHash (H (.inl (thInput (param T u) (hashDomainFields dom) payload))).1 =
            lab T u' i' .lo := by
          rw [← hbuild, hH.1]
          exact truncateHash_label T (b := ixNode u' i') (Ix.kind_of_domain hdom')
        have hsep : (i', .lo) ∈ sep := by
          cases i' with
          | secrets _ => simp [Ix.domain, Ix.address] at hdom'
          | chain _ _ _ | leaf _ | node _ _ =>
            exact mem_sep.mpr ((sepPart_of_ne (by simp)).mpr
              (Ix.tag_of_not (Ix.not_surrogate_of_domain hdom')).symm)
        exact (hT.2 u' u hu hP').2 (i', .lo) hsep (h1.symm.trans hy)
    · exact Or.inr (Or.inl (flag_of_aimed h.inv.flagged u hrange hlen hl hno haim hy))
  | hiddenChain e ch s hhidden hmem =>
    have hl := hin _ hmem
    rw [hpk] at hl
    dsimp only [pkOf] at hl
    have hpay : littleEndianBytes 20 (chainValueH H (param T u) (seed T u) e ch s.val) =
        (Ix.chain e ch s).payload (lab T u) := by
      rw [chainValueH_table hKL e ch ⟨s.val, by have := s.isLt; omega⟩]
      dsimp only [Ix.payload, chainValPart]
      by_cases hs : s.val = 0 <;> simp [hs, lab]
    have hbuild : build T (ixNode u (.chain e ch s)) =
        .inl (thInput (param T u) (hashDomainFields (.chain e ch s))
          (littleEndianBytes 20 (chainValueH H (param T u) (seed T u) e ch s.val))) := by
      rw [build_tweak T u (dom := .chain e ch s) rfl, hpay]
    have hl' : z.1.log (build T (ixNode u (.chain e ch s))) = some (H (build T (ixNode u (.chain e ch s)))) := by
      rw [hbuild]; exact hl
    rcases (builder N).public_of_sound h.inv.sound (b := ixNode u (.chain e ch s)) hl' with
      hhit | hpub
    · exact Or.inl hhit
    · exfalso
      by_cases hs0 : s.val = 0
      · have hmem_c : partC (ixNode u (.secrets e)) (.sec ch) ∈
            (builder N).ins T (ixNode u (.chain e ch s)) := by
          simp [builder, insOf, Ix.reads, hs0, Ix.isSurrogate_chain]
        obtain ⟨ch', w, htag, ho, hw0⟩ := hpub _ hmem_c
        have hch : ch' = ch := by cases htag; rfl
        subst hch
        obtain ⟨entry, hentry, h1, h2, sig, hsig, hdec⟩ := h.signed_of_opened H hH _ ho
        have he_mem : (entry.1.2, sig) ∈ sigsOf g u :=
          mem_sigsOf.mpr ⟨entry, hentry, Prod.ext h1 rfl, hsig⟩
        obtain ⟨w', hw', hlt⟩ := hhidden (entry.1.2, sig) he_mem h2
        rw [hpk] at hw'
        rw [hdec] at hw'
        obtain rfl := Option.some.inj hw'
        dsimp only at hlt
        omega
      · have hmem_c : partC (ixNode u (.chain e ch ⟨s.val - 1, by omega⟩)) .lo ∈
            (builder N).ins T (ixNode u (.chain e ch s)) := by
          simp [builder, insOf, Ix.reads, hs0, Ix.isSurrogate_chain]
        obtain ⟨w, ho, hle⟩ := hpub _ hmem_c
        obtain ⟨entry, hentry, h1, h2, sig, hsig, hdec⟩ := h.signed_of_opened H hH _ ho
        have he_mem : (entry.1.2, sig) ∈ sigsOf g u :=
          mem_sigsOf.mpr ⟨entry, hentry, Prod.ext h1 rfl, hsig⟩
        obtain ⟨w', hw', hlt⟩ := hhidden (entry.1.2, sig) he_mem h2
        rw [hpk] at hw'
        rw [hdec] at hw'
        obtain rfl := Option.some.inj hw'
        dsimp only at hlt hle
        rcases hle with ⟨_, hle⟩ | hle <;> omega
  | surrogateHit z dom payload hpos hmem hout =>
    have hl := hin _ hmem
    rw [hpk] at hl hout
    dsimp only [pkOf] at hl hout
    obtain ⟨hb, hpos⟩ := hpos
    have hz : z ≤ logLifetime := by
      rcases hpos with ⟨-, hz, -⟩ | ⟨rfl, -⟩
      · omega
      · exact Nat.zero_le _
    have h1 : 1 < 2 ^ (logLifetime - z) := by
      rcases hpos with ⟨-, hz', -⟩ | ⟨rfl, -⟩
      · exact Nat.one_lt_two_pow (by omega)
      · unfold logLifetime; norm_num
    set i := posIx z hz 1 h1
    have hs : i.isSurrogate = true := (posIx_isSurrogate z hz 1 h1).mpr ⟨hb, rfl⟩
    have haddr : i.address = some dom := by
      rcases hpos with ⟨hz1, -, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · have hne : z ≠ 0 := by omega
        simp only [i, posIx, dite_eq_right hne, Ix.address]
        congr 2; omega
      · simp [i, posIx, Ix.address]
    have hlen : payload.length = honestLength dom := by
      rcases hpos with ⟨-, -, rfl, hl40⟩ | ⟨-, rfl, hl1600⟩
      · rw [hl40]; rfl
      · rw [hl1600]; rfl
    have hrange := Ix.address_inRange haddr
    have hy : truncateHash (H (.inl (thInput (param T u) (hashDomainFields dom) payload))).1 =
        lab T u i i.tag := by
      rw [hout, surrogateH_table hKL z hz h1 hb]
    rcases node_or_fresh h.inv.sound u hrange hl with
      hhit | ⟨u', i', hP', hdom', hpay', hbuild⟩ | hno
    · exact Or.inl hhit
    · exfalso
      have hi : i' = i := Ix.eq_of_address (Ix.address_of_domain hdom') haddr
      rw [hi] at hdom'
      rw [Ix.not_surrogate_of_domain hdom'] at hs
      cases hs
    · exact Or.inr (Or.inl (flag_of_aimed h.inv.flagged u hrange hlen hl hno
        (aim_of_address haddr) hy))
  | digestCollision entry hentry m r hne hmem hout =>
    have hl1 := hin _ hmem
    rw [hpk] at hl1 hout
    obtain ⟨raw, hraw, h1, h2⟩ := mem_sigsOf.mp hentry
    have hlog2_some := h.signed_logged raw hraw entry.2 h2
    rw [h1] at hlog2_some
    obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hlog2_some
    have hHy₂ : H (.inl (digestInput entry.2.randomizer (pkOf T u).parameter (pkOf T u).root
        entry.1.message entry.1.leafIndex)) = y₂ := hH.2 _ y₂ hy₂
    refine Or.inr (Or.inr ⟨u, entry, hreuse, hentry, m, r,
      H (.inl (digestInput r (pkOf T u).parameter (pkOf T u).root m entry.1.leafIndex)),
      y₂, hne, hl1, hy₂, ?_⟩)
    unfold digestOf at hout
    rw [hHy₂] at hout
    exact hout

/-! ## `tableGame_support`, `tableWon_event`, and `average_seededGame_le_event` -/

theorem einv_start :
    EInv T (({} : GameState N), ((State.init : State D Rng),
      revealAllT T (List.ofFn fun u : Fin N => pkCoords u).flatten
        (Hidden.State.init (κ := Coord N) (R := Val (N := N)) (∅ : Eager.Cache D Rng)))) := by
  have hknown : KnownT T (Hidden.State.init (κ := Coord N) (R := Val (N := N))
      (∅ : Eager.Cache D Rng)).known :=
    fun c v hcv => absurd hcv (by simp [Hidden.State.init])
  have hpk := revealsT_sequenceFin (T := T) _ _ _ fun u => revealsT_revealPublicKey T u
  refine
    { inv := hpk.inv (fun c hc => ?_) (inv_init (builder N).graph T (PubT []) ∅)
      knownT := knownT_revealAllT hknown
      revealed := revealed_init _ _ _
      signed := fun _ _ _ he => absurd he List.not_mem_nil
      signed_logged := fun _ he => absurd he List.not_mem_nil
      signed_of_opened := fun _ _ _ he => absurd he List.not_mem_nil
      noReuse := fun _ _ => by simp [sigsOf] }
  obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hcs
  exact pub_pkCoords [] u c hc

theorem tableGame_support (hT : Good T) (qH : ℕ) (A : Main N)
    {w : Option ((Fin N → PublicKey) × Outcome N) × SimState N}
    (hw : w ∈ support ((simulateQ (tableSim (builder N).graph T) (tableGame qH A)).run
      (State.init, Hidden.State.init ∅))) :
    ∃ (forgery : Fin N × Forgery) (verified : Bool) (g : GameState N),
      w.1 = some (pkOf T, ((forgery, verified), g)) ∧ EInv T (g, w.2) ∧
      (g.over = false → ∀ H : HashFun, (∀ x y, w.2.1.log x = some y → H x = y) →
        verified = evalH H (verifyProg (pkOf T forgery.1) forgery.2) ∧
        ∀ input ∈ logH H (verifyProg (pkOf T forgery.1) forgery.2), (w.2.1.log input).isSome = true) := by
  have hinj : Function.Injective (pkOf T) := injective_pkOf hT
  have hpk := (revealsT_sequenceFin (T := T) _ _ _ fun u => revealsT_revealPublicKey T u)
    (State.init, Hidden.State.init ∅)
  unfold tableGame at hw
  rw [simulateQ_bind, StateT.run_bind, hpk, pure_bind] at hw
  dsimp only at hw
  rw [ite_eq_left hinj, simulateQ_map, simulateQ_gameSim, StateT.run_map, support_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  unfold play at hw'
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw'
  obtain ⟨r1, hr1, hw'⟩ := hw'
  rw [simulateQ_stack, support_map] at hr1
  obtain ⟨⟨forgery, g1, z1⟩, hr1, rfl⟩ := hr1
  have h1 : EInv T (g1, z1) := OracleComp.simulateQ_run_preservesInv _ _
    (preservesInv_game hT qH) _ _ einv_start _ hr1
  dsimp only at hw'
  rw [StateT.run_bind] at hw'
  simp only [StateT.run_pure, bind_pure_comp] at hw'
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, support_map] at hw'
  obtain ⟨⟨verified, g2, z2⟩, hr2, rfl⟩ := hw'
  obtain ⟨h2, -, hok⟩ := run_uHash_trace _ (stack (worldHandler (N := N) qH) (gameSim T)) (EInv T)
    (fun σ => σ.2.1.log) (fun σ => σ.1.over = false)
    (fun x s hs r hr => EInv.worldHash hT qH (g := s.1) (z := s.2) hs x hr) h1 hr2
  exact ⟨forgery, verified, g2, rfl, h2, fun hover H hH => (hok hover).2 H hH⟩

/-- **A won game ends in the event.** -/
theorem tableWon_event (hT : Good T) (qH : ℕ) (A : Main N)
    {w : Option ((Fin N → PublicKey) × Outcome N) × SimState N}
    (hw : w ∈ support ((simulateQ (tableSim (builder N).graph T) (tableGame qH A)).run
      (State.init, Hidden.State.init ∅)))
    (hwon : TableWon w.1) : w.2.2.hit = true ∨ Event ((w.1, w.2.1), w.2.2) := by
  obtain ⟨forgery, verified, g, hw1, hinv, hver⟩ := tableGame_support hT qH A hw
  obtain ⟨o, ho, hverified, hover, hreuse, hfresh⟩ := hwon
  rw [hw1] at ho
  obtain rfl := Option.some.inj ho
  dsimp only at hverified hover hreuse hfresh
  subst hverified
  rcases hinv.event_of_forgery hT forgery
      (fun H hH => ⟨((hver hover H hH).1).symm, (hver hover H hH).2⟩) hreuse hfresh with
    h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨pkOf T, _, hw1, h1⟩)

/-- **The game of `N` keys, by the event.** -/
theorem average_seededGame_le_event (qH : ℕ) (A : Main N) :
    average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won z.1]) ≤
      average (fun T : Table N => if Good T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run
            (State.init, Hidden.State.init ∅))
          (fun w =>
            open scoped Classical in
            (if Event ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) := by
  classical
  exact average_seededGame_le qH A Event fun _ hT _ hw hwon => tableWon_event hT qH A hw hwon

end leanXMSS.MultiUser.Core

end
