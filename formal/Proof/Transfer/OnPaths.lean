module

public import Model.SufCma
public import Proof.Transfer.SufCma
public import Proof.Transfer.QueryCost

/-!
# Strong unforgeability with bounds on every path, a proof device

The statement (`Model/SufCma.lean`) counts the work of a run inside its game and bounds the counts
with probability one. The proofs bound the two-phase adversary's own calls of `π` and `π⁻¹` on
every path of its computation instead (`TwoPhaseQueryCostAtMost`), and play the plain two-phase game
(`plainTwoPhaseGame`), which returns the winning bit alone. `StronglyUnforgeableOnPaths` is security
in that game; `Proof/Transfer/VerifierMode.lean` derives the statement's notion from it.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Model

open Transfer

variable {Req Resp : Type}

/-! ## The signing phase of a game -/

/-- The signing phase: the adversary's queries answered by the model's oracles and by the signer,
each request and answer logged. -/
abbrev phase {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    OracleComp RandomPermutationOracles (α × QueryLog (Req →ₒ Resp)) :=
  (simulateQ
    (QueryImpl.ofLift RandomPermutationOracles
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Req →ₒ Resp) sign) oa).run

theorem phase_pure {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (a : α) :
    phase sign (pure a) = pure (a, []) := by
  simp [phase]

theorem phase_query_bind_inl {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= k) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦ phase sign (k u) := by
  have h : (liftM (RandomPermutationOracles.query t) :
      WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles) _).run =
      (fun u ↦ (u, [])) <$> (liftM (RandomPermutationOracles.query t) :
        OracleComp RandomPermutationOracles _) := rfl
  simp [phase, h]

theorem phase_query_bind_inr {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (r : Req) (k : Resp → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r)) >>= k) =
      sign r >>= fun u ↦ (fun z ↦ (z.1, (⟨r, u⟩ : (_ : Req) × Resp) :: z.2)) <$> phase sign (k u) := by
  simp [phase]

theorem phase_map {α β : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (f : α → β)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (f <$> oa) = (fun z ↦ (f z.1, z.2)) <$> phase sign oa := by
  simp [phase]

variable {Seed Range PK SK Index M Sig F : Type}

/-- The proofs' game, its signing phase named. -/
theorem forgeryGame_eq (scheme : SufCma.Scheme Seed PK SK Req Resp F)
    (adversary : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    SufCma.forgeryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        scheme.generateKeys seed >>= fun keys ↦
          phase (scheme.sign keys.2) (adversary keys.1) >>= fun z ↦
            scheme.verify keys.1 z.1 >>= fun verified ↦
              pure (scheme.winningCondition z.2 z.1 && verified) := rfl

section OnPaths

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- A scheme of the statement fixed to range `r`, in the single-phase proofs' game: requests are an
index and a message, forgeries an index, a message and a signature; a forgery wins when no index of
the transcript repeats and the signer never answered the forgery's index and message with its
signature. -/
def SignatureScheme.toSufCma (scheme : SignatureScheme Seed Range PK SK Index M Sig) (r : Range) :
    Transfer.SufCma.Scheme Seed PK SK (Index × M) (Option Sig) (Index × M × Sig) where
  sampleSeed := scheme.sampleSeed
  generateKeys seed := scheme.generateKeys seed r
  sign sk request := scheme.sign sk request.1 request.2
  verify pk forgery := scheme.verify pk forgery.1 forgery.2.1 forgery.2.2
  winningCondition log forgery :=
    decide (NoIndexReused log ∧
      ¬Transfer.SufCma.SignerReturnedForgery log (forgery.1, forgery.2.1) forgery.2.2)

/-- The plain (uncounted) two-phase forgery game with adaptive range choice. -/
noncomputable def plainTwoPhaseGame (scheme : SignatureScheme Seed Range PK SK Index M Sig)
    (adversary : ForgeryAdversary Range PK Index M Sig) :
    OracleComp RandomPermutationOracles Bool := do
  let (range, cont) ← adversary
  let seed ← liftM scheme.sampleSeed
  let (pk, sk) ← scheme.generateKeys seed range
  let (forgery, log) ← phase (fun req ↦ scheme.sign sk req.1 req.2) (cont pk)
  let verified ← scheme.verify pk forgery.1 forgery.2.1 forgery.2.2
  return (scheme.toSufCma range).winningCondition log forgery && verified

/-- Every two-phase adversary that itself makes at most `q` calls of `π` and `π⁻¹` in total on every
path (across both phases), and any number of signing requests, wins `plainTwoPhaseGame` with
probability at most `(q + slack) · 2^-securityBits`. -/
def StronglyUnforgeableOnPaths (scheme : SignatureScheme Seed Range PK SK Index M Sig)
    (slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : ForgeryAdversary Range PK Index M Sig,
    TwoPhaseQueryCostAtMost adversary q →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end OnPaths

/-! ## Weight bounds through a simulation -/

theorem queryCostAtMost_simulateQ {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} {α : Type} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t) w₂ (w₁ t))
    {X : OracleComp spec₁ α} {Q : ℕ} (h : QueryCostAtMost X w₁ Q) :
    QueryCostAtMost (simulateQ impl X) w₂ Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact ((hstep t).bind fun u ↦ ih u (h.2 u)).mono (by omega)

end leanXMSS.Model

end
