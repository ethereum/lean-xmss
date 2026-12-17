module

public import Proof.Transfer.SingleUser
public import Proof.Transfer.SufCma
public import Proof.Transfer.QueryCost

/-!
# Strong unforgeability with bounds on every path, a proof device

The one-key game (`Proof/Transfer/SingleUser.lean`) counts the work of a run inside its game and
puts the bound on the work inside the winning event. The proofs bound the adversary's own calls of
`π` and `π⁻¹` on every path of its computation instead, and play the proofs' game
(`Proof/Transfer/SufCma.lean`), which returns the winning bit alone. A scheme of the statement is a
scheme of that game (`SignatureScheme.toSufCma`): a request is an index and a message, a forgery a
message and a signature, and a forgery wins when no index was requested twice and the signer did not
return it. `StronglyUnforgeableOnPaths` is security in that game; `Proof/Transfer/VerifierMode.lean`
derives the one-key game's notion from it, and `Proof/Transfer/OneUser.lean` the statement's with
one user.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Model

variable {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- A scheme of the statement in the proofs' game: requests are an index and a message, forgeries
a message and a signature; a forgery wins when no index of the transcript repeats and the signer
never answered the forgery's message with its signature. -/
def SignatureScheme.toSufCma (scheme : SignatureScheme Seed PK SK Index M Sig) :
    Transfer.SufCma.Scheme Seed PK SK (Index × M) (Option Sig) (M × Sig) where
  sampleSeed := scheme.sampleSeed
  generateKeys := scheme.generateKeys
  sign sk request := scheme.sign sk request.1 request.2
  verify pk forgery := scheme.verify pk forgery.1 forgery.2
  winningCondition log forgery :=
    decide (SingleUser.NoIndexReused log ∧
      ¬Transfer.SufCma.SignerReturnedForgery Prod.snd log forgery.1 forgery.2)

/-- Every adversary that itself makes at most `q` calls of `π` and `π⁻¹` on every path, and any
number of signing requests, wins the proofs' game with probability at most
`(q + slack) · 2^-securityBits`. -/
def StronglyUnforgeableOnPaths (scheme : SignatureScheme Seed PK SK Index M Sig)
    (slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PK →
      OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (M × Sig),
    (∀ pk : PK, Transfer.QueryCostAtMost (adversary pk) Transfer.SufCma.adversaryPermutationCost q) →
      Pr{let b ← runWithRandomPermutation
          (Transfer.SufCma.forgeryGame scheme.toSufCma adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanXMSS.Model

namespace leanXMSS.Model

open Model Transfer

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

variable {Seed PK SK F : Type}

/-- The proofs' game, its signing phase named. -/
theorem forgeryGame_eq (scheme : SufCma.Scheme Seed PK SK Req Resp F)
    (adversary : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    SufCma.forgeryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        scheme.generateKeys seed >>= fun keys ↦
          phase (scheme.sign keys.2) (adversary keys.1) >>= fun z ↦
            scheme.verify keys.1 z.1 >>= fun verified ↦
              pure (scheme.winningCondition z.2 z.1 && verified) := rfl

/-! ## Weight bounds through a simulation -/

theorem queryCostAtMost_simulateQ {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} {α : Type} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ) (hstep : ∀ t, Transfer.QueryCostAtMost (impl t) w₂ (w₁ t))
    {X : OracleComp spec₁ α} {Q : ℕ} (h : Transfer.QueryCostAtMost X w₁ Q) :
    Transfer.QueryCostAtMost (simulateQ impl X) w₂ Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact ((hstep t).bind fun u ↦ ih u (h.2 u)).mono (by omega)

end leanXMSS.Model

end
