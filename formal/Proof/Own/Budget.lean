module

public import Proof.Scheme.LazyAttempt
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# The adversary's own budget

The pieces for bounding the forgery probability by the adversary's own hash calls rather than by
the whole game's: the adversary's own hash calls (`OwnHashBound`), and the verifier's, at most
`verifyHashCalls` (`total_verify`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

/-- A hash query of the game's world. -/
def IsWorldHashQuery : OracleWorld.Domain → Prop := fun input => input matches .inr _

instance : DecidablePred IsWorldHashQuery := fun input => by
  unfold IsWorldHashQuery; infer_instance

/-- A model adversary's own hash query: uniform samples and signing requests are free. -/
def IsAdvHashAction : (OracleWorld + SigningSpec).Domain → Prop := fun input => input matches .inl (.inr _)

instance : DecidablePred IsAdvHashAction := fun input => by
  unfold IsAdvHashAction; infer_instance

/-- A model adversary's own hash queries are at most `q` on every path. -/
def OwnHashBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ publicKey, IsQueryBoundP (adversary.main publicKey) IsAdvHashAction q

/-! ## The verifier's hash calls -/

section VerifyBound

open Concrete

local notation "HC" => OracleComp HashSpec

theorem total_pure {α : Type} (value : α) (n : Nat) : IsTotalQueryBound (pure value : HC α) n :=
  isQueryBound_pure _ _ _ _

theorem total_oracleHash (input : HashInput) :
    IsTotalQueryBound (Concrete.oracleHash input : HC HashOutput) 1 := by
  rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, ← bind_pure (liftM _),
    isTotalQueryBound_query_bind_iff]
  exact ⟨Nat.one_pos, fun _ => total_pure _ _⟩

theorem total_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    IsTotalQueryBound (Concrete.tweakableHash parameter domain payload : HC Digest) 1 := by
  unfold Concrete.tweakableHash
  exact isTotalQueryBound_bind (total_oracleHash _) fun _ => total_pure _ 0

theorem total_encodingHash (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    IsTotalQueryBound (Concrete.encodingHash parameter root leafIndex message randomness : HC Digest) 1 := by
  unfold Concrete.encodingHash
  exact isTotalQueryBound_bind (total_oracleHash _) fun _ => total_pure _ 0

theorem total_chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    ∀ (position steps : Nat) (value : Digest),
      IsTotalQueryBound (Concrete.chainWalk parameter leafIndex chain position steps value : HC Digest) steps
  | _, 0, _ => total_pure _ _
  | position, steps + 1, value => by
      rw [Concrete.chainWalk]
      refine isTotalQueryBound_bind (total_chainWalk parameter leafIndex chain position steps value)
        fun previous => ?_
      split
      · exact total_tweakableHash _ _ _
      · exact total_pure _ _

theorem total_sequenceFin {α : Type} (b : Nat) :
    ∀ {n : Nat} (computation : Fin n → HC α), (∀ index, IsTotalQueryBound (computation index) b) →
      IsTotalQueryBound (Concrete.sequenceFin computation) (n * b)
  | 0, _, _ => total_pure _ _
  | n + 1, computation, h => by
      rw [Concrete.sequenceFin]
      have hrest := total_sequenceFin b (fun index : Fin n => computation index.succ) fun index => h _
      have hmul : (n + 1) * b = b + (n * b + 0) := by ring
      rw [hmul]
      exact isTotalQueryBound_bind (h 0) fun _ => isTotalQueryBound_bind hrest fun _ => total_pure _ 0

theorem total_authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) :
    ∀ (levels : Nat) (leaf : Digest),
      IsTotalQueryBound (Concrete.authenticationRoot parameter leafIndex signature levels leaf : HC Digest)
        levels
  | 0, _ => total_pure _ _
  | levels + 1, leaf => by
      rw [Concrete.authenticationRoot]
      refine isTotalQueryBound_bind (total_authenticationRoot parameter leafIndex signature levels leaf)
        fun current => ?_
      unfold Concrete.authenticationNodeHash
      split
      · split
        · exact total_tweakableHash _ _ _
        · exact total_tweakableHash _ _ _
      · exact (total_pure _ 0).mono (Nat.zero_le _)

theorem total_authenticationRoot_tree (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) (leaf : Digest) :
    IsTotalQueryBound (Concrete.authenticationRoot parameter leafIndex signature treeHeight leaf : HC Digest)
      treeHeight := by
  have h := total_authenticationRoot parameter leafIndex signature
  exact h _ _

/-- The verifier's hash calls, on every path: the digest, then, only for a codeword, its chains'
remaining `verificationChainHashes = 80 · 3 - 160 = 80` steps, the leaf and the path: `114`. A digest
that is no codeword ends the verification after one call. -/
def verifyHashCalls : Nat := 1 + (verificationChainHashes + (1 + treeHeight))

theorem verifyHashCalls_eq : verifyHashCalls = 114 := by
  simp [verifyHashCalls, verificationChainHashes, numChains, chainLength, winternitzBits, targetSum,
    treeHeight]

theorem total_bind_le {α β : Type} {first : HC α} {next : α → HC β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem total_bind_pure {α β : Type} {first : HC α} {a : Nat} (f : α → β) (h : IsTotalQueryBound first a) :
    IsTotalQueryBound (first >>= fun value => pure (f value)) a :=
  (isTotalQueryBound_bind h fun _ => total_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))

/-- Computations in index order, each within its own bound, are within the sum of the bounds. -/
theorem total_sequenceFin_sum {α : Type} :
    ∀ {n : Nat} (computation : Fin n → HC α) (b : Fin n → Nat),
      (∀ index, IsTotalQueryBound (computation index) (b index)) →
      IsTotalQueryBound (Concrete.sequenceFin computation) (∑ index, b index)
  | 0, _, _, _ => total_pure _ _
  | n + 1, computation, b, h => by
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      have hrest := total_sequenceFin_sum (fun index : Fin n => computation index.succ)
        (fun index => b index.succ) fun index => h _
      exact total_bind_le (h 0) (fun _ => total_bind_le hrest (fun _ => total_pure _ 0) le_rfl)
        (by omega)

/- The tree's height and the chain count, unfolded to literals, unroll the verifier under `whnf`. -/
attribute [local irreducible] treeHeight numChains in
theorem total_verify (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    IsTotalQueryBound (Concrete.verify publicKey leafIndex message signature : HC Bool) verifyHashCalls := by
  unfold Concrete.verify
  refine total_bind_le (total_encodingHash _ _ _ _ _)
    (b := verificationChainHashes + (1 + treeHeight)) (fun digest => ?_)
    (by simp [verifyHashCalls])
  split
  · rename_i encoding hdecode
    have hvalid := (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
    have hchains : IsTotalQueryBound
        (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature : HC _)
        verificationChainHashes := by
      rw [← TargetSum.verificationWork_eq encoding hvalid]
      exact total_sequenceFin_sum _ _ fun chain => total_chainWalk _ _ _ _ _ _
    refine total_bind_le hchains (b := 1 + treeHeight) (fun _ => ?_) (Nat.le_refl _)
    refine total_bind_le (by unfold Concrete.leafHash; exact total_tweakableHash _ _ _)
      (b := treeHeight) (fun _ => ?_) (Nat.le_refl _)
    unfold Concrete.verifyAfterLeaf
    exact total_bind_pure _ (total_authenticationRoot_tree _ _ _ _)
  · exact (total_pure _ _).mono (Nat.zero_le _)

/-- A hash-only computation's queries, lifted into the game's world, are all hash queries. -/
theorem isQueryBoundP_liftM_of_total {α : Type} (computation : HC α) (n : Nat)
    (h : IsTotalQueryBound computation n) :
    IsQueryBoundP (liftM computation : OracleComp OracleWorld α) IsWorldHashQuery n := by
  have hall : IsQueryBoundP computation (fun _ => True) n :=
    (isQueryBound_congr (fun _ _ => by simp) (fun _ _ => by simp)).mp h
  exact IsQueryBoundP.liftComp_subSpec (q := IsWorldHashQuery) (fun _ => iff_of_true trivial (by rfl)) hall

end VerifyBound

end leanXMSS.Security
end

end
