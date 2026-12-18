module

public import Proof.Transfer.AdvBudget
public import ToCslib.Data.Fin.MOfFn

@[expose] public section

/-!
# `n` users of a two-hash scheme as one scheme

`SchemeWithTwoHashes.users S n` is the scheme whose key is the keys of `n` users of `S`, drawn
independently: a request names a user and a request of `S`, and is answered with that user's
secret key; a forgery names a user and a forgery of `S`, and is verified with that user's public
key. It wins under the winning condition of `S` on the part of the transcript that is about the
forgery's user (`userLog`).

`MuRomBound` is the form in which the random-oracle bound of `n` users enters the transfer to the
random-permutation model: every adversary that itself makes at most `q` hash calls on every path
wins the random-oracle experiment of the `n` users with probability at most `ε q`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

open Model Transfer

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- The entries of a transcript of `n` users that are about user `u`, as a transcript of `S`. -/
def userLog {n : ℕ} (log : QueryLog ((Fin n × Req) →ₒ Resp)) (u : Fin n) : QueryLog (Req →ₒ Resp) :=
  log.filterMap fun entry ↦ if entry.1.1 = u then some ⟨entry.1.2, entry.2⟩ else none

/-- The keys of `n` users: the pairs of key generation, split into public and secret keys. -/
def splitKeys {n : ℕ} (keys : Fin n → PK × SK) : (Fin n → PK) × (Fin n → SK) :=
  (fun u ↦ (keys u).1, fun u ↦ (keys u).2)

/-- `n` users of `S` as one scheme: independent seeds, a key pair per user, requests and forgeries
that name a user, and the winning condition of `S` on the forgery's user's part of the
transcript. -/
def _root_.leanXMSS.Transfer.SchemeWithTwoHashes.users
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (n : ℕ) :
    SchemeWithTwoHashes R₁ R₂ K (Fin n → Seed) (Fin n → PK) (Fin n → SK) (Fin n × Req) Resp
      (Fin n × F) where
  sample := Fin.mOfFn n fun _ ↦ S.sample
  keygen seeds := splitKeys <$> Fin.mOfFn n fun u ↦ S.keygen (seeds u)
  sign sks request := S.sign (sks request.1) request.2
  verify pks forgery := S.verify (pks forgery.1) forgery.2
  win log forgery := S.win (userLog log forgery.1) forgery.2

variable [SampleableType R₁] [SampleableType R₂]

/-- The random-oracle bound of `n` users of `S`: every adversary that itself makes at most `q`
hash calls on every path wins the random-oracle experiment with probability at most `ε q`. -/
def MuRomBound (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (n : ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ q (main : (Fin n → PK) → OracleComp (World R₁ R₂ + ((Fin n × Req) →ₒ Resp)) (Fin n × F)),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
      Pr{let r ← romExperiment cut (S.users n) main}[r.1 = true] ≤ ε q

end leanXMSS.MultiUser

end
