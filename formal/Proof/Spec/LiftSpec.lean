module

public import Proof.Spec.Fixed
public import Scheme.Spec

@[expose] public section

/-!
# The spec under a fixed permutation

Every algorithm of `Scheme/Spec.lean` draws no coin: under an implementation that answers `π` by a
fixed permutation `σ` it returns its value `runFixed σ` with certainty.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model

variable {σ : Equiv.Perm KeccakState} {impl : QueryImpl RandomPermutationOracles ProbComp}
  (h : Answers σ impl)
include h

theorem fixed_keccak256 (data : Bytes) : Fixed σ impl (keccak256 data) :=
  .map _ (fixed_keccak256With h data)

theorem fixed_shake256 (data : Bytes) (length : ℕ) : Fixed σ impl (shake256 data length) :=
  .map _ (fixed_shake256With h data length)

theorem fixed_th (P address x : Bytes) : Fixed σ impl (th P address x) :=
  .map _ (fixed_keccak256 h _)

theorem fixed_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    Fixed σ impl (secrets P S count address) :=
  .map _ (fixed_shake256 h _ _)

theorem fixed_chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) :
    Fixed σ impl (chain P e i value start stop) :=
  .foldlM _ fun _ _ _ ↦ fixed_th h _ _ _

theorem fixed_wotsPk (P S : Bytes) (e : ℕ) : Fixed σ impl (wotsPk P S e) :=
  .bind (fixed_secrets h _ _ _ _) fun _ ↦ .bind (.mapM fun _ _ ↦ fixed_chain h _ _ _ _ _ _)
    fun _ ↦ fixed_th h _ _ _

theorem fixed_merkle (P : Bytes) (first : ℕ) :
    ∀ (height : ℕ) (leaves : List Bytes), Fixed σ impl (merkle (treeNode P) first height leaves)
  | 0, _ => .pure _
  | height + 1, leaves => .bind (fixed_merkle P first height leaves) fun _ ↦
      .bind (.mapM fun _ _ ↦ fixed_th h _ _ _) fun _ ↦ .pure _

theorem fixed_climb (P value : Bytes) (e : ℕ) (path : List Bytes) :
    Fixed σ impl (climb (treeNode P) value e path) :=
  .foldlM _ fun _ _ _ ↦ fixed_th h _ _ _

theorem fixed_surrogate (P S : Bytes) (z : ℕ) : Fixed σ impl (surrogate P S z) :=
  .map _ (fixed_secrets h _ _ _ _)

theorem fixed_spine (P S : Bytes) : ∀ (z : ℕ) (top : Bytes) (k : ℕ),
    Fixed σ impl (spine P S z top k)
  | _, _, 0 => .pure _
  | z, _, k + 1 => .bind (fixed_surrogate h _ _ _) fun _ ↦ .bind (fixed_th h _ _ _) fun _ ↦
      .bind (fixed_spine P S (z + 1) _ k) fun _ ↦ .pure _

theorem fixed_keygen (seed : Bytes) (b : Fin (H + 1)) : Fixed σ impl (keygen seed b) :=
  .bind (fixed_shake256 h _ _) fun _ ↦
    .bind (.mapM fun _ _ ↦ fixed_wotsPk h _ _ _) fun _ ↦ .bind (fixed_merkle h _ _ _ _)
      fun _ ↦ .bind (fixed_spine h _ _ _ _ _) fun _ ↦ .pure _

theorem fixed_digits (P root : Bytes) (e : ℕ) (m R : Bytes) : Fixed σ impl (digits P root e m R) :=
  .bind (fixed_keccak256 h _) fun _ ↦ .pure _

theorem fixed_randomizer (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c : ℕ, Fixed σ impl (randomizer P root e m R0 attempts c)
  | 0, _ => .pure _
  | attempts + 1, c => .bind (fixed_digits h _ _ _ _ _) fun _ ↦
      .ite _ (fun _ ↦ .pure _) fun _ ↦ fixed_randomizer P root e m R0 attempts (c + 1)

theorem fixed_path (sk : SecretKey) (e : ℕ) : Fixed σ impl (path sk e) :=
  .bind (.mapM fun _ _ ↦ fixed_wotsPk h _ _ _) fun _ ↦ .bind (fixed_merkle h _ _ _ _)
    fun _ ↦ .pure _

theorem fixed_sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Fixed σ impl (sign sk e m) := by
  refine .ite _ (fun _ ↦ .pure _) fun _ ↦ .bind (fixed_keccak256 h _) fun _ ↦
    .bind (fixed_randomizer h _ _ _ _ _ _ _) fun r ↦ ?_
  rcases r with _ | ⟨R, x⟩
  · exact .pure _
  · exact .bind (fixed_secrets h _ _ _ _) fun _ ↦ .bind (.mapM fun _ _ ↦ fixed_chain h _ _ _ _ _ _)
      fun _ ↦ .bind (fixed_path h _ _) fun _ ↦ .pure _

theorem fixed_wotsPkFromSig (P root : Bytes) (e : ℕ) (m R values : Bytes) :
    Fixed σ impl (wotsPkFromSig P root e m R values) :=
  .bind (fixed_digits h _ _ _ _ _) fun _ ↦ .ite _ (fun _ ↦ .pure _) fun _ ↦
    .bind (.mapM fun _ _ ↦ fixed_chain h _ _ _ _ _ _) fun _ ↦ .map _ (fixed_th h _ _ _)

theorem fixed_verify (pk m sig : Bytes) : Fixed σ impl (verify pk m sig) := by
  refine .ite _ (fun _ ↦ .pure _) fun _ ↦ .bind (fixed_wotsPkFromSig h _ _ _ _ _ _) fun leaf ↦ ?_
  rcases leaf with _ | leaf
  · exact .pure _
  · exact .bind (fixed_climb h _ _ _ _) fun _ ↦ .pure _

end leanXMSS.Spec
