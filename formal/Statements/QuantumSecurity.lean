module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanXMSS: quantum strong unforgeability (SUF-CMA) theorems

The stateful SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model
(QRPM): one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. Each quantum round queries `P` parallel slots with coherent
forward/inverse choice and XOR responses. Signing requests are classical; a run that requests one
leaf index twice for the forged user is a loss.

For a single user, `q` counts only quantum rounds. For up to `2^40` users, `q` counts rounds
plus all signing requests, including repeats and failures. See `SECURITYMODEL.md` for the security
model summary.
-/

@[expose] public section

namespace leanXMSS

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for every pruning `b` (`Spec.scheme b`, `b ≤ 32`):
with arbitrary non-reusing classical signing requests and `q` rounds of `P` parallel coherent
`π`/`π⁻¹` slots, gives a general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`,
`P * q ≤ 2^109`. -/
theorem qrpmUnforgeability (b : Fin 33) (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 84)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeability_proof b P q

/-- Multi-user QRPM strong unforgeability for every pruning `b` (`Spec.scheme b`, `b ≤ 32`):
up to `2^40` users (all pruned at `b`), with at most `q` quantum rounds and signing requests
combined. Gives a general upper bound for all positive widths `P` and budgets `q`, and a `1/2`
guarantee at `q ≤ 2^40`, `P * q ≤ 2^109`. -/
theorem multiUserQrpmUnforgeability (b : Fin 33) (P q : ℕ) (hP : 1 ≤ P) :
    -- General bound for positive widths and all combined budgets
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .signingRequests}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 40)
    ∧
    -- Concrete 1/2 guarantee for combined budgets up to `2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .signingRequests}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeability_proof b P q hP

end leanXMSS
