module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanXMSS: quantum strong unforgeability (SUF-CMA) theorems

In the quantum random permutation model (QRPM), the stateful SUF-CMA game
(`Model/Quantum/SufCma.lean`) uses one uniform permutation `π` of the 1,600-bit Keccak state
for key generation, signing, verification and the adversary. Signing requests are classical.

- The adversary chooses the width of each round classically and adaptively. Each slot permits
  a coherent choice of forward or inverse direction and receives an XOR response.
- `depth` bounds the number of rounds. In counting mode `{.direct}`, only the adversary's
  queries to `π` and `π⁻¹` count toward `q`, one per slot, summed over all rounds.
- `maxSignings` caps requests for the forgery target. Distinct leaf indices already limit
  requests for that user to `2^b ≤ 2^32`.
- `maxTotalSignings` caps the total across all users, including repeats and failures. Other
  users have no individual cap. In the single-user theorem the two caps coincide.

Each theorem gives a general bound for all `q` and `depth`. The `1/2` guarantee is a separate
result. At `q = 2^109` and `depth = 2^40`, the general bound exceeds `1/2`.
See `SECURITYMODEL.md` for the security model.
-/

@[expose] public section

namespace leanXMSS

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for every pruning `b`.

- The adversary makes at most `q` superposition queries to `π` or `π⁻¹` in total, in at most
  `depth` rounds of parallel queries.
- The budget of `2^32` classical signing requests covers every leaf. A winning run uses
  distinct leaf indices, so it makes at most `2^b` requests.
- The general bound holds for all `q` and `depth`. The `1/2` guarantee holds when
  `depth ≤ 2^40` and `q ≤ 2^109`. -/
theorem qrpmUnforgeability (b : Fin 33) (q depth : ℕ) :
    let maxSignings := 2 ^ 32
    -- General bound for all `q` and `depth`
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxSignings) (countingMode := {.direct}) (q := q)
      (((1560 * q * depth + 288_000_000 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 84)
    ∧
    -- Separate `1/2` guarantee
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxSignings) (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeability_proof b q depth

/-- Multi-user QRPM strong unforgeability for every pruning `b`.

- Up to `2^40` users each have a key pruned at `b`.
- The adversary makes at most `q` superposition queries to `π` or `π⁻¹` in total, in at most
  `depth` rounds of parallel queries.
- The budget of `2^40 · 2^32 = 2^72` classical signing requests is shared across all users.
  Only the user of the forgery has an individual cap of `2^32` requests. A winning run uses
  distinct leaf indices for that user and may repeat indices for other users.
- The general bound holds for all `q` and `depth`. The `1/2` guarantee holds when
  `depth ≤ 2^40` and `q ≤ 2^109`.

For one user, `qrpmUnforgeability` gives a stronger general bound. Its additive term is smaller
by a factor of `2^40`. The terms involving `q` and `depth` and the `1/2` guarantee are identical. -/
theorem multiUserQrpmUnforgeability (b : Fin 33) (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    -- General bound for all `q` and `depth`
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((1560 * q * depth + 288_000_000 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 44)
    ∧
    -- Separate `1/2` guarantee
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeability_proof b q depth

end leanXMSS
