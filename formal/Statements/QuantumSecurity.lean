module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanXMSS: quantum strong unforgeability (SUF-CMA) theorems

The stateful SUF-CMA game (`Model/Quantum/SufCma.lean`) uses one uniform permutation `π` of the
1,600-bit Keccak state for key generation, signing, verification and the adversary.

- Each of at most `d` rounds queries `P` parallel slots with coherent forward or inverse choice
  and XOR responses. The adversary makes at most `P * d` permutation queries.
- The counting mode `{.signingRequests}` charges one unit to `q` for each classical signing
  request across all users, including repeats and failures.
- A winning run uses distinct leaf indices for the user of the forgery. This already limits
  requests for that user to `2^b ≤ 2^32`.

Each theorem gives a general bound for all widths and depths and a separate `1/2` guarantee.
See `SECURITYMODEL.md` for the security model.
-/

@[expose] public section

namespace leanXMSS

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for every pruning `b`.

- The signing budget covers every leaf of the key, up to `2^32` requests.
- The `1/2` guarantee holds when `d ≤ 2^40` and `P * d ≤ 2^109`. -/
theorem qrpmUnforgeability (b : Fin 33) (P d : ℕ) :
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxSignings)
      (((1560 * P * d ^ 2 + 288_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 84)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxSignings) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeability_proof b P d

/-- Multi-user QRPM strong unforgeability for every pruning `b`.

- Up to `2^40` users each have a key pruned at `b`.
- The shared signing budget is `maxUsers * maxSignings`, where `maxSignings = 2^32` is the
  number of leaves in a full tree.
- Requests for users other than the user of the forgery may repeat leaf indices.
- The `1/2` guarantee holds when `d ≤ 2^40` and `P * d ≤ 2^109`. -/
theorem multiUserQrpmUnforgeability (b : Fin 33) (P d : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxUsers * maxSignings)
      (((1560 * P * d ^ 2 + 288_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 44)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := maxUsers) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxUsers * maxSignings) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeability_proof b P d

end leanXMSS
