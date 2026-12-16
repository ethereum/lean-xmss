module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of the verifier

A verification makes at most `verifyCalls = 126` calls of `π`, whatever `π` answers, and exactly
126 when it accepts: the digits, then, once they sum to `T`, the `V · (W − 1) − T = 80` steps to the
chain ends, the 13 calls of the leaf and the `H` nodes of the path, whatever root it reaches.
-/

namespace leanXMSS.Spec

open Model Calls

/-- The calls of `π` of a verification that reaches the root: the digits, the chain steps from
digits of sum `T`, the leaf and the path. -/
def verifyCalls : ℕ := 1 + (V * (W - 1) - T) + 13 + H

theorem verifyCalls_eq : verifyCalls = 126 := by decide

namespace Calls

/-- The verifier: at most `verifyCalls` calls, and exactly `verifyCalls` when it accepts. -/
theorem runs_verify (pk m sig : Bytes) :
    Runs (verify pk m sig) fun b n ↦ n ≤ verifyCalls ∧ (b = true → n = verifyCalls) := by
  unfold verify
  split
  · exact Runs.pure _ ⟨Nat.zero_le _, fun h ↦ by cases h⟩
  · next hlen =>
    simp only [not_or, Decidable.not_not] at hlen
    obtain ⟨hpk, hm, hsig⟩ := hlen
    have hP : (pk.take N).length = N := by rw [List.length_take, hpk]; decide
    have hroot : (pk.drop N).length ≤ N := by rw [List.length_drop, hpk]; decide
    have hR : ((sig.drop 4).take N).length = N := by
      rw [List.length_take, List.length_drop, hsig]
      decide
    have hv : ((sig.drop (4 + N)).take (V * N)).length = V * N := by
      rw [List.length_take, List.length_drop, hsig]
      decide
    have hpath : (sig.drop (4 + N + V * N)).length = H * N := by
      rw [List.length_drop, hsig]
      decide
    refine (runs_wotsPkFromSig _ hP hroot hm hR hv).bind fun r n hr ↦ ?_
    rcases hr with ⟨rfl, hn⟩ | ⟨leaf, rfl, hleaf, hn⟩
    · exact Runs.pure _ ⟨by rw [hn, verifyCalls_eq]; omega, fun h ↦ by cases h⟩
    · refine (runs_climb _ _ hP hleaf fun s hs ↦
        (chunks_mem_length H N (by decide) _ hpath s hs).le).bind fun _ c hc ↦ Runs.pure _ ?_
      have htotal : n + (c + 0) = verifyCalls := by
        rw [hn, hc.2, chunks_length H N (by decide) _ hpath]
        decide
      exact ⟨htotal.le, fun _ ↦ htotal⟩

end Calls

end leanXMSS.Spec
