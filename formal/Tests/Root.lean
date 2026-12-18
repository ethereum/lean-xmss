module

public import Scheme.Spec

@[expose] public section

namespace Tests.Spec

open leanXMSS leanXMSS.Spec leanXMSS.Model

/-- The verifier's steps without the length and sum checks: the digits' sum and the root reached. -/
def rootOfAnySum (pk m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.take N
  let e := toNat (sig.take 4)
  let x ← digits P (pk.drop N) e m ((sig.drop 4).take N)
  let values := chunks ((sig.drop (4 + N)).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
  pure (x.sum, top)

end Tests.Spec
