module

public import LeanXmssFv.Dispatch
public import LeanXmssFv.Chain

/-!
# The digest and the sum of its digits

- The code hashes `R`, `P`, the root, the frame, the message and the leaf index.
- It returns 0 unless the 80 digits of the digest sum to 160.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-! ## Words of the calldata -/

/-- The leaf index: the first 4 bytes of the signature, as the top 4 bytes of their word. -/
abbrev eWord (message : Message fork) : U256 :=
  bitwiseShr 224#256 (loadWord message.calldata 0x144 32)

/-- `P`: the first 20 bytes of the key, with the 12 bytes after them cleared. -/
abbrev pWord (message : Message fork) : U256 :=
  bitwiseShl 96#256 (bitwiseShr 96#256 (loadWord message.calldata 0x84 32))

/-- The word of the last 8 bytes of the message, then their padding. -/
abbrev m1Word (message : Message fork) : U256 := loadWord message.calldata 0x104 32

/-! ## The digest -/

/-- The word stored at 0x3c: its first 20 bytes are the frame, 0x00 and 18, then the context. -/
abbrev FRAMEW : U256 :=
  0x126c65616e584d53533a3136302d7631000000000000000000000000000000#256

/-- The 124 bytes of the digest: `R`, `P`, the root, the frame, `m0`, `m1` and the leaf index. -/
def preimage (R P root m0 me : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 20 ++ (memoryReadBytes (wordBytes P) 0 20 ++
    (memoryReadBytes (wordBytes root) 0 20 ++ (memoryReadBytes (wordBytes FRAMEW) 0 20 ++
      (wordBytes m0 ++ memoryReadBytes (wordBytes me) 0 12))))

/-- The digest of a call: the hash of its preimage. -/
abbrev digestWord (message : Message fork) : U256 :=
  keccak (preimage (loadWord message.calldata 0x148 32) (loadWord message.calldata 0x84 32)
    (loadWord message.calldata 0x98 32) (loadWord message.calldata 0xe4 32)
    (bitwiseOr (bitwiseShl 160#256 (eWord message)) (m1Word message)))

/-- The gas of the digest, from `verify`. -/
def DIGEST_GAS : Nat := 185

/-- From `verify`, the code hashes the digest. -/
theorem digest (hfork : .shapella ≤ fork) (hgas : DIGEST_GAS ≤ gas) :
    Hoare fork (Known CODE message Layout.verify [] 0 [] gas state substate returnData)
      (Known CODE message (Layout.verify + 0x5b) [digestWord message, eWord message,
        pWord message] 0xa0 [] (gas - DIGEST_GAS) state substate returnData) := by
  unfold DIGEST_GAS at hgas ⊢
  sp_layout
  iterate 41 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-! ## The digit sum -/

/-- The sum of the 80 digits of the digest, as the code computes it. -/
abbrev sumWord (d : U256) : U256 :=
  getByte 12#256 (mul 0x101010101010101010101010101010101010101#256
    (bitwiseAnd 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256
      (add (bitwiseShr 4#256
        (add (bitwiseAnd (bitwiseShr 96#256 d) 0x3333333333333333333333333333333333333333#256)
          (bitwiseAnd 0x3333333333333333333333333333333333333333#256
            (bitwiseShr 2#256 (bitwiseShr 96#256 d)))))
      (add (bitwiseAnd (bitwiseShr 96#256 d) 0x3333333333333333333333333333333333333333#256)
        (bitwiseAnd 0x3333333333333333333333333333333333333333#256
          (bitwiseShr 2#256 (bitwiseShr 96#256 d)))))))

/-- After the digest, the code compares the digit sum with 160. -/
theorem codeword (hfork : .shapella ≤ fork) {d e P : U256} (hgas : 77 ≤ gas) :
    Hoare fork (Known CODE message (Layout.verify + 0x5b) [d, e, P] 0xa0 [] gas state substate
        returnData)
      (Known CODE message Layout.sumJump [BitVec.ofNat 256 Layout.wots,
        equal 160#256 (sumWord d), d, e, P] 0xa0 [] (gas - 77) state substate returnData) := by
  sp_layout
  iterate 25 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- On digits of another sum, the code returns the word 0. -/
theorem sumFails (hfork : .shapella ≤ fork) {d e P : U256} {low : Nat}
    (hc : equal 160#256 (sumWord d) = 0) (hgas : low + 22 ≤ gas) :
    Spec fork (Known CODE message Layout.sumJump [BitVec.ofNat 256 Layout.wots,
        equal 160#256 (sumWord d), d, e, P] 0xa0 [] gas state substate returnData)
      (Answers state substate (some 0) low) := by
  sp_layout
  iterate 2 sp_stepK
  exact returnBoolAt hfork (k := 0) (by decide) (by decide) (by simp) (by omega)

/-! ## The setup of the chains -/

/-- On digits that sum to 160, the code writes words 0 and 1 of the buffers and the key input. -/
theorem setup (hfork : .shapella ≤ fork) {d e P : U256} (hc : equal 160#256 (sumWord d) ≠ 0)
    (hgas : 149 ≤ gas) :
    Hoare fork (Known CODE message Layout.sumJump [BitVec.ofNat 256 Layout.wots,
        equal 160#256 (sumWord d), d, e, P] 0xa0 [] gas state substate returnData)
      (Known CODE message Layout.pass [0, 0, d, e, P] 0x140
        [(0xf0, wordBytes (bitwiseOr 65536#256 (chainW0 P e))), (0x110, wordBytes (eLo e)),
          (0xc0, wordBytes (eLo e)), (0xa0, wordBytes (chainW0 P e)),
          (0x70, wordBytes (posWord 1 e)), (0x50, wordBytes (chainW0 P e)),
          (0x20, wordBytes (posWord 2 e)), (0, wordBytes (chainW0 P e))]
        (gas - 149) state substate returnData) := by
  sp_layout
  iterate 11 sp_stepK
  iterate 11 sp_stepK
  iterate 11 sp_stepK
  iterate 11 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanXmssFv
