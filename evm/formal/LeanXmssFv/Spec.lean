module

public import EthLib.Execution.Evm.Machine.Memory
public import Scheme.Run

/-!
# What a call of the verifier must answer

- The calldata is the Solidity ABI encoding of `verify(bytes pk, bytes message, bytes sig)`.
- The code takes only the canonical encoding of a 40-byte key, a 40-byte message and a 2,264-byte
  signature, and reverts on any other calldata.
- A call that decodes and carries no value returns whether the scheme accepts.
- The scheme is leanXMSS (`formal/Scheme/Spec.lean`).
- It runs over Keccak-f[1600] (`formal/Scheme/Run.lean`).
-/

@[expose] public section

namespace LeanXmssFv

open leanXMSS
open EthLib.Execution.Evm (bufferRead)

/-! ## The ABI encoding -/

/-- The selector of `verify(bytes,bytes,bytes)`: the first 4 bytes of its Keccak-256. -/
def SELECTOR : Nat := 0xde8f50a1

/-- A number as one 32-byte ABI word, big-endian. -/
def abiWord (x : Nat) : List UInt8 :=
  Spec.be 32 x

/-- The ABI encoding of a `bytes` value: its length as a word, then its bytes, padded with zeros
to a multiple of 32 bytes. -/
def abiBytes (b : List UInt8) : List UInt8 :=
  abiWord b.length ++ b ++ List.replicate ((32 - b.length % 32) % 32) 0

/-- The calldata of `verify(pk, message, sig)`, as the Solidity ABI encodes it.

- The selector, then the head: one offset word per argument, counted from the end of the selector.
- Then the tail: the encoding of each argument, in order. -/
def abiEncode (pk message sig : List UInt8) : List UInt8 :=
  -- The head holds three words, so the first argument starts 96 bytes after the selector.
  let pkAt := 3 * 32
  let messageAt := pkAt + (abiBytes pk).length
  let sigAt := messageAt + (abiBytes message).length
  Spec.be 4 SELECTOR ++ abiWord pkAt ++ abiWord messageAt ++ abiWord sigAt ++
    abiBytes pk ++ abiBytes message ++ abiBytes sig

/-! ## The calldata -/

/-- The 32 bytes of the calldata from byte `start`, as CALLDATALOAD reads them. -/
def word (data : ByteArray) (start : Nat) : List UInt8 :=
  -- Bytes past the end of the calldata read as zero.
  bufferRead data start 32

/-- Whether bytes are all zero. -/
def zeros (bytes : List UInt8) : Bool :=
  bytes.all (· == 0)

/-- The arguments of a call. -/
structure Call where
  /-- The public key `P ‖ root`. -/
  pk : List UInt8
  /-- The message. -/
  message : List UInt8
  /-- The signature, which starts with the leaf index. -/
  sig : List UInt8

/-- The arguments of the calldata, or nothing when the code reverts on it.

The checks are those of the code; `decode_eq_some` proves that they accept exactly the ABI
encodings of a 40-byte key, a 40-byte message and a 2,264-byte signature. -/
def decode (data : ByteArray) : Option Call :=
  -- The check of the value is apart, in the answer of a call.
  --
  -- The canonical encoding: the selector, the three offsets and the three lengths, the size,
  -- and zero padding after each argument.
  if data.size = 2596 ∧ Spec.toNat (bufferRead data 0 4) = SELECTOR ∧
      Spec.toNat (word data 0x04) = 0x60 ∧ Spec.toNat (word data 0x24) = 0xc0 ∧
      Spec.toNat (word data 0x44) = 0x120 ∧ Spec.toNat (word data 0x64) = 40 ∧
      Spec.toNat (word data 0xc4) = 40 ∧ Spec.toNat (word data 0x124) = 2264 ∧
      zeros (bufferRead data 0xac 24) ∧ zeros (bufferRead data 0x10c 24) ∧
      zeros (bufferRead data 0xa1c 8) then
    some ⟨bufferRead data 0x84 40, bufferRead data 0xe4 40, bufferRead data 0x144 2264⟩
  else none

/-! ## The answer -/

/-- Whether leanXMSS accepts the signature of the call. -/
def accepts (call : Call) : Bool :=
  Spec.run (Spec.verify call.pk call.message call.sig)

end LeanXmssFv
