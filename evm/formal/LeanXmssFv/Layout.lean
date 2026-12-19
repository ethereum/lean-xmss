module

/-!
# Where the code is

- The positions in the code of the labels and macros of `evm/asm/main.eas` and `evm/asm/ctor.eas`.
- `evm/formal/tools/generate-code.py` writes this file from the bytecode and the label order.
- The proofs name positions by these constants, so a change of the code moves them here.
-/

@[expose] public section

namespace LeanXmssFv.Layout

/-- The jump destinations of the runtime code, in order: one for each label. -/
def DESTS : List Nat :=
  [0x5e, 0x11d, 0x159, 0x191, 0x19e, 0x1aa, 0x1de, 0x1eb, 0x1f7, 0x22b, 0x238, 0x244, 0x278, 0x285,
    0x291, 0x2be]

/-! ## The labels of the runtime code -/

/-- `verify`: the body, once the calldata passes the checks. -/
def verify : Nat := 0x5e

/-- `wots`: the setup of the chains, once the digits sum to 160. -/
def wots : Nat := 0x11d

/-- `pass`: the start of a pass of four chains. -/
def pass : Nat := 0x159

/-- `level`: the start of a level of the Merkle path. -/
def level : Nat := 0x2be

/-- `from1` in chain `j` of a pass: the hash from position 1. -/
def from1 : Nat → Nat
  | 0 => 0x191
  | 1 => 0x1de
  | 2 => 0x22b
  | 3 => 0x278
  | _ => 0

/-- `from2` in chain `j` of a pass: the hash from position 2. -/
def from2 : Nat → Nat
  | 0 => 0x19e
  | 1 => 0x1eb
  | 2 => 0x238
  | 3 => 0x285
  | _ => 0

/-- `end` in chain `j` of a pass: the store of the end of the chain. -/
def «end» : Nat → Nat
  | 0 => 0x1aa
  | 1 => 0x1f7
  | 2 => 0x244
  | 3 => 0x291
  | _ => 0

/-! ## Other positions of the runtime code -/

/-- The JUMPI of the checks of the calldata, to `verify`. -/
def checkJump : Nat := 0x5a

/-- The JUMPI of the digit sum, to `wots`. -/
def sumJump : Nat := 0x115

/-- The JUMPI back to `pass`. -/
def passJump : Nat := 0x2aa

/-- The JUMPI back to `level`. -/
def levelJump : Nat := 0x2fb

/-- Check `i` of a calldata word against its value, and for `i = 6` the next check. -/
def neCheck : Nat → Nat
  | 0 => 0x13
  | 1 => 0x1a
  | 2 => 0x21
  | 3 => 0x29
  | 4 => 0x30
  | 5 => 0x37
  | 6 => 0x40
  | _ => 0

/-- Check `i` of zero padding, and for `i = 3` the byte after the checks. -/
def zeroCheck : Nat → Nat
  | 0 => 0x40
  | 1 => 0x47
  | 2 => 0x4f
  | 3 => 0x57
  | _ => 0

/-- The two returns of a word: 0 on a digit sum other than 160, then the verdict. -/
def returnBool : Nat → Nat
  | 0 => 0x117
  | 1 => 0x306
  | _ => 0

/-- The first byte of chain `j` of a pass, and for `j = 4` the byte after them. -/
def chainStart : Nat → Nat
  | 0 => 0x167
  | 1 => 0x1b4
  | 2 => 0x201
  | 3 => 0x24e
  | 4 => 0x29b
  | _ => 0

/-- The first byte of the hash from position `k` in chain `j` of a pass. -/
def stepStart : Nat → Nat → Nat
  | 0, 0 => 0x185
  | 0, 1 => 0x1d2
  | 0, 2 => 0x21f
  | 0, 3 => 0x26c
  | 1, 0 => 0x192
  | 1, 1 => 0x1df
  | 1, 2 => 0x22c
  | 1, 3 => 0x279
  | 2, 0 => 0x19f
  | 2, 1 => 0x1ec
  | 2, 2 => 0x239
  | 2, 3 => 0x286
  | _, _ => 0

/-! ## The constructor -/

/-- `do_revert` of the constructor: a call with value reverts there. -/
def ctorRevert : Nat := 0xe

/-- `code` of the constructor: the runtime code starts there, in the initcode. -/
def ctorCode : Nat := 0x12

end LeanXmssFv.Layout
