module

public import LeanXmssFv.Body

/-!
# The deployed code answers exactly what leanXMSS accepts

- A call that decodes and carries no value returns the word 1 or 0, as the scheme accepts or not.
- Any other call reverts with no output.
- Either way, it keeps the state and the substate, and uses at most a proved bound of gas.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- Gas that suffices for every call of the code to reach its answer: 19,847.

It counts only the gas that the code of the verifier uses, as two parts:

- the dispatcher, from the first byte of the code to the body;
- the body: the digest, the digit sum, the 80 chains, the one-time key, the path and the answer.

Each part is the sum of the gas of proved segments.

- Digits that do not sum to 160 return 0 before the chains.
- The chains of digits that sum to 160 cost at most 11,080 gas: forty digits 1 and forty 3.
- The other segments cost the same gas on every path that reaches them. -/
def GAS_BOUND : Nat := DISPATCH_GAS + BODY_GAS

/-- The bound for every call, written out. -/
example : GAS_BOUND = 19847 := by decide

/-- The bound, split: 184 for the dispatcher and 19,663 for the body. -/
example : DISPATCH_GAS = 184 ∧ BODY_GAS = 19663 := by decide

/-- What a call returns: whether the scheme accepts, for calldata that decodes and no value.

Nothing is a revert with no output. -/
def answer {fork : Fork} (message : Message fork) : Option U256 :=
  match decode message.calldata with
  | none => none
  | some call => if message.value = 0 then some (if accepts call then 1 else 0) else none

variable {fork : Fork} {message : Message fork}

/-- The arguments that `decode` gives are those that the code reads. -/
theorem eq_args_of_decode {c : Call} (h : decode message.calldata = some c) : c = args message := by
  unfold decode at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- Calldata that decodes has zero padding after the message. -/
theorem zeros_of_decode {c : Call} (h : decode message.calldata = some c) :
    zeros (bufferRead message.calldata 0x10c 24) = true := by
  unfold decode at h
  split at h
  · next hc => exact hc.2.2.2.2.2.2.2.2.2.1
  · cases h

/-- **The deployed code answers what the scheme accepts.**

From Shanghai on, with calldata below `2 ^ 64` bytes and enough gas, the call returns that answer.

It keeps the state and the substate, and uses at most the bound of gas.

The gas is EthLib's one counter, not the state gas meter of EIP-8037.

At Glamsterdam, EthLib does not hold all the rules yet, so the statement uses the rules it has. -/
theorem answers {fork : Fork}
    -- Every fork from Shanghai: the newest opcode of the code is PUSH0.
    --
    -- From Glamsterdam, the result is about EthLib's one gas counter.
    (hfork : .shapella ≤ fork)
    -- The caller, the value, the calldata and the static flag are all left free here.
    {message : Message fork} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- No chain can pay for `2 ^ 64` bytes of calldata.
    --
    -- The code compares the size of the calldata as a word, so the bound rules out wrapping.
    (hdata : message.calldata.size < 2 ^ 64)
    -- Enough gas for the longest path through the code.
    (hgas : GAS_BOUND ≤ gas) :
    -- From the first byte of the code, the frame runs to a stop, and:
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- it returns the answer, or reverts with no output;
      Answer state (answer message) evm ∧
      -- it leaves the state as it found it;
      evm.state = state ∧
      -- it keeps the substate, so it writes no log, takes no access and claims no refund;
      evm.substate = substate ∧
      -- and it uses at most the bound of gas.
      gas - GAS_BOUND ≤ evm.gas := by
  have hg : DISPATCH_GAS + BODY_GAS ≤ gas := hgas
  have hb : BODY_GAS = 19663 := by decide
  -- The empty memory of the first frame is known memory of size 0.
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  -- Phase: the dispatcher checks the value and the calldata, then goes on to the body.
  refine dispatch hfork hdata (ans := answer message) (low := gas - GAS_BOUND) (fun h => ?_)
    (by rw [show GAS_BOUND = DISPATCH_GAS + BODY_GAS from rfl, show REVERT_GAS = 4 from rfl]; omega)
    fun hv hdec => ?_
  · -- A call that does not decode, or that carries value, answers nothing.
    unfold answer
    cases hd : decode message.calldata with
    | none => rfl
    | some c =>
      have hc := eq_args_of_decode hd
      subst hc
      exact ite_eq_right fun hv => h ⟨hv, hd⟩
  · -- A call that decodes and carries no value answers whether the scheme accepts.
    have hans : answer message = some (if sumWord (callDigest message) = 160#256 then
        rootWord message.calldata (nodeW message.calldata (treeW0 message) (eWord message).toNat
          (leafWord message) 32) else 0) := by
      unfold answer
      rw [hdec]
      dsimp only
      rw [ite_eq_left hv, accepts_args (toNat_m1Word_mod (zeros_of_decode hdec))]
    rw [hans]
    -- Phase: the body returns the verdict of the scheme.
    exact body hfork (by rw [show GAS_BOUND = DISPATCH_GAS + BODY_GAS from rfl]; omega)

/-- A warm call needs this bound, and 100 for the warm `STATICCALL`. -/
example : GAS_BOUND + 100 = 19947 := by decide

/-- 20,262 gas before a warm call: the least gas whose call forwards the bound.

The call asks for all gas, sends no value and grows no memory. -/
example : (messageCallGas .pectra 0 (2 ^ 256 - 1) 20262 0 100).subCall = GAS_BOUND ∧
    (messageCallGas .pectra 0 (2 ^ 256 - 1) 20261 0 100).subCall < GAS_BOUND := by decide

/-- 22,762 gas before a cold call at Pectra: the same, with 2,600 for the cold access. -/
example : (messageCallGas .pectra 0 (2 ^ 256 - 1) 22762 0 2600).subCall = GAS_BOUND ∧
    (messageCallGas .pectra 0 (2 ^ 256 - 1) 22761 0 2600).subCall < GAS_BOUND := by decide

end LeanXmssFv
