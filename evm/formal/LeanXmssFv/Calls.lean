module

public import LeanXmssFv.Main
public import ToMathlib.Data.ByteArray
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode

/-!
# The verifier as its callers see it

- Calldata decodes exactly when it is the ABI encoding of a key, a message and a signature.
- A whole message call of the code ends with the answer of the frame.
- The runner of the interpreter meets the assumption that the call rules of EthLib take.
- The code passes the check of the state gas meter, so the result carries over to that meter.
- Its opcodes are monotone in gas, so a run with any gas that ends with no error answers too.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)
open leanXMSS

/-! ## Pieces of lists -/

/-- Two lists that start with pieces of the same length are equal exactly when the pieces are. -/
theorem append_eq_append_iff_of_length {a b c d : List UInt8} (h : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun e => List.append_inj e h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- Bytes of length `n` are the big-endian bytes of a number exactly when that is their number. -/
theorem eq_be_iff {l : List UInt8} {n v : Nat} (hl : l.length = n) (hv : v < 256 ^ n) :
    l = Spec.be n v ↔ Spec.toNat l = v := by
  constructor
  · rintro rfl
    rw [toNat_be, Nat.mod_eq_of_lt hv]
  · rintro rfl
    rw [specToNat_eq_ofBE, ← toList_toBE_eq_be]
    exact (EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length hl).symm

/-- Bytes of length `n` are `n` zeros exactly when they are all zero. -/
theorem eq_replicate_iff_zeros {l : List UInt8} {n : Nat} (hl : l.length = n) :
    l = List.replicate n 0 ↔ zeros l = true := by
  rw [List.eq_replicate_iff, zeros, List.all_eq_true]
  simp [hl]

/-- The 2,596 bytes of calldata of that size, cut where the ABI encoding cuts them. -/
theorem toList_of_size {data : ByteArray} (hs : data.size = 2596) :
    data.toList = bufferRead data 0 4 ++ (bufferRead data 4 32 ++ (bufferRead data 36 32 ++
      (bufferRead data 68 32 ++ (bufferRead data 100 32 ++ (bufferRead data 132 40 ++
        (bufferRead data 172 24 ++ (bufferRead data 196 32 ++ (bufferRead data 228 40 ++
          (bufferRead data 268 24 ++ (bufferRead data 292 32 ++ (bufferRead data 324 2264 ++
            bufferRead data 2588 8))))))))))) := by
  rw [ByteArray.toList_eq_toList_data, ← bufferRead_zero_size, hs,
    bufferRead_add data 0 4 2592, bufferRead_add data 4 32 2560, bufferRead_add data 36 32 2528,
    bufferRead_add data 68 32 2496, bufferRead_add data 100 32 2464,
    bufferRead_add data 132 40 2424, bufferRead_add data 172 24 2400,
    bufferRead_add data 196 32 2368, bufferRead_add data 228 40 2328,
    bufferRead_add data 268 24 2304, bufferRead_add data 292 32 2272,
    bufferRead_add data 324 2264 8]

/-- The ABI encoding of a 40-byte key, a 40-byte message and a 2,264-byte signature, cut. -/
theorem abiEncode_eq {pk message sig : List UInt8} (hpk : pk.length = 40)
    (hm : message.length = 40) (hsig : sig.length = 2264) :
    abiEncode pk message sig = Spec.be 4 SELECTOR ++ (abiWord 0x60 ++ (abiWord 0xc0 ++
      (abiWord 0x120 ++ (abiWord 40 ++ (pk ++ (List.replicate 24 0 ++ (abiWord 40 ++
        (message ++ (List.replicate 24 0 ++ (abiWord 2264 ++ (sig ++
          List.replicate 8 0))))))))))) := by
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  simp only [abiEncode, abiBytes, List.length_append, List.length_replicate, hw, hpk, hm, hsig,
    List.append_assoc]

/-- The length of the ABI encoding of such arguments: 2,596 bytes. -/
theorem length_abiEncode {pk message sig : List UInt8} (hpk : pk.length = 40)
    (hm : message.length = 40) (hsig : sig.length = 2264) :
    (abiEncode pk message sig).length = 2596 := by
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  simp only [abiEncode_eq hpk hm hsig, List.length_append, hw, length_be, hpk, hm, hsig,
    List.length_replicate]

/-- **The decoder is the inverse of the ABI encoder.**

Calldata decodes to some arguments exactly when it is their ABI encoding, with a 40-byte key, a
40-byte message and a 2,264-byte signature.

So the decoder lets honest calls through, and nothing else. -/
theorem decode_eq_some {data : ByteArray} {c : Call} :
    decode data = some c ↔ c.pk.length = 40 ∧ c.message.length = 40 ∧ c.sig.length = 2264 ∧
      data.toList = abiEncode c.pk c.message c.sig := by
  obtain ⟨pk, message, sig⟩ := c
  have hw : ∀ x, (abiWord x).length = 32 := fun x => length_be _ _
  -- The pieces of calldata of 2,596 bytes are those of an encoding exactly when the checks pass.
  have pieces : ∀ {pk message sig : List UInt8}, pk.length = 40 → message.length = 40 →
      sig.length = 2264 → data.size = 2596 →
      (data.toList = abiEncode pk message sig ↔
        (Spec.toNat (bufferRead data 0 4) = SELECTOR ∧
          Spec.toNat (word data 0x04) = 0x60 ∧ Spec.toNat (word data 0x24) = 0xc0 ∧
          Spec.toNat (word data 0x44) = 0x120 ∧ Spec.toNat (word data 0x64) = 40 ∧
          Spec.toNat (word data 0xc4) = 40 ∧ Spec.toNat (word data 0x124) = 2264 ∧
          zeros (bufferRead data 0xac 24) = true ∧ zeros (bufferRead data 0x10c 24) = true ∧
          zeros (bufferRead data 0xa1c 8) = true) ∧
        bufferRead data 0x84 40 = pk ∧ bufferRead data 0xe4 40 = message ∧
          bufferRead data 0x144 2264 = sig) := by
    intro pk message sig hpk hm hsig hs
    rw [toList_of_size hs, abiEncode_eq hpk hm hsig]
    simp (disch := simp only [bufferRead_length, length_be, hw, hpk, hm, hsig,
      List.length_replicate]) only [append_eq_append_iff_of_length]
    simp only [abiWord]
    rw [eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_be_iff (bufferRead_length _ _ _) (by decide),
      eq_replicate_iff_zeros (bufferRead_length _ _ _),
      eq_replicate_iff_zeros (bufferRead_length _ _ _),
      eq_replicate_iff_zeros (bufferRead_length _ _ _)]
    simp only [word]
    tauto
  constructor
  · intro h
    have hc := h
    unfold decode at hc
    split at hc
    · next hcond =>
      obtain ⟨rfl, rfl, rfl⟩ := Call.mk.inj (Option.some.inj hc).symm
      obtain ⟨hs, rest⟩ := hcond
      refine ⟨bufferRead_length _ _ _, bufferRead_length _ _ _, bufferRead_length _ _ _, ?_⟩
      exact (pieces (bufferRead_length _ _ _) (bufferRead_length _ _ _) (bufferRead_length _ _ _)
        hs).mpr ⟨rest, rfl, rfl, rfl⟩
    · cases hc
  · rintro ⟨hpk, hm, hsig, h⟩
    have hs : data.size = 2596 := by
      rw [← length_abiEncode hpk hm hsig, ← h, ByteArray.toList_eq_toList_data,
        Array.length_toList]
      rfl
    obtain ⟨hcond, rfl, rfl, rfl⟩ := (pieces hpk hm hsig hs).mp h
    unfold decode
    rw [ite_eq_left ⟨hs, hcond⟩]

/-! ## Message calls -/

/-- **A message call of the code ends with its answer.**

A message to the code, with no value, no precompile and enough gas, ends with a stopped frame.

That frame answers what the scheme accepts, keeps the start state and the substate, and uses at most
the bound of gas.

The message call ends with that frame, rolled back on a revert. -/
theorem processMessage_answers {fork : Fork} (hfork : .shapella ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hcode : message.code = CODE)
    (hdata : message.calldata.size < 2 ^ 64) (hgas : GAS_BOUND ≤ message.gas)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress fork message = none) :
    ∃ stopped, (Answer (startState fork message state) (answer message) stopped ∧
        stopped.state = startState fork message state ∧ stopped.substate = substate ∧
        message.gas - GAS_BOUND ≤ stopped.gas) ∧
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) :=
  processMessage_of_spec (answers hfork hdata hgas) noValue noPrecompile (at_startFrame hcode _ _)

/-- What a stopped frame of the code holds, for a message from a state and a substate. -/
abbrev Stops {fork : Fork} (message : Message fork) (state : TransactionState)
    (substate : Substate) (evm : Evm fork Nat) : Prop :=
  Answer (startState fork message state) (answer message) evm ∧
    evm.state = startState fork message state ∧ evm.substate = substate ∧
    message.gas - GAS_BOUND ≤ evm.gas

/-- The messages that the result covers: calldata below `2 ^ 64` bytes and enough gas. -/
abbrev Covers {fork : Fork} (message : Message fork) (_ : TransactionState) (_ : Substate) :
    Prop :=
  message.calldata.size < 2 ^ 64 ∧ GAS_BOUND ≤ message.gas

/-- **The callee assumption of the code.**

The runner of the interpreter meets the assumption that a call of the code ends with a stopped
frame of the answer, for each bound on the gas of messages.

The call rules of EthLib, such as STATICCALL to a callee that returns a word, take it. -/
theorem meets_answers {fork : Fork} (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (RunsAs CODE Covers Stops) (processRunner fork bound) :=
  meets_of_spec (G := Covers) (fun _ _ _ _ hg => answers hfork hg.1 hg.2) bound

/-! ## The state gas meter -/

/-- The code passes the check of the state gas meter of EIP-8037: it creates and calls nothing. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-- **The callee assumption under the state gas meter.**

The runner of the state gas meter meets the same assumption, seen under one counter.

So the result holds from Glamsterdam too, where calls run under that meter. -/
theorem meets_answers_meter {fork : Fork} (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (RunsAsMeter CODE Covers Stops) (processRunner (Meter := StateGasMeter) fork bound) :=
  meets_runsAsMeter (A := fun _ _ _ => True) (AH := fun _ _ _ => True) supportedCode_CODE
    (fun _ _ _ _ hg => SpecUnder.of_spec (answers hfork hg.1 hg.2))
    (fun _ _ _ stopped hq => by
      obtain ⟨⟨-, hres⟩, -⟩ := hq
      unfold Carried
      split at hres
      · exact Or.inl hres.1
      · exact Or.inr hres.1)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (meets_process fork) bound

/-! ## Any gas -/

/-- Every opcode of the code is monotone in gas: it reads no gas, and calls and creates nothing. -/
theorem gasMonoCode_CODE : GasMonoCode CODE = true := by
  decide +kernel

/-- **The main theorem over the steps monotone in gas.**

With any gas from the bound on, the frame reaches the same stop as in `answers`. -/
theorem specG_answers {fork : Fork} (hfork : .shapella ≤ fork) {message : Message fork}
    {gas : Nat} {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    (hdata : message.calldata.size < 2 ^ 64) (hgas : GAS_BOUND ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      Answer state (answer message) evm ∧ evm.state = state ∧ evm.substate = substate ∧
        gas - GAS_BOUND ≤ evm.gas :=
  Spec.toSpecG_at gasMonoCode_CODE (zero_boundary _) (answers hfork hdata hgas)

/-- **A run with any gas that ends with no error answers as `answers` says.**

The run has no gas hypothesis: one that ends with no error returns the word of `answer message`.

It keeps the start state and the substate.

The frame counts its gas as one number. -/
theorem answers_of_runFrame {fork : Fork}
    -- Every fork from Shanghai: the newest opcode of the code is PUSH0.
    (hfork : .shapella ≤ fork)
    {message : Message fork} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- No chain can pay for `2 ^ 64` bytes of calldata.
    (hdata : message.calldata.size < 2 ^ 64)
    {bound : Nat} {runChild : MessageRunner fork Nat bound} {evm stopped : Evm fork Nat}
    -- The frame `evm` starts the code at byte 0, with an empty stack and memory, and any gas.
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    -- The gas that the frame holds is at most `bound`.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The run of the frame stops in the frame `stopped`.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped)
    -- The stopped frame has no error.
    (hok : stopped.error = none) :
    -- The frame returns the answer, and keeps the state and the substate.
    Answer state (answer message) stopped ∧ stopped.state = state ∧
      stopped.substate = substate :=
  -- The postcondition of `answers` without its gas part does not read the gas.
  low_of_spec_gasMonoCode (B := GAS_BOUND)
    (Q := fun evm => Answer state (answer message) evm ∧ evm.state = state ∧
      evm.substate = substate)
    gasMonoCode_CODE (zero_boundary _)
    (fun _ hg => (answers hfork hdata hg).consequence (fun _ h => h) fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1⟩)
    start within hrun hok

end LeanXmssFv
