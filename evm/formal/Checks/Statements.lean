module

public import LeanXmssFv

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of its statement is not the one written here.
-/

/-! ## The theorems -/

/--
info: @LeanXmssFv.answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state :
        EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
      message.calldata.size < 2 ^ 64 →
        LeanXmssFv.GAS_BOUND ≤ gas →
          EthLib.Execution.Evm.Logic.Spec fork
            (EthLib.Execution.Evm.Logic.At LeanXmssFv.CODE message 0 [] ByteArray.empty gas state
                substate returnData)
            fun evm =>
            EthLib.Execution.Blocks.SystemContract.Answer state (LeanXmssFv.answer message) evm ∧
              evm.state = state ∧ evm.substate = substate ∧ gas - LeanXmssFv.GAS_BOUND ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.answers

/--
info: LeanXmssFv.keccak256_eq : ∀ (data : List UInt8),
  (EthLib.Cryptography.Hash.Keccak.keccak256 { data := data.toArray }).toList =
    leanXMSS.Keccak.digestBytes (leanXMSS.Keccak.keccak256 data)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.keccak256_eq

/--
info: @LeanXmssFv.decode_eq_some : ∀ {data : ByteArray} {c : LeanXmssFv.Call},
  LeanXmssFv.decode data = some c ↔
    c.pk.length = 40 ∧
      c.message.length = 40 ∧ c.sig.length = 2264 ∧ data.toList = LeanXmssFv.abiEncode c.pk
          c.message c.sig
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.decode_eq_some

/--
info: @LeanXmssFv.processMessage_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state :
        EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = LeanXmssFv.CODE →
        message.calldata.size < 2 ^ 64 →
          LeanXmssFv.GAS_BOUND ≤ message.gas →
            ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
              EthLib.Execution.Evm.precompileAddress fork message = none →
                ∃ stopped,
                  (EthLib.Execution.Blocks.SystemContract.Answer (EthLib.Execution.Evm.startState
                      fork message state)
                        (LeanXmssFv.answer message) stopped ∧
                      stopped.state = EthLib.Execution.Evm.startState fork message state ∧
                        stopped.substate = substate ∧ message.gas - LeanXmssFv.GAS_BOUND ≤
                            stopped.gas) ∧
                    Except.map Subtype.val
                        (EthLib.Execution.Evm.processMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯) =
                      Except.ok (EthLib.Execution.Evm.rollbackOnError state stopped)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.processMessage_answers

/--
info: @LeanXmssFv.meets_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAs LeanXmssFv.CODE LeanXmssFv.Covers LeanXmssFv.Stops)
        (EthLib.Execution.Evm.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.meets_answers

/--
info: LeanXmssFv.supportedCode_CODE : EthLib.Execution.Evm.Logic.SupportedCode LeanXmssFv.CODE =
    true
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.supportedCode_CODE

/--
info: @LeanXmssFv.meets_answers_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAsMeter LeanXmssFv.CODE LeanXmssFv.Covers LeanXmssFv.Stops)
        (EthLib.Execution.Evm.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.meets_answers_meter

/--
info: LeanXmssFv.gasMonoCode_CODE : EthLib.Execution.Evm.Logic.GasMonoCode LeanXmssFv.CODE = true
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.gasMonoCode_CODE

/--
info: @LeanXmssFv.specG_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state :
        EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
      message.calldata.size < 2 ^ 64 →
        LeanXmssFv.GAS_BOUND ≤ gas →
          EthLib.Execution.Evm.Logic.SpecG fork
            (EthLib.Execution.Evm.Logic.At LeanXmssFv.CODE message 0 [] ByteArray.empty gas state
                substate returnData)
            fun evm =>
            EthLib.Execution.Blocks.SystemContract.Answer state (LeanXmssFv.answer message) evm ∧
              evm.state = state ∧ evm.substate = substate ∧ gas - LeanXmssFv.GAS_BOUND ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.specG_answers

/--
info: @LeanXmssFv.answers_of_runFrame : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state :
        EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
      message.calldata.size < 2 ^ 64 →
        ∀ {bound : ℕ} {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound}
          {evm stopped : EthLib.Execution.Evm.Evm fork ℕ},
          EthLib.Execution.Evm.Logic.At LeanXmssFv.CODE message 0 [] ByteArray.empty gas state
              substate returnData evm →
            ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm
                  within =
                  Except.ok stopped →
                stopped.error = none →
                  EthLib.Execution.Blocks.SystemContract.Answer state (LeanXmssFv.answer message)
                      stopped ∧
                    stopped.state = state ∧ stopped.substate = substate
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.answers_of_runFrame

/--
info: @LeanXmssFv.initcode_returns_code : ∀ {fork : EthLib.Base.Fork} {message :
    EthLib.Execution.Evm.Message fork} {gas : ℕ}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
      {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value = 0 →
      LeanXmssFv.INITCODE_GAS ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At LeanXmssFv.INITCODE message 0 [] ByteArray.empty gas state
              substate returnData)
          (EthLib.Execution.Evm.Logic.Halted false LeanXmssFv.CODE (gas - LeanXmssFv.INITCODE_GAS)
              state substate)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.initcode_returns_code

/--
info: @LeanXmssFv.initcode_reverts_of_value : ∀ {fork : EthLib.Base.Fork} {message :
    EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate :
      EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value ≠ 0 →
      20 ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At LeanXmssFv.INITCODE message 0 [] ByteArray.empty gas state
              substate returnData)
          (EthLib.Execution.Evm.Logic.Halted true ByteArray.empty (gas - 20) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @LeanXmssFv.initcode_reverts_of_value

/-! ## The definitions of the statements -/

/--
info: @[expose] def LeanXmssFv.answer : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → Option EthLib.Base.U256 :=
fun {fork} message =>
  match LeanXmssFv.decode message.calldata with
  | none => none
  | some call => if message.value = 0 then some (if LeanXmssFv.accepts call = true then 1 else 0)
      else none
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.answer

/--
info: @[expose] def LeanXmssFv.decode : ByteArray → Option LeanXmssFv.Call :=
fun data =>
  if
      data.size = 2596 ∧
        leanXMSS.Spec.toNat (EthLib.Execution.Evm.bufferRead data 0 4) = LeanXmssFv.SELECTOR ∧
          leanXMSS.Spec.toNat (LeanXmssFv.word data 4) = 96 ∧
            leanXMSS.Spec.toNat (LeanXmssFv.word data 36) = 192 ∧
              leanXMSS.Spec.toNat (LeanXmssFv.word data 68) = 288 ∧
                leanXMSS.Spec.toNat (LeanXmssFv.word data 100) = 40 ∧
                  leanXMSS.Spec.toNat (LeanXmssFv.word data 196) = 40 ∧
                    leanXMSS.Spec.toNat (LeanXmssFv.word data 292) = 2264 ∧
                      LeanXmssFv.zeros (EthLib.Execution.Evm.bufferRead data 172 24) = true ∧
                        LeanXmssFv.zeros (EthLib.Execution.Evm.bufferRead data 268 24) = true ∧
                          LeanXmssFv.zeros (EthLib.Execution.Evm.bufferRead data 2588 8) = true then
    some
      { pk := EthLib.Execution.Evm.bufferRead data 132 40, message :=
          EthLib.Execution.Evm.bufferRead data 228 40,
        sig := EthLib.Execution.Evm.bufferRead data 324 2264 }
  else none
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.decode

/--
info: @[expose] def LeanXmssFv.abiEncode : List UInt8 → List UInt8 → List UInt8 → List UInt8 :=
fun pk message sig =>
  have pkAt := 3 * 32;
  have messageAt := pkAt + (LeanXmssFv.abiBytes pk).length;
  have sigAt := messageAt + (LeanXmssFv.abiBytes message).length;
  leanXMSS.Spec.be 4 LeanXmssFv.SELECTOR ++ LeanXmssFv.abiWord pkAt ++ LeanXmssFv.abiWord messageAt
      ++
          LeanXmssFv.abiWord sigAt ++
        LeanXmssFv.abiBytes pk ++
      LeanXmssFv.abiBytes message ++
    LeanXmssFv.abiBytes sig
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.abiEncode

/--
info: @[expose] def LeanXmssFv.abiBytes : List UInt8 → List UInt8 :=
fun b => LeanXmssFv.abiWord b.length ++ b ++ List.replicate ((32 - b.length % 32) % 32) 0
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.abiBytes

/--
info: @[expose] def LeanXmssFv.abiWord : ℕ → List UInt8 :=
fun x => leanXMSS.Spec.be 32 x
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.abiWord

/--
info: @[expose] def LeanXmssFv.accepts : LeanXmssFv.Call → Bool :=
fun call => leanXMSS.Spec.run (leanXMSS.Spec.verify call.pk call.message call.sig)
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.accepts

/--
info: @[expose] def LeanXmssFv.SELECTOR : ℕ :=
3733934241
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.SELECTOR

/--
info: @[expose] def LeanXmssFv.GAS_BOUND : ℕ :=
LeanXmssFv.DISPATCH_GAS + LeanXmssFv.BODY_GAS
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.GAS_BOUND

-- The bound, written out.
example : LeanXmssFv.GAS_BOUND = 19847 := by decide

/--
info: @[expose] def LeanXmssFv.CODE_SIZE : ℕ :=
780
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.CODE_SIZE

/--
info: @[expose] def LeanXmssFv.INITCODE_SIZE : ℕ :=
798
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.INITCODE_SIZE

/--
info: @[reducible, expose] def LeanXmssFv.Stops : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate →
        EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} message state substate evm =>
  EthLib.Execution.Blocks.SystemContract.Answer (EthLib.Execution.Evm.startState fork message state)
      (LeanXmssFv.answer message) evm ∧
    evm.state = EthLib.Execution.Evm.startState fork message state ∧
      evm.substate = substate ∧ message.gas - LeanXmssFv.GAS_BOUND ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.Stops

/--
info: @[reducible, expose] def LeanXmssFv.Covers : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState →
      EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 => message.calldata.size < 2 ^ 64 ∧ LeanXmssFv.GAS_BOUND ≤ message.gas
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.Covers

/-! ## The scheme over Keccak-f[1600] -/

/--
info: @[expose] def leanXMSS.Spec.keccakF : QueryImpl leanXMSS.Model.RandomPermutationOracles Id :=
fun x =>
  match x with
  | Sum.inl n => 0
  | Sum.inr (leanXMSS.Model.PermutationQuery.forward x) => leanXMSS.Keccak.keccakF1600 x
  | Sum.inr (leanXMSS.Model.PermutationQuery.inverse y) => y
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keccakF

/--
info: @[expose] def leanXMSS.Spec.run : {α : Type} → leanXMSS.Spec.Perm α → α :=
fun {α} x => (simulateQ leanXMSS.Spec.keccakF x).run
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.run

/-! ## The code and its gas -/

/--
info: @[expose] def LeanXmssFv.INITCODE_GAS : ℕ :=
182
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.INITCODE_GAS

/--
info: @[expose] def LeanXmssFv.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat LeanXmssFv.CODE_NUMBER LeanXmssFv.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.CODE

/--
info: @[expose] def LeanXmssFv.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat LeanXmssFv.INITCODE_NUMBER LeanXmssFv.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print LeanXmssFv.INITCODE
