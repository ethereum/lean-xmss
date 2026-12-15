module

public import Proof.Monitor.Capped
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# What a WOTS forgery exposes

Pure facts about target-sum WOTS chains over an arbitrary step function. Equal chain endpoints
come from equal starts or a collision at one step (`eq_or_hasStepCollision`), and
`eq_or_hasLeafCollision` is the same split for leaf hashes. The events at one chain:
`IsBackwardWitnessAt` (a forged value earlier in the chain that walks to the signed value),
`IsSuffixCollisionAt` (a collision on the walk past the signed digit) and `IsFreshChainValueAt`
(the honest value at the forged digit).
-/

namespace leanXMSS.Security.Wots

@[simp]
theorem walk_zero {α : Type} (step : Nat → α → α) (position : Nat) (value : α) :
    walk step position 0 value = value := rfl

theorem walk_add {α : Type} (step : Nat → α → α) (position first second : Nat)
    (value : α) :
    walk step position (first + second) value =
      walk step (position + first) second (walk step position first value) := by
  induction second with
  | zero => simp
  | succ second ih =>
      simp only [walk]
      exact congrArg₂ step (Nat.add_assoc position first second).symm ih

def HasStepCollision {α : Type} (step : Nat → α → α) (position steps : Nat)
    (left right : α) : Prop :=
  ∃ offset, offset < steps ∧
    walk step position offset left ≠ walk step position offset right ∧
    step (position + offset) (walk step position offset left) =
      step (position + offset) (walk step position offset right)

/-- Equal chain endpoints come from equal starts or from a collision at one chain step. -/
theorem eq_or_hasStepCollision {α : Type} (step : Nat → α → α) (position steps : Nat)
    (left right : α) (hend : walk step position steps left = walk step position steps right) :
    left = right ∨ HasStepCollision step position steps left right := by
  induction steps with
  | zero =>
      left
      simpa using hend
  | succ steps ih =>
      rcases Classical.em
        (walk step position steps left = walk step position steps right) with hmid | hmid
      · rcases ih hmid with hstart | hcollision
        · exact Or.inl hstart
        · exact Or.inr <| by
            obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
            exact ⟨offset, Nat.lt_succ_of_lt hoffset, hne, heq⟩
      · right
        exact ⟨steps, Nat.lt_succ_self steps, hmid, by simpa only [walk] using hend⟩

def signChain {α : Type} (step : Nat → α → α) (digit : Digit) (secret : α) : α :=
  walk step 0 digit.val secret

def recoverChain {α : Type} (step : Nat → α → α) (digit : Digit) (value : α) : α :=
  walk step digit.val (chainLength - 1 - digit.val) value

def publicChain {α : Type} (step : Nat → α → α) (secret : α) : α :=
  walk step 0 (chainLength - 1) secret

/-- Continuing an honestly generated chain value reaches its public endpoint. -/
theorem recover_signChain_eq_publicChain {α : Type} (step : Nat → α → α)
    (digit : Digit) (secret : α) :
    recoverChain step digit (signChain step digit secret) = publicChain step secret := by
  calc
    recoverChain step digit (signChain step digit secret) =
        walk step 0 (digit.val + (chainLength - 1 - digit.val)) secret := by
      simpa [recoverChain, signChain] using
        (walk_add step 0 digit.val (chainLength - 1 - digit.val) secret).symm
    _ = publicChain step secret := by
      unfold publicChain
      congr 2
      omega

def IsBackwardWitnessAt {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α) (i : ChainIndex) : Prop :=
  forgedEncoding i < signedEncoding i ∧
  walk (step i) (forgedEncoding i).val
    ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i) = signedValue i

def IsSuffixCollisionAt {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α)
    (position : TargetSum.SuffixPosition signedEncoding) : Prop :=
  let i := position.1
  let offset := position.2.val
  let forgedAtSigned := walk (step i) (forgedEncoding i).val
    ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i)
  forgedEncoding i ≤ signedEncoding i ∧
    walk (step i) (signedEncoding i).val offset forgedAtSigned ≠
      walk (step i) (signedEncoding i).val offset (signedValue i) ∧
    step i ((signedEncoding i).val + offset)
        (walk (step i) (signedEncoding i).val offset forgedAtSigned) =
      step i ((signedEncoding i).val + offset)
        (walk (step i) (signedEncoding i).val offset (signedValue i))

def IsFreshChainValueAt {α : Type} (step : ChainIndex → Nat → α → α)
    (encoding : Encoding) (forgedValue secret : ChainIndex → α) (i : ChainIndex) : Prop :=
  forgedValue i = signChain (step i) (encoding i) (secret i)

def HasLeafCollision {α β : Type} (leafHash : (ChainIndex → α) → β)
    (left right : ChainIndex → α) : Prop :=
  left ≠ right ∧ leafHash left = leafHash right

/-- Equal WOTS leaves come from equal recovered endpoint vectors or one leaf-hash collision. -/
theorem eq_or_hasLeafCollision {α β : Type} (leafHash : (ChainIndex → α) → β)
    (left right : ChainIndex → α) (hleaf : leafHash left = leafHash right) :
    left = right ∨ HasLeafCollision leafHash left right := by
  rcases Classical.em (left = right) with heq | heq
  · exact Or.inl heq
  · exact Or.inr ⟨heq, hleaf⟩

end leanXMSS.Security.Wots
end

end
