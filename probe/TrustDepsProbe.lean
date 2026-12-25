/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-! What `tools/TrustDeps.lean` must and must not count as a use
(`scripts/check.sh`): a definition's value and a premise in its type are
uses; a proof inside a value, and the theorem it cites, are not; a `Decidable`
instance's type is walked, not its value; a matcher has its own kind, and
a mutual block's members use each other (but for a `Decidable` instance);
a Prop-valued instance's type is walked, a scoped one's included. -/

namespace TrustDepsProbe

def Used : Nat := 1

theorem used_le : Used ≤ 5 := by decide

/-- Uses `Used` in its value. -/
def InValue : Nat := Used + 1

/-- Uses `Used` in a premise of its type. -/
def InType (n : Nat) (_ : n = Used) : Nat := n

/-- A proposition (a predicate's body) that uses `Used`: a statement, not
a proof, so a use. -/
def InProp : Prop := Used = 1 ∧ True

/-- Mentions `Used` only in a proof. -/
def InProof : Fin 6 := ⟨0, by have := used_le; omega⟩

structure Holder where
  field : Fin (Used + 1)

/-- Uses `Holder`, through its constructor and projection. -/
def ViaCtor : Nat := (Holder.mk ⟨0, by decide⟩).field.val

/-- A predicate, decided by `decP`. -/
def P (n : Nat) : Prop := n = Used

/-- A `Decidable` instance: only its type, which uses `P`, is walked. -/
instance decP (n : Nat) : Decidable (P n) := inferInstanceAs (Decidable (n = Used))

/-- A derived `DecidableEq` instance, whose type uses `Color`. -/
inductive Color where
  | red
  | blue
  deriving DecidableEq

/-- Not a subsingleton: a `BEq` instance is an ordinary definition. -/
instance beqHolder : BEq Holder := ⟨fun _ _ => true⟩

/-- A definition by pattern matching, with a matcher (`ViaMatch.match_1`). -/
def ViaMatch : Nat → Nat
  | 0 => Used
  | _ + 1 => 0

mutual
/-- A mutual block: each member uses the other. -/
def EvenM : Nat → Bool
  | 0 => true
  | n + 1 => OddM n
/-- The other member. -/
def OddM : Nat → Bool
  | 0 => false
  | n + 1 => EvenM n
end

mutual
/-- A mutual block of a `Decidable` instance and an ordinary definition:
the definition uses the instance, the instance's type uses neither. -/
def DecMut : (n : Nat) → Decidable (n = n)
  | 0 => isTrue rfl
  | n + 1 => if HelpMut n then isTrue rfl else isTrue rfl
/-- The ordinary member. -/
def HelpMut : Nat → Bool
  | 0 => true
  | n + 1 => match DecMut n with
    | isTrue _ => true
    | isFalse _ => false
end

mutual
/-- The same by well-founded recursion, which Lean compiles to one shared
worker (`DecWf._mutual`) that `DecWf` owns and `HelpWf` uses. -/
def DecWf : (n : Nat) → Decidable (n = n)
  | 0 => isTrue rfl
  | n + 1 => if HelpWf n then isTrue rfl else isTrue rfl
termination_by n => n
/-- The ordinary member, using `Used`. -/
def HelpWf : Nat → Bool
  | 0 => Used == 1
  | n + 1 => match DecWf n with
    | isTrue _ => true
    | isFalse _ => false
termination_by n => n
end

/-- A Prop-valued class, whose instances are theorems to Lean. -/
class PosC (n : Nat) : Prop where
  pos : 0 < n

/-- An instance of it, whose type uses `Used`. -/
instance posUsed : PosC Used := ⟨by decide⟩

section
/-- A local instance, in no imported instance table. -/
local instance locPos : PosC (Used + 2) := ⟨by decide⟩
end

namespace Scoped

/-- A scoped instance, in the instance table only while `Scoped` is open. -/
scoped instance scopedPos : PosC (Used + 1) := ⟨by decide⟩

end Scoped

end TrustDepsProbe
