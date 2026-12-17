/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIDerive

/-!
User inductives with derived representations, shared by the tests
(`LeanFFICoreTests.Derive`) and the fixture check (`FixtureCheck`). The
block between the markers is repeated verbatim in `fixtures/Values.lean`,
which Lean's compiler builds the fixture values from; `scripts/fixtures.sh`
checks that the two copies are identical.
-/

namespace LeanFFIDeriveTypes

-- BEGIN derived types
/-- Object, `UInt8`, `UInt64`, `Float`, `USize`, `Bool`, `Char` and `UInt16`
fields, and a proof. -/
structure Rec where
  name : String
  small : UInt8
  big : UInt64
  ratio : Float
  count : USize
  flag : Bool
  ch : Char
  half : UInt16
  n : Nat
  pos : 0 < n + 1

/-- An enumeration. -/
inductive Color where
  | red | green | blue

/-- Nullary and non-nullary constructors, with a type parameter. -/
inductive Shape (α : Type) where
  | empty
  | circle (r : UInt32) (label : α)
  | rect (w h : UInt16) (area : USize) (c : Color)
  | big (bits : UInt64) (scale : Float32)

/-- A trivial structure: one relevant field. -/
structure Meters where
  val : UInt64
  ok : val ≠ 0xffffffffffffffff

/-- A directly recursive type. -/
inductive Tree where
  | leaf (tag : UInt8)
  | node (l : Tree) (v : UInt32) (r : Tree)

/-- A wrapper whose field type transports `UInt64` along an erased proof
of an erased proposition. The compiler cannot reduce it while lowering,
so the wrapper is a `lean_object *` (the field boxed), not a `uint64_t`. -/
structure DepWrap where
  p : Prop
  h : True = p
  x : @Eq.rec Prop True (fun _ _ => Type) UInt64 p h

/-- `UInt64` behind a definition with an unused argument. -/
def NoDep (_ : Prop) : Type := UInt64

/-- A wrapper over it, which the compiler passes as a `uint64_t`. -/
structure NoDepW where
  p : Prop
  x : NoDep p
-- END derived types

deriving instance LeanFFI.LeanRepr for Rec, Color, Shape, Meters, Tree

/-! The fields' instances, `UInt64`'s, by equality elimination. -/

instance (p : Prop) (h : True = p) : LeanFFI.LeanRepr (@Eq.rec Prop True (fun _ _ => Type) UInt64 p h) :=
  match p, h with | _, rfl => inferInstanceAs (LeanFFI.LeanRepr UInt64)

instance (p : Prop) (h : True = p) :
    LeanFFI.LeanReprDec (@Eq.rec Prop True (fun _ _ => Type) UInt64 p h) :=
  match p, h with | _, rfl => inferInstanceAs (LeanFFI.LeanReprDec UInt64)

instance (p : Prop) : LeanFFI.LeanRepr (NoDep p) := inferInstanceAs (LeanFFI.LeanRepr UInt64)
instance (p : Prop) : LeanFFI.LeanReprDec (NoDep p) := inferInstanceAs (LeanFFI.LeanReprDec UInt64)

deriving instance LeanFFI.LeanRepr for DepWrap, NoDepW

end LeanFFIDeriveTypes
