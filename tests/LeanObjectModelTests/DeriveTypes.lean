/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelDerive

/-!
User inductives with derived representations, shared by the tests
(`LeanObjectModelTests.Derive`) and the fixture check (`FixtureCheck`). The
block between the markers is repeated verbatim in `fixtures/Values.lean`,
which Lean's compiler builds the fixture values from; `scripts/fixtures.sh`
checks that the two copies are identical.
-/

namespace LeanObjectModelDeriveTypes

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

-- END derived types

deriving instance LeanObjectModel.LeanRepr for Rec, Color, Shape, Meters, Tree


end LeanObjectModelDeriveTypes
