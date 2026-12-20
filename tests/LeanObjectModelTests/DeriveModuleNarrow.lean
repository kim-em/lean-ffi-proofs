/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Derive
meta import LeanObjectModelDerive

/-! `deriving LeanRepr` in a module that imports only the representation
vocabulary (`LeanObjectModel.Repr.Derive`): enumerations and wrappers
derive, and a type of constructor objects, whose generated lemmas need
`LeanObjectModel.CtorFields`, stops with an error saying so. -/

@[expose] public section

namespace LeanObjectModelTests.DeriveModuleNarrow

open LeanObjectModel

inductive Mode where
  | off | on
  deriving LeanRepr

structure Pair where
  key : String
  tag : UInt8

/--
error: deriving LeanRepr: the generated lemmas for `LeanObjectModelTests.DeriveModuleNarrow.Pair` need `LeanObjectModel.CtorFields`, and their statements `LeanObjectModel.PointsTo` publicly; in a module, add `public import LeanObjectModel` (or `public import LeanObjectModel.CtorFields`)
-/
#guard_msgs in
deriving instance LeanRepr for Pair

end LeanObjectModelTests.DeriveModuleNarrow
