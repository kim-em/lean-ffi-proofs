/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Derive
meta import LeanObjectModelDerive

/-! `deriving LeanRepr` in a module that imports only the representation
vocabulary (`LeanObjectModel.Repr.Derive`): enumerations and wrappers
derive, and so does a type of constructor objects, without the lemmas
whose statements name `LeanObjectModel.PointsTo`'s vocabulary (the
tag, address and field lemmas). -/

@[expose] public section

namespace LeanObjectModelTests.DeriveModuleNarrow

open LeanObjectModel

inductive Mode where
  | off | on
  deriving LeanRepr

structure Pair where
  key : String
  tag : UInt8

deriving instance LeanRepr for Pair

example : LeanReprDec Pair := inferInstance

open Lean in
run_meta do
  if (← getEnv).contains `LeanObjectModelTests.DeriveModuleNarrow.Pair.leanTag_mk then
    throwError "unexpected Pair.leanTag_mk"

end LeanObjectModelTests.DeriveModuleNarrow
