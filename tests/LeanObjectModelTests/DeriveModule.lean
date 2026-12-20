/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel
meta import LeanObjectModelDerive

/-! `deriving LeanRepr` in a module, which imports the vocabulary
(`LeanObjectModel`) and, at compile time only, the handler (`meta import
LeanObjectModelDerive`). The generated definitions are public and exposed, so
importers can unfold them (`LeanObjectModelTests.Derive`). -/

@[expose] public section

namespace LeanObjectModelTests.DeriveModule

open LeanObjectModel

structure Pair where
  key : String
  tag : UInt8
  deriving LeanRepr

inductive Mode where
  | off | on
  deriving LeanRepr

theorem mode_on : LeanRepr.repr .empty Mode.on (.u8 1) := rfl

end LeanObjectModelTests.DeriveModule
