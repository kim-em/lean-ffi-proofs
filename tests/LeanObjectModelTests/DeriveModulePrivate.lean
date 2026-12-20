/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Derive
public import LeanObjectModel.PointsTo
import LeanObjectModel.CtorFields
meta import LeanObjectModelDerive

/-! `deriving LeanRepr` in a module that imports the statements'
vocabulary (`LeanObjectModel.PointsTo`) publicly and
`LeanObjectModel.CtorFields`, which only the proofs name, privately:
the lemmas are generated. -/

@[expose] public section

namespace LeanObjectModelTests.DeriveModulePrivate

open LeanObjectModel

structure Pair where
  key : String
  tag : UInt8
  deriving LeanRepr

theorem pair_key {view : ByteReader} {p : Nat} {s : Pair} (h : p ⇝[view] s) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[view] s.key) :=
  Pair.leanField_key h

end LeanObjectModelTests.DeriveModulePrivate
