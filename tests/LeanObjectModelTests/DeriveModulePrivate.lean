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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
abbrev A : AddrProfile := .aarch64_va48

structure Pair where
  key : String
  tag : UInt8
  deriving LeanRepr

theorem pair_key {view : ByteReader} {p : Nat} {s : Pair} (h : p ⇝[A; view] s) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.key) :=
  Pair.leanField_key h

end LeanObjectModelTests.DeriveModulePrivate
