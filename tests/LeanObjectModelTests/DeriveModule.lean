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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
abbrev A : AddrProfile := .aarch64_va48

structure Pair where
  key : String
  tag : UInt8
  deriving LeanRepr

inductive Mode where
  | off | on
  deriving LeanRepr

theorem mode_on : LeanRepr.repr .empty Mode.on (.u8 1) := rfl

/-- The generated lemmas are public too. -/
theorem pair_key {view : ByteReader} {p : Nat} {s : Pair} (h : p ⇝[A; view] s) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.key) :=
  Pair.leanField_key h

structure Priv where
  a : String
  b : UInt8

end LeanObjectModelTests.DeriveModule

end

/-! A private declaration with a generated lemma's name moves the lemma to
its fallback. -/

namespace LeanObjectModelTests.DeriveModule

open LeanObjectModel

private def Priv.leanField_a : Nat := 0

deriving instance LeanRepr for Priv

open Lean in
run_meta do
  let env ← getEnv
  unless env.contains ``Priv.leanFieldIdx_0_0 do
    throwError "missing Priv.leanFieldIdx_0_0"

end LeanObjectModelTests.DeriveModule
