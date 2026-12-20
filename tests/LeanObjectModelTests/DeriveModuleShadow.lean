/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel
meta import LeanObjectModelDerive

/-! `deriving LeanRepr` in a module whose private scope has instances the
public one does not: a private `LeanRepr.Local` instance for a field's
type, which the proofs may use, and a private `LeanRepr UInt8` instance
shadowing the public one, which the proofs must not pick up. -/

@[expose] public section

namespace LeanObjectModelTests.DeriveModuleShadow

open LeanObjectModel

set_option deriving.leanRepr.local false in
/-- A type whose `LeanRepr.Local` instance is private (below). -/
structure Q where
  n : Nat
  s : String
  deriving LeanRepr

end LeanObjectModelTests.DeriveModuleShadow

end

namespace LeanObjectModelTests.DeriveModuleShadow

open LeanObjectModel

private instance : LeanRepr.Local Q := ⟨fun hag h => Q.leanFrame _ _ hag h⟩

end LeanObjectModelTests.DeriveModuleShadow

@[expose] public section

namespace LeanObjectModelTests.DeriveModuleShadow

open LeanObjectModel

/-- Its locality and update lemmas, proved through the private instance. -/
structure HasQ where
  q : Q
  k : UInt8
  deriving LeanRepr

example : LeanRepr.Local HasQ := HasQ.leanLocal

end LeanObjectModelTests.DeriveModuleShadow

end

namespace LeanObjectModelTests.DeriveModuleShadow

open LeanObjectModel

/-- Shadows the public `LeanRepr UInt8` in the private scope. -/
private instance (priority := high) privU8 : LeanRepr UInt8 where
  repr _ _ _ := False
  boxed _ _ _ := False

end LeanObjectModelTests.DeriveModuleShadow

@[expose] public section

namespace LeanObjectModelTests.DeriveModuleShadow

open LeanObjectModel

/-- Its update lemma and inversions take the direct proofs. -/
structure SA where
  a : String
  k : UInt8
  deriving LeanRepr

/-- Two constructors, one with a `UInt8` field. -/
inductive IA where
  | a (s : String) (k : UInt8)
  | b
  deriving LeanRepr

end LeanObjectModelTests.DeriveModuleShadow

end

open Lean in
run_meta do
  let env ← getEnv
  for n in [``LeanObjectModelTests.DeriveModuleShadow.HasQ.leanSet_q,
      ``LeanObjectModelTests.DeriveModuleShadow.HasQ.leanFrame,
      ``LeanObjectModelTests.DeriveModuleShadow.SA.leanSet_a,
      ``LeanObjectModelTests.DeriveModuleShadow.SA.leanFrame,
      ``LeanObjectModelTests.DeriveModuleShadow.IA.leanInv_a,
      ``LeanObjectModelTests.DeriveModuleShadow.IA.leanInv_b] do
    unless env.contains n do throwError "missing {n}"
