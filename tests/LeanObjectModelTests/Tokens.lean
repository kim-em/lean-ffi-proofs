/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The package's syntax reserves no common identifiers

`rc_balance`'s `freed` and `new` keywords are non-reserved, so a module
that imports `LeanObjectModel` can still use them as names (asm_extern's
`def replace (old new : String)` broke when they were reserved).
-/

namespace LeanObjectModelTests.Tokens

def replace (old new : String) : String := old ++ new

def countFreed (freed : List Nat) : Nat := freed.length

example : replace "a" "b" = "ab" := rfl

example : (fun (new freed : Nat) => new + freed) 1 2 = 3 := rfl

end LeanObjectModelTests.Tokens
