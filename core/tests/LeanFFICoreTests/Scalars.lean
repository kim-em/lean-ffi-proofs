/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanFFICore

/-! Tests of the scalar representations and the byte helpers. -/

namespace LeanFFICoreTests

open LeanFFI

-- The tag of `lean_box`.
#guard box 0 = 1 ∧ box 5 = 11 ∧ unbox (box 12345) = 12345
#guard decide (IsScalar (box 7)) && !decide (IsScalar 0x7f0000001000)

-- Little-endian bytes.
#guard leBytes 4 0x11223344 = [0x44, 0x33, 0x22, 0x11]
#guard leBytes 2 0x1ffff = [0xff, 0xff]
#guard ofLeBytes (leBytes 8 0xdeadbeefcafe) = 0xdeadbeefcafe

-- The scalar representations.
example : LeanRepr.repr .empty (200 : UInt8) (.u8 200) := rfl
example : LeanRepr.repr .empty (-1 : Int8) (.u8 255) := rfl
example : LeanRepr.repr .empty (-2 : Int64) (.u64 0xfffffffffffffffe) := rfl
example : LeanRepr.repr .empty true (.u8 1) := rfl
example : LeanRepr.repr .empty 'A' (.u32 65) := rfl
example : LeanRepr.boxed .empty 'A' 131 := rfl
example : LeanRepr.repr .empty () (.obj 1) := rfl
example : ¬ LeanRepr.repr .empty (3 : UInt32) (.u64 3) := nofun

/-- A boxed `UInt64` is a constructor object holding its bytes. -/
theorem boxed_uint64_example : LeanRepr.boxed (fun a => if a = 0x1000 then some (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 7)) else none)
    (7 : UInt64) 0x1000 :=
  ⟨_, rfl, rfl⟩

end LeanFFICoreTests
