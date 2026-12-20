/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanObjectModel

/-! Tests of the scalar representations and the byte helpers. -/

namespace LeanObjectModelTests

open LeanObjectModel

-- The tag of `lean_box`.
#guard box 0 = 1 ∧ box 5 = 11 ∧ unbox (box 12345) = 12345
-- `lean_box` wraps: the top bit is lost.
#guard box (2 ^ 63) = 1
#guard decide (IsScalar (box 7)) && !decide (IsScalar 0x7f0000001000)

-- Little-endian bytes.
#guard leBytes 4 0x11223344 = [0x44, 0x33, 0x22, 0x11]
#guard leBytes 2 0x1ffff = [0xff, 0xff]
#guard ofLeBytes (leBytes 8 0xdeadbeefcafe) = 0xdeadbeefcafe

-- The scalar representations.
theorem repr_uint8_200 : LeanRepr.repr .empty (200 : UInt8) (.u8 200) := rfl
theorem repr_int8_neg1 : LeanRepr.repr .empty (-1 : Int8) (.u8 255) := rfl
theorem repr_int64_neg2 : LeanRepr.repr .empty (-2 : Int64) (.u64 0xfffffffffffffffe) := rfl
theorem repr_bool_true : LeanRepr.repr .empty true (.u8 1) := rfl
theorem repr_char_A : LeanRepr.repr .empty 'A' (.u32 65) := rfl
theorem boxed_char_A : LeanRepr.boxed .empty 'A' 131 := rfl
theorem repr_unit : LeanRepr.repr .empty () (.obj 1) := rfl
theorem not_repr_uint32_as_u64 : ¬ LeanRepr.repr .empty (3 : UInt32) (.u64 3) := nofun

/-- A boxed `UInt64` is a constructor object holding its bytes. -/
theorem boxed_uint64_example : LeanRepr.boxed (fun a => if a = 0x1000 then some (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 7)) else none)
    (7 : UInt64) 0x1000 :=
  ⟨by decide, _, rfl, rfl, rfl⟩

/-- A box at address 0 is not a boxed `UInt64`. -/
theorem not_boxed_uint64_null (x : UInt64) :
    ¬ LeanRepr.boxed (fun _ => some (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 x.toNat))) x 0 :=
  fun h => h.1.1 rfl

/-- A tagged word is never a boxed `UInt64`, whatever the heap holds there. -/
theorem not_boxed_uint64_scalar (H : LeanHeap) (x : UInt64) : ¬ LeanRepr.boxed H x 1 :=
  fun h => h.1.not_isScalar (by decide)

end LeanObjectModelTests
