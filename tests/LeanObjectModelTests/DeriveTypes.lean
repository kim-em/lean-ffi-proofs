/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelDerive

/-!
User inductives with derived representations, and the boundary values
of the builtin scalar types, shared by the tests
(`LeanObjectModelTests.Derive`) and the fixture check (`FixtureCheck`).
Each block between markers is repeated verbatim in `fixtures/Values.lean`,
which Lean's compiler builds the fixture values from; `scripts/fixtures.sh`
checks that the two copies are identical.
-/

namespace LeanObjectModelDeriveTypes

-- BEGIN derived types
/-- Object, `UInt8`, `UInt64`, `Float`, `USize`, `Bool`, `Char` and `UInt16`
fields, and a proof. -/
structure Rec where
  name : String
  small : UInt8
  big : UInt64
  ratio : Float
  count : USize
  flag : Bool
  ch : Char
  half : UInt16
  n : Nat
  pos : 0 < n + 1

/-- An enumeration. -/
inductive Color where
  | red | green | blue

/-- Nullary and non-nullary constructors, with a type parameter. -/
inductive Shape (α : Type) where
  | empty
  | circle (r : UInt32) (label : α)
  | rect (w h : UInt16) (area : USize) (c : Color)
  | big (bits : UInt64) (scale : Float32)

/-- A trivial structure: one relevant field. -/
structure Meters where
  val : UInt64
  ok : val ≠ 0xffffffffffffffff

/-- A directly recursive type. -/
inductive Tree where
  | leaf (tag : UInt8)
  | node (l : Tree) (v : UInt32) (r : Tree)

/-- A field of every builtin scalar type, and a `Unit` (an object field). -/
structure AllScalars where
  u8 : UInt8
  u16 : UInt16
  u32 : UInt32
  u64 : UInt64
  usize : USize
  i8 : Int8
  i16 : Int16
  i32 : Int32
  i64 : Int64
  isize : ISize
  float : Float
  float32 : Float32
  bool : Bool
  char : Char
  unit : Unit

-- END derived types

deriving instance LeanObjectModel.LeanRepr for Rec, Color, Shape, Meters, Tree, AllScalars


-- BEGIN scalar values
/-! Boundary values of every builtin scalar type, for the scalar ABI
fixtures (`scripts/fixtures.sh`): zero, one, the extremes, both sides of
the sign bit, and for the floats both zeros, the infinities, the extreme
finite values and NaNs with payloads; for `Char`, the edges of the
surrogate gap and the largest code point. -/
namespace ScalarFx
def u8s : Array UInt8 := #[0, 1, 0x5a, 0x7f, 0x80, 0xfe, 0xff]
def u16s : Array UInt16 := #[0, 1, 0x00ff, 0x7fff, 0x8000, 0xfffe, 0xffff]
def u32s : Array UInt32 := #[0, 1, 0xffff, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff]
def u64s : Array UInt64 := #[0, 1, 0xffffffff, 0x7fffffffffffffff, 0x8000000000000000,
  0xfffffffffffffffe, 0xffffffffffffffff]
def usizes : Array USize := #[0, 1, 0xffffffff, 0x7fffffffffffffff, 0x8000000000000000,
  0xfffffffffffffffe, 0xffffffffffffffff]
def i8s : Array Int8 := #[0, 1, -1, 0x5a, 127, -128, -127]
def i16s : Array Int16 := #[0, 1, -1, 0x1234, 32767, -32768, -32767]
def i32s : Array Int32 := #[0, 1, -1, 0x12345678, 2147483647, -2147483648, -2147483647]
def i64s : Array Int64 := #[0, 1, -1, 0x0123456789abcdef, 9223372036854775807,
  -9223372036854775808, -9223372036854775807]
def isizes : Array ISize := #[0, 1, -1, 0x0123456789abcdef, 9223372036854775807,
  -9223372036854775808, -9223372036854775807]
/-- +0, -0, 1, -1.5, +inf, -inf, the largest finite, the least subnormal,
the least normal, the quiet NaN, a signalling NaN with a payload and a
negative NaN with a payload. -/
def floatBits : Array UInt64 := #[0, 0x8000000000000000, 0x3ff0000000000000, 0xbff8000000000000,
  0x7ff0000000000000, 0xfff0000000000000, 0x7fefffffffffffff, 1, 0x0010000000000000,
  0x7ff8000000000000, 0x7ff4000000000001, 0xfff8000000000001]
def floats : Array Float := floatBits.map Float.ofBits
def float32Bits : Array UInt32 := #[0, 0x80000000, 0x3f800000, 0xbfc00000, 0x7f800000, 0xff800000,
  0x7f7fffff, 1, 0x00800000, 0x7fc00000, 0x7fa00001, 0xffc00001]
def float32s : Array Float32 := float32Bits.map Float32.ofBits
def bools : Array Bool := #[false, true]
def chars : Array Char := #[0, 0x41, 0x7f, 0x80, 0xe9, 0xd7ff, 0xe000, 0xfffd, 0x10000,
  0x10ffff].map Char.ofNat
def units : Array Unit := #[()]
/-- The `AllScalars` fixture `i`: field by field, entry `i` of each table,
cyclically; entry `i + 3` for `usize` and `isize`, so that they differ
from `u64` and `i64` (the same tables) and a swap of their offsets shows. -/
def scalarsAt (i : Nat) : AllScalars :=
  { u8 := u8s[i % u8s.size]!, u16 := u16s[i % u16s.size]!, u32 := u32s[i % u32s.size]!,
    u64 := u64s[i % u64s.size]!, usize := usizes[(i + 3) % usizes.size]!, i8 := i8s[i % i8s.size]!,
    i16 := i16s[i % i16s.size]!, i32 := i32s[i % i32s.size]!, i64 := i64s[i % i64s.size]!,
    isize := isizes[(i + 3) % isizes.size]!, float := floats[i % floats.size]!,
    float32 := float32s[i % float32s.size]!, bool := bools[i % bools.size]!,
    char := chars[i % chars.size]!, unit := () }
/-- The number of `AllScalars` fixtures: the longest table's size. -/
def scalarsCount : Nat := 12
end ScalarFx
-- END scalar values

end LeanObjectModelDeriveTypes
