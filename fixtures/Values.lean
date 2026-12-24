/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
Values for the fixture dumper (`dump.c`) that Lean's own compiler lays
out: closed terms, which the pinned compiler emits as static,
image-resident objects (`m_rc = 0`), and values built at run time by
compiled code. `scripts/fixtures.sh` compiles this file with `lean -c`.
Each export takes an argument so that it stays a function.
-/

/-- The initialized runtime's word size (`System.Platform.numBits`, the
target-platform row of docs/TRUST.md): `64` on the target. -/
@[export lean_fx_num_bits] def numBits (_ : Unit) : Nat := System.Platform.numBits

@[export lean_fx_opt_str] def optStr (_ : Unit) : Option String := some "lit"
@[export lean_fx_list_lit] def listLit (_ : Unit) : List Nat := [5, 6, 7]
@[export lean_fx_prod_lit] def prodLit (_ : Unit) : Nat × String := (3, "x")
@[export lean_fx_sum_lit] def sumLit (_ : Unit) : List (Nat ⊕ String) := [.inl 1, .inr "r"]
@[export lean_fx_except_lit] def exceptLit (_ : Unit) : List (Except String Nat) :=
  [.error "e", .ok 9]
@[export lean_fx_arr_lit] def arrLit (_ : Unit) : Array String := #["a", "bc"]
@[export lean_fx_u64_lit] def u64Lit (_ : Unit) : Option UInt64 := some 0xdeadbeefcafebabe

@[export lean_fx_list] def mkList (n : Nat) : List Nat := List.range n
@[export lean_fx_opt] def mkOpt (n : Nat) : Option (Nat × String) := some (n, toString n)
@[export lean_fx_u64] def mkU64 (n : Nat) : Option UInt64 := some (n.toUInt64 * 3)
@[export lean_fx_float] def mkFloat (n : Nat) : Option Float := some (n.toFloat / 4)
@[export lean_fx_bytes] def mkBytes (n : Nat) : ByteArray := ⟨(List.range n).toArray.map (·.toUInt8)⟩
@[export lean_fx_str] def mkStr (n : Nat) : String := String.ofList ((List.range n).map fun _ => 'é')
@[export lean_fx_arr] def mkArr (n : Nat) : Array (Except String Nat) :=
  (List.range n).toArray.map fun i => if i % 2 = 0 then .ok i else .error (toString i)
-- Every scalar type, with values that tell widths and signs apart.
@[export lean_fx_u16] def mkU16 (n : Nat) : Option UInt16 := some (n.toUInt16 * 13107)
@[export lean_fx_u32] def mkU32 (n : Nat) : Option UInt32 := some (n.toUInt32 * 858993459)
@[export lean_fx_i8] def mkI8 (n : Nat) : Option Int8 := some (-(n.toInt8 * 25))
@[export lean_fx_i16] def mkI16 (n : Nat) : Option Int16 := some (-(n.toInt16 * 6553))
@[export lean_fx_i32] def mkI32 (n : Nat) : Option Int32 := some (-(n.toInt32 * 429496729))
@[export lean_fx_i64] def mkI64 (n : Nat) : Option Int64 := some (-(n.toInt64 * 1844674407370955161))
@[export lean_fx_isize] def mkISize (n : Nat) : Option ISize := some (-(n.toISize * 3))
@[export lean_fx_usize] def mkUSize (n : Nat) : Option USize := some (n.toUSize * 0x3333333333333333)
@[export lean_fx_f32] def mkF32 (n : Nat) : Option Float32 := some (n.toFloat32 / 4)
@[export lean_fx_char] def mkChar (n : Nat) : Option Char := some (Char.ofNat (0x1d11a + n))
@[export lean_fx_bool] def mkBool (n : Nat) : Option Bool := some (n % 2 == 1)
@[export lean_fx_closure] def mkClosure (n : Nat) : Option (Nat → Nat) := some fun x => x + n
@[export lean_fx_thunk] def mkThunk (n : Nat) : Thunk Nat := Thunk.mk fun _ => n + 1
@[export lean_fx_task] def mkTask (n : Nat) : Task Nat := .pure (n + 1)
-- Big numbers: a sum computed at run time, a negative `Int` below
-- `INT_MIN`, and closed big literals among small values.
@[export lean_fx_bignat] def mkBigNat (n : Nat) : Nat := 2 ^ 100 + n
@[export lean_fx_bigint] def mkBigInt (n : Nat) : Int := -(2 ^ 70 : Int) - n
@[export lean_fx_bignat_list] def mkBigNatList (n : Nat) : List Nat := [2 ^ 64, n - 2, 2 ^ 128]

/-! User inductives for `deriving LeanRepr` (`tests/LeanObjectModelTests/DeriveTypes.lean`,
whose copy of this block `scripts/fixtures.sh` checks is identical). -/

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

@[export lean_fx_rec] def mkRec (n : Nat) : Rec :=
  { name := toString n, small := n.toUInt8 * 40, big := n.toUInt64 * 0x1111111111111111,
    ratio := n.toFloat / 4, count := n.toUSize * 1000, flag := n % 2 == 1,
    ch := Char.ofNat (0xe0 + n), half := n.toUInt16 * 0x1001, n := n + 1, pos := by omega }
@[export lean_fx_shapes] def mkShapes (n : Nat) : List (Shape Nat) :=
  [.empty, .circle (n.toUInt32 * 0x01010101) n,
   .rect n.toUInt16 (n.toUInt16 + 1) (n.toUSize * 7) (if n % 2 == 0 then .green else .blue),
   .big (n.toUInt64 <<< 60) (n.toFloat32 / 2)]
@[export lean_fx_colors] def mkColors (n : Nat) : List Color := [Color.red, .green, .blue].drop (n % 2)
@[export lean_fx_color] def mkColor (n : Nat) : Color := if n % 2 == 0 then .red else .blue
@[export lean_fx_meters] def mkMeters (n : Nat) : Option Meters :=
  let v := n.toUInt64 * 1000
  if h : v = 0xffffffffffffffff then none else some ⟨v, h⟩
@[export lean_fx_tree] def mkTree (n : Nat) : Tree :=
  .node (.leaf n.toUInt8) (n.toUInt32 * 1000) (.node (.leaf 1) 2 (.leaf 3))
@[export lean_fx_shape_lit] def shapeLit (_ : Unit) : List (Shape Nat) :=
  [.rect 1 2 3 .green, .circle 5 6, .big 7 0]
-- A single-field structure returned unboxed (`uint64_t`).
@[export lean_fx_meters_raw] def mkMetersRaw (n : Nat) : Meters :=
  let v := n.toUInt64 * 1000
  if h : v = 0xffffffffffffffff then ⟨0, by decide⟩ else ⟨v, h⟩

/-! The scalar ABI fixtures. For each builtin scalar type `T` (suffix `t`):
- `lean_fx_ret_t i`: entry `i` of its table, returned unboxed to C;
- `lean_fx_arg_t x`: `some x`, for a value C passes unboxed;
- `lean_fx_via_t i`: `some (lom_fx_ext_t (entry i))`, through the `@[extern]` C
  function `lom_fx_ext_t` (in `dump.c`), which records its argument and returns
  the C value `lean_fx_ret_t` gave for entry `i + 1`;
- `lean_fx_len_t ()`: the table's size. -/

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


open ScalarFx
@[export lean_fx_ret_u8] def fxRet_u8 (i : Nat) : UInt8 := u8s[i]!
@[export lean_fx_arg_u8] def fxArg_u8 (x : UInt8) : Option UInt8 := some x
@[extern "lom_fx_ext_u8"] opaque fxExt_u8 : UInt8 → UInt8
@[export lean_fx_via_u8] def fxVia_u8 (i : Nat) : Option UInt8 := some (fxExt_u8 u8s[i]!)
@[export lean_fx_len_u8] def fxLen_u8 (_ : Unit) : Nat := u8s.size
@[export lean_fx_ret_u16] def fxRet_u16 (i : Nat) : UInt16 := u16s[i]!
@[export lean_fx_arg_u16] def fxArg_u16 (x : UInt16) : Option UInt16 := some x
@[extern "lom_fx_ext_u16"] opaque fxExt_u16 : UInt16 → UInt16
@[export lean_fx_via_u16] def fxVia_u16 (i : Nat) : Option UInt16 := some (fxExt_u16 u16s[i]!)
@[export lean_fx_len_u16] def fxLen_u16 (_ : Unit) : Nat := u16s.size
@[export lean_fx_ret_u32] def fxRet_u32 (i : Nat) : UInt32 := u32s[i]!
@[export lean_fx_arg_u32] def fxArg_u32 (x : UInt32) : Option UInt32 := some x
@[extern "lom_fx_ext_u32"] opaque fxExt_u32 : UInt32 → UInt32
@[export lean_fx_via_u32] def fxVia_u32 (i : Nat) : Option UInt32 := some (fxExt_u32 u32s[i]!)
@[export lean_fx_len_u32] def fxLen_u32 (_ : Unit) : Nat := u32s.size
@[export lean_fx_ret_u64] def fxRet_u64 (i : Nat) : UInt64 := u64s[i]!
@[export lean_fx_arg_u64] def fxArg_u64 (x : UInt64) : Option UInt64 := some x
@[extern "lom_fx_ext_u64"] opaque fxExt_u64 : UInt64 → UInt64
@[export lean_fx_via_u64] def fxVia_u64 (i : Nat) : Option UInt64 := some (fxExt_u64 u64s[i]!)
@[export lean_fx_len_u64] def fxLen_u64 (_ : Unit) : Nat := u64s.size
@[export lean_fx_ret_usize] def fxRet_usize (i : Nat) : USize := usizes[i]!
@[export lean_fx_arg_usize] def fxArg_usize (x : USize) : Option USize := some x
@[extern "lom_fx_ext_usize"] opaque fxExt_usize : USize → USize
@[export lean_fx_via_usize] def fxVia_usize (i : Nat) : Option USize := some (fxExt_usize usizes[i]!)
@[export lean_fx_len_usize] def fxLen_usize (_ : Unit) : Nat := usizes.size
@[export lean_fx_ret_i8] def fxRet_i8 (i : Nat) : Int8 := i8s[i]!
@[export lean_fx_arg_i8] def fxArg_i8 (x : Int8) : Option Int8 := some x
@[extern "lom_fx_ext_i8"] opaque fxExt_i8 : Int8 → Int8
@[export lean_fx_via_i8] def fxVia_i8 (i : Nat) : Option Int8 := some (fxExt_i8 i8s[i]!)
@[export lean_fx_len_i8] def fxLen_i8 (_ : Unit) : Nat := i8s.size
@[export lean_fx_ret_i16] def fxRet_i16 (i : Nat) : Int16 := i16s[i]!
@[export lean_fx_arg_i16] def fxArg_i16 (x : Int16) : Option Int16 := some x
@[extern "lom_fx_ext_i16"] opaque fxExt_i16 : Int16 → Int16
@[export lean_fx_via_i16] def fxVia_i16 (i : Nat) : Option Int16 := some (fxExt_i16 i16s[i]!)
@[export lean_fx_len_i16] def fxLen_i16 (_ : Unit) : Nat := i16s.size
@[export lean_fx_ret_i32] def fxRet_i32 (i : Nat) : Int32 := i32s[i]!
@[export lean_fx_arg_i32] def fxArg_i32 (x : Int32) : Option Int32 := some x
@[extern "lom_fx_ext_i32"] opaque fxExt_i32 : Int32 → Int32
@[export lean_fx_via_i32] def fxVia_i32 (i : Nat) : Option Int32 := some (fxExt_i32 i32s[i]!)
@[export lean_fx_len_i32] def fxLen_i32 (_ : Unit) : Nat := i32s.size
@[export lean_fx_ret_i64] def fxRet_i64 (i : Nat) : Int64 := i64s[i]!
@[export lean_fx_arg_i64] def fxArg_i64 (x : Int64) : Option Int64 := some x
@[extern "lom_fx_ext_i64"] opaque fxExt_i64 : Int64 → Int64
@[export lean_fx_via_i64] def fxVia_i64 (i : Nat) : Option Int64 := some (fxExt_i64 i64s[i]!)
@[export lean_fx_len_i64] def fxLen_i64 (_ : Unit) : Nat := i64s.size
@[export lean_fx_ret_isize] def fxRet_isize (i : Nat) : ISize := isizes[i]!
@[export lean_fx_arg_isize] def fxArg_isize (x : ISize) : Option ISize := some x
@[extern "lom_fx_ext_isize"] opaque fxExt_isize : ISize → ISize
@[export lean_fx_via_isize] def fxVia_isize (i : Nat) : Option ISize := some (fxExt_isize isizes[i]!)
@[export lean_fx_len_isize] def fxLen_isize (_ : Unit) : Nat := isizes.size
@[export lean_fx_ret_float] def fxRet_float (i : Nat) : Float := floats[i]!
@[export lean_fx_arg_float] def fxArg_float (x : Float) : Option Float := some x
@[extern "lom_fx_ext_float"] opaque fxExt_float : Float → Float
@[export lean_fx_via_float] def fxVia_float (i : Nat) : Option Float := some (fxExt_float floats[i]!)
@[export lean_fx_len_float] def fxLen_float (_ : Unit) : Nat := floats.size
@[export lean_fx_ret_float32] def fxRet_float32 (i : Nat) : Float32 := float32s[i]!
@[export lean_fx_arg_float32] def fxArg_float32 (x : Float32) : Option Float32 := some x
@[extern "lom_fx_ext_float32"] opaque fxExt_float32 : Float32 → Float32
@[export lean_fx_via_float32] def fxVia_float32 (i : Nat) : Option Float32 := some (fxExt_float32 float32s[i]!)
@[export lean_fx_len_float32] def fxLen_float32 (_ : Unit) : Nat := float32s.size
@[export lean_fx_ret_bool] def fxRet_bool (i : Nat) : Bool := bools[i]!
@[export lean_fx_arg_bool] def fxArg_bool (x : Bool) : Option Bool := some x
@[extern "lom_fx_ext_bool"] opaque fxExt_bool : Bool → Bool
@[export lean_fx_via_bool] def fxVia_bool (i : Nat) : Option Bool := some (fxExt_bool bools[i]!)
@[export lean_fx_len_bool] def fxLen_bool (_ : Unit) : Nat := bools.size
@[export lean_fx_ret_char] def fxRet_char (i : Nat) : Char := chars[i]!
@[export lean_fx_arg_char] def fxArg_char (x : Char) : Option Char := some x
@[extern "lom_fx_ext_char"] opaque fxExt_char : Char → Char
@[export lean_fx_via_char] def fxVia_char (i : Nat) : Option Char := some (fxExt_char chars[i]!)
@[export lean_fx_len_char] def fxLen_char (_ : Unit) : Nat := chars.size
@[export lean_fx_ret_unit] def fxRet_unit (i : Nat) : Unit := units[i]!
@[export lean_fx_arg_unit] def fxArg_unit (x : Unit) : Option Unit := some x
@[extern "lom_fx_ext_unit"] opaque fxExt_unit : Unit → Unit
@[export lean_fx_via_unit] def fxVia_unit (i : Nat) : Option Unit := some (fxExt_unit units[i]!)
@[export lean_fx_len_unit] def fxLen_unit (_ : Unit) : Nat := units.size
-- Every scalar type in one constructor object, at its scalar offset.
@[export lean_fx_scalars] def mkScalars (i : Nat) : AllScalars := scalarsAt i
-- `BaseIO`, `EIO` and `IO` results (`LeanObjectModel.Repr.IO`): the C
-- functions take no world argument. A `BaseIO` result is the value's own
-- C type (`size_t`, `uint64_t`, `lean_object *`), an `EIO` or `IO` one an
-- `ok`/`error` result object.
@[export lean_fx_base_usize] def baseUSize (x : USize) : BaseIO USize := pure (x + 1)
@[export lean_fx_base_u64] def baseU64 (n : Nat) : BaseIO UInt64 := pure (n.toUInt64 * 7)
@[export lean_fx_base_opt] def baseOpt (n : Nat) : BaseIO (Option Nat) := pure (some (n + 1))
@[export lean_fx_eio] def eioOpt (n : Nat) : EIO String (Option Nat) :=
  if n == 0 then throw "zero" else pure (some n)
@[export lean_fx_io_u64] def ioU64 (n : Nat) : IO UInt64 :=
  if n == 0 then throw (.userError "zero") else pure (n.toUInt64 * 3)
@[export lean_fx_io_noarg] def ioNoArg : IO String := pure "io"
-- `IO.Error` values (`LeanObjectModel.Repr.IOError`), built by Lean's
-- code: a constructor with a filename, one with an errno code only
-- (`resourceBusy`: its tag and field count are no other constructor's
-- that the builder allocates, so `scripts/fixtures.sh` finds it), a
-- `userError`, and `unexpectedEof`. And an `IO` action that fails in the
-- runtime (`lean_io_prim_handle_mk`, through `lean_decode_io_error`).
@[export lean_fx_io_errs] def ioErrs (n : Nat) : List IO.Error :=
  [.alreadyExists (some (toString n)) n.toUInt32 "d", .resourceBusy (n.toUInt32 + 1) (toString n),
   .noFileOrDirectory (toString n) (n.toUInt32 + 2) "d", .userError (toString n), .unexpectedEof]
-- The path is relative: `scripts/fixtures.sh` runs the dumper in its
-- fresh scratch directory, where `lom-missing` does not exist.
@[export lean_fx_io_missing] def ioMissing (_ : Unit) : IO Unit := do
  let _ ← IO.FS.Handle.mk "lom-missing/x" .read
