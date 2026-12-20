/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

/-!
# Layout constants of `lean.h`

The constants of the pinned toolchain's `include/lean/lean.h`
(`leanprover/lean4:v4.38.0-rc1`) on the 64-bit target, as plain definitions.
This package states them; kim-em/lean-c-ffi-proofs proves each one from the frontend's
layout of `lean.h` (its PLAN.md, *Layouts proved*). Line numbers refer
to that `lean.h`.
-/

@[expose] public section

namespace LeanObjectModel.Layout

/-! ## Object tags (lean.h:127-139) -/

/-- `LeanMaxCtorTag`: constructor objects have tags `0 ..= 243`. -/
def maxCtorTag : Nat := 243
def tagPromise : Nat := 244
def tagClosure : Nat := 245
def tagArray : Nat := 246
def tagStructArray : Nat := 247
def tagScalarArray : Nat := 248
def tagString : Nat := 249
-- 250 is unused in v4.38.0-rc1 (formerly `LeanMPZ`, lean.h:134): big
-- numbers are scalar arrays.
def tagThunk : Nat := 251
def tagTask : Nat := 252
def tagRef : Nat := 253
def tagExternal : Nat := 254
def tagReserved : Nat := 255

/-- `LEAN_MAX_CTOR_NUM_OBJS` (lean.h:142). -/
def maxCtorNumObjs : Nat := 255
/-- `LEAN_MAX_CTOR_SCALARS_SIZE` (lean.h:143). -/
def maxCtorScalarsSize : Nat := 1023

/-! ## The header, `lean_object` (lean.h:188-193)

`int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8;`.
Under the SysV ABI the three bit-fields share the 32-bit unit at offset
4, allocated from its low bits, so on a little-endian target `m_cs_sz`
is bytes 4-5, `m_other` byte 6 and `m_tag` byte 7. -/

def hdrSize : Nat := 8
def offRc : Nat := 0
def offCsSz : Nat := 4
def offOther : Nat := 6
def offTag : Nat := 7

/-! ## Object bodies -/

/-- `lean_ctor_object`: `m_objs` follows the header. -/
def ctorObjsOff : Nat := 8
/-- `lean_array_object`, `lean_sarray_object`, `lean_string_object`:
`m_size` and `m_capacity` follow the header. -/
def offSize : Nat := 8
def offCapacity : Nat := 16
/-- `lean_array_object.m_data` and `lean_sarray_object.m_data`. -/
def arrayDataOff : Nat := 24
def sarrayDataOff : Nat := 24
/-- `lean_string_object.m_length`, the number of characters. -/
def offLength : Nat := 24
/-- `lean_string_object.m_data`. -/
def stringDataOff : Nat := 32

/-- `lean_closure_object` (lean.h:260-266): `m_fun` follows the header,
then the 16-bit `m_arity` and `m_num_fixed`, padding, and `m_objs`. -/
def offFun : Nat := 8
def offArity : Nat := 16
def offNumFixed : Nat := 18
def closureObjsOff : Nat := 24
/-- `LEAN_CLOSURE_MAX_ARGS` (lean.h:48): `lean_apply_*` passes at most
this many arguments in registers; a function of larger arity takes them
as an array (`apply.cpp`). -/
def closureMaxArgs : Nat := 16

/-- The digits of a big number (`Init.Data.Nat.Big`): a `BigNat` is the
`ByteArray` of its 64-bit digits, little-endian, so a digit is 8 bytes. -/
def bigDigitBytes : Nat := 8

/-- The largest byte size of a `BigNat`'s magnitude on the 64-bit target,
`Big.maxBytes` (Init/Data/Nat/Big/Basic.lean:50-51); a `BigNat`'s bytes
are at most one more, the sign byte of a negative big `Int`
(`BigNat.size_le`, 72). -/
def bigMaxBytes : Nat := 2 ^ 60

/-- `LEAN_LINEAR_MARK_MASK` (lean.h:258), the linearity marker in
`m_other` of arrays, scalar arrays and strings. -/
def linearMarkMask : Nat := 0x80

/-- `LEAN_OBJECT_SIZE_DELTA` (lean.h:49): object sizes and addresses are
multiples of 8. -/
def objectSizeDelta : Nat := 8
/-- `LEAN_MAX_SMALL_OBJECT_SIZE` (lean.h:50). -/
def maxSmallObjectSize : Nat := 4096

/-! ## Scalars and counts -/

/-- `LEAN_MAX_SMALL_NAT`, `SIZE_MAX >> 1` (lean.h:1851). -/
def maxSmallNat : Nat := 2 ^ 63 - 1
/-- `LEAN_MAX_SMALL_INT` on a 64-bit target, `INT_MAX` (lean.h:2087). -/
def maxSmallInt : Int := 2 ^ 31 - 1
/-- `LEAN_MIN_SMALL_INT` on a 64-bit target, `INT_MIN` (lean.h:2088). -/
def minSmallInt : Int := -2 ^ 31

/-- `INT_MIN`, the least `m_rc`. -/
def intMin : Int := -2 ^ 31
/-- `INT_MAX`. -/
def intMax : Int := 2 ^ 31 - 1
/-- `LEAN_RC_STICKY`, `INT_MIN + 0x10000000` (lean.h:679): at or below
it, increments stop as well. -/
def rcSticky : Int := intMin + 0x10000000
/-- `LEAN_RC_STICKY_DROP`, `INT_MIN + 0x20000000` (lean.h:680): at or
below it, decrements stop adjusting the count. -/
def rcStickyDrop : Int := intMin + 0x20000000
/-- `LEAN_RC_INC_MAX` (lean.h:707). -/
def rcIncMax : Nat := 0x10000
/-- `LEAN_RC_STUCK_ST`, `INT_MIN + LEAN_RC_INC_MAX` (lean.h:716): an
overflowed single-threaded count lands at or below it. -/
def rcStuckSt : Int := intMin + rcIncMax

/-- `MI_SMALL_SIZE_MAX`, `MI_SMALL_WSIZE_MAX * sizeof(size_t)`, 128
words (mimalloc.h:123-124; v4.37.0's mimalloc used `sizeof(void*)`, the
same on the 64-bit target): the largest size
`lean_alloc_small_object_core` takes. -/
def miSmallSizeMax : Nat := 1024

end LeanObjectModel.Layout
