/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Heap

/-!
# `LeanRepr`: how Lean values are represented

`LeanRepr α` says how a value of `α` is passed across the C ABI (`repr`,
the unboxed form an extern's parameter or result has) and how it is
stored in an object field (`boxed`, a `lean_object *` word), each
relative to a heap. Representation facts only read the heap, never
mention `rc`, and do not separate: two arguments may be the same object.

`Dom` is the instance's value domain. A spec over a partial domain must
restrict its arguments to it (PLAN.md, *`LeanRepr`*).

This file has the class and the scalar instances (milestone 1). The
scalar instances read no heap (`LeanRepr.HeapIndep`), which is all a
scalar call needs. Object instances are in `LeanFFICore.Repr.Objects`.
-/

@[expose] public section

namespace LeanFFI

/-- How values of `α` are represented. -/
class LeanRepr (α : Type) where
  /-- The values this instance represents. -/
  Dom : α → Prop := fun _ => True
  /-- `repr H x v`: the ABI value `v` represents `x` in the heap `H`. -/
  repr : LeanHeap → α → AbiVal → Prop
  /-- `boxed H x w`: the field word `w` represents `x` in the heap `H`. -/
  boxed : LeanHeap → α → Nat → Prop

namespace LeanRepr

/-- The representation reads no heap: a scalar passed unboxed. -/
def HeapIndep (α : Type) [LeanRepr α] : Prop :=
  ∀ (H H' : LeanHeap) (x : α) (v : AbiVal), repr H x v ↔ repr H' x v

end LeanRepr

/-- A constructor object with no object fields whose scalar area holds
exactly `bytes`: how `lean_box_uint64`, `lean_box_usize`,
`lean_box_float` and `lean_box_float32` box a value (`lean_alloc_ctor(0,
0, n)`, lean.h:3247-3281). The word is a pointer, not a tagged scalar,
and `m_other`, which `lean_ctor_scalar_cptr` uses to find the bytes, is
zero. -/
def BoxedBytes (H : LeanHeap) (w : Nat) (bytes : List UInt8) : Prop :=
  ¬ IsScalar w ∧ ∃ hdr : ObjHdr, H w = some (hdr, .ctor [] bytes) ∧ hdr.tag = 0 ∧ hdr.other = 0

/-! ## Scalar instances

On the 64-bit target, values of at most 32 bits are boxed as `lean_box`
(`lean_box_uint32`, lean.h:3225), and 64-bit values are boxed in a
constructor object. The signed types `IntN` are passed as `uintN_t`,
their two's-complement bits. -/

instance : LeanRepr UInt8 where
  repr _ x v := v = .u8 x
  boxed _ x w := w = box x.toNat

instance : LeanRepr UInt16 where
  repr _ x v := v = .u16 x
  boxed _ x w := w = box x.toNat

instance : LeanRepr UInt32 where
  repr _ x v := v = .u32 x
  boxed _ x w := w = box x.toNat

instance : LeanRepr UInt64 where
  repr _ x v := v = .u64 x
  boxed H x w := BoxedBytes H w (leBytes 8 x.toNat)

/-- `USize` is `size_t`, 64 bits on the target. -/
instance : LeanRepr USize where
  repr _ x v := v = .u64 (UInt64.ofNat x.toNat)
  boxed H x w := BoxedBytes H w (leBytes 8 x.toNat)

instance : LeanRepr Int8 where
  repr _ x v := v = .u8 x.toUInt8
  boxed _ x w := w = box x.toUInt8.toNat

instance : LeanRepr Int16 where
  repr _ x v := v = .u16 x.toUInt16
  boxed _ x w := w = box x.toUInt16.toNat

instance : LeanRepr Int32 where
  repr _ x v := v = .u32 x.toUInt32
  boxed _ x w := w = box x.toUInt32.toNat

instance : LeanRepr Int64 where
  repr _ x v := v = .u64 x.toUInt64
  boxed H x w := BoxedBytes H w (leBytes 8 x.toUInt64.toNat)

instance : LeanRepr ISize where
  repr _ x v := v = .u64 (UInt64.ofNat x.toUSize.toNat)
  boxed H x w := BoxedBytes H w (leBytes 8 x.toUSize.toNat)

/-- `Bool` is a `uint8_t`, 0 or 1; boxed, `lean_box(0)` or `lean_box(1)`. -/
instance : LeanRepr Bool where
  repr _ b v := v = .u8 (if b then 1 else 0)
  boxed _ b w := w = box (if b then 1 else 0)

/-- `Char` is a `uint32_t`, its code point. -/
instance : LeanRepr Char where
  repr _ c v := v = .u32 c.val
  boxed _ c w := w = box c.val.toNat

/-- `Float` is a `double`. Any binary64 encoding of the value may be
passed, in particular a NaN with any sign and payload. -/
instance : LeanRepr Float where
  repr _ x v := ∃ bits : UInt64, Float.ofBits bits = x ∧ v = .f64 bits
  boxed H x w := ∃ bits : UInt64, Float.ofBits bits = x ∧ BoxedBytes H w (leBytes 8 bits.toNat)

/-- `Float32` is a `float`, with any binary32 encoding of the value. -/
instance : LeanRepr Float32 where
  repr _ x v := ∃ bits : UInt32, Float32.ofBits bits = x ∧ v = .f32 bits
  boxed H x w := ∃ bits : UInt32, Float32.ofBits bits = x ∧ BoxedBytes H w (leBytes 4 bits.toNat)

/-- `Unit` is the object `lean_box(0)`. -/
instance : LeanRepr Unit where
  repr _ _ v := v = .obj (box 0)
  boxed _ _ w := w = box 0

/-! ## Heap independence of the scalar instances -/

theorem heapIndep_uint8 : LeanRepr.HeapIndep UInt8 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_uint16 : LeanRepr.HeapIndep UInt16 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_uint32 : LeanRepr.HeapIndep UInt32 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_uint64 : LeanRepr.HeapIndep UInt64 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_usize : LeanRepr.HeapIndep USize := fun _ _ _ _ => Iff.rfl
theorem heapIndep_int8 : LeanRepr.HeapIndep Int8 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_int16 : LeanRepr.HeapIndep Int16 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_int32 : LeanRepr.HeapIndep Int32 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_int64 : LeanRepr.HeapIndep Int64 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_isize : LeanRepr.HeapIndep ISize := fun _ _ _ _ => Iff.rfl
theorem heapIndep_bool : LeanRepr.HeapIndep Bool := fun _ _ _ _ => Iff.rfl
theorem heapIndep_char : LeanRepr.HeapIndep Char := fun _ _ _ _ => Iff.rfl
theorem heapIndep_float : LeanRepr.HeapIndep Float := fun _ _ _ _ => Iff.rfl
theorem heapIndep_float32 : LeanRepr.HeapIndep Float32 := fun _ _ _ _ => Iff.rfl
theorem heapIndep_unit : LeanRepr.HeapIndep Unit := fun _ _ _ _ => Iff.rfl

/-! ## Non-vacuity: every scalar has a representation, in the empty heap -/

theorem repr_exists_uint8 (x : UInt8) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_uint16 (x : UInt16) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_uint32 (x : UInt32) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_uint64 (x : UInt64) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_usize (x : USize) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_int8 (x : Int8) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_int16 (x : Int16) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_int32 (x : Int32) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_int64 (x : Int64) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_isize (x : ISize) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_bool (x : Bool) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
theorem repr_exists_char (x : Char) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩
/-- Every `Float` that is the value of some bit pattern has a
representation. That every `Float` is one (`Float.ofBits (Float.toBits x)
= x` for Lean's model) is not yet proved here; see `STATUS.md`. -/
theorem repr_exists_float (b : UInt64) : ∃ v, LeanRepr.repr .empty (Float.ofBits b) v :=
  ⟨_, b, rfl, rfl⟩
theorem repr_exists_float32 (b : UInt32) : ∃ v, LeanRepr.repr .empty (Float32.ofBits b) v :=
  ⟨_, b, rfl, rfl⟩
theorem repr_exists_unit (x : Unit) : ∃ v, LeanRepr.repr .empty x v := ⟨_, rfl⟩

/-- The integer scalar representations are functions of the value: an
extern receives exactly one ABI value for each. -/
theorem repr_uint64_unique {H : LeanHeap} {x : UInt64} {v v' : AbiVal}
    (h : LeanRepr.repr H x v) (h' : LeanRepr.repr H x v') : v = v' := h.trans h'.symm

end LeanFFI
