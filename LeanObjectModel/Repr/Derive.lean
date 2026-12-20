/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Decide

/-!
# The vocabulary of derived representations

`deriving LeanRepr` (the handler is in `derive/LeanObjectModelDerive.lean`, and
is not trusted) writes, for each user inductive, definitions in these
terms, with the numbers of the compiler's constructor layout
(`Lean.Compiler.LCNF.getCtorLayout`) as literals. Those generated
definitions, in the user's module, are the trusted layout statements;
this file says what their words mean.

A constructor object with object fields and a scalar area
(`lean_alloc_ctor(cidx, size, sizeof(size_t)*usize + ssize)`, as `EmitC`
allocates it) holds its `size` object fields as words, then the scalar
area: its `usize` fields, one 8-byte word each, then its other scalars at
their layout offsets. A scalar field holds the bytes of the C value that
an extern would receive for it (`lean_ctor_set_uint8` and friends), so
it is stated through the field type's `LeanRepr.repr`.

`repr` describes a value at the boundary of a declared entry point: an
`@[export]` function's parameters and result, or an `@[extern]`
declaration's. Entry points the optimizer generates (`___redArg`
helpers, specializations, `_boxed` wrappers) may pass the same value by
another convention, and are out of scope. `boxed` describes the value
stored in an object field, which every entry point agrees on.
-/

@[expose] public section

namespace LeanObjectModel

/-- The C types of scalar fields: a constructor layout's `uint8` ...
`uint64`, `float32` and `float`, and a `usize` field (`u64`, on the
64-bit target). -/
inductive ScalarKind where
  | u8 | u16 | u32 | u64 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

/-- The bytes a scalar of each kind occupies. -/
def ScalarKind.size : ScalarKind → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8
  | .f32 => 4
  | .f64 => 8

/-- The ABI value of a scalar of kind `k` whose little-endian bytes have
the value `n`. -/
def ScalarKind.abiVal : ScalarKind → Nat → AbiVal
  | .u8, n => .u8 (UInt8.ofNat n)
  | .u16, n => .u16 (UInt16.ofNat n)
  | .u32, n => .u32 (UInt32.ofNat n)
  | .u64, n => .u64 (UInt64.ofNat n)
  | .f32, n => .f32 (UInt32.ofNat n)
  | .f64, n => .f64 (UInt64.ofNat n)

/-- The scalar of kind `k` at byte offset `off` of the scalar area `sc`
(offsets count from the end of the object fields, so a `usize` field
`j` is at `8 * j` and the other scalars follow the `usize` words). -/
def scalarField (k : ScalarKind) (sc : List UInt8) (off : Nat) : AbiVal :=
  k.abiVal (ofLeBytes ((sc.drop off).take k.size))

/-- A constructor object at the pointer `w` (`IsObjPtr`) with tag `tag`,
`numObjs` object fields (`m_other`) and a scalar area of exactly
`scSize` bytes, whose fields `objs` and scalar area `sc` satisfy `P`.
`scSize` is the size `lean_alloc_ctor` is asked for, `8 * usize +
ssize`; the object occupies it rounded up to a word (`Obj.extent`). -/
def CtorObjAt (H : LeanHeap) (w tag numObjs scSize : Nat) (P : List Nat → List UInt8 → Prop) :
    Prop :=
  IsObjPtr w ∧ ∃ hdr objs sc, H w = some (hdr, .ctor objs sc) ∧ hdr.tag = tag ∧
    hdr.other = numObjs ∧ objs.length = numObjs ∧ sc.length = scSize ∧ P objs sc

/-- The object is a constructor of that shape satisfying `P`. -/
def QCtorObj (tag numObjs scSize : Nat) (P : List Nat → List UInt8 → Prop) : Obj → Prop
  | (hdr, .ctor objs sc) => hdr.tag = tag ∧ hdr.other = numObjs ∧ objs.length = numObjs ∧
      sc.length = scSize ∧ P objs sc
  | _ => False

instance (tag numObjs scSize : Nat) (P : List Nat → List UInt8 → Prop)
    [∀ objs sc, Decidable (P objs sc)] : DecidablePred (QCtorObj tag numObjs scSize P) :=
  fun o => match o with
  | (_, .ctor ..) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .array ..) | (_, .sarray ..) | (_, .string ..) | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem ctorObjAt_iff {H : LeanHeap} {w tag numObjs scSize : Nat}
    {P : List Nat → List UInt8 → Prop} :
    CtorObjAt H w tag numObjs scSize P ↔
      IsObjPtr w ∧ ∃ o, H w = some o ∧ QCtorObj tag numObjs scSize P o := by
  constructor
  · rintro ⟨hs, hdr, objs, sc, hH, h⟩; exact ⟨hs, _, hH, h⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .ctor objs sc, h => exact ⟨hs, hdr, objs, sc, hH, h⟩

instance (H : LeanHeap) (w tag numObjs scSize : Nat) (P : List Nat → List UInt8 → Prop)
    [∀ objs sc, Decidable (P objs sc)] : Decidable (CtorObjAt H w tag numObjs scSize P) :=
  decidable_of_iff _ ctorObjAt_iff.symm

end LeanObjectModel
