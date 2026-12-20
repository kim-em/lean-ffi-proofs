/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.DeriveTypes
import LeanObjectModelTests.DeriveModule

/-! Tests of `deriving LeanRepr` (`LeanObjectModelTests.DeriveTypes`) on small heaps. -/

namespace LeanObjectModelTests.Derive

open LeanObjectModel LeanObjectModelDeriveTypes

/-- A heap of the given objects. -/
def heap (os : List (Nat × Obj)) : LeanHeap := fun a => os.lookup a

/-- A live single-threaded header for a constructor with `n` object fields
and `s` scalar bytes. -/
def hdr (tag n s : Nat) : ObjHdr := ⟨1, align8 (8 + 8 * n + s), n, tag⟩

/-! ## Enumerations: passed as `uint8_t`, boxed as `lean_box(cidx)` -/

theorem repr_blue : LeanRepr.repr .empty Color.blue (.u8 2) := rfl
theorem boxed_green : LeanRepr.boxed .empty Color.green (box 1) := rfl
theorem not_repr_red_u32 : ¬ LeanRepr.repr .empty Color.red (.u32 0) := nofun
#guard decide (LeanRepr.repr .empty Color.green (.u8 1))
#guard !decide (LeanRepr.repr .empty Color.green (.u8 2))

/-! ## Trivial structures are their field -/

theorem repr_meters : LeanRepr.repr .empty (⟨5, by decide⟩ : Meters) (.u64 5) := rfl
#guard decide (LeanRepr.boxed (heap [(0x1000, (hdr 0 0 8, .ctor [] (leBytes 8 5)))])
  (⟨5, by decide⟩ : Meters) 0x1000)

/-! ## Nullary and non-nullary constructors

`Shape.rect w h area c`: no object fields; the `usize` word, then `w` and
`h` (two bytes each) and the enumeration `c` (one byte): 13 bytes. -/

def rectBytes (w h area c : Nat) : List UInt8 := leBytes 8 area ++ leBytes 2 w ++ leBytes 2 h ++ [UInt8.ofNat c]

def shapeHeap : LeanHeap := heap [
  (0x1000, (hdr 2 0 13, .ctor [] (rectBytes 3 4 7 2))),
  (0x2000, (hdr 1 1 4, .ctor [box 9] (leBytes 4 0x01020304))),
  (0x3000, (hdr 3 0 12, .ctor [] (leBytes 8 1 ++ leBytes 4 0x3fc00000)))]

theorem boxed_empty : LeanRepr.boxed shapeHeap (Shape.empty : Shape Nat) (box 0) := rfl
#guard decide (LeanRepr.boxed shapeHeap (Shape.rect 3 4 7 .blue : Shape Nat) 0x1000)
#guard !decide (LeanRepr.boxed shapeHeap (Shape.rect 3 4 7 .green : Shape Nat) 0x1000)
#guard !decide (LeanRepr.boxed shapeHeap (Shape.rect 4 3 7 .blue : Shape Nat) 0x1000)
#guard !decide (LeanRepr.boxed shapeHeap (Shape.empty : Shape Nat) 0x1000)
#guard decide (LeanRepr.boxed shapeHeap (Shape.circle 0x01020304 (9 : Nat)) 0x2000)
#guard !decide (LeanRepr.boxed shapeHeap (Shape.circle 0x01020304 (8 : Nat)) 0x2000)
-- A type parameter instantiated at a scalar is boxed: `lean_box(9)` is the `UInt8` 9.
#guard decide (LeanRepr.boxed shapeHeap (Shape.circle 0x01020304 (9 : UInt8)) 0x2000)
#guard decide (LeanRepr.boxed shapeHeap (Shape.big 1 (Float32.ofBits 0x3fc00000) : Shape Nat) 0x3000)
#guard decide (LeanRepr.repr shapeHeap (Shape.big 1 (Float32.ofBits 0x3fc00000) : Shape Nat) (.obj 0x3000))
-- The scalar area is exactly `8 * usize + ssize` bytes, not its rounding.
#guard !decide (LeanRepr.boxed (heap [(0x1000, (hdr 2 0 16, .ctor [] (rectBytes 3 4 7 2 ++ [0, 0, 0])))])
  (Shape.rect 3 4 7 .blue : Shape Nat) 0x1000)

/-- The kernel decides it too (for fields without `USize`, whose
`toNat` the kernel does not reduce). -/
theorem boxed_circle : LeanRepr.boxed shapeHeap (Shape.circle 0x01020304 (9 : Nat)) 0x2000 := by
  decide

/-- The model's object for `rect` is well formed, with `m_cs_sz` the
rounded size `lean_alloc_ctor` allocates (8 + 13, to 24). -/
theorem rect_wf : Obj.WF (hdr 2 0 13, .ctor [] (rectBytes 3 4 7 2)) ∧ (hdr 2 0 13).csSz = 24 := by
  decide

/-! ## A structure with object, `usize` and scalar fields

`Rec`: object fields `name` and `n`; then `count` (the `usize` word), and
the scalars by decreasing size: `big` at 8, `ratio` at 16, `ch` at 24,
`half` at 28, `small` at 30, `flag` at 31. -/

def recBytes : List UInt8 :=
  leBytes 8 77 ++ leBytes 8 0xdeadbeefcafebabe ++ leBytes 8 0x3ff8000000000000 ++
    leBytes 4 0xe9 ++ leBytes 2 0x1234 ++ [200, 1]

def recHeap : LeanHeap := heap [
  (0x1000, (hdr 0 2 32, .ctor [0x2000, box 5] recBytes)),
  (0x2000, (⟨1, 0, 0, Layout.tagString⟩, .string 3 2 "ab".toUTF8.data.toList))]

def recVal (flag : Bool) : Rec :=
  { name := "ab", small := 200, big := 0xdeadbeefcafebabe, ratio := Float.ofBits 0x3ff8000000000000,
    count := 77, flag, ch := 'é', half := 0x1234, n := 5, pos := by omega }

#guard decide (LeanRepr.boxed recHeap (recVal true) 0x1000)
#guard !decide (LeanRepr.boxed recHeap (recVal false) 0x1000)
#guard !decide (LeanRepr.boxed recHeap { recVal true with name := "ac" } 0x1000)
#guard !decide (LeanRepr.boxed recHeap { recVal true with count := 78 } 0x1000)
#guard !decide (LeanRepr.boxed recHeap { recVal true with ch := 'e' } 0x1000)
#guard decide (Obj.WF (hdr 0 2 32, .ctor [0x2000, box 5] recBytes))

/-! ## A recursive type -/

def treeHeap : LeanHeap := heap [
  (0x1000, (hdr 1 2 4, .ctor [0x2000, 0x3000] (leBytes 4 9))),
  (0x2000, (hdr 0 0 1, .ctor [] [1])),
  (0x3000, (hdr 0 0 1, .ctor [] [2]))]

#guard decide (LeanRepr.boxed treeHeap (Tree.node (.leaf 1) 9 (.leaf 2)) 0x1000)
#guard !decide (LeanRepr.boxed treeHeap (Tree.node (.leaf 2) 9 (.leaf 1)) 0x1000)
#guard !decide (LeanRepr.boxed treeHeap (Tree.leaf 1) 0x1000)

/-! ## Rejected types -/

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} : UInt8 → Vec n → Vec (n + 1)

/-- error: deriving LeanRepr: `LeanObjectModelTests.Derive.Vec` is an indexed family, which is not supported -/
#guard_msgs in deriving instance LeanRepr for Vec

mutual
inductive Even where
  | zero
  | succ : Odd → Even
inductive Odd where
  | succ : Even → Odd
end

/-- error: deriving LeanRepr: `LeanObjectModelTests.Derive.Even` is mutual, which is not supported -/
#guard_msgs in deriving instance LeanRepr for Even

inductive Rose where
  | node : List Rose → Rose

/-- error: deriving LeanRepr: `LeanObjectModelTests.Derive.Rose` is nested, which is not supported -/
#guard_msgs in deriving instance LeanRepr for Rose

structure Big (α : Type 1) where
  x : α

/-- error: deriving LeanRepr: `LeanObjectModelTests.Derive.Big` is not in `Type` -/
#guard_msgs in deriving instance LeanRepr for Big

/-- error: deriving LeanRepr: `LeanObjectModelTests.Derive.Empty'` has no constructors, so no values to represent -/
#guard_msgs in
inductive Empty' : Type
  deriving LeanRepr

/-- A type family on a value: `Family true` is `UInt64`, `Family false` `UInt8`. -/
abbrev Family : Bool → Type
  | true => UInt64
  | false => UInt8

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.W` is a single-field structure whose field type is headed by `LeanObjectModelTests.Derive.Family`, which is not an inductive type, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  Family b
-/
#guard_msgs in
structure W (b : Bool) where
  x : Family b
  deriving LeanRepr

/-! ## Single-field structures

A wrapper is accepted only when its field type, as written, is a builtin
scalar or an applied inductive type; its representation is its field's.
Everything else is rejected, with usable field instances in place. -/

/-- A list, whatever its parameter: an object. -/
structure WList (α : Type) where
  x : List α
  deriving LeanRepr

#guard decide (LeanRepr.repr (heap [(0x1000, (hdr 1 2 0, .ctor [box 3, box 0] []))])
  (⟨[3]⟩ : WList Nat) (.obj 0x1000))
#guard !decide (LeanRepr.repr (heap [(0x1000, (hdr 1 2 0, .ctor [box 3, box 0] []))])
  (⟨[4]⟩ : WList Nat) (.obj 0x1000))

/-- A wrapper of a wrapper of a scalar: the scalar. -/
structure WMeters where
  m : Meters
  deriving LeanRepr

theorem wmeters_u64 : LeanRepr.repr .empty (⟨⟨5, by decide⟩⟩ : WMeters) (.u64 5) := rfl

/-- `UInt64` behind a definition with an unused argument. -/
def NoDep (_ : Prop) : Type := UInt64

instance (p : Prop) : LeanRepr (NoDep p) := inferInstanceAs (LeanRepr UInt64)
instance (p : Prop) : LeanReprDec (NoDep p) := inferInstanceAs (LeanReprDec UInt64)

structure NoDepW where
  p : Prop
  x : NoDep p

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.NoDepW` is a single-field structure whose field type is headed by `LeanObjectModelTests.Derive.NoDep`, which is not an inductive type, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  NoDep p
-/
#guard_msgs in deriving instance LeanRepr for NoDepW

/-- A field type that transports `UInt64` along an erased proof. -/
structure DepWrap where
  p : Prop
  h : True = p
  x : @Eq.rec Prop True (fun _ _ => Type) UInt64 p h

instance (p : Prop) (h : True = p) : LeanRepr (@Eq.rec Prop True (fun _ _ => Type) UInt64 p h) :=
  match p, h with | _, rfl => inferInstanceAs (LeanRepr UInt64)

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.DepWrap` is a single-field structure whose field type is headed by `Eq.rec`, which is not an inductive type, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  h ▸ UInt64
-/
#guard_msgs in deriving instance LeanRepr for DepWrap

/-- The same along a proposition mentioning a parameter. -/
structure NW (α : Type) where
  h : Nonempty (UInt64 → Unit) = Nonempty (α → Unit)
  x : @Eq.rec Prop (Nonempty (UInt64 → Unit)) (fun _ _ => Type) UInt64 (Nonempty (α → Unit)) h

instance (q : Prop) (h : Nonempty (UInt64 → Unit) = q) :
    LeanRepr (@Eq.rec Prop (Nonempty (UInt64 → Unit)) (fun _ _ => Type) UInt64 q h) :=
  match q, h with | _, rfl => inferInstanceAs (LeanRepr UInt64)

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.NW` is a single-field structure whose field type is headed by `Eq.rec`, which is not an inductive type, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  h ▸ UInt64
-/
#guard_msgs in deriving instance LeanRepr for NW

/-- A bare parameter, and a wrapper of it. -/
structure Wrap (α : Type) where
  x : α

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.Wrap` is a single-field structure whose field type is not headed by a type constant, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  α
-/
#guard_msgs in deriving instance LeanRepr for Wrap

structure W2 (α : Type) where
  x : Wrap α

/--
error: deriving LeanRepr: `LeanObjectModelTests.Derive.W2` is a single-field structure whose field type is not headed by a type constant, so the compiler may pass it differently in different contexts; only builtin scalar types and applied inductive types are accepted (unfold an alias by hand). The field type:
  α
-/
#guard_msgs in deriving instance LeanRepr for W2

/-! ## Recursion through a reducible alias, and phantom parameters -/

abbrev Alias (α : Type) := α

inductive ATree where
  | leaf
  | node (l : Alias ATree) (v : UInt8)
  deriving LeanRepr

#guard decide (LeanRepr.boxed (heap [(0x1000, (hdr 1 1 1, .ctor [box 0] [7]))]) (ATree.node .leaf 7) 0x1000)

/-- A phantom parameter needs no instance. -/
structure Marker (α : Type) where
  n : UInt32
  deriving LeanRepr

inductive Tagged (α : Type) where
  | a (n : UInt32)
  | b (s : String)
  deriving LeanRepr

theorem marker_repr : LeanRepr.repr .empty (⟨3⟩ : Marker (Nat → Nat)) (.u32 3) := rfl
#guard decide (LeanRepr.boxed (heap [(0x1000, (hdr 0 0 4, .ctor [] (leBytes 4 3)))])
  (Tagged.a 3 : Tagged (Nat → Nat)) 0x1000)

end LeanObjectModelTests.Derive

/-! The definitions derived in a module unfold here. -/

theorem pair_unfolds (H : LeanObjectModel.LeanHeap) (x : LeanObjectModelTests.DeriveModule.Pair) (w : Nat) :
    LeanObjectModel.LeanRepr.boxed H x w ↔ LeanObjectModelTests.DeriveModule.Pair.leanBoxed H x w := Iff.rfl

theorem mode_off : LeanObjectModel.LeanRepr.boxed .empty LeanObjectModelTests.DeriveModule.Mode.off (LeanObjectModel.box 0) := rfl
