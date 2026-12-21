/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr
public import LeanObjectModel.Encodes

/-!
# `LeanRepr` for object types

The representations of the core object types (PLAN.md, *`LeanRepr`*).
An object value is passed as a `lean_object *` (`AbiVal.obj w`), and is
stored in a field as the same word, so `repr` is `boxed` at an `obj`
value. Each instance requires a pointer (`IsObjPtr`) where it
reads an object, and reads only the object's header tag and `m_other`,
its body and, for containers, its fields' representations. None mentions `rc`.

Domains:
- `Nat` and `Int`: a small value is `lean_box`, a big one a `ByteArray`
  holding its `BigNat` (milestone 5); the domain is the values
  `Representable` so, every value whose object fits the address space
  (`nat_dom`);
- every other object instance's domain is the values its elements'
  domains allow that are `Representable`: represented by some word in
  some heap that some byte reader `Encodes`. A list of `2 ^ 61` cells, or
  a string longer than the address space, is not. Every value a Lean
  caller can pass is (its heap is the witness), so this restricts no
  call, and it makes every domain non-vacuous (`nonvacuous`).
-/

@[expose] public section

namespace LeanObjectModel

/-- An object instance: `repr` is `boxed` at an object word. -/
@[reducible] def LeanRepr.ofBoxed {α : Type} (Dom : α → Prop) (boxed : LeanHeap → α → Nat → Prop) :
    LeanRepr α where
  Dom := Dom
  repr H x v := ∃ w, v = .obj w ∧ boxed H x w
  boxed := boxed

/-- `x` has a representation `b` in some encoded heap of the 64-bit
address space (`AddrProfile.flat`, the widest profile: an encoding in
any profile is one there). Whether it fits a target's profile is the
target's question, not the domain's. -/
def Representable {α : Type} (b : LeanHeap → α → Nat → Prop) (x : α) : Prop :=
  ∃ H rd w, Encodes .flat H rd ∧ b H x w

/-- An object instance whose domain is `extra` and representability. -/
@[reducible] def LeanRepr.ofBoxedR {α : Type} (extra : α → Prop)
    (boxed : LeanHeap → α → Nat → Prop) : LeanRepr α :=
  .ofBoxed (fun x => extra x ∧ Representable boxed x) boxed

/-- Every value in the domain of an `ofBoxedR` instance is represented in
some encoded heap. -/
theorem LeanRepr.nonvacuous {α : Type} {extra : α → Prop} {b : LeanHeap → α → Nat → Prop}
    {x : α} (h : (LeanRepr.ofBoxedR extra b).Dom x) :
    ∃ H rd v, Encodes .flat H rd ∧ (LeanRepr.ofBoxedR extra b).repr H x v :=
  let ⟨H, rd, w, hE, hb⟩ := h.2
  ⟨H, rd, .obj w, hE, w, rfl, hb⟩

/-- A constructor object at the pointer `w` (`IsObjPtr`) with tag
`tag`, object fields `fields` (`m_other` counts them) and no scalar
area. -/
def CtorAt (H : LeanHeap) (w : Nat) (tag : Nat) (fields : List Nat) : Prop :=
  IsObjPtr w ∧ ∃ hdr : ObjHdr, H w = some (hdr, .ctor fields []) ∧ hdr.tag = tag ∧
    hdr.other = fields.length

/-! ## Scalar arrays and strings -/

/-- A `ByteArray` (`lean_sarray_object` with one-byte elements). -/
def IsByteArray (H : LeanHeap) (w : Nat) (x : ByteArray) : Prop :=
  IsObjPtr w ∧ ∃ hdr cap, H w = some (hdr, .sarray cap x.data.toList) ∧
    hdr.tag = Layout.tagScalarArray ∧ hdr.elemSize = 1

instance : LeanRepr ByteArray := .ofBoxedR (fun _ => True) fun H x w => IsByteArray H w x

/-- A `FloatArray` (`lean_sarray_object` with eight-byte elements): some
binary64 encoding of each element, so a NaN element may have any sign
and payload. -/
def IsFloatArray (H : LeanHeap) (w : Nat) (x : FloatArray) : Prop :=
  IsObjPtr w ∧ ∃ hdr cap, ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
    H w = some (hdr, .sarray cap (wordBytes (ws.map UInt64.toNat))) ∧
    hdr.tag = Layout.tagScalarArray ∧ hdr.elemSize = 8

instance : LeanRepr FloatArray := .ofBoxedR (fun _ => True) fun H x w => IsFloatArray H w x

/-- A `String` (`lean_string_object`): its UTF-8 bytes, and `m_length`,
its number of characters. -/
def IsString (H : LeanHeap) (w : Nat) (s : String) : Prop :=
  IsObjPtr w ∧ ∃ hdr cap, H w = some (hdr, .string cap s.length s.toUTF8.data.toList) ∧
    hdr.tag = Layout.tagString

instance : LeanRepr String := .ofBoxedR (fun _ => True) fun H x w => IsString H w x

/-! ## Arrays -/

/-- An `Array α` (`lean_array_object`): one field word per element, each
the boxed element. Two words may be the same object. -/
def IsArray {α : Type} [LeanRepr α] (H : LeanHeap) (w : Nat) (xs : Array α) : Prop :=
  IsObjPtr w ∧ ∃ hdr cap ws, H w = some (hdr, .array cap ws) ∧ hdr.tag = Layout.tagArray ∧
    ws.length = xs.size ∧
    ∀ i (hw : i < ws.length) (hx : i < xs.size), LeanRepr.boxed H xs[i] ws[i]

instance {α : Type} [LeanRepr α] : LeanRepr (Array α) :=
  .ofBoxedR (fun xs => ∀ x ∈ xs, LeanRepr.Dom x) fun H x w => IsArray H w x

/-! ## Numbers -/

/-- The bytes of the `BigNat` of `n` (`Init.Data.Nat.Big`): its 64-bit
digits, least significant first, each little-endian, with no leading zero
digit, so `8 * digitCount n` bytes. -/
def bigNatBytes (n : Nat) : List UInt8 := leBytes (Layout.bigDigitBytes * digitCount n) n

/-- The bytes of a big `Int` (`Init.Data.Nat.BigRuntime`): the `BigNat` of
its magnitude, followed by one sign byte `1` when it is negative. -/
def bigIntBytes (i : Int) : List UInt8 :=
  bigNatBytes i.natAbs ++ if i < 0 then [1] else []

/-- A big number object at the pointer `w` holding `bytes`: a `ByteArray`
(`lean_sarray_object` with one-byte elements, tag `LeanScalarArray`)
whose `m_size` bytes are `bytes` (`Init.Data.Nat.BigRuntime`: big
numbers are reinterpreted as `ByteArray`s and back, `unsafeCast`),
at most `Big.maxBytes + 1` of them (`BigNat.size_le`): a `Nat`'s or
non-negative `Int`'s bytes are a multiple of 8, so at most
`Layout.bigMaxBytes`, and only a negative `Int`'s sign byte exceeds it. -/
def IsBigNum (H : LeanHeap) (w : Nat) (bytes : List UInt8) : Prop :=
  IsByteArray H w ⟨bytes.toArray⟩ ∧ bytes.length ≤ Layout.bigMaxBytes + 1

/-- A small `Nat`. -/
def SmallNat (n : Nat) : Prop := n ≤ Layout.maxSmallNat

instance (n : Nat) : Decidable (SmallNat n) := inferInstanceAs (Decidable (_ ≤ _))

/-- A `Nat`: `lean_box(n)` when small (`n ≤ LEAN_MAX_SMALL_NAT`), else a
big number object holding the `BigNat` of `n`: the runtime keeps a `Nat`
normalized (`NumRepr.ofBigNat`, `Init/Data/Nat/BigRuntime.lean:155-160`,
boxes a small value, and `NumRepr.Lawful` in Lean's
`tests/verif/Verif/Init/Data/Nat/BigRuntime.lean` states that the scalar
`Nat`s are exactly the small ones), so a small value is never an object
and a big one never boxed. A big one's bytes are its `BigNat`, with no
leading zero digit and no sign byte (`NumRepr.Lawful.toBig_spec`). That
an object built by the runtime holds these bytes is the trusted premise
of this representation (PLAN.md, the big-number row), checked by the
fixtures. -/
def IsNat (H : LeanHeap) (w : Nat) (n : Nat) : Prop :=
  if SmallNat n then w = box n else IsBigNum H w (bigNatBytes n)

instance : LeanRepr Nat := .ofBoxedR (fun _ => True) fun H n w => IsNat H w n

/-- A small `Int`, in `[INT_MIN, INT_MAX]` on the 64-bit target
(`LEAN_MIN_SMALL_INT`, `LEAN_MAX_SMALL_INT`). -/
def SmallInt (i : Int) : Prop := Layout.minSmallInt ≤ i ∧ i ≤ Layout.maxSmallInt

instance (i : Int) : Decidable (SmallInt i) := inferInstanceAs (Decidable (_ ∧ _))

/-- An `Int`: a small one is `lean_box((unsigned)n)` (`lean_int_to_int`,
lean.h:2109), any other a big number object holding the `BigNat` of its
magnitude, then a sign byte `1` when negative (`NumRepr.ofIntMag`,
`Init/Data/Nat/BigRuntime.lean:170-177`, boxes a value in the small range,
`NumRepr.Lawful.intToBig_spec` and `ofIntBytes_eq`). So a non-negative
big `Int` below `2 ^ 63` is an object, though the `Nat` of the same
value is boxed. The trusted premise is as for `IsNat`. -/
def IsInt (H : LeanHeap) (w : Nat) (i : Int) : Prop :=
  if SmallInt i then w = box (i % 2 ^ 32).toNat else IsBigNum H w (bigIntBytes i)

instance : LeanRepr Int := .ofBoxedR (fun _ => True) fun H i w => IsInt H w i

/-! ## Inductive types of the core library

These follow the compiler's constructor layout for types with no scalar
fields: a nullary constructor is `lean_box(cidx)`, and a constructor with
fields is an object with tag `cidx` whose fields are the boxed arguments,
since each type here is polymorphic in them. -/

instance {α : Type} [LeanRepr α] : LeanRepr (Option α) :=
  .ofBoxedR (fun o => ∀ x, o = some x → LeanRepr.Dom x) fun H o w =>
    match o with
    | none => w = box 0
    | some x => ∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H x f

instance {α β : Type} [LeanRepr α] [LeanRepr β] : LeanRepr (α × β) :=
  .ofBoxedR (fun p => LeanRepr.Dom p.1 ∧ LeanRepr.Dom p.2) fun H p w =>
    ∃ f g, CtorAt H w 0 [f, g] ∧ LeanRepr.boxed H p.1 f ∧ LeanRepr.boxed H p.2 g

instance {α β : Type} [LeanRepr α] [LeanRepr β] : LeanRepr (α ⊕ β) :=
  .ofBoxedR (fun s => match s with | .inl a => LeanRepr.Dom a | .inr b => LeanRepr.Dom b)
    fun H s w => match s with
      | .inl a => ∃ f, CtorAt H w 0 [f] ∧ LeanRepr.boxed H a f
      | .inr b => ∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H b f

instance {ε α : Type} [LeanRepr ε] [LeanRepr α] : LeanRepr (Except ε α) :=
  .ofBoxedR (fun e => match e with | .error x => LeanRepr.Dom x | .ok a => LeanRepr.Dom a)
    fun H e w => match e with
      | .error x => ∃ f, CtorAt H w 0 [f] ∧ LeanRepr.boxed H x f
      | .ok a => ∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H a f

/-- A `List α`: `lean_box(0)` for `[]`, and a tag-1 object with the boxed
head and the tail for `x :: xs`. -/
def IsList {α : Type} [LeanRepr α] (H : LeanHeap) (w : Nat) : List α → Prop
  | [] => w = box 0
  | x :: xs => ∃ f t, CtorAt H w 1 [f, t] ∧ LeanRepr.boxed H x f ∧ IsList H t xs

instance {α : Type} [LeanRepr α] : LeanRepr (List α) :=
  .ofBoxedR (fun xs => ∀ x ∈ xs, LeanRepr.Dom x) fun H x w => IsList H w x

/-! ## Basic facts -/

theorem LeanRepr.repr_obj {α : Type} {Dom : α → Prop} {b : LeanHeap → α → Nat → Prop}
    {H : LeanHeap} {x : α} {w : Nat} :
    (LeanRepr.ofBoxed Dom b).repr H x (.obj w) ↔ b H x w :=
  ⟨fun ⟨_, h, hb⟩ => by cases h; exact hb, fun h => ⟨w, rfl, h⟩⟩

theorem IsNat.small {H : LeanHeap} {w n : Nat} (h : SmallNat n) : IsNat H w n ↔ w = box n := by
  simp [IsNat, h]

theorem IsNat.big {H : LeanHeap} {w n : Nat} (h : ¬ SmallNat n) :
    IsNat H w n ↔ IsBigNum H w (bigNatBytes n) := by
  simp [IsNat, h]

/-- A small `Nat`'s word is `2 * n + 1`, with no wrapping. -/
theorem box_smallNat {n : Nat} (h : n ≤ Layout.maxSmallNat) : box n = 2 * n + 1 :=
  box_of_lt (by have : n ≤ 2 ^ 63 - 1 := h; omega)

/-- A small `Int`'s word is `2 * ((unsigned)i) + 1`, with no wrapping. -/
theorem box_smallInt (i : Int) : box (i % 2 ^ 32).toNat = 2 * (i % 2 ^ 32).toNat + 1 :=
  box_of_lt (by omega)

end LeanObjectModel
