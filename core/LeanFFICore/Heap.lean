/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Basic
public import LeanFFICore.Layout

/-!
# The heap model (decision Q-H a)

A Lean heap maps addresses to objects: a header (`ObjHdr`) and a body
(`ObjBody`). Constructor objects, arrays, scalar arrays and strings have
transparent bodies. Big numbers, closures, thunks, tasks, refs and
external objects have opaque bodies, which still list their outgoing
references, so the RC discipline sees every edge. Promises are not
modelled (PLAN.md, *The heap model*).

`LeanHeap` holds only initialised objects. How it relates to bytes is
`Encodes` (`LeanFFICore.Encodes`).
-/

@[expose] public section

namespace LeanFFI

/-- The object header, `lean_object` (lean.h:179-184). `rc` is the signed
32-bit `m_rc`; the other fields are the bit-fields' values. -/
structure ObjHdr where
  rc : Int
  csSz : Nat
  other : Nat
  tag : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The kinds of object whose body is opaque here. -/
inductive OpaqueKind where
  | mpz
  | closure
  | thunk
  | task
  | ref
  | external
  deriving DecidableEq, Repr, Inhabited

/-- The size of each opaque kind's fixed part, from the header to its
first variable field (`lean.h`:251-363 on the 64-bit target):
`lean_closure_object` 24 (`m_fun`, `m_arity`, `m_num_fixed`),
`lean_thunk_object` 24, `lean_task_object` 24, `lean_ref_object` 16,
`lean_external_object` 24, and an `mpz_object` 24 (the header and GMP's
16-byte `mpz_t`). -/
def OpaqueKind.fixedSize : OpaqueKind → Nat
  | .mpz => 24
  | .closure => 24
  | .thunk => 24
  | .task => 24
  | .ref => 16
  | .external => 24

/-- The object slots of each opaque kind's fixed part, consecutive words
from offset 8: a thunk's `m_value` and `m_closure`, a task's `m_value`
(its implementation record's references are not modelled, so tasks stay
outside the heap invariant until milestone 5), a ref's `m_value`; none
for a big number or an external object (whose class and data pointers
are not Lean objects). A closure's captures follow its fixed part, one
word each. -/
def OpaqueKind.slots : OpaqueKind → Nat
  | .mpz => 0
  | .closure => 0
  | .thunk => 2
  | .task => 1
  | .ref => 1
  | .external => 0

/-- The tag (`m_tag`) of each opaque kind. -/
def OpaqueKind.tag : OpaqueKind → Nat
  | .mpz => Layout.tagMPZ
  | .closure => Layout.tagClosure
  | .thunk => Layout.tagThunk
  | .task => Layout.tagTask
  | .ref => Layout.tagRef
  | .external => Layout.tagExternal

/-- An object body.
- `ctor objs scalars`: a constructor object (`lean_ctor_object`): its
  object fields `objs`, then its scalar area (its `usize` fields and other
  scalars) as bytes. The tag and `m_other` (the number of object fields)
  are in the header.
- `array cap elems`: `lean_array_object`, with `m_size = elems.length` and
  `m_capacity = cap`.
- `sarray cap data`: `lean_sarray_object` with elements of the size that
  the header's `m_other` gives (without the linearity mark), `data` the
  bytes of its `m_size` elements and `cap` its capacity in elements.
- `string cap length data`: `lean_string_object` holding the UTF-8 bytes
  `data`, without the terminating NUL: `m_size = data.length + 1`,
  `m_capacity = cap` and `m_length = length`.
- `sealed kind size fields`: an object whose payload is opaque here, of
  `size` bytes from its address. `fields` are the words of its object
  slots (`OpaqueKind.slots`), or every captured value of a closure
  (tagged scalars included, one per capture slot). A closure's size is
  its fixed part and its captures; every other kind's is exactly its
  struct (`OpaqueKind.fixedSize`), and its `m_cs_sz`. `ObjBody.refs`
  keeps the non-scalar fields, less a thunk's or a ref's null slots.
  `Encodes` accepts only closures, thunks and refs (`BodyAt`).

Scalar arrays are modelled only with a positive element size, which every
Lean type has; `lean_alloc_sarray(0, n, c)` is accepted by `lean.h` but
has no model here (`Obj.WF`). -/
inductive ObjBody where
  | ctor (objs : List Nat) (scalars : List UInt8)
  | array (cap : Nat) (elems : List Nat)
  | sarray (cap : Nat) (data : List UInt8)
  | string (cap length : Nat) (data : List UInt8)
  | sealed (kind : OpaqueKind) (size : Nat) (refs : List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An object: its header and its body. -/
abbrev Obj := ObjHdr × ObjBody

/-- A Lean heap: the objects at each address. -/
abbrev LeanHeap := Nat → Option Obj

/-- The empty heap. A call on scalars needs nothing more. -/
def LeanHeap.empty : LeanHeap := fun _ => none

/-- The words of a body that can be references: object fields, array
elements and the references of an opaque body. -/
def ObjBody.fields : ObjBody → List Nat
  | .ctor objs _ => objs
  | .array _ elems => elems
  | .sarray .. => []
  | .string .. => []
  | .sealed _ _ refs => refs

/-- The outgoing references of a body: the fields that are not tagged
scalars. A thunk's and a ref's slots are optional: an unevaluated thunk's
`m_value`, an evaluated one's `m_closure` and a taken ref's `m_value`
(between `ST.Ref.take` and `set`) are null, and are not references; the
deletion loop skips them. Every other slot is mandatory (the deletion
loop passes it to `lean_dec` unconditionally), so a null there is a
reference to no object and fails `LeanHeap.Closed`. Two equal fields are
two references. -/
def ObjBody.refs (b : ObjBody) : List Nat :=
  match b with
  | .sealed .thunk _ fs | .sealed .ref _ fs => fs.filter fun w => !decide (IsScalar w) && w != 0
  | b => b.fields.filter fun w => !decide (IsScalar w)

/-- The element size of a scalar array, from its header (`lean_sarray_elem_size`). -/
def ObjHdr.elemSize (h : ObjHdr) : Nat := h.other % Layout.linearMarkMask

/-- `lean_align(n, 8)`. -/
def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The number of bytes an object occupies from its address, which
distinct objects may not share. A constructor's size is rounded up to a
word, whose last word `lean_alloc_ctor_memory` zeroes (lean.h:550). An
array, scalar array or string extends to its capacity. An opaque body
records its size. The allocator's block can be larger; that is
`AllocView`'s business. -/
def Obj.extent : Obj → Nat
  | (_, .ctor objs scalars) => align8 (Layout.ctorObjsOff + 8 * objs.length + scalars.length)
  | (_, .array cap _) => Layout.arrayDataOff + 8 * cap
  | (h, .sarray cap _) => Layout.sarrayDataOff + h.elemSize * cap
  | (_, .string cap _ _) => Layout.stringDataOff + cap
  | (_, .sealed _ size _) => size

/-- The address `a` holds an object of `H`. -/
def LeanHeap.Live (H : LeanHeap) (a : Nat) : Prop := (H a).isSome

/-- The header fields are in range and agree with the body: the tag
selects the body's kind, `m_other` counts a constructor's object fields
or gives a scalar array's element size, and the sizes fit the
capacities. A constructor's `m_cs_sz` is its extent, as the pinned
mimalloc path records it (`lean_alloc_small_object`, lean.h:527-539) and
as `lean_small_object_size` reads it back. So is the size of an opaque
object other than a closure, modulo `2 ^ 16` (the 16-bit field
truncates the size of a large `mi_malloc` block, lean.h:536-539); that
size holds its kind's fixed part (and, compacted, a big number's inline
limbs). A closure is allocated by `lean_alloc_object`, which sets
`m_cs_sz` to 0 (`src/runtime/object.cpp:365-371`), and its size,
`lean_closure_byte_size`, is exactly its fixed part and one word per
capture slot.

These are invariants of live objects. An object on a deletion worklist,
whose `m_rc` and `m_cs_sz` hold the next pointer (lean.h:162-169), is
not a live object and is not in a `LeanHeap`; milestone 5's
deletion-in-progress state accounts for it (PLAN.md, *Shared,
persistent and big objects*). -/
def Obj.WF : Obj → Prop
  | (h, b) =>
    Layout.intMin ≤ h.rc ∧ h.rc ≤ Layout.intMax ∧ h.csSz < 2 ^ 16 ∧ h.other < 256 ∧
    h.tag < 256 ∧ (∀ w ∈ b.fields, w < addrSpace) ∧
    match b with
    | .ctor objs scalars =>
      h.tag ≤ Layout.maxCtorTag ∧ h.other = objs.length ∧
        scalars.length ≤ Layout.maxCtorScalarsSize ∧
        h.csSz = align8 (Layout.ctorObjsOff + 8 * objs.length + scalars.length)
    | .array cap elems =>
      h.tag = Layout.tagArray ∧ elems.length ≤ cap
    | .sarray cap data =>
      h.tag = Layout.tagScalarArray ∧ 0 < h.elemSize ∧
        data.length % h.elemSize = 0 ∧ data.length ≤ h.elemSize * cap
    | .string cap length data =>
      h.tag = Layout.tagString ∧ data.length + 1 ≤ cap ∧ length ≤ data.length
    | .sealed kind size fields => h.tag = kind.tag ∧ size % 8 = 0 ∧
      if kind = .closure then size = kind.fixedSize + 8 * fields.length ∧ fields.length < 2 ^ 16
      else size = kind.fixedSize ∧ h.csSz = size ∧ fields.length = kind.slots

instance (o : Obj) : Decidable o.WF := by
  obtain ⟨h, b⟩ := o
  cases b <;> (unfold Obj.WF; infer_instance)

/-- `m_size` of an array, scalar array or string body, as the header and
body give it. -/
def Obj.size : Obj → Nat
  | (_, .array _ elems) => elems.length
  | (h, .sarray _ data) => data.length / h.elemSize
  | (_, .string _ _ data) => data.length + 1
  | _ => 0

end LeanFFI
