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
transparent bodies. A big number holds its value and the words of its
`mpz_t`, and a closure its function pointer, arity and fixed arguments
(milestone 5). Thunks, tasks, refs and external objects have opaque
bodies, which still list their outgoing references, so the RC
discipline sees every edge. Promises are not modelled (PLAN.md, *The
heap model*).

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
  | thunk
  | task
  | ref
  | external
  deriving DecidableEq, Repr, Inhabited

/-- The size of each opaque kind's struct (`lean.h`:259-363 on the
64-bit target): `lean_thunk_object` 24, `lean_task_object` 24,
`lean_ref_object` 16, `lean_external_object` 24. -/
def OpaqueKind.fixedSize : OpaqueKind → Nat
  | .thunk => 24
  | .task => 24
  | .ref => 16
  | .external => 24

/-- The object slots of each opaque kind, consecutive words from offset
8: a thunk's `m_value` and `m_closure`, a task's `m_value` (only a
completed task, whose `m_imp` is null, is encoded: a pending task's
implementation record holds references that are not modelled), a ref's
`m_value`; none for an external object (whose class and data pointers
are not Lean objects). -/
def OpaqueKind.slots : OpaqueKind → Nat
  | .thunk => 2
  | .task => 1
  | .ref => 1
  | .external => 0

/-- The tag (`m_tag`) of each opaque kind. -/
def OpaqueKind.tag : OpaqueKind → Nat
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
- `mpz size alloc d value`: an `mpz_object` (`src/runtime/object.h`
  at v4.37.0: the header, then GMP's `__mpz_struct`, `int _mp_alloc`,
  `int _mp_size`, `mp_limb_t * _mp_d`), a big `Nat` or `Int` whose
  value is `value`: `_mp_alloc = alloc`, `_mp_size` the signed number of
  64-bit limbs of `value` (`mpzSize`), `_mp_d = d`. Its limbs are at
  `d`: in a block GMP allocates (runtime-private memory, outside the
  caller-visible bytes) for an object the runtime built, and inline after
  the struct for one read back from a compacted region
  (`object_compactor::insert_mpz`), whose `size` (its extent) then
  covers them. Its value is the heap's, not read from bytes by
  `Encodes` (PLAN.md: big numbers' bodies are opaque, with an explicit
  representation relation); `MpzLimbsAt` relates it to the limbs.
- `closure fn arity fixed`: a `lean_closure_object` (lean.h:251-257),
  `m_fun = fn`, `m_arity = arity`, and its `m_num_fixed` fixed
  arguments `fixed` (tagged scalars included).
- `sealed kind size fields`: an object whose payload is opaque here, of
  `size` bytes from its address, exactly its struct
  (`OpaqueKind.fixedSize`) and its `m_cs_sz` (0 for a spawned task). `fields` are the words of
  its object slots (`OpaqueKind.slots`). `ObjBody.refs` keeps the
  non-scalar fields, less a thunk's or a ref's null slots. `Encodes`
  accepts thunks, refs and completed tasks (`BodyAt`).

Scalar arrays are modelled only with a positive element size, which every
Lean type has; `lean_alloc_sarray(0, n, c)` is accepted by `lean.h` but
has no model here (`Obj.WF`). -/
inductive ObjBody where
  | ctor (objs : List Nat) (scalars : List UInt8)
  | array (cap : Nat) (elems : List Nat)
  | sarray (cap : Nat) (data : List UInt8)
  | string (cap length : Nat) (data : List UInt8)
  | mpz (size alloc d : Nat) (value : Int)
  | closure (fn arity : Nat) (fixed : List Nat)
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
  | .mpz .. => []
  | .closure _ _ fixed => fixed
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

/-- The number of 64-bit limbs GMP stores for a magnitude `n`: none for
0, else the least `k` with `n < 2 ^ (64 * k)` (GMP keeps `_mp_size`
normalized: its top limb is nonzero). -/
def limbCount (n : Nat) : Nat := if n = 0 then 0 else n.log2 / Layout.limbBits + 1

/-- `_mp_size` of an `mpz_t` holding `v`: its limb count, negated for a
negative value. -/
def mpzSize (v : Int) : Int :=
  if v < 0 then -(limbCount v.natAbs : Int) else (limbCount v.natAbs : Int)

/-- The limbs of a magnitude, least significant first. -/
def limbsOf (n : Nat) : List Nat :=
  (List.range (limbCount n)).map fun i => n / 2 ^ (Layout.limbBits * i) % 2 ^ Layout.limbBits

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
  | (_, .mpz size _ _ _) => size
  | (_, .closure _ _ fixed) => Layout.closureObjsOff + 8 * fixed.length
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
capture slot, and the runtime keeps `m_num_fixed < m_arity`
(`lean_alloc_closure`'s assertions, lean.h:985-994, which `apply.cpp`
relies on). A big number has `m_other = 0` (`alloc_mpz`), its limb
count and allocation within `int`, and is either the 24-byte struct the
runtime allocates (`lean_alloc_small_object`, so `m_cs_sz = 24`) or, read
back from a compacted region, the struct followed by its limbs, with
`m_cs_sz` that size (`lean_set_non_heap_header`); `_mp_alloc` holds the
limbs. A task spawned on the task manager has `m_cs_sz = 0`
(`lean_set_task_header`, object.cpp:1183-1188), which completion keeps
(`resolve_core` sets `m_value` and clears `m_imp`); its block is still
the 24-byte struct `lean_alloc_small_object` allocated, though
`lean_object_byte_size` reports 0 for it (it reads `m_cs_sz` back,
`lean_small_object_size` under mimalloc), and it is freed without a
size (`free_task`, `lean_free_small_object`).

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
    | .mpz size alloc d value =>
      h.tag = Layout.tagMPZ ∧ h.other = 0 ∧ d < addrSpace ∧ limbCount value.natAbs ≤ alloc ∧
        alloc < 2 ^ 31 ∧ h.csSz = size ∧
        (size = Layout.mpzObjSize ∨ size = Layout.mpzObjSize + 8 * limbCount value.natAbs)
    | .closure fn arity fixed =>
      h.tag = Layout.tagClosure ∧ fn < addrSpace ∧ arity < 2 ^ 16 ∧ fixed.length < arity
    | .sealed kind size fields => h.tag = kind.tag ∧ size % 8 = 0 ∧
      size = kind.fixedSize ∧ (h.csSz = size ∨ (kind = .task ∧ h.csSz = 0)) ∧
      fields.length = kind.slots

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
