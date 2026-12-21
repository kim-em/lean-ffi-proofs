/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Frame
public import LeanObjectModel.RC

/-!
# Runtime contracts

Each runtime function an extern reaches, as a relation between the state
before the call, its arguments and its outcome (PLAN.md, *Runtime
contracts over `LeanHeap`*). The state is an `AllocView`: the heap's
objects, and the blocks the allocator has handed out that are not yet
objects (`pending`), together with the byte reader. Nothing here depends
on a semantics: kim-em/lean-c-ffi-proofs instantiates the contracts for the C semantics, and
`asm_extern` for Kraken.

The reader is the caller-visible projection of memory: what the extern
and its caller may read. It excludes the runtime's private memory
(mimalloc's metadata and free lists, `lean_g_tls` with the heartbeat
counter) and `errno` (which a failing `mi_malloc` sets), which calls
change freely, so no proof can conclude anything about them; each adapter defines the projection
for its memory model. Its addresses are coordinates of the target's
address profile `A` (`LeanObjectModel.Address`, docs/TRUST.md's address
profile premise): the reader holds bytes only below `A.top`
(`ByteReader.Within`, part of `AllocView.WF A`), and each coordinate
names one memory byte, so no two of them differ only in bits the
hardware ignores. Where storage comes from is the adapter's too: a
`RuntimeEnv A` says which ranges are fresh writable storage (in lean-c-ffi-proofs, a
fresh block of the environment, with its provenance; in `asm_extern`, a
writable range apart from the live frame), and which may only be
reserved and freed, each within the profile (`RuntimeEnv.fresh_ok`,
`RuntimeEnv.reserve_ok`), and every allocation returns one.

An outcome is a return, or an abort (out of memory, or a panic that
exits). A correctness statement over these contracts holds for every
outcome, so an abort is allowed wherever the runtime may abort.

Contracts of functions `lean.h` defines inline (`lean_alloc_ctor`,
`lean_inc`) are stated too, for consumers without a C semantics; in lean-c-ffi-proofs
they are theorems about `lean.h`'s code. The heartbeat counter that
`lean_alloc_small_object_core` increments is not modelled.

Non-vacuity: `AllocView.WF` is preserved by every contract's returns
within its domain (`AllocSmallObjectCore`, `AllocObject` and `AllocCtor`
claim nothing about a call outside theirs, `AllocSmallObjectCorePre`,
`AllocObjectPre` and `AllocCtorPre`) and by `AllocView.publish`, and the empty view has
returns of `lean_alloc_ctor` and `mi_malloc(0)` (`allocCtor_satisfiable`,
`miMalloc_zero_satisfiable`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- How a runtime call ends. -/
inductive Outcome (α : Type) where
  /-- It returns. -/
  | ok (a : α)
  /-- The process aborts. -/
  | abort

/-- An allocation state: the heap, the blocks `(address, size)` handed
out that are not yet objects, and the objects whose storage is a live
block of the runtime's allocator (mimalloc).
- `blocks` records allocation provenance: each object's address and the
  size its block was allocated with, kept apart from the header (a sized
  free, `mi_free_size` or `lean_dealloc`, must pass that size back, and
  a header rewritten since would derive another). The right to free
  comes from the caller's owned reference (`OwnsRef`), not from here: a
  heap-backed object marked persistent keeps its entry and is never
  freed by these contracts. Compacted and image-resident objects, and
  objects built in storage the allocator did not hand out, have no
  entry. -/
structure AllocView where
  heap : LeanHeap
  pending : List (Nat × Nat)
  blocks : List (Nat × Nat)

/-- The view of a heap, with nothing pending and no object known to be
allocator-backed. -/
def AllocView.ofHeap (H : LeanHeap) : AllocView := ⟨H, [], []⟩

/-- The `n` bytes from `p` overlap no object, no pending block and no
object's allocator block. -/
def AllocView.Apart (V : AllocView) (p n : Nat) : Prop :=
  (∀ a o, V.heap a = some o → p + n ≤ a ∨ a + o.extent ≤ p) ∧
  (∀ b ∈ V.pending, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) ∧
  ∀ b ∈ V.blocks, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p

/-- An object's allocator block `b` (address, size) is consistent with
`V`: it holds a live object within its size, its whole range is at an
object address within the address space (`ObjAddrOK`, as for pending
blocks), and apart from every other object and every pending block (so
the ranges of two blocks are apart too). -/
def AllocView.BlockOK (A : AddrProfile) (V : AllocView) (b : Nat × Nat) : Prop :=
  (∃ o, V.heap b.1 = some o ∧ o.extent ≤ b.2) ∧
  (∀ c oc, V.heap c = some oc → c ≠ b.1 → b.1 + b.2 ≤ c ∨ c + oc.extent ≤ b.1) ∧
  (∀ q ∈ V.pending, b.1 + b.2 ≤ q.1 ∨ q.1 + q.2 ≤ b.1) ∧ ObjAddrOK A b.1 b.2

/-- `V` is consistent with `rd` in the profile `A`: the heap is
encoded, the pending
blocks are nonempty, distinct, at object addresses, and apart from each
other and from the heap's objects, and the allocator-backed objects are
distinct objects of the heap, each block apart from everything else
(`BlockOK`), and the reader holds bytes only at the profile's
coordinates (`ByteReader.Within`). -/
def AllocView.WF (A : AddrProfile) (V : AllocView) (rd : ByteReader) : Prop :=
  Encodes A V.heap rd ∧ V.pending.Nodup ∧
  (∀ b ∈ V.pending, 0 < b.2 ∧ ObjAddrOK A b.1 b.2 ∧
    (∀ a o, V.heap a = some o → b.1 + b.2 ≤ a ∨ a + o.extent ≤ b.1) ∧
    ∀ c ∈ V.pending, c ≠ b → b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1) ∧
  (V.blocks.map (·.1)).Nodup ∧ (∀ b ∈ V.blocks, V.BlockOK A b) ∧ rd.Within A

/-- What an adapter supplies about storage: `Fresh p n` says the `n`
bytes from `p` are fresh writable storage, apart from everything the
caller can reach (the C environment's new block, or a range apart from
the live frame); `Reserve p n` says they are storage the allocator may
reserve, granting the caller only the right to free it (a zero-size
`mi_malloc`'s block, `AllocView.Reserved`). Both grants admit only
ranges of the profile `A` (`fresh_ok`, `reserve_ok`), so every block a
contract hands out or reserves is in it. -/
structure RuntimeEnv (A : AddrProfile) where
  Fresh : Nat → Nat → Prop
  Reserve : Nat → Nat → Prop
  fresh_ok : ∀ p n, Fresh p n → A.RangeOK p n
  reserve_ok : ∀ p n, Reserve p n → A.RangeOK p n

/-- A fresh block of `n > 0` bytes at `p` is handed out: fresh storage
(`E.Fresh`) at an object address, apart from everything in `V`, and only
its bytes change. Zero-size requests are outside the contracts. -/
def AllocView.Allocated (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) (n p : Nat)
    (V' : AllocView) (rd' : ByteReader) : Prop :=
  0 < n ∧ E.Fresh p n ∧ ObjAddrOK A p n ∧ V.Apart p n ∧
    V' = { V with pending := (p, n) :: V.pending } ∧ WritesOnly rd rd' p n

/-- A block of `n > 0` bytes at `p` is reserved: an object address apart
from everything in `V`, recorded as pending, with only its bytes
changed, but, unlike `Allocated`, no fresh storage the caller may write
or read. A successful `mi_malloc(0)` is so: its block is mimalloc's
smallest, but the pointer "shall not be used to access an object"
(N1570 7.22.3p1), and `mimalloc.h` declares `mi_malloc` with
`alloc_size(1)`, so the compiler takes the object to be empty. The
caller may only free it. The view does not record the difference: the
block is a pending entry like an allocated one, so nothing here stops
`AllocView.publish` from making it an object should its bytes encode
one. Access rights are the adapter's: the reservation is storage the
environment lets the allocator reserve (`E.Reserve`), which grants only
the right to free it, not `RuntimeEnv.Fresh`'s access, so a caller
cannot write the header publishing presupposes. -/
def AllocView.Reserved (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) (n p : Nat) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  0 < n ∧ E.Reserve p n ∧ ObjAddrOK A p n ∧ V.Apart p n ∧
    V' = { V with pending := (p, n) :: V.pending } ∧ WritesOnly rd rd' p n

/-! ## Allocation -/

/-- An allocation's result: the block's address, the view and the reader. -/
abbrev AllocResult := Outcome (Nat × AllocView × ByteReader)

/-- The `m_cs_sz` `lean_alloc_small_object_core(sz)` writes: `sz`. -/
def smallObjectCsSz (sz : Nat) : Nat := sz

/-- The `m_cs_sz` `lean_alloc_object` writes: 0 (not a small object). -/
def objectCsSz : Nat := 0

/-- The largest request mimalloc grants, `PTRDIFF_MAX`, in the
unpadded build the model is scoped to. A build with mimalloc's padding
(`MI_PADDING`, as debug and checked builds enable it) rejects requests
above `PTRDIFF_MAX - MI_PADDING_SIZE` whatever its storage
(`_mi_malloc_generic`): there those requests are size rejections, not
resource failures, and the model's cutoff is too high by the padding. -/
def mallocMax : Nat := 2 ^ 63 - 1

/-- The header and slots the runtime's allocator and initializer leave in
a fresh object of this kind. `lean_alloc_object` (arrays, scalar arrays,
strings, closures) sets `m_cs_sz` to 0, and `m_other` to 0 but for a
scalar array, whose `m_other` is its element size; a copy
(`lean_copy_expand_array`, `lean_copy_sarray`, `lean_copy_string`)
carries its source's linearity mark over before it fills the payload, so
an array, scalar array or string may be published marked;
`lean_alloc_small_object` (opaque objects) sets `m_cs_sz` to the
struct's size and `m_other` to 0, a fresh thunk has exactly one of
its slots set (`lean_mk_thunk`, `lean_thunk_pure`), and a fresh ref its
value (`lean_st_mk_ref`); a constructor's
`m_cs_sz` and `m_other` are its extent and object-field count, which
`Obj.WF` already fixes. -/
def AllocHeader (o : Obj) : Prop :=
  match o.2 with
  | .ctor .. => True
  | .sealed .thunk size fs => o.1.csSz = size ∧ o.1.other = 0 ∧ (fs.filter (· != 0)).length = 1
  | .sealed .ref size fs => o.1.csSz = size ∧ o.1.other = 0 ∧ ∀ w ∈ fs, w ≠ 0
  | .sealed _ size _ => o.1.csSz = size ∧ o.1.other = 0
  | .sarray .. => o.1.csSz = objectCsSz
  | .closure .. => o.1.csSz = objectCsSz ∧ o.1.other = 0
  | _ => o.1.csSz = objectCsSz ∧ (o.1.other = 0 ∨ o.1.other = Layout.linearMarkMask)

/-- The sizes `lean_alloc_small_object_core` takes: "a positive multiple
of `LEAN_OBJECT_SIZE_DELTA` of at most `MI_SMALL_SIZE_MAX`" (lean.h:531-532),
as mimalloc.cpp:42 asserts. -/
def AllocSmallObjectCorePre (sz : Nat) : Prop :=
  0 < sz ∧ sz % Layout.objectSizeDelta = 0 ∧ sz ≤ Layout.miSmallSizeMax

instance (sz : Nat) : Decidable (AllocSmallObjectCorePre sz) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `lean_alloc_small_object_core(sz)` (mimalloc.cpp:39-51): for a size
in its domain (`AllocSmallObjectCorePre`), a fresh block of `sz` bytes
whose `m_cs_sz` is `sz`, or an abort (out of memory). Outside the domain
the contract says nothing: any outcome is allowed. -/
def AllocSmallObjectCore (E : RuntimeEnv A) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => AllocSmallObjectCorePre sz → V.Allocated E rd sz p V' rd' ∧
      BytesAt rd' (p + Layout.offCsSz) (leBytes 2 (smallObjectCsSz sz))

/-- The size a successful `mi_malloc(sz)` block is recorded with: `sz`,
or, for a zero-size request, mimalloc's smallest block
(`Layout.miMinBlock`), since a pending block has a positive extent
(`AllocView.WF`). At size 0 this is the block's extent for tracking and
freeing only, not storage the caller may access (`AllocView.Reserved`). mimalloc returns "a unique pointer if called
with size 0" (`doc/mimalloc-doc.h:142` at v3.6.1): `mi_malloc`
(`src/alloc/alloc.c:372`) takes the small path for every size up to
`MI_SMALL_SIZE_MAX` (`_mi_theap_malloc_zero`, 335-349), which serves 0
from the one-word bin (184-217) in Lean's unpadded build (`MI_SECURE`
0, `MI_DEBUG` 0, so `MI_PADDING` 0, `include/mimalloc/types.h:127-133`);
a padded build adds the padding first, so its block is larger still. -/
def miMallocExtent (sz : Nat) : Nat := if sz = 0 then Layout.miMinBlock else sz

/-- `mi_malloc(sz)`: null, changing nothing, or, for `0 < sz`, a fresh
block of `sz` bytes; for `sz = 0`, a non-null block of
`miMallocExtent 0` bytes that is reserved (`AllocView.Reserved`), in
storage the environment lets the allocator reserve (`E.Reserve`), not
fresh storage the caller may access. Null means out of memory, or
a size above mimalloc's limit (`EOVERFLOW`,
`src/alloc/alloc-generic.c:376-381, 453-454` at v3.6.1). It never
aborts. -/
def MiMalloc (E : RuntimeEnv A) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => False
  | .ok (p, V', rd') => (p = 0 ∧ V' = V ∧ rd' = rd) ∨
      (0 < sz ∧ V.Allocated E rd sz p V' rd') ∨
      (sz = 0 ∧ V.Reserved E rd (miMallocExtent 0) p V' rd')

/-- The sizes `lean_alloc_object` takes: at least a header, since it
writes `m_cs_sz` (object.cpp:372, bytes 4-5 of the 8-byte `lean_object`,
lean.h:188-193). `lean.h` states no bound; every caller in it passes a
struct size of at least 16 (lean.h:1002, 1048, 1259, 1580). -/
def AllocObjectPre (sz : Nat) : Prop := Layout.hdrSize ≤ sz

instance (sz : Nat) : Decidable (AllocObjectPre sz) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- `lean_alloc_object(sz)` (object.cpp:366-379): for a size in its
domain (`AllocObjectPre`), `mi_malloc`, an abort if it returns null, and
`m_cs_sz` set to 0. Outside the domain the contract says nothing. -/
def AllocObject (E : RuntimeEnv A) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => AllocObjectPre sz → V.Allocated E rd sz p V' rd' ∧
      BytesAt rd' (p + Layout.offCsSz) (leBytes 2 objectCsSz)

/-- A call that never returns. -/
def NoReturn : Outcome Unit → Prop
  | .abort => True
  | .ok _ => False

/-- `lean_internal_panic_out_of_memory()`. -/
abbrev PanicOutOfMemory := NoReturn
/-- `lean_internal_panic_overflow()`, from `lean.h`'s checked size arithmetic. -/
abbrev PanicOverflow := NoReturn
/-- `lean_internal_panic(msg)`, e.g. from `lean_alloc_sarray`. -/
abbrev InternalPanic := NoReturn

/-- `lean_inc_heartbeat()`: no effect on the view or the bytes. -/
def IncHeartbeat (V : AllocView) (rd : ByteReader) : Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => V' = V ∧ rd' = rd

/-- The size `lean_alloc_ctor(tag, n, ssz)` requests. -/
def ctorSize (n ssz : Nat) : Nat := Layout.ctorObjsOff + 8 * n + ssz

/-- The header `lean_alloc_ctor(tag, n, ssz)` writes. -/
def ctorHdr (tag n ssz : Nat) : ObjHdr := ⟨1, align8 (ctorSize n ssz), n, tag⟩

/-- The arguments `lean_alloc_ctor(tag, num_objs, scalar_sz)` takes, as
its `assert` states (lean.h:879): `tag ≤ LeanMaxCtorTag` (243, lean.h:127),
`num_objs ≤ LEAN_MAX_CTOR_NUM_OBJS` (255, lean.h:142: "must be storable
in `m_other:8`", 141) and `scalar_sz ≤ LEAN_MAX_CTOR_SCALARS_SIZE`
(1023, lean.h:143). Within them the size it requests,
`sizeof(lean_ctor_object) + sizeof(void*) * num_objs + scalar_sz`
(lean.h:880, `ctorSize`), is at most 3071, so it fits the `unsigned`
of `lean_alloc_ctor_memory` (564) and `lean_alloc_small_object` (541),
which `lean_alloc_ctor_memory` passes it to unaligned (567), and its
alignment to `LEAN_OBJECT_SIZE_DELTA` (544, at most 3072) fits
`m_cs_sz:16`; the tag and the count fit `m_tag:8` and `m_other:8`. -/
def AllocCtorPre (tag n ssz : Nat) : Prop :=
  tag ≤ Layout.maxCtorTag ∧ n ≤ Layout.maxCtorNumObjs ∧ ssz ≤ Layout.maxCtorScalarsSize

instance (tag n ssz : Nat) : Decidable (AllocCtorPre tag n ssz) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `lean_alloc_ctor(tag, n, ssz)` (lean.h:878-883, inline): for arguments
in its domain (`AllocCtorPre`), a fresh block of the aligned size with
the header of a single-threaded constructor (`m_rc = 1`, `m_cs_sz` the
aligned size, `m_other = n`, `m_tag = tag`) and, when the size was
padded, its last word zero (`lean_alloc_ctor_memory`, lean.h:564-585).
The fields are uninitialized. Outside the domain the contract says
nothing: any outcome is allowed. The block comes from
`lean_alloc_small_object` (lean.h:541-562): `lean_alloc_small_object_core`
up to `MI_SMALL_SIZE_MAX` (545-547), else `mi_malloc`, an abort on null,
and `m_cs_sz` set to the aligned size (548-554). -/
def AllocCtor (E : RuntimeEnv A) (tag n ssz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => AllocCtorPre tag n ssz →
      V.Allocated E rd (align8 (ctorSize n ssz)) p V' rd' ∧
      BytesAt rd' p (hdrBytes (ctorHdr tag n ssz)) ∧
      (ctorSize n ssz < align8 (ctorSize n ssz) →
        WordAt rd' (p + align8 (ctorSize n ssz) - 8) 0)

/-! ## Counts -/

/-- The heap with the count of the object at `a` replaced. -/
def LeanHeap.setRc (H : LeanHeap) (a : Nat) (rc : Int) : LeanHeap := fun b =>
  if b = a then (H a).map fun o => ({ o.1 with rc }, o.2) else H b

/-- The count of the object at `a` becomes `f` of the old one: `m_rc`'s
four bytes change, nothing else. -/
def RcUpdate (f : Int → Int) (a : Nat) (V : AllocView) (rd : ByteReader) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  ∃ o, V.heap a = some o ∧ V' = { V with heap := V.heap.setRc a (f o.1.rc) } ∧
    WritesOnly rd rd' a 4 ∧ BytesAt rd' a (rcBytes (f o.1.rc))

/-- `lean_inc_ref_n(o, n)` (lean.h, inline; `lean_inc_ref_huge_n` above
`LEAN_RC_INC_MAX`), on a live object `a`, under the sequential
assumption (PLAN.md, *Concurrency*). -/
def IncRefN (a n : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => RcUpdate (fun rc => incRefN rc n) a V rd V' rd'

/-- `lean_inc(w)`: nothing for a tagged scalar, else `lean_inc_ref`. -/
def Inc (w : Nat) (V : AllocView) (rd : ByteReader) : Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => if IsScalar w then V' = V ∧ rd' = rd
      else RcUpdate (fun rc => incRefN rc 1) w V rd V' rd'

/-- `lean_dec_ref(o)` on a live object whose count does not reach zero:
the count `decRef` leaves. The freeing path (`lean_dec_ref_cold`'s
deletion) is milestone 4's. -/
def DecRefLive (a : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => ∃ o rc', V.heap a = some o ∧ decRef o.1.rc = some rc' ∧
      RcUpdate (fun _ => rc') a V rd V' rd'

/-! ## Publishing an initialized object -/

/-- An initialized pending block becomes the object `o`, an
allocator-backed one. This is not a runtime call: it is the step at
which a proof starts to treat a block it has filled as an object. -/
def AllocView.publish (V : AllocView) (p : Nat) (o : Obj) : AllocView :=
  ⟨fun a => if a = p then some o else V.heap a, V.pending.erase (p, o.extent),
    (p, o.extent) :: V.blocks⟩

/-! ## Freeing (milestone 4)

The deletion, free and copy contracts. Line numbers are those of the
pinned `lean.h` (v4.38.0-rc1) and of `src/runtime/object.cpp` at
v4.38.0-rc1. Its deletion, free and copy code is v4.37.0's without the
big-number arms of `lean_del_core_other` and `lean_free_object`: big
numbers are scalar arrays, freed as such. -/

/-- The heap with the object at `p` replaced or added. -/
def LeanHeap.set (H : LeanHeap) (p : Nat) (o : Obj) : LeanHeap := fun c =>
  if c = p then some o else H c

/-- The heap without the object at `p`. -/
def LeanHeap.erase (H : LeanHeap) (p : Nat) : LeanHeap := fun c =>
  if c = p then none else H c

/-- A fresh allocator-backed object `o` at `p` (a block the allocator
just handed out, filled and published in one step, as a runtime helper
does inside the call). -/
def AllocView.addObj (V : AllocView) (p : Nat) (o : Obj) : AllocView :=
  { V with heap := V.heap.set p o, blocks := (p, o.extent) :: V.blocks }

/-- The view after freeing the allocator block of the object at `p`. -/
def AllocView.freeObj (V : AllocView) (p : Nat) : AllocView :=
  { V with heap := V.heap.erase p, blocks := V.blocks.filter fun b => b.1 ≠ p }

/-- `n > 0` bytes at `p` are a block `lean_alloc_object` or `mi_malloc`
may hand out: fresh storage at an object address, apart from everything
in `V` (`AllocView.Allocated`, for a block that a helper fills before it
returns). -/
def AllocView.FreshBlock (E : RuntimeEnv A) (V : AllocView) (n p : Nat) : Prop :=
  0 < n ∧ E.Fresh p n ∧ ObjAddrOK A p n ∧ V.Apart p n

/-- The references the deletion loop drops from a body, in the order it
drops them (`lean_del_core`, `lean_del_core_other`, object.cpp:386-444):
the fields in order, except that a thunk drops `m_closure` before
`m_value` (its fields here are `m_value`, `m_closure`). -/
def delRefs (b : ObjBody) : List Nat :=
  match b with
  | .sealed .thunk _ _ => b.refs.reverse
  | b => b.refs

/-- `dec` (object.cpp:340-353) of each reference `cs` in turn, from the
counts `cnt` and the worklist `todo` (its head the top): a count the
drop moves is updated; a count it exhausts (`decRef` none: `rc == 1`,
or a multi-threaded final drop from `-1`) pushes the object
(`push_back`, object.cpp:329-332). -/
def decChildren (cnt : Nat → Int) (todo : List Nat) : List Nat → (Nat → Int) × List Nat
  | [] => (cnt, todo)
  | c :: cs => match decRef (cnt c) with
    | some r => decChildren (fun x => if x = c then r else cnt x) todo cs
    | none => decChildren cnt (c :: todo) cs

/-- The objects `lean_dec_ref_cold`'s loop (object.cpp:475-483) frees, in
order, from the object `o` it frees next, the counts `cnt` and the
worklist `todo`: `o`, then, once its references are dropped, the popped
top of the worklist (`pop_back`, object.cpp:334-338), until the worklist
is empty. `none` when `fuel` runs out or a freed address holds no
object. -/
def delLoop (H : LeanHeap) : Nat → (Nat → Int) → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, cnt, o, todo => do
    let ob ← H o
    match decChildren cnt todo (delRefs ob.2) with
    | (_, []) => some [o]
    | (cnt', o' :: rest) => (delLoop H fuel cnt' o' rest).map (o :: ·)

/-- What `lean_dec_ref_cold`'s deletion loop does (object.cpp:433-484),
from the heap `H` and the root `a` whose last reference is dropped: it
frees the objects `F`, in the order the loop pops them, and leaves `H'`.
- `F` is the loop's order (`lifo`, the worklist transcribed by
  `delLoop`).
- `F` starts at `a`, and each object in it was freed by the drops it
  received before it was popped: the root's own, and one for each
  reference from an object freed before it (`dec`, object.cpp:340-353,
  has `lean_dec_ref`'s arms, so `decN` counts them).
- Every other object survives with its count after one drop per
  reference from `F` (a single-threaded child's plain decrement, a
  multi-threaded one's atomic increment of `m_rc`, none at a sticky or
  persistent count); its other fields are unchanged.

The order makes `F` the least set closed under these drops, which is
what the loop frees: an unreachable cycle, or a cycle whose counts only
its own members' drops would exhaust, is not freed. -/
structure Deletion (H : LeanHeap) (a : Nat) (F : List Nat) (H' : LeanHeap) : Prop where
  nodup : F.Nodup
  head : F.head? = some a
  lifo : ∃ fuel, delLoop H fuel (fun c => ((H c).map (·.1.rc)).getD 0) a [] = some F
  order : ∀ i (h : i < F.length), ∃ o, H F[i] = some o ∧
    decN o.1.rc (edgesFrom H (F.take i) F[i] + if F[i] = a then 1 else 0) = none
  freed : ∀ c ∈ F, H' c = none
  survivors : ∀ c o, H c = some o → c ∉ F → ∃ rc', decN o.1.rc (edgesFrom H F c) = some rc' ∧
    H' c = some ({ o.1 with rc := rc' }, o.2)
  absent : ∀ c, H c = none → H' c = none

/-- The caller-visible bytes after a deletion: only the freed objects'
storage (their whole allocator blocks `blocks`, which `mi_free` and the
deletion worklist overwrite, and which the caller may no longer read)
and the `m_rc` field of each surviving object whose count changed,
which then holds the new count. -/
def DeletionBytes (blocks : List (Nat × Nat)) (H H' : LeanHeap) (F : List Nat)
    (rd rd' : ByteReader) : Prop :=
  (∀ x, (∀ c ∈ F, ∀ o, H c = some o → x < c ∨ c + o.extent ≤ x) →
      (∀ c ∈ F, ∀ n, (c, n) ∈ blocks → x < c ∨ c + n ≤ x) →
      (∀ c o o', H c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc → x < c ∨ c + 4 ≤ x) →
      rd' x = rd x) ∧
  ∀ c o o', H c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc → BytesAt rd' c (rcBytes o'.1.rc)

/-- A drop of the reference to the live object `a` whose count primitive
is `f` (`decRef` for `lean_dec_ref`, `decRefCold` for `lean_dec_ref_cold`):
no write when `f` leaves the count (a persistent or sticky count), a
count update when it moves it, and the deletion of `a` and its
deletion closure when it frees it. The view drops the freed objects'
allocator blocks. -/
def DropBy (f : Int → Option Int) (a : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => ∃ o, V.heap a = some o ∧
    match f o.1.rc with
    | some rc' => if rc' = o.1.rc then V' = V ∧ rd' = rd else RcUpdate (fun _ => rc') a V rd V' rd'
    | none => ∃ F H', Deletion V.heap a F H' ∧
        V' = { V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ F } ∧
        DeletionBytes V.blocks V.heap H' F rd rd'

/-- The invocation owns a reference to `p` (PLAN.md, *RC discipline*):
`ext` counts every reference held outside the heap, by every frame
(the caller's callers' included: `RCSoundMT`), and `own ≤ ext` the
ones this invocation owns and may end (its owned arguments,
`ownedRefs`, and the references calls have returned to it); one of them
is to `p`. A borrowed reference is in `ext` but not in `own`. -/
def OwnsRef (V : AllocView) (ext own : Nat → Nat) (p : Nat) : Prop :=
  RCSoundMT V.heap ext ∧ (∀ q, own q ≤ ext q) ∧ 1 ≤ own p

/-- The object `o` at `c` is allocator-backed storage of `V`, and, when a
free passes a size back, its block was allocated with the size the free
derives from the header: the extent, for `lean_dealloc` of arrays,
scalar arrays (big numbers among them), strings and closures
(object.cpp:269-285, 386-431). Constructors, thunks and refs are freed by
`lean_free_small_object` (`mi_free`, no size). -/
def AllocBacked (V : AllocView) (c : Nat) (o : Obj) : Prop :=
  match o.2 with
  | .ctor .. | .sealed .thunk .. | .sealed .ref .. => ∃ n, (c, n) ∈ V.blocks
  | _ => (c, o.extent) ∈ V.blocks

/-- The deletion worklist links objects through their headers' low six
bytes (`push_back`, `get_next`, object.cpp:287-338): an object the loop
can enqueue must have an address below `2 ^ 48`. -/
def Packable (c : Nat) : Prop := c < 2 ^ 48

/-- In a profile no wider than `2 ^ 48`, the base of a nonempty range in
it is packable. (`RangeOK (2 ^ 48) 0` holds, `Packable (2 ^ 48)` does
not.) -/
theorem AddrProfile.packable_of_le {A : AddrProfile} {p n : Nat} (hA : A.top ≤ 2 ^ 48) (hn : 0 < n)
    (h : A.RangeOK p n) : Packable p := by
  unfold Packable; unfold AddrProfile.RangeOK at h; omega

/-- The drop of `a` can exhaust the count of `c`: `c` has a tracked
count no greater than its references from some objects whose counts the
drop can exhaust (each counted once) and the dropped one. This is the
deletion worklist's count check (`dec`, object.cpp:340-353, pushing an
exhausted object, 329-332), closed over the objects it could free; an
object referenced from one the drop only decrements (a survivor) is not
counted through it, since the worklist never visits a survivor's
fields. Every object a deletion from `a` frees is such an object
(`Deletion.dropExhausts`), and each is reachable from `a`
(`DropExhausts.reachable`). -/
inductive DropExhausts (H : LeanHeap) (a : Nat) : Nat → Prop
  | mk {c : Nat} {o : Obj} {n : Nat} (R : List Nat) : H c = some o →
      (rcKind o.1.rc).logical = some n → R.Nodup → (∀ b ∈ R, DropExhausts H a b) →
      n ≤ edgesFrom H R c + (if c = a then 1 else 0) → DropExhausts H a c

/-- The domain of a drop of the reference to `a` (PLAN.md, the
`lean_dec_ref_cold` row): the invocation owns a reference to `a`, a live
object (`OwnsRef`, with `RCSoundMT` part of the trusted sequential
assumption for multi-threaded objects); and every object the drop can
free, one whose count the deletion worklist can exhaust
(`DropExhausts`), is allocator-backed with its allocation size
(`AllocBacked`: a header built in a stack block, or a compacted or
image-resident object, is never freed: those have count 0 or are
excluded here), at a packable address unless it is the root (the
worklist links what it enqueues through its header, object.cpp:329-332;
`lean_dec_ref_cold` hands the root to `lean_del_core` directly,
object.cpp:478-483; for the others this is conservative: `set_next(v,
todo)`, object.cpp:317-332, packs the previous head into `v`'s header,
so only an enqueued object a later one links to needs it), and is not
a task. Objects the drop only
decrements, and objects past them, which the worklist never visits, are
unconstrained (a drop of one of two references to a task, which never
deactivates it, is within the domain). Every object of an encoded heap
has a supported tag (`Encodes` admits no promise or external object,
and only completed tasks), so the deletion never runs a finalizer. A
completed task's deletion (`task_manager::deactivate_task`,
object.cpp:1113-1134) drops its value by a nested `lean_dec`, not
through the worklist, and frees the task with `free_task`, so it is
outside the domain. (v4.38.0-rc1 adds a fast path for a completed task
that takes no mutex; the nested drop is the same.) The bytes the drop
reads and writes need no condition here: a sequential drop's users have
a consistent view (`AllocView.WF`). -/
def DropPre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  OwnsRef V ext own a ∧ V.heap.Live a ∧
  ∀ c, DropExhausts V.heap a c → ∀ o, V.heap c = some o →
    AllocBacked V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs

/-- `lean_dec_ref(o)` (lean.h:749-755) on a live object, including the
freeing path through `lean_dec_ref_cold`; `lean_dec` on an object. -/
abbrev DecRef := DropBy decRef

/-- `lean_dec_ref_cold(o)` (object.cpp:469-484) called directly. -/
abbrev DecRefCold := DropBy decRefCold

/-- `lean_dec_ref_cold`'s domain: a drop's (`DropPre`), with the root
single-threaded at `rc == 1` or with a negative count (multi-threaded,
sticky, or an overflowed single-threaded count, at which the runtime
returns without writing). A single-threaded root above 1 is
`lean_dec_ref`'s inline path; `lean_dec_ref_cold` would leave it
unchanged, leaking the reference, and is not called on it. -/
def DecRefColdPre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  DropPre ext own a V ∧ ∃ o, V.heap a = some o ∧ (o.1.rc = 1 ∨ o.1.rc < 0)

/-- The object kinds `lean_free_object` (object.cpp:277-285) is
contracted for: scalar arrays (big numbers among them), strings and
arrays, freed by `lean_dealloc` with the size their header and capacity
give (their extent), and constructors, freed by `lean_free_small_object`
(lean.h:608, `mi_free` without a size); and, from milestone 5, closures,
freed by `lean_dealloc` with `lean_closure_byte_size` (their extent). -/
def FreeObjectKind : ObjBody → Prop
  | .ctor .. | .array .. | .sarray .. | .string .. | .closure .. => True
  | .sealed .. => False

/-- The right to free the object at `p`: the invocation owns a
reference to it (`OwnsRef`), its storage is an allocator block of `V`,
its count is the single-threaded 1 of that reference (so, by
`RCSoundMT`, no other frame holds one), and no object refers to it. -/
def FreeRight (V : AllocView) (ext own : Nat → Nat) (p : Nat) : Prop :=
  OwnsRef V ext own p ∧ (∃ n, (p, n) ∈ V.blocks) ∧
    ∃ o, V.heap p = some o ∧ o.1.rc = 1 ∧ ∀ c oc, V.heap c = some oc → p ∉ oc.2.refs

/-- `lean_free_object(o)`'s domain: the right to free, at a contracted
kind, whose block was allocated with the size the free derives
(`AllocBacked`). -/
def FreeObjectPre (V : AllocView) (ext own : Nat → Nat) (p : Nat) : Prop :=
  FreeRight V ext own p ∧ ∃ o, V.heap p = some o ∧ FreeObjectKind o.2 ∧ AllocBacked V p o

/-- `lean_free_object(o)`, and `mi_free` or `mi_free_size` of an object's
block: the block (its whole recorded range) is freed, and only its bytes
may change. Nothing else is touched; the references the object held are
the caller's to account for. -/
def FreeObject (p : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => ∃ o n, V.heap p = some o ∧ (p, n) ∈ V.blocks ∧ V' = V.freeObj p ∧
    WritesOnly rd rd' p n

/-- `mi_free(p)` and `mi_free_size(p, n)` (PLAN.md, *Runtime contracts*):
the base of a pending block of the toolchain's mimalloc (a raw block the
caller owns exclusively), for the sized form of a size `m` whose
modelled extent `miMallocExtent m` is the block's, so `mi_malloc(0)`'s
block is freed with size 0, or of an
object with the right to free it (`FreeRight`), for the sized form
allocated with that size.

For a pending block this is slightly weaker than "the size it was
requested with" (PLAN.md's `mi_free` row): an 8-byte block may be freed
with size 0, and `mi_malloc(0)`'s with size 8. Both sizes are at most
`MI_SMALL_SIZE_MAX`, so mimalloc v3.6.1's `mi_free_size` takes the same
path for both, `mi_free_small` for a block of a small page
(`src/alloc/free.c:417-426`), and its debug check (396-414) accepts both
(at most the usable size, which is at least 8, in a small page). -/
def MiFreePre (V : AllocView) (ext own : Nat → Nat) (p : Nat) (sz : Option Nat) : Prop :=
  (∃ n, (p, n) ∈ V.pending ∧ ∀ m, sz = some m → miMallocExtent m = n) ∨
  (FreeRight V ext own p ∧ ∀ m, sz = some m → (p, m) ∈ V.blocks)

/-- `mi_free(p)`, `mi_free_size(p, n)`: the free of exactly that block. -/
def MiFree (p : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') =>
    (∃ n, (p, n) ∈ V.pending ∧ V' = { V with pending := V.pending.erase (p, n) } ∧
      WritesOnly rd rd' p n) ∨
    FreeObject p V rd (.ok (V', rd'))

/-! ## Copies (milestone 4)

`lean_copy_sarray_nonlinear`, `lean_copy_string_nonlinear` and
`lean_copy_expand_array_nonlinear` consume their argument and return a
fresh exclusive copy. Each panics on a linear-marked argument when
`LEAN_ABORT_ON_NONLINEAR` is set; that it is unset is a condition of the
guarantee (PLAN.md, *The trust story*), so the contracts omit that
panic. An abort is out of memory in `lean_alloc_object`. -/

/-- The linearity mark of `m_other` (`LEAN_LINEAR_MARK_MASK`), as
`lean_*_mark_linear_core` copies it. -/
def linearMark (other : Nat) : Nat := other / Layout.linearMarkMask % 2 * Layout.linearMarkMask

/-- The capacity of an array, scalar array or string body. -/
def ObjBody.capacity : ObjBody → Nat
  | .array cap _ | .sarray cap _ | .string cap _ _ => cap
  | _ => 0

/-- The copy `lean_copy_sarray(a, cap)` builds (object.cpp:2249-2269):
`lean_alloc_sarray(esz, sz, cap)` (`m_cs_sz` 0 from `lean_alloc_object`,
`m_other` the element size, then the mark: together `a`'s `m_other`),
with `a`'s `sz` elements copied. -/
def copySarrayObj (h : ObjHdr) (cap : Nat) (data : List UInt8) : Obj :=
  (⟨1, objectCsSz, h.other, Layout.tagScalarArray⟩, .sarray cap data)

/-- The copy `lean_copy_string(s, cap)` builds (object.cpp:1768-1782):
`lean_alloc_string(sz, cap, len)` with the mark, and `s`'s `sz` bytes,
its terminator included. -/
def copyStringObj (h : ObjHdr) (cap len : Nat) (data : List UInt8) : Obj :=
  (⟨1, objectCsSz, linearMark h.other, Layout.tagString⟩, .string cap len data)

/-- The copy `lean_copy_expand_array(a, expand)` builds (object.cpp:
2424-2447): `lean_alloc_array(sz, cap')`, `cap'` the capacity or, to
expand, `(cap + 1) * 2`, with the mark and `a`'s elements. -/
def copyArrayObj (h : ObjHdr) (cap : Nat) (elems : List Nat) : Obj :=
  (⟨1, objectCsSz, linearMark h.other, Layout.tagArray⟩, .array cap elems)

/-- The expanded capacity of `lean_copy_expand_array`. -/
def expandCap (cap : Nat) (expand : Bool) : Nat := if expand then (cap + 1) * 2 else cap

/-- `lean_copy_sarray_nonlinear(a, cap)`'s domain: `a` is a live scalar
array holding at most `cap` elements, and the size of the copy's block
stays within `lean_alloc_sarray`'s checked arithmetic (beyond it the
runtime panics with an overflow, not an out-of-memory end); and the
drop of `a` that ends the call is within its domain (`DropPre`: the
invocation owns the reference it consumes, and what the drop may free
is allocator-backed). -/
def CopySarrayPre (ext own : Nat → Nat) (a cap : Nat) (V : AllocView) : Prop :=
  (∃ h cap0 data, V.heap a = some (h, .sarray cap0 data) ∧ data.length / h.elemSize ≤ cap ∧
    Layout.sarrayDataOff + h.elemSize * cap < 2 ^ 64) ∧ DropPre ext own a V

/-- `lean_copy_sarray_nonlinear(a, cap)`: a fresh block `r` filled with
the copy and published, then `lean_dec(a)`. -/
def CopySarray (E : RuntimeEnv A) (a cap : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') => ∃ h cap0 data, V.heap a = some (h, .sarray cap0 data) ∧
    V.FreshBlock E (copySarrayObj h cap data).extent r ∧ ∃ rd₁,
      WritesOnly rd rd₁ r (copySarrayObj h cap data).extent ∧ ObjAt A rd₁ r (copySarrayObj h cap data) ∧
      DecRef a (V.addObj r (copySarrayObj h cap data)) rd₁ (.ok (V', rd'))

/-- `lean_copy_string_nonlinear(s, cap)`'s domain: `s` is a live string
whose bytes and terminator fit `cap`, within the checked arithmetic of
`lean_alloc_string`, and the drop of `s` within its domain. -/
def CopyStringPre (ext own : Nat → Nat) (s cap : Nat) (V : AllocView) : Prop :=
  (∃ h cap0 len data, V.heap s = some (h, .string cap0 len data) ∧ data.length + 1 ≤ cap ∧
    Layout.stringDataOff + cap < 2 ^ 64) ∧ DropPre ext own s V

/-- `lean_copy_string_nonlinear(s, cap)`: the copy, then
`lean_dec_ref(s)`. -/
def CopyString (E : RuntimeEnv A) (s cap : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') => ∃ h cap0 len data, V.heap s = some (h, .string cap0 len data) ∧
    V.FreshBlock E (copyStringObj h cap len data).extent r ∧ ∃ rd₁,
      WritesOnly rd rd₁ r (copyStringObj h cap len data).extent ∧
      ObjAt A rd₁ r (copyStringObj h cap len data) ∧
      DecRef s (V.addObj r (copyStringObj h cap len data)) rd₁ (.ok (V', rd'))

/-- `lean_copy_expand_array_nonlinear(a, expand)`'s domain: `a` is a live
array and the copy's block size `24 + 8 * cap'` is within the checked
arithmetic of `lean_alloc_array` (so `(cap + 1) * 2` does not wrap);
and `a`'s end is within its domain: `DropPre`, which covers both paths
(the drop of a shared `a`, and the `lean_dealloc` of an exclusive one,
object.cpp:2435-2438, for which `DropPre` makes `a` an owned,
allocator-backed block of its extent: a stack-backed array at count 1
is excluded). -/
def CopyExpandArrayPre (ext own : Nat → Nat) (a : Nat) (expand : Bool) (V : AllocView) : Prop :=
  (∃ h cap elems, V.heap a = some (h, .array cap elems) ∧
    Layout.arrayDataOff + 8 * expandCap cap expand < 2 ^ 64) ∧ DropPre ext own a V

/-- `m` increments of each object's count by its number `ws.count c` of
the references `ws` (`lean_inc` of each element, in any order: each
object's increments are sequential): only the `m_rc` fields of the
objects whose count changes are written. -/
def IncEach (ws : List Nat) (V : AllocView) (rd : ByteReader) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  V' = { V with heap := fun c => (V.heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2) } ∧
  (∀ x, (∀ c o, V.heap c = some o → incIter o.1.rc (ws.count c) ≠ o.1.rc → x < c ∨ c + 4 ≤ x) →
    rd' x = rd x) ∧
  ∀ c o, V.heap c = some o → incIter o.1.rc (ws.count c) ≠ o.1.rc →
    BytesAt rd' c (rcBytes (incIter o.1.rc (ws.count c)))

/-- `lean_copy_expand_array_nonlinear(a, expand)` (object.cpp:2424-2456):
the copy at a fresh block `r`; then, when `a` is exclusive
(`lean_is_exclusive`), the elements' references move to the copy and
`a`'s block is freed with no count change (`lean_dealloc`); otherwise
each element gets a `lean_inc` and `a` a `lean_dec`. -/
def CopyExpandArray (E : RuntimeEnv A) (a : Nat) (expand : Bool) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') => ∃ h cap elems, V.heap a = some (h, .array cap elems) ∧
    let o := copyArrayObj h (expandCap cap expand) elems
    V.FreshBlock E o.extent r ∧ ∃ rd₁, WritesOnly rd rd₁ r o.extent ∧ ObjAt A rd₁ r o ∧
      if h.rc = 1 then
        V' = (V.addObj r o).freeObj a ∧ WritesOnly rd₁ rd' a (Obj.extent (h, .array cap elems))
      else ∃ V₂ rd₂, IncEach (ObjBody.array cap elems).refs (V.addObj r o) rd₁ V₂ rd₂ ∧
        DecRef a V₂ rd₂ (.ok (V', rd'))

/-- `lean_sarray_ensure_exclusive(a)` (lean.h:1297-1303): `a` itself when
it is exclusive (`lean_is_exclusive`: a single-threaded count of 1),
else a copy at its capacity. v4.38.0-rc1 adds `LEAN_ASSUME(r->m_rc == 1)`
after the copy, which the copy's fresh count of 1 (`copySarrayObj`)
meets. -/
def SarrayEnsureExclusive (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ o, V.heap a = some o ∧
    if o.1.rc = 1 then out = .ok (a, V, rd) else CopySarray E a o.2.capacity V rd out

/-- `lean_string_ensure_exclusive(s)` (lean.h:1618-1621). -/
def StringEnsureExclusive (E : RuntimeEnv A) (s : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ o, V.heap s = some o ∧
    if o.1.rc = 1 then out = .ok (s, V, rd) else CopyString E s o.2.capacity V rd out

/-- `lean_ensure_exclusive_array(a)` (lean.h:1168-1171). -/
def ArrayEnsureExclusive (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ o, V.heap a = some o ∧
    if o.1.rc = 1 then out = .ok (a, V, rd) else CopyExpandArray E a false V rd out

/-- `lean_sarray_ensure_exclusive(a)`'s domain: the invocation owns its
reference to `a` (the result is that reference: an exclusive `a` is
returned as is, with no count change, lean.h:1297-1303, so a borrowed
one would hand over the caller's sole reference); any `a` that is not
exclusive is copied at its capacity, in that copy's domain. -/
def SarrayEnsureExclusivePre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  OwnsRef V ext own a ∧ ∃ o, V.heap a = some o ∧ (o.1.rc ≠ 1 → CopySarrayPre ext own a o.2.capacity V)

/-- `lean_string_ensure_exclusive(s)`'s domain, likewise. -/
def StringEnsureExclusivePre (ext own : Nat → Nat) (s : Nat) (V : AllocView) : Prop :=
  OwnsRef V ext own s ∧ ∃ o, V.heap s = some o ∧ (o.1.rc ≠ 1 → CopyStringPre ext own s o.2.capacity V)

/-- `lean_ensure_exclusive_array(a)`'s domain, likewise. -/
def ArrayEnsureExclusivePre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  OwnsRef V ext own a ∧ ∃ o, V.heap a = some o ∧ (o.1.rc ≠ 1 → CopyExpandArrayPre ext own a false V)

end LeanObjectModel
