/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Frame
public import LeanFFICore.RC

/-!
# Runtime contracts

Each runtime function an extern reaches, as a relation between the state
before the call, its arguments and its outcome (PLAN.md, *Runtime
contracts over `LeanHeap`*). The state is an `AllocView`: the heap's
objects, and the blocks the allocator has handed out that are not yet
objects (`pending`), together with the byte reader. Nothing here depends
on a semantics: `c` instantiates the contracts for the C semantics, and
`asm_extern` for Kraken.

The reader is the caller-visible projection of memory: what the extern
and its caller may read. It excludes the runtime's private memory
(mimalloc's metadata and free lists, `lean_g_tls` with the heartbeat
counter) and `errno` (which a failing `mi_malloc` sets), which calls
change freely, so no proof can conclude anything about them; each adapter defines the projection
for its memory model. Where storage comes from is the adapter's too: a
`RuntimeEnv` says which ranges are fresh writable storage (in `c`, a
fresh block of the environment, with its provenance; in `asm_extern`, a
writable range apart from the live frame), and every allocation returns
one.

An outcome is a return, or an abort (out of memory, or a panic that
exits). A correctness statement over these contracts holds for every
outcome, so an abort is allowed wherever the runtime may abort.

Contracts of functions `lean.h` defines inline (`lean_alloc_ctor`,
`lean_inc`) are stated too, for consumers without a C semantics; in `c`
they are theorems about `lean.h`'s code. The heartbeat counter that
`lean_alloc_small_object_core` increments is not modelled.

Non-vacuity: `AllocView.WF` is preserved by every contract's returns and
by `AllocView.publish`, and the empty view has returns of each
allocation contract (`allocCtor_satisfiable`).
-/

@[expose] public section

namespace LeanFFI

/-- How a runtime call ends. -/
inductive Outcome (α : Type) where
  /-- It returns. -/
  | ok (a : α)
  /-- The process aborts. -/
  | abort

/-- An allocation state: the heap, and the blocks `(address, size)`
handed out that are not yet objects. -/
structure AllocView where
  heap : LeanHeap
  pending : List (Nat × Nat)

/-- The view of a heap, with nothing pending. -/
def AllocView.ofHeap (H : LeanHeap) : AllocView := ⟨H, []⟩

/-- The `n` bytes from `p` overlap no object and no pending block. -/
def AllocView.Apart (V : AllocView) (p n : Nat) : Prop :=
  (∀ a o, V.heap a = some o → p + n ≤ a ∨ a + o.extent ≤ p) ∧
  ∀ b ∈ V.pending, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p

/-- `V` is consistent with `rd`: the heap is encoded, and the pending
blocks are nonempty, distinct, at object addresses, and apart from each
other and from the heap's objects. -/
def AllocView.WF (V : AllocView) (rd : ByteReader) : Prop :=
  Encodes V.heap rd ∧ V.pending.Nodup ∧
  ∀ b ∈ V.pending, 0 < b.2 ∧ ObjAddrOK b.1 b.2 ∧
    (∀ a o, V.heap a = some o → b.1 + b.2 ≤ a ∨ a + o.extent ≤ b.1) ∧
    ∀ c ∈ V.pending, c ≠ b → b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1

/-- What an adapter supplies about storage: `Fresh p n` says the `n`
bytes from `p` are fresh writable storage, apart from everything the
caller can reach (the C environment's new block, or a range apart from
the live frame). -/
structure RuntimeEnv where
  Fresh : Nat → Nat → Prop

/-- A fresh block of `n > 0` bytes at `p` is handed out: fresh storage
(`E.Fresh`) at an object address, apart from everything in `V`, and only
its bytes change. Zero-size requests are outside the contracts. -/
def AllocView.Allocated (E : RuntimeEnv) (V : AllocView) (rd : ByteReader) (n p : Nat)
    (V' : AllocView) (rd' : ByteReader) : Prop :=
  0 < n ∧ E.Fresh p n ∧ ObjAddrOK p n ∧ V.Apart p n ∧
    V' = { V with pending := (p, n) :: V.pending } ∧ WritesOnly rd rd' p n

/-! ## Allocation -/

/-- An allocation's result: the block's address, the view and the reader. -/
abbrev AllocResult := Outcome (Nat × AllocView × ByteReader)

/-- The `m_cs_sz` `lean_alloc_small_object_core(sz)` writes: `sz`. -/
def smallObjectCsSz (sz : Nat) : Nat := sz

/-- The `m_cs_sz` `lean_alloc_object` writes: 0 (not a small object). -/
def objectCsSz : Nat := 0

/-- `lean_alloc_small_object_core(sz)` (mimalloc.cpp), for `0 < sz`,
`sz % 8 = 0` and `sz ≤ MI_SMALL_SIZE_MAX`: a fresh block of `sz` bytes
whose `m_cs_sz` is `sz`, or an abort (out of memory). -/
def AllocSmallObjectCore (E : RuntimeEnv) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => V.Allocated E rd sz p V' rd' ∧
      BytesAt rd' (p + Layout.offCsSz) (leBytes 2 (smallObjectCsSz sz))

/-- `mi_malloc(sz)`: null, changing nothing, or a fresh block. It never
aborts. -/
def MiMalloc (E : RuntimeEnv) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => False
  | .ok (p, V', rd') => (p = 0 ∧ V' = V ∧ rd' = rd) ∨ V.Allocated E rd sz p V' rd'

/-- `lean_alloc_object(sz)` (object.cpp), for `8 ≤ sz`: `mi_malloc`, an
abort if it returns null, and `m_cs_sz` set to 0. -/
def AllocObject (E : RuntimeEnv) (sz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => V.Allocated E rd sz p V' rd' ∧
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

/-- `lean_alloc_ctor(tag, n, ssz)` (lean.h, inline), for `tag ≤
LeanMaxCtorTag`, `n ≤ LEAN_MAX_CTOR_NUM_OBJS` (255) and `ssz ≤ 1023`: a fresh block of the
aligned size with the header of a single-threaded constructor (`m_rc =
1`, `m_cs_sz` the aligned size, `m_other = n`, `m_tag = tag`) and, when
the size was padded, its last word zero (`lean_alloc_ctor_memory`). The
fields are uninitialized. -/
def AllocCtor (E : RuntimeEnv) (tag n ssz : Nat) (V : AllocView) (rd : ByteReader) : AllocResult → Prop
  | .abort => True
  | .ok (p, V', rd') => V.Allocated E rd (align8 (ctorSize n ssz)) p V' rd' ∧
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

/-- An initialized pending block becomes the object `o`. This is not a
runtime call: it is the step at which a proof starts to treat a block it
has filled as an object. -/
def AllocView.publish (V : AllocView) (p : Nat) (o : Obj) : AllocView :=
  ⟨fun a => if a = p then some o else V.heap a, V.pending.erase (p, o.extent)⟩

end LeanFFI
