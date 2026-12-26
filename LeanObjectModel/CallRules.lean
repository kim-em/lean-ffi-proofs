/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Runtime
public import LeanObjectModel.Mark

/-!
# What a closure's code may do to the heap (the operation rules)

The trusted contract for the effect of a call into compiled Lean code
whose body this package does not see: a closure's code, called by
`lean_apply_*` (`Closure.lean`). The call is an **ownership transfer
checked against a small set of heap operations** at the granularity of
the runtime's helpers, not of Lean IR instructions:

- **Ownership tokens.** The call holds a multiset of owned references
  (`CallState.held`, a count per address). At entry every occurrence of
  a word of the arguments (`fixed ++ supplied`) that is not a tagged
  scalar gives it one (`argRefs`): `lean_apply_*` consumes each
  occurrence separately. A tagged scalar, `lean_box(0)` for an erased
  argument included, carries none.
- **Operations** (`CallStep`), each a contract of `Runtime.lean` or a
  write the code makes itself, with the authority it needs:
  - `retain`: `lean_inc_ref_n` (`IncRefN`) of an object the call can
    read: reachable from a token it holds or from a declared, initialized
    global (`CallState.Reads`). It gains the references;
  - `drop`: `lean_dec_ref` (`DecRef`, with its deletion) of a token it
    holds, which it loses;
  - `alloc`: an allocation (`AllocView.Allocated`, which every allocator
    contract's return gives) of a raw block the call then owns
    (`CallState.raw`), at a packable address;
  - `init`: writes inside a raw block it owns;
  - `publish`: a raw block that holds an object becomes that object, at
    a single-threaded count of 1: the call gains a token for it, and
    the object's references are tokens the call moves into its slots;
  - `write`: an in-place update of an object the call holds exclusively
    (a single-threaded count of 1, `lean_is_exclusive`), within its
    extent, to an object of the same extent and still exclusive: a field
    set, constructor reuse (a tag change included), an array or string
    updated in place. The old object's references come out as tokens,
    the new one's go in;
  - `free`: `lean_free_object` (`FreeObject`) of an object the call holds
    exclusively; its references come out as tokens;
  - `freeRaw`: `mi_free` of a raw block the call owns;
  - `reserve`: a successful zero-size `mi_malloc` (`AllocView.Reserved`,
    under `RuntimeEnv.Reserve`): a block the call may only free
    (`CallState.resv`), never write, read or publish;
  - `freeReserved`: `mi_free` of a reserved block the call owns.
- **Ends.** A return, with the call holding exactly the reference to its
  result (`resultRefs`), no raw block and no reserved block; or a permitted end
  (`CallEnd.Permitted`): a failed allocation attempt, the run's last
  transition, with its request and how it was refused (the observation
  records it, and the end is a permitted one): a resource failure (the allocator returned null, which
  `lean_alloc_object` and `lean_alloc_small_object` turn into
  `lean_internal_panic_out_of_memory`) or a size rejection (a request
  refused whatever the storage); an unconditional runtime failure; or a
  terminal panic the configuration allows (`CallPolicy.panics`). Either
  end needs a legal prefix. The observation's allocation attempts
  (`CallObs.requests`) are its `alloc` steps and its failed request,
  and its demand (`CallObs.demand`) their total. A reservation is not
  among them: a zero-size request asks for no storage the demand
  counts (`align8 0 = 0`).

`CallPost` is the trusted premise a code spec makes about the code
(the operation rules): the observation of every execution (`CallObs`, the
states it projects to and how it ended) is a legal run to its outcome.
The load-bearing claim is that **every actual execution** of the
compiled code projects onto these operations, its allocator events
included, and that the adapter's observation is that projection. A
projected state agrees with the execution's on every object and byte
outside the storage the call holds exclusively (objects it holds at
count 1, and its raw blocks); an observation with ref exchanges has one
exception of its own, the slot of a single-threaded full-slot put between
its projected take and its store, on REFST-PUTFULL's domain
(`RefOp.Words`). Inside the exclusive storage, the projection follows
these conventions:
- a call of a primitive helper (`lean_inc_ref_n`, `lean_dec_ref` and
  its `_known` form, the allocators, `lean_free_object`) is one step,
  recorded by its effect: the order of the frees inside one
  (`lean_dec_ref_known` frees an object's fields before the object,
  `DecRef` records the deletion as a whole) is not part of the trace.
  A composite helper (the copies, `lean_ensure_exclusive_*`,
  `lean_array_uset`, `lean_array_push`) projects onto several steps,
  with the intermediate states its primitive parts reach;
- a slot of an exclusive object whose reference the code moves out or
  drops before overwriting the slot, or never overwrites (reset/reuse:
  `ExpandResetReuse` takes a projected field's reference without an RC
  call and drops the discarded fields at the reset, then sets the
  fields, possibly after allocations, and skips a set of a field to
  its own old value; `lean_array_uset`'s drop of the old element) is
  projected as a `write` of a tagged scalar into the slot at the point
  the reference leaves it, moving the reference to the call, and the
  later store, if any, as a `write` of its new value. Until the store
  the projected bytes of the slot differ from the execution's; nothing
  outside the exclusive object can tell, and they agree again once the
  slot is set;
- an increment or decrement the compiler elides because its object is
  persistent (EmitC skips `lean_inc`/`lean_dec` of a value it knows is
  persistent, such as an initialized global) is projected as the
  `retain` by 1 or the `drop` it stands for: on a persistent object
  (`m_rc` 0) those helpers leave the count, and so the state, as it is.

Nothing here checks the claim; the fixtures are to run real compiled
closures against it.

Not covered yet: an application through `lean_apply_*` the code makes
(its release of the closure, an over-application's retired closure
reserved during the inner call; a direct call to code obeying the rules
is a legal run of the caller, `CallPost.nest`), an extern, the copies and `ensure_exclusive` as
single steps (they are runs of these operations), the first-use
initialization of a global (`lean_obj_once`'s cold path, which marks
the new object persistent): globals are initialized before the call.

What the rules give a caller is proved, not trusted
(`LeanObjectModel.CallSummary`, `CallPost.summary`): the view stays
consistent and the counts sound for the references the caller retains
plus the result, every object the caller's references reach keeps its
shape and its bytes other than `m_rc` at every step, the caller's
reserved blocks are untouched, and the result's reach is in the domain
of a drop.

The profile is sequential: no other thread acts during the call (PLAN.md,
*Concurrency*). Objects with multi-threaded or persistent counts may be
retained and dropped (`IncRefN` and `DecRef` model them), but only a
single-threaded object at count 1 is written, freed or published.
Mutable references and other shared mutable state are not covered:
globals are read-only roots of authority.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- The references a call's arguments transfer: one per occurrence of
each word among `args` that is not a tagged scalar. -/
def argRefs (args : List Nat) (q : Nat) : Nat := if IsScalar q then 0 else args.count q

/-- The reference a call returns: one to its result `r`, when that is
not a tagged scalar. -/
def resultRefs (r : Nat) (q : Nat) : Nat := if q = r ∧ ¬ IsScalar r then 1 else 0

/-- The state of a call, between the operations it makes: the view and
the bytes, the owned references it holds (`held`, a count per address),
the raw blocks it has allocated and not yet published or freed
(`raw`, address and size), and the blocks a zero-size `mi_malloc`
reserved for it that it has not yet freed (`resv`, address and size):
storage it may only free (`RuntimeEnv.Reserve`), never write, read or
publish. -/
structure CallState where
  view : AllocView
  bytes : ByteReader
  held : Nat → Nat
  raw : List (Nat × Nat)
  resv : List (Nat × Nat)

/-- The state at entry to a call on the argument words `args`: the
arguments' references (`argRefs`), and no raw or reserved block. -/
def CallState.entry (args : List Nat) (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨V, rd, argRefs args, [], []⟩

/-- What the call may read, and so retain: the objects reachable from a
reference it holds or from a declared, initialized global (`G`). An
address merely holding an object grants nothing. -/
def CallState.Reads (G : Nat → Prop) (s : CallState) : Nat → Prop :=
  Reachable s.view.heap fun q => 0 < s.held q ∨ G q

/-- `m_other` after an in-place update of an array, a scalar array or a
string: unchanged, or the linearity mark set (`lean_array_mark_linear`
and its scalar-array and string forms). -/
def MarkKept (other other' : Nat) : Prop :=
  other' = other ∨ (other < Layout.linearMarkMask ∧ other' = other + Layout.linearMarkMask)

/-- The layout changes an in-place update makes: a constructor to a
constructor with the same object-field count and scalar area (a field set, or
reset/reuse at the same size, `ResetReuse.mayReuse`; a tag change
included; the model keeps a constructor's scalars as bytes, so the
compiler's separate `usize` and fixed-width checks are coarsened to
the total), an array, a scalar array of the same element size, or a
string to one of its kind, with `m_cs_sz` kept and the linearity mark
kept or set (`MarkKept`). Closures and opaque objects are not updated
in place. -/
def InPlace (o o' : Obj) : Prop :=
  o'.1.csSz = o.1.csSz ∧
  match o.2, o'.2 with
  | .ctor _ sc, .ctor _ sc' => o'.1.other = o.1.other ∧ sc'.length = sc.length
  | .array .., .array .. => MarkKept o.1.other o'.1.other
  | .sarray .., .sarray .. => MarkKept o.1.other o'.1.other
  | .string .., .string .. => MarkKept o.1.other o'.1.other
  | _, _ => False

/-- A string's bytes are valid UTF-8 (the core library's strict
decoder, `String.fromUTF8?`) and its length in characters is their
characters' count (trusted: docs/TRUST.md): the `m_size`/`m_length`
pair of every string Lean makes from a `String`. -/
def Utf8Length (data : List UInt8) (len : Nat) : Prop :=
  (String.fromUTF8? ⟨data.toArray⟩).map String.length = some len

instance (data : List UInt8) (len : Nat) : Decidable (Utf8Length data len) :=
  inferInstanceAs (Decidable (_ = _))

/-- A constructor's padding, the bytes of its last word past its
fields and scalars, is zero, as `lean_alloc_ctor_memory` leaves it and
field stores keep it (`lean_sharecommon_eq` compares it). Other kinds
have no padding here. -/
def ZeroPadded (rd : ByteReader) (p : Nat) (o : Obj) : Prop :=
  ∀ objs sc, o.2 = .ctor objs sc →
    ∀ x, p + Layout.ctorObjsOff + 8 * objs.length + sc.length ≤ x → x < p + o.extent → rd x = some 0

/-- The largest request a resource failure may be of, in the address
profile `A`: the largest range free storage can hold, from the first
nonzero aligned coordinate (8) to the profile's `top`, within the
allocator build's own ceiling (`mallocMax`). A larger request fails
whatever the storage, a size rejection (in `aarch64_va48`, a
`ByteArray` of scalar capacity `2 ^ 48 - 24` passes Lean's own checks
and asks for `2 ^ 48` bytes).

The profile bounds storage in three places: every granted block lies
wholly below `A.top` (`CallStep.alloc`, through the grant's
`RuntimeEnv.fresh_ok`), so does every gap counted as room
(`AllocView.Room`), and the largest resource failure is derived from it
(here). `Packable`'s bound is not the profile's: it is the runtime's
worklist encoding of an object's base (six header bytes, object.cpp
`get_next`), `2 ^ 48` whatever the profile; a granted block's base must
be packable (`CallStep.alloc`), and so must every start a room witness
offers (`AllocView.Room`). -/
def oomMax (A : AddrProfile) : Nat := min (A.top - 8) mallocMax

/-- No task with a tracked count is reachable from `a`: the part of a
drop's domain (`DropPre`) the rules ask of each drop rather than of
everything the call can read (a drop's domain per drop, not the call's
whole reach), since
the deletion of a task (`deactivate_task`) is not modelled. A call may
read, retain and pass on a task it does not drop. -/
def TaskFree (H : LeanHeap) (a : Nat) : Prop :=
  ∀ c, Reachable H (· = a) c → ∀ o, H c = some o → (rcKind o.1.rc).logical.isSome →
    ∀ size fs, o.2 ≠ .sealed .task size fs

/-- One operation of a call (the operation rules), under the storage
environment `E` and the declared globals `G`. Each changes the view and
the bytes as the runtime contract it names does, or, for the code's own
writes, only inside storage the call owns, and moves the call's tokens
as described in the module docstring. -/
inductive CallStep (E : RuntimeEnv A) (G : Nat → Prop) : CallState → CallState → Prop
  /-- `lean_inc_ref_n(a, n)` of an object the call can read, `n` a
  `size_t`. -/
  | retain {s : CallState} {a n : Nat} {V' : AllocView} {rd' : ByteReader} :
      s.Reads G a → n < addrSpace → IncRefN a n s.view s.bytes (.ok (V', rd')) →
      CallStep E G s ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩
  /-- `lean_dec_ref(a)` of a reference the call holds, reaching no
  task (`TaskFree`). -/
  | drop {s : CallState} {a : Nat} {V' : AllocView} {rd' : ByteReader} :
      0 < s.held a → TaskFree s.view.heap a → DecRef a s.view s.bytes (.ok (V', rd')) →
      CallStep E G s ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩
  /-- An allocation of a raw block of `n` bytes at a packable address,
  wholly below the profile's `top` (which the grant implies,
  `RuntimeEnv.fresh_ok`; stated for the grant lemmas), and no larger
  than the allocator build grants (`mallocMax`, its own per-request
  ceiling, which the profile's range does not imply in a wide one). -/
  | alloc {s : CallState} {n p : Nat} {V' : AllocView} {rd' : ByteReader} :
      Packable p → p + n ≤ A.top → n ≤ mallocMax → s.view.Allocated E s.bytes n p V' rd' →
      CallStep E G s ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩
  /-- Writes of `m` bytes at `q`, inside a raw block the call owns. -/
  | init {s : CallState} {p n q m : Nat} {rd' : ByteReader} :
      (p, n) ∈ s.raw → p ≤ q → q + m ≤ p + n → WritesOnly s.bytes rd' q m →
      CallStep E G s ⟨s.view, rd', s.held, s.raw, s.resv⟩
  /-- A raw block of the object's extent that holds the object `o`, at a
  single-threaded count of 1 and not a task, becomes it: the call gains
  the reference to it and moves one token into each of its reference
  slots. -/
  | publish {s : CallState} {p : Nat} {o : Obj} :
      (p, o.extent) ∈ s.raw → ObjAt A s.bytes p o → o.1.rc = 1 → AllocHeader o →
      ZeroPadded s.bytes p o →
      (∀ size fs, o.2 ≠ .sealed .task size fs) → (∀ q, o.2.refs.count q ≤ s.held q) →
      CallStep E G s ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + if q = p then 1 else 0, s.raw.erase (p, o.extent), s.resv⟩
  /-- An in-place update of an object `o` at `a` that the call holds
  exclusively to `o'`, of the same extent and kind (`InPlace`), still
  exclusive, not a task
  and allocator-backed as its kind requires, not referring to itself,
  whose references are tokens the call holds or `o`'s. Only `a`'s extent
  is written. A string valid as UTF-8 with its length its characters'
  count stays so (`Utf8Length`): compiled code changes a string's bytes
  only through the runtime's string operations (`lean_string_push`,
  which encodes the `Char` it is given, `lean_string_append`,
  `lean_string_utf8_set` and the other exported helpers; lean.h's inline
  code writes no string byte but `lean_string_push`'s fast path and the
  linearity mark in `m_other`), each of which leaves a valid string
  given valid operands: `lean_string_append` copies its operand's bytes
  unchecked, and `lean_mk_string_unchecked`, which makes the compiler's
  literals, takes its bytes as valid, so a string is valid when what it
  was made from was; a string made from bytes nothing checked is
  outside. -/
  | write {s : CallState} {a : Nat} {o o' : Obj} {rd' : ByteReader} :
      0 < s.held a → s.view.heap a = some o → o.1.rc = 1 → o'.1.rc = 1 →
      o'.extent = o.extent → InPlace o o' → AllocBacked s.view a o' →
      (∀ size fs, o'.2 ≠ .sealed .task size fs) →
      a ∉ o'.2.refs → (∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q) →
      WritesOnly s.bytes rd' a o.extent → ObjAt A rd' a o' → ZeroPadded rd' a o' →
      (∀ cap len data cap' len' data', o.2 = .string cap len data →
        o'.2 = .string cap' len' data' → Utf8Length data len → Utf8Length data' len') →
      CallStep E G s ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩
  /-- `lean_free_object(a)` of an object `o` the call holds exclusively,
  of a kind it frees: its references come out as tokens. -/
  | free {s : CallState} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader} :
      0 < s.held a → s.view.heap a = some o → o.1.rc = 1 → FreeObjectKind o.2 →
      FreeObject a s.view s.bytes (.ok (V', rd')) →
      CallStep E G s ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q, s.raw, s.resv⟩
  /-- `mi_free` of a raw block the call owns. -/
  | freeRaw {s : CallState} {p n : Nat} {rd' : ByteReader} :
      (p, n) ∈ s.raw → WritesOnly s.bytes rd' p n →
      CallStep E G s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩
  /-- A successful zero-size `mi_malloc` (`MiMalloc`'s `sz = 0` arm): a
  block of `mimalloc`'s minimum size reserved for the call
  (`AllocView.Reserved`, under `E.Reserve`), which it may only free. -/
  | reserve {s : CallState} {p : Nat} {V' : AllocView} {rd' : ByteReader} :
      s.view.Reserved E s.bytes (miMallocExtent 0) p V' rd' →
      CallStep E G s ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩
  /-- `mi_free` of a block reserved for the call (`mi_free_size(p, 0)`
  after `mi_malloc(0)`), writing only the block. -/
  | freeReserved {s : CallState} {p n : Nat} {rd' : ByteReader} :
      (p, n) ∈ s.resv → WritesOnly s.bytes rd' p n →
      CallStep E G s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩

/-- A run of operations from `s` through the states `tr`, in order, to
the last one. -/
inductive LegalRun (E : RuntimeEnv A) (G : Nat → Prop) : CallState → List CallState → CallState → Prop
  | refl (s : CallState) : LegalRun E G s [] s
  | step {s₁ s₂ s₃ : CallState} {tr : List CallState} :
      CallStep E G s₁ s₂ → LegalRun E G s₂ tr s₃ → LegalRun E G s₁ (s₂ :: tr) s₃

/-- The ends of a call other than a return. A failed allocation attempt
is the call's last transition: its request and how it was refused are
the end's (`CallEnd.Permitted`: an `outOfMemory n` for `0 < n ≤ oomMax A`,
a size rejection always): the allocator ran out of storage
(`outOfMemory`), or the size was rejected whatever the storage
(`sizeRejected`). -/
inductive CallEnd where
  /-- A resource failure: a request of `n` bytes that free storage could
  serve (`n ≤ oomMax A`, the largest block free storage can hold, within
  the allocator's limit) for which the
  allocator returned null, and the
  runtime ended the process (`lean_internal_panic_out_of_memory`, from
  `lean_alloc_object`, `lean_alloc_small_object` and the other
  allocation paths). More free storage could have served it. -/
  | outOfMemory (n : Nat)
  /-- A size rejection: a request of `n` bytes refused for its size, so
  that no amount of free storage would serve it: a size computation's
  checked overflow (`lean_internal_panic_overflow`, as
  `lean_alloc_array`'s for a capacity past `2 ^ 60`), a size past the
  allocator's limit (`mallocMax`, for which mimalloc returns null
  whatever its state) or past the largest block free storage holds
  (`oomMax A`), a capacity that is not a scalar
  (`lean_mk_empty_byte_array` calls `lean_internal_panic_out_of_memory`
  before any allocation), and `BigNat`'s size cap
  (`lean_bignum_panic_out_of_memory`). `n` is the request's
  mathematical size. -/
  | sizeRejected (n : Nat)
  /-- A runtime failure that ends the process whatever the
  configuration and is not about a request:
  `lean_internal_panic_unreachable` and the other forms of
  `lean_internal_panic`. -/
  | internal
  /-- A terminal `panic!`: `lean_panic_fn` when `LEAN_ABORT_ON_PANIC` is
  set or `lean_set_exit_on_panic(true)` was called, which exits through
  `lean_io_exit`. A `panic!` whose `lean_panic_fn` returns its default is
  not an end: the call goes on. -/
  | panic

/-- What a call's configuration allows besides out of memory: whether
it may end in a terminal panic. -/
structure CallPolicy where
  panics : Prop

/-- The ends a policy permits: a resource failure of a request of a
positive size the allocator may grant, which mimalloc may refuse in any
state (apparent room in the view does not force it to succeed); a size
rejection; an unconditional runtime failure; and a terminal `panic!`
when the configuration allows one. -/
def CallEnd.Permitted (A : AddrProfile) (P : CallPolicy) : CallEnd → Prop
  | .outOfMemory n => 0 < n ∧ n ≤ oomMax A
  | .sizeRejected _ => True
  | .internal => True
  | .panic => P.panics

/-- What an adapter observes of a call: the states its execution
projects to, operation by operation, after the entry state, and, for an
abort, how it ended. -/
structure CallObs where
  states : List CallState
  ending : Option CallEnd

/-- The block granted between two consecutive observed states: the raw
block an `alloc` step adds at the head of `raw`, the only operation that
lengthens it (`CallStep.grant_alloc`). -/
def CallState.grant (s t : CallState) : List (Nat × Nat) :=
  if t.raw.length = s.raw.length + 1 ∧ t.raw.tail = s.raw then t.raw.take 1 else []

/-- The reservation made in the step from `s` to `t`, if it is a
`reserve` (`resv` gains one block at its head): the reserved block's
address, the allocator's answer to that zero-size request. -/
def CallState.reservation (s t : CallState) : List Nat :=
  if t.resv.length = s.resv.length + 1 ∧ t.resv.tail = s.resv then (t.resv.take 1).map (·.1) else []

/-- The blocks granted along the states `tr` from `s`, in order. -/
def CallState.grants : CallState → List CallState → List (Nat × Nat)
  | _, [] => []
  | s, t :: tr => s.grant t ++ t.grants tr

/-- The request of an end, if it is a failed allocation attempt. -/
def CallEnd.request : CallEnd → List Nat
  | .outOfMemory n => [n]
  | .sizeRejected n => [n]
  | _ => []

/-- The allocation attempts of the observed execution from `s`, in
order (the observation is the execution's): the sizes of the blocks granted, then the request
of the failed attempt it ended with, if any. The events are the
observation's: its `alloc` steps and its end. -/
def CallObs.requests (obs : CallObs) (s : CallState) : List Nat :=
  (s.grants obs.states).map (·.2) ++ (obs.ending.map CallEnd.request).getD []

/-- The storage the observed execution from `s` asks for: its requests,
each rounded up to a word (the alignment of an object address), summed.
Blocks that are live together are counted together, and so is a block
freed before a later request (an upper bound on the peak of the
positive-size blocks the call allocates). Zero-size reservations
(`CallState.resv`) are not counted, though the allocator gives each a
minimum block that is live until it is freed: the demand is the budget
the call's room and its allocator's service are judged by (`AllocServes`,
which counts only positive requests), not a bound on all the storage the
call may occupy. -/
def CallObs.demand (obs : CallObs) (s : CallState) : Nat := ((obs.requests s).map align8).sum

/-- **The trusted effect contract of a call** on the argument words
`args` from `V` and `rd` (the operation rules), for the observation `obs` of
its execution: the observed states are a legal run from the entry state
(`CallState.entry`). A return of `r`, a 64-bit word, ends in the state
it returns, holding exactly the reference to `r` (`resultRefs`), no
raw block and no reserved block, with no end reason; an abort ends the run in a permitted
end. The observation is the projection of the actual execution, which
the adapter supplies; the summary's frame holds at each of its states
(`CallPost.trace`). -/
def CallPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) (obs : CallObs) : Outcome (Nat × AllocView × ByteReader) → Prop
  | .ok (r, V', rd') => r < addrSpace ∧ obs.ending = none ∧
      ∃ s, LegalRun E G (CallState.entry args V rd) obs.states s ∧
        s.view = V' ∧ s.bytes = rd' ∧ s.held = resultRefs r ∧ s.raw = [] ∧ s.resv = []
  | .abort => (∃ s, LegalRun E G (CallState.entry args V rd) obs.states s) ∧
      ∃ why, obs.ending = some why ∧ why.Permitted A P

/-! ## Interleaved observations -/

/-- **Which ref helper a ref exchange is** (trusted, docs/TRUST.md;
Init/System/ST.lean, io.cpp:1557-1612 in v4.38.0-rc1): `lean_st_ref_swap`
(`Ref.swap`; `Ref.set` is the swap with its result dropped), `lean_st_ref_take`
(`Ref.take`) or `lean_st_ref_put` (`Ref.put`). The adapter takes it from the
helper that ran, but for a single-threaded put into a full slot, which it
projects as a `take` of the old word, the call's drop of it, and a `put`
into the null slot (REFST-PUTFULL, `RefOp.Words`). The exchange's words are
the helper's (`RefOp.Words`). -/
inductive RefOp where
  | swap
  | take
  | put
  deriving DecidableEq

/-- **One event of a call's execution among other threads**: an
operation of the call's (`own t`, the call state it leads to); one
modelled step of the other threads' (`env V rd`, the view and bytes it
leaves): the call's own references and tokens are unchanged by it; the
call's `lean_mark_mt(w)` (`mark w reqs V rd`, its walk's worklist
growth requests, in bytes, in order, and the view and bytes at its
walk's finish, the other threads' changes between its start and its
finish included: its walk's iterations interleave with their steps;
the adapter records their steps before the start or after the finish,
and all of them around a mark that returns at once, a scalar's or a
shared root's, as `env` events, so the mark event spans exactly the
walk, and a mark that returns at once changes nothing); or the
call's exchange of a ref `x`'s slot by the helper `k` (`refSwap k x t`, the call state it
leads to: a swap, set, take or put, `RefSwapEffect`, one step from the
state the events before it leave: on the atomic path a swap's
compare-and-swap or a take's or put's exchange, on the single-threaded
path a plain read and store). The observation has one `env` event per other
threads' step outside a mark (the lift asks one `OtherStep` of each,
`ILifts`): several between two of the call's operations are consecutive
events, and they may come before its first operation or after its
last, or inside a mark. -/
inductive CallEvent where
  | own (t : CallState)
  | env (V : AllocView) (rd : ByteReader)
  | mark (w : Nat) (reqs : List Nat) (V : AllocView) (rd : ByteReader)
  | refSwap (k : RefOp) (x : Nat) (t : CallState)

/-- The call state `s` at the view `V` and bytes `rd`, its references and
tokens kept: as other threads' steps leave it. -/
def CallState.withView (s : CallState) (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨V, rd, s.held, s.raw, s.resv⟩

/-- The call state after the event `e` from `s`. -/
def CallEvent.next (s : CallState) : CallEvent → CallState
  | .own t => t
  | .env V rd => s.withView V rd
  | .mark _ _ V rd => s.withView V rd
  | .refSwap _ _ t => t

/-- The call states after each of the events, in order, from `s`. -/
def CallEvent.states : CallState → List CallEvent → List CallState
  | _, [] => []
  | s, e :: evs => e.next s :: CallEvent.states (e.next s) evs

/-- **How a call among other threads ends, aborting**: an end of the
sequential calls' (`ordinary`, a failed allocation, a rejection, an
internal failure or a panic), or the failure of the call's own
`lean_mark_mt(w)` (`markFailed w prior n V rd`): its walk's worklist
growth request of `n` bytes refused after the requests `prior` granted
(`std::bad_alloc` from `new[]`, which no frame of the runtime library
catches: under the uncaught premise, `MarkResult.uncaught`, the call
ends there; the `lean` executable's own catch, `src/util/shell.cpp:358`,
is outside it), the view and bytes at the failure. -/
inductive ICallEnd where
  | ordinary (why : CallEnd)
  | markFailed (w : Nat) (prior : List Nat) (n : Nat) (V : AllocView) (rd : ByteReader)

/-- The allocation requests of an end: an ordinary end's (`CallEnd.request`),
or the failed mark's granted growth requests and the refused one. -/
def ICallEnd.request : ICallEnd → List Nat
  | .ordinary why => why.request
  | .markFailed _ prior n _ _ => prior ++ [n]

/-- **What an adapter observes of a call executing among other
threads**: its events, its operations and the other threads' changes to
the view and bytes between them, in order, and, for an abort, how it
ended. -/
structure ICallObs where
  events : List CallEvent
  ending : Option ICallEnd

/-- The sequential observation as an interleaved one: each state an
operation's, no other thread's event. -/
def CallObs.toI (obs : CallObs) : ICallObs := ⟨obs.states.map .own, obs.ending.map .ordinary⟩

/-- The allocation requests of an event from `s`: the size of the block
an operation granted (`CallState.grant`), a mark's worklist growth
requests, and none of another thread's step or a ref exchange (which
keeps the call's tokens, `RefSwapEffect`). -/
def CallEvent.request (s : CallState) : CallEvent → List Nat
  | .own t => (s.grant t).map (·.2)
  | .mark _ reqs _ _ => reqs
  | _ => []

/-- The allocation requests of the events `evs` from `s`, in order. -/
def CallEvent.requests : CallState → List CallEvent → List Nat
  | _, [] => []
  | s, e :: evs => e.request s ++ CallEvent.requests (e.next s) evs

/-- The allocation attempts of the interleaved observation from `s`, in
order: its events' (the blocks its operations were granted, its marks'
worklist growth requests), then its end's, if it ended in a failed
request. The other threads' requests are not the call's. -/
def ICallObs.requests (io : ICallObs) (s : CallState) : List Nat :=
  CallEvent.requests s io.events ++ (io.ending.map ICallEnd.request).getD []

/-- The storage the interleaved observation from `s` asks for, as
`CallObs.demand` counts it: its requests, each rounded up to a word,
summed. A mark's growth requests are its `buffer`'s `new char[]`s, not
Lean allocator requests (`AllocServes` promises service for the latter
only); they are counted in the same budget. -/
def ICallObs.demand (io : ICallObs) (s : CallState) : Nat := ((io.requests s).map align8).sum

/-- **The words of a ref exchange**, the slot's old word `v` and new word
`v'` (`lean_st_ref_swap`, `Ref.set`, `lean_st_ref_take`, `lean_st_ref_put`,
io.cpp:1529-1612): not both null. A swap or set exchanges a non-null word
for a non-null one; a take leaves the slot null (`v' = 0`); a put fills a
null slot (`v = 0`). Null and scalar words carry no reference
(`ObjBody.refs`). -/
def RefSwapWords (v v' : Nat) : Prop :=
  v ≠ 0 ∨ v' ≠ 0

/-- **The words each ref helper exchanges** (trusted, docs/TRUST.md), the
slot's old word `v` and new word `v'` (io.cpp:1557-1612, v4.38.0-rc1):
- a swap (or set) exchanges a non-null word for a non-null one: on the
  atomic path it spins while the slot is null (another thread's take or
  get has it out), on the single-threaded path a null slot is
  `lean_internal_panic`, an abort;
- a take leaves the slot null, from a non-null word, waiting or aborting
  likewise;
- a put fills a null slot (`Ref.put` follows a `Ref.take`, the protocol
  of `Ref.modify`, so no other thread's swap, take or put, and no get
  window, intervenes). A put into a full slot is outside the protocol and
  not this effect. On the atomic path, `v = 0` is the put's **empty-slot
  precondition** (REFST-PUTFULL-MT), the caller's: the runtime asserts it
  (io.cpp:1576-1585, `lean_assert(old == nullptr)`; unchecked in a release
  build, which would leak the displaced word). A call following the
  `Ref.take`/`Ref.put` protocol meets it; `Ref.put` is `unsafe` and leaves
  the protocol to its caller (Init/System/ST.lean), so a compiled call
  outside the protocol, like a foreign one, must meet it too. The
  single-threaded put decrements the old word before its store
  (io.cpp:1587-1591); the adapter projects it as three events (REFST-PUTFULL):
  a take of the old word (to null), the call's drop of it (`CallStep.drop`),
  and a put into the null slot. An old word that is a scalar carries no
  reference and its decrement does nothing, so that case is the take and
  the put, with no drop. The projected null is not a physical write: the
  slot still holds the old word until the store. The projection is the
  adapter's, not the get window's stale-slot protocol, and it is exact on
  its domain: the receiver single-threaded; for an old word that is an
  object (a scalar one has no drop), the drop not freeing the receiver
  (the deletion's freed objects `F`, `r ∉ F`), the drop non-reentrant
  (`DropPre`'s domain, whose deletion runs no finalizer), and the old word
  reaching no task at a tracked count (`TaskFree`, which `CallStep.drop`
  asks: a put whose old word reaches such a task, even one its decrement
  leaves alive, is outside the projection). The clause `r ∉ F` excludes no
  defined execution: a drop that freed the receiver would leave
  `lean_st_ref_put` storing into freed storage. Proved sufficient
  conditions for it: the receiver reachable, in the projected heap, from a
  reference counted outside the heap besides the dropped one, the dropped
  one counted too (`Deletion.keeps_reach`, `Deletion.reslot_held`, under
  `RCSoundMT`: a receiver with its own counted reference, or borrowed
  through a counted chain of parents' fields); they are not necessary (a
  parent kept only by its own edge, `PutCycleST.selfEdge`). On the domain
  nothing reads the slot until the store: the path is single-threaded, a
  drop runs no mark, and the drop's deletion (no finalizer, task or
  promise handling on this domain), even through a cycle from the old
  word back to the receiver, reads only the bodies of the objects it
  frees, so the deletion on the execution's heap, whose slot still holds
  the old word, is the projected one with the slot put back
  (`Deletion.reslot`, proved of the heaps, not the bytes). The slot,
  between the take and the store, is then the one further exception, for
  an observation with ref exchanges (`ICallObs`; a `CallPost` run records
  none), to the byte agreement outside the storage the call holds
  exclusively (`CallPost`), the receiver not being the call's
  exclusively; that agreement is the adapter's trusted convention, which
  the lemma does not prove.
The words are checked locally, at the slot: a slot is null after a take,
or while another thread's `lean_st_ref_get` holds its word out (its
window); a put into such a slot meets these words, and it is the lift
that asks no window be open (`RefSwapEffect.ownStepPut`). A Lean value is
never null, so a stored word is null only by a take.
Each is a `RefSwapWords` (`RefOp.Words.refSwapWords`). -/
def RefOp.Words : RefOp → Nat → Nat → Prop
  | .swap, v, v' => v ≠ 0 ∧ v' ≠ 0
  | .take, v, v' => v ≠ 0 ∧ v' = 0
  | .put, v, v' => v = 0 ∧ v' ≠ 0

/-- A helper's words are not both null. -/
theorem RefOp.Words.refSwapWords {k : RefOp} {v v' : Nat} (h : k.Words v v') : RefSwapWords v v' := by
  cases k with
  | swap => exact .inl h.1
  | take => exact .inl h.1
  | put => exact .inr h.2

/-- **The path of a ref exchange** at the receiver's count `rc` at the
exchange, storing `v'`, over the heap `H` (`ref_maybe_mt`, io.cpp:1529:
`lean_is_mt || lean_is_persistent`, `rc ≤ 0`):
- the atomic path (`rc ≤ 0`: multi-threaded, persistent, or a stuck
  single-threaded count, which is negative): put and swap mark the stored
  word first (`mark_mt`, unconditionally, a stuck receiver included), so
  at the exchange it is null (a take), a scalar, or an allocated object
  whose count is not `is_unshared`;
- the single-threaded path (`0 < rc`): a plain read and store, with no
  marking, so nothing is asked of `v'`. It is lifted as the call's own
  in-place store into the ref (`RefSwapEffect.ownRefUpd`), given the
  store's authority (`RefSwapDom`). -/
def RefSwapPath (H : LeanHeap) (rc : Int) (v' : Nat) : Prop :=
  (rc ≤ 0 ∧
    (v' = 0 ∨ IsScalar v' ∨
      ∃ o', H v' = some o' ∧ isUnshared o'.1.rc = false)) ∨
  0 < rc

/-- **The call's exchange of a ref `x`'s slot by the helper `k`** (trusted,
docs/TRUST.md), from `s` to `t`, in v4.38.0-rc1 (io.cpp `lean_st_ref_swap`,
`lean_st_ref_take`, `lean_st_ref_put`; `Ref.set` is the swap with its
result dropped, Init/System/ST.lean). Here `x` is a ref the call reads
(`CallState.Reads`) holding the word `v`. The call exchanges `v` for a
word `v'` whose reference it holds, the words the helper's (`RefOp.Words`:
a swap's both non-null, a take's `v'` null, a put's `v` null), on the path
its count takes (`RefSwapPath`):
- the atomic one, at `rc ≤ 0` (a stuck single-threaded receiver
  included), where the stored word is shared or null; it is lifted as the
  call's own exchange (`RefSwapEffect.ownStepPut`), a put only with no get
  window open on the ref;
- the single-threaded one, at `0 < rc`, lifted as the call's own in-place
  store into the ref (`RefSwapEffect.ownRefUpd`) when the call or its
  caller's frame holds the ref, or, held by neither beyond what the
  store takes in, an object the call reaches has an owning edge to it (a ref borrowed from a field, `@& Ref`,
  REFST-BORROW; `RefSwapDom`).
The ref's header is kept. Its reference to `v'` is the call's to give up,
and its reference to `v` the call gains (`ObjBody.refs`: none for a null or
a scalar). Only its extent is written, to bytes that encode it. The call's
tokens are kept.

A swap's or put's marking of `v'` on the atomic path (`lean_mark_mt`) is a
`mark` event of its own, before this one; a take stores null and marks
nothing. The contract asks for the state it leaves, not the
mark event: a mark that returns at once changes nothing (`IRun.mark`), and
the adapter may leave it out.

On the single-threaded path, a null old word is an abort for a swap, set
or take (`lean_internal_panic`), so it is not this effect. A put into a
full slot, on either path, is not this effect (`RefOp.Words`); both are
outside the `Ref.take`/`Ref.put` protocol. The single-threaded put
decrements the old word before its store (io.cpp:1587-1591), an order no
exchange followed by a drop models: the adapter projects it as a take of
the old word, the call's drop of it and a put into the null slot, on the
domain `RefOp.Words` states (REFST-PUTFULL). On the atomic path an empty
slot is the put's precondition (`RefOp.Words`, REFST-PUTFULL-MT), which the
runtime asserts.

No ref exchange is a sequential operation (`CallStep`), so an
observation of operations alone (`obs.toI`, all `own` events) has no
`refSwap`; a sequential execution observed as events may have one
(`ICallObs.SeqX`, which `CodeSpec.LegalI`'s sequential clause asks, S2). -/
def RefSwapEffect (A : AddrProfile) (G : Nat → Prop) (k : RefOp) (s : CallState) (x : Nat)
    (t : CallState) : Prop :=
  ∃ (o : Obj) (size v v' : Nat) (rd' : ByteReader),
    s.Reads G x ∧ s.view.heap x = some o ∧ o.2 = .sealed .ref size [v] ∧
    k.Words v v' ∧ RefSwapPath s.view.heap o.1.rc v' ∧
    (∀ q, (ObjBody.sealed .ref size [v']).refs.count q ≤ s.held q) ∧
    WritesOnly s.bytes rd' x o.extent ∧ ObjAt A rd' x (o.1, .sealed .ref size [v']) ∧
    t = ⟨{ s.view with heap := s.view.heap.set x (o.1, .sealed .ref size [v']) }, rd',
      fun q => s.held q + o.2.refs.count q - (ObjBody.sealed .ref size [v']).refs.count q,
      s.raw, s.resv⟩

/-- **A run of operations among other threads' changes** from `s`
through the events `evs` to the last state: each own event an operation
of the rules (`CallStep`) from the state before it, each other threads'
event replacing the view and bytes, the call's references and tokens
kept. Which changes the other threads may make is not the call's rule
but the rely's (`OtherStep`, asked where the run is lifted, `ILifts`).
Each of the call's operations of an `own` event is one atomic step here,
from the state the events before it leave, and so is a ref exchange
(`refSwap`, one step on either path); a mark (`mark`) is the one event
other threads' steps fall inside, between its walk's start and finish.
An execution in which another thread's step falls inside one of the
call's other operations (between a shared count's check and its write,
say) is not represented. Such executions are
not yet covered (queued as OPSPLIT): an operation they arise in needs
splitting into its atomic parts, as `lean_mark_mt` is (`MarkSplit`).
In v4.38.0-rc1 these are `retain` and `drop` of a
thread-shared count near the sticky bands (a relaxed sticky test, then
the atomic update, lean.h `lean_inc_ref_n`, object.cpp
`lean_dec_ref_cold`), `retain` above `LEAN_RC_INC_MAX` of one
(`lean_inc_ref_huge_n`'s chunks), and a `drop` whose deletion cascade
reaches a thread-shared object (`lean_del_core`'s per-field `dec`);
the other operations touch only single-threaded, persistent or
call-owned storage, or are one allocator call or one atomic update.
Two of the call's operations on shared storage are events of their own:
- `lean_mark_mt(w)` (`mark`), whose walk interleaves with the other
  threads' steps: of a root the call holds a reference to (or a scalar):
  every call of `lean_mark_mt` in v4.38.0-rc1
  marks an object whose reference the calling thread owns, an `obj_arg` or a fresh object
  (io.cpp 1581 `lean_st_ref_put`, 1598 `lean_st_ref_swap`, 1694 `lean_runtime_mark_multi_threaded`;
  object.cpp 570 (`lean_thunk_get_core`, 550-584: a shared thunk's result r from `lean_apply_1`, guarded at 569),
  676 `mark_mt_fn`, object.cpp 953 (`resolve_core`): on a task-manager thread, a task's result (no call's own mark event), or, through `lean_promise_resolve` (1401), a fresh `some value` the calling thread builds,
  1237 `alloc_task`'s closure,
  1334 a fresh bind closure; uv/signal, tcp, timer and udp's fresh handles, tcp/udp send's `obj_arg`
  array, uv/util.h's fresh promise). Compiled code reaches marking only through these, so the
  compiler passes an owned reference (incrementing a borrowed one first). A mark of a root the call only
  borrows (a field of an object it holds) is no caller's: only foreign code calling the exported
  `lean_mark_mt` on a borrowed field would make one, and that is outside the code contracts. The root is a machine word
  (`w < addrSpace`, a `lean_object *`: `IsScalar` tests the tag bit,
  not the width), in its domain (`MarkMtPre`), returning (`MarkRet`) as
  the sequential walk from `w` over the view at the call does: to an
  empty worklist, its growth requests `reqs`, at a view and bytes where
  each object it marked holds `markMtRc` of its count at the call, its
  count word so written, the rest of each marked object's bytes as they
  were (the walk writes only `m_rc`, object.cpp:692-697, and no other
  thread writes an object the call's record reserves); what else the
  view and bytes show is the other threads' doing, as an `env` event's.
  On a scalar or a shared root it returns at once (object.cpp:685),
  changing nothing. A walk that asks for its worklist to grow (a
  spilling mark) returns with its granted requests as `reqs` (the lift's
  `MarkSegment` carries them); a walk whose growth request fails ends
  the call (`ICallEnd.markFailed`, the lift's `MarkFailSegment`).
  No mark is an operation of the legal runs (`CallStep`), so a
  sequential observation of operations (`CallObs`) has none and
  `obs.toI` no `mark` event. A sequential call's marks
  (`Runtime.markMultiThreaded` of an owned object) are its observation
  as events (`SCallPost`, `CallEvent.Seq`: each mark the whole-view
  result of the marking), which `CodeSpec.Exec` and `CodeSpec.Legal`
  read;
- a ref exchange by its helper, swap, set, take or put, on either path (`refSwap`,
  `RefSwapEffect`; only the atomic path is lifted). -/
inductive IRun (E : RuntimeEnv A) (G : Nat → Prop) : CallState → List CallEvent → CallState → Prop
  | nil (s : CallState) : IRun E G s [] s
  | own {s t u : CallState} {evs : List CallEvent} :
      CallStep E G s t → IRun E G t evs u → IRun E G s (.own t :: evs) u
  | env {s u : CallState} {V : AllocView} {rd : ByteReader} {evs : List CallEvent} :
      IRun E G (s.withView V rd) evs u → IRun E G s (.env V rd :: evs) u
  | mark {s u : CallState} {w : Nat} {reqs : List Nat} {V : AllocView} {rd : ByteReader}
      {evs : List CallEvent} :
      (IsScalar w ∨ 0 < s.held w) → w < addrSpace → MarkMtPre w s.view →
      ((IsScalar w ∨ ∃ o, s.view.heap w = some o ∧ isUnshared o.1.rc = false) →
        V = s.view ∧ rd = s.bytes) →
      MarkRet s.view.heap s.bytes w reqs V.heap rd →
      IRun E G (s.withView V rd) evs u → IRun E G s (.mark w reqs V rd :: evs) u
  | refSwap {s t u : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent} :
      RefSwapEffect A G k s x t → IRun E G t evs u → IRun E G s (.refSwap k x t :: evs) u

/-- **The ends a policy permits a call among other threads**, from the
state `s` its events reach: an ordinary end the sequential contract
permits (`CallEnd.Permitted`), or the failure of a mark from `s` (in
`IRun.mark`'s domain: a scalar or a root the call holds, a machine
word, `MarkMtPre`) at its walk's growth request of `n` bytes after the
granted requests `prior` (`MarkFailRet`, at the view and bytes of the
failure). `new[]` may refuse any request; the refusal is the C++
allocator's (`operator new`, libc `malloc` in the pinned runtime), not
the Lean allocator's that `oomMax` bounds. -/
def ICallEnd.Permitted (A : AddrProfile) (P : CallPolicy) (s : CallState) : ICallEnd → Prop
  | .ordinary why => why.Permitted A P
  | .markFailed w prior n V rd =>
      (IsScalar w ∨ 0 < s.held w) ∧ w < addrSpace ∧ MarkMtPre w s.view ∧
        MarkFailRet s.view.heap s.bytes w prior n V.heap rd

/-- **The trusted effect contract of a call among other threads** on
`args` from `V` and `rd`, for the interleaved observation `io` of its
execution: `CallPost`'s, with the observed events a run among other
threads' changes (`IRun`) from the entry state; an abort ends at the
state the events reach, in a permitted end (`ICallEnd.Permitted`). -/
def ICallPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) (io : ICallObs) : Outcome (Nat × AllocView × ByteReader) → Prop
  | .ok (r, V', rd') => r < addrSpace ∧ io.ending = none ∧
      ∃ s, IRun E G (CallState.entry args V rd) io.events s ∧
        s.view = V' ∧ s.bytes = rd' ∧ s.held = resultRefs r ∧ s.raw = [] ∧ s.resv = []
  | .abort => ∃ s, IRun E G (CallState.entry args V rd) io.events s ∧
      ∃ e, io.ending = some e ∧ e.Permitted A P s

/-- A legal run is a run among other threads' changes with none. -/
theorem LegalRun.iRun {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {tr : List CallState}
    (h : LegalRun E G s tr u) : IRun E G s (tr.map .own) u := by
  induction h with
  | refl => exact .nil _
  | step hs _ ih => exact .own hs ih

/-- The sequential observation's states are its interleaved form's. -/
theorem CallEvent.states_own (s : CallState) (tr : List CallState) :
    CallEvent.states s (tr.map .own) = tr := by
  induction tr generalizing s with
  | nil => rfl
  | cons t tr ih => simp only [List.map_cons, CallEvent.states, CallEvent.next, ih]

/-- The requests of operations alone, as events, are their grants. -/
theorem CallEvent.requests_own (s : CallState) (tr : List CallState) :
    CallEvent.requests s (tr.map .own) = (s.grants tr).map (·.2) := by
  induction tr generalizing s with
  | nil => rfl
  | cons t tr ih =>
    simp only [List.map_cons, CallEvent.requests, CallEvent.request, CallEvent.next, ih,
      CallState.grants, List.map_append]

/-- The sequential observation's requests are its interleaved form's. -/
theorem CallObs.toI_requests (obs : CallObs) (s : CallState) : obs.toI.requests s = obs.requests s := by
  simp only [ICallObs.requests, CallObs.toI, CallObs.requests, CallEvent.requests_own]
  congr 1
  cases obs.ending <;> rfl

/-- The sequential observation's demand is its interleaved form's. -/
theorem CallObs.toI_demand (obs : CallObs) (s : CallState) : obs.toI.demand s = obs.demand s := by
  simp only [ICallObs.demand, CallObs.demand, CallObs.toI_requests]

/-- A legal call's contract is its contract among other threads. -/
theorem CallPost.iCallPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : CallPost E G P args V rd obs out) : ICallPost E G P args V rd obs.toI out := by
  match out, h with
  | .ok (r, V', rd'), ⟨hr, he, s, hrun, h1⟩ => exact ⟨hr, by simp [CallObs.toI, he], s, hrun.iRun, h1⟩
  | .abort, ⟨⟨s, hrun⟩, why, he, hp⟩ => exact ⟨s, hrun.iRun, .ordinary why, by simp [CallObs.toI, he], hp⟩

/-! ## Sequential executions as events -/

/-- The call state the events `evs` lead to from `s` (`IRun`'s last state,
`IRun.after`). -/
def CallEvent.after : CallState → List CallEvent → CallState
  | s, [] => s
  | s, e :: evs => CallEvent.after (e.next s) evs

/-- **The events of a sequential execution** (trusted, docs/TRUST.md),
from `s`: no other thread's step (`env`) and no ref exchange (`refSwap`;
`CallEvent.SeqX` is the form with the call's own exchanges), and each of the call's marks the sequential
`lean_mark_mt` (`MarkMtResult`'s return, the whole view and bytes: only
the marked objects' counts written, everything else as at the mark's
start), not merely `IRun.mark`'s, which leaves what the walk does not
mark to the other threads. So a sequential mark changes nothing but the
counts it marks, as the frame of a sequential run (`IRun.seqSummary`)
needs. It restricts the events' kinds and each mark's effect only: that
an operation is legal, and a mark's requests (their sizes, `new[]`'s
growth requests) are its walk's, are the run's (`IRun`), and a failed
mark's refused request is the end's (`ICallEnd.Permitted`), both checked
by `SCallPost`, not here. -/
def CallEvent.Seq : CallState → List CallEvent → Prop
  | _, [] => True
  | _, .own t :: evs => CallEvent.Seq t evs
  | _, .env _ _ :: _ => False
  | s, .mark w _ V rd :: evs =>
      MarkMtResult w s.view s.bytes (.ret V rd) ∧ CallEvent.Seq (s.withView V rd) evs
  | _, .refSwap _ _ _ :: _ => False

/-- **A sequential end** (trusted, docs/TRUST.md) from the state `s` the
events reach: an ordinary end, or a failed mark's, the sequential
`lean_mark_mt` failing at its growth request after the granted ones
(`MarkMtResult`'s failure: only the counts written through the failing
iteration's changed, at the request after `prior`). That `prior` and
the refused size are the walk's requests is the end's
(`ICallEnd.Permitted`, `MarkFailRet`), not checked here. -/
def ICallEnd.Seq (s : CallState) : ICallEnd → Prop
  | .ordinary _ => True
  | .markFailed w prior _ V rd => MarkMtResult w s.view s.bytes (.failed (prior.length + 1) V rd)

/-- **An observation of a sequential execution** from `s` (trusted,
docs/TRUST.md): its events sequential (`CallEvent.Seq`) and its end, if
any, sequential at the state they reach. -/
def ICallObs.Seq (io : ICallObs) (s : CallState) : Prop :=
  CallEvent.Seq s io.events ∧ ∀ e, io.ending = some e → e.Seq (CallEvent.after s io.events)

/-- **A sequential call's events are its own operations and its own
`lean_mark_mt`s**: no other thread's step and no exchange of a
reference (`CallEvent.Seq` has neither). -/
theorem CallEvent.Seq.own_or_mark : ∀ {s : CallState} {evs : List CallEvent}, CallEvent.Seq s evs →
    ∀ e ∈ evs, (∃ t, e = .own t) ∨ ∃ w reqs V rd, e = .mark w reqs V rd
  | _, [], _, _, he => nomatch he
  | _, .own t :: evs, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl ⟨t, rfl⟩
    · exact CallEvent.Seq.own_or_mark (s := t) h e he
  | _, .env _ _ :: _, h, _, _ => h.elim
  | s, .mark w reqs V rd :: evs, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr ⟨w, reqs, V, rd, rfl⟩
    · exact CallEvent.Seq.own_or_mark (s := s.withView V rd) h.2 e he
  | _, .refSwap _ _ _ :: _, h, _, _ => h.elim

/-- A sequential call exchanges no reference: `CallEvent.Seq` has no
`.refSwap` event. -/
theorem CallEvent.Seq.not_refSwap {s : CallState} {evs : List CallEvent} (h : CallEvent.Seq s evs)
    (k : RefOp) (x : Nat) (t : CallState) : CallEvent.refSwap k x t ∉ evs := fun he => by
  rcases h.own_or_mark _ he with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- **The events of a sequential execution, its ref exchanges included**
(trusted, docs/TRUST.md), from `s`: `CallEvent.Seq` with the call's own
exchanges of a reference (`refSwap k x t`; `IRun.refSwap`'s
`RefSwapEffect` fixes `t` from the state before it, so nothing is asked
of the event beyond the run). `CallEvent.Seq` is its case with no
exchange (`CallEvent.seq_iff_seqX`). This is what a code's sequential
executions are asked to be among other threads (`CodeSpec.LegalI`, S2,
REFST's sequential exchanges); a result that needs exchange-freedom
(the frame of a sequential run, `IRun.seqSummary`, and `SCallPost`)
reads `CallEvent.Seq`. -/
def CallEvent.SeqX : CallState → List CallEvent → Prop
  | _, [] => True
  | _, .own t :: evs => CallEvent.SeqX t evs
  | _, .env _ _ :: _ => False
  | s, .mark w _ V rd :: evs =>
      MarkMtResult w s.view s.bytes (.ret V rd) ∧ CallEvent.SeqX (s.withView V rd) evs
  | _, .refSwap _ _ t :: evs => CallEvent.SeqX t evs

/-- **An observation of a sequential execution, its ref exchanges
included** (trusted, docs/TRUST.md), from `s`: its events
`CallEvent.SeqX` and its end, if any, sequential at the state they
reach (`ICallEnd.Seq`). `ICallObs.Seq` is its case with no exchange
(`ICallObs.seq_iff_seqX`). -/
def ICallObs.SeqX (io : ICallObs) (s : CallState) : Prop :=
  CallEvent.SeqX s io.events ∧ ∀ e, io.ending = some e → e.Seq (CallEvent.after s io.events)

/-- **`CallEvent.Seq` is `CallEvent.SeqX` with no exchange.** -/
theorem CallEvent.seq_iff_seqX : ∀ {s : CallState} {evs : List CallEvent},
    CallEvent.Seq s evs ↔ CallEvent.SeqX s evs ∧ ∀ k x t, CallEvent.refSwap k x t ∉ evs
  | _, [] => ⟨fun _ => ⟨trivial, fun _ _ _ h => nomatch h⟩, fun _ => trivial⟩
  | _, .own t :: evs => by
    rw [show CallEvent.Seq _ (.own t :: evs) = CallEvent.Seq t evs from rfl,
      show CallEvent.SeqX _ (.own t :: evs) = CallEvent.SeqX t evs from rfl, CallEvent.seq_iff_seqX]
    simp
  | _, .env _ _ :: _ => ⟨fun h => h.elim, fun h => h.1.elim⟩
  | s, .mark w reqs V rd :: evs => by
    rw [show CallEvent.Seq s (.mark w reqs V rd :: evs) =
        (MarkMtResult w s.view s.bytes (.ret V rd) ∧ CallEvent.Seq (s.withView V rd) evs) from rfl,
      show CallEvent.SeqX s (.mark w reqs V rd :: evs) =
        (MarkMtResult w s.view s.bytes (.ret V rd) ∧ CallEvent.SeqX (s.withView V rd) evs) from rfl,
      CallEvent.seq_iff_seqX]
    simp [and_assoc]
  | _, .refSwap k x t :: evs =>
    ⟨fun h => h.elim, fun h => absurd List.mem_cons_self (h.2 k x t)⟩

/-- A sequential call's events are sequential with exchanges. -/
theorem CallEvent.Seq.seqX {s : CallState} {evs : List CallEvent} (h : CallEvent.Seq s evs) :
    CallEvent.SeqX s evs :=
  (CallEvent.seq_iff_seqX.mp h).1

/-- **`ICallObs.Seq` is `ICallObs.SeqX` with no exchange.** -/
theorem ICallObs.seq_iff_seqX {io : ICallObs} {s : CallState} :
    io.Seq s ↔ io.SeqX s ∧ ∀ k x t, CallEvent.refSwap k x t ∉ io.events := by
  unfold ICallObs.Seq ICallObs.SeqX
  rw [CallEvent.seq_iff_seqX]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- A sequential observation is one with exchanges. -/
theorem ICallObs.Seq.seqX {io : ICallObs} {s : CallState} (h : io.Seq s) : io.SeqX s :=
  (ICallObs.seq_iff_seqX.mp h).1

/-- **A sequential call's events, exchanges included, are its own
operations, its own `lean_mark_mt`s and its own exchanges of a
reference**: no other thread's step. -/
theorem CallEvent.SeqX.kinds : ∀ {s : CallState} {evs : List CallEvent}, CallEvent.SeqX s evs →
    ∀ e ∈ evs, (∃ t, e = .own t) ∨ (∃ w reqs V rd, e = .mark w reqs V rd) ∨ ∃ k x t, e = .refSwap k x t
  | _, [], _, _, he => nomatch he
  | _, .own t :: evs, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl ⟨t, rfl⟩
    · exact CallEvent.SeqX.kinds (s := t) h e he
  | _, .env _ _ :: _, h, _, _ => h.elim
  | s, .mark w reqs V rd :: evs, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr (.inl ⟨w, reqs, V, rd, rfl⟩)
    · exact CallEvent.SeqX.kinds (s := s.withView V rd) h.2 e he
  | _, .refSwap k x t :: evs, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr (.inr ⟨k, x, t, rfl⟩)
    · exact CallEvent.SeqX.kinds (s := t) h e he

/-- **The trusted effect contract of a sequential call**, on `args` from
`V` and `rd`, for the observation `io` of its execution (trusted,
docs/TRUST.md): the contract among other threads (`ICallPost`) of an
observation of a sequential execution (`ICallObs.Seq`). `CallPost` is
its case of an observation of operations alone (`CallPost.sCallPost`);
this one also admits the call's own `lean_mark_mt`, spilling or not
(its growth requests counted by `ICallObs.requests`), and its failure. -/
def SCallPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) (io : ICallObs) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ICallPost E G P args V rd io out ∧ io.Seq (CallState.entry args V rd)

/-- **The trusted effect contract of a sequential call that may exchange
references** (trusted, docs/TRUST.md), on `args` from `V` and `rd`, for
the observation `io` of its execution: the contract among other threads
(`ICallPost`) of an observation of a sequential execution with its own
ref exchanges (`ICallObs.SeqX`). `SCallPost` is its case with no
exchange (`SCallPost.sCallPostX`); `CodeSpec.LegalI`'s sequential
executions meet it (`CodeSpec.LegalI.legalX`). What an exchange keeps of
the caller's part is not this contract's but its frame theorems': the
caller's part off the exchanged refs (`SCallPostX.summary`,
`SCallPostX.globalFrame`), or the part reached without passing an
exchanged ref's slot (`SCallPostX.summary_cut`,
`SCallPostX.globalFrame_cut`). -/
def SCallPostX (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) (io : ICallObs) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ICallPost E G P args V rd io out ∧ io.SeqX (CallState.entry args V rd)

/-- A sequential call's contract is the one with exchanges. -/
theorem SCallPost.sCallPostX {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : SCallPost E G P args V rd io out) : SCallPostX E G P args V rd io out :=
  ⟨h.1, h.2.seqX⟩

/-- **`SCallPost` is `SCallPostX` with no exchange.** -/
theorem SCallPostX.sCallPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : SCallPostX E G P args V rd io out) (hno : ∀ k x t, CallEvent.refSwap k x t ∉ io.events) :
    SCallPost E G P args V rd io out :=
  ⟨h.1, ICallObs.seq_iff_seqX.mpr ⟨h.2, hno⟩⟩

/-- A run's last state is where its events lead. -/
theorem IRun.after {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) : CallEvent.after s evs = u := by
  induction h with
  | nil => rfl
  | own _ _ ih => exact ih
  | env _ ih => exact ih
  | mark _ _ _ _ _ _ ih => exact ih
  | refSwap _ _ ih => exact ih

/-- The operations of a legal run are sequential events. -/
theorem CallEvent.seq_own (s : CallState) (tr : List CallState) : CallEvent.Seq s (tr.map .own) := by
  induction tr generalizing s with
  | nil => trivial
  | cons t tr ih => exact ih t

/-- The sequential observation as an interleaved one is sequential. -/
theorem CallObs.toI_seq (obs : CallObs) (s : CallState) : obs.toI.Seq s :=
  ⟨CallEvent.seq_own s obs.states, fun e he => by
    simp only [CallObs.toI, Option.map_eq_some_iff] at he
    obtain ⟨_, -, rfl⟩ := he
    trivial⟩

/-- **A legal call's contract is its sequential contract** on its
observation as events (`CallObs.toI`). -/
theorem CallPost.sCallPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : CallPost E G P args V rd obs out) : SCallPost E G P args V rd obs.toI out :=
  ⟨h.iCallPost, obs.toI_seq _⟩

/-- A run of operations alone, as events, is a legal run. -/
theorem IRun.legalRun_own {E : RuntimeEnv A} {G : Nat → Prop} :
    ∀ {s u : CallState} {tr : List CallState}, IRun E G s (tr.map .own) u → LegalRun E G s tr u
  | _, _, [], h => by cases h; exact .refl _
  | _, _, _ :: _, h => by
    cases h with
    | own hs hr => exact .step hs (IRun.legalRun_own hr)

/-- **The sequential contract on a sequential observation's events is
its contract** (the converse of `CallPost.sCallPost`). -/
theorem SCallPost.callPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : SCallPost E G P args V rd obs.toI out) : CallPost E G P args V rd obs out := by
  match out, h with
  | .ok (r, V', rd'), ⟨⟨hr, he, s, hrun, h1⟩, _⟩ =>
    refine ⟨hr, ?_, s, IRun.legalRun_own hrun, h1⟩
    cases h : obs.ending with
    | none => rfl
    | some _ => simp [CallObs.toI, h] at he
  | .abort, ⟨⟨s, hrun, e, he, hp⟩, _⟩ =>
    refine ⟨⟨s, IRun.legalRun_own hrun⟩, ?_⟩
    cases h : obs.ending with
    | none => simp [CallObs.toI, h] at he
    | some why =>
      simp only [CallObs.toI, h, Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨why, rfl, hp⟩

/-- **An abort for lack of storage** among a call's ends: an ordinary
resource failure (`outOfMemory`, a request the Lean allocator refused),
or a failed mark (`markFailed`, a worklist growth request `new[]`
refused). Neither is a size rejection, an internal failure or a panic. -/
def ICallEnd.AllocFailure : ICallEnd → Prop
  | .ordinary why => ∃ n, why = .outOfMemory n
  | .markFailed _ _ _ _ _ => True

end LeanObjectModel
