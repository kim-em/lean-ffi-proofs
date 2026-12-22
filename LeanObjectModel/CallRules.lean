/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Runtime

/-!
# What a closure's code may do to the heap (decision 26 b′)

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
  transition, with its request and how it was refused (decision 45 B,
  C): a resource failure (the allocator returned null, which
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
(decision 26 b′): the observation of every execution (`CallObs`, the
states it projects to and how it ended) is a legal run to its outcome.
The load-bearing claim is that **every actual execution** of the
compiled code projects onto these operations, its allocator events
included, and that the adapter's observation is that projection. A
projected state agrees with the execution's on every object and byte
outside the storage the call holds exclusively (objects it holds at
count 1, and its raw blocks); inside it, the projection follows these
conventions:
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
everything the call can read (decision 26 b′, question 5 a), since
the deletion of a task (`deactivate_task`) is not modelled. A call may
read, retain and pass on a task it does not drop. -/
def TaskFree (H : LeanHeap) (a : Nat) : Prop :=
  ∀ c, Reachable H (· = a) c → ∀ o, H c = some o → (rcKind o.1.rc).logical.isSome →
    ∀ size fs, o.2 ≠ .sealed .task size fs

/-- One operation of a call (decision 26 b′), under the storage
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
the end's (decision 45 C): the allocator ran out of storage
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
order (decision 45 B): the sizes of the blocks granted, then the request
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
`args` from `V` and `rd` (decision 26 b′), for the observation `obs` of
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

/-- **One event of a call's execution among other threads**: an
operation of the call's (`own t`, the call state it leads to), or one
modelled step of the other threads' (`env V rd`, the view and bytes it
leaves): the call's own references and tokens are unchanged by it. The
observation has one `env` event per such step (the lift asks one
`OtherStep` of each, `ILifts`): several between two of the call's
operations are consecutive events, and they may come before its first
operation or after its last. -/
inductive CallEvent where
  | own (t : CallState)
  | env (V : AllocView) (rd : ByteReader)

/-- The call state `s` at the view `V` and bytes `rd`, its references and
tokens kept: as other threads' steps leave it. -/
def CallState.withView (s : CallState) (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨V, rd, s.held, s.raw, s.resv⟩

/-- The call state after the event `e` from `s`. -/
def CallEvent.next (s : CallState) : CallEvent → CallState
  | .own t => t
  | .env V rd => s.withView V rd

/-- The call states after each of the events, in order, from `s`. -/
def CallEvent.states : CallState → List CallEvent → List CallState
  | _, [] => []
  | s, e :: evs => e.next s :: CallEvent.states (e.next s) evs

/-- **What an adapter observes of a call executing among other
threads**: its events, its operations and the other threads' changes to
the view and bytes between them, in order, and, for an abort, how it
ended. -/
structure ICallObs where
  events : List CallEvent
  ending : Option CallEnd

/-- The sequential observation as an interleaved one: each state an
operation's, no other thread's event. -/
def CallObs.toI (obs : CallObs) : ICallObs := ⟨obs.states.map .own, obs.ending⟩

/-- The states of an interleaved observation from `s`, as a
(sequential-shaped) observation: its allocation attempts, and so its
demand (`CallObs.demand`), are the call's own, the other threads'
events changing no token of the call's. -/
def ICallObs.proj (io : ICallObs) (s : CallState) : CallObs := ⟨CallEvent.states s io.events, io.ending⟩

/-- **A run of operations among other threads' changes** from `s`
through the events `evs` to the last state: each own event an operation
of the rules (`CallStep`) from the state before it, each other threads'
event replacing the view and bytes, the call's references and tokens
kept. Which changes the other threads may make is not the call's rule
but the rely's (`OtherStep`, asked where the run is lifted, `ILifts`).
Each of the call's operations is one atomic step here, from the state
the events before it leave: an execution in which another thread's step
falls inside one of the call's operations (between a shared count's
check and its write, say) is not represented. Such executions are
not yet covered (queued as OPSPLIT): an operation they arise in needs
splitting into its atomic parts, as `lean_mark_mt` is (`MarkSplit`).
In v4.38.0-rc1 these are `retain` and `drop` of a
thread-shared count near the sticky bands (a relaxed sticky test, then
the atomic update, lean.h `lean_inc_ref_n`, object.cpp
`lean_dec_ref_cold`), `retain` above `LEAN_RC_INC_MAX` of one
(`lean_inc_ref_huge_n`'s chunks), and a `drop` whose deletion cascade
reaches a thread-shared object (`lean_del_core`'s per-field `dec`);
the other operations touch only single-threaded, persistent or
call-owned storage, or are one allocator call or one atomic update. -/
inductive IRun (E : RuntimeEnv A) (G : Nat → Prop) : CallState → List CallEvent → CallState → Prop
  | nil (s : CallState) : IRun E G s [] s
  | own {s t u : CallState} {evs : List CallEvent} :
      CallStep E G s t → IRun E G t evs u → IRun E G s (.own t :: evs) u
  | env {s u : CallState} {V : AllocView} {rd : ByteReader} {evs : List CallEvent} :
      IRun E G (s.withView V rd) evs u → IRun E G s (.env V rd :: evs) u

/-- **The trusted effect contract of a call among other threads** on
`args` from `V` and `rd`, for the interleaved observation `io` of its
execution: `CallPost`'s, with the observed events a run among other
threads' changes (`IRun`) from the entry state. -/
def ICallPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) (io : ICallObs) : Outcome (Nat × AllocView × ByteReader) → Prop
  | .ok (r, V', rd') => r < addrSpace ∧ io.ending = none ∧
      ∃ s, IRun E G (CallState.entry args V rd) io.events s ∧
        s.view = V' ∧ s.bytes = rd' ∧ s.held = resultRefs r ∧ s.raw = [] ∧ s.resv = []
  | .abort => (∃ s, IRun E G (CallState.entry args V rd) io.events s) ∧
      ∃ why, io.ending = some why ∧ why.Permitted A P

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

theorem CallObs.toI_proj (obs : CallObs) (s : CallState) : obs.toI.proj s = obs := by
  simp only [CallObs.toI, ICallObs.proj, CallEvent.states_own]

/-- A legal call's contract is its contract among other threads. -/
theorem CallPost.iCallPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : CallPost E G P args V rd obs out) : ICallPost E G P args V rd obs.toI out := by
  match out, h with
  | .ok (r, V', rd'), ⟨hr, he, s, hrun, h1⟩ => exact ⟨hr, he, s, hrun.iRun, h1⟩
  | .abort, ⟨⟨s, hrun⟩, h1⟩ => exact ⟨⟨s, hrun.iRun⟩, h1⟩

end LeanObjectModel
