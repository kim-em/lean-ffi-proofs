# lean-object-model: Lean's object model, for proofs about code that uses it

**The split.** This repository was kim-em/lean-ffi-proofs, which had
two Lake packages, `core` and `c` (decisions 20 and 22). It now holds
`core` alone, at the repository root. The C side (the `c` package with
`LeanEnv`, the `lean.h` specification library, `LeanCImplements` and
the C fixtures, and the `bridge/` drafts) now lives in
kim-em/lean-c-ffi-proofs, which depends on this repository. This
repository has no C dependency, and CI checks that its Lake manifest
lists no packages. The sections of this plan that were about `c` have
moved to [lean-c-ffi-proofs's PLAN.md][cplan]; each place they stood
says so. That repository's [STATUS.md][cstatus], [TRUST.md][ctrust] and
[README.md][creadme] hold the C side's status, trusted inputs and usage.
The pre-split text of this repository's files is at commit 653b64a, as
history ([PLAN.md at 653b64a][oldplan]).

[cplan]: https://github.com/kim-em/lean-c-ffi-proofs/blob/main/PLAN.md
[cstatus]: https://github.com/kim-em/lean-c-ffi-proofs/blob/main/STATUS.md
[ctrust]: https://github.com/kim-em/lean-c-ffi-proofs/blob/main/TRUST.md
[creadme]: https://github.com/kim-em/lean-c-ffi-proofs/blob/main/README.md
[oldplan]: https://github.com/kim-em/lean-object-model/blob/653b64a/PLAN.md

## Goal

Give proofs about foreign code written against Lean's runtime one shared
meaning of Lean's object model: the object layouts of `lean.h`, the
representation of Lean values in memory (`LeanRepr`, with `deriving
LeanRepr` for user inductives), the heap model, the reference-counting
discipline, and the contracts of the runtime functions that compiled
code calls, over the heap model and independent of any semantics. Its
users are `asm_extern`, for x86-64 assembly proved over Kraken, and
kim-em/lean-c-ffi-proofs, for C written against `lean.h` and proved in
`lean-verified-c-compiler`'s C semantics, and others that state facts
about Lean objects in memory.

This repository has no attribute and does not read Lean's IR. Binding a
proved function to a Lean declaration is `verified_extern`'s job, and
the C statement (`LeanCImplements`), its guarantee levels and the C
proof tools are kim-em/lean-c-ffi-proofs's.

## Components

One repository, one Lake package:

| Package | Depends on | Provides |
|---|---|---|
| the repository root (Lake package `lean_object_model`, library `LeanObjectModel`) | Lean core and `Std` only | the heap model, object layouts, value representation, RC discipline, runtime contracts over the heap model |

Besides the library: `LeanObjectModelDerive` (the `deriving LeanRepr`
handler, in `derive/`) and `LeanObjectModelTests` (in `tests/`).

`asm_extern` requires this package, so it does not pull in the C
toolchain, the frontend, the compiler or a second Kraken.
kim-em/lean-c-ffi-proofs requires it too, and `verified_extern` reaches
it through that repository.

Lake reuses packages by name, so the package name is distinct from
`verified_extern`'s. The namespace is `LeanObjectModel`. Before the
split, the package was `leanffi_core`, the library `LeanFFICore` and the
namespace `LeanFFI`; `scripts/rename-from-leanffi.sed` renames
downstream code.

Labels such as Q-B or Q-E name the design questions that were settled
when the four-repository split (`lean-c-frontend`,
`lean-verified-c-compiler`, `lean-ffi-proofs`, `verified_extern`) was
approved, before `lean-ffi-proofs` became this repository and
kim-em/lean-c-ffi-proofs; the text here states each answer.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first
  commit. Every Lean file starts with:

  ```
  /-
  Copyright (c) 2026 Lean FRO, LLC.
  Released under the Apache License 2.0; see LICENSE and NOTICE.
  -/
  ```

  Every file in this repository is original work.
- **Sources.** Work from this plan and the sources recorded in
  `docs/SOURCES.md`. It starts with:
  - the pinned toolchain's `include/lean/lean.h`, `config.h` and
    `mimalloc.h`;
  - Lean's own sources at the pinned toolchain: the compiler's layout and
    signature code (`ToImpureType`, `EmitC`, `InferBorrow`), the runtime
    (`src/runtime`), and its RC model (`tests/verif/Verif/runtime/RC.lean`);
  - the companion repositories: `lean-c-frontend`,
    `lean-verified-c-compiler`, `asm_extern` and kim-em/lean-c-ffi-proofs,
    with their documentation;
  - the ISO C standards (N1570, the C17 final draft), the System V AMD64
    psABI, and the ELF gABI (for the image-level work, now
    kim-em/lean-c-ffi-proofs's).
- **Excluded.** The same exclusion as `lean-verified-c-compiler`'s
  *Ground rules*: do not use any publication whose primary subject is an
  existing verified C compiler, its memory models, or systems derived from
  it, and do not read, run or adapt any existing C compiler, verified
  compiler, formal C semantics or port of one, or their proofs. Design the
  heap model, the RC discipline and the proof tools from the requirements
  here. Tools are not excluded: the companion `lean-cc`, and the pinned
  toolchain's own compiler for building fixture harnesses and the
  runtime, are used as tools, never as sources.
- **Language and dependencies:** Lean 4 and Lake. No Mathlib.
  - **Toolchain:** the pin shared with `asm_extern`, `lean-c-frontend` and
    `lean-verified-c-compiler`, now `leanprover/lean4:v4.38.0-rc1`. Bump it
    together with them.
  - Dependencies are pinned by commit and fetched from GitHub, never
    through local paths.
  - **Dependencies:** none, beyond Lean core and `Std`. CI checks that
    the Lake manifest lists no packages and that the Lake configuration
    has no `require` (`scripts/no-dependencies.py`), so this repository
    cannot acquire a C dependency. (The rule on pinning the frontend
    moved to kim-em/lean-c-ffi-proofs. The one local-path exception, `c`
    requiring `core` through `../core`, is retired: there is no `c` in
    this repository.)
- **Proofs:** no `sorry`, no `axiom`, and no project `@[extern]` or
  `@[implemented_by]`. Every theorem a consumer relies on prints only
  `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`,
  and CI checks it.
- **CI.** From the first milestone: `lake build` of the library, the
  `deriving LeanRepr` handler and the tests, the axiom check, the
  forbidden-construct audit, the runtime fixtures, and the check that
  the package has no dependencies. Main is always green.
- **Working practice:** as in `lean-verified-c-compiler`'s PLAN.md:
  topic branches, the `decisions-ledger` skill for every question to the
  human, Codex review on green CI, squash-merge.
  - **Changes that wait for the human:** this `PLAN.md`, `docs/TRUST.md`,
    and the trusted definitions it lists (*The trust story*). Label such
    PRs `needs-human-review`.
  - **Upstream Lean.** Agents never open PRs or issues on
    `leanprover/lean4`. Proposals are drafted here and offered to the
    human, as Kraken changes are in the companion plans.

## Provenance statement

The trusted definitions here describe Lean's own runtime: its object
layouts in `lean.h`, the compiler's constructor layouts, and the runtime
functions' behaviour. They are written from those sources and from the
companion repositories' public interfaces. (The C-level statements,
over `lean-verified-c-compiler`'s C semantics, moved to
kim-em/lean-c-ffi-proofs.)

## The trust story

What a user of `LeanCImplements` (kim-em/lean-c-ffi-proofs) trusts
from this repository, listed in `docs/TRUST.md` with each item's
evidence. The rows hold at both of that repository's guarantee levels
(`clang` and `lvcc`). Another statement built on this package trusts
the rows its definitions use: a footprint fact of `asm_extern`'s, say,
rests on the `Encodes` and `LeanRepr` rows, and the premises about
calls (the sequential and multi-threaded rows, closures,
`LEAN_ABORT_ON_NONLINEAR`) concern statements about calls through the
runtime contracts.

| Trusted | Evidence |
|---|---|
| `Encodes`: the runtime builds objects as the heap model says | layouts proved from `lean.h`'s AST (in kim-em/lean-c-ffi-proofs); fixtures against the runtime's objects (load-bearing at that repository's `clang` level) |
| `LeanRepr` instances for core types | fixtures: values built by Lean code, by the runtime and by compaction |
| derived `LeanRepr` reads the compiler's `ctorLayoutExt` | the same data the compiler emits from; fixtures |
| the runtime-function contracts (about ten, *Runtime contracts*) | fixtures per allocator path; the RC model in Lean's tests |
| no other thread acts during a call (the compiler's sequential target). An MT-tagged argument is allowed, concurrent interference is not. This stays the premise of every certificate without a concurrent one covering both its private state and the heap, after milestone 5 too (a scalar extern mutating a private `static` can race with itself); and state an entry reads that another thread initialised reaches it through a happens-before edge (safe publication), and conflicting accesses of calls on different threads (two write-only calls to one private `static` included) are ordered by happens-before, in a multithreaded host with only sequential certificates too, at both levels | the compiler's sequential theorem; from milestone 5 the next rows replace it only for concurrent certificates |
| from milestone 4, at entry: a live (not sticky) MT object's logical count is the global number of its outstanding references, in the heap and held by every thread, corrected, at sequential entry as during interference, by the one signed ledger, which milestone 4 defines with its entry cases (a sequential call can begin with another thread paused mid-transfer) and milestone 5 proves preserved by interference, with all its cases (deletion in progress included) (a thread paused inside `lean_del_core` before the call can leave a decremented child still in its parent): minus each physical edge already written but awaiting its increment (`lean_copy_expand_array` writes a child pointer into its fresh result before incrementing the child), plus each obligation whose physical edge has gone but whose decrement is still pending; each call owns a portion; a fully frozen MT count (`LEAN_RC_STICKY`, not a snapshot inside the drop band, which a drop that passed its check can move back out of) is never freed, given lean.h's own bound on the sum of the adjustments that have passed the sticky check but not yet done their RMW (one `lean_inc_ref_n` can subtract up to `LEAN_RC_INC_MAX`): that sum stays below the headroom that keeps a frozen MT count multi-threaded, out of the single-threaded overflow range and away from wraparound (a bound to be stated as `frozen_shared_count_stays_shared`) | Lean's runtime, kept after the `m_rc` premise and `lean-verified-c-compiler` milestone 10 too, which do not show that the separately built runtime starts with the right ledger or bounds pending adjustments; to be stated in `docs/TRUST.md` until a runtime proof discharges it. Not yet there: the ledger is in open PR #40 (`GlobalCount`, `GlobalInv`), and the headroom bound is not yet stated (no `frozen_shared_count_stays_shared` exists) |
| from milestone 5: during a call, on the objects reachable from the call's references, other threads change only RC fields of MT objects, by the modelled primitives, preserving that global count, and free none of them; elsewhere they may free, allocate and write objects they hold exclusively (milestone 5) | Lean's runtime, kept after the `m_rc` premise and `lean-verified-c-compiler` milestone 10 too, which supply atomic operations and a refinement theorem but no proof that the separately built runtime's threads keep this discipline; stated in `docs/TRUST.md` until a runtime proof discharges it |
| from milestone 5, the `m_rc` premise (decision 32 b): `lean.h`'s plain (non-atomic) reads and writes of `m_rc` (lean.h:393-442, 646-697, 721-819 and 890-900) behave as `memory_order_relaxed` atomic loads and stores: every store the compiled code performs writes the whole aligned 32-bit word in one access and every load is one access (of the word, or of a part whose other bytes are unused), and whatever the compiler does with the source accesses (merging, hoisting, eliminating or reordering them, with the atomic read-modify-writes too) yields behaviour the relaxed-atomic program allows in that context; header initialisation (lean.h:834-853) and the `LEAN_ASSUME` of lean.h:1301 act on fresh objects no other thread can reach, and are outside it | `scripts/rc-codegen-check.sh` (in `scripts/check.sh`): each RC function, compiled at `-O2` and `-O3`, against the pinned header and against `docs/upstream/relaxed-rc.md`'s patch, in which the accesses are relaxed atomics: each m_rc access one aligned 32-bit access, and the accesses the patched header's up to known differences, each a valid compilation of the relaxed accesses (for the host's GCC and clang, x86-64, a check of the accesses' shape only); for the toolchain's clang, on x86-64 and AArch64, also the whole code, except for the reviewed differences `fixtures/rc_codegen.expected` records, which is the evidence; stated in `docs/TRUST.md`. A fact about the compilers checked, not about C11. The runtime's own accesses stay with Lean's runtime rows |
| from milestone 5, for closure-argument bindings: the closure's application stays within the modelled operations: it does not re-enter a verified symbol, reaches no promise or `external` object, forces no unforced thunk and waits on no task; it meets the runtime effect contract a call would (RC balance, frame, allocation lifetime, permitted ends); its entry heap consists of supported reachable objects in valid runtime storage (decoding in the compiler model, `DecodesC` with its provenance, stays a coverage obligation, not part of this premise); and a supplied closure's code computes the Lean function it represents (as Lean's compiler produces it; an ordinary `@[extern]` it calls is trusted as every extern is), since `lean_apply_*` only dispatches to the stored function pointer | a premise of the conditional binding, stated to users |
| allocation provenance is separate from the right to free: a heap-backed object marked persistent (`lean_mark_persistent` sets its count to 0 and keeps the mimalloc block) keeps its `AllocView` entry but may not be freed; compacted and image-resident persistent objects have no entry | the runtime's behaviour; the `lean_mark_persistent` contract records it |
| from milestone 5, for totality of concurrent calls: the invocation's thread is scheduled fairly and the runtime makes progress (without it, the concurrent guarantee is safety and correctness on return) | a premise stated to users |
| `LEAN_ABORT_ON_NONLINEAR` is unset in the environment, since the runtime reads it with `getenv` and then panics on copying a linear-marked array | a condition of the guarantee, stated to users |

*Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the rows about the frontend's
layout of `lean.h` and about `LeanEnv.topLevel`, the *Guarantee levels*
table, the image-level premises of `toImage`, and the stack-exhaustion
outcome (a witnessed fault is a permitted outcome, which a stack-bound
certificate rules out only with an entry headroom premise).

## The package

This is the package that was `core`.

- **The heap model** (decision Q-H a). `ObjHdr` (`rc`, `csSz`, `other`,
  `tag`), `ObjBody` (`ctor`, `array`, `sarray`, `string`, and opaque
  `closure`, `thunk`, `task`, `ref`, `external`; big numbers are
  `sarray` bodies on the pinned runtime), and `LeanHeap :=
  Addr → Option (ObjHdr × ObjBody)`. An opaque body still lists its
  outgoing references (a closure's captured values, a thunk's closure or
  value, a ref's value), so `RCSound` and the deletion closure see every
  edge. Only the payload's meaning is opaque. Tasks, whose pending states
  own references through their implementation record, are outside the
  heap invariant until milestone 5 models them. `external` objects and
  promises are out of scope for this plan's milestones, since their
  deletion runs a finalizer or a deactivation that needs its own
  contract. Before then, `RCSound` and the contracts require that the
  call cannot reach one.
- **Counts.** A count is single-threaded (`rc > 0`), persistent
  (`rc == 0`), multi-threaded, or an overflowed single-threaded count
  (`LEAN_RC_STUCK_ST`, which `lean_mark_mt` distinguishes). A negative
  count alone does not make an object shared: other threads may
  interfere only with multi-threaded ones.
- **`Encodes H rd`**, over an abstract byte reader `rd : Addr → Option
  UInt8`, so one definition serves the C memory and Kraken's memory.
- **Layouts as plain definitions**: header fields, `m_data` offsets,
  `LEAN_MAX_SMALL_NAT`, `LeanMaxCtorTag` and the rest. This package
  states them; kim-em/lean-c-ffi-proofs proves them from `lean.h`: struct offsets from the
  frontend's layouts, and macro constants through constant-expression
  probes in the frozen unit (`static const` objects initialised by the
  macros).
- **`LeanRepr`** (`repr`, `boxed`) for scalars, `ByteArray`,
  `FloatArray`, `String`, `Array α`, small `Nat`/`Int`, `Option`, `Prod`,
  `Sum`, `Except`, `List`, `Char` and `Unit`. Representation facts are
  read-only and non-separating, and never mention `rc`. Each instance
  states its value domain (small `Nat`/`Int` until milestone 5's big
  values), and a spec over a partial domain must have a `Pre` that
  restricts its arguments to it (*The statement*, now in
  kim-em/lean-c-ffi-proofs).
- **`deriving LeanRepr`** for user inductives (decision Q-I a), a derive
  handler reading the compiler's persisted `ctorLayoutExt`: object,
  `usize` and scalar fields at their offsets, enumerations as unboxed
  integers, single-field structures as their field, nullary constructors
  as `lean_box(cidx)`. Constructors with object fields stored behind a
  spill link (`CtorFieldInfo`'s spilled fields) are refused until the
  handler supports spill chains.
- **RC discipline** over an explicit ownership list `List Own`
  (`scalar`, `borrowed`, `owned`, `erased`) and the result:
  - `RCSound H ext`: every single-threaded object's count is at least its
    in-heap references plus the references the caller holds;
  - **Logical counts.** `RCSound` and `RCBalanced` are stated on an
    object's logical reference count, not on the signed `m_rc` field:
    for a single-threaded count the logical count is `rc`, for a
    multi-threaded one `-rc`, so dropping one of two references to a
    multi-threaded object moves the field from `-2` to `-1` while the
    logical count falls from 2 to 1. The single-threaded final drop at
    `rc == 1` deletes the object without writing zero; the relation to
    the field covers that case, the persistent and the sticky counts;
  - `RCBalanced H H' consumed produced`: each surviving logical count changes by
    the change in in-heap references, minus consumed, plus produced; an
    object is freed only at zero, and only if unreachable from what
    survives. Persistent objects (`rc == 0`) are exempt from the exact
    change, since their counts are not written. Lean's two sticky
    thresholds are modelled separately, as `lean.h` has them: from
    `LEAN_RC_STICKY_DROP` decrements are skipped but increments still
    happen, and from `LEAN_RC_STICKY` both are skipped. A drop skipped
    at a sticky count still consumes a reference: `RCBalanced` counts
    references separately from the stored `rc`, so the consumed
    reference is accounted (as a skipped drop in the call's own ledger)
    though `rc` does not change, which `xorInto`'s sticky copy-and-drop
    path needs. Likewise an increment skipped at `LEAN_RC_STICKY`
    still produces a reference with no write to `m_rc` (`lean_inc` of a
    fully frozen borrowed child retained in a result, milestone 3), and
    the ledger accounts it as a skipped increment. An increment
    that overflows a single-threaded count may move it into the
    overflowed range;
  - `FrameOK H H' reach`: objects outside `reach` are unchanged, except
    for the deletion closure of consumed references.

  Nothing here reads Lean's IR. The ownership list is a parameter.
- **Allocation view.** `LeanHeap` holds only initialised Lean objects,
  so it cannot tell a fresh `mi_malloc` block from no allocation.
  Alongside it, `AllocView` records the allocator-owned blocks: which
  allocator made each, its base, its extent and whether it is live. It is
  backend-independent, over the same address space as the byte reader,
  and the allocator and free contracts state their conditions and
  effects on it. kim-em/lean-c-ffi-proofs and `asm_extern` instantiate
  it, as they do the heap. The compiler's shared-memory view does not say which allocator
  made a block (an announced block can be live with valid provenance
  without coming from mimalloc), so kim-em/lean-c-ffi-proofs
  reconstructs `AllocView` by a
  checked construction from the entry evidence (the top-level
  contract's announcement facts, which state each block's allocator)
  and the allocator events of the call's trace, not from the view
  alone.
- **Runtime contracts over `LeanHeap` and `AllocView`.** Each runtime function's contract
  as a relation on heaps, allocation views, arguments and results, independent of any
  semantics. kim-em/lean-c-ffi-proofs instantiates them for the C
  semantics; `asm_extern`
  instantiates them for Kraken when it first calls the allocator.
- **Non-vacuity:** every value in each instance's stated domain has a
  heap that represents it, and the contracts are satisfiable together.
- **Footprint lemmas, for asm_extern.** Statements over the byte reader
  only, with no Kraken import: `Encodes H rd ∧ repr x p H` implies the
  bytes of the object's read-only footprint, with its address
  conditions: size and payload for `ByteArray`, and for `String` also
  `m_length`, the character count, which `asm_extern`'s `leanString`
  reads besides `m_size`. The converse holds only under a separate
  premise that the full object is valid. `FloatArray` and arrays of
  boxed scalars, which `asm_extern` also supports, need more footprint
  facts (NaN encodings, and separately addressed boxes). Their lemmas are
  deferred until `asm_extern` migrates those predicates. The lemmas that
  name
  `asm_extern`'s own predicates (`leanByteArray`, `leanString`, in
  `AsmExtern/ABI/Object.lean`) live in `asm_extern`, which requires
  this package, so that it never depends on Kraken.
- **Runtime contracts**, by function (from `c`'s *Runtime
  contracts*; their instantiation as `LeanEnv.contracts`, a contract
  library for `lean.h`'s `LEAN_EXPORT` declarations checked against
  them, moved to kim-em/lean-c-ffi-proofs):

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_alloc_small_object_core` | `pre`: a positive, 8-aligned size of at most `MI_SMALL_SIZE_MAX`. A fresh 8-aligned block of that size, with `m_cs_sz` initialised as the pinned mimalloc path does; on failure, the process ends through the out-of-memory panic | 3 |
  | `lean_alloc_object` | `pre`: a size of at least the object header. A fresh 8-aligned block of that size, with `m_cs_sz` set to zero; on failure, the process ends through the out-of-memory panic | 3 |
  | `mi_malloc` | a fresh 8-aligned block of the requested size, or null; a zero-size request that succeeds gets a positive modelled extent (the allocator's minimum block), which the free contract carries, but no storage the caller may access (C's `malloc(0)` pointer "shall not be used to access an object"), since the compiler's `Mem.EnvOps.alloc` needs a positive extent | 3 |
  | `lean_inc_heartbeat` | no object-heap writes; returns | 3 |

  The runtime's heartbeat counter (a thread-local that
  `lean_inc_heartbeat` and `lean_alloc_small_object_core` increment, and
  that Lean code can read through `IO.getNumHeartbeats`) is outside the
  modelled heap and outside the guarantee.

  Only the toolchain's mimalloc build (`LEAN_MIMALLOC`) is modelled, and
  the fixtures use it. The contracts give an allocation's failure in one
  of two shapes:
  - a terminal response of a trusted allocating runtime call: the
    pinned `lean_alloc_object`, the copy helpers that allocate inside,
    and from milestone 5 the allocating big-number operations
    (`lean_nat_big_add` allocates its result `ByteArray`)
    panic within the pending call and never return, so the process end
    is that call's own response, and those contracts list it;
  - a visible failure followed by an explicit panic: `mi_malloc`
    returns null, and the code then calls the out-of-memory panic.

  The allocator contracts give their failure responses as distinct
  responses. (The process ends a spec permits, `LeanFnSpec`'s `ends`,
  and how the trace carries these responses to `CallInTotal` and
  `toImage` moved with the statement.)

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_internal_panic*`, `lean_internal_panic_out_of_memory` | no return: `abort` or `exit` only | 3 |
  | `mi_free`, `mi_free_size` | `pre` (on `AllocView`): the pointer is the base of a live block that the toolchain's mimalloc allocated, not an object inside a compacted region; for `mi_free_size`, the size it was allocated with (for a raw block, any size with the same modelled extent: `mi_malloc(0)`'s 8-byte block may be freed with 0 or 8, and so may any other 8-byte block, since both sizes take mimalloc's small free path; the runtime's own `lean_dealloc` uses it; `free_sized` is a weak wrapper around plain `free`, a different allocator, and has no contract in this profile); and the caller holds the right to end the block's lifetime: for an initialised object, the last reference, held exclusively; for a raw block that never became an object (a temporary from `mi_malloc`), exclusive ownership of the block, which the allocation's response grants. Response: the free of exactly that block | 4 |
  | `lean_free_object` | restricted to the tags proved: scalar arrays, strings and arrays, whose block size the runtime derives from the header and capacity, and for which `pre` requires that size to agree with the live allocation at the object's base in `AllocView`; and constructors, which the pinned mimalloc path frees through `lean_free_small_object` with `mi_free` and no size (the tag and field counts do not give the scalar payload size), for which `pre` requires only a live allocation at the object's base. In both cases the caller holds the right to end its lifetime. Response: the free of exactly that block. Closures follow with milestone 5; big numbers are scalar arrays on the pinned runtime | 4 |
  | `lean_dec_ref_cold` | `pre`: `RCSound`, extended to multi-threaded objects by the shared-count invariant (part of the trusted concurrency assumption); the caller holds a reference; the root is single-threaded with `rc == 1`, an overflowed single-threaded count (`LEAN_RC_STUCK_ST`, for which the runtime returns without writing), or multi-threaded (a single-threaded root with `rc > 1` below the overflow is `lean_dec_ref`'s inline path, not this helper's); and every object the call can touch, surviving children included, has a supported tag and count; and every block the deletion closure can free is live allocator-backed storage in `AllocView`, with the right to free it (a header built in a stack block, or an object created inside the unit and not allocated, is excluded), as for `lean_free_object`. Response, as a function of shared memory, following Lean's RC model: for a single-threaded `rc == 1` object, or a multi-threaded final drop from `-1`, the frees and child-count writes of the deletion closure, where a surviving multi-threaded child gets an atomic decrement; for a multi-threaded object above the final drop, one atomic decrement; no write at a sticky count. `external` objects (which run a registered finalizer) and promises (which are deactivated) are not supported tags until contracts for those effects exist | 4 |
  | `lean_copy_{sarray,string,expand_array}_nonlinear` | `pre`, per helper as the pinned runtime requires: the requested capacity is at least the original size (for `lean_copy_expand_array`, the expanded capacity it computes), and the byte size of that capacity stays within the runtime's checked size arithmetic, which otherwise panics in a way that is not an out-of-memory end. Consumes the argument; returns a fresh exclusive copy | 4 |
  | `lean_inc_ref_huge_n`, `lean_mark_mt`, `lean_mark_persistent` | RC writes, on graphs of any size: beyond the 16 inline slots the worklist (`buffer<object*>`) grows by doubling with C++ `new[]`, each growth an allocation request the contract models; a failed request throws `std::bad_alloc`, which ends the process when uncaught (the contracts' `.abort`) and otherwise leaves the partial marking `MarkResult.failed` describes (`LeanObjectModel/Mark.lean`); `lean_mark_persistent` keeps the block's `AllocView` entry and removes the right to free it. `lean_mark_mt` negates a live single-threaded count rather than recomputing it; its domain admits every unshared count, and exact accounting (count equal to the modelled references, no slack that `RCSound` would allow) is a hypothesis of the in-band theorem (`MarkMtInBand`), not of the domain. The pinned runtime sets `LEAN_RC_STICKY` instead when the negated count would reach `LEAN_RC_STICKY_DROP` or below, and for an overflowed single-threaded count; the contract covers these resets, and the ledger records each as one signed `InFlight.reset` correction so `GlobalInv` holds across them. `lean_mark_mt` and `lean_mark_persistent` traverse every descendant and call `lean_task_get` on a task, so `pre` requires every task in the traversed graph to be completed, and, for `lean_mark_persistent`, which sets counts to 0, that, from entry until marking finishes, no other thread holds or can acquire a reference into the graph (through a shared container outside it, say) and no RC adjustment on the graph is in flight or can begin (a decrement whose edge is already removed can pass its sticky check and commit after the 0 is written, so the milestone 5 ledger must show none pending); other graphs are deferred | 5 |
  | the supported big-number operations, for the pinned runtime: after the milestone 1 toolchain move to v4.38.0-rc1 (kim-em/lean-verified-c-compiler#253), a big `Nat` is a `ByteArray` object holding its `BigNat` (`Init.Data.Nat.Big`) and a big `Int` the `BigNat` of its magnitude followed by a sign byte `1` when negative, and the primitives are Lean code (`Init.Data.Nat.BigRuntime`, glue proved correct for every lawful `NumRepr`, over the runtime's `NumRepr`, trusted lawful) that allocate through Lean's allocator and end the process through Lean's out-of-memory panic; enumerated with their domains in `docs/`: `lean_nat_big_{add,sub,mul,div,mod,eq,lt,le}`, the `lean_int_big_*` counterparts and `lean_big_usize_to_nat` | per operation: on its domain, the result represents the mathematical value, and the allocating ones have the out-of-memory terminal response. An operation with a non-OOM failure is restricted to the domain where it has none (`lean_nat_big_shiftl` panics for a nonzero input shifted by more than `UINT_MAX`, so its contract covers shifts up to `UINT_MAX`), and a binding's coverage proof uses those domains: an extern that can reach such a call outside it is not bindable. Bodies opaque, with an explicit representation relation for entry arguments: a big `Nat` or `Int` built by the runtime represents the integer its `ByteArray` payload encodes (the `BigNat` digits, and the sign byte for `Int`), a stated trusted premise with fixtures, since tag and size alone do not identify the value at entry. The runtime pinned when this milestone starts is rechecked against this representation | 5 |
  | `lean_apply_*`, `lean_thunk_get_core`, `lean_task_get` | under a heap interpretation of closures and thunks. Thunks forced, or forced on the single-threaded path (a thunk owned by one thread before and after its closure runs: no `mark_mt`, no wait), and tasks only when already completed (`lean_task_get`, `lean_io_wait`): forcing a shared thunk can wait for another thread to publish its value, and so can waiting on a pending task, which changes an owning heap edge, not an RC field, and needs an interference model and a progress premise for the worker that these milestones do not give | 5 |

  Externs are compiled with `-DNDEBUG`, so `lean_notify_assert` needs no
  contract.
- **Proof tools** (from `c`'s *Proof tools*, which put them on
  `lean-verified-c-compiler`'s `c_exec`; their use there moved):
  - assertions in the logic only: `p ↦ₒ ⟨hdr, body⟩`, `ref p` (one
    counted reference), `p ⇝ v : α` (duplicable `Repr`), `uniq p`
    (from `lean_is_exclusive(p) == 1`), with soundness against
    `RCBalanced` and `FrameOK`. The value-level assertion `p ⇝ v : α`
    and its read lemmas live here (`LeanObjectModel/PointsTo.lean`,
    `p ⇝[A; view] v`, over a byte reader). They depend on nothing in
    `c_exec`, so `asm_extern` uses them too, and kim-em/lean-c-ffi-proofs
    states its value facts with them over its memory's reader;
  - `exclusive_frame`: writing an object preserves every representation
    fact whose footprint is disjoint from it, given `uniq p` together
    with the right to mutate (`p` is owned or reused, not borrowed). The
    count check alone (`lean_is_exclusive`) does not say who holds the
    reference, so it is not enough;
  - `rc_balance`, which closes RC goals over a symbolic heap;
  - the `lean_repr` simp set.

## Moved: the `c` package

The section on the `c` package moved to [lean-c-ffi-proofs's
PLAN.md][cplan] (*The packages*, `c`): the
layouts proved from `lean.h` (with the header profile, the header lock
and the header providers), `DecodesC`, the runtime contracts as a
contract library for `lean.h` (`LeanEnv.contracts`; the contracts
themselves, by function, stay above), `LeanEnv`, the `lean.h`
specification library, the proof tools' use on `c_exec` (the tools
stay above), the statement (`LeanFnSpec`,
`LeanCImplements`, callbacks, `toCSpec`, `reuses` on the trace), and the
`lean.h` smoke test.

## Concurrency, and the `m_rc` premise (decisions Q-E a and 32 b)

Through milestone 4 the guarantee is sequential: no other thread acts
during a call. A multi-threaded-tagged argument is covered, through the
global-count assumption at entry, but interference is not. From
milestone 5, multi-threaded objects rest on a stated assumption: during
the call, other threads change only the RC fields of the objects the
call's references protect, and free none of them, while elsewhere they
may free, allocate and write what they hold exclusively (milestone 5);
the extern touches RC fields only through `lean.h`'s RC primitives.

`lean.h`'s default RC path reads `m_rc` non-atomically
(`lean_internal_get_rc`) before choosing an atomic decrement for
multi-threaded objects. Under C11 that is a data race, which a
data-race-free concurrency theorem does not cover.

**The `m_rc` premise (decision 32 b).** Instead of changing `lean.h`,
the guarantee states as a trusted premise that its plain reads and
writes of `m_rc` behave as relaxed atomic loads and stores: every
store of `m_rc` the compiled code performs writes the whole aligned
32-bit word in one access, every load is one access (of the word, or
of a part of it whose other bytes are unused), and whatever the
compiler does with the
source accesses (merging, hoisting, eliminating or reordering them,
with the atomic read-modify-writes too) yields behaviour the
relaxed-atomic program allows in that context. Together: the program
behaves as if those accesses were `memory_order_relaxed` atomics, and
in that program `lean.h`'s inline RC code has no data race.
`docs/TRUST.md` states the premise exactly, with the accesses it
covers.
- Evidence: `scripts/rc-codegen-check.sh`, run by `scripts/check.sh`.
  It compiles each RC function of `lean.h` at `-O2` and `-O3` against
  the pinned header and against the relaxed-atomic patch, and checks
  that each `m_rc` access is one aligned 32-bit access, and that the
  accesses are the patched header's up to known kinds of difference,
  each a valid compilation of the relaxed accesses (a load folded into
  a compare, GCC's unlocked read-modify-write where the patch has a
  load and a store, and reads the original merges with no
  synchronising operation between them). For the toolchain's clang, on
  x86-64 and AArch64, the whole code of each function must be the
  patched header's except for the reviewed differences
  `fixtures/rc_codegen.expected` records: that is the evidence. The
  host's GCC and clang (x86-64) get the access checks only, which
  check the accesses' shape, not that the differences are valid
  compilations. It is a fact about those compilers, targets and
  functions, not about C11; other compilers, targets and inlining
  contexts are covered by the premise but not by the evidence.
- Not covered: the separately built runtime, whose concurrent entry
  points (`lean_dec_ref_cold`, say) read counts through the same plain
  helpers. That they meet their contracts under concurrency is trusted
  with Lean's runtime (the trust table's runtime rows).
- Use: kim-em/lean-c-ffi-proofs applies `lean-verified-c-compiler`
  milestone 10's data-race-free theorem to the model in which these
  accesses are relaxed atomics. At the `lvcc` level the proof and
  `lean-cc` must see one program: `lean-cc`'s intake reads these
  accesses as relaxed, or a trusted correspondence between the plain
  and the relaxed program is added. Separately compiled Lean code
  stays under the premise at either level. Safe publication of the
  objects a call reads covers their `Obj.footprint` spans, not
  `m_rc`, so the call's reads of counts rest on the premise too. Milestone 5 uses it.

**Tracked item: relaxed-atomic RC in `lean.h` (drafted, not to be
proposed).** A change to `leanprover/lean4` making every access to
`m_rc` in `lean.h` atomic (lean.h:393-442): outside TSan builds,
`lean_internal_get_rc` and `lean_internal_set_rc` become relaxed
atomic loads and stores, and the inline single-threaded paths read
`m_rc` once. It would make `lean.h` data-race-free, and the premise
above unnecessary.
- Drafted here as `docs/upstream/relaxed-rc.md`: the patch, the codegen
  comparison on x86-64 and AArch64 at `-O3`, and header-level
  benchmarks.
- Not planned to be opened (decision 32 b), because of its measured
  cost: relaxed atomic loads are not hoisted, so the exclusivity check
  returns to every iteration of `ByteArray` update loops, which
  v4.38.0-rc1 relies on for big-number loops (a copy of the
  digit-addition loop 14.5-20% slower, a vectorisable fill loop 2.8x;
  #46), and the remedy measured in #52, an unchecked store after one
  check, needs a new C primitive and rewritten loops. The draft stays
  for reference, and its patch is the comparison header of the codegen
  check.

## Open for the implementing PRs

Implementation decisions, not design; each is settled in the PR of the
milestone named.
- Milestone 4 (RC ledger, round 19): references owned by out-of-scope
  objects (an `external` object retaining a shared `ByteArray`) count in
  the MT count but are neither supported heap edges nor thread-held;
  how the ledger accounts for them (ghost roots, say). Settled by
  `GlobalInv`: `ghost` entries (`docs/TRUST.md`, the `GlobalCount` row).
- Milestone 4 (RC ledger; milestone 4's exit waits on it, since a
  sequential entry can follow an earlier interleaving that left this
  state): an MT count can leave the sticky-drop band
  and return (a drop passes its check at `LEAN_RC_STICKY_DROP + 1`, an
  increment moves the count to the threshold, a second drop skips its
  write, then the first commits), leaving one count of slack with no
  transfer pending; how the ledger records the skipped drop. Settled by
  `GlobalInv`: the second drop's `skippedDrop` entry, exact because the
  raw count reads the bands (`docs/TRUST.md`, the `GlobalCount` row).
- Milestone 4 (RC ledger; milestone 4's exit waits on it, since a
  thread can be paused mid-transfer before a sequential call begins):
  ownership transfers that write no count
  (`lean_copy_expand_array` copies an exclusive array's MT child pointer
  and then frees the old array, so both arrays hold the pointer between
  the copy and the free); how the ledger records them, in the invariant
  used at milestone 4's entry and in milestone 5's interference. Settled
  by `GlobalInv`: the old array's slot is a `stale` entry
  (`GlobalCount.copyStale`; `docs/TRUST.md`, the `GlobalCount` row).
  These three settle how the ledger represents the cases; the runtime
  premises and the use with `Rely` stay open as that row states.
- Milestone 5: the marking helpers on graphs larger than their inline
  worklist. Settled by #79: the contracts model the worklist's growth
  and its failure (`MarkSpills`, `MarkResult.failed`), and cover
  `lean_mark_mt`'s sticky resets.

*Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the two milestone 2 items on the
intake test.

## Testing

- **Fixtures** of runtime objects against `Encodes` and `LeanRepr`:
  objects from each allocator path, from Lean code, from the runtime's
  constructors, from compacted regions, and marked multi-threaded or
  persistent. A small C harness, compiled by the toolchain, dumps the
  bytes; a Lean test decodes them. At kim-em/lean-c-ffi-proofs's
  `clang` guarantee level these are load-bearing trust evidence (*The
  trust story*), so the harness is also compiled by clang with the
  extern profile (GNU C17, `-DNDEBUG`), and checks `sizeof` and
  `offsetof` of `lean.h`'s structs against this package's layout
  constants. That check is `scripts/layout-check.sh`, run by
  `scripts/check.sh`: it checks 56 `Layout` constants against `lean.h`
  with the toolchain's clang 23 (the extern profile's flags) and the
  host's clang 15 and gcc 11. `scripts/fixtures.sh` compiles the dump
  harness with the host compiler.
- **Contract fixtures**: for each runtime contract, a C driver that calls
  the function on fixtures, with a counting build of the runtime where
  needed, and checks the response against the contract.
- **The RC model**: `RCSound` and the `lean_dec_ref_cold` contract agree
  with Lean's own RC model (`tests/verif/Verif/runtime/RC.lean`) on its
  states, including the sticky thresholds.
- **Non-vacuity** theorems for the representations and the contracts
  (*The package*).

*Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* non-vacuity of `LeanEnv` and of
each `LeanCImplements` example, and the C examples under `examples/`.

## Coordination

- **Order of work.** This package depends on nothing upstream, so its
  parts of milestones 1–4 start at once.
- **Consumers.** `asm_extern` and kim-em/lean-c-ffi-proofs (and through
  it `verified_extern`).
- Requests follow the companion plans' *Coordination* rules: an issue in
  the producing repository titled `[from lean-object-model] ...`
  (`[from lean-ffi-proofs] ...` before the split), labelled
  `cross-repo`, with the exact interface and the milestone it blocks.
  Keep `STATUS.md` with the same headings.

*Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the producers (`lean-c-frontend`
milestone 16 and `lean-verified-c-compiler` milestone 14 and the rest),
the order of the `c` parts' work, and the expected-dependencies table,
all of whose rows are about the C side.

## Milestones

Phases are those of the four-repository plan, shared with
`verified_extern`. Phase 0 needs nothing from this repository; it is
`verified_extern`'s milestone 0.

1. **Skeleton and scalars** (phase 1).
   - The package, CI, `docs/TRUST.md`, `docs/SOURCES.md`, `STATUS.md`.
   - `core`: `Own`, the scalar `LeanRepr` instances, and the empty heap
     facts a scalar call needs.
   - *Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the `c` part (`LeanEnv`,
     `LeanCImplements` for full-domain scalar signatures, `LeanFnSpec.of`,
     `link` and `transport`, the header lock), its needs, and the exit
     (SipHash-1-3 and FNV-1a in C).
2. **The heap model and borrowed reads** (phase 2).
   - `core`: `LeanHeap`, `Encodes`, layouts, `LeanRepr` for `ByteArray`,
     `String`, `FloatArray` and `Array` of scalars; the byte-reader
     footprint lemmas. An `Array UInt64`'s elements are boxed (each a
     pointer to its own box, as `asm_extern`'s `boxedWord` reads them),
     so entry coverage of such arrays needs provenance for element
     pointers whose boxes were never exposed, which waits on compiler
     #24 (milestone 3's dependency); milestone 2 keeps their byte-level
     representation and accessor proofs conditional on it, and defers
     their coverage. Restating `asm_extern`'s own predicates over them
     is `asm_extern`'s work, once it requires this package, which is a
     cross-repo dependency, not this milestone's exit.
   - The borrowed-entry part of `RCSound` (every object reachable from a
     borrowed argument has a sound count), which the C top-level
     contract requires, is delivered in this milestone, ahead of
     milestone 3's full `RCSound`.
   - Per-type lemmas from `deriving LeanRepr` (decision 21 a), so that C
     or asm code that reads, builds or updates a user structure's or
     inductive's fields relates to the Lean value in one step:
     - for each constructor stored as an object, from `p ⇝[A; view] C a…`
       (or `p ⇝ s` for a structure): the word of object field k
       represents `aₖ`, each scalar reads as its ABI value, and the tag
       byte is the constructor index;
     - for a type with several constructors, an inversion lemma from the
       tag byte or the box;
     - construction: an object with tag t, object fields representing
       the arguments and a scalar area holding their encodings
       represents `Cₜ a…`;
     - in-place update of a structure's object field, on an unshared
       object (`Uniq`), giving `{s with fₖ := v}`.

     They are proved in the user's module from generic lemmas in
     `LeanObjectModel`, with standard axioms only and no new trusted
     definitions. Tested on one structure with mixed fields and one
     inductive with several constructors, with an abstract-machine
     example (reads through a view, then a heap-level build); the C and
     asm uses follow in the dependent repositories. The constructor's
     `m_tag` byte joins its footprint for the tag and inversion lemmas
     (decision 23 a); `m_rc` and the other header bytes stay outside
     every footprint.
   - `BaseIO`, `EIO` and `IO` at an `@[export]` or `@[extern]` boundary
     (decision 24 a, from nerodia's ABI assumptions;
     `LeanObjectModel/Repr/IO.lean`; exports and standard named
     externs of closed non-dependent types with no explicit `void` parameter, which
     `EmitC` would drop too): the C function has the declared
     parameters, as at any entry point, and no world argument (`size_t f(size_t)` for
     nerodia's `USize` wrappers); a `BaseIO α` result is `α`'s `repr`
     (`ST.Out` is a trivial structure), an `EIO ε α` or `IO α` result a
     constructor object with one object field, tag 0 for `ok` and 1 for
     `error` (`EST.Out`, `lean_io_result_mk_ok`). Tested against the IR
     and the C the compiler emits for real `@[export]` declarations
     (`@[extern]` ones share `EmitC`'s declaration code, but the audit
     forbids them here), and against fixtures built by compiled code and
     by `lean.h`'s constructors. Relating a contract's ownership list and
     result to an entry point of these types is the statement's
     (kim-em/lean-c-ffi-proofs).
   - Exit: the footprint lemmas proved; fixtures pass for every type and
     value domain delivered so far.
   - *Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the `c` part (layouts proved
     from `lean.h`, `DecodesC`, the memory-aware top-level contract and
     how it requires the borrowed-entry counts, the
     read accessors of the `lean.h` library, the smoke test), its needs,
     the C examples of the exit (asm_extern's FNV1a and Utf8Hash in C),
     and the binding cases.
3. **Allocation and object results** (phase 3).
   - Allocator and panic contracts; `RCSound` and `RCBalanced` with
     `produced` only; `deriving LeanRepr`; small `Nat` and `Option`
     results; `lean_inc` of borrowed children.
   - State the `m_rc` premise, with its codegen check (decision 32 b;
     the relaxed-atomic RC proposal is drafted, not to be opened).
   - Exit: contract fixtures pass.
   - *Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the needs (all in the
     compiler) and the C examples of the exit, with the non-vacuity of
     `LeanEnv`.
4. **Owned arguments and destructive update** (phase 4).
   - `lean_dec_ref_cold`, free and copy contracts; `ref`, `uniq`,
     `exclusive_frame`; `consumed` in `RCBalanced`; `reuses`.
   - *Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the exit (`xorInto` in C, with
     `rc_balance` closing its RC goals) and its needs. The condition that
     `LEAN_ABORT_ON_NONLINEAR` is unset stays in *The trust story*.
5. **Shared, persistent and big objects; closures** (phase 5).
   - Multi-threaded and persistent objects under the `m_rc` premise
     (*Concurrency*), with `lean-verified-c-compiler` milestone 10 replacing the
     no-interference premise for concurrent certificates (not the
     premise that the separately built runtime keeps the count ledger
     and the heap invariant, which stays trusted).
   - Needs: safe
     publication of the objects a call reads: sound counts and valid
     bytes do not give the compiler's data-race-free premise (a
     `ByteArray` initialised by one thread and handed off through a
     relaxed store races with the extern's payload reads), so the
     interference premise requires a happens-before edge from each
     object's initialisation and from each ownership handoff to the
     call; and an interference argument, stated here, that the runtime
     and other threads preserve the heap invariant. A refinement theorem
     alone does not give that.
   - `RCBalanced` and `FrameOK`
     cannot carry over unchanged: another thread's drop can fall between
     a call's entry and return, and other threads can change objects
     outside the call's reach. So milestone 5 replaces them with per-call
     ownership accounting (each call's own consumed and produced
     references) and a frame condition that allows the other threads'
     steps, both permitted by the interference argument. The
     interference is stated relative to the call's protected objects:
     those reachable from a reference the call holds (its arguments and
     what it has produced). On those, other threads change only RC
     fields, by the modelled primitives, and never free them. Elsewhere
     they may also free objects (dropping the last reference to an
     unrelated object and its children), allocate and initialise their
     own objects, and write objects they hold exclusively, such as
     another invocation's fresh result. The trust row and *Concurrency*
     state this premise. The global count need not equal the physical
     owning edges at every step: a runtime operation can publish an edge
     before counting it (`lean_copy_expand_array` writes a child into
     its fresh result, then increments the child), and another call
     holding that child can enter in between. So the interference
     invariant carries a signed ledger of transfers in flight (an edge
     written before its increment counts negatively, an edge removed
     before its decrement positively, and an edge still physically in a
     parent under deletion whose child was already decremented, as
     `lean_del_core` does before freeing the parent, counts negatively).
     Objects being deleted have their own state, deletion in progress:
     an MT final drop writes `m_rc` from `-1` to `0` before the free, and
     the deletion worklist overwrites queued children's count and size
     bits, so these still-allocated objects are neither live nor
     persistent; the state keeps the right to free them and does not
     read their header as a count, and the equality is of the
     logical count with the edges, the held references and that ledger,
     at every step.
   - Big `Nat`/`Int` through runtime contracts; closures, thunks and
     tasks through a heap interpretation. `external` objects and
     promises stay out of scope.
   - Thunks and tasks are contracted only when already completed. A Lean
     caller can pass an unforced thunk (`Thunk.mk`), so by the binding
     rule (every valid runtime argument is covered) an extern with a
     `Thunk` or `Task` argument cannot be bound on these contracts. Such
     bindings wait for forcing and progress contracts, which these
     milestones do not give; proofs about completed thunks are still
     possible, but not bindable.
   - Exit, this package's part of the source-level first exit: the
     closure and thunk contracts and the interference argument.
   - *Moved to [lean-c-ffi-proofs's PLAN.md][cplan]:* the compiler and image needs
     (milestone 10's concurrency fragment, the synchronization evidence
     the concurrent boundary carries, the concurrent per-invocation statement and
     image guarantee, totality under fair scheduling), the rest of the
     exits, the concurrent theorem form, the note that the checked
     prototype of `lean_initialize_runtime_module` is
     `lean-verified-c-compiler`'s (its runtime entry table, milestone 14),
     not this plan's, and the C examples of the exit.

Phase 6 (the function-level compiler theorem, AArch64) is outside this
plan until `lean-verified-c-compiler` states the theorem.

## Definition of done

- The milestones' parts in this package (1–5) are complete, with their
  exit criteria.
- `docs/TRUST.md` lists every trusted definition with its evidence.
- `README.md` explains how `asm_extern` and kim-em/lean-c-ffi-proofs
  use this package, and how to run the fixtures. (How to state and
  prove `LeanCImplements` moved to kim-em/lean-c-ffi-proofs.)
