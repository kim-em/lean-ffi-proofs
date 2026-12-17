# lean-ffi-proofs: proving C and assembly that use Lean's object model

## Goal

Make it possible to prove, in Lean 4, that a foreign function written
against Lean's runtime computes a Lean definition, and releases and
produces references as Lean's calling convention requires. The functions
are C written against `lean.h`, compiled by `lean-cc`, or x86-64 assembly
proved with `asm_extern`.

This repository provides the meaning of Lean values in memory, the
reference-counting discipline, the contracts of the runtime functions
that compiled code calls, and the proof tools. It has no attribute and
does not read Lean's IR. Binding a proved function to a Lean declaration
is `verified_extern`'s job.

The main product is one statement shape, `LeanCImplements units sym
spec`: calling `sym` with arguments that represent Lean values, under the
stated ownership of each argument, returns a result that represents the
specified value, with the reference counts balanced and every object the
caller can still see unchanged. Through `lean-verified-c-compiler`'s
`CImplements.toImage` it becomes a statement about the loaded image.

## Components

One repository, two Lake packages:

| Package | Depends on | Provides |
|---|---|---|
| `core/` (Lake package `leanffi_core`, library `LeanFFICore`) | Lean core and `Std` only | the heap model, object layouts, value representation, RC discipline, runtime contracts over the heap model |
| `c/` (Lake package `leanffi_c`, library `LeanFFIC`) | `core`, `lean-c-frontend`, `lean-verified-c-compiler` | layouts proved from `lean.h`'s AST, `LeanEnv`, the `lean.h` specification library, `rc_balance`, `LeanCImplements`, the `lean.h` smoke test |

`asm_extern` requires `core` only, as `require ... from git ... / "core"`,
so it does not pull in the C toolchain, the frontend, the compiler or a
second Kraken. `verified_extern` requires both.

`core/` and `c/` are directories. Lake reuses packages by name, so the
package names are distinct from `verified_extern`'s. Library and module
names are proposals. The namespace is `LeanFFI`.

Labels such as Q-B or Q-E name the design questions that were settled
when the four-repository split (`lean-c-frontend`,
`lean-verified-c-compiler`, `lean-ffi-proofs`, `verified_extern`) was
approved; the text here states each answer.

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
    `lean-verified-c-compiler` and `asm_extern`, with their documentation;
  - the ISO C standards (N1570, the C17 final draft), the System V AMD64
    psABI and the ELF gABI.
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
    `lean-verified-c-compiler`, now `leanprover/lean4:v4.37.0`. Bump it
    together with them.
  - `c` takes `lean-c-frontend` at the commit `lean-verified-c-compiler`
    pins, so the build has one frontend.
  - Dependencies are pinned by commit and fetched from GitHub, never
    through local paths.
- **Proofs:** no `sorry`, no `axiom`, and no project `@[extern]` or
  `@[implemented_by]`. Every theorem a consumer relies on prints only
  `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`,
  and CI checks it.
- **CI.** From the first milestone: `lake build` of both packages, the
  tests, the axiom check, and the forbidden-construct audit. `core` is
  also built alone, to check it needs nothing from `c`. Main is always
  green.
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
companion repositories' public interfaces. The C-level statements are
over `lean-verified-c-compiler`'s C semantics, used through its public
definitions.

## The trust story

What a user of `LeanCImplements` trusts from this repository, listed in
`docs/TRUST.md` with each item's evidence:

| Trusted | Evidence |
|---|---|
| `Encodes`: the runtime builds objects as the heap model says | layouts proved from `lean.h`'s AST (in `c`); fixtures against the runtime's objects |
| the frontend's layout of `lean.h` agrees with the runtime as built by the toolchain | the frontend's layout cross-checks against GCC; fixtures against the runtime's objects |
| `LeanRepr` instances for core types | fixtures: values built by Lean code, by the runtime and by compaction |
| derived `LeanRepr` reads the compiler's `ctorLayoutExt` | the same data the compiler emits from; fixtures |
| the runtime-function contracts (about ten, *Runtime contracts*) | fixtures per allocator path; the RC model in Lean's tests |
| `LeanEnv.topLevel`: Lean code calls in with valid objects and sound counts | Lean's compiler and runtime, as every extern trusts |
| other threads change only RC fields of MT objects during a call, and an MT object's count is at least its in-heap references plus the references the caller holds | until the relaxed-atomic RC proposal and `lean-verified-c-compiler` milestone 10 |

Not trusted: every proof, `c_exec`, `rc_balance`, the `lean.h` inline
functions (compiled C with proved specifications), the layout constants
(proved against the frozen AST), and the C semantics and the
compilation of the frozen AST (discharged by `toImage`). `toImage`
carries a proof about the frozen AST to the linked bytes. It does not
show that the AST's layouts match the separately built runtime's, which
is the trusted row above.

## The packages

### `core`

- **The heap model** (decision Q-H a). `ObjHdr` (`rc`, `csSz`, `other`,
  `tag`), `ObjBody` (`ctor`, `array`, `sarray`, `string`, and opaque
  `mpz`, `closure`, `thunk`, `task`, `ref`, `external`), and `LeanHeap :=
  Addr → Option (ObjHdr × ObjBody)`. An opaque body still lists its
  outgoing references (a closure's captured values, a thunk's closure or
  value, a ref's value), so `RCSound` and the deletion closure see every
  edge. Only the payload's meaning is opaque. Tasks, whose pending states
  own references through their implementation record, and `external`
  objects and promises are outside the heap invariant until milestone 5
  models them. Before then, `RCSound` and the contracts require that the
  call cannot reach one.
- **Counts.** A count is single-threaded (`rc > 0`), persistent
  (`rc == 0`), multi-threaded, or an overflowed single-threaded count
  (`LEAN_RC_STUCK_ST`, which `lean_mark_mt` distinguishes). A negative
  count alone does not make an object shared: other threads may
  interfere only with multi-threaded ones.
- **`Encodes H rd`**, over an abstract byte reader `rd : Addr → Option
  UInt8`, so one definition serves the C memory and Kraken's memory.
- **Layouts as plain definitions**: header fields, `m_data` offsets,
  `LEAN_MAX_SMALL_NAT`, `LeanMaxCtorTag` and the rest. `core` states
  them; `c` proves them from `lean.h`: struct offsets from the
  frontend's layouts, and macro constants through constant-expression
  probes in the frozen unit (`static const` objects initialised by the
  macros).
- **`LeanRepr`** (`repr`, `boxed`) for scalars, `ByteArray`,
  `FloatArray`, `String`, `Array α`, small `Nat`/`Int`, `Option`, `Prod`,
  `Sum`, `Except`, `List`, `Char` and `Unit`. Representation facts are
  read-only and non-separating, and never mention `rc`. Each instance
  states its value domain (small `Nat`/`Int` until milestone 5's big
  values), and a spec over a partial domain must have a `Pre` that
  restricts its arguments to it (*The statement*).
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
  - `RCBalanced H H' consumed produced`: each surviving count changes by
    the change in in-heap references, minus consumed, plus produced; an
    object is freed only at zero, and only if unreachable from what
    survives. Persistent objects (`rc == 0`) are exempt from the exact
    change, since their counts are not written. Lean's two sticky
    thresholds are modelled separately, as `lean.h` has them: from
    `LEAN_RC_STICKY_DROP` decrements are skipped but increments still
    happen, and from `LEAN_RC_STICKY` both are skipped. An increment
    that overflows a single-threaded count may move it into the
    overflowed range;
  - `FrameOK H H' reach`: objects outside `reach` are unchanged, except
    for the deletion closure of consumed references.

  Nothing here reads Lean's IR. The ownership list is a parameter.
- **Runtime contracts over `LeanHeap`.** Each runtime function's contract
  as a relation on heaps, arguments and results, independent of any
  semantics. `c` instantiates them for the C semantics; `asm_extern`
  instantiates them for Kraken when it first calls the allocator.
- **Non-vacuity:** every value in each instance's stated domain has a
  heap that represents it, and the contracts are satisfiable together.
- **Footprint lemmas, for asm_extern.** Statements over the byte reader
  only, with no Kraken import: `Encodes H rd ∧ repr x p H` implies the
  bytes of the object's read-only footprint, with its address
  conditions: size and payload for `ByteArray`, and for `String` also
  `m_length`, the character count, which `asm_extern`'s `leanString`
  reads besides `m_size`. The converse holds only under a separate
  premise that the full object is valid. The lemmas that name
  `asm_extern`'s own predicates (`leanByteArray`, `leanString`, in
  `AsmExtern/ABI/Object.lean`) live in `asm_extern`, which requires
  `core`, so that `core` never depends on Kraken.

### `c`

- **Layouts proved.** `lean.h`, frozen by `include_c` against the pinned
  toolchain's headers, and a lemma per layout constant of `core`, proved
  by `decide` on the frontend's layout of `lean.h`'s structs.
  - **Header profile.** In C, `lean.h` includes `<stdatomic.h>`, and
    `<math.h>` when Clang's elementwise min/max builtins are unavailable
    (`<stdlib.h>` only in C++). The toolchain ships only Clang's
    freestanding headers, so the pinned environment includes the host's
    glibc headers and its record hashes them. They are not vendored. On a
    host whose headers differ, re-elaboration fails with an error naming
    the file. The profile is pinned in CI: C17, `-DNDEBUG`, the target,
    and the include roots.
  - **Header lock.** Every `include_c` here, the scalar fixtures and the
    `lean.h` smoke test included, has a checked-in manifest and expected
    record (`lean-c-frontend` milestone 16), wired into Lake by the
    frontend's documented pattern, so an incremental build revalidates
    them. These are milestone 1 deliverables.
- **`DecodesC m H`**: `Encodes H` read through the shared view of a
  `C.Mem` (integer bytes, and the address bytes of stored pointers, which
  are revealed because they are shared).
- **Runtime contracts** (`LeanEnv.contracts`), the `core` contracts as a
  contract library for `lean.h`'s `LEAN_EXPORT` declarations
  (`lean-verified-c-compiler` milestone 14, *Contract libraries*), checked
  against `lean.h`'s declarations:

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_alloc_small_object_core` | `pre`: a positive, 8-aligned size of at most `MI_SMALL_SIZE_MAX`. A fresh 8-aligned block of that size, with `m_cs_sz` initialised as the pinned mimalloc path does; on failure, the process ends through the out-of-memory panic | 3 |
  | `lean_alloc_object` | a fresh 8-aligned block of the requested size, with `m_cs_sz` set to zero; on failure, the process ends through the out-of-memory panic | 3 |
  | `mi_malloc` | a fresh block of the requested size, or null | 3 |
  | `lean_inc_heartbeat` | no memory operations; returns | 3 |

  Only the toolchain's mimalloc build (`LEAN_MIMALLOC`) is modelled, and
  the fixtures use it. Allocation proofs permit the failure outcomes: a
  process end through the panic is a permitted process end of the spec
  (`CallInTotal`), and a null from `mi_malloc` is a result the code must
  handle.

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_internal_panic*`, `lean_internal_panic_out_of_memory` | no return: `abort` or `exit` only | 3 |
  | `lean_free_object`, `mi_free`, `free_sized` | `pre`: a live heap object; response: the free of exactly that block | 4 |
  | `lean_dec_ref_cold` | `pre`: `RCSound`, extended to multi-threaded objects by the shared-count invariant (their count is at least their in-heap references plus the references this caller holds, part of the trusted concurrency assumption); the caller holds a reference; and every object the call can touch, surviving children included, has a supported tag and count. Response, as a function of shared memory, following Lean's RC model: for a single-threaded `rc == 1` object, or a multi-threaded final drop from `-1`, the frees and child-count writes of the deletion closure, where a surviving multi-threaded child gets an atomic decrement; for a multi-threaded object above the final drop, one atomic decrement; no write at a sticky count. `external` objects (which run a registered finalizer) and promises (which are deactivated) are not supported tags until contracts for those effects exist | 4 |
  | `lean_copy_{sarray,string,expand_array}_nonlinear` | consumes the argument; returns a fresh exclusive copy | 4 |
  | `lean_inc_ref_huge_n`, `lean_mark_mt`, `lean_mark_persistent` | RC writes only | 5 |
  | `lean_nat_big_*`, `lean_int_big_*`, `lean_big_usize_to_nat`, ... | results represent the mathematical value; `mpz` bodies opaque | 5 |
  | `lean_apply_*`, `lean_thunk_get_core`, `lean_task_get` | under a heap interpretation of closures and thunks | 5 |

  Externs are compiled with `-DNDEBUG`, so `lean_notify_assert` needs no
  contract.
- **`LeanEnv`**, a `C.EnvSpec`: the contracts above, and a memory-aware
  top-level contract (decision Q-B a, `lean-verified-c-compiler`
  milestone 14). It is parameterised by the admitted specs, a list of
  symbols with their `LeanFnSpec`s: Lean calls in only to an admitted
  symbol, with arguments that satisfy its `Pre` and `RCSound`.
  `LeanCImplements` admits its own `sym` and `s`, so the call-in it
  proves is never excluded by the top-level contract.
- **The `lean.h` specification library**: a function specification for
  each inline function used, proved once against `lean.h`'s frozen AST and
  applied to a user's unit when its definition matches. A hash only finds
  the candidate specification. The kernel then checks, by decidable AST
  equality, the body and everything in the AST that the proof depends
  on: the bindings it refers to and the layouts. The contracts of its
  callees are Lean predicates, not AST, so reuse also needs either the
  same instantiated contracts, or a kernel-checked proof of refinement in
  the right direction. The user's contract must accept every call the
  proof makes (its `pre` holds wherever the proof's did), and allow only
  responses the proof handles (its `allowed` implies the proof's). Read
  accessors first: `lean_is_scalar`,
  `lean_unbox`, `lean_sarray_size`, `lean_sarray_cptr`,
  `lean_string_size`, `lean_array_get_core`, `lean_ctor_get`.
- **Proof tools**, on `lean-verified-c-compiler`'s `c_exec`:
  - assertions in the logic only: `p ↦ₒ ⟨hdr, body⟩`, `ref p` (one
    counted reference), `p ⇝ v : α` (duplicable `Repr`), `uniq p`
    (from `lean_is_exclusive(p) == 1`), with soundness against
    `RCBalanced` and `FrameOK`;
  - `exclusive_frame`: writing an object preserves every representation
    fact whose footprint is disjoint from it, given `uniq p` together
    with the right to mutate (`p` is owned or reused, not borrowed). The
    count check alone (`lean_is_exclusive`) does not say who holds the
    reference, so it is not enough;
  - `rc_balance`, which closes RC goals over a symbolic heap;
  - the `lean_repr` simp set.
- **The statement.**

  ```lean
  structure LeanFnSpec where
    own    : List Own × Own          -- arguments and result
    Pre    : List AbiVal → LeanHeap → Prop
    Spec   : List AbiVal → LeanHeap → Option AbiVal → LeanHeap → Prop

  def LeanCImplements (units : List CUnit) (sym : String) (s : LeanFnSpec)
      (reuses : List Nat := []) (others : List (String × LeanFnSpec) := []) :
      Prop :=
    C.CImplements units (LeanEnv ((sym, s) :: others)) sym (s.toCSpec reuses)
  ```

  **`LeanFnSpec.of f`**, for a Lean function `f`, is the spec that
  binding needs. Its `own` is computed from `f`'s signature as written.
  Its `Pre` holds whenever each argument represents some value of its
  Lean type (in the instance's domain). Its `Spec` says that the result
  represents `f` applied to the represented arguments. `verified_extern`
  binds only a spec that is `LeanFnSpec.of f.prototype`, or one proved to
  imply it, with a `Pre` that every representing argument list
  satisfies. Binding also needs a coverage proof for the actual Lean
  signature: every value of each argument's Lean type is in its
  instance's domain. So a small-only `Nat` or `Int` argument cannot be
  bound before milestone 5. Results need less: the result's instance
  must represent every output that `f` produces on the covered
  arguments, which a bound proof shows. For example, a `String → Option
  Nat` whose result is at most the string's size gets a small `Nat`. A
  spec with a stronger `Pre`, an argument of partial domain, or a `Spec`
  unrelated to `f` is still provable here, but cannot be bound.

  **One admitted environment per image.** A theorem with `others := []`
  admits only its own symbol, but Lean may call another verified symbol
  first, and two modules may prove separate frozen units.
  - `LeanCImplements.link` lifts theorems over unit lists that define
    disjoint symbols to their concatenation, the image's full C unit
    list, given that each list reaches the other's symbols only through
    their contracts.
  - `LeanCImplements.transport` then moves a theorem to any admitted
    list that contains it, given `LeanCImplements` for every other
    symbol of the list over the same units.
  - The binder and the image check use the full unit list and one common
    admitted list (every verified C symbol in the image), and lift and
    transport each theorem to them.
  - In a mixed image, assembly externs are part of the C program's
    environment, with contracts taken from their `AsmExtern.Implements`
    proofs. That composition is `verified_extern` milestone 5's.

  `toCSpec` packages `DecodesC`, `RCSound`, `RCBalanced` and `FrameOK`
  for `s.own`. With `reuses := [i]`, an exclusive argument `i` is returned
  in place with no allocation.
- **The `lean.h` smoke test.** `#include <lean/lean.h>` with `-DNDEBUG`,
  through `include_c` at the pinned toolchain, elaborates with no errors,
  and the layout lemmas still hold. CI runs it at every toolchain bump.

## Concurrency, and the upstream proposal (decision Q-E a)

Under the sequential semantics, multi-threaded objects (`rc < 0`) rest on
a stated assumption: during the call, other threads change only their RC
fields, and the extern touches those only through `lean.h`'s RC
primitives.

`lean.h`'s default RC path reads `m_rc` non-atomically
(`lean_internal_get_rc`) before choosing an atomic decrement for
multi-threaded objects. Under C11 that is a data race, which a
data-race-free concurrency theorem does not cover.

**Tracked item: relaxed-atomic RC in `lean.h`.** A proposal to
`leanprover/lean4`: make `lean_internal_{get,set,add,sub}_rc` relaxed
atomic loads, stores and RMWs (lean.h:384-433). On x86-64 and AArch64 a
relaxed load or store is a plain move, so the cost is nil, and `lean.h`
becomes data-race-free.
- Drafted here as `docs/upstream/relaxed-rc.md`: the patch, the codegen
  comparison on x86-64 and AArch64 at `-O3`, and a benchmark of Lean's
  test suite.
- Agents only draft it. The human opens it on `leanprover/lean4`, once
  milestone 3 has the proof that motivates it.
- `STATUS.md` records it under `Waiting on` from milestone 3 until it
  lands in a release. Milestone 5 uses it.

## Testing

- **Fixtures** of runtime objects against `Encodes` and `LeanRepr`:
  objects from each allocator path, from Lean code, from the runtime's
  constructors, from compacted regions, and marked multi-threaded or
  persistent. A small C harness, compiled by the toolchain, dumps the
  bytes; a Lean test decodes them.
- **Contract fixtures**: for each runtime contract, a C driver that calls
  the function on fixtures, with a counting build of the runtime where
  needed, and checks the response against the contract.
- **The RC model**: `RCSound` and the `lean_dec_ref_cold` contract agree
  with Lean's own RC model (`tests/verif/Verif/runtime/RC.lean`) on its
  states, including the sticky thresholds.
- **Non-vacuity** theorems for `LeanEnv` and each `LeanCImplements`
  example.
- **Examples**, each with `LeanCImplements` proved, under `examples/`.
  Binding, image checks and the difftest are `verified_extern`'s.

## Coordination

- **Producers.** `lean-c-frontend` (milestone 16: `include_c`, the pinned
  environment, typedef names, provenance) and `lean-verified-c-compiler`
  (milestone 14: memory-aware contracts, contract libraries,
  `CImplements`, `toImage`, `c_exec`; milestone 4's casts, flexible
  arrays and bit-fields; milestone 9's atomics). Frontend milestone 16
  and compiler milestone 14 are proposed in kim-em/lean-c-frontend#188
  and kim-em/lean-verified-c-compiler#236. `STATUS.md` lists every
  producer deliverable that milestone 1 needs under `Waiting on` until
  it is published.
- **Consumers.** `asm_extern` (`core`) and `verified_extern` (both).
- Requests follow the companion plans' *Coordination* rules: an issue in
  the producing repository titled `[from lean-ffi-proofs] ...`, labelled
  `cross-repo`, with the exact interface and the milestone it blocks.
  Keep `STATUS.md` with the same headings.
- **Expected dependencies.** The companion plans' dependency table has
  this row for the work this repository consumes:

  | Consumer milestone | Needs |
  |---|---|
  | `lean-verified-c-compiler` 14 | `lean-c-frontend` 16 |

## Milestones

Phases are those of the four-repository plan, shared with
`verified_extern`. Phase 0 needs nothing from this repository; it is
`verified_extern`'s milestone 0.

1. **Skeleton and scalars** (phase 1).
   - Both packages, CI, `docs/TRUST.md`, `docs/SOURCES.md`, `STATUS.md`.
   - `core`: `Own`, the scalar `LeanRepr` instances, and the empty heap
     facts a scalar call needs.
   - `c`: `LeanEnv` with no runtime contracts and a top-level contract
     that restricts only which symbols are called; `LeanCImplements` for
     scalar signatures (`Pre` is `True`); `LeanFnSpec.of` for scalar
     signatures, with its coverage proofs; `LeanCImplements.link` and
     `.transport`; the header-lock mechanism and the records of the
     scalar fixtures. The `lean.h` record comes with the smoke test in
     milestone 2.
   - Needs: `lean-verified-c-compiler` milestone 14's `CImplements`,
     `CallInTotal` and minimal `c_exec`, and its intake and proof support
     for 64-bit unsigned arithmetic (milestone 4's integer types);
     `lean-c-frontend` milestone 16's `include_c`.
   - Exit: SipHash-1-3 and FNV-1a on a `UInt64` word, in C, with
     `LeanCImplements` proved for `LeanFnSpec.of` of their prototypes,
     so `verified_extern` can bind them, and standard axioms only.
2. **The heap model and borrowed reads** (phase 2).
   - `core`: `LeanHeap`, `Encodes`, layouts, `LeanRepr` for `ByteArray`,
     `String`, `FloatArray` and `Array` of scalars; the asm_extern lemmas.
   - `c`: layouts proved from `lean.h`; `DecodesC`; the memory-aware
     top-level contract; the read accessors of the `lean.h` library; the
     smoke test.
   - Needs: memory-aware contracts (Q-B), and the intake's casts, flexible
     arrays and bit-field reads, in `lean-verified-c-compiler`. The full
     `lean.h` includes `<stdatomic.h>`, so the smoke test and any proof
     that feeds the whole header's AST to the compiler's intake also need
     atomics: the frontend's (milestone 9) and the compiler's
     (milestone 9). The profile pins the elementwise builtins off, so
     `lean.h`'s float min/max use `isnan` and `signbit` through
     `<math.h>`. This needs the compiler's floats slice with those
     operations, and an end-to-end intake check of the whole header on
     that branch. The builtins branch is pinned instead only once
     `lean-c-frontend`'s optional builtins and the compiler's support for
     them land.
   - Exit: asm_extern's FNV1a and Utf8Hash examples in C, proved; the
     footprint lemmas proved; fixtures pass for every type and value
     domain delivered so far.
3. **Allocation and object results** (phase 3).
   - Allocator and panic contracts; `RCSound` and `RCBalanced` with
     `produced` only; `deriving LeanRepr`; small `Nat` and `Option`
     results; `lean_inc` of borrowed children.
   - Draft the relaxed-atomic RC proposal.
   - Needs: the compiler's atomics in the intake (milestone 9), for
     `lean_inc`'s multi-threaded branch.
   - Exit: a `ByteArray → ByteArray` map, a `String → Option Nat` and a
     structure-returning function in C, proved; non-vacuity of `LeanEnv`;
     contract fixtures pass.
4. **Owned arguments and destructive update** (phase 4).
   - `lean_dec_ref_cold`, free and copy contracts; `ref`, `uniq`,
     `exclusive_frame`; `consumed` in `RCBalanced`; `reuses`.
   - Exit: `xorInto (a : ByteArray) (k : @& ByteArray) : ByteArray`,
     proved with `reuses := [0]` for every representing `a`, including a
     multi-threaded one, which takes the copy path and the multi-threaded
     drop; `rc_balance` closes every RC goal of the
     milestone's examples without manual arithmetic.
5. **Shared, persistent and big objects; closures** (phase 5).
   - Multi-threaded and persistent objects under the relaxed-atomic RC
     mode, with `lean-verified-c-compiler` milestone 10 replacing the
     concurrency assumption.
   - Needs: the relaxed-atomic RC change in a Lean release; the
     compiler's concurrency fragment extended to relaxed loads, stores
     and RMWs (it names sequentially consistent, release and acquire
     orders today; a `[from lean-ffi-proofs]` request); and an
     interference argument, stated here, that the runtime and other
     threads preserve the heap invariant. A refinement theorem alone
     does not give that. Also a concurrent per-call image guarantee:
     milestone 14's `CallInTotal` and `toImage` are sequential, so the
     binder needs their concurrent form from `lean-verified-c-compiler`
     (a `[from lean-ffi-proofs]` request). `RCBalanced` and `FrameOK`
     cannot carry over unchanged: another thread's drop can fall between
     a call's entry and return, and other threads can change objects
     outside the call's reach. So milestone 5 replaces them with per-call
     ownership accounting (each call's own consumed and produced
     references) and a frame condition that allows the other threads'
     steps, both permitted by the interference argument. Together these carry a proof about a call
     made from several threads to the image.
   - Big `Nat`/`Int` through runtime contracts; closures, thunks and
     tasks through a heap interpretation.
   - Exit: an extern on multi-threaded objects proved under the
     concurrency theorem; a `Nat` extern correct on big values; an extern
     that applies a closure argument.

Phase 6 (the function-level compiler theorem, AArch64) is outside this
plan until `lean-verified-c-compiler` states the theorem.

## Definition of done

- Milestones 1–5 are complete, with their exit criteria.
- `docs/TRUST.md` lists every trusted definition with its evidence.
- `README.md` explains how to state and prove `LeanCImplements`, how
  `asm_extern` uses `core`, and how to run the fixtures.
