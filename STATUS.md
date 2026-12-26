# Status of lean-object-model

This repository was kim-em/lean-ffi-proofs, whose `core` package it now
is (PLAN.md, *The split*). The status of the `c` package, its header
lock, the C fixtures and milestone 1's statement and proofs (branch
`lvcc-bridge`, `bridge/`) moved to [lean-c-ffi-proofs's
STATUS.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/STATUS.md), as did the deviations and open items about
`c`. This file's pre-split text is at commit 653b64a, as history.

## Toolchain

`leanprover/lean4:v4.38.0-rc1` (`lean-toolchain`).
`asm_extern` and lean-c-ffi-proofs (`c/` and `bridge/`) are on `v4.38.0-rc2` at their
`main`, and require this package at commits whose `lean-toolchain` is `v4.38.0-rc1`
(README.md's *Using this package* asks for the pinned commit's toolchain).

## Milestones complete

Audited against PLAN.md's *Milestones* (this package's parts, and the
exits that stayed here) at main 6c9b322, whose CI run passed
(`scripts/check.sh`). A milestone is listed here only when every bullet
and its exit are on main.

- **Milestone 1:** the package, CI, `docs/TRUST.md`,
  `docs/SOURCES.md` and this file; `Own` and `AbiVal`
  (`LeanObjectModel/Basic.lean`); the scalar `LeanRepr` instances
  (`LeanObjectModel/Repr.lean`) with their heap independence
  (`LeanRepr.HeapIndep`, the empty-heap facts a scalar call needs) and
  non-vacuity (for the floats `FloatBits.float_ofBits_toBits` and
  `FloatBits.float32_ofBits_toBits`). The exit (PLAN.md, milestone 1:
  SipHash-1-3 and FNV-1a in C) moved to kim-em/lean-c-ffi-proofs with the
  `c` package, whose STATUS.md tracks it (*`c` package, milestone 1's
  statement and proofs*: the `lean.h` fixtures proved individually, end
  to end, in its `bridge/`; still open there: their move into `c`, the
  top-level call gate, and the combined link and shared image, which
  still use the `<stdint.h>` units; so its milestone 1 is not yet
  complete). This package's share is what that statement imports
  (`bridge/LffiBridge/Statement.lean`, the consumers' list in
  README.md): the scalar instances' `repr` and `Dom`, `AbiVal`, `Own`
  (the element type of a spec's ownership field) and the empty heap.
  The instances' `repr` and `AbiVal` are checked here by the scalar ABI
  fixtures (`scripts/fixtures.sh`, `tests/FixtureCheck.lean`'s
  `Abi.check`, read at `LeanHeap.empty`); the empty heap by
  `empty_none` and `empty_ofList`, and a scalar's `repr` there by
  `empty_repr` and `empty_repr_cases`
  (`tests/LeanObjectModelTests/TrustSpecs.lean`).
- **Milestone 2** (complete by Kim's ruling, with the derive limits below):
  - On main:
    - `LeanHeap`, `Encodes` and `Layout` (`Heap.lean`,
      `Encodes.lean`, `Layout.lean`);
    - `LeanRepr` for `ByteArray`, `FloatArray`, `String` and `Array α`
      (`Repr/Objects.lean`). As PLAN.md defers it, entry coverage of
      boxed array elements whose pointers were never exposed waits on
      compiler provenance (compiler #24). The lemmas read from an
      assumed encoding;
    - the byte-reader footprint lemmas: over a full encoding
      `IsByteArray.footprint`, `IsFloatArray.footprint`,
      `IsString.footprint` and `IsArray.footprint` (`Footprint.lean`);
      over a view `IsByteArray.footprintView`, `IsFloatArray.footprintView`,
      `IsString.footprintView`, `IsArray.footprintView` (with
      `IsArray.footprintView_uint64` and `_float` for boxed elements) and
      `BoxedBytes.footprintView`, `BoxedBytes.word_footprintView` and
      `BoxedBytes.tag_footprintView`, the view's determination of the
      value (`IsByteArray.unique`, `IsFloatArray.unique`,
      `IsString.unique`, `IsArray.unique`, and the `viewUnique_*`
      lemmas here and in `PointsTo.lean`) and its framing (`EncodesView.mono`) (`View.lean`);
      and at the value level the reads of `ValueAt` (`byteArray_size`,
      `byteArray_get`, `string_size`, `string_length`, `string_get`,
      `floatArray_get`, `array_elem`, the box payloads), with
      `ValueAt.unique` (`PointsTo.lean`), a constructor's `m_tag` in its
      footprint for the tag and inversion lemmas;
    - the borrowed-entry counts (`RCSound`, `RCSoundMT` and
      `BorrowedLive`, `RC.lean`);
    - the per-type lemmas from `deriving LeanRepr` (relating a C or asm
      access of a user type's fields to the Lean value in one step:
      `leanField_*`, `leanTag_*`, `leanAddr_*`, `leanMk_*`,
      `leanInv_*` and `leanSet_*`, from the generic lemmas of
      `CtorFields.lean`). They are tested on `Rec`, `Shape` and an
      abstract machine (`tests/LeanObjectModelTests/DeriveFields.lean`).
      They are generated for any number of constructors and fields
      (tested at 40 of each), and a lemma that does not elaborate is
      an error, except in the cases the handler's documentation lists.
      No inversion lemma is generated for enumerations. No update lemma
      is generated for a field another field's type depends on, or when
      an object field's type is not `LeanRepr.Local` (`HasOpaque`);
    - the footprint lemmas proved (half of the exit).
  - The exit's fixtures ("fixtures pass for every type and value domain
    delivered so far"): `scripts/fixtures.sh` passes (its counts of
    fixtures, objects and scalar ABI records are in each gate log;
    `Unit`'s two records are its tagged object `lean_box(0)`). It checks every delivered type in
    the heap, boxed scalars included, and the unboxed scalar ABI
    (`LeanRepr.repr` at an `AbiVal`) of every builtin scalar type at its
    boundary values (zero, the extremes, both sides of the sign bit; for
    the floats both zeros, the infinities, subnormals and NaNs with
    payloads; for `Char` the surrogate gap's edges and `0x10ffff`):
    returned and taken by `@[export]` functions, and taken and returned
    by `@[extern]` C functions, with every scalar type also as a field
    of one derived constructor. Lean's compiled `Float.ofBits` gives the
    canonical NaN, so NaN payloads cross only from C to Lean (recorded
    from the C argument's bits, and into a box). `scripts/layout-check.sh` checks every `Layout` constant but the
    two big-number ones (`Init`'s, not `lean.h`'s) and
    `Layout.miMinBlock` (mimalloc's), and `OpaqueKind`'s
    sizes, slots and tags, against `lean.h` (each generated from the
    Lean definitions; the counts checked and skipped are in the gate
    log) with the toolchain's clang
    under the extern profile's flags and the host's clang and gcc. It
    is clang's layout of `lean.h` with the toolchain's headers, not
    lean-c-frontend's. lean-c-ffi-proofs's scalar fixtures pass only
    `uint64_t`.
  - Beyond milestone 2's exit: `BaseIO` and `IO` at an `@[export]`
    boundary (as nerodia's ABI assumes;
    `LeanObjectModel/Repr/IO.lean`, `needs-human-review`):
    `BaseIOResult`, `EIOResult`, `IOResultOk`, `IOResultError` and the
    `LeanRepr` instances of `ST.Out` and `EST.Out`; checked against the
    IR and emitted C of real `@[export]` declarations
    (`tests/LeanObjectModelTests/IO.lean`: no world parameter) and by ten
    fixtures (`io_*`), with tag-flip self-tests.
  - Beyond milestone 2's exit: `IO.Error`'s representation (derived;
    `LeanObjectModel/Repr/IOError.lean`, `needs-human-review`): derived
    (`deriving instance LeanRepr for IO.Error`), with its generated field,
    tag, address, construction and inversion lemmas, `leanFrame` and
    `LeanRepr.Local`; and the reads of an `EIO` result through a view
    (`ValueAt.estOut_*`, `EIOResult.error_reads`: an `IO` error result's
    field is `ValueAt` the thrown `IO.Error`). Checked against the
    compiler's layouts and the IR of `Init`'s `lean_mk_io_*` constructor
    functions (`tests/LeanObjectModelTests/IOError.lean`), and by 34
    fixtures (`ioerr_*`: every constructor from the runtime's own
    constructor functions, `lean_decode_io_error`, Lean's code and a
    failing `IO` action), with errno-code and tag self-tests.
- **Milestone 3** (complete by Kim's ruling, #67, audited at main 04642d2):
  - On main:
    - the allocator and panic contracts (`Runtime.lean`:
      `AllocSmallObjectCore`, `AllocObject`, `MiMalloc`, `AllocCtor`,
      `NoReturn`, `IncHeartbeat`; non-vacuity `allocCtor_satisfiable`
      and `miMalloc_zero_satisfiable`). The size preconditions of
      `AllocSmallObjectCore` (positive, 8-aligned, at most
      `MI_SMALL_SIZE_MAX`) and `AllocObject` (at least the header), and
      `AllocCtor`'s bounds on its tag, field count and scalar size
      (lean.h:879's `assert`), are definitions (`AllocSmallObjectCorePre`,
      `AllocObjectPre`, `AllocCtorPre`), outside which the contracts
      claim nothing. `MiMalloc` at size 0 returns
      null or a reserved block of mimalloc's smallest size
      (`miMallocExtent`, `AllocView.Reserved`: freeable, not accessible),
      as PLAN.md's row says; the contract fixtures' zero-size calls are
      checked against it;
    - `RCSound`, and `RCBalanced` with `produced` for results
      (`ResultFacts.lean`: `Inc.rcBalanced`,
      `AllocView.WF.ctorResult_rcBalanced`, `RCSound.of_rcBalanced`);
    - `deriving LeanRepr` (`derive/`);
    - small `Nat` and `Option` results (`some_nat_result`,
      `RuntimeFacts.lean`);
    - `lean_inc` of borrowed children (`ctorResult_of_inc_rcBalanced`,
      `_rcSound`, `_rcSoundMT`);
    - heap monotonicity of the representations (`Mono.lean`);
    - the contract fixtures, which pass (`contractcheck`, with mutation
      self-tests; its record count is in each gate log). Each milestone 3 contract has one:
      - successful allocations;
      - standalone `mi_malloc` (`MiMalloc`): fresh blocks at object
        addresses, apart from each other and from live objects. The
        heap's blocks in use gain exactly the block returned (by
        mimalloc's block visitor), and nothing else is written. Three
        sizes too large return null;
      - `lean_inc_heartbeat`;
      - the panic entry points (`NoReturn`), each in a child process:
        the three `lean_internal_panic*` functions (called through
        pointers without `LEAN_NORETURN`, so that a return would be
        seen), `lean.h`'s checked size arithmetic (inline, so a return
        there would be undefined rather than seen), and
        `lean_alloc_object`'s out-of-memory arm. Each must end the
        process with a failure exit status or `SIGABRT` (all exit with
        status 1);
      - `lean_inc` of a heap object (`Inc`'s object arm, only `m_rc`
        written) at every kind of count;
      - the count primitives.
    - the runtime's RC steps against this package's RC predicates. The
      contract fixtures check They check every deletion record, and
      four runs of `lean_inc`, `lean_dec` and `lean_dec_ref_cold` on
      graphs (single- and multi-threaded, persistent, in the sticky-drop
      band, a cycle the drops leave alive). Each step is checked against
      `Inc`, `DecRef` or `DecRefCold` (`Deletion`'s order and
      survivors). Every live node's recorded bytes must be `ObjAt` the
      model's object, with its spare capacity untouched. The heap's
      blocks in use must lose exactly the freed nodes and gain none. Its
      heaps before and after are checked against
      `RCSoundMT` and the step against `RCBalanced`, with the external
      references it consumes or produces. The Boolean checks are proved
      to imply the predicates (`rcSoundMT_of_B`, `rcBalanced_of_B` in
      `tests/LeanObjectModelTests/RCChecks.lean`).
    - agreement of the RC predicates with Lean's RC model (PLAN.md,
      *Testing*), by a differential check (`rcagree`,
      `tests/LeanObjectModelTests/RCAgree.lean`, run by
      `scripts/check.sh`). `RCModel.lean` copies verbatim the model's
      count functions, classification, `refCount`, `run`, `runIdeal`
      and `tracks` (`tests/verif/Verif/runtime/RC.lean` at
      v4.38.0-rc1). It checks `rcKind` against that classification at
      every threshold. `rcagree` generates 4000 well-formed heaps:
      sharing, cycles and self-loops; constructors, arrays and thunks
      with null slots; single- and multi-threaded, persistent, sticky
      band, frozen and overflowed counts, and counts next to `INT_MAX`
      and the drop threshold. Each has external references, some of
      them borrowed. On them it runs about 62000 steps of
      `lean_inc_ref_n` (amounts past `UINT32_MAX`), `lean_dec_ref`,
      `lean_dec_ref_cold` and borrowed calls, and markings among them:
      about 2600 of `lean_mark_mt` and 1300 of `lean_mark_persistent`,
      with the other steps going on after them.
      - Each step runs as the contracts give it (`IncRefN`, `DropBy`,
        `delLoop` and `decN`). It is checked against `RCSoundMT`,
        `RCBalanced`, `Deletion`, `DropPre` or `DecRefColdPre` (on a
        view whose allocator blocks are the nodes) and `BorrowedLive`.
        Each check is Boolean, proved to imply its predicate. A freeing
        drop is checked against `DropBy`'s heap and view clauses
        (`dropView_of_B`: the `Deletion`, and the view's blocks less
        the freed ones).
      - The same step also runs per object under the model's `run`. A
        freed object drops one reference to each of its children,
        iterated to the least fixpoint. That lift uses none of the
        package's deletion definitions.
      - The two must agree on the freed set and on every live count.
        Where a count is tracked, the package's logical count, the
        model's `refCountNat` and its `runIdeal` must be equal. They
        must also equal the object's references plus its generated
        slack, with the references counted on the model side: from the
        objects the model keeps, and from outside the heap as the steps
        took and dropped them. The package's `edgesFrom` and `ext` must
        match those, and each step's consumed and produced references
        must be the step's own. The model's `tracks` must hold.
      - The markings. The package runs each as
        `MarkMt` or `MarkPersistent` gives it: the counts of a marked
        list rewritten (`LeanHeap.markRc`), the list checked to be the
        contract's `MarkSet` (`markMt_of_B`, `markPersistent_of_B`), and
        the heaps before and after checked against `RCSoundMT` (a
        marking moves counts without moving references, so it is no
        `RCBalanced` step). The traversal itself (`markWalkExec`, a
        `MarkRun`) must end and leave the same objects, header and body
        (that it ends at the return's heap is proved, `markRun_end`;
        this checks the executable walk). One graph in
        eight is large (18 to 40 nodes, node 0 with 17 to 40 fields),
        past the worklist's 16 inline slots: about 30 `lean_mark_mt`
        and 80 `lean_mark_persistent` calls grow the worklist, where the
        contracts allow an abort (`markSpills_iff`). About 1150 of the
        `lean_mark_mt` calls mark something in `MarkMtPre`'s domain,
        about 500 of them resetting a count and 330 in band
        (`MarkMtInBand`, `markMtInBand_of_B`), and about 1150 of the
        `lean_mark_persistent` calls in `MarkPersistentPre`'s
        (`markPre_of_B`). The other calls mark nothing.
        The model side rebases each object it visits at the model's
        `markMtRc`; Lean's model has nothing for `lean_mark_persistent`,
        so there the count it leaves is 0, the model's `isPersistent`
        state, and only the later steps on it (no count moves, nothing
        frees it) test the model. The model does not say which objects a
        marking visits: that walk (`leanMarks`) is written in the test,
        over the generator's references and the model's `isUnshared` or
        `isPersistent`, apart from the package's `markClosure`. The
        marked sets must agree, as must the counts, classifications and
        freed sets after the marking and after every later step.
      - Twelve mutated primitives must each produce a disagreement on a
        step of the kind it mutates, and the specific disagreement on a
        hand-made witness (`RCAgree.witness`), which agrees unmutated. They are: no sticky test in
        `lean_dec_ref_cold`; a decrementing multi-threaded drop; no
        saturation in `lean_inc_ref_huge_n`; deletions that skip a
        drop, drop each survivor at most once, or free all the root
        reaches; and a `lean_mark_mt` that marks only
        its argument, one that leaves a count it would freeze unchanged,
        one that lists an address holding no object among those it
        marked (no count changes, so only the marked sets disagree), one
        that takes an overflowed single-threaded count for a shared one
        (`mark-stuck`), a `lean_mark_persistent` that writes 1 rather than 0,
        and markings whose worklist never grows, dropping each push into
        a full one (`mark-inline`).
      - Not covered. The model has no heap, and no persistent marking.
        The pinned file is sequential: its prose announces a section on
        interleavings, but the file has none. So the agreement covers
        counts, the deletion rule and the marked counts. It covers
        neither bytes (`RcUpdate`, `DeletionBytes`, `MarkWrites`'s
        bytes, which the contract fixtures check against the runtime:
        for a marking, only the graph's nodes, spare capacity included,
        not the rest of the frame) nor interleavings.
  - Closed items (no gaps remain):
    - the exit ("contract fixtures pass") holds:
      its last item, `mi_malloc` of size 0, is closed (`MiMalloc`'s
      reserved arm, `AllocView.Reserved`, against which the contract
      fixtures' zero-size calls are checked);
    - the relaxed-atomic RC proposal (`docs/upstream/relaxed-rc.md`) is
      not to be opened, because of its measured cost
      (#46, #52): the patch stops compilers hoisting the exclusivity
      check out of `ByteArray` update loops, which v4.38.0-rc1 relies on
      for big-number loops such as addition. It stays for reference.
      Instead, `docs/TRUST.md` states the `m_rc` premise: `lean.h`'s
      plain reads and writes of `m_rc` behave as relaxed atomic loads
      and stores. `scripts/rc-codegen-check.sh` backs it, at `-O2` and
      `-O3`: with the toolchain's clang for x86-64 and AArch64, each RC
      function's code is that built against the draft's patch except
      for the recorded differences (`fixtures/rc_codegen.expected`);
      with the host's GCC and clang (x86-64), a check of the accesses'
      shape only: each function's `m_rc` accesses are single aligned
      32-bit accesses and match the patch's up to the known kinds of
      difference (GCC's `lean_dec_ref_known`: the first only; the
      loops partly). The separately built
      runtime's own accesses are not covered: they stay with Lean's
      runtime rows.
- **Milestone 4** (complete by Kim's ruling, #72, audited at main e5899df):
  - On main, a contract for each bullet, and `lean_dec_ref_cold`'s
    entry invariant, the shared count with its ledger (`GlobalInv`,
    under *Milestone 5* below):
    - the drop and deletion contract (`DropBy`, `Deletion`, `DecRef`,
      `DecRefCold`), `FreeObject`, `MiFree`, the copies and the three
      `ensure_exclusive` functions (`Runtime.lean`);
    - the view's consistency for each of them (`FreeFacts.lean`,
      `CopyFacts.lean`). The drops and copies also have `RCBalanced`
      (`consumed` and `produced`) and frame facts
      (`CopyExpandArray.facts`, `*EnsureExclusive.facts`). A bare
      `FreeObject` or `MiFree` has consistency only: the freed object's
      references are the caller's to account for;
    - `Ref`, `Uniq`, `exclusive_frame`, `LeanRepr.Local` for every
      instance in this package, and `Reuses` (`Ownership.lean`). The in-place example
      `inPlaceUpdate` proves pointer reuse only, until the contracts
      carry an allocation trace;
    - `BorrowKept` (`RC.lean`, trusted: at entry, each borrowed
      argument is counted by a reference the call does not consume, from
      Lean's `ExplicitRC`), with `Uniq.not_borrowed` and
      `exclusive_frame_borrowed`/`exclusive_frame_global_borrowed`: an
      exclusive owned argument is not also borrowed, and the facts at
      the borrowed arguments survive its write; and
      `ValueAt.byteArray_write`, `ValueAt.frame_exclusive` and
      `ValueAt.frame_borrowed` (`PointsToWrite.lean`): a `ByteArray`'s
      data written in place, and the other values kept, at the value
      level;
    - `rc_balance` (`FreeFacts.lean`);
    - contract fixtures: spot checks of `lean_free_object`, the drops
      and the copies, with the allocator frees they make logged; and
      `mi_free` and `mi_free_size` of raw pending blocks from
      `mi_malloc`. Exactly that block is freed, with its allocation size
      for the sized form. mimalloc's block visitor shows it out of use
      afterwards, and its neighbours still in use and unchanged. `MiFreePre`'s
      pending-block case checks membership and size, not who owns the
      block: that the caller owns it is an assumption about how the
      view was built.
  - Restrictions: the copies assume `LEAN_ABORT_ON_NONLINEAR` unset
    (PLAN.md, *The trust story*; `scripts/fixtures.sh` unsets it).
    `DropPre` needs the objects other than the root whose counts the
    drop can exhaust at `Packable` addresses (conservatively: only those
    `set_next` links need it), not the whole 64-bit space.
  - Closed items (no gaps remain in this package):
    - PLAN.md's three milestone 4 open items on the RC ledger
      (out-of-scope references, the sticky-drop slack, and ownership
      transfers that write no count) are settled by `GlobalInv`: each has
      its ledger entry (`docs/TRUST.md`, the `GlobalCount` row);
    - every domain that assumed `RCSoundMT` has a `GlobalInv` form, with
      its sequential domain as the empty-ledger case: the drops
      (`DropPreGlobal`, #55, from the deletion worklist since #66), the
      frees, scalar-array and string copies and their `ensure_exclusive`
      (`GlobalDomains.lean`, #56, #66), the array copy and
      `lean_ensure_exclusive_array` (`ArrayGlobal.lean`, #58, split by
      path in #66), and `Uniq.sole` and `exclusive_frame`
      (`OwnershipGlobal.lean`, #65);
    - #66 also closed a gap from #58: a count write overlapping an
      object the drop does not reach, or outside a zero-extent object,
      is now rejected.

    The exit itself, `xorInto` in C, is kim-em/lean-c-ffi-proofs's.


## In progress

- **Milestone 5:**
  - On main:
    - big numbers (`ByteArray`s holding their `BigNat`: `IsBigNum`,
      `bigNatBytes`, `bigIntBytes`), and `LeanRepr Nat` and `Int` for
      small values and big ones within `BigNat`'s bound;
    - contracts for the operations PLAN.md enumerates
      (`lean_nat_big_{add,sub,mul,div,mod,eq,lt,le}`, the
      `lean_int_big_*` counterparts with `ediv`/`emod`, and construction
      from `uint64`/`size_t`/`int64`), with their facts (`BigNum.lean`)
      and contract fixtures. The binary operations' domains
      (`NatBigPre`, `IntBigPre`) need one big operand and `TempSafe`
      counts on both, so an operand in the sticky-drop band, say, is
      outside them;
    - closures (`ObjBody.closure`) and `lean_apply_n`. `Apply` models
      under-, exact- and over-application, through `CodeSpecs`. Its
      domains: `ApplyPre`, the saturated case
      (`fixed.length + args.length = ar`) on a heap closure;
      `ApplyUnderPre`, under-application (`fix_args`, no code runs);
      `ApplyOverPre`, over-application, with the code's domain at the
      state the runtime calls it from (`OverCall`) and a caller-supplied
      domain for what follows its return; and `ApplyErasedPre`, a tagged
      scalar standing for an erased function, applied to tagged scalars.
      `IsFunN` is a closure missing any number of arguments (`ReprTy`
      argument types, a curried function of them), `IsFun` and `IsFun2`
      its one- and two-argument cases, and `applyN_callPost_of` its
      saturated application from a caller's entry state, at any arity.
      `IsFun` and `apply1_correct` cover one argument applied to a
      closure missing exactly one. Its captures may be heap objects:
      `IsFun` names a capture invariant, local to the shapes of what the
      captures reach (`CapturesLocal`, ported from #38), that holds now
      and that the code's spec assumes; a release keeps it when the
      closure is not multi-threaded (`ReleaseClosure.capture`). The
      closure may have any count, multi-threaded included: `ApplyPre`
      gives the caller's entry state (`ApplyPre.entryOK`), whose release
      keeps what the captures and the argument reach
      (`ReleaseClosure.entryOK`); `apply1_of_release` states the
      application given that survival, with no entry state;
    - other arities (`ClosureArity.lean`), with captures of any kind.
      From a caller's entry state (`EntryOK` on the closure and the
      arguments) the closure may have any count, multi-threaded
      included, and capture preservation is derived; the arguments of
      `apply2_correct`, `apply_overN`, `apply_over1`,
      `apply_over2_correct`, `apply_over2_first_returns` and
      `applyUnderN` may be heap objects (`apply2_correct` is the result's
      correctness only, with no legal run). Without one,
      for tagged-scalar arguments (`ReleaseClosure.capture_of`):
      `apply1_scalar_of_counts` asks that the closure not be
      multi-threaded and, when exclusive, be unreferenced, unless its
      captures are tagged scalars; `apply_over1_computes` asks that an
      exclusive closure be unreferenced (or its captures tagged
      scalars), and that it not be multi-threaded (or have tagged-scalar
      captures) only through `lean_apply_m`; `applyUnder_correct` asks
      that it not be multi-threaded whatever its captures:
      - `apply1_scalar`: a tagged-scalar argument, from a caller's
        entry state;
      - erased arguments are `lean_box(0)` (`LeanRepr.erased`), and
        `apply1_erased` applies a closure to one; `Apply.scalar` and
        `applyErased_satisfiable` cover the erased function;
      - under-application: `FixArgs.result` (the new closure holds the
        old fixed arguments, then the new ones); `applyUnderN`
        (`FixArgsEntry.lean`), from a caller's entry state at any count
        and with heap arguments: a closure representing `g` of
        `ts₁ ++ ts₂` applied to words representing `xs` of `ts₁` returns
        a closure representing `g` applied to `xs` (`IsFunN` at `ts₂`),
        from an entry state on it alone (`FixArgs.entryOK`), when its
        address is packable (`Packable r`, which `RuntimeEnv.Packable`
        gives through `FixArgs.packable`); `ApplyUnderPre`, now
        asking for a consistent view and the reach of the closure and
        the arguments in a drop's storage, gives the caller's entry
        state (`ApplyUnderPre.entryOK`); and, with no entry state,
        `applyUnder_correct`: a closure, not multi-threaded, representing
        `g : α → β → γ` (`IsFun2`, missing two arguments) applied to `x`
        returns a closure representing `g x` (`IsFun`, the same capture
        invariant), when what the captures reach is live and well-formed
        (as in a consistent heap); `applyUnder_of_live`, for tagged-scalar
        captures at any count, when the new closure survives the release;
      - `apply2_correct`, `IsFun2`'s saturated application from a
        caller's entry state, heap arguments and any count;
        `apply2_of_release`, with no entry state, given that the release
        keeps what the captures reach;
      - over-application, compositionally (`Apply.over`,
        `Apply.over_one`): the code is called within its
        spec's domain, and the result is that of applying what it
        returned to the rest. `apply_overN` (`apply_over1` its
        one-argument case), from a caller's entry state on a closure
        missing `ts.length` arguments, the arguments it takes and the
        rest (heap objects or tagged scalars), through `lean_apply_m` (released first) or
        `apply_oversat` (released after): the code is called from an
        entry state (`OverCall.entryOK`), its return is a legal run's
        (`CodeSpec.Legal`), and the rest's application starts from an
        entry state from the caller's frame, what the rest reaches
        keeping its shape. `ApplyOverPre` covers the call's prefix:
        what follows the code's return is a domain `Rest` the caller
        supplies. `apply_over2_correct`, for a closure missing one
        argument whose code computes `g : α → β → γ` returning an
        `IsFun` closure (`LeanRepr.ofCode`), through `apply_oversat`,
        with heap or tagged-scalar arguments: from the caller's entry
        state on the closure and both arguments, a successful result
        represents `g x y`, at any count of either closure, through
        `apply_over1` and then `apply1_callPost_of`. A return is proved
        for a saturated call
        (`apply1_returns_on`) and for an over-application's first call
        (`apply_over2_first_returns`), under the allocator premise and
        room at every callee entry the binding's precondition reaches,
        not for the application of the first call's result;
      - contract fixtures: 44 applications with tagged-scalar captures
        and arguments (a single capture and the first argument
        `lean_box(0)`), in one step or
        two (an under-application followed by saturation,
        over-application, through `lean_apply_m` too, or another
        under-application), checked against `Apply`'s simulation run
        twice, with mutation self-tests;
    - the operation rules of a call into compiled code
      (`CallRules.lean`, trusted): ownership tokens for the arguments, and
      retain, drop, allocate, initialize, publish, in-place update and
      free at runtime-helper granularity, with a failed allocation
      attempt (a resource failure or a size rejection, its request
      the run's last event), an internal failure and
      a configured panic as the permitted ends (`CallPost`); the
      observation's allocation attempts and their total
      (`CallObs.requests`, `CallObs.demand`), with every granted block a
      positive packable request within `mallocMax` (`CallPost.requests_ok`). Proved from
      them (`CallSummary.lean`): each operation keeps the call's
      invariant and the caller's frame (`CallStep.inv`), so every
      observed state of a legal run does, for returns and aborts alike
      (`LegalRun.summary`, `CallPost.trace`), and a return leaves a
      consistent view, `RCSoundMT` for the caller's references plus the
      result, a live result (in a drop's domain when it reaches no
      task with a tracked count), and the shapes and bytes the caller
      keeps (`CallPost.summary`). Legal runs for an identity
      callee, a `String`-allocating one, one dropping a capture and a
      getter of a persistent global
      (`tests/LeanObjectModelTests/CallRules.lean`). A call the code
      makes directly to code obeying the rules, from the callee's
      entry, is a legal run of its own (`CallNest.lean`, `CallPost.nest`,
      proved); an application through `lean_apply_*` also releases the
      closure, which is not yet projected onto the rules. A drop is restricted to
      references reaching no task with a tracked count (`TaskFree`), not
      the call's whole reach. `IsFun`'s code may read globals: the spec
      declares them (`CodeSpec.globals`, none by default), `IsFun`
      takes the caller's global environment (`GlobalEnv`: the globals'
      objects and an invariant on what they reach, which every step
      keeps, `CallPost.globalsInv`, realizable,
      `GlobalEnv.Realizable`), `Accepts1` and `Computes1` assume that
      invariant at the code's entry, which the caller establishes in its
      own entry state, and `Accepts1` asks the declared globals to be
      among its roots, so a spec cannot narrow its entry states by
      declaring a global no caller has (`getter_isFun`,
      `getter_not_isFun_none`). `IsFun`'s `Accepts1` is stated on the rules
      (`CodeSpec.Legal`, `CodeSpec.Progress`, over the spec's
      executions: each execution a legal run within the
      spec's relocation-invariant resource bound, `CodeSpec.bound`,
      and each returning or ending in a resource failure; proved: an
      execution the spec lists returns under the allocator premise
      `AllocServes`, that an abstract allocator relation fixed at the
      call's entry (`AllocRel`) refuses no request that fits the bound
      on the legal prefixes it reaches (it need not answer; the return
      also needs the observation to follow the relation,
      `CallObs.Follows`; both hold at once for a concrete relation, a
      bump allocator over the room's gap, `bumpA_serves`, and the
      empty-string code's allocating execution, `allocStr_follows`);
      trusted:
      that a runtime call's executions are exactly the listed ones
      (every actual one listed, every listed one actual) and that their
      grants, frees and refusal are that relation's on legal prefixes
      (the adapter's projection obligation, docs/TRUST.md), and that it ends (termination). So it
      returns from an entry with one free gap of its bound,
      `CodeSpec.returns`, `apply1_returns`, and without the allocator
      premise where the bound is 0; a binding's return promise asks
      for room at every callee entry its precondition reaches
      (`RoomAfter`: `apply1_returns_on` through the release,
      `apply_over2_first_returns` through `OverCall`); the address
      profile's `top` (#70) bounds granted ranges, room and the largest
      resource failure (`oomMax A`);
      regressions for relocated captures, exclusive and
      shared copy paths (a successful shared copy among the
      executions, `copy_shared_returns`), a size rejection before any allocation, two
      blocks live together, a persistent closure left in the only gap
      and an unreachable placement), so code allocating its result is an
      `IsFun` (a fresh `String`, `tests/LeanObjectModelTests/Closure.lean`),
      superseding #60's stopgap, and so is a closure capturing a heap
      string (`fun () => s`). `IsFun` also asks that the closure and its
      capture graph be realizable (`ClosureRealizable`: a
      consistent view with their shapes); a binding promising calls on a
      declared domain asks `CallableOn` (`CallableOnN` at any arity),
      per argument a compatible entry of the code with room for the
      code's bound, which makes `Accepts1` substantive (a capture
      leaving no room for a `String` argument is not `CallableOn`, in the
      tests); `apply1_callPost` gives the rules'
      outcome at an application from the caller's entry state
      (`EntryOK` on the closure and the argument), deriving the code's
      entry through the release at any count (`ReleaseClosure.entryOK`;
      an `ApplyPre` state is such an entry state, `ApplyPre.entryOK`, so
      `apply1_correct` holds at any count of the closure, multi-threaded
      included, with no count premise, for an `IsFun` under no globals;
      a closure reading globals is applied by `apply1_callPost`, from an
      entry state holding the environment's globals and a separate proof
      of its invariant), under the environment the code's legality is
      judged in (`CodeSpec.Legal E`, the adapter's; the tests' specs are
      legal under the profile's geometric room, `RuntimeEnv.anyRoom`, and
      `copySpec_not_legal_noAt80` shows a narrower environment is a real
      restriction). Not covered yet: externs the code
      calls and first-use initialization of a global (`lean_obj_once`). The closure fixtures (stage
      3, `scripts/closures.sh`) trace the calls of compiled closures'
      code at the count, allocation, store and free helpers (the codes calling
      nothing else with heap effects, checked on the linked object's
      symbols), with
      snapshots of the tracked bytes, and replay them on a concrete
      state whose accepted
      steps are proved `CallStep`s and whose accepted returns and ends
      are proved to satisfy `CallPost`
      (`tests/LeanObjectModelTests/CallCheck.lean`): an identity, an
      allocating code, scalar and heap captures (exclusive and shared
      closures), under- and over-application, nested constructors,
      freeing drops (a list freed down its chain with a shared element
      surviving, and the compiler's `lean_dec_ref_known`), reset/reuse
      (in place when exclusive, its shared fallback, a moved-out field
      dropped, a tag set, a reset object freed by `lean_del_object`),
      out of memory and a terminal panic, with each fixture's
      arguments and steps pinned and corrupted traces rejected. The
      script pins the calls: as of 9d45a77e, 24 (21 returns in its main
      run, two out-of-memory aborts and the terminal panic, each checked
      in its own run); the count of rejected traces is in each gate log. The
      exclusive over-applied closure's block, reserved by
      `apply_oversat` through the first body call, is recorded in the
      observed caller frame: live at entry, its bytes unchanged at
      every snapshot, freed with its size after the return. Out of
      memory is injected where the runtime receives a null allocation
      result, without patching it (the wrapped `mi_malloc` for
      `lean_alloc_object`, an exhausted thread heap just below
      `lean_alloc_small_object_core` for a small constructor, after an
      earlier allocation succeeded), and the runtime's own check
      reports it and exits. The boundary is sampled: the proofs
      establish `CallPost` for the reconstructed states, and the
      harness supplies the evidence at the observed events and bytes.
      The replay covers retain, drops (freeing ones as their deletion),
      allocation, initialization, publication, in-place writes and
      frees; the pinned EmitC emits no free of a raw block;
    - `lean_thunk_get` on a forced thunk (the path that does not reach
      `lean_thunk_get_core`) and `lean_task_get` on a completed task
      (`ThunkGet`, `TaskGet`, `thunkGet_correct`, `taskGet_correct`).
      `DropPre` excludes task deletion (DEL-TASK-DEACTIVATE, open).
      Contract fixtures call both on objects built completed
      (`lean_thunk_pure`, `lean_task_pure`)
      holding a tagged scalar or a string, single-threaded, marked
      multi-threaded or persistent. They check the result, that nothing
      is freed, and that the object's and its value's bytes are
      unchanged. These
      contracts do not make an extern with a `Thunk` or `Task` argument
      bindable (PLAN.md);
    - `lean_inc_ref_huge_n` as `lean_inc_ref_n` dispatches to it, above
      `LEAN_RC_INC_MAX`, through `IncRefN`. A direct call below that
      threshold has no contract;
    - the single-threaded forcing of an unforced thunk (`ThunkForce`,
      `ThunkGetAny`, `ThunkGetOwn`, `thunkForce_correct`) and
      `lean_io_wait` on a completed task (`IoWait`, `ioWait_correct`),
      with contract fixtures (`Force.lean`); among other threads, the
      single-threaded forcing is one caller run (`ThunkForce.ownRun`,
      `ThunkGetOwn.ownRun`, `OwnForce.lean`, above), and so is the
      forcing of a thunk shared between threads, the winner's and a
      waiter's (`ThunkForceShared.winnerRun`, `waiterRun`,
      `OwnForceShared.lean`, above);
      waiting on a pending task needs the concurrent invariant, a rely
      in which another thread changes an owning heap edge, and a
      progress premise for that thread;
    - the other big-number entry points (`lean_nat_succ`, `lean_int_neg`,
      the bit operations, the shifts, `lean_nat_pow`, `lean_nat_gcd`,
      which may return either argument, `lean_cstr_to_nat`/`int`,
      `lean_nat_big_to_decimal`; `LeanObjectModel.BigNumOps`), and the
      rest but `String.Slice.toNat?` (`lean_nat_mul` through
      `lean_nat_overflow_mul`, the exact divisions, `lean_nat_powmod`,
      the queries `lean_nat_log2`, trailing zeros, size and hash,
      `lean_int_dec_nonneg`, the conversions to `Int`, and the owned
      `lean_int_to_nat`/`lean_big_int_to_nat` and
      `lean_decode_decimal_lit`; `LeanObjectModel.BigNumMore`), with
      contract fixtures. The last big-number export,
      `String.Slice.toNat?` (`lean_string_slice_to_nat`), has none.
  - The interference argument (`Interference.lean`). Stated:
    - `Rely`, the steps other threads may take on the objects a call
      protects. The protected set and the held counts are parameters,
      not tied to what the call reaches. Nothing is said outside the
      set. `RelyCount` tracks a multi-threaded count above the stuck
      band (`LEAN_RC_STUCK_ST`) and keeps every other count, a stuck
      one included, unchanged;
    - `Interleaved`, the call's steps and theirs in any order;
    - per-call accounting: `CallBalanced`, `CountsFollow` and `CallRun`.

    Proved:
    - `Rely.setRc`, `Rely.not_exclusive` and `Rely.keeps_held`;
    - `Interleaved.rely`;
    - `FrameOK.rely`: a sequential frame step is a `Rely` step on
      protected objects outside its reach that it does not free;
    - `Interleaved.boxed`: a local representation survives an
      interleaving whose steps, the call's and the others', are all
      `Rely` on its footprint;
    - `CallBalanced.trans` and `CallBalanced.rely`;
    - `CallRun.balanced`, for a run whose own steps are all balanced on
      one write set `W`, and whose other threads' steps are `Rely` on
      `W`, so none of them reuses an address of `W`. Different write
      sets per step are not composed.

  - The concurrent global invariant (`GlobalInv.lean`): `GlobalCount`
    and `GlobalInv`, with the signed ledger of transfers in flight
    (`InFlight`: `incPending`, `decPending`, `stale`, `skippedDrop`,
    `skippedInc`, `ghost`) and the objects being deleted, which, like
    addresses without an object, are `Unreferenced` (no thread holds
    them; only `stale` edges point to them). It implies `RCSoundMT` and
    `RCSound` with an empty ledger and nothing being deleted
    (`GlobalCount.rcSoundMT_nil`, `GlobalCount.rcSound_nil`, and
    `GlobalCount.rcSoundMT` for ledgers that lower no tracked count).
    Preservation by each atomic RC step (an increment's check and its
    atomic add separately, a drop's check, commit or skip, the final
    commit into deletion, an edge published before its increment, moved
    in, removed before its drop, cleared after it or copied without a
    count, the deletion loop's drop of a child, a drop or increment of
    an unread count, an allocation, a free, a direct `lean_dealloc`) and
    by `IncRefN`, `Inc`, `DecRefLive`, `DecRef` and `DecRefCold` (the
    deletion included, `GlobalCount.deletion`) as single steps;
    non-vacuity with a transfer in flight, a deletion in progress, a
    `stale` edge outliving its target, and a skipped drop. The
    final decrement's ownership conditions (no holder, only `stale`
    entries) are a premise of `commitDec_final`, not derived. The
    headroom bound its atomic-step claim assumes (every commit of
    pending increments and drops leaves a multi-threaded count strictly
    above `LEAN_RC_STUCK_ST`, and, while it is frozen or has an
    uncounted reference from a skipped increment, at or below
    `LEAN_RC_STICKY_DROP`: a per-state bound, not a history) is a
    trusted premise on the workload over the ledger (`Headroom`,
    `LeanObjectModel/Headroom.lean`, with Lean's
    `frozen_shared_count_stays_shared` on `Int`; it counts unchecked
    pending increments too, so it does not follow from `lean.h`'s
    margin, the follow-up ARMED). It does not charge an edge writer's
    outstanding slots (`edgeInc` entries, `Headroom.edgeInc_irrel`):
    the writer's increment is `Prim.incRefN`'s whole step at the count
    it finds (`PendStep.resolve`); the underflow clause gives an add its
    range only through `Headroom.commitInc_stays_shared`, at `k ≤` the
    `incPending` count, and the other readers (the preservation lemmas,
    `Headroom.commitDec_frozen`'s drop clause) read the `incPending`
    and `decPending` counts and `Undercounts`, not `edgeIncTo`; the
    earlier form, which charged them, is strictly stronger
    (`headroom_Le`, `not_headroomWithEdges_Le`,
    `tests/LeanObjectModelTests/Mark.lean`). The commit steps' hypotheses follow from it
    (`GlobalCount.commitInc_headroom`, `Headroom.commitDec_frozen`).
    Drops' commits and skips keep it, and increments' commits too when
    the increments that freeze a count leave its pending drops in bound
    (`Headroom.commitInc`'s extra hypothesis). Accepted limitation:
    the headroom guarantee holds per state, not over an
    object's history.
  - The marking helpers (`LeanObjectModel/Mark.lean`): contracts for
    `lean_mark_mt` and `lean_mark_persistent` (`MarkMtResult`,
    `MarkPersistentResult`, with their domains, any graph size: the
    traversal is modelled, `MarkWalk`, its worklist growing past its 16
    inline slots with `new[]`; a return writes the `MarkSet`, a failed
    `k`-th request leaves the counts written so far, `MarkFails`;
    `MarkMt` and `MarkPersistent` project a failure to an abort under
    the uncaught premise, and abort exactly when the traversal makes a
    request; that the traversal terminates and ends at the return's
    heap is proved, `markRun_end`; `lean_mark_mt`'s domain includes its
    count resets to `LEAN_RC_STICKY`), contract fixtures (markings
    through every modelled kind the walk traverses, bytes and frees
    checked; every `new[]` request logged and required to be the
    walk's, on graphs past the inline slots and within them; each
    growth failed in turn, ending the process by `SIGABRT`, and again
    under a C++ frame that catches it, leaving the failure result's
    counts; the resets
    around `0x60000000`, `0x70000000`, `INT_MAX` and the overflowed
    range; with mutation self-tests; promises have no model), and
    their facts: the view's consistency and every value kept,
    `RCSoundMT` kept and the marked counts in band exact, the global
    invariant kept with the call as one step (the quiescence premise,
    unstated as a hypothesis) from a consistent view under `MarkQuiet`
    (`GlobalInv.markMt`, with the resets' ledger corrections
    `markResetLedger`, one `reset` entry per reset object, without which
    it breaks exactly when a reset object's references are not the
    `0x70000000` `LEAN_RC_STICKY` reads as, `GlobalCount.markMt_iff`;
    `Headroom.markMt`, given the bound after each write;
    `GlobalInv.markPersistent`), and a persistent object never freed. Accepted limitation: marking
    assumes quiescence, documented rather than stated as a hypothesis.
  - Other threads' RC primitives as interference
    (`LeanObjectModel/RelyRC.lean`): their count-writing steps are the
    invariant's, and each is a `Rely` step (`EnvRC.rely`) for a call
    whose references protect what it reads (`Protects`, the per-call
    count with pending and skipped acquisitions excluded, under which no
    drop of a protected object is the final one); a call among them
    whose own steps are `RelyStrict` steps on its footprint (the floor
    outright, `Rely` with main's `RelyCount` before OPSPLIT 1; a
    read-only call, say) reads the value it held at entry (`Interleaved.valueAt_rc`),
    given the named safe-publication premise (`SafelyPublished`, to be
    derived under the C memory model elsewhere), with a non-vacuity run.
    Accepted limitations: the `ValueAt` stability is
    only for the view's own heap; `EnvRC` picks its RC state (ledger,
    holdings, deletion list) per step, and does not carry it from one
    step to the next; safe publication (`SafelyPublished`) is a
    premise there, split into a structural part (the cut-down heap
    encoded, a premise in this byte-free model, derived for a run of
    the global state, `RelyPublish.lean`) and a visibility part
    (`ReaderAgrees`), to be derived in kim-em/lean-c-ffi-proofs.
  - A drop's domain over the global invariant
    (`LeanObjectModel/DropGlobal.lean`, `DropPreGlobal`, derived from
    the deletion worklist, object.cpp:317-353: the invariant, the
    dropping invocation's references among the threads'; where the
    worklist can enqueue or free an object, one whose count the drop
    can exhaust (`DropExhausts`, the worklist's count check closed over
    what it could free), no ledger entry about it but a `stale` edge
    from one it cannot (`DropLedgerOK`, a premise on the other threads),
    and the object encoded, whole body, in the bytes, allocator-backed,
    packable unless it is the root (which `lean_dec_ref_cold` hands to
    `lean_del_core` without enqueueing it; for the rest conservative,
    since `set_next` packs the previous head), not a task or external
    object, in valid blocks each the
    only size at its address and apart from every other block
    (`DropFrees`); where it reads or moves a count, the root's and each
    reference of an object it can free (`DropTouches`), the count in
    range and in the bytes, within an object at least a header long,
    and, where the drop changes it, its word apart from every other object, pending block and block
    (`CountWordAt`, `DropCountWords`), a surviving root's included; a
    persistent or sticky count is only read; nothing else of an object it only
    decrements, nor of what that references). The sequential `DropPre`
    is the same worklist domain: its storage conditions are on what the
    drop can exhaust, not on everything the root reaches (a drop of one
    of two references to a task is in it), and packability not on the
    root. The drop as one
    step keeps `GlobalInv`, frees only objects whose global count it
    takes to zero (held by no other thread, every survivor's edge to
    them `stale`, `Unreferenced` after), and a value a thread still
    holds whose graph has no `stale` source is read from the bytes after
    it, given a consistent view of the whole heap before it
    (`AllocView.WF`, which a state with another thread's `stale` slot to
    a freed object lacks) (`DropPreGlobal.decRef`,
    `DropPreGlobal.freed`, `DropPreGlobal.valueAt`). With an empty
    ledger and nothing being deleted it gives `DropPre`
    (`DropPreGlobal.toDropPre_nil`), and every `DropPre` state of a
    consistent view whose `ext` holds nothing at an address without an
    object is a `DropPreGlobal` state, the slack added to the holdings
    and only `skippedInc` entries on sticky counts in its ledger
    (`DropPre.toDropPreGlobal`, an accounting completion, not a
    derivation for an existing caller's threads). Non-vacuity with a
    copy paused mid-transfer on a child the drop decrements, which
    `DropPre` rejects, and contract fixtures of drops on graphs
    `lean_mark_mt` shared, checking which objects are freed and the
    survivors' counts.
  - The frees', the scalar-array and string copies' and their
    `ensure_exclusive`'s domains over the global invariant
    (`LeanObjectModel/GlobalDomains.lean`: `FreeRightGlobal`,
    `FreeObjectPreGlobal`, `MiFreePreGlobal`, `CopySarrayPreGlobal`,
    `CopyStringPreGlobal`, `SarrayEnsureExclusivePreGlobal`,
    `StringEnsureExclusivePreGlobal`), with exclusivity stated globally
    (`GlobalExclusive`: at count 1, the invocation's reference the only
    one, no transfer in flight, in one state; for an object the
    invocation owns a reference to, from `m_rc == 1` and the premise
    `StaleOnly`, that every entry about the object is a `stale` edge,
    the ownership discipline that makes `lean_is_exclusive`'s test of
    `m_rc` sound, which neither that test nor `GlobalInv` supplies; that
    no thread acquires it before an in-place update ends is the same
    discipline, not derived; at `m_rc == 1` `ensure_exclusive`'s domain
    asks of the bytes only the count's, at an object address). Each call
    keeps the invariant as one step (the free handing the freed object's non-`stale` edges to the
    invocation, `GlobalCount.freeOwned`; the copies through
    `DropPreGlobal.addFresh`, assuming every object at least a header
    long), the result of a copy or `ensure_exclusive` is
    `GlobalExclusive`, and in that state no other value without a
    `stale` source reaches it. From a consistent view the result
    represents the argument's `ByteArray` or `String`, and a value a
    thread still holds after the call at another word, whose graph has
    no `stale` source, is read as before (a surviving object with a
    `stale` slot to a freed one is not covered). With an empty ledger
    each gives the old domain (`mi_free`'s raw-block arm not restated,
    the object arm requiring exactly one valid block at the object,
    apart from every other block, and no pending block there; the
    copies' drop domain, `DropPreGlobal`, requires the same of each
    block the drop can free, `DropFrees`). Non-vacuity with a copy
    paused mid-transfer, which the old domains reject, and a state where
    `m_rc == 1` without `StaleOnly` is not exclusive.
  - The array copy's and `lean_ensure_exclusive_array`'s domains over
    the global invariant (`LeanObjectModel/ArrayGlobal.lean`:
    `CopyArrayPreGlobal`, `ArrayEnsureExclusivePreGlobal`). The copy's
    domain is split by path: on both, the fields of the argument the
    copy reads in the bytes (`ArraySourceAt`: count, linearity mark,
    size, capacity and occupied element words, with its shape and size
    arithmetic, on the x86-64 release profile; not
    bytes 4-5, `m_cs_sz`, or `m_tag`, which an assertion-enabled build
    reads) and no ledger entry from it; the argument's exact block is
    asked where it is freed: on the exclusive path, or through the
    drop's `DropFrees` on the shared one (a source the copy leaves alive
    needs no block record); on the exclusive path
    (`m_rc == 1`) only what freeing the argument's block needs
    (`StaleOnly`, and its block of its extent, valid and sole), none of
    the recursive drop's checks on what it reaches; on the shared path
    each element not being deleted, with a count that can be read
    (`CountWordAt`) and, where the increment changes it, written
    (`IncCountApart`), and the drop's worklist domain evaluated on
    the heap after the copy's increments (`DropPreGlobalAt`): an element
    the increments keep alive is not freed by the drop, its count
    touched and checked through the source's slots only if the source
    is itself freed (an element that is the source itself is touched as
    the drop's root), and the source's own count word, which its final drop
    writes unless the count is persistent or sticky, is then apart from
    every other object. `ensure_exclusive`'s domain
    at `m_rc == 1` asks only the count's bytes, at an object address,
    and `StaleOnly`, else the copy's. Each call
    keeps the invariant as one step (adding only `skippedInc` and
    `skippedDrop` entries, which skips they record not stated) and its
    result is `GlobalExclusive`.
    The exclusive path moves the elements without a count
    (`GlobalCount.moveFresh`: each edge left in the argument a `stale`
    entry, then `GlobalCount.freeDirect`); the shared path writes the
    copy's edges before their increments, each an `incPending` entry
    ("edge written, awaiting increment", `GlobalCount.publishFresh`),
    settles them as `IncEach` writes them (`GlobalCount.commitEach`, the
    increments a frozen count does not take as `skippedInc` entries),
    and drops the argument in the drop's domain after the increments
    (`DropPreGlobalAt.freshIncEach`: the logical count does not decrease
    under `incIter`, and what the drop can free stays encoded across its
    count's rewrite). This assumes every count in `m_rc`'s range, every
    object at least a header long, and nothing of what the argument
    reaches (a `stale` edge from there may point to the copy's address:
    the domain's `DropCountWords` keeps it off what the drop can exhaust).
    From a consistent view the result represents the
    argument's `Array` when no `stale` source is reachable from it, and a
    value a thread still holds after the call at another word, whose
    graph has no `stale` source, is read as before. With an empty ledger
    `ensure_exclusive`'s domain implies the old one on the reuse path,
    and, like the copy's, on the copy path when what the drop could free before the
    increments but not after has `DropPre`'s storage conditions
    (vacuous unless the argument's count is a tracked count of one;
    `toCopyExpandArrayPre_nil_of_not_one`); on the exclusive path the
    copy's gives `OwnsRef` and the argument's block, not `DropPre`'s
    storage conditions on what the argument's drop could free besides
    the argument (its elements and below, whose counts the worklist
    could exhaust), which `CopyExpandArrayPre` asks there. Each value
    statement also has a footprint form, from a reading thread's heap
    rather than a consistent view of the whole heap (`*.valueAt_foot`,
    #74).
    Non-vacuity with a copy paused mid-transfer on both paths, with an
    element's pending acquisition that the drop's ledger condition read
    before the increments would reject, on the shared path and (with the
    element not allocator-backed) on the exclusive one, and with a shared
    copy whose element's payload is unreadable and whose block records
    are invalid and not sole, which the drop's encoding and block
    conditions read before the increments would reject, the rejection
    of an element count outside `m_rc`'s range, of an element count word
    overlapping an object the array does not reach, and of a shared
    source at count 2 with no object element whose count word overlaps
    an object it does not reach (by the copy's domain and the
    standalone drop's; `DropLayout` on main compared only reachable
    objects and admitted it), an exclusive copy from bytes without the
    source's `m_cs_sz` and `m_tag`, and the scalar-array and string
    `ensure_exclusive` at count 1 from bytes holding only the count; for
    the relaxed exclusive and shared copies a run of the modelled call
    is built, and the whole-step facts are applied to it.
  - The milestone 4 ownership lemmas over the global invariant
    (`LeanObjectModel/OwnershipGlobal.lean`, theorems only, no new
    definition): `Uniq.sole_global` (with `Uniq`, a held reference and
    `StaleOnly`, that reference is the only owning one held and each
    object's edges to the object are exactly its `stale` entries, so
    every incoming heap edge is `stale`; `NoRefsTo`
    with an empty ledger, `Uniq.sole_global_nil`) and
    `exclusive_frame_global` (a write that keeps the shape of every
    object but `p` preserves every local representation fact at another
    word, given `Uniq`, the right to mutate with the owned arguments'
    references among the threads' (`ownedRefs ≤ held`), `StaleOnly`, and
    no object in that word's footprint with a `stale` entry to `p`; `GlobalExclusive.frame`
    from the one-state `GlobalExclusive`). Like `GlobalExclusive`, both
    compare one state with the heap a write makes from it, and prove
    neither that `GlobalInv` survives the write nor that no other thread
    accesses `p` from the test to the end of the update, which is the
    ownership discipline, not derived.
    Non-vacuity on a state `RCSound` rejects (a moved field's `stale`
    slot to `p`), with a witness that the frame's `stale` hypothesis is
    needed (`tests/LeanObjectModelTests/OwnershipGlobal.lean`).
  - The runtime's RC primitives as interference, and calls among other
    threads (`LeanObjectModel/RelySteps.lean`, `RelySkips.lean`): each
    modelled primitive as a whole step in its domain over the global
    invariant (`Prim`: `lean_inc_ref_n`, the drops with their deletion,
    the frees, the copies and the `ensure_exclusive` functions;
    `EnvMark` for the markings) keeps the invariant (`Prim.envPrim`,
    `EnvMark.inv`), with exactly the ledger the runtime leaves: the
    skips each records are fixed by the transition, unique up to order
    (`DropSkips`, `FreshDropSkips`, `CopyArraySkips`, `EnsureSkips`,
    `*.perm`), so no cancelling pair, invisible to `GlobalInv` but
    changing `StaleOnly` or `DropLedgerOK`, can be added
    (`tests/LeanObjectModelTests/RelySkips.lean`). The protection of a
    call's objects is derived from an ownership discipline
    (`Discipline`: the call's and the caller's references committed on
    every object, beside the references the markings and the pending
    acquisitions' lenders park, each pending acquisition with a lender,
    no protected object being
    deleted, every multi-threaded one reached through owning edges from
    an address the caller holds, no single-threaded one reachable by
    other threads or from the deletion list (`DelAccess`: only a
    deletion's step may change or acquire what is reachable only from
    the deletion list, though what is also `Accessible` may change by
    any step; a protected object hanging only from a paused deletion
    is excluded at entry), and every `stale` entry's source being deleted
    (whatever its header) or, at any count, not `Visible`: not reached
    through owning edges from the call's or the caller's references,
    nor from a shared object (multi-threaded or persistent) off the
    deletion list (a structure, a stuck single-threaded one included,
    holding a ref at a positive count mid-`lean_st_ref_put`, or with an owning ancestor
    being deleted; a caller's reset cell, or reference to a source or
    an owning ancestor of one mid-operation, counted outside `hf`), in
    the middle of an operation on it, `staleSource`; the other threads
    pooled),
    which every own step and every other thread's step keeps
    and from which each is a `Rely` step (`OwnStep.discipline`,
    `OtherStep.discipline`), under step rules on what a step consumes,
    reaches, stores and changes (no step makes an old object visible
    that was not: no primitive shares an object, a copy's result holds
    its source's references, a marking marks no `stale` source, an
    assumed step's fresh objects are unshared or, a compacted region's,
    shared with only shared references off the deletion list, a slot write into a
    shared object stores only shared ones, and another thread's write
    into an unshared visible object, the call's thread's between whole
    markings, links only visible ones; the holders' slot operations on
    their sources change `stale` entries only of sources the other
    threads reach and the call does not see, `OtherStep.staleRule`).
    Other threads' steps are the
    primitives, a deletion's step (`EnvStep.del`, `DelStep`, the loop of
    `lean_del_core`, object.cpp:386-444, at child granularity: starting a
    deletion of an object at a count of 1 another thread holds; dropping
    the active object's next child, live or exhausted, an exhausted one
    joining the deletion list and pushed onto its run's worklist through
    its header's link, `LinkAt`; freeing the active object; popping the
    next; ending a run; the runs' worklists and the deletion list kept
    in step, `GState.DelShape`; what hangs by owning edges from the
    deletion list, `DelAccess`, apart from `Accessible`, which a
    persistent root on the list no longer gives), a marking of nothing protected (`lean_mark_mt` with its
    sticky resets, the corrections it records exact up to order,
    `EnvMark.ledger_perm`), a slot write (`IO.Ref`, thunk) to an
    object outside `Q` the caller does not retain, following each
    slot's lifecycle (`SlotWrite`), transferring per slot, and storing
    only shared objects into shared ones, its invariant derived
    (`EnvStep.write`), an allocator step (`EnvStep.alloc`, `AllocStep`:
    another thread's `mi_malloc` of a block, its storage token in
    `GState.raw`, a zero-byte reservation in `GState.resv`, writes
    inside its own raw blocks, the adoption of an object at a count of 1
    in one of them, and the free of one, the toolchain's mimalloc build
    only; its invariant derived, `AllocStep.inv` through
    `GlobalCount.adopt`, its layout, `AllocStep.laidOff`, its admission
    as an `OtherStep`, `AllocStep.otherStep`, the tokens well formed
    along a run, `GRun.tokens`, every pending block a token's, the
    call's and the caller's named by the run state (`RunState.mineTok`,
    `hfTok`), disjoint and kept by the discipline (`Discipline.tokens`),
    and changed by no other thread's step (`OtherStep.tokens`), so the
    caller's tokens' blocks stay pending tokens with their bytes along
    a run from a state of the discipline whose bytes lay out the view,
    with well-formed tokens (`GState.TokensOK`, a premise:
    `Discipline.tokens` says each is a token, not that it is pending),
    `GRun.pendingBytes`), a slot operation on a `stale` source
    (`EnvStep.slot`, `SlotAct`: on an unshared object off the deletion
    list, neither of `Q` nor retained, the give-up of an owning edge to
    the thread, its slot kept as a `stale` entry, the store over a
    slot, the copy of `lean_array_uswap`'s first store, and a reuse's
    retag and scalar stores, under the runtime's count guard for an
    in-place write (`Obj.SlotGuard`), covering `lean_ctor_release` after
    a successful reset (the compiler's only use; a direct call on a
    shared constructor is excluded),
    `lean_array_uset`, `lean_array_uswap`, `lean_st_ref_put`'s
    single-threaded path and a reset cell's reuse; its invariant
    derived, `SlotAct.globalCount`, writing only its object's storage),
    or an
    assumed
    step (`EnvStep.assumed`: non-RC writes to objects the thread holds
    exclusively, and persistent objects appearing outside the allocator,
    a compacted region's load, freeing nothing, allocating nothing,
    keeping surviving counts, the allocation records, the pending blocks
    and their bytes, the storage tokens and the ledger, trusted to keep
    the invariant).
    The call's own steps change or acquire only what it reaches
    (`CallAccessible`), derived for every primitive from the
    references it consumes (`Prim.reach`, `Prim.callAccessible`: a
    drop's freed objects and decremented children through the freed
    objects' owning edges, a free's produced references its object's
    owning edges, a copy's fresh result, the array copy's increments
    through its source's edges, owning by its domain); only an
    increment needs a premise, that the call reaches its operand
    (`OwnPrimStep`, `GRun.callPrim`; `GRun.dropCall` and
    `GRun.copySarrayCall` have no access premise). The call rules'
    physical reads (`CallState.Reads`) are `CallAccessible`, for a call
    state over the run state's own heap (`cs.view.heap = s.g.V.heap`,
    not across snapshots), under two premises
    (`CallState.Reads.callAccessible`, `RelyAccess.lean`): the
    call state's references and its declared globals are the call's
    or its caller's, or persistent (`hroots`: a global another thread
    holds at a tracked count is read and not reached); and every
    physical edge from what the call reads is owning, which `GlobalInv`
    and the call's legality do not give (a call state has no ledger; a
    legal one-`retain` run reads through an all-`stale` edge of the
    call's own object). It follows when no `stale` entry's source is
    `CallAccessible` (`CallState.Reads.callAccessible_of_staleSources`),
    as for a source being deleted and not persistent, or held
    exclusively by another thread (`CallAccessible.not_of_staleSource`),
    or not `Visible`, what the call reaches being visible
    (`CallAccessible.visible`; a persistent root of `CallAccessible` is
    off the deletion list). Under the discipline (`staleSource`: every
    source being deleted, whatever its header, or not visible) the
    bridge needs only `hroots`, with a persistent root off the deletion
    list: what the call reads is visible, so off the list and no
    source (`CallState.Reads.callAccessible_of_discipline`). The edge condition is sufficient, not exact: an
    all-`stale` edge blocks owning reach along its path, and its target
    may still be reached another way. Runs with a pending task are excluded: its null
    result is not represented under `GlobalInv`, and task completion
    and the scheduler's access to tasks are not steps. A call's run
    (`GRun`) keeps the discipline and the invariant, gives the held
    references' equation (the call's references at the end are its
    entry ones plus what its own steps produced less what they
    consumed, `s'.mine q + c q = s.mine q + p q`, with
    `mine + hf <= held`) and the relaxed frame condition (a `Rely` step
    on the caller's protected objects) (`GRun.call`; for one primitive,
    `GRun.once`, `GRun.primCall`, `GRun.dropCall`,
    `GRun.copySarrayCall`); a protected object the caller holds with an
    increment pending for an edge already written is in the discipline
    once the ledger attributes the increment to its edge (`edgeInc`,
    `Discipline.pendingEdge`: the edge's object off the deletion list,
    not reserved, not visible, its edges covering its `stale` entries and
    attributed increments; `GlobalCount.attributeEdge`, `settleEdge`,
    `commitEdge`), the accounting and frame theorems covering it; an
    in-place update of a single-threaded object (`UpdateStep`,
    `UpdateAct`: a slot's store, a single-threaded thunk's claim of its
    closure and store of its value among them, `lean_array_push`'s
    append, a retag and scalar stores, a scalar array's bytes, a
    string's bytes with its length in characters kept tied to them when
    it was (`Utf8Length`), or a whole-object rewrite by code holding it
    exclusively, `rewrite`, `CallStep.write`'s change, its bytes framed
    to its storage and its encoding kept, not every byte of its unused
    capacity; under the runtime's
    guard, `Obj.UpdateGuard`) is another thread's step
    (`EnvStep.update`) and the call's own (`OwnStepM.update`, of an
    object it holds or a ref or thunk the caller lends it, not
    `Accessible` to other threads); another thread's step is checked
    on every object it changes, its heap entry or a byte of its
    storage (`GState.Changed`, `OtherStep.access`, `OtherStep.notHeld`),
    so a byte-only update or an assumed step rewriting an unused
    capacity changes no unshared object the call or its caller holds,
    which keeps its entry and its every byte (`OtherStep.held_kept`;
    `RelyAccess.lean`'s `SlotBytes`); a run whose own
    steps protect only `Q₀` within `Q` keeps the discipline on `Q`, is a
    `Rely` step on `Q₀`, and moves each lent object of `Q` by
    `LentRun` (`GRun.callMut`; `InPlaceRun` for a run of idle-call own
    steps, `GRun.callMutIdle`, and so of the application's witness), its count floored by the caller's
    references while it is positive (`Discipline.held_le_of_pos`; an
    overflow into the stuck band has no numeric floor), an owned argument the
    call holds privately stays so related until one of the call's own
    steps ends the loan (`TRun.loan`, `LoanTrace`), which the call's
    own steps do only by giving up its last reference to it or by
    its own marking reserving it (`TRun.loanOutcome`: live to the end,
    or ended at a first own step after which the call holds none or
    the object is reserved; `TRun.loan_kept`); composed at
    the caller: a callee's traced run, mixed (`GRun.callMut`'s) or
    not, is its caller's step for step (`TRun.resume`, `TRun.nest`,
    `RunStep.resume`), so what the caller's frame lends for in-place
    updates (`0 < hf x`) is related by `InPlaceRun` across the whole
    nested call (`GRun.nestInPlace`), a loan of the caller's is
    followed along the nested trace at the caller's frame, and at the
    callee's for an object passed to it (`0 < a x`) (`TRun.nestMut`;
    the two coincide when the caller keeps none of the object's
    references, `LoanTrace.resume_iff`, and a caller that keeps one
    keeps its loan through the whole call unless the callee's own
    marking reserves the object, `TRun.nestKept`; non-vacuity: a
    caller keeping one of a box's two references while the callee
    pushes the other into an array, the callee's loan ending and the
    caller's not, `tests/LeanObjectModelTests/LoanKept.lean`); and
    through a whole `lean_apply_n` returning normally (`ApplyAux.nestLoan`, along the
    model's witness run, whose code runs match each code call's
    outcome, not the code's executed steps; non-vacuity: the applied
    exclusive closure's loan ending at an own step of the call's), and
    with the caller lending objects of its frame to the whole
    application for in-place updates (`ApplyAux.nestRunMut`: the
    application's own steps, its phases' and its codes' alike, protect
    `Q₀`, the other threads' steps and the discipline `Q`, `ApplyDom`
    and the code's `CodeLiftsAt` asked at both, each object of `Q`
    outside `Q₀` related by an `InPlaceRun` from the start to the end;
    what this admits on such an object is count changes, not body
    writes: no phase rewrites an existing body, and the code's
    `CallStep.write` needs a count of 1, while the frame's reference
    (`0 < hf x`) beside the call's puts it at 2 or more,
    `Discipline.held_le_of_pos`; the phases' runs have no marking walk,
    so they are stated at the strongest marking check and are runs at
    any, `GRun.anyM`; every state of the witness run keeps the caller's
    references less the application's arguments, `GRun.above`, so an
    unshared loan of the caller's in `Q` it keeps beyond the arguments
    stays live through the whole application, its end idle,
    `ApplyAux.nestKept` (a shared one stays live or is published by a
    shared thunk's write, `ApplyAux.nestKept_or_published`), its own marking never reserving an object of
    `Q`, `Discipline.reserved` (outside `Q` a mixed run's own marking
    may reserve an object; the witness has no marking walk, but its
    steps are not stated so, so there the loan's outcome is
    `nestRunMut`'s `LoanTrace`);
    non-vacuity: the scalar arm, and an exclusive closure's code, each
    dropping a lent single-threaded protected argument, outside
    `ApplyDom A Q Q` (for the code, the drop's domain, `LiftStepOK`, at
    `Q` fails at the callee's entry) and within `ApplyDom A Q₀ Q`, its count
    dropping by one along an `InPlaceRun`; the code's argument kept by
    a second reference of the call's, its loan live at every state of
    the same run; and a protected closure the caller holds but neither
    applies nor passes live through two rounds,
    `tests/LeanObjectModelTests/OwnApply.lean`); a
    `String` value's object is valid (`IsString.utf8Length`; runtime
    values are assumed to represent their types, an extern returning
    `String` trusted to), so
    `lean_string_append`'s and `lean_string_push`'s in-place effects
    on `String` values are updates with the runtime's exact bytes and
    lengths, their results the concatenation's and the push's objects
    (`UpdateAct.stringAppend_of_isString`, `IsString.stringAppend`,
    `IsString.stringPush`), and from a valid left operand the append
    whose result fits its capacity is an update exactly when the right
    operand is valid (`UpdateAct.stringAppend_iff`: an operand built unchecked against
    `String`'s invariant is no `String`'s,
    `IsString.not_of_not_utf8Length`;
    `LeanObjectModel/StringUpdate.lean`), and a value the caller protects is read at
    the end by a safely published reader (`GRun.valueAt`). Non-vacuity:
    another thread's drop of a constructor, freeing it and decrementing
    a shared box the call holds, between the call's entry and its own
    increment of the box, from a state of the discipline; and a state
    in which no other thread's step can consume the caller's retained
    reference; the call's own allocation, initialization and adoption
    of an object on its own token (`OwnStepM.alloc`), the token the
    call's after the allocation and spent by the adoption, the
    discipline after each, the adoption accounted with its ledger
    clause derived; the caller's token kept, with its bytes, across
    another thread's allocation, write and free, and another thread's
    free of it rejected (`tests/LeanObjectModelTests/RelySteps.lean`). The
    logical accounting on what a call writes
    (`LeanObjectModel/RelyAccounting.lean`): every primitive in its
    domain has an exact write set (the addresses whose object appears,
    disappears or changes body, `WritesExactly`) on which its logical
    change is balanced over owning edges, the physical slots less the
    `stale` entries from the write set (`CallOwnedBalanced`; the frees
    are the only primitives whose write set has `stale` entries), and
    the physical counts of its surviving objects follow that change
    (`CountsFollow`) (`Prim.accounting`, `StepAccounted`); over a call's
    run the own steps' changes accumulate along its trace (`TRun`, the
    run with its steps labelled, the call's or another thread's), on the
    run's own states and ledgers (`TRun.accounting`, `ARun`), the
    initial state and the trace together fixing the change
    (`ARun.unique`; its heaps' `CallRun`, `ARun.callRun`), balanced on
    a duplicate-free `W` end to end when the own steps write within `W`
    and the other threads' steps keep the bodies and the `stale`
    entries at `W` (`TRun.balanced`, `TRun.balanced_rely`); from the
    discipline at entry, with the other threads' steps `OtherStep`s,
    that premise is derived at each address of `W` that at the step is
    protected (`Q`) or allocated and beyond the other threads' reach
    (an object the call holds exclusively, a fresh result of the
    call's, which stays unreached until the call frees it), and asked
    only at the others (`TRun.balanced_protected`; with `W` within `Q`
    not at all, `TRun.balanced_protected_of_sub`).
    Non-vacuity: a drop freeing a constructor with a child, a shared
    array copy with a repeated element, a free with a `stale` edge to a leaf
    at a tracked count that the physical-only `CallBalanced` cannot
    account for (no ledger it balances is followed by the counts; at an
    untracked count the counts would not catch the wrong release), an interleaved run with
    another thread's step between two own steps, and two orders of two
    drops of a shared constructor, the call's under `OwnStep`, with the
    same `GRun` indices and different changes, each fixed by its initial
    state and trace; the same trace from two initial states with
    different changes; and a write set with a duplicate, on which the
    run's change is not balanced
    (`tests/LeanObjectModelTests/RelyAccounting.lean`); the call's drop
    of a constructor and its shared array copy with no access premise,
    an increment whose operand the call reaches only through an owning
    edge, a stale-only path read by the call rules and not
    `CallAccessible` in a state of the invariant outside the discipline
    (its `stale` source the call's own), through which a legal run
    (`LegalRun`, a `retain`) reads; `stale` sources the discipline
    admits, one held exclusively by another thread in the middle of
    `lean_ctor_release`, the rule kept across the call's
    `lean_inc_ref` and that thread's `lean_free_object` of the source,
    the same state as a caller's reset cell (in with `hf C = 0`, out
    with the caller's reference in `hf`), a ref at count 2 mid
    `lean_st_ref_put` with a `stale` slot to the old value the call
    holds, the same on a ref held through a constructor's field (in
    with neither visible, out with the constructor held by the call or
    shared, in with it at `LEAN_RC_STUCK_ST`), one whose owning
    ancestor is being deleted (a ref cycle broken by a deletion), the
    holder's drop of the ref's old value decrementing the constructor
    (an `OtherStep`, the discipline kept), and one being deleted, its
    header zeroed by the worklist,
    the call reading the node's dropped field and stopping there; a
    global another thread holds read and not reached,
    and the protected corollary on a run with another thread's step,
    nothing asked of it (`tests/LeanObjectModelTests/RelyAccess.lean`).
  - Safe publication from a run's own bytes
    (`LeanObjectModel/Laid.lean`, `RelyPublish.lean`): the bytes'
    layout without the heap's closure, off the deletion list and off
    what the call may not see (`RunState.Laid`, `AllocView.LaidOff`
    with those as its exceptions, trusted; the global heap may hold a
    `stale` slot to a freed object, a node queued on the deletion
    worklist has its header overwritten by `set_next`, so no reader
    encodes it, and another thread's private object may be midway
    through a multi-store update such as `lean_string_push`'s) is kept
    by every modelled step from a state of the discipline (`GRun.laid`:
    each primitive by its contract, for any exceptions, a marking by
    its domain, which has what it reads encoded, the run's layout
    supplying all but what it marks, `RunState.Laid.markTested`, a slot write by its
    byte premises, an assumed step by its trusted premise; what is
    visible after a step is fresh, visible before it or marked by
    it); given that layout, the cut-down heap of a visible footprint is
    encoded exactly when no slot of the footprint dangles
    (`LeanHeap.LaidOff.footOf_encodes_iff`), which the discipline
    gives (`Discipline.footprint_visible`, `Visible.live`); so the
    run's bytes at the end are safely published on the footprint of
    an object the call sees or reaches at the end, one the call or its
    caller holds or a field borrowed from one
    (`GRun.safelyPublished_run`, `GRun.safelyPublished_visible`,
    `GRun.safelyPublished_reach`), a protected value visible at the end is read through
    them with no publication premise (`GRun.valueAt_run`), and through
    the reading thread's reader given only the visibility premise
    (`ReaderAgrees` along the cut-down heap's stable footprint, trusted,
    `GRun.valueAt_agrees`; `safelyPublished_iff_readerAgrees`: given the
    structural part, the premise is exactly that agreement; in a laid
    heap the whole heap's stable footprint is the same,
    `GRun.readerAgrees_footOf_iff`), with tests on the drop run of
    `RelySteps.lean`, one where an object at a tagged scalar's
    address, reached through an array's scalar element, is outside the
    premise, and one with another thread's drop paused, a child queued
    on the deletion list with its header zeroed beside an unrelated
    box, laid out off the list though no reader lays out the whole
    view, `GRun.valueAt_run` reading the box on a run of no step, and
    one with another thread midway through `lean_string_push` on its
    exclusive string beside a box the call holds, laid out off what the
    call may not see though not off the deletion list alone,
    `GRun.valueAt_run` reading the box on a run of no step, a field
    borrowed from a held constructor read with no reference to it, and
    a constructor whose count bytes are not its ghost count rejected by
    a marking's domain for its root
    (`tests/LeanObjectModelTests/RelyPublish.lean`).
  - The closure and big-number contracts listed below, which run no
    code, as whole steps over the global invariant (`LeanObjectModel/ClosureGlobal.lean`,
    `BigNumGlobal.lean`, theorems only, no new definition), each with
    the ledger its contract's own steps leave exact: the ledger after
    the step is the one before with the skips those primitives record
    appended, as the transition fixes them (`IncEachSkips`,
    `DropSkips`). A closure's
    release (`ReleaseClosure.globalInv`): exclusive, its block freed and
    its references the thread's, no entry added; shared, each fixed
    argument incremented (`GlobalInv.incEach_skips`: acquired as
    `incPending` entries, `GlobalCount.acquireEach`, then committed) and
    the closure dropped (`GlobalInv.decRef_skips`). `fix_args`
    (`FixArgs.globalInv`): the fresh closure holds the new arguments,
    moved from the thread, and the fixed ones as pending edges
    (`GlobalCount.fillFresh`), which the release then settles
    (`ReleaseClosure.globalInv_pending`). `OverCall`'s arms
    (`OverCall.globalInv_release`, `_retire`, `_shared`) and
    `OverReturn`'s (`OverReturn.globalInv_release`, `_retired`,
    `_shared`), the borrowed
    `lean_thunk_get` and `lean_task_get` (`ThunkGet.globalInv`,
    `TaskGet.globalInv`, `ThunkGetAny.globalInv_forced`), and every
    big-number operation in `BigNum*.lean` with a contract, through its
    result (`BigResult.globalInv`: a fresh big number an allocation with
    no entry, a result shared with an argument that argument's
    `lean_inc` with its skips; the
    comparisons and reads change nothing; `NatToInt`, `BigIntToNat`,
    `IntToNat` and `DecodeDecimalLit` (`lean_decode_decimal_lit`)
    consume their argument, dropping it with `DropSkips`'s entries where
    they drop it). The domains are
    over `GlobalInv` directly: what the step gives up is among the
    references the threads hold (`held` counts all threads' together;
    that it is the caller's own is for the interference rules), an
    exclusive closure has only `stale` entries and none from it, a
    shared one's fixed arguments are allocated, not being deleted, at
    counts in `m_rc`'s range and its drop `DropLedgerOK` on the heap
    after the increments, a drop's `DropLedgerOK` is asked only where it
    drops, and every object is at least a header long (true of every
    well-formed object, `Obj.extent_ge`) where a fresh block is
    allocated. A big-number call's ledger is at the call's granularity
    (`LeanObjectModel/BigTemp.lean`, trusted definitions): the
    temporary references its primitives take to an argument, which at a
    frozen tracked count record a `skippedInc` and a `skippedDrop` each
    (`tempSkips`, as the RC steps record them: `incSkipped_frozen`,
    `DropSkips.frozen`), are erased at the boundary, each open
    `skippedInc` with its private reference and each completed pair
    together; a shared result's `lean_inc` and its skips, and every
    other entry, stay. The erasure is a projection sound at every state
    of the call's window under the interference assumption for
    big-number calls (`BigTempQuiet`: the argument stays frozen through
    the temporaries' checks, the temporaries stay private and their
    checks skipped; stated in docs/TRUST.md; its first clause does not
    follow in `RelySteps.lean`'s whole-primitive model since OPSPLIT 1,
    which keeps a frozen protected argument only in the never-freed
    band, `GRun.frozen`, a release checked before the freeze committing
    after it, `BigTempRelease.runF`; it is assumed in both): `GlobalInv`
    holds with the temporaries exactly when it holds without them, and
    so do `Headroom`, every `DropLedgerOK`, `StaleOnly` of every other
    object, the discipline's partition of the references and its
    `skipped` clause, and `Accessible` (`BigTempQuiet.project`, the
    temporaries the call holds erased from its own references too; one
    it has stored in an object of its own, `lean_nat_big_div`'s private
    pair, stays as that object's owning edge with its `skippedInc`,
    `tempSkips_split`). The
    regression (`tests/LeanObjectModelTests/BigTemp.lean`): from a state
    within the headroom bound, another thread's legal commit moves the
    argument from `LEAN_RC_STICKY` to `LEAN_RC_STICKY + 1` mid-call,
    where a temporary pair no longer leaves the count as it was, and the
    assumption rejects the window; a stored temporary is accepted and
    kept. Non-vacuity on the closure tests' runs
    (`fix_args` of an exclusive closure, `apply_oversat`'s retire), a
    run of a shared release (whose tracked fixed argument skips nothing,
    for any run), and
    `lean_big_int_to_nat` returning its argument
    (`tests/LeanObjectModelTests/ClosureGlobal.lean`). At any count, a
    live shared one included (`LeanObjectModel/BigTempLive.lean`,
    trusted definitions): each temporary step is recorded with the count
    it found (in `TempRun`'s whole-primitive model; over the split steps
    `TempRunS` logs a retain by its effect and its adapter's count is
    representative, OPSPLIT 3 part 3) and the entries the RC primitives
    record there
    (`tempEntry`: a live count none, the sticky-drop band a drop's
    `skippedDrop`, the frozen band one skip each; each step exactly
    accounted, `tempEntry_accounts`). Other threads' increments can carry
    a live count into the sticky-drop band between a temporary's
    increment, which writes, and its drop, which skips: the count keeps
    the increment (`lean.h`'s sticky counts leak), and the drop's
    `skippedDrop` accounts for it. The window assumption at any count
    (`BigTempLive`: the frozen clause dropped, the ledger the other
    entries followed by the logged steps' `tempLogSkips`) is implied by
    `BigTempQuiet` (`BigTempQuiet.toLive`, with a skip-equivalent log,
    not the counts the checks read) and derived from a labelled run of
    the whole-primitive model (`TempRun`, trusted: the call's temporary
    steps labelled among its own and other threads' steps, each tied to
    its count move; a multi-threaded or persistent protected argument,
    since an `OwnStep` writes no protected single-threaded object;
    indexed by the call's holders, the objects of its own in which it
    has stored temporaries, and the temporaries it holds directly: a
    temporary stored in a new object of the call's (`TempRun.store`,
    `AllocStep.adopt`'s effect), taken back (`TempRun.retire`), or
    dropped with the holder (`TempRun.dropStored`, one `Prim.decRef`
    deleting it, its drops of the argument logged at the successive
    counts, `decLog`); `TempRun.bigTempLive`, from the discipline, the
    argument protected, the log a `TempWord`, each state's stored
    temporaries in its holders, which stay the call's exclusively:
    `Holder`, `OwnStep.keepHolder`, `OtherStep.keepHolder`,
    `OwnStep.newHolder`, `TempRun.inv`). Every state projects (`RunState.tempLiveProject`,
    `BigTempLive.project`): completed pairs of skips erased, held
    temporaries erased against the remaining `skippedInc` entries (an
    algebraic cancellation; a held temporary whose increment wrote has
    none, and stays a reference the call holds and the count includes
    until its drop), the residue kept; `GlobalInv`, the
    partition, `StaleOnly` of other objects and `Accessible` unaffected,
    and `Headroom`, every `DropLedgerOK` and the `skipped` clause carried
    from the state to its projection, and back at a frozen count (so
    `BigTempQuiet.project`'s conclusions are recovered) or where no
    erased `skippedInc` is the last and no drop exhausts the argument. At
    the call's boundary the residue is the skips' signed surplus
    (`BigTempLive.boundary`, `TempRun.boundary`, stated for any prefix,
    nothing held erased): the `skippedDrop` entries beyond the
    `skippedInc` ones, the leaked increments, or the reverse. Its sign
    is the counts' history's (`LeanObjectModel/BigTempSign.lean`): under
    `SkipsOrdered` (trusted: each increment records at most one skip,
    and every drop after a skipped increment skips), at a closed log the
    skipped increments are at most the skipped drops
    (`tempLogSkips_sign`), so the residue is `d - i` `skippedDrop`s
    (`BigTempLive.boundary_sign`). The premise is needed: a frozen
    argument marked persistent between a skipped increment and its drop
    breaks it and leaves `d < i`, and a state does not record the
    history. A labelled run supplies it for a protected argument
    (`TempRun.history`, `SkipsOrdered.of_frozen`,
    `TempRun.boundary_sign`, no premise on the history): a protected
    frozen count stays in the never-freed band (frozen, or raised into
    the sticky-drop band by a release checked before the freeze, OPSPLIT
    1), where a drop skips, no step marking a protected object
    (`EnvStep.mark`, a split marking's `EnvStep.walk`), a holder's drop at a frozen count leaving it, and a
    skipping increment finds a frozen count. Where the
    argument's count is a raw one (`rawCount`, the multi-threaded bands
    above `LEAN_RC_STUCK_ST` included) the invariant needs it, and at a
    persistent or stuck count, which the invariant does not balance, it
    does not. The contracts' own
    runs extend labelled runs (`LeanObjectModel/BigTempRuns.lean`:
    `TempRun.ofGRun`, `SharedBig.tempRun`, `BigResult.tempRun`), so a
    number result with temporaries and other threads' steps around it
    ends with the ledger `L₀ ++ T`, `L₀` holding the contract's entries,
    and the invariant exactly when with the residue in `T`'s place
    (`BigResult.tempBoundary`, a ledger statement at any later state of
    the run; the contract's segment uninterrupted, other threads' steps
    inside it not covered). The holders are carried through the
    contract's segment (`TempRun.ofGRun`: the contract's run consumes
    nothing, and its own steps protect the holders, so none updates one
    in place, `OwnStepM.update` being outside its `Q`; so each of its
    steps leaves every holder it produces no reference to as it is,
    `OwnStep.heap_keep`; the result is no holder),
    so a temporary stored before the contract stays stored through it
    (`lean_nat_big_div`'s and `lean_nat_big_mod`'s private pair can hold
    the dividend, as its remainder below the divisor, while the result
    is retained before the pair's drop); no contract's own run stores a temporary (each consumes
    no reference). That the runtime's run is a labelled run is
    trusted and limited to executions representable as whole primitives
    (two increments both checked at `LEAN_RC_STICKY + 1` before either
    commits both write, which no whole-primitive order gives). Tests
    (`tests/LeanObjectModelTests/BigTemp.lean`): a live argument carried
    to `LEAN_RC_STICKY_DROP` between the increment and the drop, admitted
    by `BigTempLive`, rejected by `BigTempQuiet`, its residue one
    `skippedDrop` without which the invariant fails, and a snapshot after
    a thaw back to a live count (another thread's drop checked above the
    band) that still balances with it; the frozen-band regression's pair
    the same leak; a labelled run of the call's increment of a live box
    among another thread's paused deletion, from which `BigTempLive` is
    derived; and a labelled run whose increment carries a live count
    (`LEAN_RC_STICKY_DROP + 1`) into the sticky-drop band and whose drop
    then skips (`TempRun.dec` at an unchanged count), its boundary
    residue one `skippedDrop` the invariant needs; and one of two pairs
    from `LEAN_RC_STICKY + 1`, a leak and then a pair skipped both ways,
    whose three entries the boundary reduces to one `skippedDrop`; and a
    labelled run that stores the call's temporary of a live box in a new
    constructor of its own (`TempRun.store`), then another thread's
    drop of the box, then the call's drop of the constructor
    (`TempRun.dropStored`), its window with the holder list `[P]`
    derived (`TempRun.bigTempLive`) and its boundary's residue empty
    (`TempRun.boundary_sign`); and one whose stored temporary's drop,
    the deletion's decrement of the box at `LEAN_RC_STICKY_DROP`, skips,
    its residue one `skippedDrop` the invariant needs; and one whose
    holder also holds an object of the call's with its own edge to the
    box, the holder's deletion freeing both and moving the box's count
    by two, one logged (`dropStored`'s descendant drops, `m = 1`). The calls that run
    a closure's code (`lean_apply_*`, thunk forcing) as whole steps
    compose these with the code's run (`ApplyGlobal.lean`, below).
  - The closure and big-number contracts as runs of the call's own
    steps (`LeanObjectModel/OwnRuns.lean`, theorems only): each contract
    is realized by a `GRun` of `OwnStep`s from its start view and bytes
    to its end ones, the call's references updated by what it consumes
    and produces, from a state of the ownership discipline (laid out,
    with well-formed tokens). Each primitive's domain is derived at the
    state it runs in (but where a run is stated without them: the
    shared-number branch of `BigResult.ownRun`, below, derived by
    `BigResult.ownRun_of_discipline`, and `OverReturn.ownRun`'s shared
    drop, which takes `DropPreGlobal`, derived by `OverCall.nestRun` at
    the code's end), from the
    discipline and the layout there
    (`Discipline.dropPreGlobal`, `Discipline.freeObjectPreGlobal`,
    `Discipline.incDomain`: what the call reaches is visible and off the
    deletion list, so encoded, so not an external object, every count it
    touches readable and apart, `AllocView.LaidOff.countWordAt`; and for
    a drop, what it can exhaust, on the heap after increments too, is
    visible, `Discipline.visible_of_exhausts`, so no `stale` entry is
    from it), the releases' after the increments (at the state the
    increments' run reaches) and with a fresh block pending
    (`fix_args`); what neither says is asked at the contract's start:
    for a drop, that what it can free is allocator-backed, packable unless it is the root
    and not a task, and that it touches no protected single-threaded
    object (what it does not touch it leaves as it was,
    `DecRef.heap_eq_of_not_touches`); for an exclusive free, `StaleOnly`
    and allocator backing; for the releases' and `OverCall`'s
    increments, that they are of no protected single-threaded object
    (that no ledger entry about what a drop can exhaust is one without
    a source, a pending increment, a skip or a correction, is the
    discipline's, `Discipline.src_of_exhausts`, so asked of none of the
    discipline-based contracts since DROPDOM; the lower-level premises
    stated over the global invariant still carry it, `DropPreGlobal`
    through `DropLedgerOK`, as `OverReturn.ownRun` asks, the
    discipline-based callers deriving it, `Discipline.dropPreGlobal`). Where the contract fixes what a drop can exhaust these are asked of
    that alone: a shared closure's drop after its fixed arguments'
    increments exhausts only the closure
    (`DropExhausts.eq_of_incEach_refs`: each fixed argument's tracked
    count is its old, positive, one plus the closure's edges to it), so
    the release asks only, if it can exhaust the closure, that it is
    allocator-backed, and that it is not a protected single-threaded
    object; a string's drop exhausts only the string
    (`DropExhausts.eq_of_refs_nil`), so `DecodeDecimalLit` asks only
    that the string is allocator-backed and not a protected
    single-threaded object (its ledger premise `hL` dropped in D2e). The shared-number
    branch's increment (`BigResult.ownRun`'s `hsh`, stated over the
    global invariant, the form `BigTempRuns.lean` uses) has its domain
    derived from the discipline and the layout
    (`BigResult.ownRun_of_discipline`, `Discipline.incDomain_root`: an
    object the call holds is visible, off the deletion list, its count
    word readable and apart) when the call holds the shared result
    (asked only when the result is shared, `SharedBig`: the contract
    does not say the call holds its arguments), but for its not being a
    protected single-threaded object. A fresh object (`NewObj`, `NewBig`,
    `StringResult`: `OwnStep.freshRun`) is scratch storage
    (`Prim.scratch`), `AllocStep.alloc` on a new token of the call's,
    `init` and `adopt`; `IncEach` is one `lean_inc_ref` per element
    (`OwnStep.incEachRun`); `SharedBig`, `BigResult`, `ReleaseClosure`
    (exclusive: `Prim.freeObject`; shared: the increments, then
    `Prim.decRef` with its deletion), `OverCall` (the release; or
    `AllocStep.retire`, one atomic step, `OwnStep.retireRun`; or the
    increments), `OverReturn` (the retired block's free on the call's
    token, `AllocStep.free`; or the drop, `OwnStep.decRefRun`) and
    `DecodeDecimalLit` (scratch, the drop, the number, the `some` cell).
    `fix_args` (`FixArgs.ownRun`) runs in the runtime's order
    (apply.cpp:13-37): the closure's block allocated, its header and
    fixed arguments written, `f` released while the block is pending,
    the new arguments written, then the block adopted (a shared `f`'s
    copies, interleaved with their increments in the runtime, are
    grouped before them: writes to the call's own pending block); the
    contract's release, stated with the closure added, is the same
    release with the block pending and the new arguments' slots unwritten
    (`ReleaseClosure.toPending`, `ReleaseClosure.reframe`: the
    deletion frees the same objects, `Deletion.of_set`, `delLoop_set`,
    since no `stale` entry is from `f` or from what the drop can
    exhaust, so neither refers to the fresh address, `Unreferenced`).
    The retirement's "no entry from it" is derived from the discipline
    (`Discipline.noSrc_of_mine`: no `stale` entry is from an object the
    call holds), not assumed. A grant's packability and size
    bound (`AllocStep.alloc`'s, which `FreshBlock` does not say) are
    premises about the blocks a run allocates (`Packable r`, an extent
    within `mallocMax`; a profile no wider than `2 ^ 48` gives the first,
    `RuntimeEnv.packable_of_le`), each named by the contract's end view
    (`V'.heap r = some o`), so asked only on the branches that allocate:
    none for a boxed or shared number result (`BigResult.ownRun`) or for
    no literal (`DecodeDecimalLit.ownRun`, whose literal's cell and
    number are its result `r` and the field `w` of `r` in the end view);
    the extent bound is derived where the encoding bounds the size (the
    literal's cell; `fix_args`'s closure, its arity below `2 ^ 16`, so
    `FixArgs.ownRun` asks only `Packable r`). The retired block is an
    ordinary raw token of the call's: the model admits the call's
    writing or adopting it before its free, which `apply_oversat` does
    not do (an over-approximation of the call's steps; `FreeRetired`
    still needs its bytes as retired). The big-number runs decompose
    the call-level contracts in the contracts' own order and storage
    abstraction (a temporary block is scratch storage, `ScratchOnly`; a
    result's blocks are fresh where the contract allocates them:
    `DecodeDecimalLit` drops the string first, though the runtime may
    reuse the scan's cell; a temporary reference is not a step of
    theirs). That erasing the temporaries is sound is a separate,
    narrower result: for an argument frozen through the call, under the
    trusted `BigTempQuiet` (`BigTempQuiet.project`), which concerns the
    finer model's window of states, not the runs' states, so is not a
    premise of theirs. At a live shared count the erasure holds up to
    the temporaries' residue (`BigTempLive.lean`, above), and the runs
    extend labelled runs with the temporaries and other threads' steps
    around them (`BigTempRuns.lean`). A release (`ReleaseClosure.ownRun`) is from a laid-out
    state, so the closure is encoded (`ObjAt`) and the captures it
    increments and drops are the words the runtime loads.
    Non-vacuity: a retirement and a freeing drop by the call, and the
    drop's domain derived from the discipline and the layout
    (`tests/LeanObjectModelTests/OwnRuns.lean`).
  - A callee's run nested in its caller's (`LeanObjectModel/OwnNest.lean`,
    trusted relabelling definitions, theorems otherwise): a callee called
    from the caller's run state `σ` with the references `a` starts at
    `σ.callee a` (the same global state, the callee holding `a` and no
    token, the caller's tokens among its frame's) and runs with the frame
    `σ.calleeHf hf a` (the caller's frame and what the caller keeps over
    the call); a callee state `t` is the caller's `σ.resume a t` (the
    kept references and tokens added back, the caller's own frame tokens
    restored). Every callee step, its own and the other threads', is a
    caller step, the callee protecting at least the caller's objects
    (`OwnStepM.resume`, `OtherStep.resume`, `GRun.resume`: the sums the
    rules read are the same, the caller's frame retains less, and the
    callee's discipline keeps the caller's tokens tokens and not the
    callee's, so the allocator steps keep them); so a callee's whole
    run is a caller run (`GRun.nest`), from any caller state of the
    discipline (`Discipline.callee`: the callee's discipline asks
    commitment of its frame, which holds what the caller keeps, and the
    caller's asks it of every object, `Discipline.committed`). The applications through a closure as one
    caller run, phases composed for any argument split and arm (the
    tests take them at `ApplyAux`'s dispatch, `applyCase`): the
    saturated arm (`ReleaseClosure.nestRun`: the release's run, then
    the code's, nested) and the over-application (`OverCall.nestRun`,
    both `lean_apply_m`'s release first and `apply_oversat`'s
    retirement or increments: `OverCall`'s run, the code's nested, then
    `OverReturn`'s from the resumed state, whose layout, tokens,
    retired-block token, the caller's reference to a shared `f` and
    drop domain are derived along the run but for two conditions at
    the code's end (`hret`), which no run from the contract's start
    keeps as stated (`OverCall.composeRun` derives their parts decided
    at entry, leaving `ResumeDropOK`, below; that no ledger entry about
    what the drop can exhaust is without a source is not asked, the
    resumed state's discipline giving it, `Discipline.src_of_exhausts`,
    DROPDOM): (1) what it can free is allocator-backed, packable unless it is `f`,
    and not a task: neither the layout (`RunState.Laid`: blocks valid
    and sole, not every object backed by one) nor the discipline records
    allocator backing, and the set it ranges over grows as other threads
    release their references to `f` and what it reaches (that
    `f` is still a closure, so not a task, is derived: the caller keeps
    its reference over the call, so the callee's frame holds it, and a
    run keeps an object its frame holds there, its body unchanged when
    no in-place update can touch it, as none touches a closure's
    (`Obj.UpdateGuard`), `GRun.frameBody`, from `OtherStep.frame`);
    (2) it touches no single-threaded protected object: what it touches
    at the end is `f` and the references of what it can exhaust then,
    surviving children included; for `f` and its fixed arguments this
    is decided at entry and derived (`OverCall.composeRun`: a count at
    most 0 stays so under `Rely`, which `GRun.call` gives on `Q`,
    `Rely.pos_back`; the entry premise `Q f → hdr.rc ≤ 0`, equivalent
    to the old one at the end under `RelyCount`), for the rest by what
    the drop can exhaust at the end (`ResumeDropOK`, on the objects
    beyond `f` it can exhaust). The rest of an over-application is
    composed (`LeanObjectModel/OwnApply.lean`, `ApplyAux.nestRun`, below),
    the code's run tied to its contract by a hypothesis. Both compositions give
    the code's entry state in the callee's discipline and laid out, so a
    code run can be built from there. The nested callee's frame makes
    every reference the caller keeps `CallAccessible` to it, so a callee
    `GRun` may acquire what the caller holds and did not pass, which
    `CallState.Reads` would not let compiled code read (an object
    reachable from no reference the callee holds and no declared
    global): for reads, a `GRun` is an over-approximation of the code's
    run, and one standing for a `CodeSpec`'s needs its own access
    evidence. It is not one for interference: the larger frame retains
    more, so it also admits fewer other threads' steps (a write by
    another thread to an unprotected shared object the caller keeps but
    its frame does not retain is an `EnvStep.write` of the caller's run,
    not of the callee's), and `GRun.nest` lifts callee runs only, not
    every caller run over the call. Non-vacuity: a callee's
    drop nested in the call's run (`tests/LeanObjectModelTests/OwnRuns.lean`);
    and, every premise discharged on one concrete closure heap with two
    protected objects the call keeps over each call, a multi-threaded one
    its caller's frame retains and a single-threaded one the call alone
    holds, `apply_oversat` of an
    exclusive closure (retired, the identity's run nested, the retired
    block freed; the block's token and the kept reference the callee's
    frame's, not the callee's, and the caller's again after `resume`),
    `apply_oversat` of a shared closure, single-threaded, its other
    reference the caller's frame's (its fixed argument incremented; the
    code's run nested, from the entry's discipline and layout: it drops
    the fixed argument's reference it is passed, its domain derived, and
    holds nothing at its end, an ownership trace consistent with a
    scalar return, no returned word or `spec.Post` checked; the closure dropped
    from 2 to 1 on the bytes; `hret` met, the drop exhausting nothing
    and touching neither protected object), and `lean_apply_1` of the
    exclusive closure (`ReleaseClosure.nestRun`: freed, the code's run
    nested) (`tests/LeanObjectModelTests/OwnNest.lean`).
  - `lean_apply_n` as one caller run (`LeanObjectModel/OwnApply.lean`,
    trusted hypothesis definitions, theorems otherwise):
    `ApplyAux.nestRun`, by `ApplyAux`'s recursion, from a laid-out state
    of the discipline with well-formed tokens holding `f` and the
    arguments, a successful application is a caller run to its view and
    bytes, the caller holding what it held less `f` and the arguments
    plus the result: the scalar arm's drops (`DecEach.ownRun`, each
    drop's domain derived but for `DropDom`), `fix_args`
    (`FixArgs.ownRun`), the saturated call (`ReleaseClosure.nestRun`,
    then the code's run) and the over-application
    (`OverCall.composeRun`, the code's run, `OverReturn`, then the
    application of the result to the rest, recursively), under
    `ApplyDom`, recursive as `ApplyAux` is: each phase's domain beyond
    the discipline and the layout at the state the composition has it
    run in, and no other. The code's entry is the state the release or
    `OverCall`'s own steps build (`ReleaseEntry`, `OverEntry`, named by
    `ReleaseClosure.nestRun` and `OverCall.nestRun`: the entry's counts,
    marks and tokens explicit, the ledger the entry's followed by
    exactly the phase's skips, `ReleaseSkips`, `OverSkips`); what runs after the
    code's return is asked at the state `OverReturn`'s own step leaves
    (`OverExit`, its ledger and tokens explicit) from the end of the
    code's run, carried in `ILiftsAt`'s `P`.
    The code's run is a theorem (`ILiftsAt.codeRunsAt`, giving
    `CodeRunsAt`: from that one entry each successful execution of the
    code among other threads, `spec.ExecI`, among which each sequential
    one is as itself, `CodeSpec.LegalI`, along the other threads' steps
    it takes, `IEnvSteps`, none for a sequential one, has a lifted run,
    `ILiftTrace`, and every lifted run of it ends at its outcome's view
    and bytes, holding the reference to its
    result and no storage token, at which `P` holds), from the code's
    contract among other threads, which `ApplyDom` asks at that entry
    (`ILiftsAt`): the code's legality among other threads
    (`CodeSpec.LegalI`), and, for each successful execution among other
    threads, what the lift asks of its events (`ILifts`, below) with `P`
    at the end. A code no other thread interferes with (`CodeSpec.SeqI`,
    the default `ExecI`) meets it from its sequential contract
    (`CodeLiftsAt.iLiftsAt`, `CodeLiftsAt`): the code's legality
    (`CodeSpec.Legal`), for each successful execution with an operation
    the lift's entry conditions (`LiftEntry`), and `P` at each lifted
    return state (`LegalRun.iLifts_entry`). The lift (`CallLift.lean`): a call state `s`
    with skips `K` since the entry `κ` is the run state `κ.lift K s`
    (`RunState.lift`: `s`'s view and bytes, the other threads'
    references `κ`'s less the call's at entry, plus the call's, the
    ledger `κ`'s and `K`, the call's raw and reserved blocks as its
    tokens), and each `CallStep` in its domain (`LiftStepOK`) is a run
    of own steps between lifted states recording the skips
    `CallStepSkips` admits (`CallStep.liftOwn`; a retain as
    `Prim.incRefN`, a drop as `Prim.decRef`, a free as
    `Prim.freeObject`, a write as an `OwnStepM.update` rewriting the whole
    object, `UpdateAct.rewrite`, and the storage operations as
    `AllocStep`s, `AllocStep.reserve` now at any object address, packable
    or not, as `CallStep.reserve`'s), so a legal run is one
    (`LegalRun.liftOwn`, `LegalRun.liftOwn_entry`). `LiftStepOK` asks
    what neither the discipline, the layout nor the operation rules
    give, and every clause of it follows, at every state of the run
    (`LiftStepOK.of_entry`), from conditions on the entry alone that the
    run keeps (`LiftEntry`): the ledger premise (`CallReads` at the
    threads' references outside the call, `Discipline.callReads`), the
    storage of what the call reads (`DropStorage`), the declared globals
    held by the caller or persistent, no object of `Q` read but a
    persistent one, and the counts in range; what a later state reads
    its entry read or is fresh (`StepBack`), no operation changes a
    persistent object (`CallStep.keep_persistent`), and the objects of
    `Q` are present (`Discipline.present`). LiftStepOK asks nothing of
    the storage operations that change `pending`: each lifted `.own`
    event is one CallStep (ILiftsAtP → LegalI → ICallPost → IRun.own;
    IRun.legalRun_own), and publish's slot was empty
    (CallStep.liftPublishOp). A storage step that keeps the view and
    held counts and changes bytes — a raw-block initialization
    (CallStep.init) that writes, or, on bare call states only, a freeRaw
    of a block not in `pending` (a lifted freeRaw's block is pending,
    CallStep.liftFreeRawOp, so it changes `pending`) — is matched by the
    write clause with o' = o, which asks ¬Q ∧ StaleOnly of each count-1
    object the call holds: conservative, and the gap LIFT-HP-RELAX
    closes. The gap is unreachable where LiftStepOK comes from the entry
    conditions: every merged theorem that derives it does so through
    LiftStepOK.of_entry, whose hP (CallLift:1621) makes every object of
    the protected set the call reads persistent (`Q₀` in the interleaved
    lift, CallLiftI:1944); a lift from an `ILiftsP` met directly
    (`ILiftsP.run`) still asks LiftStepOK at each operation, where the
    clause can refuse an init that writes. The clause fix and its direct
    LiftStepOK test are LIFT-HP-RELAX. The entry conditions are
    sufficient, not exact (a run never touching an object of `Q` it can
    read fails `protect`, as Codex's round 2 has it; such runs still
    lift step by step through `CallStep.liftOwn`). Each entry condition
    fails at a fixture's entry in
    `tests/LeanObjectModelTests/CallLift.lean`, which also lifts a drop
    from an entry meeting them all; at each but `ranges` (a check of the
    field alone) a legal operation there is outside the domain. The
    domain's clauses exercised so by legal operations: a retain's declared
    globals held by the call or its caller or persistent; a drop's (its
    ledger half the discipline's since DROPDOM, a pending acquisition
    without a lender outside the discipline) what it frees
    allocator-backed and, but the root, packable (a child at `2^48` on
    `aarch64_va52`), and no single-threaded object of `Q` touched; a
    free's object not of `Q`, with only `stale` entries about it (a
    pending acquisition by another thread makes count 1 not exclusive;
    for it and for `Q`, no run of own steps reaches the lifted next
    state at all; the write's same two clauses and the retain's `Q`
    clause have no fixture of their own), and a free's allocator-backed
    (before KEEPS also a write's lost references on no owning path to a
    shared object of `Q`, implying `UpdateKeepQ`, which excluded a legal
    rewrite, `write_keepQ_fails`; since KEEPS the write's retention,
    `UpdateKeeps`, is derived from its object's exclusivity,
    `CallStep.liftWriteOp`, and the rewrite lifts, `write_lifts`). A valid UTF-8 string stays so under `CallStep.write`
    (`Utf8Length`, now a premise of the trusted rule: compiled code
    changes a string's bytes only through the runtime's string
    operations, each leaving a valid string given valid operands; tested in
    `CallLift.lean`), which `UpdateAct.rewrite` keeps as the `string` arm
    does. An update may change bytes no encoding pins (an array's or a
    string's unused capacity), as #105's note has it for assumed
    steps. The sequential lift is the code's own steps alone, so a
    contract that names another thread's step inside the code (the
    tested `relSpec`) is no legal run (`rel_not_legal`); it is a
    contract among other threads (A3c-2, `CallLiftI.lean`). A code's
    execution among other threads is observed as events
    (`CallEvent`, `ICallObs`, `CodeSpec.ExecI`): its operations, and the
    other threads' changes between two of them as a new view and bytes,
    the call's references and tokens kept (`CallState.withView`); the
    events a run of the operation rules among such changes (`IRun`,
    `ICallPost`, `CodeSpec.LegalI`, which bounds the observation's own
    allocation attempts by `spec.bound` as `Legal` does: the other
    threads' events change no token of the call's, so the attempts and
    its marks' growth requests, `ICallObs.demand`, are the call's own,
    and no separate concurrent
    demand bound is needed). `ILifts` asks, recursively on the events
    from the actual run state the call state lifts to (`RunState.At`),
    each operation in its domain there (`LiftStepOK` at `Q₀`, the call's
    own marking idle there), continuing at the lift to the next state
    for each record of skips the operation may leave, and after each
    other threads' event the rest after every step of theirs
    (`OtherStep` at `Q`) leaving its view and bytes, the actual one
    among them (an event no step of theirs leaves from that state asks
    nothing), each continuation asked only of a state of the discipline,
    laid out, with well-formed tokens; every lifted run (`ILiftTrace`:
    each operation's run of the call's own steps alone, after A3d-2,
    which closed #139's gap of other threads' steps inside an
    operation's run, not named by the observation, so that
    every other threads' step of a lifted run is one an observed
    `.env` event names: the lifted runs respect the observation's event
    boundaries, though an event fixes only the view and bytes it
    leaves, and an operation only its lifted next state, not which
    steps reach them; `ILiftTrace.grun_own`)
    ends where `Fin` holds (`ILifts.fin`), and along the steps
    `IEnvSteps` names (none for a sequential execution,
    `IEnvSteps.own`) one exists, `ILifts.run` giving the run of own and other steps
    (`CallStep.liftOwnIn`, the lift with the global token lists given,
    `RunState.liftIn`, `tokNext`, as an other thread's allocation in
    front of the call's raw block leaves them; `OtherStep.tok_mem`).
    The generic lift (A3d-2b, `IRun.iLifts`) derives `ILifts` for any
    run among other threads' changes, for `Q₀ ⊆ Q`, from a state of
    the discipline, laid out, with well-formed tokens, at the call's
    first state (`RunState.At`), the lift's conditions there when it
    starts with an operation (`LiftAt`,
    `LiftEntry`'s at any state at the call's; and, when the run has an
    operation, the call's marking idle and its raw blocks packable)
    and what `IRestarts` asks after each other threads' change and at
    the end (`LiftAt` only where an operation of the call's follows:
    after the last change, another thread's release may leave an
    object the call reads unkept, which no operation then needs):
    each operation's domain derived (`LiftStepOK.of_entry`) from the
    conditions carried along the call's operations, and after
    an other threads' change restarted at the state their step leaves,
    with no skip, the ledger rebased there (`CallGlobal.of_at`, its
    global invariant from the discipline, the layout and the tokens;
    `Discipline.callReads_of_at`, the ledger premise from the
    discipline there, given only its globals' roots, now rooted by the
    call's references too; the interim premises it took from
    `Discipline.callReads_at` were dropped with them in D2e).
    Non-vacuity (`tests/LeanObjectModelTests/CallLiftI.lean`): the call
    allocating a block, another thread allocating one in front of it,
    the call freeing its own (also from the generic lift, the free
    after the other thread's allocation, which changed the global raw
    list, its domain derived at the restart, `restarts`,
    `liftAt_none`; and a run of another thread's allocation alone,
    every address a global of the call's, lifted by the generic lift
    with `LiftAt` false at both its ends, `EnvOnly`); `relSpecI`, sequentially a no-op and
    among other threads also the release observed as the other threads'
    event, legal among other threads, its contract among other threads
    met at every entry `apply_oversat` builds from the fixture state
    (`relLifts`, `OtherStep.releaseLive`), every arm of the
    over-application's `ApplyDom` discharged with its actual
    continuation (`rDom`: `ResumeDropOK` and the rest's domain at both
    executions' lifted ends), the release's run reaching `rC` at `-2`,
    and the contract met too at the `rRetainRelease` entry of the same
    view and bytes, where no other thread can release (`r_no_release`);
    and an other threads' event changing an object the call holds
    single-threaded no step of theirs (`OtherStep.notHeld`). `ApplyAux` still
    selects a code's outcomes through `Post`, its sequential ones: the
    interleaved application relation, selecting through `PostI`, is
    A3d's. `LegalI` lists each sequential execution as itself among
    other threads (`obs.toI`, the same trace, after Codex's round 1).
    After round 2, `ILifts` asks the rest after every other threads'
    step leaving an event's view and bytes rather than after one it
    names, so `ExecI` needs no entry index: which listed executions can
    happen from an entry is the rely's, and `ILiftsAt`'s `P` is checked
    at the actual end. After round 3, `CodeRunsAt` gives, for each
    execution among other threads, a lifted run along the other
    threads' steps it takes (`IEnvSteps`, `ILiftTrace`) and the
    outcome and `P` at the end of every lifted run (`ILifts.fin`), so
    an interleaved application (A3d), stated over pairs of an execution
    and a lifted run of it, reads the end of the run it took without
    restating it. It covers the interleavings a lifted run represents:
    every other threads' step during the code observed as an event
    (one leaving the view and bytes as they were included) that `ExecI`
    lists, each a step of theirs at the callee's frame, except those
    falling inside a `mark` event's walk (SC-1, below), which that event
    covers, each of the code's other operations atomic; `IEnvSteps`, whose operation case asks
    every record of skips, is for the sequential executions and the
    existence direction, not what an actual interleaving gives. Each of the call's operations but
    `lean_mark_mt` is one atomic step among the other threads' (`IRun`): an operation another
    thread's step can fall inside (a shared count's check and write)
    is not yet covered (queued as OPSPLIT: such an operation split into
    its atomic parts, as `lean_mark_mt` is). Two of the call's
    operations on shared storage are events of their own (SC-1, trusted
    definitions `CallEvent.mark`, `CallEvent.refSwap`, `RefSwapEffect`,
    `IRun.mark`, `IRun.refSwap`, `MarkSegment`, and `ILifts`',
    `IEnvSteps`' and `ILiftTrace`'s cases for them): the call's
    `lean_mark_mt(w)` over its walk, from its start to its finish, its walk's
    iterations interleaved with the other threads' steps (the contract's
    `IRun.mark` asks `MarkRet` at the return: the sequential walk from
    the root over the heap at the call run to its end, its growth
    requests the event's `reqs`, the marked objects as it leaves them and
    their bytes past their count words unchanged; the root one the call
    holds, a machine word, `w < addrSpace`, the view and bytes unchanged
    on the fast path; a mark whose growth request fails ends the call,
    `ICallEnd.markFailed`, `MarkFailRet`; the demand `LegalI` bounds,
    `ICallObs.demand`, counts its marks' requests; the
    mark event spans exactly the walk, other threads' steps before its
    start, after its finish or around a fast-path mark being `env`
    events; the lift asks the rest at the end of every
    `MarkSegment`, from an idle state to an idle one, the fast path on a
    scalar or shared root, otherwise the call's start, busy own steps
    among other threads', and its finish, its requests `reqs` (a
    spilling walk's granted ones; none on the fast path); a walk whose
    request is refused a `MarkFailSegment` (trusted: its start and busy
    run, then the `fail` step on the call's record, a terminal step
    outside `OwnStepM` and the discipline, after which the model reads
    nothing under the uncaught premise, `MarkResult.uncaught`: no frame
    of the runtime library catches `std::bad_alloc`, so the process
    ends; the `lean` executable's own catch, `src/util/shell.cpp:358`,
    is outside it), whose end
    `MarkFailSegment.permitted` makes the contract's `markFailed`
    through `MarkMtCall.Track.fail`; `MarkSegment.ret` derives `MarkRet`, byte
    frame included, from a laid-out state of the discipline, through
    `MarkMtCall.Track` (the record's lists the sequential walk's over the
    start's heap, every field of a marked object outside the `MarkSet`
    allocated and shared, the bytes the walk does not write kept), and
    `MarkSegment.iRun` makes a segment the event; since IRUN-TIDY,
    `MarkSegment.iRun_of_laid` and `MarkFailSegment.permitted_of_laid`
    ask neither its scalar premise, the layout's
    (`RunState.Laid.scalar_none`), nor the root's `MarkMtPre`, the
    segment's (`MarkSegment.markMtPre`: the fast path's root a scalar or
    shared, otherwise the walk's start's, `MarkSplit.start` asking it;
    `MarkFailSegment.markMtPre`: a failing segment's walk's start's),
    their other premises kept, among them that a root not a scalar is
    one the call holds (`hroot`); the lower-level
    `OwnStepM.markMtTrack_startP` and `OwnStepM.markMtTrack_start` keep
    the scalar premise at every address in their statements, which no
    proof uses any more: the walk's root, the one address it was used
    at, is no scalar by the start step's `CountWordAt`; since
    MARKTRACK-LAID their forms without it,
    `OwnStepM.markMtTrack_startP'`, `OwnStepM.markMtTrack_start'` and
    `OwnStep.markMtTrack_start'`, are proved, the root not a scalar from
    its count word's aligned address (`ObjAddrOK.aligned`), the old
    statements kept as their corollaries, and `MarkSegmentP.ret` and
    `MarkFailSegmentP.permitted` use them, the latter's own scalar
    premise kept unused; since MARKFAIL-PERMIT-LAID its form
    without that premise, `MarkFailSegmentP.permitted'`, with its
    instance `MarkFailSegment.permitted'` at the write permission
    `Pw = ⊥` (the call policy general), is proved, the
    current statement kept as its corollary, and
    `MarkFailSegmentP.permitted_of_laid` uses it), and a ref exchange
    (`RefSwapEffect`: since OWN-TAKEPUT, a swap, set, take or put on
    either path; on the atomic path lifted as the call's own
    `OwnStepM.refx` step under `RefSwapOK`, `RefSwapEffect.ownStepPut`, a
    put only with no get window open; on the single-threaded path, since
    OWN-TAKEPUT e1, as the call's own in-place store into the ref, an
    `OwnStepM.update` step (`OwnRefUpd`, `RefSwapEffect.ownRefUpd`) under
    the store's authority and `UpdateKeeps`, the two clauses one
    predicate split on the count, `RefSwapDom`; the
    steps' fields are `OwnRefx` and `OwnRefUpd`, indexed by the ref, which
    `ILiftTrace.refSwap` and `ILiftTrace.refSwapUpd` ask, so a lifted
    exchange of `x` is that exchange, not another own step with the same
    transfers). The
    generic lift (`IRun.iLifts`, A3d-2b) covers both: its idleness
    premise now holds when the run has any non-`env` event, and the run
    keeps it; `IRestarts` (trusted) restarts after a mark at every
    segment's end, and at a ref exchange asks only what `RefSwapEffect`
    does not give (the ref outside `Q₀`, a persistent ref being on the
    atomic path too; `RefSwapDom` at `Q` and the receiver's authority:
    on the atomic path `RefSwapOK` and, for a put, no get window open on
    it, on the single-threaded path the store's authority and
    `UpdateKeeps`) and the call's globals rooted,
    the rest of the exchange's domain derived; tests derive `ILifts` of
    the sticky reset's `[mark]`, of a `[refSwap]` (`SwapLift`) and of a
    fast-path mark followed by an own write (`CallLiftI.lean`,
    `RawBeside`, lifted end to end) from them.
    IRUN-BUILD-1 (`LeanObjectModel/CallLiftLe.lean`, trusted
    definitions; `LeanObjectModel/IRunBuild.lean`,
    `LeanObjectModel/RangeKeep.lean`, theorems only) builds the restarts
    of a run of the call's operations and the other threads' changes
    (no mark, no ref exchange) at a rely step `R` (ASSUMED-BACKING's
    chain) from the run itself: `IRun.iRestartsRLe_ownEnv` and
    `IRun.iLiftsRLe_ownEnv` ask neither `LiftAt` nor a restart premise.
    At the run's first state they ask the discipline, the layout, the
    tokens, the globals rooted, what the call reads of `Q₀` at most at
    count 0, every count in range, and every object at a nonzero count
    allocator-backed (`RestartOK`, its `backed` field `HeapBacked` at
    the run's entry). They also ask `Q₀ ⊆ Q`, an address profile no
    wider than `2 ^ 48` (`A.top ≤ 2 ^ 48`), `Fin` at every state at
    the run's last call state carrying what the run carries to its end
    (a callback given the discipline, the layout, the tokens,
    `RestartOK` there, and that state idle if the first is, for every
    such state, reached or not; `IRun.iRestartsRLe_ownEnv_all` and
    `IRun.iLiftsRLe_ownEnv_all` ask `Fin` at every state of the
    discipline there instead), an `R` each of whose steps
    is an `OtherStepP` one keeping `HeapBacked` (at `OtherStepPB`,
    `OtherStepPB.heapBacked`), and, for the lift when the run has an
    operation of the call's, the run's first state `CallIdle`.
    `LiftAt`'s `protect` (count 0) cannot be carried: a shared object of
    `Q₀` another thread reaches is read by the call at a negative count
    after a realized step (a get window's saved word put back into a
    global ref, `PendStep.getClose`; another thread's `Ref.set` of a
    reference it holds into one), and no restart is then at `IRestartsP`
    (`tests/LeanObjectModelTests/IRunBuild.lean`: `not_restarts`, at
    `-3`, `not_restartsR`, at `-2`). `LiftAtLe` and `IRestartsRLe` are
    `LiftAt` and `IRestartsR` with that clause at `rc ≤ 0`, checked to be
    copies (docs/TRUST.md), all `LiftStepOK` asks of an object of `Q`;
    `IRun.iLiftsRLe` derives `ILiftsR` from them (`LiftStepOK.of_entryLe`,
    `CallStep.keep_nonpos`) and `IRun.iLiftsP_of_le` recovers
    `IRun.iLiftsP`. The invariant is carried by the other threads' steps
    (`RestartOK.other`: what the call reads after one it read before, or
    the threads reach, through references they use or an operation in
    flight's, where an object of `Q` at a positive count is not,
    `DisciplineP.owned`; a count at most 0 stays so, `OtherStepP.nonpos`;
    every count in range, `OtherStepP.ranges`, arm by arm in
    `RangeKeep.lean`; the backing by `R`) and by the call's operations
    (`RestartOK.callStep`: `CallStep.keep_nonpos`, `CallStep.backed`).
    The same two runs are at `IRestartsRLe` at `OtherStepB` and lift
    (`restartsLe`, `lifts`, `restartsLeR`, `liftsR`), each world's
    other threads' steps `OtherStepB` ones from a state of the
    discipline. Marks and ref exchanges among the events are
    IRUN-BUILD-2's.
    REFSWAPDOM-DERIVE (`LeanObjectModel/RefSwapDomDerive.lean`, theorems
    only) derives a ref exchange's domain (`RefSwapDom`, the call's
    references its authority) from the contract's `RefSwapEffect` at
    the run state at the exchange's call state, the discipline, the call
    idle and its globals rooted (`RefSwapEffect.refSwapDom`): the shape,
    the guard, the closure over the stored word (`RefSwapPath`,
    `DisciplineP.reach_shared`), the lender check, a put's window check
    on an unshared ref or where a window would be a `Q`-object's not of
    `Pw` (`DisciplineP.winNotQ`), the store's authority where the stored
    count is short of the call's, the frame holds the ref, or the ref
    keeps no stored reference to itself (an owning edge from what the
    call reads, `Reachable.last_edge`,
    `DisciplineP.ownsEdge_of_callAccessible`), and retention across the
    exchange off the stable paths that leave the ref by a slot it drops
    (`RetPolicy.keeps_refExchange`, `UpdateKeeps.of_refStore`, a path
    avoiding the ref kept, `StableReach.keep_of_avoid`, and one through
    its new slot, `StableReach.keep_via_new`, an exclusive ref on no
    checked level's stable path). Four residuals stay
    premises, each shown needed at a state meeting every other
    hypothesis (the two retention ones on a nested call's stack: the
    suspended level's frame within the active one, its protected object
    among the active one's)
    (`tests/LeanObjectModelTests/RefSwapDomDerive.lean`: `self_fails`, a
    single-threaded ref stored into itself; `put_fails`, a put under an
    open get window; `keep_fails` and `upd_fails`, a level's retention
    through the slot a take or a store drops), and the derivation is
    used with all four discharged (`atomic_derived`, `st_derived`,
    `borrow_derived`), and at states where each of the four holds with
    content: `selfP_dom`, a single-threaded ref stored into its own
    slot, authorized by an owning edge from another object the call
    reaches (`selfP_auth`); `put_dom2`, a put beside another thread's open get window, its
    window check computed over the operations in flight; `keepP_dom`
    and `updP_dom`, a take and a store over the slot by which a
    suspended level retains its object, the object kept by another of
    the frame's roots, not through the ref (`keepP_retained`,
    `keepP_notViaG`, `updP_retained`, `updP_notViaP`). The retention
    residuals, `hkeep` and `hupd`, say that no protected object sits in
    the configuration where the derivation cannot keep it: there it is
    retained after the change by no stable path
    (`StableReach.keep_guards_excl`, `RefSwapEffect.upd_guards_excl`),
    so each is equivalent to the retention it stands for
    (`StableReach.keep_resid_iff`, `RefSwapEffect.upd_resid_iff`).
    The residuals are exact (proved:
    `residuals_of_refSwapDom`): under the theorem's other premises
    their conjunction is `RefSwapDom` (`RefSwapEffect.refSwapDom_iff`).
    IRUN-BUILD-2a (`LeanObjectModel/IRunBuildFast.lean`, theorems and
    untrusted proof devices) builds the restarts and lifts of runs with
    ref exchanges and fast-path marks (`CallState.FastMark`: a scalar
    root, or one at a count that is not `is_unshared`):
    `IRun.iRestartsRLe_fast` and `IRun.iLiftsRLe_fast` ask, besides
    IRUN-BUILD-1's premises, each mark on the fast path
    (`CallEvent.MarksAll`) and each exchange's domain as what the core
    leaves (`SwapReady`: the ref outside `Q₀` at a nonpositive count, and
    the four residuals, `RefSwapResid`, at every state there); the
    domain is derived through the core (`SwapReady.dom`) and asks no more
    (`SwapReady.of_dom`, `residuals_of_refSwapDom`). A fast mark's
    segment is the empty one (`MarkSegmentR.fast`, a walk starting only
    at an unshared object, `OwnStepM.start_unshared`); `RestartOK` is kept
    across an exchange (`RestartOK.refSwap`). The `…_ofDom` forms ask
    `RefSwapDom` itself (`SwapReadyDom`). Tests
    (`tests/LeanObjectModelTests/IRunBuildFast.lean`, `IRunBuildSwap.lean`):
    a fast mark lifts; a shared `Ref.set` (a fast mark, then a swap at
    `-2`) and a store into a ref at count 2 the caller's frame holds lift
    through the headline builder and run to their ends. There no level
    protects anything, and their other residuals are vacuous under the
    exchange's operation, count or new body, so no residual has content.
    IRUN-BUILD-GUARDED (#212, tests only,
    `tests/LeanObjectModelTests/IRunBuildGuarded.lean`) discharges each
    residual with content, each exchange lifting through both headline
    builders and running to its end. With a level protecting a word the
    frame reaches through the ref: a take, by `hkeep` (the frame reaches
    the protected word from another root avoiding the ref: `liftsFast`,
    `avoid`); and a store, by `hupd` (`liftsFastU`, `avoidU`). A
    self-store, by `hself` (an object the call reaches with an owning
    edge to the ref: `liftsFastS`, `selfEdge`). A put into a shared
    null slot, by `hput` (the discipline excludes a get window on the
    target: `liftsFastP`, `noWindowP`). Each guard visibly works: in a
    nearby configuration the exchange is neither `SwapReady` nor
    `SwapReadyDom` (`notReady`, `notReadyU`, `notReadySN`,
    `put_notReady`).
    IRUN-BUILD-2b (`LeanObjectModel/IRunBuildSlow.lean`, theorems and
    untrusted proof devices) adds marks on the slow path, the call's
    walk among other threads' steps: `IRun.iRestartsRLe_marks` and
    `IRun.iLiftsRLe_marks` ask each mark ready (`CallState.MarkReady`: on
    the fast path, or in the mark domain with the caller's frame holding
    what of `Q` the call's steps do not protect, `hM`) in place of
    `FastMark`. What a restart carries is restated at run states
    (`RunOK`, `RestartOK` at a call state the run state is at, the
    converse under the discipline) and carried along a mark segment
    (`MarkSegmentR.runOK`: another thread's step, `RunOK.other`, and the
    walk's, `RunOK.walk`). Tests
    (`tests/LeanObjectModelTests/IRunBuildSlow.lean`,
    `IRunBuildMixed.lean`): a solo slow mark; the segment with another
    thread's stutter at the busy state inside the walk, stated by its
    parts (`StutterParts`); another thread's `lean_inc_ref` inside the
    walk at `Q₀ = {w}` (`liftsK`, every object allocator-backed,
    `BackedFixture.backedOf`); at `Q₀ = xQ` no restart of the mark
    (`not_restarts_xQ`); `hM` not droppable from `MarkSegmentR.runOK`
    (`hM_needed`); and a slow mark into an exchange and drops through
    the headline builder (`rLiftsMixed`, `rRunMixed`), restarting after
    the mark.
    The mark and exchange lifts' tests
    (`tests/LeanObjectModelTests/MarkEvent.lean`): the sticky
    reset's mark as a segment, its contract return, a lifted run of
    `[mark]` and `ILifts.run`'s end; a scalar root's fast path; a mark
    event leaving its count unmarked no contract run, and one whose walk
    would mark a protected root no segment; `Ref.set` on a multi-threaded ref a
    `RefSwapEffect`, a single-threaded one's a `RefSwapEffect` on its own
    path (`effectST`), lifted when the caller's frame holds the ref
    (`SwapLiftST`) and, when no reference to it survives the store's
    consumption, when an object the call reaches has an owning edge to
    it (REFST-BORROW, a completeness fix of the call's lift:
    `SwapLiftField`, a ref borrowed from a parent's field and held by no
    thread; `SwapLiftSelf`, a field-backed ref the call holds one
    reference to, an alias of itself that the store consumes), and rejected by `ILifts` without the
    store's authority (no reference and no owning edge to it); the same
    borrowed store as another thread's step an `UpdateStep` only through
    `recv`'s new disjunct (`envUpdate`, `old_recv_fails`), which the
    rely admitted before as a slot write (`envWrite`, `EnvStepP.write`),
    another thread's update changing no unshared object the call reaches
    (`OtherStepP.update_unreached`), and `OwnFacts.cases` and
    `OwnFacts.edge_back` in their forms before REFST-BORROW refuted
    (`not_cases_old`, `not_edge_back_old`); a thunk borrowed from a
    field (`tests/LeanObjectModelTests/OwnForce.lean`, `Field`): its
    claim the call's own step through the field's owning edge
    (`OwnStepM.thunkClaimField`, beside `OwnStepM.thunkValueField`,
    REFST-BORROW-THUNK), the old authority failing there and with no
    edge, and another thread's claim an `UpdateStep` only through
    `recv`'s widened disjunct, a slot write of the rely before
    (`envWrite`); its forcing as one run (REFST-BORROW-FORCE,
    `OwnForceField.lean`: `ThunkForce.ownRunField` under the merged
    `ForceDom`, the thunk unshared at the selected return, and
    `ThunkForce.ownRunFieldShared`, the closure's code sharing it;
    tests `tests/LeanObjectModelTests/OwnForceField.lean`); the call's own exchange
    of a ref its caller retains an own step, and the lift's domain
    rejecting one that cuts the caller's only path to a protected object.
    Tests (`tests/LeanObjectModelTests/MarkSpill.lean`): a constructor
    with 17 object fields, each `lean_box(0)`, whose marking makes one
    256-byte growth request: met, a mark segment with `reqs = [256]`,
    the contract's event and `ILifts.run`'s end; refused, a failing
    segment whose end is a permitted `markFailed`, and no own step; a
    constructor with 33 object fields, 32 boxed scalars and an
    unshared child, whose marking's second request (512 bytes) is
    refused after the first (256) is granted: a failing segment with
    `prior = [256]`, the child, reserved and unmarked, kept. No theorem
    yet reaches a failing segment from an aborting execution (the abort
    clause of `ICallPost` is read by `CodeSpec.LegalI`, but no lift of
    an aborting execution's events is stated).
    A code's sequential executions, which may mark
    (`Runtime.markMultiThreaded` on an owned object, say), are observed
    as events (`SCallPost`; no mark is a `CallStep`), which
    `CodeSpec.Exec` and `CodeSpec.Legal` read (SEQMARK-S2), with the
    summary, entry, nesting, global-invariant, layout and frame results
    over it, `IRun.callGlobal_reads` among them; an application's
    ledger gains the resets its callees' marks leave on untracked
    objects (`Apply.globalInv_events`, `UntrackedResets`; the merged
    `Apply.globalInv` family keeps its statement, which asks only some
    skips, the resets padded as skips, `CallGlobal.pad_resets`). S2: such an
    observation is sequential (`ICallObs.SeqX`, its own ref exchanges
    admitted, which `CodeSpec.LegalI`
    asks of each sequential execution), so a marking code's run nests in
    its caller's (`ILiftsAt.codeRunSeq`: a run of the code's own steps
    alone, its marks' walks run solo, `MarkSegment.soloRun`, no other
    threads' step; `ApplyAux.nestRun`, no premise on the codes'
    observations) and a sequential application is an interleaved
    transcript with no boundary step and no `.env` event
    (`ApplyAux.toInterleaved_events`, at `ApplyObsI.NoEnvE`, a claim on
    the events, not on a run realizing them); a mark's lift asks its domain (`MarkDom`, every
    mark with a segment in it, `MarkSegmentP.markDom`); the allocator
    premise counts the marks' growth requests beside the grants
    (`AllocServesE`, `CallEvent.requests`) and ranges over prefixes
    with the call's own ref exchanges (`CallEvent.SeqX`). REFST: a
    sequential run with the call's own ref exchanges keeps the global
    invariant (`IRun.callGlobalX`, each exchange's ledger condition the ref
    off the deletion list with no entry from it, `EventLedgerOK`, and no
    skip recorded, `EventSkips`), `CallReads` when each exchange keeps kept each
    tracked target of a ledger entry discounting no edge
    (`IRun.callGlobal_readsX`, `RefSwapKeepsKept`), objects at untracked
    counts at untracked ones (`IRun.keepsUntrackedX`, `CallFresh`), the layout
    (`IRun.readsLaidX`), and the frames when no exchanged ref is the
    caller's (`IRun.seqSummaryX`, `IRun.globalFrameX`). Three of these
    premises (`RefSwapKeepsKept` and the two frame exclusions) are each
    refuted without it by a run meeting the others; the single-threaded
    `Ref.set` as a code, a take then a put, and the full-slot put's
    projection as a take, a drop and a put (REFST-PUTFULL) are lifted runs
    (`tests/LeanObjectModelTests/RefST.lean`); on the domain's clause that
    the drop not free the receiver (`r ∉ F`, which excludes no defined
    execution: otherwise the store writes freed storage), the projected
    drop's deletion reads no slot of it, so the deletion on the
    execution's heap (the slot still holding the old word) is the
    projected one with the slot put back, as heaps (`Deletion.reslot`,
    `LeanObjectModel/PutFullSlot.lean`); a receiver reachable from a
    counted reference besides the dropped one meets the clause
    (`Deletion.keeps_reach`, `Deletion.reslot_held`), which is sufficient,
    not necessary (`PutCycleST`: a cascade cycling back to the receiver, a
    derived borrow, and a receiver kept by a parent's own edge). REFST-APPLY-1: a sequential
    call's contract with exchanges (`SCallPostX`) and a code's and a
    table's legality with them (`CodeSpec.LegalX`, `CodeSpecs.LegalX`,
    `CodeSpecs.LegalLaidX`) carry the `SCallPost` results that need no
    premise on the exchanged refs (the invariants, the storage, the
    layout, the nesting, the application's entry invariant,
    `Apply.entryOKX`) and, under the frame exclusions, the frames; with
    no exclusion of the exchanged refs, the cut frames (`StepFrameCut`,
    `HeapFrameCut`: what the caller's references reach without passing
    an exchanged ref, a ref's slot excluded) hold for a cut set holding
    the exchanged refs (`IRun.seqSummary_cut`, `IRun.globalFrame_cut`)
    or, fixed at an application's entry refs (`IsRefAt`), the refs a
    slice of the entry reaches (`IRun.globalFrame_cutFrom`, over a ref
    one callee allocates and the next exchanges). The global cut frames
    keep their ledger conditions on the exchanges: `EventLedgerOK`'s
    exchange clause, or, in the `CallReads` forms, that each exchange
    keeps every kept target kept (`SwapsAll (RefSwapKeepsKept …)`),
    without which the frame fails (`PostSwapDrop`). The sequential
    representation form (`SCallPostX.keeps_repr_cut`) needs the footprint
    outside the exchanged refs; the global one
    (`SCallPostX.keeps_repr_global_cut`) needs it also in the owning cut
    part (`GlobalProtectedCut`), since a footprint meeting no exchanged
    ref may reach, through a `stale` edge, what the call frees
    (`StaleFoot`, `tests/LeanObjectModelTests/RefSTApply.lean`).
    REFST-APPLY-2a (`LeanObjectModel/ApplyGlobalX.lean`): application
    over the global invariant with exchanges, for a table legal at the
    layout with them (`CodeSpecs.LegalLaidX`), every arm of `apply.cpp`
    at every depth: the invariant (`Apply.globalInv_eventsX`), the full
    frame (`Apply.globalFrameX`) and the cut frame at the entry's refs
    (`Apply.globalFrame_cut`, through the fixed-entry induction), with
    their representation forms (`Apply.keeps_repr_globalX`,
    `Apply.keeps_repr_global_cut`, `Apply.keeps_repr_global_or`, the
    application layer only). Each code's exchanges are under untrusted
    table devices at the callee's actual entry: the Kept device
    (`CodeSpecs.SwapsKeepKept`) on every form, as the run layer asks,
    but `Apply.keeps_repr_global_or`'s exchange-free disjunct (a table
    legal at the layout, `CodeSpecs.LegalLaid`), which asks for neither
    device; the frame device (`CodeSpecs.SwapsUnprotectedLaid`) on the
    full frames only, an over-application's first call taking each
    device's outcome form at its callee's entry on its return
    (`CodeSpec.SwapsKeepKeptOn`, `CodeSpec.SwapsUnprotectedLaidOn`);
    the footprint's exclusion of the entry's refs (`¬ IsRefAt`)
    on the cut representation forms only, a sufficient condition that
    does not inspect the codes' executions, not an exact one (test 12,
    `tests/LeanObjectModelTests/RefSTApply2.lean`). REFST-APPLY-2b
    (`LeanObjectModel/ThunkGlobalX.lean`): the thunk chain on these
    devices, unchanged, for a table legal at the layout with exchanges:
    the invariant (`ThunkForce.globalInv_eventsX`,
    `ThunkGetOwn.globalInv_eventsX`), the full frames off the thunk
    (`ThunkForce`/`ThunkGetAny`/`ThunkGetOwn.globalFrameX`, and from the
    invariant at entry `ThunkForce.globalFrame_invX`,
    `ThunkGetOwn.globalFrame_invX`, the latter the form with exchanges
    REFST-APPLY-2a left `ThunkGetOwn.globalFrame_inv` without), the cut frames off the thunk at the entry's refs
    (`ThunkForce`/`ThunkGetAny`/`ThunkGetOwn.globalFrame_cut`,
    `ThunkForce.globalFrame_inv_cut`, `ThunkGetOwn.globalFrame_inv_cut`,
    through `ThunkForce.heapFrameCutX`), and the representation forms
    (`ThunkForce`/`ThunkGetOwn.keeps_repr_globalX`, `…_global_cut`,
    `…_global_or`), the footprint's exclusion of the entry's refs on the
    `_cut` forms and `_or`'s cut disjunct only. As in the merged forms,
    every premise is asked whether or not the thunk is forced: on a forced
    thunk the code-running premises (the table's legality, `E.Packable`,
    the globals among the roots, the base bound, the devices) and
    `ThunkKeptOff` go unused, but are not dropped from the statements.
    THUNK-GLOBAL-W (`LeanObjectModel/ThunkGlobalW.lean`) adds, under new
    names with the old ones unchanged, cached-get frames for both the
    merged and the exchange forms of `ThunkGetAny` and `ThunkGetOwn` that
    ask each premise their cached path does not use only of an unforced
    thunk, through one premise gated on the thunk's lookup at `[0, c]`
    (`keeps_repr_global_orW` gating each disjunct's code fact in that
    disjunct), the ungated premises and the gated one together the old
    name's on an unforced thunk
    (`ThunkGetAny.globalFrameW`, `…globalFrameXW`, `…globalFrame_cutW`,
    every premise gated, the cached read using none;
    `ThunkGetOwn.globalFrameW`, `…globalFrameXW`, `…globalFrame_cutW`,
    `…globalFrame_invW`, `…globalFrame_invXW`, `…globalFrame_inv_cutW`
    and the representation forms `…keeps_repr_globalW`,
    `…keeps_repr_globalXW`, `…keeps_repr_global_cutW`,
    `…keeps_repr_global_orW`, the layout and `CallGlobal`, or what builds
    it, ungated, as the increment uses them), each conclusion its old
    name's. Tested (`tests/LeanObjectModelTests/ThunkGlobalW.lean`) on a
    cache hit where the codes' globals are not among the roots, the base
    exceeds what is held outside, the thunk is not a root and, for one
    reserved list, the layout fails, so no old name applies, while the
    `W` forms hold and a string the caller holds apart from the thunk keeps
    its shape through the full and cut `W` frames of each get; at a
    second entry where neither `CallGlobal` nor `CallReads` holds,
    `lean_thunk_get`'s full and cut `W` frames hold, the string's shape
    read off each; and on `KeptAcross`'s unforced owned get. Tested (`tests/LeanObjectModelTests/RefSTThunk.lean`,
    test 3's code half): a two-entry over-application whose second callee
    exchanges a ref the first allocated, absent at the application's entry
    (`OverFresh`, `Apply.globalFrame_cut`); a forcing through a ref
    allocated and exchanged in the forcing (`ForceFresh`,
    `ThunkForce.globalFrame_cut`); both conditional on the allocated
    blocks' freshness in the environment (`E.Fresh`), a property of the
    allocator environment, not of the fixture's view; and an owned get whose code
    exchanges its global ref beside a kept target present at the entry,
    kept by another ref's edge alone and carried across the actual
    exchange, where the full frame off the thunk fails at the exchanged
    ref (`KeptAcross`, `ThunkGetOwn.globalFrame_cut`). Typed over-application with exchanges (the
    `apply_over*_events` forms at callees that exchange refs) is REFST-TYPED's (owner REFST, under
    milestone 5's *Open, by name*), after it. The merged statements over
    observations of operations keep their names under
    `CodeSpecs.OpsOnly` (`ApplyAux.toInterleaved`, the nest family) or
    the callee's `CodeSpec.OpsOnly` (`CodeCall.post`, `CodeCall.globalInv`),
    each refuted without it (`SeqMarkSpec.lean`, `LentMark.lean`).
    Under the Lean allocator premise alone a legal spec with progress
    returns or ends in a failed mark (`CodeSpec.returns_events`); with
    the C++ allocator premise for a spilling walk's requests too
    (`NewServesE`, `ICallObs.FollowsNew`, SPILLSERVE) it returns
    (`CodeSpec.returns_served` and the apply family's `_served` forms;
    `CodeSpec.not_markFailed`). The application-level `Ref.set` (mark,
    exchange, drop of the old value) is covered only by model fixtures
    through `lean_apply_2` (hand-written `ExecI` transcripts, no
    sequential `Exec`, REFST-SETTEST): with the mark's fast path (A3d-4,
    `tests/LeanObjectModelTests/ApplyRefSet.lean`, below), and with the
    walking mark (A3d-4W, `tests/LeanObjectModelTests/ApplyRefSetWalk.lean`,
    below). Indexed so, the hypotheses no longer
    range over other states of the same fields (Codex's round-3
    examples, tested on reachable states: a `MarkSplit.start` parking a
    reference after the return, which the next application's commitment
    would count; a retain and a release moving a reference into the
    callee's frame, after which `RelyCount` forbids a release the
    contract names). For an exclusive closure through `apply_oversat`,
    `OverEntry` and `OverExit` pin the retired block's token as taken
    and spent (their unchanged-token branches exclude that case, as
    `OverCall.ownRun` and `OverReturn.ownRun` now state). The
    entries' ledgers are exact (A3a, after #110's Codex round 6): the
    entry's followed by the skips the phase's own steps record, which
    the run lemmas now expose (`OwnStep.incEachRun`: `incEachList`, the
    increments' in order; `ReleaseClosure.ownRun`: `ReleaseSkips`, none
    for an exclusive closure freed, the increments' then the drop's,
    `DropSkips`, for a shared one; `OverCall.ownRun`: `OverSkips`, none
    for a retirement), up to the order of a drop's skips, which
    `Prim.decRef` itself leaves free. So another run of own steps to the
    same fields with extra skips (for a closure capturing a frozen
    object, retaining the capture then dropping the closure, which adds
    a skipped increment and drop the release never records) reaches no
    entry state (tested), and the code's contract is not asked there. The code's end
    is pinned to the outcome's view and bytes, a sequential end. The
    tested release during the code as a sequential contract (`relSpec`)
    is not admitted: its `Post` names the other thread's release, but no
    legal sequential trace has that outcome (its observation is empty
    while the heap changes, `rel_not_legal`). As a contract among other
    threads (`relSpecI`, A3c-2) it is admitted, and its `ApplyDom`
    discharged. The interleaved application (A3d-3a, `ApplyI.lean`,
    trusted definitions) is `ApplyAuxI`: `ApplyAux`'s arms over a
    transcript (`ApplyObsI`) of other threads' steps at four boundaries
    of each round (before the dispatch, the code's entry, `OverReturn`
    and the return), each code selected through its executions among
    other threads (`ApplyCodeI`, `CodeSpec.ExecI`), `OverReturn` after
    the other threads' steps following the code's actual return, and the
    recursion from `OverReturn`'s end, the phases a parameter
    (`ApplyPhaseRel`), here uninterrupted batches (`ApplyPhaseB`).
    `ApplyAuxI.nestRun` (`ApplyIRun.lean`) is `ApplyAux.nestRun`'s
    statement for it: from `ApplyDomI` (the domains at each phase's
    actual start after every boundary realization the policy admits,
    `ApplyGapClose`) and `ApplyEnvSteps` (the boundary steps as other
    threads' steps in the caller's frame, each code's observation a
    lifted run, `ApplyCodePath`), one run of the caller's to the
    outcome's view and bytes with the reference accounting and the
    continuation; of `OverReturn`'s domain after the code,
    `ResumeDropOK` is asked there and the rest derived (the closure's
    body kept, `OtherStep.closureKept`, `GRun.frameBody`; an exclusive
    closure's retired block kept with its bytes,
    `ApplyGapTrace.tokKept`). `ApplyI` asks an argument, as `Apply`
    does. A sequential application is an interleaved one
    (`ApplyAux.toInterleaved`, `Apply.toInterleaved`; an inclusion),
    and with no boundary step `ApplyDomI` is `ApplyDom`
    (`ApplyDomI.nil_iff`). Tested
    (`tests/LeanObjectModelTests/ApplyI.lean`): the release during the
    code, an interleaved application no sequential one is
    (`rel_not_seq`), nested to its end (`relApplyI_run`); the release
    at the boundary after the code, under a policy admitting it there
    (`relApplyI₁_run`), before the code's entry (`relApplyIE_run`)
    and before the dispatch (`relApplyID_run`); the release before the return after `fix_args`,
    with a continuation that holds only after it (`fApplyI_run`); the
    exclusive `apply_oversat`'s retired block surviving every boundary
    (`eRetired_gap`; concretely after another thread's release at an
    entry `OverCall.nestRun` reaches, `xGap`), its free by another
    thread no step of theirs. Other threads' steps inside the phases
    (`DecEach`, `FixArgs`, the release, `OverCall`, `OverReturn`, each
    an atomic batch here) are A3d-3b's, as a further phase relation
    beside `ApplyPhaseB`, of which A3d-3a's theorem is the batch case.
    A3d-3b-1 (`ApplyS.lean`, trusted definitions) is that relation:
    each phase the runtime's atomic operations (`ApplyPrim`, their
    contracts `ApplyPrimI`) in the runtime's order (`ApplyPhaseProg`,
    decided once at the phase's start, the runtime's decision at every
    re-read, `ApplyPhaseProg.decision_stable`), other threads' steps
    between any two (`ApplyPhaseS`, its log `ApplyPhaseLog`), and the
    run-level side walking each phase operation by operation
    (`ApplyPhaseEnv`, `ApplyPhaseDom`, each operation's post-state
    `ApplyPrimPost` and domain `ApplyPrimDom` at the state it actually
    starts from, the inner steps an `ApplyStepPolicy` admits), in
    `ApplyEnvStepsS` and `ApplyDomS`, each at a write permission `Pw`
    (`ApplyPhaseEnvP`, `ApplyPhaseDomP`, `ApplyEnvStepsSP`,
    `ApplyDomSP`), the proofs at `Pw = ⊥`. The batch case embeds (`ApplyAuxI.toS`,
    `ApplyDomI.toS`, `ApplyEnvSteps.toS`), and `ApplyAuxI.nestRunS_batch`,
    `ApplyAuxI.nestRun`'s statement exactly, is proved through the
    stepped phases. `ApplyAuxI.nestRunS` (`ApplySNest.lean`) is the
    nested run with inner steps wherever the policy admits them: the
    scalar arm's drops, a saturated call's release, `fix_args` between
    any two of its operations (`ApplyPhaseS.underRun`: the call's
    pending block kept as its raw token across other threads' steps,
    and, until the call's release of `f`, `f` kept the closure, its
    exclusive header kept) and
    `apply_oversat`'s increments of a shared closure's captures
    (`ApplyPhaseS.overRun`: `f` kept the closure, each protected capture
    already incremented kept at a count at most 0); `OverReturn` has at
    most one operation and no inner step. `ApplyAuxI.nestRunS₁`, the
    nested run under a policy admitting no step inside `fix_args` or
    `OverCall`, is its instance. `fix_args` is one operation per C statement
    (`fixArgsProg`: the grant, zeroing `m_cs_sz`, each header field's
    store, each slot's store with, `f` shared, its capture's `lean_inc`,
    the release of `f`, each new argument's store, the adoption). Tested
    (`tests/LeanObjectModelTests/ApplyS.lean`): another thread's release
    between the scalar arm's drops, so the call's drop frees the object,
    which no batch round with the same boundary steps does
    (`t_not_batch`), with its domain, realization and nested run
    (`tApplyS_run`); another thread's release of a shared closure inside
    its saturated release, so the call's drop frees it (`kApplyS_run`);
    another thread's `relCheck` leaving a release record
    open across the call's drop (`cApplyS_run`; the record kept at the
    state the realized `relCheck` leaves, `cAfter`, `cRecord`); the domains'
    guard that the call holds `f` and the arguments at the dispatch
    (`gDom`, `gGuard_needed`); an exclusive decision kept across any
    realized steps (`xDecision`); another thread's allocation while
    `fix_args`'s block is pending, between its header's stores and its
    release, each store writing its bytes (`allocS`), the allocation a
    step of theirs from the call's state with its block pending
    (`aOther`), realized along the walk with its domain and the phase
    as one run of the caller's (`aEnv`, `aDom`, `aRun`), and the
    application's nested run with that step inside `fix_args`
    (`aApplyS_run`, through `ApplyAuxI.nestRunS`); another
    thread's release between `apply_oversat`'s increments of a duplicate
    capture, the second increment at the count the release leaves
    (`dPhase`, `dEnv`, `dDom`, `dOverRun`). `Ref.set g v` called
    through `lean_apply_2` (A3d-4, `tests/LeanObjectModelTests/ApplyRefSet.lean`):
    a model fixture of the composition, other threads holding references
    (in the first witness taking no step: every gap empty, no `env`
    event, the mark's segment empty): a shared closure released, then the code's
    hand-written execution among other threads (`ExecI`; its match with
    compiled `Ref.set` is the projection obligation), the mark of the
    shared `v` (its fast path), the exchange on
    the multi-threaded `g` and the drops of the old word and of `g`, a
    run of the contract from the entry (`rRun`), legal among other
    threads (`rLegal`), what the lift asks from every callee state of the
    discipline, laid out, with well-formed tokens, at the entry's view
    and bytes, holding exactly the
    arguments, with no token, no marking record, no operation in flight
    and no level protecting anything (`rLifts`, through `IRun.iLifts`, the
    exchange's `RefSwapOK` included) and its lifted run (`rTrace`), and
    the application's domain, realization and nested run
    (`rDom`, `rEnv`, `rApplyS_run`). A second witness puts another
    thread's step inside the code: after the exchange, the other thread
    holding `w` releases it (an `env` event, realized by
    `OtherStep.releaseLive`, `rEnvStepsE`), so the code's drop of the old
    word frees `w` through a `Deletion` (`decw`), and the lift (`rLiftsE`,
    for every other threads' step to that view), the lifted run
    (`rTraceE`) and the nested run (`rApplySE_run`, `g` holding `v`, `w`
    freed) still hold. The code's sequential execution is the first
    witness's (REFST-SETTEST): observed as one with its exchange
    (`ICallObs.SeqX`, `rSeqX`), so `LegalI`'s sequential clause holds of
    it, not vacuously; the second witness's code has the same sequential
    execution, its executions among other threads that one and the
    interleaving with the release (`refSetSpecE.ExecI`), its end's
    continuation asked of `g` alone, `w` freed being the nested run's
    end by its view. The single-threaded twin
    (`tests/LeanObjectModelTests/ApplyRefSetST.lean`): `g` single-threaded
    at count 2 (the call's and its caller's frame's), the exchange a
    plain store with no mark, lifted as the callee's own in-place update
    through `RefSwapDom`'s single-threaded branch, and the application's
    domain, realization and nested run (`rApplyS_run`, `g` holding `v`
    at count 1). The walking mark (an unshared `v`) at the
    application level is A3d-4W's. Its library part
    (A3d-4W-a, `LeanObjectModel/MarkSegFrame.lean`, theorems only): at
    an idle state of the discipline what the call reaches is neither
    marked nor reserved (`DisciplineP.callAccessible_unmarked`, both ends
    of a segment; the new word's reach shared and unmarked,
    `DisciplineP.reach_shared`, now at any write permission), and a mark
    segment keeps an object the call or its caller's frame holds that no
    other thread and no deletion reaches so, the discipline kept
    (`GRun.private_busy`, `MarkSegmentP.private`), so that no operation
    in flight borrows through it at the segment's end
    (`MarkSegmentP.pendOff`: `RefSwapOK`'s lender-slot clause for a ref
    so held, at every segment end). A ref another thread holds is
    outside it; for it the discipline gives the clause at every ref
    (`Discipline.refSwap_notLender`, REFSWAP-PENDWALK, below). Its
    application test (A3d-4W-b,
    `tests/LeanObjectModelTests/ApplyRefSetWalk.lean`): the same
    `lean_apply_2(f, g, v)` with `v` unshared, so `Ref.set`'s mark walks
    (no fast path; one iteration marking `v` to `-1`, `MarkRet`), its
    segment realized as the call's walk alone (`MarkSegment.solo`, `v`
    private), and the lift's `RefSwapOK` discharged at every segment
    end at the event's view and bytes, of the discipline, laid out and
    with well-formed tokens, other threads' steps possibly inside it
    (both realizations the walk alone): the new word shared
    (count `-1` after the mark) and unmarked
    (`DisciplineP.callAccessible_unmarked`), and the lender-slot clause
    two ways, one witness each: with another thread holding `g`
    (`Shared`) from the discipline at the end
    (`Discipline.refSwap_notLender`); with only the call and its
    caller's frame holding `g` (`Private`, `w` held only through `g`'s
    field and freed by the call's drop) from the segment
    (`MarkSegmentP.pendOff`, deliberately: the non-vacuity witness for
    A3d-4W-a's private-segment lemmas). Each ends in the nested run of
    the caller's (`rApplyS_run`). The
    P-indexed (`Pw ≠ ⊥`) proofs of the interleaved application are
    APPLYI-P's. The composed run's form is `GRun` from the entry
    (existential `c`, `p`, the end's references given by the additive
    equation), so later results (item B's frame premises) can take it
    as any other run. `OverCall.nestRun` (and `composeRun`) now expose
    the held references and, for `apply_oversat`, the ledger at the
    code's entry (the entry's plus skips of untracked counts,
    `UntrackedSkips`), so a code run there can be built concretely.
    Another thread's release as an `OtherStep`, from any laid-out state
    of the discipline, markings in progress too (the released reference
    not parked, the object not reserved and, seen through a shared count
    alone, not marked): `OtherStep.releaseLive`, tested beside a
    marking's parked reference (`markHeld` 1, the step keeping the
    discipline and the reference parked). A drop's tail domain in
    `DecEachDom` is asked at the state the drop leaves, its ledger the
    entry's and the drop's skips (`OwnStep.decRefRun_skips`), and what
    runs after a code's return under the code's precondition. Non-vacuity
    (`tests/LeanObjectModelTests/OwnApply.lean`): two rounds of
    `lean_apply_n` (`apply_oversat` of the exclusive identity closure to
    two scalars, the identity's run tied to its outcome, then the
    scalar result applied to the rest), every domain of `ApplyDom`
    discharged, the second round's at the state `OverExit` names; and a resumed
    drop that frees: a capture-free multi-threaded closure at `-2`, the
    call's reference and another thread's, kept over the identity's
    call, during which the other thread releases its reference
    (`OtherStep.releaseLive`, the count to `-1`, on the bytes); the drop
    after the call frees the closure and its block, `ResumeDropOK` met
    at the code's end, the entry-decided rest derived; and
    `lean_apply_2` of the shared captured closure end to end
    (`ApplyAux.nestRun`: its code an own drop of the fixed argument,
    tied to its contract at the entry `OverEntry` names; the closure dropped to 1; the
    scalar result applied to a protected multi-threaded object, which
    the scalar arm drops), its `ResumeDropOK` trivially met (the drop
    exhausts nothing: a freeing one is tested through
    `OverCall.composeRun` alone); and two drops in turn, the second
    freeing (`DecEach.ownRun`, the second's domain at the first's
    end); and, as a rejection test, not a composition, a protected
    closure at `-3` whose code's contract is another thread's release of
    it: no legal sequential run (`rel_not_legal`), so `ApplyDom` is not
    met there and no `ApplyAux.nestRun` is composed, and an entry of the same view and bytes, reached
    from the same state by the call's retain and that release, with the
    callee's frame holding all three references, from which no run of
    the callee reaches the release's end; and, from a laid-out state of the discipline,
    the composed run of `apply_oversat` to the state `OverExit` names,
    where the second round's commitment over a protected object with a
    pending increment, its lender a slot of an object the caller holds
    (`Lender.slot`), holds, and another thread's marking start there
    (`MarkSplit.start` on a private object of its own) parking a
    reference to it is not an `OtherStep` (`OtherStep.notPending`); and the exclusive closure's retired-block token
    taken at every state `OverEntry` names and spent at every state
    `OverExit` names. Not tested: the
    shared-number branch's derived domain
    (`BigResult.ownRun_of_discipline`, a corollary of
    `BigResult.ownRun` and `Discipline.incDomain_root`).
  - Forcing an unshared thunk as one caller run
    (`LeanObjectModel/OwnForce.lean`, trusted state and hypothesis
    definitions, theorems otherwise; the thunk's writes are in-place
    updates, `SlotStore.thunkClaim` and `SlotStore.thunkValue` under
    `Obj.UpdateGuard`'s unshared count, `isUnshared`: positive, or
    overflowed from a single-threaded count, trusted, `RelySteps.lean`;
    `Discipline.owned` keeps every unshared object of `Q`, overflowed
    ones included, from the other threads):
    `ThunkForce.ownRun`, from a laid-out state of the discipline with
    well-formed tokens, an unforced thunk `t` the caller lends (in `Q`,
    `0 < hf t`), the forcing is a `GRun` of the call's own steps over
    `Q` less `t` among other threads' steps, in the runtime's order
    (`object.cpp`, `lean_thunk_get_core`): the claim of the closure
    (`OwnStepM.thunkClaim`, the exchange with null, the closure's
    reference the call's), the application `lean_apply_1(c, box(0))`
    (`ApplyAux.nestRun`, the closure's release inside it, before the
    code), and the store of the value (`OwnStepM.thunkValue`, the
    result's reference consumed). It ends at the contract's view and
    bytes, the call's references (`mine`) and its caller frame's tokens
    (`hfTok`) its entry's, in the discipline, laid out, with well-formed
    tokens; the call's own tokens (`mineTok`) are not pinned, as
    `ApplyAux.nestRun` does not pin them. The thunk is lent as
    `GRun.callMut` lends an object, so its privacy (not `Accessible` to
    other threads, off the deletion list, no `stale` entry from it) and
    its count and slots when the code returns are derived (the
    application's run is over all of `Q`, `t` included, so a `Rely` step
    on it; its count stays unshared, `GRun.unshared_kept`). Asked
    (`ForceDom`, at the states the composition has each phase run in):
    the thunk's unshared count at entry (the claim's `UpdateKeeps`, through `UpdateKeepQ`, asks
    nothing of the closure since HKEEP: `UpdateKeepQ` speaks of
    stable slots, and a thunk's closure slot is not one, so a closure
    may capture a protected object, multi-threaded or not), `ApplyDom` at the claim state
    (`RunState.thunkClaim`), and, for a scalar result, its word below
    the address space (a heap result's bounds are derived from the
    layout). `ThunkGetAny.ownRun` (the forced path is the empty run) and
    `ThunkGetOwn.ownRun` (`ThunkGetOwnDom`: the forcing's domain on the
    unforced path, and the result's increment, `OwnStepM.incRun`, the
    value not a protected object at a positive count other than `t`)
    follow; the result's reference is the call's. The scalar word bound
    is derived where the forcing runs (FORCE-WORD-BOUND): an
    application's result is its closure word or below `addrSpace`
    (`ApplyAux.nestRunWord`, of which `ApplyAux.nestRun` is the
    projection: `fix_args`'s fresh block, a code's normal return by its
    contract's `ICallPost`, recursively over an over-application), and
    the closure word is a field of the laid-out thunk
    (`Discipline.thunk_closure_lt_held`,
    `Discipline.thunk_closure_lt_reach`). The canonical forms over
    `ForceDomW` (`ForceDom` without that clause) are
    `ThunkForce.ownRunW`, `ThunkGetAny.ownRunW` and the field and
    frame-lent families' `ThunkForce` and `ThunkGetAny` `…W`, eight in
    all; the merged names are wrappers of them through `ForceDom.toW`.
    In the `ThunkGetAny` forms the forcing-only premises are asked only
    of an unforced thunk (Codex r5–r7), so a cached read asks no forcing
    loan: `ThunkGetAny.ownRunW` asks `Q t` and `1 ≤ hf t`, and
    `ThunkGetAny.ownRunLentW` `¬ Q t` and `1 ≤ hf t`, only of an
    unforced thunk; `ThunkGetAny.ownRunFieldW` asks the parent's
    protected path and `¬ Q t` only of an unforced thunk and the
    parent's reach only of a forced one, whose branch, a read with no
    step, returns it with the edge; `ThunkGetAny.ownRunField_directW`
    asks the parent held and protected only of an unforced thunk and
    its reach only of a forced one. Their outer premise `∀ hdr size c, lookup →
    ForceDomW …` is redundant, since `ForceDomW` binds that lookup
    itself; `ForceDomW.of_lookup` and `ForceDomW.at_lookup` discharge
    and supply it (the merged statements are unchanged). The
    `ThunkGetOwn` forms (FORCE-W-DOMAIN) are over `ThunkGetOwnDomW A Ψ
    Qinc Q hf S E σ t r Vget`: `ForceDomW`, and the result's increment
    clause asked of the selected `lean_thunk_get` return `(r, Vget)`
    alone, and only of a heap result (`¬ IsScalar r → Qinc r → ∀ o,
    Vget.heap r = some o → o.1.rc ≤ 0`), where `ThunkGetOwnDom` asks it
    of every return of the application and of a scalar value's word.
    `ThunkGetOwn.ownRunW` (`Qinc` is `Q` but the thunk),
    `ThunkGetOwn.ownRunFieldW`, `ThunkGetOwn.ownRunField_directW` and
    `ThunkGetOwn.ownRunLentW` (`Qinc` is `Q`) ask the forcing's premises
    (the discipline, the layout and well-formed tokens, `hforce`; `Q t`
    or `¬ Q t`; the frame's loan; a field's parent path or protection;
    the thunk unshared at the selected outcome) only of an unforced
    thunk, and on a cached read only local premises: the invariant
    (`hinv`), and for a heap value the increment's own facts (`hcount`,
    off the deletion list, its count word, `IncCountApart`, and the
    call's reach of the result, `hreach`); a field form asks the
    parent's reach of a cached read (`hzr`) only where the result is not
    the parent or is a scalar (a heap result that is the parent is
    reached by `hreach`); this guard is weaker than `r ≠ z` alone, so
    the premise is stronger: it asks `hzr` too of a scalar result equal to the parent's address,
    which `hreach`, asked only of a heap value, does not reach; every form
    keeps `CallIdle`, and the field forms the parent's owning edge
    (`hedge`), on a cached read too. The cached increment is `OwnStepM.incRunKeep`
    (`OwnStepM.incRun` with `IncCountApart` for its count bytes'
    apartness, `CountApart` asked only for a count it changes; it keeps
    the call's reach, owning edges and well-formed tokens). The field,
    direct and lent forms return the discipline where it held at entry,
    the layout where the discipline and the layout did, and the tokens
    where they did. `¬ Q t` is not asked of a cached field or lent read:
    where the thunk is protected, the selected clause on `Q` rules out a
    heap result that is the thunk at a positive count; an unprotected
    thunk's self-result is admitted, subject to the increment's local
    premises. The merged `ThunkGetOwn`
    names are wrappers (`ThunkGetOwnDom.toW_plain`,
    `ThunkGetOwnDom.toW_unprot`), their statements unchanged. The
    shared `ThunkGetOwn` names (`ownRunFieldShared`,
    `ownRunFieldSharedInc`, `ownRunLentSharedInc`) have `…W` forms
    without the scalar-word premise `hsc` whose application
    continuation is the result's `MarkSet` disjointness from `Q`, not
    `ResultPrivate` (the rest derived at the application's end,
    `ResultPrivate.of_threadLocal`, as
    `ThunkForce.ownRunFieldSharedDisjointW` and
    `ThunkForce.ownRunLentSharedDisjointW` do), through `…WithW` forms
    at any continuation turned into `ResultPrivate` at that end; the
    merged names are their `ResultPrivate` instances and ignore `hsc`.
    Sixteen theorems
    that take `ApplyDom` directly drop the merged scalar-word premise
    `hsc` in their `…W` forms, in three families: the winner's forcing
    of a thunk shared at entry (`ThunkForceShared.ownRunWithW`,
    `ownRunW`, `ownRunPrivateW`, `ownRunDisjointW`); the mixed path,
    whose `ShareWalk` shares the thunk before the application, which
    runs from the walk's end (`ThunkForceShared.mixedRunApplyWithW`,
    `mixedRunApplyW`, `mixedRunApplyPrivateW`,
    `mixedRunApplyDisjointW`); and the field and frame-lent forcings of
    an unshared thunk the closure's code makes shared, each from its
    `SharedWithW` root (`ThunkForce.ownRunFieldSharedWithW`,
    `ThunkForce.ownRunFieldSharedW`,
    `ThunkForce.ownRunFieldSharedDisjointW`,
    `ThunkGetAny.ownRunFieldSharedW`;
    `ThunkForce.ownRunLentSharedWithW`, `ThunkForce.ownRunLentSharedW`,
    `ThunkForce.ownRunLentSharedDisjointW`,
    `ThunkGetAny.ownRunLentSharedW`).
    So does `ThunkForceShared.winnerRun_markedW` (in `MarkPublish.lean`),
    whose marking's root is a live object, and which derives the
    marking's `hpub` as well (the root unshared at the marking's start
    and shared at its idle end, `Discipline.reach_shared`);
    `ThunkForceShared.ownRunWithW` and `ThunkForceShared.ownRunW` (in
    `OwnForceMixed.lean`) also drop the equality `v.mine = u₀.mine` from
    their marking callbacks (`ThunkForceShared.MarkPhase.mine_eq`).
    Their merged names are wrappers that ignore `hsc`, but for
    `ThunkForceShared.ownRunWith`, `ThunkForceShared.ownRun` and
    `ThunkForceShared.winnerRun_marked`, which keep their own proofs in
    `OwnForceShared.lean` (their canonical forms are downstream), each
    merged statement unchanged. `ForceDomW` is strictly weaker on an
    arbitrary state (`tests/LeanObjectModelTests/ForceWord.lean`,
    `forceDom_not_of_W`). Five helpers handed a supplied run (and, for
    `ownRunAt` and `shareThenWin`, a bare `Apply1` outcome) but no
    `ApplyDom`, so no code's legality, keep `hsc` as a real premise
    (`ThunkForceShared.winnerRun`, `ThunkForceShared.ownRunAt`,
    `ThunkForceShared.mixedRun`, `ThunkForceShared.mixedRunAt`,
    `ThunkForceShared.shareThenWin`). Non-vacuity
    (`tests/LeanObjectModelTests/OwnForce.lean`): an unforced thunk
    whose exclusive closure's code returns its scalar argument with no
    step (its sequential contract met, `CodeLiftsAt`, and so its
    contract among other threads, `CodeLiftsAt.iLiftsAt`),
    every premise of `ForceDom` discharged, the thunk left holding the
    value and the closure freed, through `ThunkForce.ownRun` and
    `ThunkGetOwn.ownRun`; an unforced thunk whose closure's code
    returns a heap object the closure captures, its reference moving
    into the thunk and, through `ThunkGetOwn.ownRun`, a second one the
    call's, with a string the caller holds protected beside the thunk
    and read after the forcing through the run's own bytes
    (`GRun.valueAt_owned_run`); the owned get of a forced thunk, the value's count
    incremented and its reference the call's; and, with a nonempty
    protected remainder, the claim admitting a closure capturing a
    protected multi-threaded object (which the rule over every slot
    rejected before HKEEP) and the increment's rejection of a protected
    single-threaded value; and a thunk at an overflowed single-threaded count
    (`LEAN_RC_STUCK_ST`) forced the same way, its count kept. The scope
    is exactly `lean_thunk_get_core`'s `is_unshared` branch (a positive
    count, or one at or below `LEAN_RC_STUCK_ST`): it skips `mark_mt`,
    and no other thread can see `m_value`. The shared path is the next
    entry.
  - Forcing a shared thunk among other threads (F2;
    `LeanObjectModel/OwnForceShared.lean`, theorems and the derived
    `ThunkForceShared.Outcome`; trusted changes in `RelySteps.lean`:
    `StableReach` for `Discipline.retained`, `EnvStep.write` admitting
    another thread's claim or publication of a shared thunk the caller
    retains, what it publishes there shared throughout, the own step
    `OwnStepM.thunk`, `InPlaceStep`'s lent shared thunk's slot write,
    and `PendingOp.OK`'s `GState.NoClosureLender`: no acquisition in
    flight borrows through an unforced thunk's `m_closure`, which the
    runtime reads only in the exchange, so the call's own claim and
    store keep every lender, `GState.PendingWF.not_slotWrite`). `lean_thunk_get_core`'s `!is_unshared`
    path (a multi-threaded count above `LEAN_RC_STUCK_ST`, or a
    persistent one): the winner (`ThunkForceShared.winnerRun`) protects
    the thunk from its claim (`Discipline.protect`: an idle call's
    discipline for `Q` is one for `Q` and `t`, asked only that the
    frame holds `t` and that it is shared, no ledger premise) and runs, in
    the runtime's order, the atomic exchange (`OwnStepM.thunkClaimShared`),
    a run of the call with the thunk protected (the application,
    `ApplyAux.nestRun`, and the result's `lean_mark_mt` by the call's own
    marking, `ThunkForceShared.winnerRun_marked` with
    `MarkMtCall.realize_ret`'s `MarkMtCall.Ret` for the result as the
    marking's root; `ThunkForceShared.ownRun` derives the application
    from the closure's contract, `Apply1` in `ApplyDom`, and takes the
    result's marking, `ThunkForceShared.MarkPhase` (none for a scalar or
    shared result, or the call's own marking rooted at it, other threads'
    steps alone before and after it), as its premise `hmark`;
    `ThunkForceShared.ownRunPrivate` derives that marking at the
    application's end instead (A3d-1b, below); `ThunkForceShared.ownRunAt` takes the marking at the
    application end a client built. Toward deriving it
    (A3d-1): `ApplyDom` now carries a continuation `P`, asked at the
    application's actual end (`ApplyEnd` for the scalar and `fix_args`
    arms, the code's lifted end resumed for a saturated call) and
    concluded by `ApplyAux.nestRun` (the scalar and `fix_args` ends
    named as their own steps leave them, `ApplyEnd`, their skips the
    drops' `DecEachSkips` and the release's `ReleaseSkips`); `ResultPrivate`, the
    privacy side condition on the result, states that the result's
    unshared `MarkSet` is outside `Q`, not `OtherAccessible`, reached
    from no deletion or operation in flight (`GState.PendReach`) and in
    no marking's reservation; from it, with a held, live, unshared root
    in `lean_mark_mt`'s domain, the call's own start of the marking is
    an own step (`OwnStep.markStart_of_private`; tested through
    `ApplyAux.nestRun`'s continuation at `OwnForceSharedFresh`'s
    application end, `MarkPrivate.lean`). The discipline now carries
    the shared closure invariant as its field `sharedClosed`
    (`GState.SharedClosed`: a shared object off the deletion list and
    unmarked has owning edges, its `stale` entries excluded, only to
    shared objects), preserved by every step (`EnvStep.sharedClosed`,
    `OwnStepM.sharedClosed`, from `markedShared`; `Discipline.step`
    takes it as a premise), and the thread-local invariant as its field
    `threadLocal` (THREADLOCAL, `RunState.ThreadLocal`: an unshared
    object the call reaches, `CallAccessible`, is reached by no other
    reference of the threads, `Accessible`, and by no deletion), preserved
    by every step (`OwnWalk.threadLocal`, `OwnStepM.threadLocal`,
    `OtherStepP.threadLocal`: by induction on the call's owning path,
    an unshared predecessor being the thread's alone and so unchanged by
    another thread's step, a shared one marked, `SharedClosed`, and so
    the call's own marking's, which another thread's step leaves;
    `Discipline.step` and `DisciplineP.step` take it as a premise
    `htl`; fixtures discharge it by a decidable reach check on a finite
    heap, `RunState.threadLocal_of_ofList`; `ThreadLocal.lean`: not
    implied by the rest, over `Accessible` rather than `OtherAccessible`,
    a shared object outside its scope). The forward solo completion
    (`MarkSolo.lean`): from such a state, the call's iterations alone
    (`OwnStep.markSolo_iter`, each a `MarkSplit.step` of the call's
    record, the sequential walk's, which has a successful run to an
    empty worklist, growth requests met, since every object the walk
    reaches is reachable from the call's references (`CallAccessible`),
    so has no `stale` slot and refers only to allocated objects,
    `markRun_terminates_of`; it does not exclude a growth failure) and the finish (`OwnStep.markSolo_finish`)
    reach the idle state before the start (the finish erases the
    start's record) but for its view, `M`'s counts written
    (`MarkWrites`), its bytes and its ledger, reset corrections
    appended (`GRun.markSolo`); with the start, a `MarkPhase`
    (`ThunkForceShared.MarkPhase.of_private`; tested at the same
    application end, `R` multi-threaded at the finish). Beside
    `ThunkForceShared.ownRun` and `ThunkForceShared.mixedRunApply`
    (kept, their statements unchanged, `hmark` given at every
    application end), `ThunkForceShared.ownRunPrivate` and
    `ThunkForceShared.mixedRunApplyPrivate` (A3d-1b, `MarkPublish.lean`,
    the same conclusions) have no marking premise: the application's
    continuation (`ApplyDom`'s `P`) is the result's privacy
    (`ResultPrivate`), asked only at the outcome `happ` selects (the
    result at `V₂`, `rd₂`), and the marking is derived from it at the
    application's end (`ThunkForceShared.MarkPhase.of_result`): none for
    a scalar or a shared result; for an unshared one its `MarkSet` (the
    sequential walk's end, `markRun_terminates_of`, `MarkRun.complete`),
    private by `ResultPrivate`, in `lean_mark_mt`'s domain
    (`Discipline.markPre`: what the walk marks the call reaches, so it is
    laid out and not an external object), and the call's own marking
    run alone (`MarkPhase.of_private`), the result shared at the finish.
    All four are instances of one run each
    (`ThunkForceShared.ownRunWith`, `ThunkForceShared.mixedRunApplyWith`:
    any continuation, the marking given where it holds). With the
    discipline's `threadLocal` (THREADLOCAL), at an idle call whose
    references or its caller's hold the result, its `MarkSet` being none
    of `Q` suffices for `ResultPrivate` (`ResultPrivate.of_threadLocal`: the rest from `threadLocal`,
    `reserved` and `CallAccessible.visible`), and
    `ThunkForceShared.ownRunDisjoint` and
    `ThunkForceShared.mixedRunApplyDisjoint` (RESULTPRIV-SPLIT) take
    that disjointness alone as the application's continuation, beside
    the `…Private` forms, kept (tested: `MarkPrivate.lean`'s winner
    forcing, `OwnForceMixedOutcome.lean`'s mixed path). The guard on
    the continuation, `ResultPrivate` asked only at the outcome `happ`
    selects, is needed (GUARD2-TEST, realized: `OutcomeGuard.lean`,
    `OutcomeGuardMixed.lean`; an earlier sketch that no legal code could
    reach a non-private outcome missed declared globals): asking it at
    every outcome strictly strengthens the premise. A closure whose code
    declares a caller's unshared constructor `Y` a global, its one field
    an unshared object of `Q₀`, has two executions legal under the
    formal contracts, one returning `lean_box(0)`, one retaining and
    returning `Y`; the unguarded `ApplyDom` is false
    (`ApplyDom.unguarded_false`, from `ApplyAux.nestRun` at a
    non-private outcome; `ApplyDom.unguarded_false_of_field`, the
    result's `MarkSet` holding a field of `Q`), the guarded one holds, at
    the claimed state of `ownRunPrivate` and at a reachable walk finish
    of `mixedRunApplyPrivate`. The outcomes are separated by the return
    word alone; no separate need for the guard's view and byte equalities
    is shown. `ApplyDomP`'s `.exact` case asks `ILiftsAtP` (`LegalI`, then
    `ILiftsP` over each successful execution's events), whose `.own`
    case asks the call idle, `LiftStepOK` and the rest; `LiftStepOK`'s
    increment clause checks every declared global root and restricts the
    count of an object of `Q` only at the incremented object, with
    no entry-wide counterpart of `LiftEntry`'s or `LiftAt`'s `protect`
    (every object of `Q₀` the entry reads persistent). So a direct
    `ILiftsP` proof admits the second execution; `CodeLiftsAt`, asking
    `LiftEntry` of every execution with an operation, fails for the whole
    spec at that entry, and `IRun.iLifts`' `LiftAt` premise fails for
    that trace. Adequacy caveat: the second execution is legal for a
    synthetic `CodeSpec` whose `globals` names a caller's frame object
    (`CodeSpec.globals` is an address predicate; `LiftStepOK` and even
    `LiftEntry.roots` admit a caller-held global); Lean's initialized
    globals are marked persistent, and whether the contracts should
    require a declared global persistent or shared outside module
    initialization is GLOBALS-INIT's question. In
    `ownRunPrivate` and `mixedRunApplyPrivate`, what the store publishes
    is never stated as a premise (no `Publishable`; `ownRun` and
    `mixedRunApply`, kept, still take it within `hmark`): what
    a shared object the call idle holds reaches by owning edges is
    shared, unmarked and off the deletion list (`Discipline.reach_shared`,
    from `sharedClosed`, `markedHidden` and the reach's
    `CallAccessible`), at the application's end for a shared result and
    at the marking's finish for an unshared one, so the chain `R → S → T`
    with `S` alone shared (the walk marking `R` and skipping `S`) is
    excluded by the discipline itself (`chain_not_closed`). Tested: the
    winner's forcing with `F`'s allocating application, the unshared
    result marked by the derived phase (`MarkPrivate.lean`); the
    existing scalar- and shared-result forcings
    (`OwnForceSharedMore.lean`, `OwnForceSharedWinner.lean`,
    `OwnForceMixedOutcome.lean`) through both the old theorems and the
    new ones; each of
    `GState.SharedClosed`'s three exclusions needed, two at states
    reached by the model's steps (`SharedClosed.lean`)), and the publication
    (`OwnStepM.thunkValueShared`: what the result reaches shared, whoever
    holds it, the call and its caller's frame keeping aliases of an
    object already multi-threaded as in the runtime), as one run of own
    steps over `Q` less `t`;
    the thunk's null slots and shared count at the run's middle end are
    derived (`Rely`, `RelyCount.shared`: other threads' increments and
    drops of the protected thunk's count are admitted). No claims set is
    needed: while `t` is protected no other thread writes its slots
    (`EnvStep.write`, `slot`, `UpdateStep` ask `¬ Q`), a claim needs a
    closure and a publication the claim's null slots (`SlotWrite`), and
    a re-entrant waiter on a protected thunk never sees its publication
    (`ThunkForceShared.protected_unforced`). A waiter
    (`ThunkForceShared.waiterRun`, the thunk unprotected) runs the other
    threads' steps alone, one of them the winner's publication
    (`EnvStep.write`), and reads the value (`ThunkGet`), the discipline
    kept. `ThunkForceShared.Outcome` takes the two paths with their
    witnesses: the winner's claim of a shared unforced thunk as an own
    step, the closure's application by its contract, the run to its
    end, idle there, the marking phase and the store as an own step,
    composing into one run (`ThunkForceShared.Outcome.run`), or a
    waiter's start at a shared thunk whose closure is taken, kept alive
    by the caller's frame or persistent, and its other threads' steps
    alone; the value is never null. Which other thread
    publishes is not asked: `EnvStep.write` lets any other thread write
    a shared retained thunk's slots outside `Q`, an over-approximation
    of the runtime, where only the thread that exchanged the closure out
    stores the value. A thunk
    unshared at its claim stays unshared to its store under the
    protected run (`ThunkForceShared.unshared_claim_kept`: no marking
    marks a protected object), so it is `ThunkForce.ownRun`'s. The
    runtime can share it during the application (the closure's code
    reaching the thunk through a ref and spawning a task that captures
    it), and then
    re-reads `!is_unshared(t)` and marks the result. That mixed path is
    `ThunkForceShared.mixedRun`: the claim of the unshared thunk
    protected (`OwnStepM.thunkClaim`), then a run of the call among
    other threads with the thunk unprotected (its discipline's protected
    objects `Q` but `t`: a protected object no marking reserves,
    `Discipline.reserved`), in which the call's own marking may mark it,
    its frame's reference parked (`OwnStepM.walk`'s `calls`, bounded by
    `mine + hf`, #128), and the shared publication, the thunk's state at
    the store asked. Spawning a task marks the task's closure in the
    spawning thread (`lean_mark_mt`, object.cpp:1236-1262), so it is the
    call's own marking that marks the thunk. `mixedRun` composes the
    steps around a given run and is not vacuous
    (`tests/LeanObjectModelTests/OwnForceSharedMixed.lean`: the call's
    own `lean_mark_mt` of the lent thunk, three walk steps, and a
    shared closure's application, the thunk ending forced and shared,
    the marking's `MarkMtCall.Ret` realized). The mixed path's outcome
    (`LeanObjectModel/OwnForceMixed.lean`, derived definitions
    `ThunkForceShared.ShareWalk`, `ThunkForceShared.MixedOutcome`,
    `LedgerClean`): `MixedOutcome` takes its phases as `Outcome` takes
    the shared path's: the unshared claim as an own step; the call's
    own walk sharing the thunk (`ShareWalk`: a run with the thunk
    protected, then the call's own walk, its record reserving the
    thunk, the thunk unprotected for exactly the walk's span); a run
    with the thunk protected again to the application's end, holding
    the result; the result's marking (`MarkPhase`); and the store on
    the shared path as an own step. The phases are one run
    (`MixedOutcome.run`, through `OtherStep.mono`: another thread's
    step for more protected objects is one for fewer). This composes
    phases; it does not verify the closure's execution: the runs
    before and after the walk are any runs, so the runtime's order
    (the code sharing the thunk part way through the application) is
    an instance when both segments are modelled runs (not when the
    walk is `lean_st_ref_swap`'s on a shared ref, whose swap is not an
    own step of the model), but nothing ties those runs to one application of the
    closure returning the result. `ThunkForceShared.mixedRunAt` derives the outcome and
    ends in the discipline for `Q`. What `mixedRun` asked at the store
    (both slots null, a shared count) is derived: at the walk's finish
    the thunk is shared (`MarkMtCall.Ret`, `isUnshared_markMtRc`), its
    body kept, and protected again (`ShareWalk.protect`: no separate
    ledger premise is needed since PROTECT0, the frame holding the
    thunk and the call idle at the finish). The walk's ledger facts stay proved and public
    (an object of the walk's `MarkSet` clean at the walk's start, at a
    starting count the walk does not reset, stays clean through it,
    from the start step's lemma, `GRun.ledgerClean` for the segment
    between the start and the finish, after `MarkMtCall.Inv` is
    established, and the finish step's; another thread's step keeps a call-reserved
    object's heap entry, so records no reset of it,
    `EnvStep.reset_back_kept`, and records skipped increments only at
    frozen counts, `SkipsUntracked`), but
    `ShareWalk.protect` no longer uses them.
    `ThunkForceShared.mixedRunApply` has the closure's application by
    its contract (`ApplyAux.nestRun`) of whatever object is at the
    closure's address after the walk (a walk's prefix may replace the
    claimed closure), wholly after the walk, an order
    the runtime does not take (`lean_thunk_get_core` runs no walk
    between the exchange and `lean_apply_1`). The result's marking
    keeps the call's references (`MarkPhase.mine_eq`). A call that
    shares a lent unshared thunk itself, then forces it, is a
    shared-path winner (`ThunkForceShared.shareThenWin`: the walk, a
    run with the thunk protected, then `ownRunAt`'s `Outcome`).
    Non-vacuity: `tests/LeanObjectModelTests/OwnForceMixedOutcome.lean`.
    On this frame-lent mixed construction the walk is taken
    separately and the application starts at the walk's end, so the
    closure's own code sharing its thunk during the application (e.g.
    via an IO.Ref set, `lean_st_ref_swap` marking what it stores before
    swapping it in) is not one of its runs. Code contracts do admit
    marking (`ILiftsP`'s `.mark` arm), and the call's exchange of a
    shared ref is an own step (`OwnStepM.refx`, SC-1, below). Real
    runtime runs do escape the contract-derived mixed forms
    (`mixedRunApply` and its family): a code whose walk's root it
    allocates inside the application, or whose return depends on what
    the walk shares (FORCE-ORDER's assessment). They are lifted in the
    runtime's order from the closure's contract applied at the claim,
    its selected outcome a sequential execution of the contract
    (`Apply1`, `CodeSpec.Exec`; an outcome only among other threads,
    `CodeSpec.ExecI`, is not lifted by it), its run lifted among other
    threads' steps, the frame-lent thunk unprotected (FORCE-ORDER,
    `OwnForceLent.lean`: `ThunkForce.ownRunLentShared`, the code's
    marking a marking segment of its lifted run, at an outcome whose
    result's marking reserves nothing protected, `ResultPrivate`, as
    for `ThunkForce.ownRunFieldShared`: a return of an unshared object
    of `Q` after the code shared the thunk is not lifted under the
    unchanged policy, the discipline forbidding a protected object's
    reservation; and
    `ThunkForce.ownRunLent` for a return leaving the thunk unshared, the
    claim and store `OwnStepM.thunkClaimLent`,
    `OwnStepM.thunkValueLent`; tests
    `tests/LeanObjectModelTests/OwnForceLent.lean`: the walk's root
    allocated and returned, a distinct unshared result the forcing
    marks, the ref escape itself, `p := ctor [t]`
    marked and stored into a captured multi-threaded ref, `t` returned,
    and an exclusive capture updated in place before the walk that
    shares it, the ref exchange's obligations from
    `tests/LeanObjectModelTests/RefSwapSupport.lean`, shared with
    `ApplyRefSetWalk.lean`). For a thunk borrowed from a
    field the code's own sharing is proved (REFST-BORROW-FORCE,
    `ThunkForce.ownRunFieldShared`: the code's marking a marking
    segment of its lifted run). A spawned
    task's sharing is outside the model: PLAN.md's
    `lean_apply_*`/`lean_task_get` row covers tasks only when already
    completed. Another thread's marking does not reach a lent
    unshared thunk: protected, it is not `OtherAccessible`
    (`Discipline.owned`); unprotected, the frame makes it visible
    (`OtherStep.newReserved`) and another thread leaves a held unshared
    object as it is (`OtherStep.notHeld`). A caller's loan
    (`LoanLive`) of a shared object may end at a publication
    (`TRun.loanOutcome`'s third ending, `OwnStepPublishes`: a shared
    thunk's write whose consumed reference reaches it); one of an
    unshared object never does (`TRun.loan_kept`, `TRun.nestKept` ask
    it unshared), and one of a shared object is kept or so ended
    (`TRun.loan_kept_or_published`, `TRun.nestKept_or_published`, no
    unshared premise: what `loan_kept` and `nestKept` gave a shared
    loan before shared thunks, every run without such a write keeping
    it). `StableReach` drops every thunk's closure slot, so a
    multi-threaded object a caller retains only through an unforced
    thunk's closure cannot be protected (`Discipline.retained`), even
    when the thunk is unshared or protected: a restriction on the
    protected objects a client chooses, not on the runs covered. A closure
    whose code forces again the thunk it is forcing has no end in the
    runtime, as for the single-threaded path. The other threads' newly reaching the
    published graph is accounted (`OwnStepPublishes`: `OwnStepM.accessible_back`,
    `otherAccessible_back`, `delAccess_back`). Non-vacuity
    (`tests/LeanObjectModelTests/OwnForceSharedWinner.lean`,
    `OwnForceShared.lean`): a winner on a thunk at `-2`, protected by
    `Discipline.protect` from a discipline protecting nothing, its run
    holding another thread's increment and drop of the protected
    thunk's count (`-2 → -3 → -2`) and the application of a
    multi-threaded closure (count `-2`, its release nonexclusive)
    returning the multi-threaded object it captures, published, through
    `winnerRun` and through `ownRun` from the closure's contract (its
    marking phase empty: a shared result), with its `Outcome`; a winner
    returning a scalar from a multi-threaded closure the same way
    (`OwnForceSharedMore.lean`); a waiter's run from a thunk another
    thread claimed, through its publication, read through `waiterRun`,
    with its `Outcome`; another thread's claim of a thunk the caller
    retains, its discipline's `retained` a `StableReach`; and the
    guards' rejections: a scalar result publishes nothing, a published
    graph holding an unshared object, at its root or below a shared
    one, fails the publication premise, an object reached only through
    a closure slot is `Retained` but not `StableReach`, another thread's
    claim and publication of a protected thunk are no `OtherStep`, and a
    waiter on a protected claimed thunk never sees a value
    (`protected_unforced`).
  - Another thread's swap of a shared ref the caller retains (SC-1,
    interference side; trusted `RetPolicy`, `RetPolicy.Keeps`,
    `RefSwapOK`, `EnvStep.write`'s third case). The ref is at a shared
    count. What is stored is shared and unmarked. Each level keeps what
    it retains: the caller's `(Q, hf)` and each suspended caller's, in
    the retention policy that indexes `EnvStep`/`OtherStep` and the own steps `OwnStepM`/`OwnStep`. So a swap
    that takes out one path to a protected object while another path
    retains it is admitted. Unless the word is kept, no acquisition in
    flight borrows through the slot. `OtherStep.frame` gains the case,
    and `OtherStep.discipline` keeps `Discipline.retained`. A callee's
    policy is its caller's level consed onto its caller's
    (`OtherStep.resume`, `GRun.resume`, `TRun.resume` and the `nest`
    forms). Tests (`tests/LeanObjectModelTests/RelySteps.lean`):
    - `RefSwapRetained`: a `Ref.set` on a retained ref, as an
      `OtherStep` that keeps the discipline;
    - `OnlyPath`: the only path to the protected box is cut, so the
      swap is not `RefSwapOK`;
    - `TwoPaths`: another path retains the box, so the swap is
      `RefSwapOK`.
    The call's own exchange is `OwnStepM.refx` (SC-1), under the same
    `RefSwapOK`, with no get window open on the ref (`OwnRefx.noWin`).
    OWN-TAKEPUT + STREF-own: the exchange is labelled by its helper
    (`RefOp`: swap, set as a swap, take or put; `CallEvent.refSwap k x t`),
    its words the helper's (`RefOp.Words`: a put fills a null slot; a
    single-threaded full-slot put is projected as a take, the call's drop
    and a put, REFST-PUTFULL; on the atomic path an empty slot is the
    put's precondition, REFST-PUTFULL-MT), on the path its count
    takes (`RefSwapPath`), and `RefSwapOK`, `SlotWriteGuard` and
    `InPlaceStep` take the atomic path at `rc ≤ 0`, a stuck
    single-threaded ref included. A put's no-window premise is the lift's
    (`RefSwapEffect.ownStepPut`; `ILiftsP`'s and `IRestartsP`'s refSwap
    clauses, `k = .put → …`, asking nothing of a swap or take),
    forced by `GetWindow.put_not_ownRefx`; `OwnFacts.move` carries
    `noWin` beside `RefSwapOK` for `OwnFacts.pendKept`.
    REFSWAP-PENDWALK: no operation in flight lends through a ref
    (`GState.NoRefLender`, asked by `PendStep.begin` and `getOpen` and
    kept in `PendingOp.OK`; the runtime acquires through a ref's slot
    only in `lean_st_ref_get`, which exchanges it on a shared ref,
    io.cpp:1531-1546, and on a single-threaded one reads and increments
    it with no other thread reaching the ref, io.cpp:1548-1553, an
    `EnvPrim` increment, a stale pass `staleCheck`'s; foreign code must
    keep to the helpers), so the discipline gives `RefSwapOK`'s clause on operations in
    flight at every ref (`DisciplineP.refSwap_notLender`). Before it the
    rely admitted a begin lending through a shared ref's slot, after
    which no exchange changing the ref's word is `RefSwapOK`
    (`MarkEvent.lean`'s `SwapLender`).
  - The run index `P` beside `Ψ` (SC-2, the other threads' side;
    trusted `EnvStepP`, `OtherStepP`, `DisciplineP`, `SharedWrite`).
    Another thread may write a slot of a shared object of `Q ∩ P`, or
    open a get window on one: the premises `¬ Q x` of `EnvStep.write`,
    of `EnvStep.pending`'s windows and of `Discipline.winNotQ` become
    `Q x → P x`, while `Ψ`, `RefSwapOK` and the retention and count rules
    stay over the whole of `Q`. `EnvStep`, `OtherStep` and `Discipline`
    are the abbreviations at `P = ⊥`, every merged statement unchanged
    by `P` (in PR (2), the pre-`P` definitions kept verbatim and proved
    equivalent, and the re-derived `OtherStep.frame`,
    `OtherStep.discipline` and `Discipline.step` checked at their merged
    types, `tests/LeanObjectModelTests/EnvStepP.lean`; since PR (3)'s
    relaxation of `Discipline.reserved` and `markedHidden`, the old
    discipline implies the new one, `discipline_of_old`, and
    `Discipline.step` is checked at its relaxed premises). `OtherStepP.frame`: an
    object of `Q ∩ P` has its count moved (`CountMove`) or a
    `SharedWrite` (header kept, a shared object, a ref's word any word,
    null included); `OtherStepP.discipline`: a `Rely` step on `Q \ P`
    into `DisciplineP Q P`, liveness, retention and counts on the whole
    of `Q` (its `RelyCount` for every object of `Q` at a negative count
    returned). `DisciplineP.step` takes its premise on `Q \ Q₀` factored:
    each such object present after the step, and retained stably
    (`StableReach`) if its count turns negative there (`Discipline.step`
    derives it from the caller's reference, `0 < hf a`). Non-vacuity: another thread's claim of
    a protected shared thunk is an `OtherStepP` at `P` its address and
    no `OtherStep` (`EnvStepP.lean`, `NonVacuous`); another thread's
    opening of a get window on a protected ref in `P` is an `OtherStepP`
    into the discipline at `P`, the box its slot held retained through
    the window, while no discipline at `⊥` protects the ref with the window
    open (`NonVacuousWindow`).
  - The call's own marking of a lent object, and the lift at `(Q₀, Q, P)`
    (SC-2's combined PR; trusted `OwnStepM.walk`, `Discipline`'s
    `reserved` and `markedHidden`, `LentMark`, `LentStep`, `LentRun`,
    `SharedStep`, `SharedRun`, and `MarkSegmentP`, `MarkFailSegmentP`,
    `ILiftsP`, `IEnvStepsP`, `ILiftTraceP`, `IRestartsP`, `CodeRunsAtP`,
    `CodeLiftsAtP`, `ILiftsAtP`, `ApplyEndP`, `ApplyDomP`, and in
    `ApplyI.lean` `ApplyGapTraceP`, `ApplyGapTakeP`, `ApplyGapCloseP`,
    `ApplyCodePathP`, `ApplyReadyP`, `ApplyEnvStepsP`, `ApplyDomIP`, the
    old names their instances at `P = ⊥`; the `ApplyI.lean` ones at their
    merged types and bodies, while `MarkSegment`, `MarkFailSegment` and
    `IEnvSteps` gain `Q₀`; each file restates under the `P` namespaces its
    merged lemmas used with dot notation on these, so dot names resolve
    on a hypothesis of either form). The call's own walk checks its own
    steps' `Q₀` (`MarkSplit A Q₀`), so it may reserve and mark an object
    of `Q \ Q₀` the caller lends it; the discipline asks `¬ Q` only of
    what the call does not reserve (the old discipline implies the new,
    `discipline_of_old`). `GRun.callMut`, `GRun.nestInPlace` and
    `ApplyAux.nestRunMutLent` relate each lent object by a `LentRun`
    (`InPlaceStep`s and `LentMark`, the count written to `markMtRc`'s),
    `DisciplineP.step` and `OwnWalk.discipline_mut` admitting the lent
    mark beside `CountMove`; `ApplyAux.nestKeptLent` and
    `nestKeptLent_or_published` are about an object of `Q₀`
    (`TRun.reserved_notQ₀`: no state of the run reserves one). These
    Lent forms are the general ones. `ApplyAux.nestRunMut`, `nestKept`
    and `nestKept_or_published` keep their merged statements
    (`type_of%`-checked in `tests/LeanObjectModelTests/OwnApply.lean`),
    proved over the idle-call witness: the application's run is one of
    own steps between idle states (`ApplyAux.nestRunIdle`, through the
    `…Idle` forms of the phase runs, `GRun.callMutIdle`), where the call
    reserves nothing, so no own walk marks a lent object and its run is
    an `InPlaceRun`. They take `CodeSpecs.OpsOnly` (S2, a permanent
    premise: a code that marks a lent object refutes each,
    `tests/LeanObjectModelTests/LentMark.lean`'s `nestKept_marking_false`,
    `nestRunMut_marking_false`, `nestKept_or_published_marking_false`);
    the Lent forms are the general ones.
    The lift's definitions take `P`, the mark segments' own steps
    `OwnStepM A Ψ Q₀ Q` (`MarkSegment.ret`, `.iRun`,
    `MarkFailSegment.permitted` given `Q₀ ⊆ Q` and the frame's references
    on `Q \ Q₀`), and `MarkSegment.solo`: the call's own marking of a
    private object, run alone, is a segment, its ledger the start's with
    reset corrections appended; since MARKFAIL-TESTS those
    corrections are pinned, under new names, to the ones
    `markResetLedger` gives at the start for the walk's marks, in its
    order (`MarkSegment.soloK`, `GRun.markSoloRunK`, through
    `OwnStepM.markSolo_iterK`, the iteration with the ledger so pinned
    before and after it, a later mark's correction the start's,
    `markResetLedger_markRc_append`; `MarkSegment.solo`,
    `GRun.markSoloRun`, `OwnStepM.markSolo_iter` and
    `MarkSegment.soloRun` keep their statements, reset corrections only;
    tested at `LentMark`'s stuck `zX`, its one reset entry). Every lift theorem is proved
    at a general `P` under a `P` name (SC-2P (2): `IRun.iLiftsP`,
    `ILiftsP.fin`, `.trace`, `.run`, `ILiftTraceP.grun`,
    `MarkSegmentP.ret`, `.iRun`, `MarkFailSegmentP.permitted`, and the
    own-step helpers they use), the merged names their instances at
    `P = ⊥`; `IRun.runMutP` composes the lift with `GRun.callMutP_lent`
    (`ILiftTraceP.frameMut` at a lifted run already taken),
    closing the client's assumption on a lent ref the code exchanges
    (docs/TRUST.md, `ApplyDom`'s row) at the lift: with the ref in `P`
    the other threads may write it, and the lifted run relates it by a
    `LentRun`, as it relates a lent object outside `P` (an
    object-level relation: another thread's write of a shared lent
    object is an `InPlaceStep` of it, `SharedWrite.inPlaceStep`,
    `SharedRun.lentRun`, whichever thread holds the references it
    takes), and each object of `Q₀ ∩ P` by a `SharedRun`
    (`tests/LeanObjectModelTests/LiftP.lean`: another thread's exchange
    of a lent ref in `P`, alone and after the code's own exchange of it,
    lifted at `P` and not at `⊥`; of a ref of `Q₀ ∩ P`, a body change no
    `Rely` step makes). The code contract at `P` is proved (SC-2P (3)):
    `ILiftsAtP.codeRunsAt` derives `CodeRunsAtP` from `ILiftsAtP`,
    `CodeRunsAtP.run` gives, where the execution's events meet the
    full lift-existence premise `IEnvStepsP`, recursive along the
    events from the states they lift to (an other threads' step at `P`
    for each `env` event, a mark segment for each `mark` event, the rest
    after every skip list of each `own` event and from each `refSwap`
    event's lifted successor), the code's run along some lifted run of
    those events, not necessarily through the steps `hE` names, and
    `CodeRunsAtP.runMut` its frame given `Q₀ ⊆ Q` and a reference in the
    callee's frame to each object of `Q \ Q₀` (`GRun.callMutP_lent`); a callee's run at its caller's `P` is the
    caller's when each lent object has a reference in the caller's
    frame (`OtherStepP.resume`, `DisciplineP.callee`, `TRun.nestP`,
    `GRun.nestAboveP`), and framed at the caller's frame then
    (`GRun.nestInPlaceP`); one lent only through a reference the caller
    keeps over the call needs `TRun.nestFromP`, the run alone from a
    callee-entry discipline (`DisciplineP.callee`'s when the protected
    set is unchanged); the generalised
    theorems' old names are their instances at `Pw = ⊥`, and the two
    frame results (`CodeRunsAtP.runMut`, `GRun.nestInPlaceP`) are new,
    with no `⊥` counterpart stating the discipline at the end
    (`tests/LeanObjectModelTests/CodeRunP.lean`: a code whose contract
    among other threads is another thread's write of a ref, the code's
    run relating it by a `SharedRun` to a body no `Rely` step reaches
    with the ref in `Q₀ ∩ P` and by a `LentRun` with it lent; the same
    write as a callee's step at the pushed policy, resumed and nested,
    at the caller's frame and at a distinct caller frame, the ref
    protected and lent; `ILiftsAtP.codeRunIdle` at `P` with an own
    step, the call's drop of a ref of `P`, from an entry with another
    thread's get window open on it, of the discipline at `P` and of
    none at `⊥` for the same `Q`, and from one with it single-threaded
    at count 2, the drop's domain, so the contract, holding with it lent
    and failing with it protected;
    and the `⊥` uses of the redefined dot names). The application at `P` is APPLYI-P's. SC-2P's run frame and publication
    are proved: `GRun.callMutP`, the call among other threads at a run
    index `P`, relates each object of `Q \ Q₀` outside `P` by a
    `LentRun` and each of `Q ∩ P` by a `SharedRun` (`GRun.callMut` its
    instance at `P = ⊥`, over the own-step discipline at general `P`,
    `OwnStepM.discipline_mut`); `TRun.lentUntilPublished` cuts a lent
    object's run at the call's publication of it, a `LentRun` before and
    a `SharedRun` after, given that the other threads' steps before it
    keep its body (`_of`: or are `LentStep`s of it; `_unreached`: derived
    of an object beyond their reach; `_trace`: at a position of a traced
    run). Non-vacuity in `tests/LeanObjectModelTests/LentPublished.lean`:
    a window opened by another thread holding a lent shared ref, before
    the call publishes it (the premise is needed), and a publication into
    a shared thunk followed by a window opened through it. Non-vacuity (`tests/LeanObjectModelTests/LentMark.lean`):
    on a single-threaded object the caller lends (count 2, one reference
    each), the call's own marking is a segment, after which the caller
    sees a `LentRun` and no `InPlaceRun`; with the object in `Q₀` there is
    no segment; mid-walk, the call-reserved lent object is in the
    discipline, and no other thread's step reserves it; `IRun.iLifts`
    lifts `[mark]` at `Q₀ ≠ Q`; a callee passed the caller's reference
    marks the object, and the resumed run gives the caller the `LentRun`
    (`GRun.nestInPlace`); a stuck single-threaded count is marked
    `LEAN_RC_STICKY`, a `LentRun` whose count change is no `CountMove`
    and no `RelyCount` (`DisciplineP.step`'s third case), the end in the
    discipline; and a lent single-threaded ref, once marked, is exchanged
    by the call's own `refx` step, a `LentRun` across both, while no
    `UpdateStep` applies to it. In `tests/LeanObjectModelTests/OwnApply.lean`
    the call's own marking of `yX` (in `xQ \ xQ₀`) gives a `LentRun`,
    where the merged proof route (an `InPlaceRun` for every own step)
    fails; the idle-call witness restores the merged statements.
    APPLYI-P (after SC-2P): proofs at P ≠ ⊥ for the interleaved
    application (ApplyAuxI/ApplyI/ApplyDomIP and A3d-3b's stepped
    forms); no trusted changes.
  - `r.get`'s null window (GETWIN-1; trusted definitions
    `PendingOp.refGet`, `PendingOp.getWord?`, `GState.getWin`,
    `GState.winCount`, `ObjBody.refill`, `GState.logHeap`, `LRetained`,
    `PendingOp.keptAt`, `PendingOp.winParked`, `GState.winHeld`,
    `PendStep.getOpen`/`getInc`/`getClose`, `Discipline.winNotQ`, and
    premises on `EnvStep.write` and `EnvStep.pending`, `OtherStep.notPending`'s
    credit, `GState.PendKept`'s non-persistence clause; `LiftEntry.noWindow` and
    `LiftAt.noWindow` until NOWIN): another thread's `lean_st_ref_get`
    (io.cpp:1527-1555) on a ref at a shared count, multi-threaded or
    persistent (PREF: a module initializer's global ref included; a
    getter that reaches a persistent global directly lends it through
    itself, `Lender.persistent []`, parking nothing), as an
    operation in flight, its window between the exchange with null and the
    store back, its receiver lent as an acquisition's object is (`Lender`:
    parked, or a borrowed receiver through owning slots) or, a persistent
    receiver reached directly, by itself, parking nothing
    (`Lender.WinOK`). Retention (`StableReach`,
    `LRetained`, `UpdateKeeps`, `UpdateKeepQ`) reads the heap with each window's
    ref refilled (`GState.logHeap`), so a path through the ref survives
    the window; `OtherStep.discipline` and the own steps keep the
    discipline through the window's steps (`PendStep.logBody`,
    `PendStep.pendWF`, `PendStep.pendingEdges`). The call's own get of a
    shared ref is its own step since GETWIN-2 (`OwnStepS.get`, `OwnGet`):
    the open window is `RunState.callWin`, its record lent by the call
    (`Lender.call`) or a persistent object (`Lender.persistent`,
    `RunState.CallLoan`), and an own step with the window open at either
    end is the call's get, whose exchanges open and close it: every other
    own step, the call's release and deletion steps included, runs with
    it closed (the `OwnStepS` arms' `callWin` frame and `noWin`, as
    `OwnRel`'s and `DelOwnFrame`'s; io.cpp:1531-1547 at the pin). Excluded: other threads' gets of a
    protected ref (QREF), and the call's own get of a protected ref
    (`OwnGet.notQ`) or of a stuck unshared one (`PendStepX.getOpen`'s
    `isUnshared` premise), GETWIN's remaining slices. A call's lift (`LiftEntry`,
    `LiftAt`, the lift theorems) asks nothing of other threads' windows
    since NOWIN: an own operation lifts with an unrelated window open, and
    `IRestartsP`'s restart clauses admit one (no clause of `LiftStepOK`
    reads retention since KEEPS). A ref with a window open cannot be
    protected: `Discipline.protect` and `protect_nonzero` take a forced
    premise that none is open on the object they protect (discharged in
    `ShareWalk.protect` from the thunk's body, `PendingWF.noWindow_of_body`;
    `GetWindow.protect_forced`). `getOpen` asks nothing of the word it
    saves (its premise that the word is shared is removed, a widening of
    the trusted `PendStep`): that it is shared is derived from the
    discipline's `sharedClosed` (A3d-1b) before the opening (the ref's slot
    is an owning edge of a shared ref off the deletion list with no `stale`
    entry, unmarked since the step changes it, `OtherStep.access` and
    `markedHidden`; `GState.SharedClosed.ref_word`, `PendStep.open_heap`,
    discharging `PendStep.pendWF`'s premise in `OtherStep.discipline`).
    `PendingOp.OK`'s clause on a window's word stays: while the window is
    open the ref's slot is null, so the closure, read on the heap, says
    nothing of the word, and the clause is what carries it (kept by
    `shared_fwd`, the word held by the window). Tests:
    `tests/LeanObjectModelTests/GetWindow.lean` (`s_word_shared`,
    `open_step`, `w_pendWF`; through `OtherStep.discipline` on a
    disciplined fixture with encoded bytes, `otherD`, `discD'`).
  - A get window's increment split (OPSPLIT 2; trusted definitions
    `WinPhase`, `PendingOp.refGet`'s phase, `PendingOp.parked`,
    `PendingOp.acquires`, `PendingOp.winParked`, `PendingOp.OK`,
    `PendingOp.getWord?`, `PendStep.getCheck`/`getCommit`/`getSkip`,
    `getClose`'s phase, `OtherStepP.notPending`'s credit; device
    `GState.SkipsBounded`): `lean_st_ref_get`'s `lean_inc_ref` of the
    word it saves, split at its relaxed test. `getCheck` is the test
    passing (it read a count above `LEAN_RC_STICKY`, possibly stale), at
    a state's count above `LEAN_RC_STUCK_ST` (the window `checked`, its
    word an object, `PendingOp.OK`,
    one `incPending` entry, an acquisition, `PendingOp.acquires`, so
    `PendingWF.ledger` keeps its statement); `getCommit` is the add at
    the count the state then holds, `rc - 1` above `LEAN_RC_STUCK_ST`;
    `getSkip` is the test finding the count frozen, at a count its
    releases in flight leave at `LEAN_RC_STICKY_DROP` or below; `getInc`
    stays, the whole increment at the current count. A checked window
    parks only the saved word (parking 2 there fails `notPending` at the
    commit, `GetSplit.old_parking_fails`), and `notPending` credits the
    commit's spent `incPending` entry (`GetSplit.commit_notPending`; the
    old credit fails it, `old_credit_fails`). RELAXRF for a get's
    increment is closed: a stale test that passed
    is a `getCheck` whose `getCommit` lands at the count it finds, a
    frozen one included, the guard `LEAN_RC_STUCK_ST < rc - 1` deciding
    (`GetSplit.commitA`, `commit_guard_stuck`), with `FrozenBound`,
    `KeepsBound`, `KeepsSum` and `LedgerWF` holding across it
    (`frozenBound_T`, `keeps_T`, `ledgerWF_T`; `PendStep.keepsBound`,
    `PendStep.keepsSum`); a stale skip at a count a release has since
    raised above `LEAN_RC_STICKY` is a `getSkip` (`GetSplit.skipS`), its
    skip bounded with its releases in flight (`GState.SkipsBounded`,
    `PendStep.ledger`, `EnvStepP.ledger`, `skip_bounded`), so the
    ledger stays well formed (`GState.LedgerWF.step_bounded`,
    `EnvStepP.ledgerWF`; `ledgerWF_S`). `GState.LedgerWF`,
    `LedgerWF.bound`, `LedgerWF.undercount` and `GState.LedgerWF.step`
    (skips at `LEAN_RC_STICKY` or below, now a corollary of
    `step_bounded`) keep their statements. Statements that change:
    `PendStep.ledger`'s and `EnvStepP.ledger`'s/`EnvStep.ledger`'s
    skip conjunct (`SkipsUntracked` to `GState.SkipsBounded`, forced:
    `GetSplit.skip_not_untracked`), `PendStep.winHeld_up` and
    `EnvStepP.winCredit`/`EnvStep.winCredit` (the `incPending` count
    `=` to `≤`, forced: `winHeld_up_needs_le`),
    `EnvStepP.winCredit_zero`/`EnvStep.winCredit_zero` (over the new
    credit), `PendStep.pendingEdges` (its root premise over the new
    credit), `GState.PendingWF.acquire_of_pending` (a checked window
    disjunct, forced: `acquire_of_pending_needs_window`), and
    `LedgerStep.negSrcless_back`/`LedgerStepD.negSrcless_back` (the
    skip premise relaxed to `LEAN_RC_STICKY_DROP`, a strengthening).
    GET-COMMIT-GUARD (done; owner: GETWIN): `getCommit`'s guard
    `LEAN_RC_STUCK_ST < rc - 1`, which the runtime does not test again
    after `lean_is_unstuck_mt` (lean.h:733-737), holds at every checked
    window under the headroom premise: the global invariant, the pending
    records and `Headroom` give it (`GState.checkedGet_guard`,
    `LeanObjectModel/GetCommitGuard.lean`; at a multi-threaded count its
    pending increment is one the bound charges, at a persistent one the
    guard is arithmetic and `getCommit`'s `rc < 0` still excludes the
    commit). Decided: keep the guard rather than widen
    `getCommit`, because a commit at `LEAN_RC_STUCK_ST + 1` would leave the
    count unshared, outside `MtMove` and `GlobalCount.commitInc_mt`.
    Without the premise the guard can go stale: a fixture for the end of
    a run in which 4095 other threads pass a maximal increment's test
    after the get's and land (not a replay of it; the run's extra
    references folded into a synthetic correction) meets the global
    invariant and the records, its window checked, and no `PendStepX`
    commits it, but breaks `Headroom`
    (`tests/LeanObjectModelTests/GetCommitGuard.lean`: `crowd`; the
    guard derived at the bound's least count, `guard_p`, and the commit
    a step there, `commit_p`). The lemma rests on the `Headroom` premise,
    whose run-level justification is the open workload-bound question
    (HEADROOM-INV). `getCheck`'s band stays wider than the runtime's
    test on purpose, for a read, modelled as relaxed, of an older,
    unfrozen value
    (`GetSplit.checkFrozen`; commented at `PendStepX.getCheck`).
    The other increments other threads make read stale counts too
    (trusted definitions `IncAdjust`, `IncAdjusts`, `EnvStale`,
    `EnvStepP.stale`, `PendStep.resolve`'s adjusted after-state,
    `PendStep.begin`'s premise; device `LedgerStepS`): another thread's
    primitive is an `EnvPrim` step at the current count, then its
    increments' counts adjusted (`EnvStale`, `IncAdjusts`, relative to
    the state before it): a stale pass makes a skip the step recorded
    the write `rc - 1` (`IncAdjust.pass`), a stale skip undoes a write
    into a `skippedInc` entry at a count its releases in flight leave at
    `LEAN_RC_STICKY_DROP` or below (`IncAdjust.skip`); a writer's
    `resolve` is adjusted the same way, and `begin` admits a count frozen
    since its test (`LEAN_RC_STUCK_ST < rc < 0`). RELAXRF is closed for
    other threads' increments: a whole `lean_inc_ref_n`'s stale pass and
    stale skip (`StaleInc.envInc_pass`, `envSkip`), a resolution's stale
    pass (`resolve_r`) and an array copy's element pass
    (`CopyF.envCopy_pass`, through `EnvPrim` alone: `Prim.copyArray` and
    `CopyArraySkips` unchanged) are steps of the relation, with the
    global invariant (`EnvStepP.inv`), the frozen bound, `LedgerWF`
    (`EnvStepP.ledger`, `GState.LedgerWF.step_bounded`), `KeepsBound`
    and `KeepsSum` (`EnvStepP.keepsBound`, `keepsSum`) across each
    (`envInc_keeps`, `envSkip_keeps`, `resolve_keeps`,
    `CopyF.envCopy_keeps`). A stale pass's guard (`LEAN_RC_STUCK_ST <
    rc - 1`) follows from `Headroom`, given the recorded checks: a `lean_inc_ref_n`
    whose relaxed test read a count above `LEAN_RC_STICKY` records its
    check (`PendingOp.staleCheck t a`, `PendStep.staleCheck`, closed by
    `staleAbort` or consumed by the pass, `IncAdjust.pass`, at most
    `LEAN_RC_INC_MAX` below the count before the step), and `Headroom`
    charges one maximal increment per record in flight (its argument
    `S`, `GState.pendStale`; `fun _ => 0` the old bound,
    `Charge.headroom_zero_iff`), so the guard is
    `IncAdjust.guard_of_headroom` and each pass is charged once
    (`IncAdjusts.charged`); 2048 checks in flight at `LEAN_RC_STICKY`
    are within it, a 4095th just above it is not (`StaleInc.Charge`).
    Statements that change: `EnvStepP.ledger`'s
    and `EnvStep.ledger`'s first disjunct (`LedgerStepD` to
    `LedgerStepS`, a `LedgerStepD` up to the skipped increments, forced:
    `CopyF.envCopy_not_ledgerD`). The call's own increments (its
    temporaries', `OwnStep`'s) still read the current count: OPSPLIT 3,
    which reuses `IncAdjust` and `IncAdjusts`. Nothing here waits on
    lean-verified-c-compiler's milestone 10: these are statements about
    the model's interference relation, and what a compiled program's
    runs are is that milestone's. Tests: `tests/LeanObjectModelTests/StaleInc.lean`,
    `tests/LeanObjectModelTests/GetSplit.lean` (the
    only reference at `-1` through a persistent ref lending itself,
    opened, checked and committed with the invariant and the records
    well formed, `open₁`, `check₁`, `commit₁`, `inv₀` to `inv₃`,
    `pendWF₃`; two windows checked at `LEAN_RC_STICKY + 1` committing
    to `LEAN_RC_STICKY` and `LEAN_RC_STICKY - 1`, `checkA`, `checkB`,
    `commitB`, `commitA`; a release committing to
    `LEAN_RC_STICKY + 1` before a stale skip, `openS`, `relS`, `skipS`).
  - A checked increment's landing as one step (OPSPLIT 3, part 1;
    trusted definitions `IncLand`, `CheckedLand`,
    `LeanObjectModel/CheckedLand.lean`): `IncLand` is the shared shape
    of a whole primitive followed by its increments' stale adjustments,
    generic in the record a pass consumes (`EnvStale` its instance,
    `EnvStale.iff_incLand`); `CheckedLand t a n` lands thread `t`'s
    checked add of `n` to `a` and retires its record
    `.staleCheck t a` in the same step, every reference written
    (`CheckedLand.rc_sub`: the count `n` lower). The legacy relation
    lands the same add as an `EnvStale` step and, if no pass consumed
    the record, a later `PendStep.staleAbort` (`CheckedLand.legacy`,
    which gives some legacy segment, not this route: near the freeze one
    `EnvStale` step, a skip undone and redone by a pass, can also land
    it). The two-step (write-first) route, `max_legacy`, passes through a
    state with the add landed and its record still charged, which
    per-state `Headroom` rejects at the freeze (4094 checks at
    `LEAN_RC_STICKY + 1`, one landing a maximal add). The relations
    taking `CheckedLand` are OPSPLIT 3's part 2 (below), and the proof that a run
    preserves `Headroom` (HEADROOM-INV, over disciplined runs, from a
    workload bound awaiting Kim's ruling) its last part. Tests:
    `tests/LeanObjectModelTests/CheckedLand.lean` (`max_land`,
    `max_legacy`, `max_headroom`: the crossing with 4094 records, per-state
    `Headroom` failing only at the legacy intermediate state;
    `writeFirst_fails`;
    `land_u`, the crossing, and the legacy intermediate state
    `u₁_charged`; `land_e`, a frozen landing).
  - Every checked increment split at its relaxed test (OPSPLIT 3,
    part 2; trusted definitions in `LeanObjectModel/EnvStepX.lean`,
    `OtherStepT.lean`, `OwnStepS.lean`): another thread's steps
    (`EnvStepX`, as a call sees them `OtherStepT`) and the call's own
    (`OwnStepS`) open a record at a passed test at a shared, unfrozen
    count and land it with its add (`CheckedLand`, or `WriterLand` for an
    edge writer's owed slots); a failed test opens none (`PrimX.incRefN`
    at a frozen count, `StaleSkip` at a stale frozen one, `WriterSettle`);
    no step closes a record without its add (`PendStep.staleAbort`
    survives only as the abort leg of the projections to the legacy
    relations). The call's own get of a shared ref
    (`lean_st_ref_get`'s exchange window, io.cpp:1531-1545, whose
    increment is checked inside the window) is `OwnStepS.get` since
    GETWIN-2, its window open in `RunState.callWin`; still excluded are
    a protected receiver and a stuck unshared one (GETWIN), and
    `OwnStepS`'s `refx` keeps the operations in flight. A
    non-exclusive copy with an element at such a count is
    an edge writer's steps, a fill's increments settled a chunk at a
    time. The edges the proved projections do not carry to the legacy
    relations, exactly (one way: such a step may have a legacy image too,
    a stale skip at a count already frozen also being `OwnStepM.prim`'s):
    another thread's partial writer landing (`EnvStepX.legacy`,
    `OtherStepT.legacy`), and the call's own split steps, `OwnStepS`'s
    `check`, `land`, `staleSkip`, `writer`, `writerSettle` and
    `writerLand` (`OwnStepM` takes the call's increments and copies
    whole), its `get` (GETWIN-2: `OwnStepS.toM` sends each to
    `OwnStepS.Split`'s last disjunct, at the window's global labels, not
    the call's), and an adoption at `OwnStepS.alloc`'s widened `reads`. That
    widening: the destination of the call's own split copy, an adopted
    empty array, may be encoded but for its size word, already the size
    its writer fills, since `lean_alloc_array` writes the final `m_size`
    before the first element's store (lean.h:1047-1052), as
    `PendStepX.start` reads it, the word a size within the capacity;
    a step alone does not tie it to the writer that fills the array,
    whose start writes it again, and the run does: `GRunS.SeqT`
    (`GRunS.Seq` with `GRunS.AdoptTie`) asks the call's next own step
    after such an adoption to start a writer there of the word's size
    (the model keeps the block raw through the call's header writes
    after `lean_alloc_array`, a copy's linearity mark at object.cpp:2431,
    and adopts it just before the start, so the two are the call's
    consecutive own steps: `lean_mk_array`, object.cpp:2402-2422;
    `lean_copy_expand_array`, object.cpp:2424-2446), with only other
    threads' steps between, and each own step starting a writer, of any
    size, 0 included, to find its size word already at that size
    (`GState.StartsSized`): every writer's array is born with its size
    (`lean_alloc_array` writes `m_size` as it allocates, lean.h:1050;
    `lean_mk_array` allocates at object.cpp:2410, `lean_copy_expand_array`
    at 2430, reached from `lean_array_push` and
    `lean_ensure_exclusive_array`; no copy or fill writer starts on an
    array allocated at another size: `lean_array_push` of an empty
    source, on its copy paths (object.cpp:2464, 2466), copies it at size
    0, object.cpp:2425-2430, and of an exclusive one with spare capacity
    appends in place (`r = a`, object.cpp:2460-2462), and then on either
    path stores the element and raises `m_size` to 1,
    object.cpp:2469-2472, an update, not a writer's start). `GRunS.Seq` is the documented
    over-approximation, admitting an adoption at capacity 1 with its word
    at 1 and then a copy of an empty array, of size 0, into it
    (`OP3Writers.seqT_wrong_size`), and an encoded adoption, its word 0,
    then a fill of size 1 whose start writes the word
    (`OP3Writers.reuse_not_seqT`); its correspondence to the legacy run
    (`GRunS.legacy`) stays on `Seq`, and `SeqT` is the faithful sequencing;
    every theorem about `Seq` applies to a `SeqT` run
    (`GRunS.SeqT.toSeq`). A copy's destination marked linear
    (`lean_array_mark_linear_core`, object.cpp:2431) is kept raw through
    its header, size and mark writes and adopted with its mark just
    before the start (`AllocStep.init`, `AllocHeader`);
    the discipline is kept through it
    (`DisciplineS.withRd`: the discipline reads no byte). It is no gap of
    `OwnStepM.alloc`: compiled code reaches `lean_alloc_array` only as
    `lean_mk_empty_array_with_capacity`, at size 0 (lean.h:1108-1111; no
    other call in the compiler at v4.38.0-rc1), and its nonzero-size
    calls lie inside primitives `OwnStepM` takes whole; an FFI extern
    calling `lean_alloc_array` at a nonzero size directly is outside
    `OwnStepM.alloc`, under its own extern contract, where
    kim-em/lean-c-ffi-proofs sees the boundary. Narrowings and premises: on an address profile wider than
    the packable range, a copy with such an element into a fresh block
    outside it is not a step. The call's writers are those its own
    steps started (`GRunS.Seq`'s index), so an address reused after
    another thread's writer finished is attributed by who started each
    writer. A marking's step (`EnvStepX.mark`) marks no object with a
    check in flight: a marking assumes quiescence (an accepted
    limitation, above), stated here for the checks, each an add that must
    happen, which a persistent marking would leave at a count of 0, where
    `CheckedLand` cannot land. A check another thread opens is on an object
    it reaches (`OtherStepT.checkAccess`: through fixed slots from the
    other threads' references, `OtherStableReach`, not through a shared
    ref's word, read with its own reference in a get window whose
    increment is `PendStepX.getCheck`'s pending one, io.cpp:1531-1545,
    `env_word_check_rejected`; or held by a slot one of their edge
    writers is ready to test, `EdgeWriter.CheckReady`, not what a writer
    reaches through the source it parks; not from an object being
    deleted alone, since a deletion only decrements the children it
    reaches, object.cpp:340-350, 386-439), so it charges no headroom of an
    object only the call reaches (`env_check_rejected`) or only a deletion
    reaches (`del_check_rejected`). Fixed slots (`LeanHeap.fixed`) are a
    shared object's `ObjBody.fixed` (no ref's word, no thunk's closure)
    and an unshared object's every slot, so a check through the word of an
    `ST.Ref` at a positive count (`lean_st_ref_get`'s single-threaded path,
    io.cpp:1548-1553) opens and lands as the call's own steps (`check_own`,
    `land_own`); a stuck unshared ref (`rc ≤ rcStuckSt`, negative) is read
    through the exchange window instead (`lean_is_mt` holds there,
    lean.h:646-648), still excluded (GETWIN). The call's direct check stays the call's to land on: from a
    state of `DisciplineS`, another thread's step keeps what the call
    reaches through fixed slots (`OtherStepT.callStableReach_keep`), so
    a run's prefix of other threads' steps keeps each of the call's
    checks and its target's fixed reach (`GRunS.Seq.directCheck_keep`,
    `LeanObjectModel/CallStableKeep.lean`), its seed a premise: the
    fixed reach of each check of the call's in flight at entry, vacuous
    with none (`GRunS.seed_of_none`) and holding just after a fresh
    call's check opened on an address it reaches through fixed slots
    (`GRunS.seed_opened`); so a direct landing of such a check
    (`OwnStepS.land`) has its `access` (not proved: that the call's
    next own step is that landing rather than a writer's). A check of
    the call's is direct only while none of its writers is in flight (the
    thread is inside the copy or fill loop then), and a writer's is on a
    slot the writer is ready to test (`EdgeWriter.CheckReady`: stored and
    owed, and a fill's every slot stored): a copy stores each slot before
    its element's increment (object.cpp:2440-2443), a fill all its slots
    before its argument's (object.cpp:2410-2420), so no writer check opens
    early (`OP3Writers.early_check_unowed`, `fill_early_rejected`). The
    call's fills start on an empty array of exactly their size
    (`OwnStepS.writer`'s `fillCap`, `lean_alloc_array(sz, sz)`,
    object.cpp:2410); another thread's may start at any capacity at least
    the size (`PendStepX.start`, copied literally), a widening of the rely
    (`OP3Writers.start_wide`). `OtherStepT`'s fields
    alone do not give it: another thread's slot copy over a borrowed
    array's sole edge to the target is an `OtherStepT` step from a state
    `DisciplineS.threadLocal` excludes
    (`tests/LeanObjectModelTests/CallStableKeep.lean`). Over-approximations: a test
    may read any count its record admits (per-actor read-after-write
    coherence is OP3-6a's witness's, `ActorWitness.Coherent`); and which test opened a record is
    not tracked, so another thread's `WriterLand` may retire any of the
    other threads' checks on its target and `EnvStepX.land` a writer's,
    though the runtime pairs each copy store with its own increment
    (object.cpp:2440-2443). Each admits more of the other threads'
    behaviour, which only strengthens what the call's proofs give
    (OP3-CHECK-ASSOC, *Open items*). **Gap, OP3-LIFT:** the merged
    `GRun` treats the call's own `lean_inc_ref_n` as atomic, so it
    misses a real outcome, the call's increment landing by a stale pass
    after a freeze where `OwnStepM.prim` would skip; the merged lift and
    run theorems (`ILifts`, `CodeRunsAt`, `OwnRuns`, `OwnNest`,
    `CallLift`) therefore do not cover every real run of a call that
    increments a shared count, and milestone 5 is not complete until
    OP3-LIFT carries them to the split runs.
  - A big-number call's temporaries over the split steps (OPSPLIT 3,
    part 3; trusted definitions `TempEv`, `TempEv.kind`, `TempEv.ofInc`,
    `tempEvEntry`, `tempEvSkips` and `TempRunS` in
    `LeanObjectModel/TempRunS.lean`):
    `TempRun`'s labelled run with the call's own steps `OwnStepS` at
    `cw = ⊥` (a big-number call that runs no object-array writer: the C
    wrappers, object.cpp:1427-1544, call none, and the primitives written
    in Lean use only fresh, exclusive object arrays, to print and parse,
    but for `lean_nat_big_to_decimal` of a number of at least
    `decimalSplitDigits` = 160 words, whose `toDecimal` split path ends
    in `chunksPadded`'s `Array.replicate`, a `lean_mk_array` fill,
    Div.lean:359-362, 381-383: excluded, TEMPRUNS-WRITERS) and the other
    threads' `OtherStepTAny`,
    sequenced by `GRunS.Seq` from no writer of the call's. A retain is
    logged by its effect (`TempEv.inc b`: written or skipped; `noop`: an
    untracked count, persistent or overflow-stuck, left as it is), not by
    a count: its test may read an older count than its add lands on. So a
    retain is a whole primitive (`incImm`), a passed test then its
    landing (`incCheck`, `incLand`, paired through the open-retain index
    `k`, from a closed start), or a stale skip (`incStale`: a failed test
    at a frozen count, its read possibly older; the step does not
    establish an older read). A whole
    retain's and a store's effects are derived from the primitive and the
    allocator (`EnvPrimX.incOne`, `AllocStep.adopt_new`), not restated.
    Only the call's retains are split; its own drops stay whole (OP3-5,
    below). Proved, at `Q₀ = Q` and
    `P = ⊥`: `TempRunS.inv` (with the call's window closed at the end:
    `TempRunS` admits the call's own gets since GETWIN-2, and a cut
    inside a `.call`-lent window is outside `Discipline`; at any window,
    `TempRunS.invAny`; with no window at any cut, `RunStep.NoWin`,
    `TempRunS.invNoWin`), `.bigTempLive` (through the adapter
    `TempEv.toLog`), `.boundary`, `.append`, `.history` and
    `.boundary_sign`, the four at any window of the call's (a start of
    the discipline is one of `DisciplineS`, or has the call's window
    token naming a ref with no record in flight the call's loan funds
    (none, or another thread's parked one), where the call takes no
    own step: `DisciplineP.cases_win`, `TempRunS.idle_noOwn`; that case is
    a compatibility one for ghost state `Discipline` does not constrain,
    not a runtime state: the opening exchange sets the token and opens
    the record together, and the restoring one clears both; their forms at
    `RunStep.NoWin`, `.bigTempLiveNoWin` and the others), the residue's sign for a protected argument
    (`Q a`) at a closed log (a `TempWord` with `tempExcess = 0`), with no
    separate premise on the history, in the model where the call's own drops are atomic and only its
    retains are split (the split drop is OP3-5's).
    After a skip the count stays multi-threaded above
    `LEAN_RC_STUCK_ST`: `Rely` for the legacy forms, and for a landing
    the passes' guard (`CheckedLand.stuck_lt`). The skip stays in the
    ledger, so by `GState.LedgerWF.bound` every later drop finds the
    count in the never-freed band. The sign holds of the model because
    `IncAdjust.pass`'s guard keeps every landing above
    `LEAN_RC_STUCK_ST`. That the guard holds of the runtime is the
    headroom premise (`IncAdjust.guard_of_headroom`, HEADROOM-INV,
    pending Kim's ruling on its workload bound). The split-step argument is not `TempRun.history`'s
    (`IncSkipsFrozen`, `FrozenStays`, where every skipped increment
    finds a frozen count and every later step the never-freed band):
    a logged skipped retain need not find a currently frozen count (a
    stale skip reads a possibly older one), so the history starts from
    the logged skip, asks only that every later drop skip, and the band
    comes from the ledger at each drop. OP3-3 as shipped needs
    nothing from that ruling. #180's plan said OP3-3 and OP3-4 may add
    "only proofs, tests and non-trusted lemmas"; OP3-3 adds the trusted
    `TempEv` and `TempRunS` (docs/TRUST.md), beside the merged `TempRun`,
    whose statements are identical (one docstring narrowed: `BigTempLive`'s
    attribution, as TRUST row 80), and widens no merged relation. TRUST row 80 no
    longer says each logged count is the one "the check found": it says
    each entry is attributable to the call's step, and that only in the
    whole-primitive model is the logged count the one the step found
    (over the split steps the adapter's count is representative). Tests:
    `tests/LeanObjectModelTests/TempRunS.lean`:
    - a split retain at `LEAN_RC_STICKY + 1`;
    - a landing at a frozen count, landing only (the state frozen
      before it, the call's record already in flight);
    - the race, sequenced from no record in flight: another thread's
      test and the call's at `LEAN_RC_STICKY + 1` (the other thread's an
      `OtherStepT` reaching the box through a persistent constructor's
      fixed field), its checked landing freezing the box (an
      `OtherStepT`), the call's landing at the frozen count, logged as a
      write with no skip in its entries or the ledger, where `TempRun`'s
      entry at the count found records a `skippedInc` the ledger lacks;
    - a stale skip at a released count;
    - that skip then the call's drop in the band, sequenced from a state
      of the discipline, its empty residue from `boundary_sign`;
    - retains of a persistent and an overflow-stuck box, logged `noop`;
    - a valid fill start of a temporary, an own step at the writer's
      attribution and none at `cw = ⊥`, and any writer start at
      `cw = ⊥`, which is no step of the call's;
    - a landing whose pass would cross `LEAN_RC_STUCK_ST`, from a state
      of the global invariant, which has no step. This is where the
      real-C stuck scenario is excluded.
  - Another thread's drop split (OPSPLIT 1; trusted definitions
    `PendingOp.release`, `threadBound`, `PendingOp.releaser?`,
    `PendingOp.releases`, `GState.releasers`, `GState.pendRel`,
    `PendStep.relCheck`/`relCommit`/`relAbort`, `PendingOp.OK`'s and
    `GState.PendingWF`'s release clauses, `GState.LedgerWF.bound`,
    `RelyCount`'s floor; devices `RelMove`, `CountMove`, `KeepsDown`,
    `GState.KeepsBound`, `NeverFreedBand`, `GState.FrozenBound`):
    `lean_dec_ref`'s multi-threaded path (lean.h:667-676) as an operation
    in flight, its `lean_is_never_freed` test failing (`relCheck`, at a
    count above `LEAN_RC_STICKY_DROP` and below zero, the reference
    parked; a test that passes is the whole drop, writing nothing) and its `fetch_add`
    (`relCommit`, `+1` with no sticky test above `LEAN_RC_STUCK_ST` and
    below `-1`; `relAbort` otherwise, the whole drop then
    over-approximating the thread, `PendStep.release_total`). One release
    in flight per thread (`relNodup`), so the releases on an object are at
    most `threadBound` (`PendingWF.pendRel_le`), the margin
    `LEAN_RC_STICKY_DROP - LEAN_RC_STICKY`. What changes: another
    thread's step moves a protected count by `CountMove` (`MtMove` or a
    release's `+1`), the caller's floor capped: the count covers its
    references or is at or below `LEAN_RC_STICKY_DROP` (`RelyCount`, `GRun.valueAt`),
    and a frozen count stays in the never-freed band rather than frozen
    (`GRun.frozen`, `FrozenStays`). The atomic model keeps the floor
    outright (`RelyCountStrict`, `RelyStrict`: a drop's commit there is
    admitted only under `Protects`, `EnvRC.relyStrict`), so `Interleaved.valueAt_rc` and its corollaries
    keep their conclusions, asking `RelyStrict` of the call's own steps.
    RELAXRF-DROP (a stale relaxed load at
    `relCheck`) is open, pending Kim's ruling (RELAXRF-DROP;
    scope the `m_rc` premise, lean.h:667-676): until then the ledger's
    bound and the frozen-band results describe runs whose release checks
    read the current count (coherence bounds a relaxed load only by the
    writes its thread observed, so this is a premise). With it, OPSPLIT
    item (4): a deletion scan's drop of a multi-threaded child (`dec`,
    object.cpp:340-350) split at its test as the deletion's own steps
    (`DelStep.scanCheck`, `scanCommit`, `scanAbort`; the drop in flight
    recorded in `DelRun.rel`, a thread below `threadBound` and no
    releaser already, and counted with the threads' releases in
    `GState.pendRel` and `GState.releasers`; `PendingWF.delLt`), so the
    ledger's bound and the frozen-band results cover a scan whose add
    lands after another thread froze the count (`DelStep.keepsBound`),
    for runs whose checks read the current count and, under the
    increment-headroom premise (`Headroom.lean`), whose increments'
    commits leave the count above `LEAN_RC_STUCK_ST` (otherwise the
    runtime's `dec` adds at a count `scanCommit` rejects);
    `DelStep.heap`'s count move is a `DelMove` (a `decRef`, or the
    commit's `RelMove`). `scanLive` stays whole too, a run more (with a
    record open, a test again at the add, for the rely only); it leaves
    a frozen count as it is. A persistent marking waits for every drop
    in flight of what it marks (`EnvMark.markPersistent`: `pendRel` zero
    on `M`; a drop's add would otherwise land on its 0: the program
    rules out an RC operation spanning the walk). Statements that change
    with item (4), by signature: `EnvMark.markPersistent` (that
    premise), `DelRun` (the field `rel`, defaulted, so positional
    fixtures gain a third component), the `DelStep` constructors
    (`start`, `scanLive`, `scanFinal`, `free` and `pop` produce a record
    with `rel := none`; `finish` asks for one: an inactive deletion with
    an empty worklist and a drop open does not finish), `DelStep.heap`
    (`DelMove`), `GState.PendingWF` (`delLt`) and `PendingWF.nil` (no
    deletion's drop in flight, defaulted), `PendingWF.step` (`hrel`
    replaced) and `PendingWF.step_eq` (`hrel` added),
    `PendStep.relCheck` (`t ∉ s.releasers`), `GState.pendRel_nil` (no
    deletion's drop in flight, defaulted) and `GState.pendRel_erase`
    (the deletions kept), `DelStep.keepsDown` replaced by
    `DelStep.keepsDown_or` and `DelStep.keepsBound`; in meaning, with
    unchanged signatures: `GState.pendRel` and `GState.releasers` count
    the deletions' drops too, so `LedgerWF.bound`, `FrozenBound` and
    `relNodup` range over both kinds of release, and every `PendingWF`
    or `Discipline` premise and conclusion carries the changed
    invariant. OPSPLIT-1c splits a failed marking's cleanup drop of a
    parked reference the same way (`MarkCleanup.spendCheck`,
    `spendCommit`, `spendAbort`; the drop in flight in the record,
    `Marking.rel`, counted in `GState.pendRel` and
    `GState.releasers`; `GState.PendingWF.markRel`: its thread below
    `threadBound`, its record failed, its reference parked), for runs
    whose cleanup test reads the current count (RELAXRF-DROP, as
    `relCheck`'s and `scanCheck`'s).
    `spendLive`, `spendDel` and `erase` ask for no drop of the record
    in flight (a trusted narrowing to the runtime fact that the cleanup
    runs on one thread; without it the outstanding add would have no
    step, `BigTempCleanup.open_kept`), and every `DelStep` arm keeps
    the markings' drops in flight. Proved for the split: the commit at
    `LEAN_RC_STICKY` keeps `FrozenBound`, `KeepsBound` and
    `LedgerWF` (`BigTempCleanup.commit_bounds`), `markRel` is needed
    (`PendingWFFields.markRel_needed`), the abort at `-1` hands the
    last reference to `spendDel` (`BigTempCleanup.abort_at_last`, from
    balanced fixtures, `inv₀`, `invA`), and the merged step lemmas
    carry it (`MarkCleanup.countMove`, `keepsBound`, `keepsDown` with
    its premise and `keepsDown_or`, `MarkCleanup.rel`,
    `MarkSplit.rel`, `EnvStep.rel`). FROZEN-SUM
    (`LeanObjectModel/FrozenSum.lean`, proof devices only) keeps a
    protected count frozen, not only in the never-freed band, when its
    count with its releases in flight is at most `LEAN_RC_STICKY` at
    entry (`GState.FrozenSum`): no step raises that sum
    (`GState.KeepsSum`, `EnvStepP.keepsSum`: a check opens a release
    only above `LEAN_RC_STICKY_DROP`, a commit spends the release it
    adds, a marking rewrites only unshared counts or writes 0, every
    other count move lowers a frozen count), so along a run from a
    state of the discipline the count stays `.mtFrozen` and off the
    deletion list (`GRun.frozenSum`, `GRun.frozen_stays`; over a window
    of run prefixes, `GRun.frozen_window`). This recovers
    `BigTempQuiet`'s first clause, and `a ∉ D`, for an argument frozen
    with no release in flight (`GState.FrozenSum.of_frozen`). Tests:
    `tests/LeanObjectModelTests/FrozenSum.lean` (a commit from
    `LEAN_RC_STICKY - 1` with one release in flight to
    `LEAN_RC_STICKY`, still frozen; at `LEAN_RC_STICKY` with one in
    flight the premise fails and the commit leaves the band). Open,
    QUIET-REST: `BigTempQuiet`'s other clauses, from the run rather than
    assumed: `TempWord p.2` (no prefix of the call's temporary steps on
    `a` drops more than it acquired, nor holds more than `tempDepth`), the privacy clause (`stored p`
    duplicate-free, each a `GlobalExclusive` object of the call, the
    owning edges to `a` from them at most the open temporaries, which
    are at most `mine a` plus those edges), and the ledger's
    `∃ L₀, p.1.g.L ~ L₀ ++ tempSkips a p.2` at each window state `p`
    (its own `L₀`) (the skips the call's own
    temporaries recorded, which the state cannot tell from another
    thread's alike entries). Then, at low priority,
    OPSPLIT-TRACE: a labelled `TempRun` through `relCheck` above
    `LEAN_RC_STICKY_DROP`, the increments that freeze the count, a
    skipping temporary retain, `relCommit` and the temporary drop, the
    check, ledger and history results composed in one trace (the steps
    are tested apart: `check_step`, `commit_step`, `runF`).
    Excluded: the call's own
    drops and retains (OPSPLIT 3, 4). Tests:
    `tests/LeanObjectModelTests/BigTemp.lean` (`BigTempRelease`: the
    commit as a `PendStep`, the old floor's, old `FrozenStays`' and old
    undercount clause's counterexamples, and the commit as a one-step
    `GRun` from a state of the discipline, `GRun.valueAt` applying and
    the unguarded floor failing on it, `runF_valueAt`; `BigTempCascade`:
    a deletion's check as a `DelStep` at a tracked count, and its commit
    after the count froze, with the invariant, `LedgerWF`, the frozen
    bound and `PendingWF` before and after, the move no `decRef` makes;
    one record from check to commit, an increment between, `runU`, and
    from check to the exhausting add at `-1`, `runFinal`; no persistent
    marking with a drop in flight, `noMarkU`;
    `PendingWFFields`: a state with every other field but `relNodup`, and
    one with every other but `delLt`, each with more than `threadBound`
    releases in flight of one object).
  - Split marking (follow-up 4c; trusted definitions `GState.marks`,
    `Marking`, `MarkSplit`, `GState.Marked`, `GState.Reserved`,
    `GState.markHeld`, `GState.UnparkedReach`, `OtherAccessible`,
    `EnvStep.walk`, `OtherStep.reserved`, `OtherStep.newReserved`, and
    the discipline's `markHeld_le`, `reserved`, `marked`,
    `reservedLive`, `disjoint`, `reservedPrivate`, `markedShared`; and
    `committed`, `notPending`, `staleRule` counting the parked
    references): another thread's
    `lean_mark_mt` split into the iterations of its loop
    (object.cpp:681-745), recorded in `GState.marks`, paused at any
    iteration. `start`, after the entry guard's read of the root's
    count (`CountWordAt`), parks the marking thread's references and
    reserves what the walk will mark, private to it (reached through no
    reference not parked, nor from the deletion list); `step` is one
    `MarkStep`, its count write and a sticky reset's correction in the
    same step, so the global invariant holds at every pause
    (`MarkSplit.inv`); `fail` is a caught failure of the walk's `k`-th
    growth request, the record kept as failed with its reservation and
    parked references, its worklist freed and its requests those up to
    the `k`-th; `finish` publishes the marked objects, which the
    discipline keeps shared by count (`markedShared`, so a `finish` publishes
    only shared objects; a count fact, not who marked them). Other threads' steps reach objects
    through the references they use (`OtherAccessible`, the parked ones
    excluded: the markings' and, since PL, an operation in flight's lender
    references, `GState.parkedHeld`, and the results of acquisitions still
    pending; `RelyAccess.lean`'s `SlotBytesLender`), change no reserved object but by a marking step (of any
    record: another record's writes apart only in a laid-out heap with
    disjoint reservations, `MarkSplit.callFree`) or a failed record's
    cleanup, and publish no `Marked` object; `GState.Sees` takes no marked object
    as a shared root. What a paused operation exposes (its parked
    references, its target, its lender's nodes, and what owning edges
    reach from them, `GState.PendReach`) is no marking's
    (`Discipline.pendPublic`, kept by every step: `MarkSplit.pendPublic`
    and the own and other steps' discipline theorems); a pointer lent to
    another thread without an increment, backed only by a paused thread's
    counted references, is outside the claim (`CrossBorrow.lean`: the
    borrow-only `lean_inc` rejected, one through the thread's own
    reference an `OtherStep`, one through a forced thunk's `m_value`
    admitted by `access`, and a reservation of a lender's node outside the
    discipline). Every `EnvStep` keeps `GState.pend` (`EnvStep.pend_eq`).
    Proved: every modelled step keeps the discipline
    with markings in progress (`OwnStep.discipline`,
    `OtherStep.discipline`); the parked partition makes
    `DelStep.otherStep`'s and `AllocStep.otherStep`'s reservation
    premises the discipline's `reservedLive` and `reservedPrivate`
    (`MarkSplit.parking`, `OtherStep.reservedPrivate`); a run of a
    marking's own steps alone, from its start, realizes `MarkResults`'
    `ret` state at its finish and its `failed` state at a caught failure,
    at the request the failed record names,
    (`MarkSplit.realize_ret`, `MarkSplit.realize_failed`,
    `MarkSplitRun.lean`), from a fresh record over a start whose whole
    heap is encoded (`Encodes A s.V.heap s.rd`, stronger than the run's
    layout, `RunState.Laid`, which excepts what no reference sees). Tested
    (`tests/LeanObjectModelTests/MarkSplit.lean`): a sticky reset
    through start, step and finish with its ledger; a paused marking,
    its root marked and reserved, outside `GState.Sees` and gaining no
    slot in a shared object by any `EnvStep` (`EnvStep.shares`), the walk
    resumed to its finish, after which `GState.Sees` reaches the root; a
    drop of a parked reference rejected; a caught failure realizing
    `MarkResult.failed`, its array likewise unpublishable; of two
    growth requests in one iteration, the first failing, the record
    naming that one alone and realizing `.failed 1` (`caught_first`).
    The iteration's premise that what it marks is reserved denies no
    marking iteration of the runs `GRun.markTodoOwned` covers
    (MARK-TODO-COVERED, proof-only definitions and theorems,
    `LeanObjectModel/MarkTodo.lean`).
    Those are runs of the call's own steps at `Q₀ ⊆ Q` (with `0 < hf` on
    `Q \ Q₀`) and the other threads' steps at `Pw`, from a state of the
    discipline that has the invariant `GState.MarkTodoOwned` (a state
    with no marking has it). Along such a run, what a marking in progress
    holds on its worklist is reserved by it or shared
    (`GState.MarkTodoCovered`). The invariant has two clauses per record
    with `failed = false`: (B) an owning edge from the reservation to an
    object outside it is to a shared object; (T) a non-scalar worklist
    entry is reserved or the target of
    an owning edge from the reservation. An iteration marks an unshared
    object alone, so the object an iteration pops and marks is reserved
    (`GState.MarkTodoCovered.popped_res`); one that skips may pop a
    shared object outside it. Two candidate invariants are not kept, as
    `tests/LeanObjectModelTests/MarkTodo.lean` shows. The ruled form
    alone fails when another thread's freeing drop of a stray shared
    worklist entry is a step under `OtherStepP` from a state of
    `DisciplineP`. Draft (a) asks an outside non-scalar worklist entry to be shared
    and owned by a slot of an object the record marked (`done`), and has
    no boundary clause. It fails when an iteration pushes an unshared
    child outside the reservation. Draft (a) is an alternative to
    `MarkTodoOwned`, not a weakening of it: it asks the owning source in
    `done`, where `MarkTodoOwned` allows it anywhere in `res`.
  - A failed record's cleanup (trusted definitions `MarkCleanup`,
    `Marking.spend`, `Marking.unmark`, `GState.DelReach`,
    `GState.ParkedReach`, `EnvStep.cleanup`, `EnvStep.del`'s unmarking,
    `OtherStep.notCall` and `notPending` counting the references parked
    after the step, `OtherStep.access`'s cleanup clause,
    `OtherStep.reserved` concluding `MarkSplit`, or `MarkCleanup` at an
    object no marking in progress reserves, the
    discipline's `marked` restricted to records not failed and its
    `markedHidden`, and `MarkSplit.finish` returning references that
    reach nothing marked): the thread that caught the failure spends its
    parked references, by a drop freeing nothing (`spendLive`, an
    `EnvPrim`) or one starting a deletion (`spendDel`, a
    `DelStep.start` consuming it, releasing from every reservation what
    the deletion list then reaches, and unmarking what enters the list);
    releases a reserved object no record's parked reference reaches,
    its mark kept (`release`); and erases the record once nothing is
    parked, reserved or marked (`erase`). A `spendDel` is a
    `DelStep.start`, so a deletion that would delete a task, promise or
    external object is outside it, as any deletion is. A `spendLive`
    drops no reference to what a marking in progress reserves. A marked object is unmarked
    only when it enters the deletion list (`EnvStep.del`, `spendDel`),
    so a released marked object stays hidden from the call and from the
    references the other threads use (`markedHidden`). Proved: every
    step, the cleanup's included, keeps the discipline
    (`OtherStep.discipline`, `OwnStep.discipline`; the cleanup's
    lemmas `MarkCleanup.held`, `markHeld`, `marked`, `reserved_back`,
    `reserved_notDel`, `reservedPrivate`, `markedShared`, `disjoint`,
    `marked_res`, `otherAccessible_back`, `keeps`, `countMove`; the
    steps' `OtherStep.callAccessible_back`,
    `OtherStep.otherAccessible_tight`, `EnvStep.marked_back`,
    `EnvStep.marked_D`, `MarkSplit.markedPrivate`); a release or an
    erase is an `OtherStep` given the discipline's parked partition
    (`MarkCleanup.otherStep`). Tested
    (`tests/LeanObjectModelTests/MarkSplit.lean`): in the caught state,
    every cleanup step keeps the parked root reserved or puts it on the
    deletion list (`cleanup_keeps_root`, for the one-reference caught
    state: no `release` of what a parked reference reaches, no erase
    while parked; a `spendDel` of another parked object may release a
    root its deletion reaches, the root's own reference still parked); with nothing parked, the
    child and then the array released, the first an `OtherStep`
    (`releases`); after the array's release it stays marked under every
    cleanup step and the record is not erased (`released_marked`); the
    last two test the rules alone, from a state outside the discipline
    (the spent reference still counted).
  - The call's own marking (#109 follow-up 1; trusted definitions
    `Marking.byCall`, `Marking.foreign`, `GState.allParked`,
    `GState.callParked`, `GState.CallIdle`, `GState.CallReserved`,
    `OwnStepM.walk` and the `idle` premise of `OwnStep`'s other kinds,
    `OtherStep.callMarks`, the discipline's `reserved` and
    `markedHidden` exempting what the call's records reserve, its new
    `callParked`, `callMark` and `callOne` (at most one record of the
    call's at a state of the discipline), `MarkCleanup.release`
    asking that no record's parked reference, the call's own included,
    reach what it releases (`GState.AllParkedReach`), `GState.UnparkedReach` discounting
    every record's parked references (`allParked`), `CodeRunsAt`'s idle
    entry and end, `MarkAccounted`, `OwnStepAccounted`): a split step
    of a record of the call's own (`OwnStepM.walk`), its parked
    references the call's, at most one record of the call's in progress,
    no reference moved. The call does nothing else while its record is
    in progress: its primitive, allocator and update steps, a callee's
    entry and a code run's end are idle (`GState.CallIdle`). The call's
    in-progress record's parked references are its own (`mine`), so
    `GState.markHeld`, what the other threads' steps and the
    discipline's bounds discount, counts the other threads' and the
    failed records' only (`Marking.foreign`). Proved: every own step,
    the walk included, keeps the discipline (`OwnStep.discipline`,
    `OwnWalk.discipline_mut`), the layout and the tokens
    (`OwnStepM.laid`, `OwnStepM.tokens`); another thread's step keeps
    the call's records (`OtherStep.callMarks`), what they reserve
    keeping its heap entry and its `stale` entries (`OtherStep.callFrame`,
    through `MarkSplit.callFrame`), and, in a laid-out heap, every byte
    of its storage (`OtherStep.callBytes`: `OtherStep.reserved` is keyed
    to a reserved object's bytes too, `GState.Changed`, and another
    record's marking step writes apart, `MarkSplit.callFree`; a step that
    is neither a marking's nor a cleanup keeps any reserved object's
    entry and bytes, `OtherStep.reserved_kept`; `RelyAccess.lean`'s
    `SlotBytesReserved`); the run-level results (`GRun.call`,
    `GRun.callMut`, `GRun.nest`, the big-number temporaries'
    `TempRun` and holders) take runs with walk steps; every own step is
    accounted (`OwnStepM.accounting`): a walk step as `MarkAccounted`, no
    logical change, its counts `markMtRc`'s on what it marks and its
    ledger gaining `markResetLedger`'s resets, which `CountStep` does
    not follow and `TRun.accounting`, `TRun.balanced` and their run
    forms admit (`MarkAccounted.balanced`, `OwnStepAccounted.unique`;
    `MarkAccounted`'s witnesses are existential, so it alone fixes only
    the shape: that they are the marking's is `OwnStepM.accounting`'s,
    from the walk's `MarkSplit` step);
    a deletion keeps the call's records (`DelStep.otherStep`, its
    premise `Discipline.callDone`); a live loan (`LoanLive`) asks also
    that no marking reserve the object, so the call's own marking
    reserving it ends the loan and a walk step leaves a live one
    (`OwnStepM.loanStep`, `OtherStep.loanLive`). Tested
    (`tests/LeanObjectModelTests/MarkSplit.lean`): the sticky reset run
    by the call, its start, iteration and finish own steps, their run
    accounted with no change, and the discipline kept across them, the
    record in progress not idle and parking the call's reference, the
    finish idle again. A whole own walk among other threads realizes
    `MarkResults` on what it marks (`MarkMtCall.realize_ret`, the
    entry below). `Discipline.callOne` bounds the call's records before a walk
    step; the raw `OwnStepM.walk` checks only the state after it. `MarkSplit.finish`
    now asks that every object the record reserves be marked
    (`res ⊆ done`), so a record can no longer finish with an object it
    reserved left unmarked.
  - The call's own `lean_mark_mt` among other threads realized
    (`LeanObjectModel/MarkMtCall.lean`; trusted definition
    `MarkMtCall.Ret`, the statement): from a state of the discipline at
    which the call is idle, an own step starting its walk, a run of
    other threads' steps and the call's own that keep it marking, and an
    own step after which it is idle again, the start's record, of the
    call's, roots `w` and reserves the `MarkSet` `M` of `w` over the
    heap at the start, and at the finish each object of `M` holds
    `markMtRc` of its count at the start, its count word so written
    (`MarkMtCall.realize_ret`). This is the contract's return restricted
    to the marked objects' heap entries and count words
    (`MarkResults.ret_local`): the contract's whole-heap comparison is
    not claimed, other threads changing other objects meanwhile, nor
    the marked objects' other bytes (an unused capacity's, which an
    assumed step may rewrite). Proved through an invariant of the states between
    the start and the finish (`MarkMtCall.Inv`), kept by another
    thread's step (`OtherStep.markMtCall`, through
    `OtherStep.callFrame`) and by the call's own (`OwnStep.markMtCall`:
    an iteration of its record writes what it reserves, each object
    once, an iteration of another record's writes apart from it, a
    caught failure is excluded by `OwnStepM.walk`, and the finish, by
    `MarkSplit.finish`'s `res ⊆ done`, has marked all of `M`, its
    encodings giving the count words). Tested
    (`tests/LeanObjectModelTests/MarkSplit.lean`): the sticky reset run
    as the call's start, iteration and finish, its object at
    `markMtRc` of its count at the entry, its count word so written.
    Not claimed: the caught failure interleaved (the call's walk does
    not fail: the callers modelled let `std::bad_alloc` propagate),
    every byte of the marked objects in the realization's comparison
    (the byte frame for reserved objects is stated, `OtherStep.callBytes`;
    carrying it into `MarkMtCall.Ret` is a follow-up).
  - The call's marking of what its suspended callers also hold
    (`LeanObjectModel/RelySteps.lean`; trusted definitions `OwnStepM`,
    `OwnStep`, `Discipline`): a walk parks the call's references and its
    caller's (`hf`, a suspended frame of the same thread, whose
    references the runtime's `lean_mark_mt` counts as the thread's;
    `OwnStepM.walk`'s `calls` and `Discipline.callParked` bound the
    call's records' parked references by `mine + hf`). The own-step
    relation is indexed by two protected sets (`OwnStepM A Q₀ Q`): `Q₀`
    for its primitive, allocator and update steps, `Q` for what its
    marking's start may reserve (`MarkSplit A Q`), `OwnStep A Q` the
    diagonal; `GRun.callMut` takes `OwnStepM A Q₀ Q` runs, so the
    walk's reservations are checked against the discipline's full `Q`
    where the caller's frame, which may now be parked, no longer keeps
    an object it lends for in-place updates `GState.UnparkedReach`.
    Nesting: a callee's walk parks its frame's references
    (`RunState.calleeHf`: the caller's frame and what the caller keeps),
    within the caller's `mine + hf` seen through `resume`
    (`OwnStepM.resume`). A root the caller lends directly, every parked
    reference the frame's (`mine = 0 < hf`), is admitted, as the
    runtime marks it; a root reached only through a field of another
    object stays outside the rule. Tested (`tests/LeanObjectModelTests/MarkSplit.lean`,
    `parks_frame`): a leaf at count 2, one reference the call's and one
    its frame's, nothing protected: the start of the call's marking of
    it is an own step parking both (`callParked` 2, `mine` 1) and keeps
    the discipline.
  - A call's operations over the global invariant
    (`CallGlobal.lean`), sequential: each operation of a call
    (`CallStep`), under its own ledger condition at the state where it
    runs (`StepLedgerOK`: a retain, by zero too, its object not being
    deleted; a drop, `DropLedgerOK` on the heap it runs on; a write in
    place or a free that changes anything but the count of an object at
    count 1, its body or a header field such as the tag, or a byte of its
    extent past `m_rc`, or removes it, `StaleOnly` and no entry from the
    object; each clause matched on
    the step's change of the heap, the bytes and the tokens, so a drop is
    not taken for a retain), keeps
    `CallGlobal`, `GlobalInv` with the references outside the call and
    the call's own, the ledger from before the call followed by the skips
    the run recorded (`CallStepSkips`, `TraceSkips`), each a
    `skippedInc` or `skippedDrop` at an untracked raw count after its
    step, sticky-drop or frozen (`UntrackedSkips`); so a legal run each
    of whose steps meets its condition does (`LegalRun.callGlobal`,
    `RunLedgerOK`), and a return leaves `GlobalInv` with the result's
    reference (`CallPost.globalInv`). The run admits a pending transfer
    on an object the call reads that no drop of the call can exhaust. A
    skip the call records names an object at a sticky-drop or frozen
    count after the recording step (the only counts it can then have),
    which no later drop frees (`UntrackedSkips.not_freed`), and the call
    keeps it untracked. For a run whose operations are not known, a
    callee's, the premise `CallReads` (no entry discounting an edge of
    an object the call reads, each attributed increment backed by its
    edge, and each entry about one at a tracked count a `stale` edge or
    about a kept object, `Kept`: one whose balance on the ledger,
    `keptBalance`, over a base of references outside the call is at
    least one, one at an untracked count, or one of balance at least
    zero an owning edge from a kept object reaches; a drop margin, not
    a liveness witness) gives every step's condition and holds at the
    next state, every operation keeping a kept object's body
    (`CallGlobal.stepLedgerOK`, `CallReads.next`, `CallStep.keeps`,
    `LegalRun.callGlobal_reads`, `CallPost.globalInv_reads`). `DecEach`,
    under each drop's condition at the view it runs on
    (`DecEach.globalInv`, exactly its drops' skips, `DecEachSkips`) or
    from the premise over what the words reach
    (`DecEach.globalInv_reads`), and the owned `ThunkGetOwn` of a forced
    thunk (`ThunkGetOwn.globalInv_forced`, exactly the increment's) as
    one step each. Application and forcing (`ApplyGlobal.lean`): from
    `GlobalInv` with the closure's and the arguments' references among
    the threads', the earlier skips at untracked counts, the counts in
    range, `CallReads` and the layout and storage of what the call reads
    at entry (`CallState.ReadsLaid`, `CallLaid.lean`: the bytes lay out
    the view off exceptions none of which the call reads, and every
    object at a tracked count it reads is allocator-backed and packable,
    as `EntryOK.storage` has it), every callee legal at
    the layout of its entry (`CodeSpecs.LegalLaid`, which gives the
    sequential `CodeSpecs.Legal` too, `CodeSpecs.LegalLaid.legal`), every
    return of `Apply` (`Apply.globalInv`) and of `lean_thunk_get_own`
    (`ThunkGetOwn.globalInv`) leaves `GlobalInv` with the result's
    reference, and of the forcing of a thunk the caller keeps
    (`ThunkForce.globalInv`) with the outside references as they were
    (the value's reference the thunk's, the value returned borrowed),
    `ThunkForce` the forcing by one thread (a shared thunk, whose
    forcing may mark the value or wait, is outside it, as
    `ThunkForcePre`'s `Unshared` says; forcing also asks that clearing
    the thunk's slot keep kept the kept target of each entry without a
    source at a tracked count, `ThunkKeptOff`, which fails when only the
    slot's edge keeps such a target; objects only `stale` entries or no
    entry are about may lose their witness), each with
    `CallReads` and the layout on the result and some skips appended at untracked counts
    (which skips is stated of each code's run, `CodeCall.globalInv`, not
    of the application), through every arm at every depth
    (`ApplyAux.callGlobal`: `DecEach`, `fix_args`, `ReleaseClosure`,
    `OverCall`'s and `OverReturn`'s arms, and each code's run,
    `CodeCall.globalInv`, by `LegalRun.callGlobal_reads` and
    `LegalRun.readsLaid`, with the tokens the application keeps over it
    among the roots); the sequential theorems stay as they are. No
    sequential entry (`EntryOK`) is asked, so neither its `RCSoundMT` nor
    a closed heap: an object whose physical edges exceed its count (a
    `stale` edge into an object at count 1 besides the call's reference,
    say) is covered, its edges counted as `GlobalCount` counts them, and
    an object the call does not read need not be encoded. `CallReads`
    does not follow from the sequential preconditions (`EntryOK`,
    `RCSoundMT`), which state no ledger; it holds with an empty one
    (`CallReads.nil`), and at a lifted call's entry the discipline gives
    it (`Discipline.callReads`, below). It is sufficient, not exact: a
    drop's margin is asked of every object the call reads, not of those
    its run touches (a run whose steps are known is covered by
    `RunLedgerOK` directly). Non-vacuity
    (`tests/LeanObjectModelTests/CallGlobal.lean`): a call dropping a
    capture at a frozen count, from a ledger with an earlier skip of it,
    every `TraceSkips` of the run exactly the drop's skip; a pending
    transfer on an object the call holds that no drop of the call can
    exhaust, admitted by every step's condition and by `CallReads`, the
    object kept by the pending drop's credit, not by a bound on the
    references outside the call alone; a pending acquisition with no
    lender on a string at count 1, over the invariant, which the call's
    drop exhausts, rejected; a thunk at a stuck count whose closure only
    the slot's edge keeps, the premise holding before forcing and
    failing after the slot is cleared, so `ThunkKeptOff` fails, which
    holds with one reference outside the call; a `DecEach` whose first
    drop changes the count the second drop's condition is evaluated at,
    including one where that condition fails though the one at entry
    holds; a retain of an object at count 1 with an entry from it,
    admitted by every step's condition, and a retag of it or a write past
    its count with the heap unchanged, rejected; a
    drop that leaves the view as a retain would, not asked the retain's
    condition; a two-step run whose skips are
    its drops', in order; `DecEach` and
    `lean_thunk_get_own` at a frozen count, each with exactly its skip;
    the release of a shared closure with a `stale` edge from itself to a
    frozen fixed argument (one `skippedInc` appended, the `stale` entry
    kept, the closure alive); and the premises of `Apply.globalInv` and
    `ThunkForce.globalInv` discharged together on actual returns (the
    identity closure applied, the lazy thunk forced), and of
    `ThunkForce.globalInv` and `ThunkGetOwn.globalInv` on a thunk whose
    value is a heap object (a string a closure captures): forcing leaves
    the string's reference the thunk's, and one more for the caller
    fails there; `lean_thunk_get_own` adds the caller's; and the
    identity closure at count 1 with a `stale` edge into it, from an
    object another thread holds whose bytes encode nothing, applied to a
    string: no `EntryOK` holds there and the bytes lay out the view only
    off that object, while `GlobalInv`, `CallReads` and the layout of
    what the call reads hold, and the return keeps all three, the string
    encoded; and the same modelled free of the string, which the call
    holds the only reference to, admitted both from there and from a
    view whose block for the string is recorded at another size than
    its extent: on the second the layout and the invariant hold but the
    storage does not, so the free is rejected.
  - The caller's part over the global invariant (`GlobalFrame.lean`):
    the global form of `StepFrame` and `CallPost.keeps_repr`, for a
    call's run, an application and the forcing of a thunk, across the
    call's own transitions (sequential: another thread's steps are not
    framed, so this is not a rely guarantee). The
    protected objects (`GlobalProtected ext L H`) are what the
    references outside the call reach through owning edges
    (`OwnedReach` on the entry ledger), not physical reach: an object
    reached only through a `stale` edge may be one the call holds at
    count 1, and is written or freed. The frame (`HeapFrame` on a set
    of objects, `GlobalFrame` on the protected ones) keeps their shapes,
    their blocks, their untracked counts untracked and the bytes past
    `m_rc` and of the caller's reserved blocks. Every operation of a
    call keeps it under its ledger condition (`CallStep.globalFrame`: a
    protected object is never the call's at count 1 with only `stale`
    entries, `CallGlobal.not_protected`; a drop exhausts none,
    `GlobalCount.protected_not_exhausts`), so do a legal run and a
    return (`LegalRun.globalFrame`, `CallPost.globalFrame`,
    `CallPost.globalFrame_reads`; every observed state, on an abort
    too, `CallPost.globalFrame_trace`), every return of an application
    through every arm at every depth (a return: an abort, an
    over-application's first callee's say, is not covered) (`ApplyAux.globalFrame`, `Apply.globalFrame`: the
    releases, `fix_args`, a tagged scalar's drops, the code's runs with
    the application's kept tokens outside, an over-application's
    retirement, free, increments and drop), and the forcing of a thunk
    `t`, on a return, on what the references outside reach neither
    from `t` nor through it (`GlobalProtectedOff`; `ThunkForce.globalFrame`,
    `ThunkGetAny.globalFrame`, `ThunkGetOwn.globalFrame`, and from the
    invariant at entry `ThunkForce.globalFrame_inv`,
    `ThunkGetOwn.globalFrame_inv`). A local
    representation whose footprint is in the frame survives
    (`CallPost.keeps_repr_global`, `Apply.keeps_repr_global`,
    `ThunkForce.keeps_repr_global`, `ThunkGetOwn.keeps_repr_global`;
    `Footprint.globalProtected` and `Footprint.globalProtectedOff` give
    the footprint premise for a word the caller keeps, a reference
    outside the call (`0 < ext w`), when no entry of the ledger
    discounts an edge of the footprint and, for forcing, it avoids the
    thunk; a forced thunk's get keeps the whole frame,
    `ThunkGetOwn.heapFrame_forced`). Tested
    (`tests/LeanObjectModelTests/GlobalFrame.lean`) on the application
    of the identity closure that a `stale` edge from the caller's
    object points to, freed while the frame holds (so not protected),
    and on a forcing that frees the closure only the thunk reaches
    while a string the caller holds apart keeps its representation,
    and on the owned get of the forced thunk, which keeps the whole
    frame, the thunk and its value included, while the value's count
    moves.
  - Calls that write, among other threads, over the owned footprint
    (`OwnedFootprint.lean`): the owned footprint of a word
    (`OwnedFootprint H L w`, `OwnedReach` from `w` on the ledger `L`,
    the physical `Footprint` without the `stale` edges), inside the
    physical one and all of it when each source–target pair of it keeps
    an owning slot (`FootClean`); the protected objects are the owned footprints of the
    references outside (`GlobalProtected.ownedFootprint`), and under the
    discipline a visible object's footprint is clean
    (`Discipline.footClean`), so `RelyPublish.lean`'s `GRun` lemmas need
    no owned form. What `Rely` needs, restated: of the other threads'
    steps `Rely` on the protected set, of the call's own steps only its
    shapes, from any state agreeing with the entry on them
    (`Interleaved.sameShape`), so a word whose physical footprint is
    protected keeps its representation and value
    (`Interleaved.boxed_on`, `Interleaved.valueAt_on`); with the owned
    footprint protected, the other threads' RC steps need only protect
    it (`EnvRC.mono`) and the word read a clean footprint
    (`Interleaved.valueAt_owned`, `Interleaved.valueAt_owned_field`).
    The frames of a call's run, an application and a forcing give the
    own-step premise (`GlobalFrame.sameShape_ownedFootprint`,
    `HeapFrame.sameShape_ownedFootprintOff`). Another thread's modelled
    step adds no `stale` entry from a surviving object off the deletion
    list, from a state in deletion shape (`EnvStep.stale_eq`). Tested (`tests/LeanObjectModelTests/OwnedFootprint.lean`)
    on a `stale` edge's target, in the physical footprint and not the
    owned one, freed by an application whose frame keeps the owned
    footprint's shapes and not the physical one's (no `Rely` step on
    the physical footprint); on another thread's RC step and a forcing
    that frees a closure, the string the caller keeps read at the end,
    at the heap level; and on a call's increment of
    the single-threaded constructor it holds (no `Rely` step) among
    another thread's committed drop of the shared box that constructor
    owns, the box read as `7`; and on a parent with a `stale` slot,
    whose target is outside the protected owned footprint, asked no
    protection and freed by the call, while its clean field is read at
    the heap level (the model's boundary's example, below: over run
    states its state is one of the global invariant and of no discipline
    lending the call the parent). The run-state framed segments
    (`FrameSeg`, `GRun.sameShape_owned`, `GRun.valueAt_on`,
    `GRun.valueAt_owned`, `stale_le_of_skips`) are retired: the
    operations' runs among other threads (the primitives, the closure
    and big-number contracts, a whole application, and now a
    single-threaded forcing, `ThunkForce.ownRun`) are runs of
    `OwnStep`s, for which their premises are derived (below). One
    forcing case `FrameSeg.force` framed was lost with it until HKEEP:
    a closure capturing a protected shared object the caller also holds
    directly, which the claim's `keepQ` then rejected. Now `keepQ`
    speaks of stable slots only, a closure slot is not one, and
    `ForceDom` asks nothing of what the closure captures, so capturing
    a protected object no longer keeps `ThunkForce.ownRun` from
    covering it (the application must still meet `ForceDom`'s
    `ApplyDom` at the claim state, `ReleaseDom` included for an
    exclusive closure); the fixture builds that claim and re-establishes the
    discipline after it (`OwnForce.lean`), not a whole forcing run of
    such a closure. The other case left outside, a
    parent with a `stale` edge, is outside the discipline by design.
  - The model's boundary, a parent with a `stale` edge: a word the
    call or its caller sees that is a `stale` source (a `stale` entry
    from it on the ledger) is outside the discipline, which admits no
    `stale` source `Visible` off the deletion list
    (`Discipline.staleSource`). The test is on the source, not on the
    footprint's cleanness (`FootClean`): a parent with two slots to one
    child, one of them `stale`, has a clean footprint and is still
    excluded. This is
    a boundary, not a gap: the runtime writes a `stale` edge only in the
    middle of an operation on its source, by the thread deleting it or
    by the one thread holding it (between a slot's drop and its store,
    `lean_ctor_release`, `lean_array_uset`, `lean_array_uswap`,
    `lean_st_ref_put`'s single-threaded path, or a compiled reset cell
    until it is reused or freed), so the caller does not read through
    such a source while a call runs; a caller holding one is in the
    discipline only while the source stays invisible: its reference
    outside the frame it lends the call (`hf`), and no reference of the
    call's or the caller's (`mine`, `hf`) reaching it through owning
    edges (the tests' `not_discipline_parent`, a parent held in `mine`). The run-state
    theorems, which start from the discipline, say nothing of it; a
    clean field of such a parent is read at the heap level only
    (`Interleaved.valueAt_owned_field`, the other threads' side and the
    ledger bound its premises), tested in
    `tests/LeanObjectModelTests/OwnedFootprint.lean`, beside that its
    run state is one of the global invariant and of no discipline whose
    frame lends the call the parent.
    For runs of the call's own steps (`OwnStep`, so the closure and
    big-number contracts and a whole `lean_apply_n`, `ApplyAux.nestRun`,
    whose code's runs, those `CodeRunsAt` gives for the codes'
    sequential executions, may have the other threads' steps inside them, and the
    in-place updates of what the caller lends the call, `OwnStepM.update`
    outside the own steps' protected `Q₀`, as in `GRun.callMut`) among the
    other threads' (`OtherStep`, protecting `Q`), from a state of the
    discipline, the premises of those forms are derived
    (`OwnedFootprint.lean`, *Runs of the call's own steps*): for a word
    the caller holds whose footprint the call's own steps protect, its entry owned footprint keeps its shapes,
    no `stale` entry from it is on the ledger at any state reached, its
    footprint is clean there and its owned footprint unchanged
    (`GRun.ownedKept`, `GRun.sameShape_owned_run`, `GRun.stale_owned`:
    the other threads' side, `henv`, and the later ledger's bound,
    `hs`, with no premise on the other threads; a frame from a state
    reached keeps the entry owned footprint when the frame's references
    outside the call count the word, `GRun.sameShape_globalFrame`);
    given the layout at entry (`s₀.Laid`), it and a field it owns are
    read at the end through the run's own
    bytes (`GRun.valueAt_owned_run`, `GRun.valueAt_field_run`, no
    publication premise), and through an application's output bytes
    (`ApplyAux.valueAt_kept`); and on heaps the run is one of `Rely`
    steps on the protected objects (`GRun.interleaved`,
    `GRun.interleaved_rely`, `GRun.valueAt_interleaved`: `Interleaved`'s
    step premises derived, no ledger). Tested
    (`tests/LeanObjectModelTests/OwnedRuns.lean`) on `apply_oversat` of
    a multi-threaded closure the call holds, beside a protected box the
    caller holds: in the callee frame's run that `OverCall.composeRun`
    composes, another thread releases its reference to the closure
    (`OtherStep.releaseLive`), and the drop after the call frees it (a
    composition with another thread's step inside the contract's
    segment, not a run witnessing the identity's contract outcome,
    which the release's change of the view would break);
    over that run the box's footprint is kept and clean, no `stale`
    entry from it, and it is read as `7` through the run's own bytes at
    the end, with nothing assumed of the other threads or the reader;
    and on a whole `lean_apply_2` (`ApplyAux.nestRun`, every domain
    discharged), where a protected `some` constructor the caller holds
    is read as `some 7` through the application's output bytes
    (`ApplyAux.valueAt_kept`), its footprint, an edge in it, clean at
    the end and its field read as `7` (`GRun.valueAt_field_run`); and
    on `PendingEdge`'s run, where the call sets in place the
    single-threaded ref the caller lends it (no `Rely` step on all of
    `Q`), the multi-threaded box the caller holds is kept and read as
    `7` through the run's bytes (the layout carried by `GRun.laidMut`).
  - Milestone 4's exit over the global invariant: its
    frees, copies and `ensure_exclusive` are all restated over
    `GlobalInv`, so no milestone 4 domain that assumed `RCSoundMT` is
    left without a `GlobalInv` form, and so are its ownership lemmas
    `Uniq.sole` and `exclusive_frame` (`OwnershipGlobal.lean`). What remains is not a `GlobalInv`
    domain gap: `mi_free`'s raw-block arm (a pending block the caller
    owns) is not restated, as it assumes no count soundness; and the premises
    on the other threads (`DropLedgerOK`, `StaleOnly`, and for a
    result's value the absence of a reachable `stale` source) are not
    derived.

    Missing:
    - byte frames for deletion-list nodes: a deletion's step takes the
      bytes it reads as premises (`DelScanRead`, `DelFreeRead`: an object's
      tag and loop bound when the loop starts on it, the next slot's
      word, the size its free reads; `LinkAt`: a queued node's link; `CountWordAt`: a
      dropped child's count word; a pushed or popped node's top header
      bytes readable), not derived from a frame on the
      deletion list's nodes kept by every other step, the call's and the
      other threads'; nor is the agreement with the ghost body of the
      slots the loop skips (boxed scalars, null optional slots), which
      no premise asks (to come with the atomic model, below);
    - split marking: that another thread's split marking interleaved
      with the call's and other threads' steps realizes `MarkResults` on
      what it marks (proved for the call's own walk,
      `MarkMtCall.realize_ret`, and for any marking's own steps alone);
      the caught failure of the call's walk interleaved (its record's
      `fail`, which `OwnStepM.walk` excludes);
      a concrete cleanup run spending a parked reference (`spendLive`
      and `spendDel` are exercised by the general lemmas, not by a
      fixture; a `spendDel` fixture needs a `DelStep.start`'s bytes);
      a split marking of a borrowed root (`start` asks a parked
      reference to the root itself, narrower than `MarkPre`); a byte
      frame for reserved objects (`OtherStep.reserved` keeps heap
      entries, not unpinned bytes, which a realization comparing every
      byte of the marked objects would need: `MarkMtCall.realize_ret`
      compares their entries and count words, which the finish's
      encodings pin);
      a marking history for the records at a run's entry (that each is
      a walk's from its start; `markedShared` gives only their counts);
    - for the global invariant, among other threads: the operations'
      runs are runs of `OwnStep`s, an application and a single-threaded
      forcing included (`ApplyAux.nestRun`, `ThunkForce.ownRun`), for
      which the premises of the owned-footprint reads are derived
      (above); the multi-threaded forcing too (`ThunkForceShared.winnerRun`),
      and a parent with a `stale` edge is the model's boundary (above).
      At the heap level, `EnvRC` picks each step's RC state afresh, so
      its bridges keep the `stale` bound as a premise (`hs`); a run over
      run states needs none (`GRun.interleaved_rely`). That an
      application's code's run is a run of the step rules is derived
      from its contract among other threads (`ILiftsAt.codeRunsAt`: its
      operations the callee's own steps, the other threads' steps
      between them those a lifted run of the execution takes,
      `ILiftTrace`, `ILifts` asking the rest after every such step), and for a
      code no other thread interferes with from its sequential contract
      (`CodeLiftsAt.iLiftsAt`) under the
      lift's conditions on the code's entry (`LiftEntry`, the entry on
      `GRun.call` below). The ledger premise (`CallReads`, `LiftEntry.reads`
      at the base `κ.g.held - κ.mine`) follows from the discipline at the
      call's entry (`Discipline.callReads`: what the call reads is
      visible, so no entry discounts its edges; a credit or a parked
      lender funds a root; a lender's chain of owning edges keeps its
      target, `Kept.edge`), with no premise but the globals' roots
      (`hroots`): no tracked object is undercounted and no `reset` has
      weight 0 (`Discipline.ledgerWF`, at every object, whatever `Q`:
      `Discipline.noUndercount_of_tracked`, `Discipline.no_zero_reset`),
      and every attributed increment's tracked target the call reads is
      kept (`Discipline.hedge_kept`, from `Discipline.hedge_of_writers`:
      the target's writer's lender, its destination or its copy's
      source, has an owning edge to it and is parked by the writer, so a
      funded root; a destination has no negative correction,
      `EdgeWriter.WF.noNeg`, a copy's source none when tracked by
      `ledgerWF`, and an untracked one is kept whatever its
      corrections, `Kept.untracked`; tested
      composed with `Discipline.callReads`, `PendingEdge.lean`). The
      interim premises `hneg`, `hzero` and `hedge` of `callReads`,
      `callReads_at` and `callReads_lift` are so derived and were
      dropped in place (D2e). The same holds at every lifted state of a
      call (`Discipline.callReads_lift`: the lift's ledger the anchor's
      followed by the run's skips, the premise concluded on the
      anchor's ledger, its globals rooted, `hroots`). It is not
      preserved by the other threads' steps (its base is the anchor's)
      but applied again after one, once the state reached is
      re-anchored as a lift (`RunState.eq_lift`) and `hroots` holds
      there, from the discipline the step keeps (`OtherStep.discipline`,
      `ledgerWF` included: `EnvStep.ledgerWF`); tested after another
      thread's update (`PendingEdge.lean`), at a lift whose call holds
      what its anchor's did not and at one with a nonempty suffix, the
      premise on the anchor's ledger alone (`RelySteps.lean`).
      `ledgerWF` is kept by every step (`EnvStep.ledgerWF`,
      `OwnStepM.ledgerWF`): a skip is recorded only at an untracked
      count, a marking's corrections are nonzero and of objects it
      leaves at `LEAN_RC_STICKY`, an undercounted count with its
      releases in flight added stays at or below `LEAN_RC_STICKY_DROP`
      (`GState.LedgerWF.bound`, kept by `EnvStep.keepsBound`; an untracked
      count that is not undercounted may become tracked, a pending
      release committing at `LEAN_RC_STICKY_DROP`; another
      thread's drop is split, OPSPLIT 1, so a release that passed
      `lean_is_never_freed` before an increment froze the count and
      commits after it raises the frozen count, by at most
      `threadBound` in all, `GState.PendingWF.pendRel_le`), and an
      address without an
      object carries no such entry (`GlobalCount.target_live`), so an
      adoption there starts clean. A persistent object may be
      undercounted (a quiescent `lean_mark_persistent` rewrites a frozen
      count with a skipped increment to 0); the discipline's `Q`-scoped
      `skipped` and `undercount` fields, which asked a frozen count of a
      protected object with a skip or a negative correction and so
      rejected that history, were removed (PROTECT0), so
      `Discipline.protect` asks no separate ledger premise, only an idle
      call (no reservation or mark of the call's own) whose frame holds
      the object, shared (its `hsk`, `hun` dropped; `Discipline.protect_nonzero`
      kept as a wrapper), and `Discipline.step` takes no `hskip` or
      `hreset`: its proof used them only to rebuild the removed fields
      and to bound a protected multi-threaded count's corrections, which
      the post-state's `ledgerWF` now gives (it does not imply them: it
      admits an undercounted object at count 0 and says nothing of
      which state recorded a reset).
      Tested: the persistent-skip history in the discipline with the
      object protected (`RelySteps.lean`, `PersistSkip.discipline`). Tested: states of the invariant that `ledgerWF`
      rejects with nothing protected, a tracked count with a negative
      reset or a skipped increment, and a zero reset (`RelySteps.lean`).
      A code's run among other threads' steps,
      re-anchoring at each state they reach (a lift up to the ledger's
      counts, other threads appending entries and prepending `stale`
      ones), is A3d's. Toward deriving those, the
      discipline records each
      pending acquisition's lender (`GState.pend`, `Discipline.pendWF`:
      a reference parked for it, or a chain of owning edges to it from
      an object a reference is parked to or from a persistent one; one
      lender for a batch, `lean_inc_ref_n`'s), and its commitment asks
      of every object. So, no object a drop of the call's can exhaust
      being undercounted (`Discipline.noUndercount_of_exhausts`: it is
      tracked, `DropExhausts.tracked`, and `ledgerWF`), every entry
      without a source about such an object is a zero reset
      (`Discipline.noSrcless_of_exhausts`), so none
      (`Discipline.src_of_exhausts`): not a pending
      increment, nor an increment pending on an edge (`edgeInc`: its
      writer's record names a lender, an owning edge to the word from
      the destination or the copy's source, both parked,
      `EdgeWriter.WF.lend`), nor a pending drop or positive correction.
      `Discipline.dropPreGlobal` asks nothing of the ledger (its `hL`
      dropped, D2e), nor do `CallStep.liftDropOp` and
      `DecodeDecimalLit.ownRun` (their `hL` dropped), nor the drop
      domains (`DropDom`, `DecEachDom`, `ResumeDropOK`, `ReleaseDom`,
      `ApplyDom`'s over-application case, `LiftStepOK`'s drop case) nor
      the releases' and over-applications' premises
      (`ReleaseClosure.ownRun`'s `hsh`, `OverCall.ownRun`'s and
      `OverCall.nestRun`'s `hdrop` and `hret`, `FixArgs.ownRun`'s
      `hrel`: their ledger clause dropped, DROPDOM). Another thread's acquisition
      within the run is two steps of its own, the check and the add
      (`PendStep.begin`, `PendStep.commit`, `EnvStep.pending`), so other
      steps interleave between them; the add asks the headroom bound at
      the count it finds, strictly above `LEAN_RC_STUCK_ST` (a local
      inequality, `Headroom.lean`'s bound at the resulting count; the
      `Headroom` predicate, which counts the `incPending` entries of
      whichever state's ledger it is given, is not assumed);
    - the link from the accounting to the runtime's steps beyond the
      RC primitives and the steps `RelySteps.lean` assumes (other
      threads' non-RC writes to objects they hold exclusively, and
      compacted regions' loads): `Rely` alone does not require other threads'
      count changes to be the modelled primitives, and `CallRun` does
      not require `CountsFollow` (the accounted run of a traced run,
      `TRun.accounting`, does of the call's own steps);
    - for a call among other threads (`GRun.call`): that other threads'
      steps keep the domain of the call's next own step (its bytes,
      `DropLedgerOK`, `StaleOnly`), which is a hypothesis at each own
      step; for the accounting on what the call writes
      (`RelyAccounting.lean`), the end-to-end premise on the other
      threads (the bodies and the `stale` entries at `W` kept) at the
      addresses of `W` outside `Q` that are absent or that other
      threads reach at the step: one the call will allocate, before it
      does, and one it has freed, after (other threads may allocate
      there), and an object other threads reach (on `Q` and on
      allocated objects they do not reach it is derived,
      `TRun.balanced_protected`); for an application through a closure
      (nested in the caller's run, `OwnNest.lean`, `OwnApply.lean`),
      that the code's contract among other threads holds at its entry,
      each observed execution's operations in their lifted domains and
      the rest after every other threads' step each event may be
      (`ILiftsAt`, in
      `ApplyDom`, from which `ILiftsAt.codeRunsAt` derives the code's
      run: see its entry above), and that its executions among other
      threads are the code's (`CodeSpec.ExecI`, the execution-projection
      obligation); the interleaved application relation, selecting a
      code's outcomes among other threads (`PostI`; `ApplyAux` selects
      `Post`'s), and a concurrent application whose phases after the code run from
      the code run's own end rather than the contract's outcome, other
      threads' steps inside the application's phases (dispatch,
      `fix_args`, the scalar arm's drops, the release and `OverCall`:
      queued, A3d), and the contracts'
      domain conditions neither the discipline nor the layout gives,
      asked at the contracts' starts (a shared release's or a string
      drop's, about the root alone: its allocator backing if it can be
      exhausted, not a protected
      single-threaded object; an exclusive free's `StaleOnly` and
      allocator backing) and, for `OverReturn`'s drop, at the code's
      end, where no run from the start keeps them (what it frees
      allocator-backed, packable and not a task, no protected
      single-threaded object touched beyond `f` and its fixed
      arguments, `ResumeDropOK`: see the nesting entry above for why;
      the rest, decided at entry, and that `f` is still a closure, is
      derived);
      a code run's access evidence (a nested callee `GRun` may acquire
      what the caller kept, which compiled code may not read);
      for the call's in-place updates (`GRun.callMut`, `TRun.loan`): an in-place append (`lean_string_append`) to a valid string of a right operand built unchecked against `String`'s invariant (`lean_mk_string_unchecked` with a wrong length, bytes that are not UTF-8: no `String` value's object, `IsString.not_of_not_utf8Length`, so excluded for runtime values that represent their types, an extern returning `String` trusted to meet `IsString`; from a valid left operand whose result fits, no `UpdateAct`, `UpdateAct.stringAppend_iff`), and a push (`lean_string_push` called from C, not `String.push`) onto a valid string whose emitted bytes are not UTF-8 (a surrogate's; an out-of-range code point's are wrapped by its casts and masks and may be valid, an `UpdateAct.string`); for an increment pending on an edge (`edgeInc`):
      a writer's increments one slot at a time (`PendStep.resolve` is
      coarse, all the outstanding slots to one target in one
      `lean_inc_ref_n`, a copy's `lean_inc` per slot being that with one
      slot outstanding), and a writer's increment as a check and an add
      apart, as acquisitions are (`resolve` is one step under the coarse
      RC contract, so two copies' checks of one element at
      `LEAN_RC_STICKY + 1` interleaved before either adds, or a huge
      fill's chunks interleaved, are not runs of it; nor is an
      acquisition's check, `begin`, of a count earlier than the state's,
      as a relaxed load may return). Not missing, for the record: the writer's steps
      are steps of the run (`PendStep`: `start`, `store`, `resolve`,
      `finish`, within `EnvStep.pending`), the attribution checked at
      the run's entry and kept along it (`PendingEdgesWF`), the writer's
      lenders kept (`OtherStep.pendFrame`, the copy's source among
      `PendingOp.nodes`), its destination framed (`OtherStep.writerFrame`:
      references, deletion, reservation, `stale` entries), its heap entry
      and every byte of its storage kept by every other thread's step
      (derived from the access rule, `OtherStep.writer_unchanged`), no
      slot to it gained but by the stores rule, `DelStep.otherStep`,
      `AllocStep.otherStep` and `MarkCleanup.otherStep` deriving their
      writer premises from the discipline's records; no object has a
      live slot to a writer's destination, derived from the global count
      (`EdgeWriter.WF.unref`), and a slot naming its address from before
      the address was reused, `stale`, is admitted at its start
      (`PendingEdge.lean`'s `start_stale_admitted`); the writer records'
      `held`, `rc`, `noNeg` and `fill` are stronger than the runtime's
      code states: dst is a fresh object private to the writing thread
      until finish, so no real run is excluded; the entry check is of the
      ledger's consistency with the records, not of a record's runtime
      phase or provenance (a copy's record may enter with several
      outstanding slots, a sound over-approximation of interference);
      that compiled code obeys the step rules (`OtherStep`'s, `OwnStep`'s)
      and starts in the discipline; and the primitives'
      atomic steps interleaved with the call's own (those are
      `RelyRC.lean`'s); `BigTempQuiet`, and `BigTempLive` (the
      window at any count, derived for whole primitives from a labelled
      run, `TempRun.bigTempLive`), derived from the interference rules
      rather than assumed in the atomic model below whole primitives
      (`RCEnvStep`), with the attribution of the skips to the call's own
      checks (a check's observed value and the commit it resolves); that
      the runtime's run of a big-number call is a labelled run (`TempRun`,
      trusted), its temporaries the steps labelled; a holder dropped by
      a step other than one `Prim.decRef` (a holder stored in another
      holder, whose drop cascades), which `TempRun` does not label; and
      the residue's sign (`SkipsOrdered`) for a `BigTempLive` window not
      given by a labelled run, in the atomic model below whole
      primitives, where a commit checked before the count froze can
      move it out of the frozen band;
    - task completion among other threads: a pending task's null
      result represented under `GlobalInv`, `resolve_core` as a step,
      and the scheduler's access to tasks it holds no reference to;
    - the visibility part of the safe-publication premise
      (`ReaderAgrees`, named and trusted): that the reading thread's
      reader agrees with the run's bytes at every byte of the cut-down
      heap's stable footprint (`StableFootBytes (H.footOf p) p`), which is what a happens-before edge
      from each object's initialisation, and from each ownership
      handoff, to the call must give under the C memory model
      (kim-em/lean-c-ffi-proofs, `lean-verified-c-compiler`'s
      milestone 10). Its structural part is derived for a run
      (`RelyPublish.lean`: every modelled step keeps the bytes' layout
      off the deletion list and what the call may not see,
      `RunState.Laid`, `GRun.laid`; the footprint of an object visible
      at the end, held or borrowed, has no dangling slot, no node
      of the deletion list and nothing the call may not see, so its
      cut-down heap is encoded in the run's bytes, `GRun.footEncodes`, `GRun.safelyPublished_run`,
      `GRun.safelyPublished_reach`), and `GRun.valueAt` reads through
      the run's own bytes with no publication premise
      (`GRun.valueAt_run`) or through a reader given only `ReaderAgrees`
      along the cut-down heap's stable footprint
      (`GRun.valueAt_agrees`); the layout at the run's entry, and an
      assumed step's keeping it (`EnvStep.assumed`, as its global
      invariant, off what references among the other threads' do not
      see, so it may leave its thread's private object mid-update:
      the objects' encodings, not a byte frame, so a byte no
      encoding pins, such as an array's unused capacity, may change
      there, and a compiler refinement must not rely on that step to
      keep it), are trusted premises. In the atomic model
      (`Interleaved.valueAt_rc`), whose states have no bytes, the
      structural part stays a premise (`Interleaved.valueAt_rc_agrees`).
      The synchronization evidence the concurrent boundary carries moved
      to kim-em/lean-c-ffi-proofs.
  - Gaps:
    - `IsFun`'s code is checked against the operation
      rules only through a spec's outcomes (`CodeSpec.Legal`): that the
      compiled code's executions project onto them is the trusted
      premise, which stage 3's fixtures check on calls of compiled
      closures (`scripts/closures.sh`; not globals, or externs such as
      a `panic!` that returns);
    - the code's entry state is derived from the caller's (`EntryOK` on
      the closure and the arguments, `ReleaseClosure.entryOK`), and the
      caller's from `ApplyPre` (`ApplyPre.entryOK`: `ApplyPre` now asks
      for a consistent view, 64-bit argument words and the reach of the
      closure and the arguments in a drop's storage, what the code's
      entry needs); the reference counts through the release are
      balanced (#38's `ReleaseClosure.rcBalanced`, ported).
      `ApplyUnderPre` is strengthened in the same way
      (`ApplyUnderPre.entryOK`), and so is `ApplyOverPre`
      (`ApplyOverPre.entryOK`);
    - the markings' walk is the trusted transcription of the C loop
      (`MarkStep`, checked against the runtime by the fixtures); general
      C++ exception handling around the runtime beyond a caught
      marking failure is not modelled;
    - multi-threaded and persistent objects under the `m_rc` premise,
      and any concurrent theorem about a call (see *Waiting on*).
  - Exit ("the closure and thunk contracts and the interference
    argument"):
    - the thunk contract is on main for forced thunks, as PLAN.md's
      milestone 5 scopes it, and for `lean_thunk_get_core`, which its
      contract table names, on the single-threaded path;
    - the closure contracts are partial: from a caller's entry state,
      with heap arguments and heap captures at any count, multi-threaded
      included, the saturated application at any arity
      (`applyN_callPost_of`; `apply1_callPost`, `apply2_correct`),
      over-application of a closure missing any number of arguments
      (`apply_overN`, through `lean_apply_m`, which releases the
      closure before its code runs, capture preservation derived by
      `ReleaseClosure.entryOK`, or `apply_oversat`, which retires an
      exclusive closure or increments a shared one's captures for the
      call and releases it after) and
      under-application at any arity (`applyUnderN`, `fix_args`'s new
      closure from an entry state on it alone, `FixArgs.entryOK`), each
      the correctness of a successful outcome (`apply_overN` given the
      rest's application succeeded too), not a guarantee that one
      exists; the
      saturated one-argument application's entry state is derived from
      `ApplyPre`, under-application's from `ApplyUnderPre` and
      over-application's from `ApplyOverPre`, and `applyUnder_correct`
      (with no entry state) keeps its count premise and tagged-scalar
      arguments; a return is proved for a saturated call at any arity
      (`applyN_returns_on`) and the first call of an over-application
      at any arity, on the arm the runtime takes
      (`apply_overN_first_returns`); the application of the first
      call's result is another application with its own promise, whose
      entry state `apply_overN` recovers only from an application known
      to succeed as a whole. A binding's
      callability is one code-entry predicate at any arity
      (`CallableOnN`, with `CallableOn` and `CallableOn2` its cases; the
      runtime's callee states are its compatible entries,
      `ReleaseClosure.callEntry` and `OverCall.callEntry`, and an
      under-application's closure inherits it from an inheritable one,
      `CallableOnN.Inheritable`, the prefix clause a binding that only
      saturates does not ask, on the suffixes in the original domain
      with a compatible entry of its own,
      `applyUnderN_callable`; a compatible entry is the code's, which
      need not be one a caller reaches by applying the closure);
    - the interference argument is stated, with its invariant
      (`GlobalInv`), used with `Rely` in theorems about a call among
      other threads (`GRun.call`, `GRun.valueAt`), and linked to the
      runtime's steps for the modelled RC primitives as whole steps
      (`Prim`, `RelySteps.lean`), the protection of a call's objects
      derived from the ownership discipline (`Discipline`), which every
      modelled step keeps; other threads' allocation lifecycle is
      modelled (`AllocStep`), and their non-RC writes to what they hold
      exclusively, and compacted regions' loads, stay assumed
      (`EnvStep.assumed`), as do the step rules themselves and the
      discipline at a call's entry. The concurrent per-invocation statement,
      which would tie a compiled call's execution to such a run, waits
      on `lean-verified-c-compiler` milestone 10 (*Waiting on*).
      The interference argument's share of this package's part of the
      exit (PLAN.md, milestone 5: "Exit, this package's part of the
      source-level first exit: the closure and thunk contracts and the
      interference argument") is the argument itself: `GlobalInv`
      preserved under `Rely`, with its proofs. The concurrent theorem
      form is not part of it (PLAN.md:
      "Moved to lean-c-ffi-proofs's PLAN.md: … the rest of the exits,
      the concurrent theorem form …"), so the External item below does
      not hold it open. The open items that still complete the exit
      are REFST-TYPED, for the closure contracts, and, for the
      interference argument, OP3-5-DEL, DEL-INTERLEAVED,
      DEL-TASK-DEACTIVATE, DEL-RECORD-INV, RELAXRF-DROP, SKIP-LINEARIZE,
      OP3-LIFT, OP3-TEMP-PLACE, COPY-SRCDROP, GETWIN-2,
      IRUN-BUILD-PREFIX, IRUN-BUILD-HPUT, DROPFREES-HIADDR,
      RUNTIME-COVERAGE, SIZED-HEADROOM, OP3-6b, DEC-RENDER-COLD,
      DEC-RENDER-WARM, DEC-RENDER-INIT, DEC-RENDER-BRANCHES,
      DEC-ONCE-PREMISE and PERSIST-REACH,
      and, for a new contract that must exclude its case,
      ACQUIRE-ENTRY-SHARED's named entry condition.
  - Open, by name:
    - REFST-TYPED (REFST): typed over-application with exchanges, the
      `apply_over*_events` forms (`ClosureArity.lean`) for callees whose
      code exchanges refs, as `OverFresh` tests it at the code level
      (`tests/LeanObjectModelTests/RefSTThunk.lean`); closes when those
      forms are stated and proved.
    - OP3-5-DEL (Interference): the call's own deletion, its ledgers
      compared with the whole drop's up to `List.Perm` on the common
      atomic domain. For own-only runs this is proved:
      `OwnDelRunOnly.eq_final` (`LeanObjectModel/OwnDelPerm.lean`); runs
      interleaved with other threads' edges are DEL-INTERLEAVED.
    - DEL-INTERLEAVED (done; DEL-INTERLEAVED, from Interference): the call's split deletion
      run with other threads' edges between its steps (`SeqRD`) compared
      with the atomic landing; the own-only comparison is OP3-5-DEL's
      (`OwnDelRunOnly`). Exit: a comparison theorem over interleaved
      `SeqRD` runs, or a statement here of why the own-only comparison
      suffices. Done by the exit's first clause, "a comparison theorem over
      interleaved `SeqRD` runs": `SeqRD.cmp_landing`
      (`LeanObjectModel/DelCmp.lean`; DEL-INTERLEAVED-CMP, below). Proved (`LeanObjectModel/DelRecord.lean`,
      `LeanObjectModel/DelInterleaved.lean`):
      - the record's invariant at a run's end from `RecordJ` at its entry
        and the global invariant and the deletions' shape (`Inv`,
        `DelShape`) asked only at the split starts the run takes
        (`SeqRD.recordJ_at`, in `DelRecord.lean`), not at every cut;
        `SeqRD.recordJ` keeps its statement and is proved through it
        (`SeqRD.recordJ_at_premise`): a run that finishes a deletion and
        opens another release owes no `Inv` or `DelShape` until it splits
        again. A run entering mid-deletion still owes `RecordJ` there;
      - of the final drop's premises under the discipline: a child at
        count 1, single- or multi-threaded, has no thread's reference and
        only sourced ledger entries (`DisciplineS.final_unref`), and,
        multi-threaded and unmarked, no `stale` slot
        (`DisciplineS.finalMT_noStale`); the worklist's head is
        `Packable` given the address-bound question (DROPFREES-HIADDR),
        `A.top ≤ 2 ^ 48` (`RunState.Laid.packable_head`);
      - `DelKind` is a model restriction: external objects are out of
        scope (PLAN.md, the heap model), promises have no `OpaqueKind`
        case, and tasks are DEL-TASK-DEACTIVATE's (`DelKind.not_task`,
        `DelKind.not_external`).
      - the cut invariant at every cut of a `SeqRD` run (`PhaseCut`,
        `SeqRD.phase`, `SeqRD.phase_cut`, in
        `LeanObjectModel/DelPhase.lean`, with `DelPhaseEnv.lean` and
        `DelPhaseBytes.lean`), from an opening cut: at an open release
        the discipline, the layout and the tokens with the opening facts
        (`RelOpen`, which `OpenCert.relOpen` derives from a certified
        opening, the record's target shared a premise of it and of
        `PhaseCut.of_open`, which `SeqR.open_shared` supplies when the
        opening stretch is seeded with the discipline at the
        certificate's entry), at `idle` the first three
        (`PhaseCut.of_idle`). At each cut: the discipline and the ledger
        bound (`DisciplineS`, `GState.LedgerWF`; its global invariant
        and deletions' shape, `DisciplineS.inv`, `DisciplineS.deletions`,
        are `SeqRD.recordJ_at`'s premise at every split start's
        pre-state), the layout but for
        arrays the call holds exclusively (`RunState.LaidE`, `CallExcl`),
        the tokens; during the deletion its structure (`DelPhaseShape`),
        its open child record well formed (`RecordOKAt`, so `RecordJ`:
        `PhaseCut.recordJ`), the run's remaining owning reach shared, unmarked
        and unreserved (`RunPublic`, so `finalMT`'s unmarkedness at
        every push), and the bytes the run's steps read of its nodes
        as the loop's reads are modelled (`RunBytes`: the active node's
        from its cursor, the queued nodes' and their links; not the
        slots the loop skips, `delSlots`, nor a child's count word),
        which the split start lays from the layout, so an opening at a
        release owes no separate byte premise; an entry mid-deletion asks
        `RunBytes` with the rest of the cut. Each base edge of the call's
        owes its layout obligations (`OwnLayOb`), a premise by trace
        position, and `SeqRD.phase` asks the own steps' `Q₀` within the
        discipline's `Q`, each object of `Q` outside `Q₀` held in the
        frame `hf`, and the exempt arrays kept at each of the
        deletion's own edges and each other thread's edge;
      - allocator backing at every cut on ASSUMED-BACKING's opt-in route
        (`SeqRD.heapBacked_cut`: a `HeapBacked` seed at entry and
        `BackingKept` of each environment edge, the carry over
        `OtherStepT` `OtherStepT.heapBacked`);
      - the per-push bound at the push's pre-state: the cut's discipline
        gives the pushed child no thread's reference and only sourced
        ledger entries (`DisciplineS.final_unref`, by the count equation,
        `GlobalCount.margin_sources`). Survival of the rest of the
        deletion is not claimed: an object owned by one not yet queued
        can be freed later by the same deletion, if the drop of the
        owning field exhausts it;
      - the drop's domain at an open release
        (`PhaseCut.release_dropPreGlobal`; along a run, backing from the
        run, `SeqRD.release_dropPreGlobal`): the drop of the record's
        reference is in `DropPreGlobal`, the root shared by the cut
        (`RelOpen.shared`), given backing and the drop's scope
        (`DropScope`). Of the scope, packability of
        what the drop can exhaust but the root is derived at profiles
        with `A.top ≤ 2 ^ 48` (`PhaseCut.exhausts_packable`,
        `PhaseCut.release_dropPreGlobal_top`), the wider profiles being
        DROPFREES-HIADDR's; that it exhausts no task is
        DEL-TASK-DEACTIVATE's, open until task deactivation is modelled or
        ruled out.
      Open, in two parts:
      - DEL-COLD-TOTAL (done; owner: DEL-INTERLEAVED): `lean_dec_ref_cold`
        returns in its domain (`LeanObjectModel/DropTotal.lean`).
        `Deletion.exists_of_globalCount`: from the global count, the
        drop's ledger condition (`DropLedgerOK`), a held reference to the
        root and its final drop, a `Deletion` exists. The root's liveness is
        no premise: the held reference gives it (`GlobalCount.held_live`).
        `DropPreGlobal.exists_decRefCold`: from `DropPreGlobal`, a
        `DecRefCold` `.ok` outcome, at every root count. Decided: no
        premise on the root's count, because the model's `decRefCold`
        returns a count at every other count, and the root restriction
        stays with the conversion to `DecRef`
        (`DropPreGlobal.decRefCold_skips`). `DropPreGlobal.exists_decRef`:
        the same for `DecRef`; both are instances of
        `DropPreGlobal.exists_dropBy`, for any count primitive that frees
        only where `decRef` does. This is the model's totality:
        the runtime's direct call on a single-threaded count above `1` is
        outside its contract in every build (`DecRefColdPre`); it asserts
        in a build with assertions (`lean_is_never_freed`, lean.h:695) and
        otherwise returns without a write (object.cpp:474). Both theorems
        are about the model's loop, not the C worklist: the first's
        premises admit a final drop of a task, which the runtime hands to
        `deactivate_task` (object.cpp:417-419) and the second's domain
        excludes (`DropFrees`, as `DropPre` does). The
        proof simulates `delLoop` slot by slot (`scan_sim`, `run_sim`),
        the drops paid to each object counted per scanned slot, and
        bounds them by the count (`dropBudget`), so no object is queued
        twice and the loop ends within the support's length of iterations.
        Tests (`tests/LeanObjectModelTests/DropTotal.lean`): the loop's
        LIFO order, two equal slots, a survivor's count and a surviving
        cycle, the outcome at `DropGlobal`'s pending-copy fixture, the
        outcomes that delete nothing (a box at `-2` moved to `-1`, at `2`
        left unchanged), `DecRef` at the box at `2` (moved to `1`) and at
        the pending-copy fixture, the cold path's deletion at a root at
        `-1` with two changed survivor words and every byte between them
        kept; and a negative for each premise, the others
        holding and no `Deletion` existing (`N₀`: the global count; `N₁`,
        `N₂`: the ledger condition's target and source restrictions;
        `N₃`: the held reference; `N₄`: the final drop).
        `delRefs_count` moves to `LeanObjectModel/RuntimeFacts.lean`.
      - DEL-INTERLEAVED-CMP (done; DEL-INTERLEAVED; unblocked: its headline
        result compares against every `.ok` outcome, one existing by
        `DropPreGlobal.exists_decRefCold`):
        the comparison itself. Exit: a statement
        of which other threads' actions and which observations the atomic
        landing must reproduce (`DelSameResult` compares the view and the
        ledger, not the bytes; an edit tied to the other thread's action if
        the comparison observes run identity, which `EnvE_RDAt` does not
        fix), and the theorem over interleaved `SeqRD` runs; this is
        DEL-INTERLEAVED's exit. Decided: the comparison is over the window
        from the split start to the matching finish (the walk may stop
        before it: the frame and the account cover the prefix it has, and
        the agreements at the exit need the matching finish), the call's run followed
        by the cursor of each other thread's edit, and is not a whole-state
        `DelSameResult` (whose fields include the view and the ledger) or an
        unrestricted byte equality, because against the landing at the split start the
        whole state is not matched on the tested runs:
        on the hand-offs `0x100`'s entry lifetime ends while the landing
        keeps it (`DelQuietHandoff.handoff_not_quiet`,
        `DelQuietHandoff1.handoff1_not_quiet`), another thread's store
        changes a byte the landing keeps (`DelQuietRich.bytes_rich`, at
        `0x200`), and the exit's ledger keeps another thread's skipped
        increment (`DelCmpTail.cmp_tail`). These counterexamples compare
        against the landing at the split start. Design rationale for
        choosing the window comparison, from the analysis before
        DEL-CMP-FRAME, not proved here (no merged theorem shows them): a
        schedule over two children and a sticky count each defeat every
        serial placement of the atomic landing. Identity is by
        allocation lifetime, with no premise that an address is not reused.
        The statement: every other thread's edge of the window is accounted
        for on the split trace, by its step (`OtherStepT`), its frame on the
        call's releases (`RelFrame`) and an edit `EnvE_RDAt` admits, with the
        call's run at the edit's cursor after it (`DelWalk.env_at`;
        `SeqRD.delCursor` on the sequenced run). The atomic side is one
        `.ok` outcome at the split start, not placed among the other
        threads' steps; it must match the exit observations below, under
        the quiet premises. The edit witnesses the deletion list's change
        and the cursor's move; equal runs can admit more than one edit. The
        account is over the spine with its run indices and edits erased, and
        two walks from one state over one trace, from cursors holding the
        same root run, have equal erased accounts at every cut
        (`DelWalk.account_erase`), so the account depends on no run index;
        the cursor and frame facts are about the walk the theorem gives. The
        observations matched, each where the walk reaches its matching
        finish and the other threads' edges are quiet on the landing's
        support for the counts (`QuietCount`):
        - the frees, in order, each entry lifetime ended at the exit, and
          each survivor of the support, which keeps its entry lifetime, with
          the landing's heap entry and block membership (`QuietCountResult`);
        - where they are also quiet for the ledger (`QuietLedger`): the
          ledger's rows mentioning an address of the support, up to order,
          the start's followed by the landing's skips (`DropSkips`), both
          sides filtered by address, a row at a reused address of the
          support included;
        - for each byte set `R` they also keep (`QuietBytes`): the bytes of `R`
          off the freed objects' entry extents and entry blocks
          (`freedStore`), and the count word of each survivor of the support
          whose four bytes are in `R`.
        Nothing else is asserted. The tests show where a stronger statement
        fails. Rows not about the support: the exit's ledger keeps
        another thread's skipped increment (`DelCmpTail.cmp_tail`). Bytes
        off `R`: another thread's store at `0x200` (`DelQuietRich.bytes_rich`).
        Without `QuietCount`, on the hand-offs `0x100`'s entry lifetime ends
        while the landing keeps it: the call frees it in
        `DelQuietHandoff.handoff_not_quiet`, and the other thread does in
        `DelQuietHandoff1.handoff1_not_quiet`, where the call's frees and
        the landing's are equal. The bytes need the counts
        (`DelQuietHandoff.bytes_need_count`: a byte the other threads' edges
        keep and the call's claim writes). A block's tail past a freed
        extent is not fixed by the extents (`DelQuietTail.extent_only_fails`).
        Two readings of one trace give different spines, equal once erased
        (`DelAccount.spines_differ`, `DelAccount.erase_three`). An
        address-based statement fails under reuse
        (`DelAccount.address_statement_fails`: a freed address need not be
        absent at the exit).
        Done by the exit's clauses "a statement of which other threads'
        actions and which observations the atomic landing must reproduce"
        (the statement above) and "the theorem over interleaved `SeqRD`
        runs": `SeqRD.cmp_landing` (`LeanObjectModel/DelCmp.lean`). From the
        open release to the deletion start and on (`SeqRD`), under
        `SeqRD.window_acct`'s premises and the atomic drop in its domain at
        the split start, it gives one walk with its spine, and on it the three
        parts' conclusions: each own loop edge the call's loop step at the
        spine's cursor, the exit at the cursor, each other thread's edge its
        step, frame and edit (`DelWalk.env_at`, `DelWalk.finish_cursor`); the
        cut invariants, the account at every cut over the erased spine and
        the exit's frees and claims; and against each `.ok` outcome its
        deletion, bytes and skips, with the observations above under their
        premises. Tests (`tests/LeanObjectModelTests/DelCmp.lean`), each from
        an open release reached from an idle entry, the spine pinned once
        erased:
        - the quiet interleaved store (`DelCmpRich.cmp_rich`): the store is
          edge `5`'s step and frame, the landing's frees are read off the
          counts' result, the ledger's rows about the support are the
          skipped drop of `0x80`, and the bytes on `RS` off the freed
          storage and `0x100`'s count word are the landing's;
        - the claim, the skipped increment and the block's tail
          (`DelCmpTail.cmp_tail`, `DelQuietTail`'s walk sequenced): the
          sticky increment adding `.skippedInc 0x240` is edge `1`'s step and
          frame, and the account's ledger clause charges the row's one net
          count to that edge; the exhausting add claiming `0x100` is edge
          `2`; the exit's ledger keeps the row while the landing's skips
          about the support are none; `0x118`, past the child's extent in its
          block and off every freed extent, is freed storage changed at the
          exit, and differs there from an `.ok` outcome keeping the entry
          bytes (`DelCmpTail.tail_differs`); the byte past the block is the
          landing's;
        - the cursor moving (`DelCmpThree.cmp_three`, `DelAccount`'s
          three-run window): the other thread's start of `Z` at edge `1` is
          a push, by its change to the deletion list, and moves the call's
          run from cursor `0` to `1`; the account holds at every cut over
          both erased spines.
        Three parts:
        - DEL-CMP-FRAME (done; owner: DEL-INTERLEAVED): the call's
          own edges at the moving cursor (`LeanObjectModel/DelFrame.lean`).
          `OwnDelLoop.frameAt`, `OwnDelStart.frameAt`,
          `OwnDelFinish.frameAt`: what each own edge keeps and changes at
          the call's run `i`, coarsely but for `free`, whose object, the
          run's active source, is shown with a heap entry and a block before
          it (the other per-label effects are DEL-CMP-ACCOUNT's), the bytes
          off its region kept
          (`DelAct.WritesAt`, `DelStepAt.rd_off`). `SeqRD.delCursor`:
          another thread's edge, with its step, moves the call's run to the
          cursor of the edit `EnvE_RDAt` admits, which with equal runs need not be the
          other thread's action's.
          `SeqRD.ownFrame`: an own edge at phase `del a i` is a loop step or
          the exit at `i`. `OwnDelLoop.landing`: the step at an open record
          is, at the record's source slot, the add (`commit`, at any count in `(LEAN_RC_STUCK_ST, -1)`,
          at or below `LEAN_RC_STICKY_DROP` included) or `finalMT`, and
          `landing_not_decRef`: at or below `LEAN_RC_STICKY_DROP` a fresh
          `decRef` does not add one, so the add after a passed test is not
          a fresh drop. Tests (`tests/LeanObjectModelTests/DelFrame.lean`), on
          sequenced runs from cuts reached from an entry, each run from the
          entry built (`OwnDelSeq`'s, and `DelRecord`'s extended back to
          one): the call's free beside another thread's
          run, the cursor moved by a push, the own edge at the cursor and,
          after the push, at the moved cursor, two equal runs at the
          boundary told apart by the cursor, the add at
          `LEAN_RC_STICKY_DROP` after another thread's split increment, and
          the commit's byte region.
        - DEL-CMP-ACCOUNT (done; owner: DEL-INTERLEAVED): exact accounting
          over the window, by source snapshot, slot event and allocation
          lifetime (`LeanObjectModel/DelAccount.lean`, none of it trusted).
          `SeqRD.window_acct`: from an open release whose first edge is the
          call's split start, over SeqRD.phase's own premises, the trace
          splits into a walk of the call's deletion (`DelWalk`: its loop
          labels, exit and the other threads' edits with their cursors, its
          spine) and, when the walk reaches the call's exit, a remainder
          from `idle` (a trace that stops before the exit, even right after
          the split start, is all walk, with no remainder); the cut
          invariant holds at every cut, before the exit at the phase `del a`
          at the spine's cursor and, when the exit is reached, at the exit
          at `idle`, and the account (`AccountAt`) at every cut, the exit's
          included, over the erased spine (`DelEdge.erase` maps every other
          thread's edge to `.env .keep 0`, dropping its edit kind as well as
          its index and cursor, so the erased spine cannot tell a push from
          an erase or say which edit another thread made): before the exit
          the call's run, after it the drained run;
          its labels' guards (each as strict as the step's premises on the
          run and its record), each landing (`commit`, `finalMT`) the label
          right after the check by its thread at its source, slot and child,
          frees in activation order and claims a permutation of the queued
          and activated, the discharged slots each freed source's slots in
          order followed by the active source's prefix, each free at a
          present source at its full slot count; the run's nodes present
          and on the deletion set, the children pinned (present, off the
          deletion set) at the active source's undischarged slots (from its
          cursor on; a discharged slot's child may be claimed or gone) and at
          every slot of the queued sources, each node's body kept,
          lifetimes along a pinned slot kept, no lifetime freed twice, each
          free at a source whose `stale` entries are its references; each
          count a label reads in the 32-bit range and its `m_rc` word's
          bytes at its cut (`DelWalk.count_bytes`), each test's observed
          count the count at its cut (`DelWalk.observed_at`); each ledger
          entry's count over any interval, frees and reuse included, and
          the count of an object present at every cut of an interval,
          changed by the sum of the edges' charges (a label's own delta,
          another thread's actual change); where `rawCount` reads the heap
          count at both ends, its reading minus that sum for a
          multi-threaded count (`AccountAt.counts_raw`), that sum for a
          single-threaded one (`AccountAt.counts_raw_pos`), and in general
          the counts' magnitudes (`AccountAt.counts_raw_abs`); this is the
          global invariant's reading only off the deletion set
          (`GlobalCount`), not for a claimed child. At
          the exit the frees are the root followed by the activations.
          Labels are fixed by the pre-state and the run (`label_unique`),
          and a step's effect is the label's (`DelStepAt.effect`);
          `DelWalk.account_erase`: two walks from one state over one trace,
          from cursors holding the same root run, have equal erased accounts
          at every cut. Identity is by allocation lifetime (`liveAt`,
          heap-presence identity), with no premise that an address is not
          reused; that a `some → some` entry is one object is the trusted
          reading of the step definitions, which `EnvStepX.no_replace`
          supports at the endpoints alone: for another thread's step, each
          surviving object kept allocator-backed, or each heap change at an
          absent address or an object exclusive to one thread (no allocation
          history, no byte frame). Tests
          (`tests/LeanObjectModelTests/DelAccount.lean`), every window from
          an open release reached from an idle entry by the call's test (the
          hand-off windows' through `DelPhase`'s opening cut, `cutEH`): the
          cursor at three consecutive equal
          empty runs, the call's in the middle, where another thread's
          erase of the first or the last run gives one trace two spines
          (`del a 0` and `del a 1`), through `SeqRD.window_acct` from the
          open release, so the account holds over both erased spines, the
          cut invariant at `del a 0` and at `del a 1` at the cut before the
          exit and at `idle` at the exit; an address freed by the call and
          reused by another thread's allocation, header initialization and
          adoption within the window, where the address-based statement
          fails, the lifetime one holds and the account's `freeOnce`
          separates the two lifetimes; a
          retirement as a death, the account at its exit cut; the hand-off
          in both orders through `SeqRD.window_acct` (another thread drops
          first: the call claims, activates and frees the child, the
          exhausting add paired with the call's test across the other
          thread's drop, the discharged slots the root's four, freed with
          it; the call commits first: the commit
          is charged and the child, freed by the other thread's own run, is
          not in the call's frees); counts at the sticky count, in signed,
          byte and raw form, with the range and the test's observed count;
          the per-label effects.
        - DEL-CMP-QUIET (done; owner: DEL-INTERLEAVED): the quiet corollary
          on the support the atomic landing's frees reach, by projections, with
          `OwnDelRunOnly.eq_final` re-derived at an env-free window and its
          statement unchanged; the bytes from an independent `.ok` outcome
          (`DropPreGlobal.exists_decRefCold`).
          - done: on the support (the atomic landing's frees and the
            objects they reference on the entry heap), the counts
            (`DelWalk.quiet`, and `SeqRD.window_quiet` on a sequenced
            window) and the ledger
            (`DelWalk.quiet_ledger`), each cut projected onto the support
            (`projCut`), the run's nodes and the child a loop label reads
            being entry lifetimes of the support at a loop edge whose run
            is the projected run and whose projection carries the run
            invariant (`DelWalk.reads_entry`, from the entry drop budget;
            `DelWalk.proj_at` gives that invariant before the exit);
            `OwnDelRunOnly.eq_final_quiet`, `eq_final`'s statement, its
            ledger through `DelWalk.quiet_ledger` and the off-support frame,
            its other fields from `OwnDelRunOnly.frame_disc`;
            `OwnDelLoop.ledgerInv`'s step factored out as
            `DelLedgerInv.step`, with the label's effect as its transition
            premise given the run and ledger invariants before it, the
            statement of `OwnDelLoop.ledgerInv` unchanged; tests: another
            thread's edge, the start of a deletion outside the support,
            while a support object holds its entry lifetime; an own-only deletion with a
            skipped child, the ledger's rows about the support changed by
            its `skippedDrop` row; a hand-off that is not quiet, and frees an
            object the landing keeps.
          - done: the bytes (`LeanObjectModel/DelQuietBytes.lean`). Given
            that the other threads' edges keep each byte of a client set `R`
            (`QuietBytes`) and `QuietCount`, the exit's bytes on `R` off the
            landing's freed storage (each freed object's entry extent and
            entry blocks, `freedStore`) are every `.ok` outcome's, through
            its `DeletionBytes` (`DelWalk.quiet_bytes`), and each survivor of the
            support whose four count-word bytes are in `R` has the landing's
            count in its count word (`DelWalk.quiet_countWord`); on a sequenced window
            `SeqRD.window_quiet_bytes`, at an env-free window
            `OwnDelRunOnly.bytes_final`. `QuietCount` is needed: on the
            hand-off where the other thread drops first, its edges keep the
            byte `0x104`, the call's claim writes its null link there, and
            the landing keeps the entry's byte. Tests
            (`tests/LeanObjectModelTests/DelQuietBytes.lean`): a quiet
            interleaved run with another thread's store outside `R` while
            an object of the support holds its entry lifetime, through `DelWalk.quiet_bytes`, the ledger
            and the sequenced window; for `QuietCount`, a lifetime reborn at
            a reused address whose deletion-set membership another thread's
            edge changes, which `QuietCount` asks nothing of; on the
            original reuse window, `QuietBytes` failing for the set of all
            bytes (the header's initialization in the freed block) and holding off the freed
            storage, where the exit's bytes are the outcome's;
            the hand-off with the call committing first
            (`DelAccountHandoff1`), not quiet; a run from an idle entry with
            another thread's sticky increment (a `.skippedInc` row) while the
            call's record is open, a `finalMT` claim, and a free changing a
            byte of the claimed child's block past its extent, with a second
            walk whose free leaves that byte, so that against every `.ok`
            outcome one of the two exits differs there: excluding only the
            freed extents would not do.
    - DEL-TASK-DEACTIVATE (Interference): a deletion reaching a task, which
      `lean_del_core_other` deactivates (`deactivate_task`,
      object.cpp:417-419, which can drop a completed task's value and
      free the task); the steps taking an object into the deletion and
      `free` ask `DelKind`, so no modelled deletion reaches one (`DropPre`
      excludes task deletion; the drop's domain at an open release asks
      it as `DropScope`'s second part). Exit: a deletion arm for task deactivation, the
      default, as PLAN.md has milestone 5 model tasks; or a scope statement
      tied to PLAN.md's rule that tasks are contracted only when already
      completed.
    - DEL-RECORD-INV (DEL-INTERLEAVED): an open child release of a deletion run at
      an unfinished slot, the child allocated, its count in
      `(LEAN_RC_STUCK_ST, 0)`, so that the merged `scanAbort`, and `free`
      and `pop` with the release open, have no instance. Along the call's
      own-only run this is proved at the call's run, given the atomic
      landing's `Deletion` (`OwnDelRunOnly.recordOpen`). Answered, no:
      at the end of a `SeqRD` run, other threads' steps included, in the
      call's deletion `del a i`, the call's run at `i` satisfies
      `RecordOKAt` (an open release is the call's thread's, its child at
      the active slot, the child's count in `(LEAN_RC_STUCK_ST, 0)`,
      `GState.MtBand`), with the global invariant and the deletions'
      shape (`SeqRD.recordJ`, `LeanObjectModel/DelRecord.lean`), given
      two premises: the same at the run's first cut (nothing at a
      release phase, `SeqRD.recordJ_base`), and the global invariant and
      the deletions' shape at every cut of the run from which an
      `OwnDelStart` can leave, taken or not (there `DisciplineS`' facts,
      which the cut invariant carries along `SeqRD`, `PhaseCut`).
      Other threads' steps keep the band: a shared count stays shared,
      so above `LEAN_RC_STUCK_ST` (`EnvStepP.shared_fwd`), and a
      negative one with a release in flight stays negative
      (`EnvStepP.neg_rec`); the one step that could clear it, a
      persistent marking, is blocked by the open release, which is in
      flight against `lean_mark_persistent`'s quiescence premise
      (`DelRun.blocksPersistent`, `RecordOKAt.notMarked`). So
      `scanAbort`'s premise (`RecordOKAt.noAbort`), `free`
      (`RecordOKAt.noFreeOpen`) and `pop` (`RecordOKAt.noPopOpen`) with
      the release open are not reached at the call's run at the end of
      such a run. The frozen no-write retest's pre-state is reached in
      the merged fixture (`incEnv`, `retest`,
      `tests/LeanObjectModelTests/OwnDelMatrix.lean`), but the merged
      step there has no label (`no_retest`), so it is no edge of the
      call's `SeqRD` loop. The band rests on the check's read being
      current (RELAXRF-DROP). Tests:
      `tests/LeanObjectModelTests/DelRecord.lean`: `RecordOKAt` at the
      end of a `SeqRD` prefix whose last step is another thread's drop
      of the child after the call's check, the record still open, and
      the open release blocking a marking of the child there; and at the
      end of `SeqRD` prefixes through each half of another thread's
      increment of the child split at its relaxed test (its passed test,
      `PendStepX.staleCheck`, then its add's landing, `CheckedLand`),
      with a further prefix taking the call's commit after the landing;
      in review.
    - GETWIN-2 (GETWIN): the remaining slices, the call's own get
      through `lean_st_ref_get`'s exchange window of a protected
      receiver (`OwnGet.notQ`) or of a stuck unshared one
      (`PendStepX.getOpen`'s `isUnshared` premise); the get of a
      shared, unprotected receiver is in (`OwnStepS.get`).
    - RELAXRF-DROP (Interference): the drop tests at a stale relaxed
      read; pending Kim's ruling. Whichever way Kim rules,
      `RecordOKAt`'s band preservation (`SeqRD.recordJ`,
      `LeanObjectModel/DelRecord.lean`) must be revisited, because a
      stale in-band read could open a record on a count that is actually
      outside the band.
    - OP3-LIFT (Interference): the merged lift and run theorems over
      the split runs (`GRunS`), with a `Laid` form exempting the call's
      own writers' destinations; uses IRUN-BUILD's planned lift.
    - RUNTIME-COVERAGE (HKEEP): every in-scope runtime execution
      realized by a valid selected run, by a proof or by a Kim-approved
      correspondence row carried as a premise, either way providing the
      eight properties `EventsOK` does not check; its scope is pending
      Kim's ruling. Its stage 2 is the draft of that row, the proposed
      premise, not the realization itself: the facts of a real annotated
      execution, the entry, each block's local replay and the image's.
      The row itself is pending Kim's ruling.
    - SIZED-HEADROOM (HKEEP): for a workload's selected executions,
      each a count replay and a ticket-witness match to a witness
      satisfying `Coherent` and `oneOpenCheck`, with `EntryFits` and
      `Sized` for its credits, so that `episodeBudget_of_sized` gives
      the budget; or a Kim-approved weaker statement.
    - OP3-6b (HKEEP): the budget as a premise of a run, and a run
      preserving `Headroom` from it; pending Kim's ruling.
    - DEC-RENDER-COLD (Interference): the shared once-cell state and
      the staged `lean_obj_once` steps, own and other threads', with
      the publication-gated root; being planned.
    - DEC-RENDER-WARM (Interference): `Nat.reprFast`'s warm dispatch
      prefix before the decimal call, composed with `DecTraceOn`.
    - DEC-RENDER-INIT (Interference): the two once cells' initializers
      and the call's own persistent marking: the cold prefix.
    - DEC-RENDER-BRANCHES (Interference): `Nat.reprFast`'s table and
      `USize` branches, its boxed wrapper, and the decimal callee's
      branch below `decSplitDigits` limbs.
    - PERSIST-REACH (Interference): an object another thread has
      marked persistent and not published, or an assumed step has
      brought in persistent, is a root of the call's reach sets; the
      call's own steps may act on it, which C's call cannot.
    - DEC-ONCE-PREMISE (Interference): the Lean contract
      `NatBigToDecimal` and `TempRunS`'s scope over-claim at a cold once
      cell until DEC-ONCE-PREMISE; the once-cell premise as a Lean
      premise of theirs and of the decimal trace's entry.
    - SKIP-LINEARIZE (Interference): the `m_rc` premise's row to state
      that a skipping drop is linearized at its deciding read, its
      runtime reads pinned in the audit; follows OP3-5-DEL.
    - IRUN-BUILD-PREFIX (IRUN): the take-then-put prefix of `Ref.modify`
      and `Ref.modifyGet` in the built `IRun`; designed with, and
      pending, Kim's ruling on a ref take's authority.
    - OP3-TEMP-PLACE (Interference): the correspondence of `TempRunS`
      with the merged `TempRun`, and the contract placements over
      `GRunS`; under OP3-LIFT.
    - COPY-SRCDROP (Interference): a call copying a protected
      single-threaded source is not a `GRun` or `GRunS` run; through
      OP3-LIFT.
    - ACQUIRE-ENTRY-SHARED (HKEEP): an entry may carry an open
      acquisition on an unshared target, which a marking can take to
      MT; an over-approximation no merged theorem relies on. A new
      contract that must exclude it states its own named entry
      condition; `PendingOp.OK` is not tightened.
    - IRUN-BUILD-HPUT (Interference): a put into a shared ref at a
      nonpositive count, where some state `SwapReady` ranges over at the
      exchange has a get window open on the target, is not liftable
      through the headline builders; pending Kim's ruling.
    - DROPFREES-HIADDR (Interference): on the profiles wider than
      `2 ^ 48` (`flat`, `x86_64_5level`, `aarch64_va52`) a run can
      create a counted object at or above `2 ^ 48` that a whole drop
      cannot free as a non-root; pending Kim's ruling among the
      item's three options: a trusted `RuntimeEnv.Packable`-style
      premise on the allocating primitives themselves (which the call's
      own copy steps use too), with a check of mimalloc's address hints;
      restricting the global results to `A.top ≤ 2 ^ 48`; or the note
      alone. The drop's domain at an open release derives packability at
      `A.top ≤ 2 ^ 48` (`PhaseCut.exhausts_packable`) and asks it as
      `DropScope`'s first part on the wider profiles.
    - External: the concurrent per-invocation statement,
      `lean-verified-c-compiler` milestone 10 (*Waiting on*), now
      kim-em/lean-c-ffi-proofs's to follow. The interference statement
      and the global invariant do not wait on it; the theorems about
      calls from several threads, on multi-threaded and persistent
      objects under the `m_rc` premise, do.
  - Conditional (each closes when triggered, or is stated not needed when milestone 5 closes):
    - OP3-CHECK-ASSOC (Interference): tying another thread's checked
      landing to the test that opened its record; opened only if a
      later consumer needs the association.
    - BACKED-APPLY (REFST): the apply- and code-level definitions
      restated over a rely step; triggered when a client first needs an
      apply-level lift at `OtherStepPB`.
    - TEMPRUNS-PARK (Interference): design only, waiting on its trigger,
      a temporary-run contract for a call path outside the surveyed
      big-number calls. The trigger starts a review of the edge against
      the existing `TempRunOn` labels; the pointer-writer family is
      built only if that attribution needs it.
    - ABORTLIFT (OP3-LIFT): a lift from the events of an execution ending in
      `markFailed` (a refused `lean_mark_mt` worklist growth request) to
      a failing segment (`MarkFailSegment`; the segment's own permitted
      `markFailed` outcome is proved), with no consumer yet; done if one
      appears, otherwise dropped when milestone 5 closes.

- ASSUMED-BACKING (`LeanObjectModel/RelyBacked.lean`): the other threads'
  step keeping allocator backing and the lift chain over a rely step.
  `EnvStepP.assumed` admits a private, exclusive rewrite of an object to
  another extent inside its recorded block (a count-1 string at capacity 8,
  block `(x, 40)`, rewritten to capacity 1, `Shrink.shrink_not_pb` in
  `tests/LeanObjectModelTests/RelyBacked.lean`), after which it is not
  `AllocBacked`; the runtime makes no such rewrite. Trusted:
  `GState.BackingKept` (every survivor allocator-backed before is after),
  `OtherStepPB`/`OtherStepB` (`OtherStepP` keeping it), `RelyStep`, the
  seed `HeapBacked` (every object at a nonzero count in an allocator
  block), and
  `MarkSegmentR`, `MarkFailSegmentR`, `ILiftsR`, `IEnvStepsR`,
  `ILiftTraceR`, `IRestartsR`, CallLiftI's chain with a rely step `R` for
  `OtherStepP A Ψ Q P hf`, checked as copies by `scripts/check_copies.py`
  (now with equation-defined copies, a rely parameter and a legacy file per
  entry); the merged definitions are unchanged. Proved: every
  `EnvStepP` step but an `assumed` one keeps backing
  (`EnvStepP.backingKept_or_assumed`: a primitive, a stale test's
  adjustment, a marking, a deletion, an allocator step, a slot write or
  action, an update, a pending operation and a mark cleanup each keep the
  survivors' blocks, extents and backing classes); `HeapBacked` is carried
  by every `OtherStepPB` step (`OtherStepPB.heapBacked`: survivors by
  `backed` and `EnvStepP.zero_keep`, new objects by
  `EnvStepP.fresh_backed`); the chain at
  `R = OtherStepP` is the merged one (`iLiftsR_otherStepP` and its
  siblings); the merged lift theorems hold at any `R` implying `OtherStepP`
  (`IRun.iLiftsR`, `ILiftsR.fin`, `.trace`, `.run`; `.traceIdle`, own steps
  alone, at any `R`). The seed
  `HeapBacked` is a client's premise at a run's entry, not derived: it
  rests on a nonzero count being an allocation (`lean_set_st_header` on
  allocator memory, lean.h:834, 881, 1003, 1049, 1260, 1581; `m_rc = 0` off
  the heap, lean.h:844-857), and excludes views without an allocator
  record (`AllocView.ofHeap` fixtures) and FFI code writing a counted header
  on storage of its own (the handoff of this obligation to
  lean-c-ffi-proofs is pending Kim's ruling).
  IRUN-BUILD-1 states its restarts over `OtherStepPB` and carries the seed.
  The `GRunS.SeqOn` environment, `OtherStepT` (over `EnvStepX`, whose
  `assumed` arm is `EnvStepP.assumed`'s), carries no `BackingKept`, by an
  intended rely choice: the rely itself does not use `HeapBacked` (the
  decimal split path's embedding, `DecTraceOn.embed`, carries the
  discipline, the layout and the tokens only); a result over `SeqOn` that
  needs backing takes `BackingKept` of each environment edge as a
  premise, as `OtherStepPB` does of `OtherStepP`. The opt-in theorems over
  `SeqRD` runs do so: `SeqRD.heapBacked`, `SeqRD.heapBacked_cut` and
  `SeqRD.release_dropPreGlobal` take a `HeapBacked` seed and
  `BackingKept` of each environment edge.
  *Allocation paths* (v4.38.0-rc1, `src/` of the Lean repository;
  ASSUMED-BACKING-C): no path reallocates or grows a Lean object in place,
  every nonzero-count header is written on allocator memory, and
  `m_capacity` is written only at an allocation. Each path is marked
  **verified-by-contract**, **verified-by-review** or **open**.
  - Verified-by-contract: the `bk` and `bkg` records (`fixtures/contracts.c`
    `backing`, `tests/ContractCheck.lean` `checkBk`, `checkBkg`).
    - Each one-object call runs at its argument's counts 1, 2 and -1. The
      graph calls run at their root's counts 1 and 2; the stateful max
      sharing, which consumes its argument, runs at 2 and 3.
    - Backing is `AllocBacked` read off the allocator's records: a
      `--wrap` of `mi_malloc` and of `lean_alloc_small_object_core` logs
      each block they return to a caller outside `mimalloc.cpp.o`, with
      its requested size, until a wrapped `mi_free` or `mi_free_size`
      frees it. The allocator scan below shows these are the only
      allocation and free entry points the link references, but for
      `mi_new_n` (the runtime's C++ containers; a Lean object there would
      fail its backing check).
    - Each record is checked against what its path does (`bkExpect`,
      `bkgExpect`). That covers whether the result is the argument,
      whether the argument is freed, the kinds of its result, its borrowed
      operands and the objects it reaches, and the result's size and
      capacity, which tell its arm (for example a slice's exact or
      doubled growth), its element size or fixed arguments, the
      argument's count after the call, a new result's count (1, a spawned
      task's -1), that a new result's block was allocated during the
      call, and the kind, E and size of each object it reaches (a float
      box's 16 bytes, a closure's captures). For a graph, they also cover
      the root's count at entry and after the call, the result's shape,
      capacities, slots and sharing, and each object's identity
      (allocated during the call, a reused source node, or in the
      region).
    - The checks: the argument is backed before the call. A surviving
      argument keeps its block, capacity and backing, and so does every
      borrowed operand. An argument that does not survive is freed once,
      at its extent. Its result and every object reachable from it is
      backed at a nonzero count, except a compacted region's objects,
      which are at 0 with their whole extent in the region. So is every
      object reachable from a returned state.
    - Coverage asks for every case at every count, and for every graph,
      second-call and task record.
    - Forty-eight mutations in `scripts/fixtures.sh` must each be reported
      by their own diagnostic, four of them the coverage's (a missing
      record, the forked child's failure line).
    - This is evidence only for the arms these calls drive.
  - Verified-by-review: an independent read-only Codex review, given only
    the C sources and the three claims, nothing of this repository. It is
    posted on the ASSUMED-BACKING-C pull request. It covers the arms no
    fixture calls, every overflow and panic arm among them.
  - No resize (`scripts/fixtures.sh`'s allocator scan, with its
    self-test): every toolchain archive in `leanc --print-ldflags`'s link
    is read with `nm`, which must read each and find symbols in it, with
    a positive control. Outside `mimalloc.cpp.o` their only undefined
    mimalloc references are `mi_malloc`, `mi_free`, `mi_free_size`,
    `mi_new_n` and `mi_collect`, so none calls a resize entry point
    (`mi_realloc`, `mi_expand`, `mi_rezalloc`, `mi_recalloc`,
    `mi_new_realloc` and their variants) or an unlogged free. Inside
    `mimalloc.cpp.o`, which defines them, only the heap profiler's
    snapshot buffer code and the resize entry points themselves have a
    relocation against one (checked on x86-64). A resize inlined into a
    caller leaves no relocation: Lean's own code there
    (`runtime/mimalloc.cpp`, which allocates through
    `mi_theap_malloc_small` alone) is covered by the first review. The
    block log sees only allocations and frees, so this scan, not the
    log, is the evidence that no block changes size in place. The libc
    `realloc` is referenced only by `libcadical.a`, on cadical's own
    `malloc` storage; a Lean object is a mimalloc block, never one of
    libc's.
  - Allocator primitives:
    - Contract:
      - `lean_alloc_object` (object.cpp:366): every array, scalar array,
        string and closure result is at a block of exactly its extent.
      - `lean_alloc_small_object_core` (mimalloc.cpp:39): every
        constructor, ref and task result is at a live block of the
        allocator's covering it.
      - `lean_dealloc` (object.cpp:269): each freed argument is freed at
        its extent.
    - Review:
      - `lean_alloc_memory` (object.cpp:354).
      - The null arms, which panic before any header is written.
  - Tasks:
    - Contract: both `alloc_task` arms (object.cpp:1236, 1247, allocating
      at 1238, 1248) are at a
      block asked for with exactly the model task's 24 bytes. That holds
      for a spawned task (`bk kspawn`; `bktask`: its closure ran on a
      worker and gave the task's value), whose `m_cs_sz`
      is 0 after
      `lean_set_task_header` (1229-1234), and for a completed one
      (`bk kpure`).
  - Promises (`lean_promise_new`, object.cpp:1377, 1389, 1394): review.
    The header is written on a fresh small-object allocation.
  - Refs: `lean_st_mk_ref` (io.cpp:1507-1509): contract (`bk rmk`).
  - Strings:
    - Contract:
      - `string_ensure_capacity`, both arms.
      - `lean_mk_string_unchecked` and its callers at 1687 (the lossy
        recovery), 1703, 1716 and 1720.
      - `lean_string_to_utf8`, `lean_string_from_utf8_unchecked`,
        `lean_string_mk` and `lean_string_utf8_extract`.
      - `lean_copy_string` and its nonlinear form, and
        `lean_string_push_cold`.
      - `lean_string_append`, both arms; `m_size` and `m_length` are
        written in place at 1810-1811.
      - `lean_string_utf8_set`: in place at 2140-2141, rebuilt at 2155.
    - Review: the unchecked size sums (object.cpp:1667-1668, 1680, 1758,
      1788, 1800-1801). They wrap only at sizes near 2^64, which no object
      in memory has.
  - Scalar arrays and arrays:
    - Contract:
      - `lean_copy_sarray` and its nonlinear form.
      - `lean_sarray_ensure_capacity`, both the exact and the doubling
        arm.
      - `lean_byte_array_push` and `lean_float_array_push`.
      - `lean_byte_array_copy_slice`: room, growth, exact growth, and the
        early return; `m_size` is written at 2348.
      - The constructors at 2286, 2299, 2322, 2355, 2366, 2379 and 2410.
      - `lean_copy_expand_array`, with and without expansion, and its
        nonlinear form with expansion.
      - `lean_array_push`.
      - `lean.h`'s `lean_array_pop` and `lean_byte_array_shrink`, which
        lower the size and keep the capacity.
      - `fix_args` (apply.cpp:19, `bk lapply`).
      - `lean_mark_persistent` and `lean_mark_mt`: the `mark` records.
        Every byte other than `m_rc` is unchanged.
    - Review:
      - `initialize_object` (object.cpp:2572): the cached empty array,
        allocated and then made persistent.
      - The unchecked sums at 2278-2280, 2311, 2346, 2391, 2428 and 2466,
        under the same bound.
  - Deep copy (`lean_runtime_deep_copy`, io.cpp:1704-1851):
    - Contract: the constructor, array, scalar array and string arms
      (`bkg deepcopy`). Every copy is new, and the source's shape and
      sharing are kept.
    - Review: the task, thunk, closure, promise and error arms
      (io.cpp:1718-1724, 1783-1845).
  - Max sharing:
    - Contract:
      - `lean_sharecommon_quick` (`bkg share`): its `visit_terminal`
        reuses the source's strings and byte array (sharecommon.cpp:386-395),
        and its `visit_array` and `visit_ctor` allocate (402, 417).
      - `lean_state_sharecommon` at `Lean.ShareCommon.objectFactory`
        (`bkg sharestate`): its `visit_string` and `visit_sarray` allocate
        (188-211), and so do its `visit_array` and `visit_ctor` (199, 233).
        Every object reachable from the returned state is backed at a
        nonzero count (none is at 0). That state is the populated one: a second call on
        an equal graph returns the first call's root (`bkgstate`).
        That includes `visit_string`'s rewrite of the header and
        `m_capacity` (208-211): the result's string is at a block of its
        extent.
    - Review:
      - `sharecommon_persistent_fn` (kernel/environment.cpp:201), the
        stateless visitors from another entry point.
      - `visit_string`'s rewrite of `m_capacity` (sharecommon.cpp:210).
        This is the review's one C3 finding: it stores the same value
        into the fresh object from 207, not into a live object.
      - The `m_check_set` dependence: with it set, `check_cache`'s hit in
        `m_set` (sharecommon.cpp:332-337) runs `inc_st` on its result,
        which can be a terminal at `m_rc = 0` (compacted or static). That
        writes a nonzero header off allocator memory. The review flagged
        this independently. At v4.38.0-rc1 nothing sets the flag:
        `set_check_set` (runtime/sharecommon.h:52, 66) has no caller,
        both constructors default to false (sharecommon.h:51, 65), and the
        one use, `sharecommon_persistent_fn share`
        (kernel/environment.cpp:201), takes the default. A toolchain bump
        rechecks these lines.
  - Compaction:
    - Contract: every object reachable from the read-back root is at
      `m_rc = 0`, with its capacity pinned and its whole extent in the
      region. Objects of the region not reachable from the root are not
      inspected.
      The records call `lean_compacted_region_save`, `_read` and `_free`
      over constructors, an array, a byte array and strings
      (`bkg compact`, in a child that runs `lean_initialize_minimal`). The
      result has the source's shape with its equal strings merged.
    - Review:
      - `copy_object`'s `memcpy` (compact.cpp:259). It copies the source's
        header, nonzero count included, into a slot of the compactor's own
        buffer (`lean_alloc_memory`), and 261 clears the count before the
        slot is an object. No other thread sees the buffer. This is the
        review's C2 finding.
      - `object_compactor::alloc` (163-176) grows the buffer by copying it
        into a new allocation. Every entry keeps its size.
      - The rollback (192-196) discards an unsaved candidate.
      - The closure, thunk, ref, task and promise arms.
  - Read buffers (io.cpp:616, 623, 627, 908, 953; uv/system.cpp:382, 391;
    uv/tcp.cpp:223; uv/udp.cpp:243; `fit_read_buffer`, uv/buffer.h:39,
    45): review. Sizes are set within an unchanged capacity, or the result
    is a new array, and the overflow arms return before allocating.
  - Compiler-emitted static literals (`src/Lean/Compiler/LCNF/EmitC.lean`:342,
    364, 373, 447-454): review. They are at `m_rc = 0`.
  - The libuv helpers that hold Lean objects for libuv callbacks: review.
    A second independent review, given every file of `runtime/uv/`,
    `runtime/libuv.cpp`, `runtime/object.h`, `runtime/object_ref.h` and
    `lean.h`, covered these:
    - `owned_ref` and the tracked-request list (uv/util.h:25-129). They
      store pointers in native storage and leave the pointee untouched.
    - `mk_mt_promise` and `start_tracked` (80-81, 137-152), which create
      the promise through `lean_promise_new` (see Promises).
    - `resolve_with_code` (88-95), which makes a fresh `Except`.
    - The socket, timer, signal, process, DNS and address wrappers.
    It found no counterexample. Its UNCERTAIN verdicts are only for
    callees outside its input: `lean_array_push`, the array and string
    operations, `lean_promise_new` and `lean_promise_resolve`,
    `io_wrap_handle` and the marking and count helpers. The contracts and
    the first review above cover those.
  - Open: none of these paths.
  The byte size functions `lean_object_byte_size` and
  `lean_object_data_byte_size` (object.cpp:221, 245) compute an array's,
  scalar array's, string's and closure's size from its fields. A spawned
  task's `m_cs_sz` is 0 after `lean_set_task_header` (object.cpp:1233), so
  `lean_object_byte_size` reports 0 for it, and it is freed without a size;
  that does not take it out of `AllocBacked`'s extent class. The model's
  task is in that class (`Runtime.lean:507-510` exempts only constructors,
  thunks and refs), and the record `HeapBacked` asks of it is the block of
  its 24-byte struct, the allocation `alloc_task` makes (object.cpp:1236,
  1247; Heap.lean:186-192), whatever `m_cs_sz` says.

- ASSUMED-KIND (`LeanObjectModel/RelyKind.lean`): the other threads' step
  keeping each object's kind. `EnvStepP.assumed` admits, for an object
  another thread holds exclusively, any rewrite keeping its count: an
  exclusive 24-byte constructor turned into a completed task
  (`ToTask.toTask_not_pk` in `tests/LeanObjectModelTests/RelyKind.lean`), a
  completed task's result replaced, but for a null or `lean_box(0)`
  placeholder (`TaskValue.value_not_pk`); the runtime
  makes no such rewrite. The task and thunk clauses read the word, not
  its provenance: a genuine `lean_box(0)` result can be replaced once.
  `Runtime.deepCopy`'s run before it returns (`lean_runtime_deep_copy`,
  io.cpp:1704-1851) is excluded from `OtherStepPK`'s first version
  (ASSUMED-DEEPCOPY below); the `lean_box(0)` clauses' store from it is
  kept so the relation admits that store once the run is admitted; the
  run itself is excluded here. `lean_box(0)` is `()`,
  `false`, `0`, `[]` and `none`, the commonest result. The task's null
  case fires in no assumed step from a state of the global invariant
  with no object at address 0, as the layout has it (`ObjAddrOK`): the
  arm keeps the ledger, whose `.stale t 0` entry matching the null edge
  would then exceed the slot's edges to 0, against `GlobalCount` (not
  proved); its test is at the object. Trusted: `Obj.KindKept` (the body's constructor
  and layout parameters, a thunk's and a task's lifecycle, `m_cs_sz`, the
  tag but for a constructor's retag, `m_other` but for the linearity mark;
  `ThunkLife`, `TaskLife`, `ObjBody.KindKept`, `ObjBody.isCtorBody`,
  `ObjBody.markable`), `GState.KindKept` (every survivor keeps it) and
  `OtherStepPK`/`OtherStepK` (`OtherStepP` keeping it); the merged
  definitions are unchanged. docs/TRUST.md's row gives each field's
  in-place writers at v4.38.0-rc1. Proved: an `OtherStepPK` step is an
  `OtherStepPB` one (`OtherStepPK.toPB`: a kept kind keeps the extent and
  backing class), so it carries `HeapBacked`; every `EnvStepP` step but an
  `assumed` one keeps kinds, but for an update's rewrite of a malformed
  object (`EnvStepP.kindKept_or_assumed_or_malformed`). Tests: a
  constructor's retag through the assumed arm is an `OtherStepK` step
  (`Retag.retag_pk`); a null task result set, or a `lean_box(0)`
  placeholder filled, is kept, one set again is not
  (`TaskValue.null_set_kept`, `placeholder_kept`, `reset_not_kept`, at the object: a
  null task slot is a reference to address 0, and the fixtures' check,
  `HeapListOK`, asks every reference live); each other clause
  rejects a change the runtime does not make and keeps one it makes
  (`Clauses`). The three comments that said a state of the global
  invariant has no pending task (RelySteps.lean, `EnvStep`'s, `SlotWrite`'s
  and `EnvStepP`'s docstrings) now say that it admits an abstract task
  entry with a null slot, accounted by a `.stale t 0` entry (`BodyAt`
  asks a null `m_imp`, which a queued, waiting or running task's is not;
  between `resolve_core`'s clearing of `m_imp` and its store of `m_value`,
  object.cpp:959-961, both are null), and that runs with a pending task,
  that window included, are out of scope.
  Open, each owned by HKEEP unless another owner is named:
  - ASSUMED-KIND-UPDATE: an update's rewrite (`UpdateAct.rewrite`) asks
    the object well formed after it, not before, so of a malformed array
    at tag 0 it admits a retag to `Layout.tagArray`
    (`Malformed.retag_act`, `retag_not_kept`: shown at the rewrite, not as
    an `EnvStepP.update` step from a state of the invariants, whose
    reachability with the guard and the step's other premises is not
    shown); `EnvStepP.kindKept_or_assumed`
    takes `GState.UpdateTargetsWF` (every update target off the deletion
    list well formed) as a premise, which the invariants do not give
    (`GlobalInv` and `RunState.Laid` exempt objects the call does not see).
    Exit: `UpdateAct.rewrite` gains `Obj.WF` of the old object, or the
    layout invariant covers every update target, and the premise is
    dropped.
  - ASSUMED-FRESH: an assumed step's new objects are persistent and their
    references are to shared objects off the deletion list, but they may
    point at counted shared objects, the new edge balanced by the
    thread's holdings, not only at the region's or its dependencies'
    persistent ones; and an assumed step can produce holdings of an
    existing persistent object with no heap change. The latter is a
    runtime behaviour in one case: a region whose saved root is already in
    a dependency copies no object, and its read returns a reference to
    that root (compact.cpp:212-228, 428-436, 499-504, 615-618;
    module.cpp:632-639). Exit: the arm's new objects' references
    restricted to persistent objects, and its produced references to
    those its new objects hold or the roots of the regions it reads, in a
    variant as `OtherStepPK` is, or each freedom shown to be a runtime
    behaviour (`compact.cpp`, `module.cpp`, `lean_dynlib_load`) and stated
    so.
  - ASSUMED-BYTES: the arm's byte premise is the layout of what other
    references see and the pending blocks' bytes, not a write footprint:
    it may change an array's unused tail, scratch bytes, or the bytes of a
    private object whose heap entry it keeps. Exit: a write footprint for
    the arm (the bytes of the objects it changes or adds), in a variant,
    or the freedom stated as what compiled code's stores in progress need.
  - ASSUMED-CONTENTS: contents beyond a capacity are `Obj.WF`'s, not the
    global invariant's, so the arm binds them only for objects other
    references see (through `LaidOff`); a string's UTF-8 validity
    (`Utf8Length`) it binds for none: neither `Obj.WF` nor `BodyAt` checks
    it. The arm changes only objects another thread holds exclusively
    (`GlobalExclusive`), so not a string visible to the observing call
    (`OtherStepP`'s `notHeld`), but a string private to the writer and laid
    out for some other references (`GState.Sees`) may get the payload
    `[0xFF]` with its length 1. Exit: `Obj.WF` of every object the arm changes and
    `Utf8Length` kept for every string it changes, in a variant, or a
    statement that no client reads them.
  - ASSUMED-DEEPCOPY (owner: Interference): `Runtime.deepCopy`'s run
    before it returns (`lean_runtime_deep_copy`, io.cpp:1704-1851) is
    excluded from `OtherStepPK`'s first version. Exit: the rely admits
    `Runtime.deepCopy`'s completed results at their actual counts (owner
    Interference, with DEL-TASK-DEACTIVATE's implementation).

## Available

- The package (`lean_object_model`) builds with no dependencies, and CI
  checks that it has none (`scripts/no-dependencies.py`).
- `scripts/rename-from-leanffi.sed` renames downstream code from the
  pre-split names (`leanffi_core`, `LeanFFICore`, `LeanFFI`).
- `scripts/check.sh` runs locally everything CI runs.
- `scripts/fixtures.sh`: runtime objects and unboxed scalars checked
  against `Encodes` and `LeanRepr`, and the initialized runtime's
  `System.Platform.numBits` (needs a host C compiler).
- `scripts/layout-check.sh`: `Layout`'s constants checked against
  `lean.h` by each C compiler present, and 8-byte pointers asserted.
- `scripts/rc-codegen-check.sh`: the codegen check behind the `m_rc`
  premise (`docs/TRUST.md`), with its self-test.
- `scripts/runtime_audit.py`: the runtime citations of the decimal and
  gcd grammars (`DecGrammar.lean`, `GcdGrammar.lean`), the deletion
  steps (`OwnDel.lean`) and every row of `docs/TRUST.md` that cites the
  runtime by line (the target-platform and `m_rc` premise rows and the
  48 rows of its `ROWS`), checked against the pinned Lean commit
  (`LOM_LEAN4_SRC`), with its self-test. A line of `docs/TRUST.md`
  citing a source by line that is no row the audit reads fails.
  Citations of mimalloc's sources, in the allocation row only, are
  listed and counted, not hashed (no mimalloc checkout is pinned).

## Open items

- PLATFORM-64 (closed): the model's dependence on the 64-bit target is
  one trusted premise, the target-platform row of `docs/TRUST.md`
  (little-endian LP64; x86-64 or AArch64 for its layout facts, the
  scalar calling convention x86-64 System V's, the `AbiVal` row's), with its runtime citations
  pinned and audited by `scripts/runtime_audit.py` (the `plat.` sites),
  8-byte pointers asserted in `fixtures/layout.c` (with a self-test that
  4 fails), and `System.Platform.numBits = 64` a runtime fixture (with a
  self-test that a boxed 32 fails). The rows that stated the 64-bit
  target piecemeal (`Layout.*`, boxing, the scalar instances, the
  big-number representation and operations, the decimal grammar) refer
  to it.
- BACKED-APPLY (owner: REFST; triggered when a client first needs an
  apply-level lift at `OtherStepPB`): the apply- and code-level trusted
  definitions that inline `OtherStepP` or the lift chain, restated over a
  rely step as ASSUMED-BACKING restates the chain: ApplyI's
  `ApplyGapTraceP`, `ApplyGapTakeP`, `ApplyGapCloseP`, `ApplyCodePathP`,
  `ApplyEnvStepsP`, `ApplyDomIP`; ApplyS's `ApplyPhaseEnvP`,
  `ApplyPhaseDomP`, `ApplyEnvStepsSP`, `ApplyDomSP`; OwnApply's
  `CodeRunsAtP`, `ILiftsAtP` (about 212 declaration lines before
  docstrings).
- MARK-MEMBER-FACTOR is closed by #188's `GRun.markTodoOwned`.
  Factoring the membership premise into the state was rejected as a
  premise trade: a `DisciplineP` strengthening would weaken merged
  theorems. The assessment is at
  https://github.com/kim-em/lean-object-model/pull/188#issuecomment-7991567097.
- OP3-LIFT: the merged lift and run theorems (`ILifts`, `CodeRunsAt`,
  `OwnRuns`, `OwnNest`, `CallLift`) are over `GRun`, whose call's own
  `lean_inc_ref_n` is atomic (`OwnStepM.prim`), and so miss the call's
  increment landing by a stale pass after a freeze. They do not cover
  every real run of a call that increments a shared count; milestone 5
  is not complete until they hold over the split runs (OPSPLIT 3,
  part 2's `GRunS`). `OwnStepS` does not keep `RunState.Laid` at the
  call's own writers' destinations: visible to the call, each is
  encoded with its size word ahead of its body's elements (from its
  start, `PendStepX.start`, or its adoption, `OwnStepS.alloc`'s widened
  `reads`), so OP3-LIFT needs a `Laid` form that exempts them.
  OP3-LIFT consumes the faithful sequencing `GRunS.SeqT` (its
  `GRunS.AdoptTie`: each sized adoption in the trace has its next own step
  start its writer, and a writer of any size, 0 included, starts on a
  destination whose size word is already that size; `SeqT` does not show
  that the adoption happened inside the trace, so across a cut OP3-LIFT
  carries the adoption itself), discharges
  that tie at a completed call's boundary (a run's prefix may end between
  the adoption and the start; a completed call's may not), and carries it
  across any cut between the adoption and the start. The adoption shape it
  must produce for each of the call's split copies and fills of size `n`
  above 0: the block kept raw through `lean_alloc_array`'s header and
  size writes and a copy's linearity mark (`AllocStep.init`), then
  adopted by `OwnStepS.alloc`'s widened `reads` as an empty array with its
  size word at `n` (`GState.AdoptsAhead`), the writer's start its next own
  step; at size 0, an encoded empty array (`ObjAt`, its word 0).
  OP3-LIFT will use IRUN-BUILD's planned lift `IRun.iLiftsLe`, which
  covers a `Q₀` that holds a shared object another thread reaches.
- OP3-OWN-CHECK-TIE is closed by `GRunS.SeqT` (`GRunS.lean`): the tie
  spans two own steps, so it is the run's, stated as a new trusted
  witness beside `GRunS.Seq`, which stays as merged, so no merged
  theorem with a `Seq` premise is weakened. The tests are
  `OP3Writers.seqT_sized_run`, `seqT_sized_env`, `seqT_sized_prefix`,
  `seqT_sized_no_start`, `seqT_wrong_size`, `seqT_wrong_size_suffix`,
  `seqT_empty_copy`, `reuse_not_seqT`,
  `reuse_run_sized`, `adopts_ahead_unsized`, `nextOwn_post` and
  `nextOwn_not_pre`.
- OP3-CHECK-ASSOC (conditional; owner: Interference, the OPSPLIT 3 owner): the split relation
  does not tie another thread's checked landing to the test that opened
  its record (`EnvStepX.land`, `WriterLand`: a `.staleCheck t a` names no
  writer), a sound over-approximation of the other threads (the runtime
  pairs each copy store with its own increment, object.cpp:2440-2443).
  Likewise a check record names neither the thread's writer nor the slot
  that justified it: several other threads may each open a
  `.staleCheck t' a` justified by the same writer slot
  (`OtherStepT.checkAccess`, `EdgeWriter.CheckReady`), and `Headroom`
  charges each of them, though the runtime's writer tests once per copied
  slot, once per fill or per fill chunk. Direct checks over-approximate too:
  a thread may hold check records on several targets at once, where a
  runtime thread has one test in flight. Opened only if a later OPSPLIT 3
  consumer needs the association.
- OP3-TEMP-PLACE (owner: Interference, under OP3-LIFT): what `TempRunS`
  (OPSPLIT 3, part 3) leaves to the lift.
  - The correspondence with the merged `TempRun`. A `TempRun`'s whole
    retain at a shared, unfrozen count is no `OwnStepS` step, and becomes
    a test and a landing. So the correspondence needs embeddings
    `OwnStepM` → `OwnStepS` and `OtherStep` → `OtherStepT`, which OP3-2
    does not provide: it provides only the projections back.
  - The contract placements over `GRunS`: `TempRun.ofGRun`,
    `SharedBig.tempRun`, `BigResult.tempRun` and `BigResult.tempBoundary`
    (`BigTempRuns.lean`), for split contract runs.
- TEMPRUNS-PARK (owner: Interference; design only, waiting on its
  trigger). A call that hands a pointer temporary of its tracked object
  to an object-array writer has no label in `TempRunOn`. Two writers do
  this: `lean_mk_array` of a pointer value (stored at
  object.cpp:2413-2415, then `lean_inc_n(v, sz - 1)` at 2419 when `sz >
  1`; a one-slot fill moves the argument into its slot, and a
  zero-length one stores nothing and drops it, 2416-2417) and
  `lean_copy_expand_array`'s shared path (2439-2445; its copied slots
  are new references, retained from borrowed source elements, and its
  owned source reference is parked and dropped after the loop).
  `TempRunOn`'s only writer family is the scalar fill (`ScalarFillLab`,
  which admits a scalar fill's edges by their shape), and `TempRunS`
  attributes the call no writer (`cw = ⊥`). Neither definition names the
  calling function. The scope was ruled on earlier: `TempRunS` is used
  only for big-number calls, which by the survey (TEMPRUNS-WRITERS) hand
  no pointer temporary to a writer, and its docstring and TRUST row
  state that scope, citing source lines (`TempRunOn`'s row describes a
  run generic in its writer family, whose consumers today are the same
  calls); and this item is the trigger for any consumer outside it. The
  scalar fill's own embedding is OP3-5-WRITERS': done for `toDecimal`'s
  split path (OP3-5-WRITERS-DEC, `LeanObjectModel/DecEmbed.lean` over
  `LeanObjectModel/DecGrammar.lean`, with `ScalarFillLab`), and the gcd
  loop's done, with no fill (OP3-5-WRITERS-GCD,
  `LeanObjectModel/GcdProv.lean` over `LeanObjectModel/GcdGrammar.lean`).
  A consumer check found
  every current consumer is a big-number call, so the park is not built
  now. The design is in docs/design/temprunspark.md: a pointer-writer
  family for `TempRunOn`'s writer parameter, with trusted labels
  (`PtrWriter`, `PtrWr`, `PtrWriterLab`, `ptrSettleEvents`) and
  untrusted proof devices (`ptrInv`, `ptrWriter_ok`). It leaves three
  choices for Kim: one live writer of the call's at a time or several
  keyed by destination; whole-destination enrollment; and an independent
  source park tag.
  - Trigger: the first issue or PR proposing a temporary-run contract
    for a named call path outside the surveyed big-number calls. The
    consumer's author names the runtime version, the tracked object, the
    intended temporary references, and the first edge whose attribution
    needs a writer park or a funded pointer slot. Interference checks
    that edge against the existing `TempRunOn` labels and records the
    finding in that issue or PR. If pointer-writer attribution is
    needed, the labels and the three choices go to Kim for review before
    any code.
  - Exit condition: the reviewed writer family and its `WrLabOK` proof
    landed; the triggering PR defines its trace domain and its boundary
    independently of the labelling, and shows its call path is in that
    domain; for every trace in it, a `TempRunOn` embedding from closed
    temporary accounting at the call's entry, with a proof that the log
    tracks the references the consumer designates (through the park, the
    funded slots and any later use or drop), since `boundary_sign`
    checks only the chosen log; `TempRunOn.boundary_sign` applied at
    that boundary; and regression tests for the triggering edge and for
    each writer path the family claims to cover. The tests include a
    closed-log cut with `callWriterEntries` nonempty, and a rejected
    handoff whose funded slots miss a reference.
  - Open point G1, a holder's in-place update: after a shared-path
    copy's finish hands its destination to the holders,
    `lean_array_push`'s append writes into it (object.cpp:2466-2472).
    `TempLabel.own` requires the holders' heap entries unchanged
    (TempRunOn.lean:221-226), and no atomic arm updates a holder in
    place, so an append taken as one `OwnStepS.update` edge cannot be
    labelled after the handoff. A finer trace (the fresh array retired,
    written and re-adopted) may embed with the existing labels; if the
    consumer needs the single edge, the fix is a change to the trusted
    `TempLabel`, for Kim's review.
  - Open point G2, a check with no selectable batch:
    `EdgeWriter.CheckReady` (OtherStepT.lean:70-71) does not ensure a
    batch that `WriterSel` and `WriterPre` (EnvStepX.lean:402-411) can
    land for that writer; a resumed copy with two debts, one on the
    target, passes it but has no landing of its own (the check record
    names no writer, so another writer could retire it). Either an
    embedding from the call's entry rules this out, or the family's
    passed-check arm requires a `WriterPre` batch.
- OP3-5 also takes a split retain's exact reads: `TempRunS` logs a retain
  by its effect, written, skipped or a `noop`, so it does not record which
  count its test read. Recording the read value of each test, the counts'
  read history, belongs to OP3-6a's witness (`ActorWitness.C11Witness`,
  the `source` of each recorded positive passed check; failed tests and
  zero-size calls are not recorded, and nothing shows the records cover
  every check of a run), alongside per-actor read-after-write
  coherence (`ActorWitness.Coherent`). The witness is not yet tied to a
  real run except through an explicit premise (REPLAY-READS, below;
  SELECTED-EXECUTION projects a selected run to it, and the step from a
  real run to a selected run is RUNTIME-COVERAGE).
- OP3-5 also takes the call's own drop split. `TempRunS` keeps the call's
  drops whole (`dec`, `dropStored`: the count a drop finds is the one it
  acts on). The runtime's `lean_dec_ref_cold` tests the never-freed band
  (`lean_is_never_freed`) and then does its `fetch_add`
  (object.cpp:469-476), so another thread's retain may move the count
  between the two: a drop passing at `LEAN_RC_STICKY_DROP + 1` writes at
  `LEAN_RC_STICKY_DROP`. `TempRunS.boundary_sign` covers only the model
  where the call's own drops are atomic. Exit condition: `TempRunS`'s drop
  split; sign theorem restated or extended for it. Milestone 5 is not
  complete until OP3-5 closes it.
  - Progress, S1a (owner: Interference): the spine only, no drop yet.
    `GRunS.SeqOn` (trusted, `LeanObjectModel/SeqOn.lean`) is
    `GRunS.Seq`'s witness with the own edge a parameter, a condition on
    the other threads' edges and a phase carried along the trace;
    `GRunS.Seq`'s guards and indices are verbatim, and its unrestricted
    instance is `GRunS.Seq` (`GRunS.seq_iff_seqOn`). Proved: it splits at
    any cut (`GRunS.SeqOn.append_iff`), is monotone in its edges, and an
    env-only trace of it is a `GRunS.Seq` one. No merged statement
    changes; `LeanObjectModel.lean` gains one import, checked by
    `scripts/check_statements.py --umbrella`.
  - The later parts, each owned by Interference, in this order (the
    first two done, the rest deferred):
    - OP3-5-REL (closed: #207, #209, #213): the call's split drop as an
      own edge of the spine (its test of the never-freed band, then its
      `fetch_add`), with the phase recording the drop in flight.
    - OP3-5-TEMP (done: the interface and sign theorem): `TempRunS`'s
      labelled run over that spine, its drops split, and
      `TempRunS.boundary_sign` restated or extended for it: the
      interface and sign theorem (`TempRunOn`, `TempRunOn.boundary_sign`).
      TEMPRUNS-WRITERS (below) stays open after it.
    - OP3-5-WRITERS: the excluded calls embedded as `TempRunOn` runs;
      its exit condition is TEMPRUNS-WRITERS', which it closes. In two
      parts: OP3-5-WRITERS-DEC (done: `toDecimal`'s split path, below),
      then OP3-5-WRITERS-GCD (done: the gcd loop's pair, below).
    - RELAXRF-DROP: the stale-read drop tests; waits on an open design
      question, pending Kim's ruling.
    - OP3-5-DEL: the call's own deletion (split deletion's start,
      `OwnDelStart`, and DROPFREES-DOMAIN), its ledgers compared with
      the whole drop's up to `List.Perm` on the common atomic domain.
  - Progress, S1b (OP3-5-REL's first part; owner: Interference): the
    call's release steps, unsequenced. `OwnRel` (trusted,
    `LeanObjectModel/OwnRel.lean`) indexes the call's split drop by
    `RelAct`: the check at the count it read (`relCheck` at `t = tid`, one
    of the call's references moved into the record), the nonfinal landing
    (`relCommit` at `t = tid`, consuming exactly that record), and the
    final landing at `-1`, the record erased and `lean_dec_ref_cold`'s
    free path in one step. With them `callRel`, `RelFrame` (another
    thread's edge keeps the call's three kinds of release) and
    `ClosedEntry`. Proved: the check and the commit are the rely's
    `PendStepX` steps and the final's heap and ledger `PrimX.decRefCold`'s;
    their accounting; the check and the commit keep `GState.Inv`,
    `PendingWF`, the undercountable bounds and `DisciplineS.committed`'s
    sum; a release step beside the call's open increment check fails
    `seqCheck`; and raw availability under the own-step premises. S1b
    itself proves no `DisciplineS` preservation for the new arms; S1b′
    does (OP3-5-REL-DISC, #209, `LeanObjectModel/OwnRelDisc.lean`): each
    of `OwnRel`'s three arms keeps `DisciplineS` as it is, with no
    premise beyond the discipline before the step. The phase-indexed
    edges over `GRunS.SeqOn`, the opening certificate, the embeddings
    and sequenced progress are S1b′'s too (below).
  - Progress, S1b′ (OP3-5-REL's last part; owner: Interference). The
    release steps keep `DisciplineS` (OP3-5-REL-DISC, closed:
    `LeanObjectModel/OwnRelDisc.lean`, `OwnRel.check_disc`,
    `OwnRel.commit_disc`, `OwnRel.final_disc`, the final through its
    adapter to the call's whole drop, `OwnRel.final_ownStepS`). The
    sequenced release (`LeanObjectModel/SeqR.lean`): `PhaseR`, `OwnE_R`,
    `EnvE_R`, `SeqR` and `OpenCert` (trusted) put `OwnRel` on the spine as
    a phase, the call taking no other own step while its release is open
    and the other threads' steps keeping the call's releases (`RelFrame`).
    Proved: at an open cut the call's release records are the one opened
    (`OpenCert.slice`), with no increment check, marking or writer index
    of the call's; `GRunS.Seq` runs whose other threads keep `RelFrame`
    embed (`SeqR.of_seq`); sequenced progress for the check and both
    landings; `SeqR` keeps `DisciplineS` (`SeqR.disc`); along a
    discipline-seeded opening stretch the target stays shared
    (`SeqR.open_shared`). With S1b′, OP3-5-REL is closed (S1b, #207;
    OP3-5-REL-DISC, #209; the sequenced release, #213).
    OP3-5-TEMP, done (the interface and sign theorem): the labelled run
    (`LeanObjectModel/TempRunOn.lean`: `TempLabel`, `TempRunOn` and
    their helpers, trusted) labels each own edge of the spine by one of
    `TempRunS`'s arms, an ordinary own step, a writer edge of the call's
    labelled by a writer family (the scalar fill, `ScalarFillLab`), or
    the split release's check (a temporary's drop logged at the count
    its test read) or landing (nothing logged). Proved, at any `Q₀` and
    `P`: the run keeps its invariant (`TempRunOn.prefix`) and, from a
    closed start at a closed log, the residue is the logged temporaries'
    leaked increments
    (`TempRunOn.boundary_sign`, no `TempWord` premise; its sign is the
    residue's, not that of the call's live writers' slot corrections);
    the scalar fill meets the writer family's obligations
- OP3-6a (owner: HKEEP): the actor witness and the
  episode budget. A note on the label: #180's plan named the actor
  witness and the episode-budget lemma OP3-5; the label OP3-5 was then
  reused for the drop split (above), and that work became OP3-6a.
  - Done: `ActorWitness` (trusted, `LeanObjectModel/ActorWitness.lean`),
    a per-location C11 witness of the checked adds on `m_rc`, with no
    global order, and its two laws `Coherent` and `oneOpenCheck`. Proved
    from them, not a field: `atMostOneLandingPerEpisode`, which says an
    actor (a thread incarnation) lands at most one checked add in each
    frozen episode. `EpisodeReplay` (trusted,
    `LeanObjectModel/EpisodeReplay.lean`): `Replay`, a count history
    replaying a run, in which the call's own steps are attributed to its
    operations' model edges (not checked against the program order it
    runs) and the other threads' are existential. A
    check's observed count is constrained only to pass; per-actor read
    coherence is the witness's (`ActorWitness.Coherent`), and the replay
    is linked to the witness only through an explicit premise
    (REPLAY-READS, below). The writer sequence keeps `GRunS.Seq`'s
    over-approximation (no `GRunS.AdoptTie`). Also `EpisodeBudget`,
    the episode budget, a workload premise as `Headroom` is. The entry
    spend is caller-supplied, at least its deficit (`Snapshot.ofDeficit`
    is the least entry assignment). Proved: for a `CountReplay` under
    `EpisodeBudget` with weights covering each ticket's amount, the
    landing guard and every landing in band; for a `Replay` with its
    landings in band (`LandingInBand`), the `GRunS.Seq` witness; and for
    a `Replay` under `EpisodeBudget literalWeight`, with `DisciplineS` at
    entry, `Q₀` within `Q` with a positive caller count on `Q \ Q₀`, and
    `ReleaseLedger`, `Headroom` at every cut (`headroomAt`). The actor bound does not imply the
    budget: it bounds each incarnation, not how many there are.
  - Done, REPLAY-READS: the replay's call checks tied to the witness
    through an explicit premise (`LeanObjectModel/ReplayReads.lean`, not
    trusted). `CallWitnessMatch C h w` matches one replay to one witness:
    the call's incarnation, each cut's counts as modifications of their
    lifetimes, at most one write per block between two frozen counts
    (a whole drop may write a shared, unfrozen count several times in
    one block; at a frozen count a drop or an unchecked increment
    writes nothing), and each call check's and landing's record. It is
    a hypothesis of every result here. The tests discharge it for their
    fixtures, each with a hand-built witness, one of them a run with a
    whole drop's two-write block
    (`tests/LeanObjectModelTests/ReplayReadsCascade.lean`). No producer
    or theorem discharges it for real runs in general, since the replay
    records neither a check's source nor a count's allocation. Proved
    from it:
    each call check's observed count is its record's source, a
    modification `Coherent` admits (`Replay.callCheckReadsFrom`); each
    call landing is its record's RMW, from the pre-cut's count to the
    post-cut's (`Replay.callLandWritesFrom`); a check and its landing are
    one record (`Replay.callCheckLand`); a count frozen at every cut of a
    stretch is frozen at every modification between, in one witness
    episode (`CallWitnessMatch.frozen_between`, `episode_between`); and,
    with `Coherent` and `oneOpenCheck`, the call does not land twice in
    such a stretch (`Replay.callLandings_frozen_stretch`). Since
    GETWIN-2 the extensions `CallWitnessMatchGet` and
    `TicketWitnessMatchGet` add the call's actor for the records of the
    call's get's test and landing (`getCheck`, `getLand`; `getOpening`,
    `getLanding`), and the test and its landing one record (`getPair`,
    `getExitOpen`: the test keeps the call's window, `Replay.getCheck_win`,
    and no environment block lands its ticket while the token names it,
    `Replay.callGetTicket_kept`), produced from `EventsOK`'s `ownActor`
    (`SelectedRun.ticketMatchGet`, `SelectedRun.callMatchGet`, whose
    bases are `ticketMatch` and the projection's call match); every
    consumer takes the unextended structures, unchanged. The tests match
    the replayed get to a witness of the call's checked add and to none
    of another thread's, which still has a base match
    (`EpisodeReplayGet.get_match`, `get_other_no_match`, `get_base`); two
    distinct adds of the call's for the test and the landing meet the base
    and the actor fields but not `getPair` (`two_records_no_pair`), and a
    landing whose only landed add is another thread's fails `getLand`
    alone (`getLand_other_no_match`); with the test the call's last own
    step, a landing after the last cut's modification matches and one at
    it does not (`getE_match`, `getE_early_no_match`).
  - Done, SELECTED-EXECUTION: the in-model producer of both matches
    (`LeanObjectModel/SelectedExecution.lean`, not trusted). A selected
    run (`SelectedRun`) is a count history and a witness with what
    neither records: each modification's site (before the entry cut, in
    a block, or after the last cut), each block's actor, each actor's
    program position at each cut, the call's incarnation, each address's
    allocation and current modification at each cut, and each open
    ticket's record, per cut (the actor's position only a point at which
    its open tickets are all open, not its program's progress). Its
    validity (`EventsOK`) is twelve local conditions on these events,
    each needed (the tests below): the witness
    laws; each live count's current modification, the modifications seen
    at a cut exactly those up to it, every block site of a live
    lifetime a block of the history; the allocation kept across a block, and fresh after a gap
    with none of its modifications but its first (by index) yet seen
    (for an allocation adopted after its raw writes, its initialization,
    which the realization must list first); at most one modification in
    a block between frozen counts; each open ticket's record, of its
    lifetime, amount, thread (the call's incarnation for the call's
    ticket), its source seen, its test at or before its actor's position
    and its landing, if recorded, at or after it and not yet seen;
    distinct records for distinct open tickets; the record kept while
    open; the call's blocks, and only they, the call's incarnation's, and
    each recorded RMW in a block its block's actor's; each opening's and
    each landing's record of its block's actor, a call check's observed
    count its source's, a landing's RMW its block's only modification of
    the lifetime. Not every part is used by the projection (the module
    docstring lists the unused ones); they keep a selected run's events
    consistent with its history. `EventsOK` does not characterize
    runtime executions: the module docstring lists what a selected run
    of a real execution has that it does not check (program order across
    blocks, an open ticket's actor in no other block, the count range of
    modifications current at no cut, allocation spans, among others),
    which are RUNTIME-COVERAGE's. From `CountReplay`,
    `SelectedRun.ticketMatch` gives `TicketWitnessMatch`; from `Replay`,
    `SelectedRun.project` gives it and `CallWitnessMatch` (through
    `TicketWitnessMatch.toCallWitnessMatch`), keeping the run's
    attributions. No trusted definition changed. The tests
    (`tests/LeanObjectModelTests/SelectedExecution.lean`) project the
    existing fixtures with their witnesses: the race, the check open at
    entry, the check open at the end, the cascade's two-write block, and
    the thaw (at the `CountReplay` layer), the race's and the thaw's
    budgets following from the projected matches. For each of the twelve
    conditions they give a selected run that fails it alone
    (`OnlyFails`), so none follows from the others.
  - RUNTIME-COVERAGE (owner: HKEEP): show that the executions of the
    runtime are realized by selected runs satisfying `EventsOK`, so that
    the matches hold for real runs. The run model over-approximates the
    runtime: it is to contain every runtime execution, and `GRunS.Seq`
    admits more runs than the matched replays. Strictly, what is proved
    is the second part:
    `tr₂_seq_no_matched_replay` (tests/LeanObjectModelTests/SelectedExecution.lean)
    proves that the trace `tr₂` is a `GRunS.Seq` run and that no replay
    of it, whatever its history, has a `CallWitnessMatch` to a coherent
    witness with one open check per actor: in every replay the call lands
    twice on a count frozen at every cut between, which
    `Replay.callLandings_frozen_stretch` refutes. So no producer from
    `GRunS.Seq` alone can give the matches, and no valid selected run
    replays `tr₂` (`tr₂_no_selected_run`). That `tr₂` is not a runtime
    execution follows once realization (this item) holds. The over-approximation is
    sound for the containment theorems, which cover every `GRunS.Seq`
    run and so every runtime execution the run model contains. A match
    (`CallWitnessMatch` or `TicketWitnessMatch`), proved directly or
    projected from a `SelectedRun` satisfying `EventsOK` that realizes
    the run, discharges the correspondence premise of the results that
    take one, and only that premise: `episodeBudget_of_sized` also needs
    `CountReplay`, `Coherent`, `oneOpenCheck`, `EntryFits` and `Sized`
    (`over_not_budget` has a match and both witness laws but no budget).
    For real runs those results apply only where such a match is
    supplied, which is this item. The step from a real
    execution to such a selected run needs what the run model does not
    record: thread and incarnation identity, ticket occurrences,
    reads-from (between writes of equal value too), allocation identity,
    and the decomposition of the execution's modifications into the
    history's blocks (at most one write between frozen counts, a
    landing's RMW its block's only modification of the count), and the
    properties of a real execution's selected run that `EventsOK` does
    not check (the module docstring's list). A
    zero-size call's value-preserving `fetch_sub(0)` is a runtime RMW:
    `EventsOK` admits a witness recording it as a modification or not,
    and dropping it must keep each check's reads-from and `Coherent`.
    Exit: a proof that every in-scope execution is realized by a valid
    selected run, or a Kim-approved correspondence row stating that
    realization for an explicitly scoped runtime and carried as a
    premise; its scope is pending Kim's ruling. Either way, realization
    must provide each of the module docstring's eight unchecked
    properties (program order across blocks, an open ticket's actor in
    no other block, environment blocks off the call's thread ID, a
    writer-tagged modification in a block that block's landing, the
    count range of modifications current at no cut, allocation spans,
    block sites of lifetimes live at no cut, an opening's source seen
    at its pre-cut), and the row drafted for Kim (stage 2) must state
    each of them explicitly. Until then each use of
    the matches for real runs takes the realization as a premise.
    OP3-6b needs it, to apply the actor bound to real runs.
  - SIZED-HEADROOM (owner: HKEEP): for each selected
    execution of a workload, a weighted admission bound per count
    lifetime. At each frozen cut it covers the carried entry spend, every
    replayed landing of the current frozen episode and every open
    reservation on the count; at each unfrozen cut, every open
    reservation. The charged tickets are attributed to their actual
    thread incarnations, and the bound derives `EpisodeBudget
    literalWeight`. The match assigns each ticket a witness record and so
    an actor (checking only a stale check's thread ID, and the call's
    incarnation for the call's ticket); that these are the actual
    incarnations is RUNTIME-COVERAGE's obligation (a selected run's
    attributions, which `SelectedRun.ticketMatch` keeps).
    Proved, as a conditional theorem (`LeanObjectModel/SizedHeadroom.lean`):
    for a count replay (`CountReplay`) and a witness satisfying `Coherent`
    and `oneOpenCheck`, `episodeBudget_of_sized` derives the budget from
    an all-ticket match (`TicketWitnessMatch`, a premise
    like `CallWitnessMatch`, which it projects to with `Replay`,
    `TicketWitnessMatch.toCallWitnessMatch`) and a sized workload
    (`Sized`). At each live count of each cut, `Sized` asks that the
    entry's cap when the frozen stretch reaches the entry, plus one
    maximal increment for each distinct actor whose landing the stretch
    has replayed and for each distinct actor with a ticket open on the
    count, be at most `headroomIncs` maximal increments. The count covers
    every charged ticket: stale checks, acquisitions, checked gets and
    the call's own add. The two counts add, since an actor may be in
    both, and for this shape the additive bound is exact. The bound holds
    at the supplied entry spend (`EntryFits`: the caller's spend within
    its cap); OP3-6b discharges the real entry spend. `Sized` and
    `WorkloadCredits` are premises of the theorem, not a rely or a
    contract. The tests (`tests/LeanObjectModelTests/SizedHeadroom.lean`)
    take the race through real witnesses, sized and within budget, and
    reject the over-budget cut. They also run 4095 successive
    incarnations of one thread at the `CountReplay` layer: every landing
    is in band, the final count is `LEAN_RC_STUCK_ST + 1`, and no credits
    size it, since the 4094 landed incarnations and the open one exceed
    the budget before the last landing.
    A possible later theorem, for a tighter per-incarnation shape, not
    proved: a design review found that a bound putting each open ticket's
    source at or before the cut's modification should suffice to make an
    actor whose landing the stretch replayed have no ticket open there,
    so that the landed and open actors would be disjoint. Its argument:
    `oneOpenCheck` would order the two records; the open one could not
    come first, since its landing is after the cut (`openRecord`) and
    `Coherent` would then put it before the landed one's source; coming
    second, its source would be at or after the earlier landing, inside
    the frozen stretch, where its check could not pass; so per-actor
    program positions should not be needed. The source bound does not
    follow from the replay and the witness, so the match would have to
    supply it.
    Exit: a workload's selected executions each give a count replay
    (`CountReplay`, as `Replay` does) and a `TicketWitnessMatch`
    (`SelectedRun.ticketMatch`, of a selected run realizing the
    execution, RUNTIME-COVERAGE) of it to a witness
    satisfying `Coherent` and `oneOpenCheck`, and satisfy `EntryFits` and
    `Sized` for its credits, so that
    `episodeBudget_of_sized` gives the budget at the supplied spend; or a
    Kim-approved weaker statement.
  - OP3-6b, pending Kim's decision: the budget as a premise of a run, and
    HEADROOM-INV (a run preserves `Headroom`) from it, over disciplined
    runs. That would read the budget at the real spend (the supplied
    entry spend the spend actually incurred, `EpisodeReplay`'s module
    docstring).
    (`scalarFill_ok`); `TempRunS`' sequenced runs are scalar
    `TempRunOn` runs (`TempRunS.toScalarRun`, at `Q₀ = Q`, `P = ⊥`,
    with a sequencing witness, the discipline at the empty writer index,
    and valid entry holders and temporary count), and a segment of the
    call's own steps labelled by the scalar fill is one
    (`TempRunOn.scalarFill`, tested on a concrete fill as a closed run).
    Not yet: OP3-5-WRITERS (the excluded calls embedded, closing
    TEMPRUNS-WRITERS), RELAXRF-DROP and OP3-5-DEL.
- TEMPRUNS-WRITERS (done; owner: Interference). `TempRunS` attributes the call
  no writer (`cw = ⊥`), so a big-number call that runs one is outside it.
  A writer, as `cw` tracks it, is an edge writer's record
  (`PendingOp.writer`; OwnStepS.lean:122-126, 195-233), opened only by
  `PendStepX.start` for a fill or a shared-path copy (`EdgeOp`,
  RelySteps.lean:731-740). The in-place pushes and pops are
  `UpdateAct.push` and `UpdateAct.rewrite` (RelySteps.lean:6260-6263;
  `InPlace`, CallRules.lean:187-194), `UpdateStep`s exclusive by their
  `guard` (`Obj.UpdateGuard`, RelySteps.lean:6170-6172) and outside `Q`
  by their `notQ`, taken as `OwnStepS.update` (OwnStepS.lean:155-164,
  private to the call by `priv`); a copy at `rc = 1` is
  `PrimX.copyArray` (EnvStepX.lean:141-150): none opens a record.
  The survey of v4.38.0-rc1's big-number primitives (the C wrappers,
  object.cpp:1427-1544; `Init/Data/Nat/Big/{Basic,Div,Int,Mul}.lean` and
  `BigRuntime.lean`, with the release toolchain's IR from its
  v4.38.0-rc1 `.olean`s) finds one such path. `lean_nat_big_to_decimal`
  (BigRuntime.lean:453-454, `natToDecimal`, 212) of a number with
  `BigNat.n a ≥ decimalSplitDigits` (160 64-bit words, Div.lean:348,
  381) takes `toDecimal`'s split path (382-383); its `chunksRec`
  (369-377) ends in `chunksPadded` (no other caller), whose
  `Array.replicate` is a `lean_mk_array` fill (Div.lean:359-362; in the
  IR, `Array.replicate` in `Lean.Runtime.Big.chunksPadded`). Every other
  object array of the primitives is fresh, threaded owned and read
  borrowed, and in the IR every `inc` of an array, or of the loop state
  holding it, before a push or pop is undone first by freeing an
  `rc = 1` parent (`chunksLoop`'s loop state is built fresh by
  `Prod.mk` each iteration, its `ForInStep` wrapper dropped before the
  next and its final `Prod` after the result's `inc`, so the IR's
  branch for a shared state, which increments the array, is never
  taken), so they take the exclusive paths. Inside the run:
  `chunksLoop`'s pushes (Basic.lean:681-690) and `renderDecimal`'s pop
  (693-699) on `toDecimal`'s short path, and the parser's,
  `ofDigitsDC`'s literal (Div.lean:424) and `parsePows`'s pushes
  (394-400). On the excluded path: `toDecimal`'s literal (382),
  `decimalPows`'s pushes (351-356) and the `Array.append` after the
  fill. The C wrappers that call into Lean (`lean_nat_big_eq`, `le`,
  `lt`, object.cpp:1460-1475; `lean_cstr_to_nat`, `lean_cstr_to_int`,
  1455-1457, 1504-1506, which parse; `lean_big_int_to_int`,
  `lean_big_int64_to_int`, 1508-1514; `lean_intN_of_big_int`,
  1526-1544) reach Lean code that builds no object array but the
  parser's; `ByteArray.replicate` is the C `lean_byte_array_replicate`
  (`Init/Data/ByteArray/Extra.lean:76`). Exit condition: each excluded
  call embedded as a `TempRunOn` run over the writer-aware spine
  (`GRunS.SeqOn`) from its entry, its fill attributed as a writer of the
  call's at the fill's start, and `TempRunOn.boundary_sign` applied at
  its closed log; with an ownership-provenance invariant for the call
  embeddings: each reference to `a` put in a tracked holder comes from a
  logged retain, including when operand slots alias, and any reference
  acquired for a shared result stays outside those holders (so the
  embedding's attribution is all-temporary, as `TempRunOn`'s accounting
  takes a holder's references, e.g. both of `lean_nat_gcd a a`'s operand
  retains logged before its loop pair stores them); and the gcd loop's
  in-place reuse of its exclusive pair (`(0, a)` from the division
  reused as `(b, a)`) modelled as a retire to raw storage, an
  initialisation of the changed slot and an adoption at the same
  address, which the existing labels cover (one `OwnStepS.update` of
  the holder has no label). Re-check trigger: the modelled runtime
  version moving past v4.38.0-rc1 (the survey is pinned to it).
  Done inside OP3-5-TEMP (owner: Interference): the labelled run
  over `GRunS.SeqOn` (`TempRunOn`), with an instance at a trivial phase
  (the existing `GRunS.Seq`) and one at the release phase (OP3-5-REL's
  edges), the call's scalar fill its writer family (`ScalarFillLab`,
  `scalarFill_ok`), and the shared sign theorem,
  `TempRunOn.boundary_sign`, at the end of a run from a closed start at
  a closed log, are in; for the exit condition above,
  `TempRunOn.boundary_sign` supplies the sign theorem once those calls
  are embedded. `TempRunS`' runs embed (`TempRunS.toScalarRun`, at
  `Q₀ = Q`, `P = ⊥`, with a sequencing witness, the discipline at the
  empty writer index, and valid entry holders and temporary count) and a segment of the call's own steps
  labelled by the scalar fill is a scalar `TempRunOn` run
  (`TempRunOn.scalarFill`). OP3-5-TEMP delivers the interface and sign
  theorem only: the excluded calls are not yet represented (the
  big-number calls and `toDecimal`'s split path as `TempRunOn` runs),
  so TEMPRUNS-WRITERS stays open after it, and closes with OP3-5-WRITERS
  (owner: Interference), the next PR, when that exit condition is met.
  The 13 trusted definitions need no change for it: a labelling sketch
  of `toDecimal`'s split path at `10^3999` (the borrowed retain's check
  and landing, `own` for the division's and the chunks' private work,
  its drop of `a` an `atomic` `dec` in the model's whole-drop
  abstraction at a shared count, or the split release's `relCheck` and
  `relLand`, each padding fill `ScalarFillLab`'s start, stores and
  finish with no events) uses the existing arms.
  Done inside OP3-5-WRITERS-DEC (owner: Interference): `toDecimal`'s
  split path, for a shared argument. `LeanObjectModel/DecGrammar.lean`
  (trusted) reads the path as a trace: the value's skeleton (`decSkel`,
  its arithmetic mirrored from the pinned Lean source), each event
  expanded to model edges matched exactly on the identities a cursor
  binds, and the call's other work private edges of a closed form with
  an effect frame, on one `GRunS.SeqOn` spine at `PhaseR × DecCursor`
  (`DecTraceOn`). `scripts/runtime_audit.py` checks every cited runtime
  range against the pinned commit (README.md, *The runtime source
  audit*). Proved (`LeanObjectModel/DecEmbed.lean`,
  `LeanObjectModel/SeqWF.lean`, not trusted): such a trace (at `Q₀ =
  Q`) from a state of the discipline, `a` protected and the call holding
  none of it, is a `TempRunOn` run (`DecTraceOn.embed_disc`: the
  decimal path's run embeds in a labelled temporary run whose log is the
  matched actions' events, balanced (`tempExcess = 0`), ending with no
  writer of the call's, the call holding no reference to `a` (`mine a =
  0`) and its entry closed (no release or checked increment of the
  call's in flight); it states no ownership provenance, which is
  DEC-PROVENANCE's, below), and its residue is signed
  (`DecTraceOn.sign`, `TempRunOn.boundary_sign` at `E = []`: the logged
  skips ordered, the skipped retains at most the skipped drops, the
  residue's ledger at `a` their difference); both assume `DisciplineS`
  at the empty writer index, `Q a` and `mine a = 0`, and no layout or
  token premise. From a state also laid out and with well-formed
  tokens, every cut is of the discipline, laid out but for the call's
  bound fill destination between its adoption and its writer's start,
  and token-sound (`DecTraceOn.embed`, `DecCuts`): the states at which
  the grammar's arms are intended exact, together with the cursor's
  invariant `DecInv` the proof carries (with `DecInv.zeroShape` and
  `DecInv.fillShape`, the bound zero's and fill destination's shapes).
  Scope: successful returns; the
  argument's release tests read the current count (the stale relaxed
  reading is RELAXRF-DROP's); an entry reading `a` as lent is
  TEMPRUN-UNSHARED's (done, below: from a positive count within
  `TempSafeRc`, the sign, also among other threads' steps, and the ledger at `a` kept for a sequential run); both of
  `Nat.reprFast`'s once cells initialized at the call's entry, the
  callee's own `Nat.reprFast` calls on its chunks then reading them warm
  (DEC-RENDER-COLD, below). Excluded from the first version (below:
  DEC-RENDER-COLD, DEC-RENDER-WARM, DEC-RENDER-INIT,
  DEC-RENDER-BRANCHES): `Nat.reprFast`'s own code around the call, its
  table and `USize` branches, its boxed wrapper, and a grammar of the
  callee's branch below `decSplitDigits` limbs (its run in `TempRunS`'s
  scope). The gcd call's lent reading is GCD-UNSHARED's (done, below),
  and the decimal path's ownership provenance DEC-PROVENANCE's (done,
  below), with which TEMPRUNS-WRITERS closes, for the non-lent
  embeddings (DEC-PROVENANCE's known limit).
  Done inside OP3-5-WRITERS-GCD (owner: Interference): `lean_nat_gcd`'s
  loop on a tracked heap operand `t`. `LeanObjectModel/GcdGrammar.lean`
  (trusted) reads the call as a trace, `GcdTraceOn`, on one
  `GRunS.SeqOn` spine: the loop's skeleton (`gcdSkel`, its arithmetic
  mirrored from the pinned Lean source, the Newton finish's branch the
  runtime's), each event expanded to model edges matched exactly, and
  the loop's in-place reuse of its exclusive pair taken as a retire, an
  initialisation of the changed slot and an adoption at the same
  address. `scripts/runtime_audit.py` checks its cited runtime ranges.
  Proved (`LeanObjectModel/GcdInv.lean`, `GcdEmbed.lean`,
  `GcdEmbedArms.lean`, `GcdEmbedArms2.lean`, `GcdProv.lean`,
  `GcdFin.lean`, not trusted), for a matched `GcdTraceOn` trace and its
  tracked operand `t` (`g.target = some t`), at `Q₀ = Q` from
  `DisciplineS` at the empty writer index, `Q t` and `mine t = 0`; these
  embedding results take no 64-bit premise:
  the trace is a `TempRunOn` run (`GcdTraceOn.embed_disc`: the log the
  matched actions' events, balanced, no writer of the call's at the end,
  the call holding exactly the reserved reference to `t`, its releases
  and checks closed), its residue signed (`GcdTraceOn.sign`), every cut
  of the discipline, laid out and token-sound from an entry also laid
  out with well-formed tokens (`GcdTraceOn.embed`: `RunState.Laid` and
  `TokensOK`), and the ownership provenance the exit condition
  asks: every tracked holder reference charged to an unspent logged
  retain at every cut, including when the operand slots alias, and the
  spare result reference outside the holders
  (`GcdTraceOn.holders_charged`). On a run that fits, the Newton
  finish's branch is not `.fallback` (`gcdFinOf_ne_fallback`, on the
  toolchain's value lemmas). Non-vacuity of the provenance is shown on a
  matched `gcd t t` prefix at `2 ^ 63`. `t` is persistent at count 0, so
  both retains are the `.skip` arm. At the state pair's adoption the
  invariants charge the aliased slots two unspent retains
  (`alias_prefix`, `holder_prefix`,
  `tests/LeanObjectModelTests/GcdProv.lean`). A full `GcdTraceOn` trace
  is built at the persistent reading
  (`tests/LeanObjectModelTests/GcdWitness.lean`): `gcd t t` at `2 ^ 63`,
  twenty-five own edges of the call's through one Euclid iteration with
  a one-limb basecase division (`.small`) and the exit (`trace`), fed to
  `GcdTraceOn.embed_disc` and `GcdTraceOn.holders_charged`, with
  `GcdCharged.holder_pos` at the adoption's cut and, past the loop body,
  at the readoption's (`holder₃`, `holder₁₈`). A second is built
  through a Newton division
  (`tests/LeanObjectModelTests/GcdNewtonWitness.lean`):
  `gcd (2 ^ 49151) (2 ^ 24575)`, twenty-nine steps with the estimate's
  branch (`.down` or `.up`) not fixed in advance, at any scratch
  capacities and addresses meeting `Place` (`trace`), fed to the same
  two theorems, with `GcdCharged.holder_pos` at cuts 3 and 22 and, at cut 8
  inside the division, just after `recip`'s retain, where no pair is live, the charged count exactly four and
  a log one retain short rejected (`charged₈`, `charged₈_short`). The
  grammar tests exercise the finishes only in
  part: each label and its mapping to its finish (`.fallback`'s to the
  basecase division), the skeletons' acceptance of `.down` and `.up` and
  rejection of the other choices (`.fallback` among them), and the drop
  order of `.down` and `.up`; no test has a skeleton accept `.fallback`.
  The lent reading is GCD-UNSHARED's (done, below); no
  full trace is built there.
  TEMPRUNS-WRITERS closes with DEC-PROVENANCE (done, below), for the
  non-lent embeddings (DEC-PROVENANCE's known limit).
- TEMPRUN-UNSHARED (done; owner: Interference). `DecTraceOn.embed_disc`,
  `DecTraceOn.embed` and `DecTraceOn.sign` are stated at `Q₀ = Q`. The
  split path from a positive-count, unshared entry, at which the call's
  own edges read `a` as lent (`Q₀ = fun b => Q b ∧ b ≠ a`), is covered
  with no trusted change. Proved
  (`LeanObjectModel/DecUnshared.lean`, not trusted), for a matched
  `DecTraceOn` trace at the lent reading whose steps are all the
  call's, from an entry where `a`'s count is positive and within
  `TempSafeRc`: at every cut `a` is present at a positive count and its
  ledger entries are the entry's, and the log of the matched actions
  (`DecProv`) records no skip entry on `a` (`DecTraceOn.unshared_noSkips`;
  the proof reads no `Q₀`, so `DecTraceOn.seq_noSkips` states it at any
  `Q₀`, though its hypotheses cannot all hold when `Q₀ a` does). For that
  same skip-free log, `DecTraceOn.unshared_sign` proves the sign
  (`DecSign`): the skipped retains `i` and the skipped drops `d` are both
  0 and there is no residue. That meets the exit condition, a sign
  theorem from a positive-count unshared entry, sequentially, so the
  milestone-5 scope question this item raised is resolved once it
  merges: such an entry needs no ruling on whether it blocks the
  milestone. The reason is the count: `a`'s count moves only by the
  call's whole increments and decrements of `a`; a whole decrement at a
  positive count starts above 1, so the count stays positive; and the
  word holds at most 66 whole increments of `a`, so an entry count of at
  most `2 ^ 30` leaves headroom for all of them, and none wraps or
  skips. While `a`'s count stays positive, the other retain and release
  alternatives, which need a count that is persistent, sticky, stuck or
  shared, do not occur. Among other threads' steps the sign holds too
  (`DecTraceOn.unshared_sign_env`): from a state of the discipline at no
  writer of the call's where the caller holds a reference to `a` and
  `a`'s count is positive and within `TempSafeRc`, the other threads'
  steps leave `a` alone (`OtherStepT.unshared_keep`: an unshared object
  another thread's step changes is held by neither the call nor its
  caller, `OtherStepT.notHeld`), so `a` stays at a positive count and the log records no skip
  on `a`. That theorem claims the positive count and the sign, not the
  ledger: the ledger's entries on `a` are claimed unchanged only for
  traces without other threads' steps (`OtherStepT`), by
  `DecTraceOn.unshared_noSkips`. Tests
  (`tests/LeanObjectModelTests/DecUnshared.lean`) meet
  `unshared_sign_env`'s premises other than the trace on one state and
  apply `unshared_keep` across a real step; a full trace is
  DEC-TRACE-WITNESS's.
- GCD-UNSHARED (done). The analogue of TEMPRUN-UNSHARED for
  the gcd call: `GcdTraceOn.embed_disc`, `GcdTraceOn.embed`,
  `GcdTraceOn.sign` and `GcdTraceOn.holders_charged` are stated at
  `Q₀ = Q`, and the lent reading, `Q₀ = fun b => Q b ∧ b ≠ t` at the
  tracked heap operand `t` (`g.target = some t`), is covered with no
  trusted change. Proved (`LeanObjectModel/GcdUnshared.lean`, not
  trusted), for a matched `GcdTraceOn` trace at the lent reading whose
  steps are all the call's, from an entry where `t`'s count is positive
  and within `TempSafeRc`: at every cut `t` is present at a positive
  count and its ledger entries are the entry's, and the matched log
  (`GcdProv`) records no skip entry on `t`
  (`GcdTraceOn.unshared_noSkips`; `GcdTraceOn.seq_noSkips` states it at
  any `Q₀`); for that log the sign (`DecSign`) holds with no skipped
  retain or drop and no residue (`GcdTraceOn.unshared_sign`). Among
  other threads' steps, from a state of the discipline at no writer of
  the call's where the caller holds a reference to `t` (`0 < hf t`), the
  positive count and the sign hold too (`GcdTraceOn.unshared_sign_env`,
  through `OtherStepT.unshared_keep`); that theorem does not claim the
  ledger. All of them take the trace, the target and an entry count
  that is positive and within `TempSafeRc`. Beyond these, the
  sequential theorems need only that every step is the call's, and the
  other threads' one only the discipline (`DisciplineS`) and
  `0 < hf t`, as for the decimal path.
  Unlike the decimal path, the headroom does not come from a count of
  whole increments in the word: the operands' references move into the
  state pair and out again, and when the divisor is `t` its window's
  retains are dropped within the window. The headroom is uniform
  instead, from a bound on each window. The proof carries an exact
  count (`GcdUnshCut.count`). At every cut, `t`'s count is the entry's
  plus the count's cursor side (`gcdPhi`): the live pairs' fields equal
  to `t` (at most 4, `gcdH_bounds`), the cursor's reference bindings
  equal to `t` (at most 10, `gcdCnt_bounds`) and, when the divisor is
  `t`, its window's outstanding retains (at most 66, `gcdY_bounds`,
  `GcdEntry.dyLe`). That
  last bound is the window lemma: a state's retirement opens a window of
  net divisor weight 0 (`GcdWordOK.segY`), each iteration holding at most
  66 landings (`GcdLoopL`, `gcdLoop_land`). The cursor side
  is at most 80 at every cut (`gcdPhi_bounds`), and `TempSafeRc` bounds a
  positive entry count by `2 ^ 30` (`TempSafeRc.le_of_pos`), so no retain
  of `t` wraps or skips (`gcd_headroom`). The identity, not positivity
  alone, excludes a freeing drop of `t`: at a drop of a role bound to
  `t`, the dropped reference is still counted in the cursor side, so
  the count is at least the entry's plus one (`gcdPhi_dec`,
  `GcdUnshCut.drop_gt`), which is at least 2. The loop's shape with its
  landings (`LeanObjectModel/GcdWord.lean`) refines the loop's shape
  (`GcdLoopL.toW`, `GcdWordShapeL.toShape`), and `gcdLoop_shape` and
  `GcdExpands.shape` are proved through it, their statements
  unchanged. Tests
  (`tests/LeanObjectModelTests/GcdUnshared.lean`):
  - on the real `gcd t t` word at `2 ^ 63` with the dividend's drop a
    free (`expandsF`), a lent prefix of seven real own edges (the two
    retains, the state pair's adoption, its retirement and its block's
    free, and the divisor's whole retain and drop) carries the identity to the cut
    before that drop. Positivity alone would allow count 1 there, but
    the identity forces 3 at an entry count of 1 and the free is
    excluded (`free_reached`, `free_excluded`, `free_not`). Along the
    way the identity reads 3, 4 and 3 around the divisor's retain and
    drop (`div_counts`);
  - a lent prefix at entry count 1, `hf t = 1` and an empty ledger, of
    three real own edges (two whole retains of `t` and the aliased
    pair's adoption): the identity carried by `GcdTraceOn.seq_noSkips_of`
    gives counts 2 and 3 where the retains land, still 3 after the
    adoption, the ledger empty and no skip logged (`lent_counts`).
  A full trace awaits a full-trace witness.
- DEC-TRACE-WITNESS (done; owner: HKEEP). A full-trace witness for the decimal
  split path's `DecTraceOn` theorems. When the item was opened, #220's
  `DecTraceOn.embed_disc`, `DecTraceOn.embed` and `DecTraceOn.sign` had
  no full-trace witness: no `DecTraceOn` trace was built anywhere, and
  the tests checked the trace's narrowings per step instead (single
  edges, actions and private edges on concrete states). The same held
  of TEMPRUN-UNSHARED's lent-reading theorems. A concrete trace is large:
  `DecEntry` asks an argument of at least `decSplitDigits` (160) limbs,
  and the trace runs every action of its skeleton and returns
  `Nat.repr x`. Exit condition: a DecTraceOn at a real split-size
  input, applying embed_disc/sign, either concrete or existential (a
  theorem building a DecTraceOn for every x above the split threshold
  from a constructive DecExpands counts, and is the likely route), and
  one at the lent reading (Q₀ = fun b => Q b ∧ b ≠ a) applying
  DecTraceOn.unshared_sign/unshared_sign_env, or a written argument why
  it is infeasible and what replaces it.
  Done, concretely, in `tests/LeanObjectModelTests/DecWitness.lean`: at
  `x₃ = 10^3072 - 1` with its lowest 1152-digit block shortened to
  `10^1134 - 1` (160 limbs; skeleton the export's retain, the root
  accumulator, the dividend's drop and fills of lengths 2, 0 and 0, in
  the kernel), a fifteen-edge run of the call's returning `Nat.repr x₃`
  by a private adoption, applying `embed_disc` and `sign` at the
  persistent reading (`a` at count 0, `Q₀ = Q`) and `unshared_sign` and
  `unshared_sign_env` at the lent reading (`a` at count 1, the caller's;
  `unshared_sign_env` applied to a run whose edges are all the call's
  own). The trace exercises a length-2 fill: a store of `box 0` into the
  empty array, then one extending `[box 0]`. The reader encodes every
  object, `a` included, except the length-2 fill's block from entry
  (still raw) until its second store: the empty array's header with the
  size word already 2, its slots from the next store's on unwritten. In
  the decimal tests, fills of lengths 1 and 2 are run as concrete
  actions (`tests/LeanObjectModelTests/DecFill.lean`,
  `tests/LeanObjectModelTests/DecFillTwo.lean`); none runs a fill of
  length 3 or more as actions or in a trace
  (`tests/LeanObjectModelTests/DecGrammar.lean` checks skeletons with
  longer fills, not their actions), which
  `tests/LeanObjectModelTests/OP3Writers.lean` does outside them. `DecTraceOn.embed` (with `DecLaid`
  and `TokensOK`) is not applied. An observation, no grammar
  change: the tracked `.chunksLoop` leaf is reachable only where
  (n+3)·8 > 2^60, the top guard's byte margin; below it the tracked
  chain ends at a nonzero quotient.
- DEC-PROVENANCE (done; owner: HKEEP). The ownership provenance for the decimal
  split path's embedding. `DecTraceOn.embed_disc` concludes only that
  the run embeds (`∃ log, DecEmbedded …`); it does not state where the
  references to `a` in the call's holders come from. docs/TRUST.md's
  `TempRunOn` row makes this an obligation: "that the surveyed calls'
  embeddings attribute all-temporary (an ownership-provenance
  invariant) is an obligation of TEMPRUNS-WRITERS' exit condition",
  and the decimal path is one of the surveyed calls. So this item is
  required for milestone 5, not optional. Exit condition: a
  `DecTraceOn.holders_charged` stating the provenance part that
  applies: (1) at every cut, every reference to `a` in a tracked holder
  is charged to a retain logged in that cut's prefix of the matched log
  and not yet spent by a logged drop. Part (2), aliased operand slots
  each charged, does not apply: the decimal path has one operand, and
  each pair it builds holds `a` beside a slot that is not `a`
  (`.adoptPair`'s arms in `LeanObjectModel/DecGrammar.lean`), so no two
  slots alias. Part (3), a shared result's reference kept outside those
  holders, does not apply: the decimal result is a fresh string
  (`DecReturn`), with no retained reference to `a`, so there is no
  heap result to keep outside the holders. Taken up after OP3-5-WRITERS-GCD's `holders_charged`, reusing
  that proof's shape.
  Done in `LeanObjectModel/DecCharged.lean` (not trusted).
  `DecTraceOn.holders_charged`, from `DecTraceOn.embed_disc`'s premises,
  gives a log whose embedding holds (`DecEmbedded`), the provenance at
  the start, and a charged spine (`DecChargedCuts`) carrying it at both
  ends of every edge. At every cut the call's references to `a`, direct
  and in the cursor's live pair (`decPairS`, each slot counted), are the
  matched log's unspent retains (`tempExcess`); no prefix of the log
  spends more than it took; and the holder is a distinct holder, not
  `a`, off the writer index (`DecCharged`). A live pair holding `a`
  beside its mate charges one unspent retain beyond the direct
  references (`DecCharged.holder_pos`). Every direct reference of the
  call's to `a` is a temporary (the accounting's count is `mine a`), so
  there is no spare clause. Scope: `Q₀ = Q`, the non-lent embedding
  (`holders_charged` takes `Q a`; the known limit below).
  Tests (`tests/LeanObjectModelTests/DecCharged.lean`), at `x₄ =
  10^4608 - 1` (240 limbs; the power table reaches `10^4608`, so the top
  quotient is zero and the tracked call takes the `.basecaseLt` branch
  first; limbs, skeleton and bytes in the kernel; the input was chosen
  with a Python mirror of `decSkel`, which nothing relies on): seven real
  own edges from the entry, charged through `DecChargedCuts.of_inv`.
  They are the export's retain (a skip at count 0), the root
  accumulator, the zero, the pair `(zero, a)`'s adoption, the zero's
  retain (1 to 2), the remainder's retain and the pair's retirement.
  At the adoption the call holds no direct reference to `a`, the pair's
  slot is the stock and the log's excess is 1 (`holderA`), and an
  under-charged and an over-charged log are rejected at the cut the
  entry reaches (`not_chargedA_nil`, `not_chargedA_twice`). The last three
  edges are charged one at a time on one chain from that cut's invariants,
  each with the provenance before and after and its exact log: just
  before the retirement the call holds one direct reference and the
  pair's slot the other, excess 2; just after, two direct references, no
  holder, the log unchanged (`handover`). `holders_charged` is also applied to
  DEC-TRACE-WITNESS's full trace. DecWitness's state helpers moved into
  `tests/LeanObjectModelTests/DecTraceKit.lean`, generalised over `a`'s
  object and reader, with DecWitness's theorem statements unchanged.
  Known limit: the provenance covers the non-lent embedding only. The
  `TempRunOn` row of docs/TRUST.md states the obligation, "that the
  surveyed calls' embeddings attribute all-temporary (an
  ownership-provenance invariant) is an obligation of TEMPRUNS-WRITERS'
  exit condition", and scopes the run's accounting "for a tracked
  argument that is not lent (`Q₀ a`)". At the lent reading no
  `TempRunOn` embedding is built, so the obligation does not apply
  there; the lent results give the sign with no skip logged instead,
  for a matched trace from an entry where the tracked argument's
  count is positive and within `TempSafeRc` (for gcd, the selected heap
  operand `t`, `g.target = some t`): for traces whose steps are all the
  call's (`DecTraceOn.unshared_noSkips`, `DecTraceOn.seq_noSkips`,
  `DecTraceOn.unshared_sign`; `GcdTraceOn.unshared_noSkips`,
  `GcdTraceOn.unshared_sign`), and among other threads' steps from a
  state of the discipline at no writer of the call's where the caller
  holds a reference to the argument (`DecTraceOn.unshared_sign_env`,
  `GcdTraceOn.unshared_sign_env`).
- DEC-RENDER-COLD (owner: Interference). The decimal row
  (`DecTraceOn`, docs/TRUST.md) has the premise that both of
  `Nat.reprFast`'s once cells are initialized at the call's entry (state
  1; it never reverts). It is needed: `lean_nat_big_to_decimal` itself
  calls `Nat.reprFast` on its chunks (`renderDecimal`, Div.c:3480 and
  3490 at the pin, calling `l_Nat_reprFast` at Basic.c:4260 and 4320),
  and each such call reads the first cell, and a chunk of 128 or more
  the second (Repr.c:1872-1878); at a cold cell `lean_obj_once_cold`
  (object.cpp:2597-2605), unless its recheck under the cell's lock
  finds another caller's initialization published, runs the initializer
  (for the second cell `natPow 2 64`) and marks the result persistent,
  which no `DecPriv` form admits. The two are the only once cells the
  callee reaches, transitively through the compiled callees at the pin,
  the runtime's calls back into compiled code included
  (`scripts/once_reach.py`, run as
  `LOM_LEAN4_SRC=<lean4 checkout> python3 -I scripts/once_reach.py`, at
  the commit `scripts/runtime_audit.pins` pins: of the 122 exports of
  the compiled core library, 8 reach a once cell through the code it
  follows, and of those only `lean_nat_big_to_decimal` has a contract in
  the model; its graph is a heuristic, which may add edges and does not
  follow a closure an export receives from its caller, as
  `lean_string_foldl` does, or a pointer the runtime computes, so the
  cells it prints are candidates and a cell it does not print evidence,
  not proof, that none is reached; `lean_nat_big_to_decimal`'s two reads
  are confirmed in the pinned C at `renderDecimal`'s calls). A call through
  `Nat.reprFast` at a `Nat` of at least `2^64` reads both cells before
  it calls `lean_nat_big_to_decimal`, so the composed dispatch trace
  (DEC-RENDER-WARM, DEC-RENDER-INIT) discharges the premise there; it
  stays required for a direct entry to `lean_nat_big_to_decimal`.
  Excluded from the first version, its exit DEC-RENDER-WARM's and
  DEC-RENDER-BRANCHES' (and, for the cold reads, DEC-RENDER-INIT's): no
  merged statement traces `Nat.reprFast`'s own code around the decimal
  call (`l_Nat_reprFast` and its boxed wrapper, Repr.c:1867-1910 at
  the pin): its two `lean_obj_once` reads, warm or cold, and its two
  comparisons, the second, at a heap argument, of two heap operands
  (object.cpp:1471-1475), retaining and dropping the argument
  (`lean_bignum_nat_big_lt`, BigRuntime.c:9394-9449); its table branch
  (Repr.c:1894-1899); its `USize` branch (Repr.c:1886-1891); the
  wrapper's drop of its argument (Repr.c:1907); and the callee's branch
  below `decSplitDigits` limbs (`DecEntry`) has no grammar of its own:
  its end state is `NatBigToDecimal`'s and its run in `TempRunS`'s
  scope. This item, the first stage: a shared once-cell
  component of the global state beside the heap, with one frame at
  every existing own, other-thread and marking step; the staged once
  steps of `lean_obj_once` (lean.h:4005-4019) and `lean_obj_once_cold`
  (object.cpp:2582-2606), own and other threads', each cell bound to its
  initializer: the lock's acquisition, the state's recheck, the
  initializer's edges, the `*loc` write, the persistent marking, the
  publication (`state = 1`) and the release, a warm read admitted after
  the publication and before the release; and reachability's root for a
  live object at count 0 gated on publication. Exit condition: merged,
  with the publication-gated root, stated as a rule PERSIST-REACH
  reuses: a live object at count 0 off the deletion list is a root of
  the call's reach only if it is published (the call's: `CallAccessible`,
  `CallAccessibleR`, `CallStableReach`, `RunState.CallLoan`'s persistent
  lender, the gate in `CallLoan` at the lender's head
  (`chain.head?.getD x`, as its `.call` arm reads, covering
  `.persistent []` and `.persistent chain`), not in `Lender.OK` or
  `Lender.WinOK`, which the other threads' steps share, and the lift
  premises' global
  roots), the other threads' sets (`Accessible`, `OtherAccessible`,
  `AccessibleX`, `AccessibleS`, `OtherStableReach`, `GState.UnparkedReach`)
  left ungated, as the marker holds a pointer to it and its own
  publishing store and its own get on it must stay other-thread steps,
  an exactness over-approximation (PERSIST-REACH); the call takes no
  persistent marking step today, and once this item stages the call's
  own `lean_obj_once_cold`, the call holds its once result through its
  own reference (`mine`) until the publication, the staged step keeping
  `mine` at the result across the marking's zeroing of its count, and
  the ungated other threads' sets then holding the call's own
  unpublished result, a pure over-approximation, the marker being the
  call; "published" is ghost
  state the design adds, `GState` having none (its `marks` record only
  `lean_mark_mt`), an object persistent at the run's entry (an image's
  constant, a fixture's global) published by definition, and a once
  cell's result being published exactly when its
  cell's state is 1 (the `state = 1` store, object.cpp:2602, the step
  that publishes it), with `EnvMark`'s once-cell marking then split from
  its publication; a test that a marked but unpublished result is not a root and
  one that it is after publication, both from real entries, and the
  protocol's tests (two competing callers, a warm read before the
  release, a read before publication rejected).
- PERSIST-REACH (owner: Interference; a blocker of milestone 5's
  completion, not a later refinement). An exactness over-approximation
  of the call's reach: a live object at count 0 off the deletion list
  that another thread has marked persistent (`EnvMark.markPersistent`,
  RelySteps.lean:3089-3094 at 61e71096) but not published, or that an
  assumed step has brought in persistent (a compacted region, a loaded
  module's constant), so that the call has no pointer to it, is a root
  of `CallAccessible` (RelySteps.lean:12122), `CallAccessibleR`
  (:12128), `CallStableReach` (OwnStepS.lean:130), of the window's
  persistent lender (`RunState.CallLoan`, OwnStepS.lean:149, its
  `.persistent` arm) and of the lift premises' global roots
  (`LiftStepOK`, CallLift.lean:215; `LiftEntry`, :1137; `LiftAt`,
  CallLiftI.lean:1977; `IRestartsP`, :2037; `LiftAtLe`, CallLiftLe.lean:133;
  `IRestartsRLe`, :180; `IRestartsR`, RelyBacked.lean:273; `RestartOK`,
  IRunBuild.lean:51; `RunOK`, IRunBuildSlow.lean:65), all at 61e71096.
  It is a root of the other threads' sets too, `Accessible`
  (RelySteps.lean:12027), `OtherAccessible` (:12064), `AccessibleX`
  (:12076), `AccessibleS` (DisciplineS.lean:52), `OtherStableReach`
  (OtherStepT.lean:82), `GState.UnparkedReach` (RelySteps.lean:2085,
  mixed: the call's unparked references are roots of it too) and `Lender.OK`
  and `Lender.WinOK` (RelySteps.lean:1784, :1804, shared by both sides),
  right there for the thread that marked it, which holds a pointer to
  it. Those sets are shared by all the other threads, so leaving them
  ungated lets a thread other than the marker reach it too: an
  exactness over-approximation of the rely, not faithful, and
  conservative, C's being narrower, as only the marker holds the
  pointer. Everything reached through it is at count 0 at the marking
  (`lean_mark_persistent` zeroes every count it reaches) and stays
  shared after it (`sharedClosed`), so no unshared object is reached
  through it. Where the call's own steps read these as a permission,
  the model's step relation is a superset of C's at such an object
  (docs/TRUST.md's `GState` row names the arms: `OwnStepS`'s `prim`,
  `land`, `staleSkip`, `writer`, `thunk`, `get` and `check` arms,
  `OwnStepM`'s `prim` and `thunk` arms, `OwnPrimStep`, `OwnRefx`,
  `CallLand`, `ILiftsP`'s exchange reach, `ILiftsR` and the lift
  premises): the call may acquire a reference to it or to what it
  reaches, write a thunk's slot or exchange a ref reached through it.
  The update arms', `OwnRefUpd`'s, `RefSwapDom`'s and `RefSwapResid`'s
  authority (an owner the call reaches) admits nothing more there, the
  updated object then being `Accessible`, which their `priv` (or
  `ThreadLocal`) excludes; `OwnPublished`'s reach premise is discharged
  from the reference it consumes. A theorem over every run still holds
  of C; a claim of exactness, an existential or a non-vacuity claim
  built on such a step does not. Where the other threads' steps read
  the sets as a permission, or a negated set is an invariant's or a
  conclusion's, a larger set is conservative; where a negated set is a
  step's premise (an update's `priv`, `MarkSplit.start`'s
  `UnparkedReach`, RelySteps.lean:3339), it narrows the step, vacuously
  at such an object by `sharedClosed`, those premises concerning
  unshared objects. The
  consumers, classified by hand, are the 24 declarations reading the six
  named sets at 61e71096 that `scripts/reach_consumers.py` lists (run as
  `python3 -I scripts/reach_consumers.py`), and those with a count-0
  root of their own, found by reading: `CallStableReach`,
  `RunState.CallLoan` with `Lender.OK`, the lift premises,
  `OtherStableReach` and `GState.UnparkedReach`. The merged
  witnesses: `scripts/witness_roots.py` (run as
  `python3 -I scripts/witness_roots.py`) finds, at 61e71096, 93
  textual introductions of a count-0 root in `tests/` (a reach set's count-0
  disjunct as a tuple, from a hypothesis, or a persistent lender) in
  the closure of a test declaration naming a C-class arm, 32 of them
  named with one directly: DecTraceKit's `acc_a` (which DecWitness's
  `acc_a` and `retain_own` use), EpisodeReplayGet's `pend₁₂`, `pend₂₃`,
  `chkX`, `comX`, `getChk` and `getCom`, ForceWDomain's `ps_reach`,
  GetCommitGuard's `c₁`, `c₂` and `c₃`, GetSplit's `g₁`, `g₂`, `g₃`,
  `checkA` and `tS`, GetWindow's `wJ` and `put_not_ownRefx`, IRunBuild's
  `g₁`, `g₂`, `restartOK₂` and `restartOKR`, MainTextWitness's `gP₁`,
  `gP₂`, `incP` and `getP`, MarkSplit's `resume`, RefSwapDomDerive's
  `rootsJ` and `put_content2`, RelyBacked's `Scope.g₂` and SeqR's
  `accessD`. None of their closures (resolved per file) builds an
  environment marking or an assumed step; the script does not check
  where a fixture's count-0 object came from (its docstring states what
  it can miss). By hand: the tests' only `EnvMark` construction,
  RelySteps' `PersistSkip`, is followed by no call step; and a fixture
  that starts at a post-step state is an entry state, published by
  definition, as GetWindow's `sJ` is (GetWindow.lean:881 at 61e71096, the state
  after the assumed load `loadI`, :805, with `wJ`, :883, built from it):
  an entry state following an assumed step, so the definition of
  "published at entry" has to cover objects an assumed load introduced.
  So no merged witness depends on an unpublished root; each is affected
  until PERSIST-REACH, and stays a witness after it under that
  definition. Exit condition: a design of
  "published" (ghost state `GState` does not have) for an arbitrary
  `lean_mark_persistent`, for an assumed step's persistent objects and,
  by definition, for an object persistent at the run's entry, including
  one an assumed load introduced before it (the merged witnesses'
  fixtures all starting at such a state: `scripts/witness_roots.py`'s 93
  introductions, with GetWindow's `sJ` an entry state after an assumed
  load), with a
  Codex ideal-design round, which is also asked whether the design can
  gate the other threads' sets per thread without losing the marker's
  publishing store and its own get, and if it can, so gated; then the
  call's count-0 roots gated on it, by DEC-RENDER-COLD's rule, the
  lender's gate in `RunState.CallLoan`; with negative tests from real
  entries (at an unpublished mark, a `prim` acquisition, a `get` from a
  persistent lender, an `OwnRefx` exchange and an `OwnPublished`
  publication rejected) and the matching positive ones after its
  publication. Follows DEC-RENDER-COLD.
- DEC-ONCE-PREMISE (owner: Interference). The Lean contract
  `NatBigToDecimal` (BigNumOps.lean:333, its domain
  `NatBigToDecimalPre`) and `TempRunS`'s scope (TempRunS.lean:195)
  over-claim at a cold once cell until DEC-ONCE-PREMISE. Their TRUST rows
  state the premise as text (both of `Nat.reprFast`'s once cells
  initialized at the call's entry), but the Lean text does not: a direct
  call on `2^64` with the second cell cold takes the short branch, whose
  chunk 446744073, at least 128, reads that cell cold, runs `natPow 2 64`
  and leaves a persistent object, so the final view is not
  `V.addObj r o` (`NewObj`), and the short path's persistent marking is
  no `OwnStepS` arm's. The decimal row states the premise as text too,
  its trace's entry (`DecEntry`) not: a direct call on `10^3064`, of at
  least `decSplitDigits` limbs, renders a top chunk 10000, which reads
  the second cell. The premise needs the once-cell state DEC-RENDER-COLD
  adds; a call through `Nat.reprFast` meets it by DEC-RENDER-WARM's
  composed trace. Exit condition: the premise, both cells at state 1, a
  Lean premise of `NatBigToDecimalPre`, of `TempRunS`'s scope and of the
  decimal trace's runtime entry (`DecEntry`, or a separate statement of
  a run's correspondence with the trace), over DEC-RENDER-COLD's
  once-cell state, a direct entry required to meet it, with a positive
  test (a warm entry meets it) and a negative one (a cold entry does
  not); after DEC-RENDER-COLD, with or before DEC-RENDER-WARM.
- DEC-RENDER-WARM (owner: Interference). The warm dispatch prefix:
  the comparisons' own edges (the second comparison's retain and drop
  of the argument, which `NatBigCmp`'s end-state reading does not
  trace) and the two warm reads, composed with `DecTraceOn` at the
  callee's entry, the callee's nested reads warm, with
  `DecTraceOn.embed_disc`, `DecTraceOn.sign`, the lent reading's
  theorems and `DecTraceOn.holders_charged` lifted to the composed
  trace, the comparison's events in its log. Follows DEC-RENDER-COLD.
  Exit condition: merged, with a warm comparison at a positive-count
  argument tested, and two non-vacuity witnesses: a direct entry to
  `lean_nat_big_to_decimal` with the premise, and an entry through
  `Nat.reprFast` whose nested reads are warm.
- DEC-RENDER-INIT (owner: Interference). The cold prefix: the two
  cells' initializers as exact sequences (the first a boxed 128, no
  edge; the second `natPow 2 64`'s allocations, writes and drops,
  verified at the pin), and the call's own persistent marking of its
  fresh result, with its reference retired into the global's. Follows
  DEC-RENDER-WARM. Exit condition: merged, with the composed trace from
  cold cells tested.
- DEC-RENDER-BRANCHES (owner: Interference). `Nat.reprFast`'s table
  and `USize` branches (at a heap argument below `2^64`,
  `lean_usize_of_nat`, lean.h:2636, calls `lean_usize_of_big_nat`, which
  retains and drops it, BigRuntime.c:13675-13702), its boxed wrapper's
  drop of its argument, and
  the decimal callee's branch below `decSplitDigits` limbs, so the
  dispatch trace covers every branch and both entries; the `Nat.reprFast`
  dispatch row in docs/TRUST.md, and the decimal row's exclusion
  removed. Follows DEC-RENDER-INIT. Exit condition: merged, with each
  branch and the boxed entry tested, the `USize` branch at a heap
  argument among them.
- TEMPRUNS-SPARE (done; owner: Interference). A coverage gap, not a
  soundness gap: `TempRunS` cannot label a whole drop of a reference to
  `a` the call holds beyond its open temporaries **as spare**, with the
  temporary tally and the log unchanged (its `own` arm consumes no
  reference to `a`; its `dec` arm spends an open temporary and logs the
  drop, so a labelling that spends one at that edge, where there is one,
  is a different attribution), so its sign theorem says nothing of a run
  attributed that way. `TempRunS` is left unchanged. Exit condition:
  superseded by `TempRunOn`, whose `own` arm consumes references to `a`
  beyond the open temporaries (`c a + t.n ≤ s.mine a`), for direct
  references and steps meeting that arm's framing conditions
  (OP3-5-TEMP).
  Done: superseded by OP3-5-TEMP (#216), the exit met. `TempRunOn`'s
  `own` arm (`TempLabel`, `LeanObjectModel/TempRunOn.lean`) labels such
  a drop as spare, the tally and log unchanged, for direct references
  and steps meeting its framing conditions, and
  `TempRunOn.boundary_sign` (`LeanObjectModel/TempRunOnSign.lean`)
  covers runs with such edges: the sign of the logged temporary
  residue, under premises including a tracked argument that is not lent
  (`Q₀ a`), `Q₀` within `Q` and each lent object of `Q` at a positive
  `hf`, from a start of the discipline with closed accounting, at a
  closed final log, the writer family meeting `WrLabOK`. The tests
  (`tests/LeanObjectModelTests/TempRunOn.lean`) are one-edge labels:
  `SeqR`'s `W7` whole drop of the call's spare reference is an `own`
  edge with no open temporary (`spare_own₀`) and, in a variant where
  the call holds one more reference, beside one (`spare_own₁`); they
  prove no sign of their own.
- COPY-SRCDROP (inherited from main, routed to OP3-LIFT): the call's own
  steps change no single-threaded object of the caller's protected set
  (`OwnStepM.prim`'s and `OwnStepS.prim`'s `stQ`), so a call copying a
  protected single-threaded source (`lean_copy_expand_array`'s shared
  path, object.cpp:2424-2446, which drops the source after the loop) is
  not a run of `GRun` or `GRunS`; the sequential call rules
  (`CallRules.lean`) cover it, and they take the element's increment
  whole (`CallStep`, `IRun`'s own step). With an element at a shared,
  unfrozen count they miss its stale pass, as the lift and run families
  do: OP3-LIFT carries the sequential contracts to split increments too.

- `RCSoundMT`, the domain of a drop, assumes no reference is in flight
  between threads on the objects it bounds. The global invariant
  (`GlobalCount`) records such transfers, and gives `RCSoundMT` when
  nothing is being deleted and no entry lowers a tracked count
  (`GlobalCount.rcSoundMT`). The drop's domain is restated over
  `GlobalInv` (`DropPreGlobal`), as are the frees', the copies' and
  the `ensure_exclusive` functions' (`LeanObjectModel/GlobalDomains.lean`,
  `LeanObjectModel/ArrayGlobal.lean`), which closes milestone 4's exit
  over `GlobalInv`; the other domains that assume
  `RCSoundMT` (the big-number and closure contracts, milestone 5's) have
  global forms (`BigNumGlobal.lean`, `ClosureGlobal.lean`; application
  and forcing in `ApplyGlobal.lean`, with no sequential entry), and
  `DropLedgerOK` and
  `StaleOnly`, like `commitDec_final`'s hypotheses, are premises on the
  other threads, not derived from a per-thread account of the ledger.
- The address-profile premise (`docs/TRUST.md`,
  `LeanObjectModel/Address.lean`, `docs/design/address-profile.md`):
  the model's storage addresses are canonical byte coordinates of the
  target's profile `A` (`[0, A.top)`; `x86_64_4level`, `x86_64_5level`,
  `aarch64_va48`, `aarch64_va52`, and `flat`, sound only for an
  alias-free adapter), each naming one memory byte. An audit against
  hardware aliasing found that addresses are compared as naturals and
  `ObjAddrOK` bounded objects only by `2 ^ 64`, so a flat, aliasing
  projection under AArch64's Top Byte Ignore made the frame claims
  false (the counterexample `inc_rejects_tbi`, kept as a regression at
  `flat`, `tests/LeanObjectModelTests/AddressProfile.lean`). The
  library is explicit in `A` everywhere (no default, no compatibility
  module): `ObjAddrOK A` (layout plus `AddrProfile.RangeOK`), `ObjAt`,
  `Encodes`, `EncodesView`, `ValueAt` (`p ⇝[A; view] x`), `AllocView.WF A`
  (which adds `ByteReader.Within A` of the state's reader),
  `RuntimeEnv A` (`fresh_ok`, `reserve_ok`: every grant within the
  profile, so allocations, zero-size reservations and big-number
  scratch storage are), `AllocView.Reserved E` (`E.Reserve`), `CStrAt A`,
  and in the call rules `oomMax A`, `CallEnd.Permitted A`,
  `RuntimeEnv.anyRoom A`, `AllocView.Room A`, `CodeSpec.Progress A`,
  `CallableOn A` (replacing #68's `userMax`), and under the adapter's
  environment `CodeSpec.Legal E`, `IsFun E`, `IsFun2 E`,
  `LeanRepr.ofCode E` and `IsUnforcedThunk E`. The call rules have a
  free-only reservation (`CallState.resv`, the `reserve` and
  `freeReserved` steps for `mi_malloc(0)` and `mi_free_size(p, 0)`,
  `CallInv`'s clauses for it, and a return asks `resv = []`). Every
  runtime contract keeps `WF A` (the `AllocView.WF.*` theorems, generic
  over `A`), and `CallStep.inv` keeps it at every state of a call. The
  closure application contracts (`Apply*`), and those that run a
  closure's code through them (`ThunkForce`, `ThunkGetAny`,
  `ThunkGetOwn`), accept any post of the callee's spec, and keep it
  given the callees' legality on 64-bit argument words
  (`CodeSpecs.Legal E S`) and packable fresh grants
  (`RuntimeEnv.Packable`), when the globals each callee declares are
  among the caller's (`Γ.roots`), `LeanObjectModel/ApplyInv.lean`. An
  application from an entry state on the closure and 64-bit arguments
  ends in an entry state on its result with the same globals (`Apply.entryOK`, `Apply.wf`,
  through every arm of `apply.cpp` and every depth of
  over-application). The thunk theorems (`ThunkForce.entryOK`,
  `ThunkGetAny.entryOK`, `ThunkGetOwn.entryOK` and their `.wf` forms)
  start from an entry state of a call holding no tokens (the thunk
  borrowed; other tokens move to the frame, `CallInv.frame_out`) and
  ask separately that what the thunk reaches be in a drop's domain
  (`DropStorage V (· = t)`); without it a forced thunk's value may have
  no allocator block, and its owned copy no entry state. The read lemmas
  of `p ⇝[A; view] x` have `simp` forms that take the profile from a
  local `AddrProfile.InScope` instance, so `simp [h]` uses them
  (`ValueAt.InScope.*`). Wraparound: no range within a profile wraps
  (`top ≤ 2 ^ 64`). Non-canonical addresses and LAM: the adapter's
  deployment premises, not stated over the model. Both adapters use
  `x86_64_4level`. The fixture, contract and closure checks of dumped
  bytes run at the host's profile (`CallCheck.A`): `x86_64_4level` on
  x86-64, `aarch64_va48` on AArch64. Open (step 2 of
  `docs/design/address-profile.md`): `AllocView.retire`'s ownership
  premise.
- ACQUIRE-ENTRY-SHARED (owner: HKEEP; merged text
  unchanged). `PendingOp.OK`'s `.acquire` arm (RelySteps.lean:1899-1901)
  asks only the amount bound, a well-formed lender and the lenders'
  `NoClosureLender`/`NoRefLender`. It does not ask the target to be
  shared. A well-formed entry can therefore carry an open acquisition on
  an unshared target: a leaf at count 2 with three held references, one
  `.incPending`, and `.acquire a 1 (.parked a)`, `GlobalCount`'s
  equation `2 = 3 − 1` holding. `EnvStepX.mark` (EnvStepX.lean:486-490)
  excludes only open `.staleCheck` records, and `EnvMark.markMt` has no
  ledger condition, so a marking can take that count to MT while the
  acquisition stays open. (A persistent marking is already blocked:
  `EnvMark.markPersistent` forbids `.incPending` on every object it
  marks, RelySteps.lean:3046-3057.)

  The runtime never opens such a record. Its retain path opens an
  acquisition only after a test that read a thread-shared, unstuck count
  (`lean_is_unstuck_mt`, lean.h:686-688). In the model, an acquisition
  is opened only by `PendStepX.begin` (EnvStepX.lean:255;
  `PendStep.begin` in the unsplit rely), and only at a state whose count
  is shared and not stuck (`rcStuckSt < rc < 0`, the frozen band up to
  `LEAN_RC_STICKY` included). That count may differ from the one the
  test read, as in StaleInc's `beginFrozen`, where the state is at
  `LEAN_RC_STICKY` and the relaxed test read an older, unfrozen count.
  Nothing here claims more: that a target stays shared while its
  acquisition is open would also need the model's bound on in-flight
  adjustments and the exclusion of persistent marking during the
  acquisition.

  The admission makes the entry an over-approximation. The run
  guarantees take the entry as a hypothesis (such as `DisciplineS.seq`,
  DisciplineS.lean:4766, over `GRunS.Seq`), so the example is one more
  case they cover, not a case they rely on. Under the current
  definitions no merged theorem is contradicted by the example.

  Rule: a new contract that needs entries without this case (an open
  acquisition on an unshared target) states a shared-target entry
  condition under a new name in its own definitions. It does not tighten
  `PendingOp.OK`. Such a condition removes this example; it does not by
  itself make entries realizable.

  Fixture search: ten source sites in tests/LeanObjectModelTests
  introduce an open `.acquire` record into a fixture state
  (BigTemp:2007, CrossBorrow:58 and 233, MarkEvent:1592, OwnApply:1287,
  RelyAccess:2127, RelySteps:3843, 3970 and 4084, StaleInc:210), some
  feeding several states (CrossBorrow's `op` four of them); BigTemp's
  post-commit state (2011) has the record erased. Every target is
  MT-shared, at a count below 0 (`LEAN_RC_STICKY` at StaleInc), so no
  fixture has an open acquisition on an unshared target. (MarkEvent's
  record deliberately fails `PendingOp.OK` by its lender, not by its
  target.)
- IRUN-BUILD-HPUT (owner: Interference; open, pending Kim's decision): a
  put whose target can carry a get window is not liftable through the
  headline builders. `IRun.iLiftsRLe_fast` and `IRun.iLiftsRLe_marks`,
  and their restart forms, ask `SwapReady` at each exchange, and
  `SwapReady` quantifies over every state at the exchange's call state
  that is of the discipline, laid out, with well-formed tokens, carrying
  `RestartOK` and idle (`CallIdle`: no marking of the call's in
  progress), not only over the states the run reaches. For a put into a
  shared ref at a nonpositive count, `hput` asks, under `Q x → Pw x`,
  that no such state has a get window open on the target; the discipline
  rules out a window in the remaining case, `Q x` without `Pw x`.
  (Separately, `SwapReady` asks the ref outside `Q₀` at a nonpositive
  count.) So a put whose target can carry a get window at some such
  state is not `SwapReady`, even when the run reaching the put emptied
  the slot by its own take, so that no window is open where it actually
  puts (`IRunBuildGuarded.put_notReady`: at a persistent ref whose slot
  an open get window emptied, a state of everything `SwapReady` asks,
  `hput` fails). The take/put pairs of compiled `ST.Ref.modify` and
  `modifyGet` on a persistent ref can hit this, whenever some state
  `SwapReady` checks admits a window on the ref; persistence alone is
  not enough. Where the discipline excludes a window on the target,
  `hput` is discharged (`IRunBuildGuarded.liftsFastP`, `noWindowP`).
  `Ref.swap` and `Ref.set` are not affected: the exchange they record
  has a non-null old word. Two options, from two Codex opinions:
  - prove `hput` along every prefix from the run's actual entry that
    matches what the call observes. This changes proof devices only. It
    covers runs in which no environment events can conceal a refill and
    a window opening (a scalar-to-scalar `modify` with a fast mark and
    no environment events between the take and the put, say), but not
    general `modify`: a slow mark before the put can conceal both.
  - give a successful take a refill authority that the matching put
    consumes, as protocol state in a refined rely whose steps project to
    `OtherStepP`/`OtherStepPB`. This leaves `EnvStepP`, `OtherStepP`,
    `RefSwapEffect` and `RefSwapDom` unchanged, with the contracts
    parameterized by the refined rely. The obligation it adds is that
    compiled paired helpers, and admitted unsafe or FFI code
    (`ST.Ref.take`, `ST.Ref.put`), respect the protocol, or a trusted
    premise saying so.
- DROPFREES-HIADDR (owner: Interference; open, pending Kim's decision): on a
  profile wider than `2 ^ 48` (`flat`, `x86_64_5level`, `aarch64_va52`)
  the global model's primitives that allocate through
  `AllocView.FreshBlock` (`Prim.copySarray`, `Prim.copyString`,
  `Prim.copyArray`, and the copy path of `Prim.sarrayEnsure`,
  `Prim.stringEnsure` and `Prim.arrayEnsure`) ask no `Packable` of their
  result and take no `RuntimeEnv.Packable` premise, so a run from a seed
  of packable objects can publish a tracked object at or above `2 ^ 48`
  (a copy at `2 ^ 48` on `aarch64_va52`, then a constructor at `0x40`
  adopting it as its one field). A whole drop of the constructor (the
  primitives `decRef`/`decRefCold`, `Prim` and `PrimX`: every drop the
  call makes, its own steps having no deletion arm, and another
  thread's whole drop) would free the copy as a non-root, which
  `DropFrees` rejects (`Packable`), so it is not a step, while the
  pinned runtime frees both (the worklist links the copy to the empty
  list's null head, object.cpp:317-333, 469-483). Another thread's
  split deletion (`EnvStepP.del`, `EnvStepX.del`: `DelStep.scanFinal`
  asks `Packable` of the previous head only, and `DelStep.pop` takes
  the head's full address) does admit it. Theorems whose seed is the
  discipline alone, such as `GRun.call`, `GRun.callMut`,
  `GRun.callMutP`, `GRun.callMutP_lent`, `GRun.callMutIdle`,
  `GRun.callPrim`, `GRun.accounting_discipline`,
  `TRun.accounting_discipline` and `TRun.discipline_posts`, make no
  claim about a run in which such an object is freed as a non-root by a whole drop.
  Seeds that exclude it, for the objects the call's held references and
  declared globals reach: `CallInv.storage` (`DropStorage`), taken
  directly by `LegalRun.summary` and through `EntryOK` by
  `CallPost.summary`, `Apply.entryOK` and `Apply.entryOKX`, with a
  thunk root's separate `DropStorage` premise in the thunk theorems;
  `CallState.ReadsLaid.storage` (`Apply.globalInv`); the lift's storage
  (`LiftEntry` in `LegalRun.liftOwn_entry`, `LiftAt` in `IRun.iLifts`
  at its initial own event and through its restarts, `LiftAtLe` in the
  `Le` lift variants); `RuntimeEnv.Packable`, which constrains the
  positive-size grants of the sequential application and thunk
  theorems' environment; and `A.top ≤ 2 ^ 48` (`IRun.iLiftsRLe_ownEnv`).
  No such object can be laid out in `x86_64_4level`, both adapters'
  profile, or in `aarch64_va48`. The options for that decision: a trusted
  `RuntimeEnv.Packable`-style premise on those steps, with this note and
  a check of mimalloc's address hints; restricting the global results to
  `A.top ≤ 2 ^ 48`; or this note alone.
  Correction: the first assessment ("not a defect": every path that
  creates a tracked object asks `Packable`) was wrong; it missed that
  the global model's `FreshBlock` primitives ask none. An independent
  Codex check of that claim found the counterexample above.


## Non-goals

- PLATFORM-32: a width-generic model, and 32-bit targets (wasm32 among
  them), are out of scope (the target-platform row of `docs/TRUST.md`).

## Waiting on

- **Milestone 5, concurrency:**
  - `lean-verified-c-compiler` milestone 10: the concurrent
    per-invocation source statement. Requested as `[from
    lean-ffi-proofs]` in kim-em/lean-verified-c-compiler#236, and now
    kim-em/lean-c-ffi-proofs's to follow.

  No Lean release is waited on: the `m_rc` premise (`docs/TRUST.md`)
  replaces the relaxed-atomic RC change. The
  interference statement (`LeanObjectModel/Interference.lean`) does
  not wait on milestone 10, nor does the global invariant
  (`LeanObjectModel/GlobalInv.lean`). Multi-threaded and persistent
  objects under the `m_rc` premise, and the theorems about calls made
  from several threads, do.
- **Open PRs changing trusted definitions:** none.

## Coordination

- kim-em/asm_extern#124 tracks what asm_extern does with this package.
  asm_extern now requires `lean_object_model` at a0d0ca0 and imports
  `LeanObjectModel`.
- kim-em/lean-c-ffi-proofs requires this package, at 6c9b322 (a commit
  of `main`) in both `c/` and `bridge/`.
