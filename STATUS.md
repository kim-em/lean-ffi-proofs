# Status of lean-object-model

This repository was kim-em/lean-ffi-proofs, whose `core` package it now
is (PLAN.md, *The split*). The status of the `c` package, its header
lock, the C fixtures and milestone 1's statement and proofs (branch
`lvcc-bridge`, `bridge/`) moved to [lean-c-ffi-proofs's
STATUS.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/STATUS.md), as did the deviations and open items about
`c`. This file's pre-split text is at commit 653b64a, as history.

## Toolchain

`leanprover/lean4:v4.38.0-rc1` (`lean-toolchain`), shared with
`lean-c-frontend` and `lean-verified-c-compiler` (kim-em/lean-verified-c-compiler#253);
`asm_extern`'s move is kim-em/asm_extern#121.

## Milestones complete

Audited against PLAN.md's *Milestones* (this package's parts, and
the exits that stayed here) at main 6c9b322, whose CI run passed
(`scripts/check.sh`: build, axiom check, fixtures, audit).

- **Milestone 1:** the package, CI, `docs/TRUST.md`,
  `docs/SOURCES.md` and this file; `Own` and `AbiVal`
  (`LeanObjectModel/Basic.lean`); the scalar `LeanRepr` instances
  (`LeanObjectModel/Repr.lean`) with their heap independence
  (`LeanRepr.HeapIndep`, the empty-heap facts a scalar call needs) and
  non-vacuity (for the floats `FloatBits.float_ofBits_toBits`). The exit
  moved to kim-em/lean-c-ffi-proofs.
- **Milestone 2:** `LeanHeap`, `Encodes` and `Layout`
  (`Heap.lean`, `Encodes.lean`, `Layout.lean`); `LeanRepr` for
  `ByteArray`, `FloatArray`, `String` and `Array α`
  (`Repr/Objects.lean`); the byte-reader footprint lemmas
  (`Footprint.lean`, and over a view `View.lean` and `PointsTo.lean`,
  with a constructor's `m_tag` in its footprint, decision 23 a);
  `RCSound` and `BorrowedLive` for the borrowed-entry counts
  (`RC.lean`); the per-type lemmas from `deriving LeanRepr` (decision
  21 a: `leanField_*`, `leanTag_*`, `leanAddr_*`, `leanMk_*`,
  `leanInv_*`, `leanSet_*`, from the generic lemmas of
  `CtorFields.lean`; tested on `Rec`, `Shape` and an abstract machine in
  `tests/LeanObjectModelTests/DeriveFields.lean`). Exit: the footprint
  lemmas are proved, and `scripts/fixtures.sh` passes (112 fixtures,
  211 objects, every delivered type). Not part of it yet: `BaseIO` and
  `IO` at an `@[export]` boundary (PLAN.md's open item, decision 24 a),
  which #39 would add as a milestone 2 bullet.
- **Milestone 3:** the allocator and panic contracts
  (`Runtime.lean`: `AllocSmallObjectCore`, `AllocObject`, `MiMalloc`,
  `AllocCtor`, `NoReturn`, `IncHeartbeat`; non-vacuity
  `allocCtor_satisfiable`); `RCSound`, and `RCBalanced` with `produced`
  for results (`ResultFacts.lean`: `Inc.rcBalanced`,
  `AllocView.WF.ctorResult_rcBalanced`, `RCSound.of_rcBalanced`);
  `deriving LeanRepr` (`derive/`); small `Nat` and `Option` results
  (`RuntimeFacts.some_nat_result`); `lean_inc` of borrowed children
  (`ctorResult_of_inc_rcBalanced`, `_rcSound`, `_rcSoundMT`); heap
  monotonicity of the representations (`Mono.lean`); the relaxed-atomic
  RC proposal drafted (`docs/upstream/relaxed-rc.md`; its text still
  cites v4.37.0's `lean.h`). Exit: the contract fixtures pass
  (`contractcheck`, 3794 records, with mutation self-tests).

## In progress

- **Milestone 4:** every bullet of this package's part is on main: the
  drop and deletion contract (`DropBy`, `Deletion`, `DecRef`,
  `DecRefCold`), `FreeObject`, `MiFree`, the copies and the three
  `ensure_exclusive` functions (`Runtime.lean`), with consistency,
  `RCBalanced` (`consumed` and `produced`) and frame facts
  (`FreeFacts.lean`, `CopyFacts.lean`: `CopyExpandArray.facts`,
  `*EnsureExclusive.facts`); `Ref`, `Uniq`, `exclusive_frame`,
  `LeanRepr.Local` for every instance, `Reuses` (`Ownership.lean`; the
  in-place example `inPlaceUpdate` proves pointer reuse only, until the
  contracts carry an allocation trace); `rc_balance`; contract fixtures
  for each new contract. Gap: PLAN.md's three milestone 4 open items on
  the RC ledger (out-of-scope references, the sticky-drop slack, and
  ownership transfers that write no count; the exit waits on the last
  two) are not settled on main. #40's ledger entries settle them. The
  exit itself (`xorInto` in C) is kim-em/lean-c-ffi-proofs's.
- **Milestone 5:**
  - On main:
    - big numbers (`ByteArray`s holding their `BigNat`: `IsBigNum`,
      `bigNatBytes`, `bigIntBytes`) and `LeanRepr Nat` and `Int` for
      all values;
    - contracts for the operations PLAN.md enumerates
      (`lean_nat_big_{add,sub,mul,div,mod,eq,lt,le}`, the
      `lean_int_big_*` counterparts with `ediv`/`emod`, and construction
      from `uint64`/`size_t`/`int64`), with their facts
      (`BigNum.lean`) and contract fixtures;
    - closures (`ObjBody.closure`) and `lean_apply_n` through a heap
      interpretation (`CodeSpecs`, `IsFun`, `Apply`, `apply1_correct`),
      for closures whose captures are tagged scalars;
    - forced thunks and completed tasks (`ThunkGet`, `TaskGet`,
      `thunkGet_correct`, `taskGet_correct`), with `DropPre` excluding
      task deletion;
    - `lean_inc_ref_huge_n`, through `IncRefN`.
  - The interference argument (`Interference.lean`). Stated:
    - `Rely`, the steps other threads may take on the objects a call
      protects;
    - `Interleaved`, the call's steps and theirs in any order;
    - per-call accounting, `CallBalanced`, `CountsFollow` and `CallRun`.

    Proved: `Rely.setRc`, `Rely.not_exclusive`, `Rely.keeps_held`,
    `Interleaved.rely`, the interference-tolerant frame `FrameOK.rely`,
    `Interleaved.boxed` (a local representation survives the
    interleaving), `CallBalanced.trans`, `CallBalanced.rely` and
    `CallRun.balanced`.

    Missing:
    - the heap invariant the runtime and the other threads preserve:
      the signed ledger of transfers in flight and the
      deletion-in-progress state (#40 defines it, `GlobalInv`, with
      per-step preservation lemmas). That they preserve it stays a
      trusted premise either way;
    - any theorem about a call that uses `Rely` or `CallRun`, and a
      non-vacuity example for them;
    - the safe-publication premise (a happens-before edge from each
      object's initialisation and each ownership handoff to the call).
      It is not stated here. The synchronization evidence the
      concurrent boundary carries moved to kim-em/lean-c-ffi-proofs.
  - Gaps:
    - closures capturing heap objects as function values (#38, which
      conflicts with main and needs a rebase onto the split);
    - contracts for `lean_mark_mt` and `lean_mark_persistent` (PLAN.md's
      contract table, phase 5). No open PR has them;
    - multi-threaded and persistent objects under the relaxed-atomic RC
      mode, and any concurrent theorem about a call (see *Waiting on*).
  - Beyond PLAN.md's milestone 5 list, in open PRs:
    - the other big-number entry points (#37, #41);
    - forcing a thunk on the single-threaded path, and `lean_io_wait`
      (#37).
  - Exit ("the closure and thunk contracts and the interference
    argument"): the thunk contracts are met, for completed thunks as
    PLAN.md scopes them. The closure contracts are partial (#38). The
    interference argument is stated without its invariant (#40).

## Available

- The package (`lean_object_model`) builds with no dependencies, and CI
  checks that it has none (`scripts/no-dependencies.py`).
- `scripts/rename-from-leanffi.sed` renames downstream code from the
  pre-split names (`leanffi_core`, `LeanFFICore`, `LeanFFI`).
- `scripts/check.sh` runs locally everything CI runs.
- `scripts/fixtures.sh`: runtime objects checked against `Encodes` and
  `LeanRepr` (needs a host C compiler).

## Open items

- `RCSoundMT`, the domain of a drop, assumes no reference is in flight
  between threads (PLAN.md's open items on the ledger's entries; #40
  would settle them).
- `BaseIO` and `IO` at an `@[export]` boundary (decision 24 a): #39.

## Waiting on

- **Milestone 5, concurrency:**
  - the relaxed-atomic RC change (`docs/upstream/relaxed-rc.md`) in a
    Lean release. It is still a draft: Kim opens it on
    leanprover/lean4, and no upstream PR exists yet;
  - `lean-verified-c-compiler` milestone 10: the concurrent
    per-invocation source statement. Requested as `[from
    lean-ffi-proofs]` in kim-em/lean-verified-c-compiler#236, and now
    kim-em/lean-c-ffi-proofs's to follow.

  The interference statement (`LeanObjectModel/Interference.lean`)
  waits on neither, nor does #40's global invariant. Multi-threaded and
  persistent objects under the relaxed-atomic mode, and the theorems
  about calls made from several threads, wait on both.
- **Review:** #37, #38, #39, #40 and #41 change trusted definitions
  (`needs-human-review`). #41 is stacked on #37, and #38 must be rebased
  onto main first.

## Coordination

- kim-em/asm_extern#124 tracks what asm_extern does with this package.
  asm_extern now requires `lean_object_model` at 6c9b322 and imports
  `LeanObjectModel`.
- kim-em/lean-c-ffi-proofs requires this package. Its pin, 4d80782, is
  a commit of the split's branch and not on main.
