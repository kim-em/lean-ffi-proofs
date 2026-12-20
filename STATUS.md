# Status of lean-object-model

This repository was kim-em/lean-ffi-proofs, whose `core` package it now
is (PLAN.md, *The split*). The status of the `c` package, its header
lock, the C fixtures and milestone 1's statement and proofs (branch
`lvcc-bridge`, `bridge/`) moved to kim-em/lean-c-ffi-proofs's
`STATUS.md`, as did the deviations and open items about `c`. Until
that repository publishes it, they are in this file's pre-split copy,
at commit 653b64a.

## Toolchain

`leanprover/lean4:v4.38.0-rc1` (`lean-toolchain`), shared with
`lean-c-frontend` and `lean-verified-c-compiler` (kim-em/lean-verified-c-compiler#253);
`asm_extern`'s move is kim-em/asm_extern#121.

## Milestones complete

None yet.

## In progress

- **Milestone 1:** `Own`, `AbiVal`, the layout constants, the
  heap model's types, `LeanRepr` with the scalar instances, their heap
  independence and non-vacuity (for the floats through
  `FloatBits.float_ofBits_toBits`); the axiom check, the audit and their
  self-tests (`scripts/check.sh`).
- **Milestone 2:** `Encodes` over an abstract byte reader;
  `LeanRepr` for `ByteArray`, `FloatArray`, `String`, `Array α`, small
  `Nat` and `Int`, `Option`, `Prod`, `Sum`, `Except` and `List`, with
  decision procedures; the footprint lemmas for `ByteArray`, `FloatArray`,
  `String` and `Array α`; the runtime fixtures (`scripts/fixtures.sh`:
  81 values, built by the runtime's constructors, by Lean's compiled code
  including static closed terms, and read back from compacted regions;
  closures and thunks among them). For `asm_extern` (its milestone 11):
  `EncodesView H roots view`, a view that holds only the footprints of
  the objects reachable from `roots` through constructor fields and
  array elements (no header, no `m_capacity`, no NUL), with the
  footprint lemmas over it
  (`ByteArray`, `FloatArray`, `String`, `Array α`, and the payloads of
  an `Array UInt64`'s or `Array Float`'s boxes), monotonicity,
  uniqueness of the value at an address for the types with
  `LeanRepr.ViewUnique`, a masked reader (`maskView`), and a converse
  for finite heaps (`encodesView_ofList_iff`, decidably
  `EncodesViewList.toView`), with constructors of a heap from a view
  for each representation (`IsByteArray.ofView`, `IsFloatArray.ofView`,
  `IsString.ofView`, `IsArray.ofView_uint64`, `IsArray.ofView_float`).
- **Milestone 3:** the count primitives (`incRefN`, `decRef`),
  agreeing with Lean's own RC model and with the runtime (contract
  fixtures); `RCSound`, `RCBalanced` and `FrameOK`; the runtime contracts
  over an `AllocView` (allocation, panics, heartbeat, `lean_alloc_ctor`,
  `lean_inc`, count updates), with frame lemmas, preservation of the
  view's consistency, constructor results (`AllocView.WF.ctorResult`) and
  non-vacuity (`some_nat_result`); `deriving LeanRepr` (separate branch
  `m3-derive`); the relaxed-atomic RC proposal draft
  (`docs/upstream/relaxed-rc.md`); the RC discipline's lemmas for
  results (`RCBalanced` with `produced`, `LeanObjectModel/ResultFacts.lean`):
  `lean_inc_ref_n` accounts for `n` added references on every path
  (`incRefN_countStep`, a relation between count kinds: a tracked count
  moves by `n` unless it saturates, into the stuck range or the sticky
  bands; on a persistent, frozen or stuck count the modelled increment
  leaves the count unchanged, as the runtime skips the write, and the
  skipped increment still produces its references), `lean_inc`,
  `lean_inc_ref_n` and `IncEach` produce the references they add to live
  objects and keep every shape (`Inc.rcBalanced`, `IncRefN.rcBalanced`,
  `IncEach.rcBalanced`), a constructor result produces its own reference,
  consumes its fields' and keeps the input's shapes
  (`AllocView.WF.ctorResult_rcBalanced`; these balances need a
  consistent view, not sound counts; the counts stay sound, `RCSound` or
  `RCSoundMT`, when the caller held the fields' references,
  `ctorResult_rcSound`, `ctorResult_rcSoundMT`), and with its
  borrowed children incremented first it only produces
  (`ctorResult_of_inc_rcBalanced`, `ctorResult_of_inc_rcSound`,
  `ctorResult_of_inc_rcSoundMT`); `RCSound` survives a balanced step
  (`RCSound.of_rcBalanced`); heap
  monotonicity of the representations (`LeanObjectModel/Mono.lean`): a
  local representation holds in any heap agreeing with its own on its
  footprint (`LeanRepr.Local.of_agree`), and, in a closed heap and at a
  tagged scalar or an object of the heap, survives every step that keeps
  the shapes of the objects already there (`LeanRepr.Local.mono`,
  `of_extends`, `of_set_fresh`, `publish`, `addObj`, `setRc`).
- **Milestone 4:** the drop and deletion contract (`DropBy`,
  `Deletion`: `lean_dec_ref` and `lean_dec_ref_cold`), `lean_free_object`,
  `mi_free`, `mi_free_size`, the copies and `ensure_exclusive` for byte
  arrays, strings and arrays; preservation of the view's consistency,
  `RCBalanced` (with `consumed` and `produced`) and the frame for drops,
  frees, the byte-array, string and array copies
  (`lean_copy_expand_array_nonlinear` on both its paths:
  `CopyExpandArray.facts`) and the three `ensure_exclusive` functions
  (`*EnsureExclusive.facts`, with the fresh copy's allocator block, the
  survivors' block records and shape preservation, so `IsArray` moves to
  the result, `CopyExpandArray.isArray` and `ArrayEnsureExclusive.isArray`,
  and the result is in the next copy's domain,
  `CopyExpandArray.dropPre_result`);
  `RCBalanced.trans`, `RCBalanced.trans_new`,
  `RCBalanced.of_payload` and `RCSoundMT.of_rcBalanced` for composition;
  `Ref`, `Uniq`, `exclusive_frame`, `LeanRepr.Local` for every instance,
  `Reuses`; the `rc_balance` tactic and its tests, and a core-level model
  of an in-place update (`inPlaceUpdate`, which proves pointer reuse
  only, until the contracts carry an allocation trace); contract fixtures
  for each new contract, with mutation self-tests. (`xorInto` in C is
  kim-em/lean-c-ffi-proofs's.)
- **Milestone 5:** big numbers as v4.38.0-rc1 builds them
  (`ByteArray`s holding their `BigNat`: `IsBigNum`, `bigNatBytes`,
  `bigIntBytes`), `LeanRepr Nat` and `Int` for all values, and the
  boundary contracts (construction from `uint64`/`size_t`/`int64`,
  `lean_nat_big_add`/`sub`/`mul`/`div`/`mod`,
  `lean_int_big_add`/`sub`/`mul`/`div`/`mod`/`ediv`/`emod`, the inline
  `lean_nat_add` and the comparisons; results fresh, `NewBig`, or for the
  remainders possibly the first argument, `SharedBig`; a `Nat` zero
  divisor answered without allocating; domains restricted to argument
  counts the primitives' temporary references leave unchanged,
  `TempSafe`) with their facts; closures
  (`ObjBody.closure`), `lean_apply_n` through a heap interpretation
  (`CodeSpecs`, `IsFun`, `Apply`, `apply1_correct`: an extern applying a
  closure argument computes the function), closures capturing heap
  objects (`IsFun`'s capture invariant, local to what the captures reach,
  `CapturesLocal`, kept by the release, `ReleaseClosure.capture`; function
  values are local, `LeanRepr.ofCode_local`) with the reference counts
  through `lean_apply_1` (`ReleaseClosure.rcBalanced`: the closure's
  reference consumed, one per capture produced for the code, which a
  code spec must consume through balanced steps, `CallSteps` in
  `Accepts1`; and `apply1_sound`), completed tasks and forced
  thunks (`ThunkGet`, `TaskGet`), with `DropPre` excluding task
  deletion; the interference argument's statement (`Rely`, `Interleaved`,
  the interference-tolerant frame `Interleaved.boxed`, per-call
  accounting `CallBalanced`, `CallRun`). Fixtures: 112 values (211 objects), a task completed by the task manager among them,
  big numbers built by the runtime, by Lean code and by compaction;
  contract fixtures for the big-number entry points and for
  `lean_apply_n`. Not yet: the concurrent global invariant (signed
  ledger of transfers in flight, deletion in progress) and any
  concurrent theorem about a call (see *Waiting on*); thunk forcing and
  task waiting; external objects; `apply1_correct` and `apply1_sound`
  for a closure without a positive single-threaded count: a
  multi-threaded one (the runtime increments the captures before the
  final drop, so they survive, but these proofs do not follow a
  multi-threaded drop's deletion; `apply1_of_release` gives the result
  from the release's shapes) or a persistent one; captured tasks with
  tracked counts (excluded, as from `DropPre`); one balance across
  `lean_apply_1`'s release and call (each is balanced on its own); and
  correctness and count theorems for `lean_apply_n` beyond the saturated
  one-argument case (its contract, `Apply`, covers every case, and the
  fixtures check it); contracts for the
  other big-number entry points (`lean_int_big_neg`, `succ`, bit
  operations, shifts, `pow`, `gcd`, conversions to and from strings).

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
  between threads (PLAN.md's open item on the ledger's transfer
  entries).

## Waiting on

- **Milestone 5, concurrency:** the relaxed-atomic RC change
  (`docs/upstream/relaxed-rc.md`) in a Lean release, and
  `lean-verified-c-compiler` milestone 10 (the concurrent
  per-invocation source statement, a `[from lean-ffi-proofs]` request
  on kim-em/lean-verified-c-compiler#236, now kim-em/lean-c-ffi-proofs's
  to follow). The interference statement in
  `LeanObjectModel/Interference.lean` depends on neither; the theorems
  about calls made from several threads wait on both.

## Coordination

- kim-em/asm_extern#124: what asm_extern is expected to do with `core`
  (this package), and when. asm_extern is to apply
  `scripts/rename-from-leanffi.sed` in one PR once the split merges.
- kim-em/lean-c-ffi-proofs requires this package.
