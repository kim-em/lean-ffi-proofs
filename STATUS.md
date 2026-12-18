# Status of lean-ffi-proofs

## Toolchain

`leanprover/lean4:v4.38.0-rc1` (`core/lean-toolchain`), shared with
`lean-c-frontend` and `lean-verified-c-compiler` (kim-em/lean-verified-c-compiler#253);
`asm_extern`'s move is kim-em/asm_extern#121.

## Milestones complete

None yet.

## In progress

- **Milestone 1, `core`:** `Own`, `AbiVal`, the layout constants, the
  heap model's types, `LeanRepr` with the scalar instances, their heap
  independence and non-vacuity (for the floats through
  `FloatBits.float_ofBits_toBits`); the axiom check, the audit and their
  self-tests (`scripts/check.sh`).
- **Milestone 1, `c`:** not started. Unblocked on the frontend side:
  with `core` on v4.38.0-rc1, `lean-c-frontend`'s `include_c` (rc1 only)
  is usable. It still waits on kim-em/lean-verified-c-compiler#236 and
  #261 for `CImplements`; see *Waiting on*.
- **Milestone 2, `core`:** `Encodes` over an abstract byte reader;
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
- **Milestone 3, `core`:** the count primitives (`incRefN`, `decRef`),
  agreeing with Lean's own RC model and with the runtime (contract
  fixtures); `RCSound`, `RCBalanced` and `FrameOK`; the runtime contracts
  over an `AllocView` (allocation, panics, heartbeat, `lean_alloc_ctor`,
  `lean_inc`, count updates), with frame lemmas, preservation of the
  view's consistency, constructor results (`AllocView.WF.ctorResult`) and
  non-vacuity (`some_nat_result`); `deriving LeanRepr` (separate branch
  `m3-derive`); the relaxed-atomic RC proposal draft
  (`docs/upstream/relaxed-rc.md`). Not yet: the RC discipline's lemmas for
  results (`RCBalanced` with `produced`), and heap monotonicity of the
  object representations.
- **Milestone 4, `core`:** the drop and deletion contract (`DropBy`,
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
  for each new contract, with mutation self-tests. Not yet: `c`'s
  `xorInto` (waits on the `c` package).
- **Milestone 5, `core`:** big numbers as v4.38.0-rc1 builds them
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
  closure argument computes the function), completed tasks and forced
  thunks (`ThunkGet`, `TaskGet`), with `DropPre` excluding task
  deletion; the interference argument's statement (`Rely`, `Interleaved`,
  the interference-tolerant frame `Interleaved.boxed`, per-call
  accounting `CallBalanced`, `CallRun`). Fixtures: 112 values (211 objects), a task completed by the task manager among them,
  big numbers built by the runtime, by Lean code and by compaction;
  contract fixtures for the big-number entry points and for
  `lean_apply_n`. Not yet: the concurrent global invariant (signed
  ledger of transfers in flight, deletion in progress) and any
  concurrent theorem about a call (see *Waiting on*); thunk forcing and
  task waiting; external objects; closures capturing heap objects as
  function values (`IsFun` covers scalar captures only: a capture
  invariant through the release is still to state); contracts for the
  other big-number entry points (`lean_int_big_neg`, `succ`, bit
  operations, shifts, `pow`, `gcd`, conversions to and from strings).

## Available

- `core` (`leanffi_core`) builds alone, with no dependencies.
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
  on kim-em/lean-verified-c-compiler#236). The interference statement in
  `LeanFFICore/Interference.lean` depends on neither; the theorems
  about calls made from several threads wait on both.

- **`c` package, every milestone:** the C-level part of
  `lean-verified-c-compiler` milestone 14 (`CImplements`, `CallInTotal`,
  minimal `c_exec`), proposed in kim-em/lean-verified-c-compiler#236 and
  asked to be published before `toImage` in
  kim-em/lean-verified-c-compiler#261. Both are open.
- **`c` package:** `lean-c-frontend` milestone 16 core landed in
  kim-em/lean-c-frontend#225 (`include_c "f.c" using "M.json"` in the
  library `LeanCFrontendEmbed`, pinned hashed header environments, the
  frozen AST, typedef names; the package and namespace are now
  `LeanCFrontend`). It is no longer a blocker; the `c` package adopts it
  once the compiler's C-level part above lands. Declaration provenance
  (kim-em/lean-c-frontend#194) is next upstream.
- **`core`, merge:** kim-em/lean-ffi-proofs#10 (`EncodesView`, for
  asm_extern) changes `docs/TRUST.md` and waits for the human.

## Coordination

- kim-em/asm_extern#124: what asm_extern is expected to do with `core`,
  and when.
