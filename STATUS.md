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
- **Milestone 1, `c`:** the parts that need only `lean-c-frontend`. The
  package `c/` (`leanffi_c`, library `LeanFFIC`), requiring `core` by its
  path in this repository and `lean-c-frontend` by commit (see *Open
  items*, *Deviations*). The header lock: one manifest, `c/csrc/lean.json` (GNU C17,
  `-DNDEBUG`, x86_64-linux, rejecting the profile class `bit-field-type`
  as `verified_extern`'s manifests do; the frontend's minimal `<math.h>`,
  `"minimalMath":true`, lean-c-frontend #299, PLAN.md's *Header profile*;
  roots: the toolchain's `include`, the
  frontend's own headers, the toolchain's Clang headers, and the host's
  C library headers as the machine root `usr`), with the expected
  records of its three primary files checked in (`c/csrc/lean.records/`),
  replayed by `lean-cfront-embed check` in the library's
  `extraDepTargets`, as the frontend documents, and by
  `scripts/check-c.sh`, with a self-test (in an isolated copy of the workspace,
  with the records unchanged, one changed byte of a C library header is
  reported by `check` and fails the incremental build of the
  already-built library, with the artifact cache off). `LeanFFIC` is the
  package's default target. The scalar fixtures:
  SipHash-1-3 and FNV-1a on a `UInt64` word, in C against `lean.h`
  (`c/csrc/src/siphash13.c`, `fnv1a.c`), frozen by `include_c`
  (`LeanFFIC.Fixtures.SipHash.unit`, `Fnv1a.unit`), with their Lean
  definitions (`siphash13`, `fnv1aWord`) checked on published vectors;
  theorems, decided by kernel reduction of the frozen literals (`decide
  +kernel`, lean-c-frontend #255; no `native_decide`), that each frozen
  AST defines exactly its symbol with external
  linkage (no other function or object, tentative definitions included),
  with its `uint64_t` prototype and a body, declares `lean.h`'s runtime
  prototypes with independently stated types and no definition, and
  defines its read accessors, with no diagnostic, all three units
  reading the same `lean.h`, and that `lean.h`'s unit has the minimal
  `<math.h>`'s six helpers (`isnan` and `signbit` for `float`, `double`
  and `long double`, names the default wrapper also uses; that their
  bodies are the minimal ones is the records' hash of `frontend/math.h`)
  and none of the default wrapper's other helpers, no pragma in a
  function body's outermost block and no `STDC` pragma outside the
  bodies (each well under 2 s in the kernel); that
  each of the three frozen ASTs is well typed (`Check.WellTyped` on
  `x86_64-linux`, `LeanFFICTests.WellTyped`: the evidence PLAN.md's
  `FrozenUnits` is to carry), by the frontend's checker in
  the kernel in parts (`Check.wellTyped_of_parts`, lean-c-frontend #270):
  per unit, the program's facts, its object and 47, 47 and 48 chunks of
  32 functions (1503, 1504 and 1505 functions), each a `decide +kernel`
  (alone, each at most 4.6 s of user CPU time and 1.42 GiB peak, 0.76 GiB
  of it the imports; 108 to 116 s of user CPU time per unit), in six
  modules that Lake builds in parallel (the 21 modules in 29 s of wall
  time, none above 1.45 GiB); the C itself, compiled by the host `cc` against the
  toolchain's `lean.h` and run on 2090 inputs, which `scalarcheck`
  regenerates in Lean, agrees with the Lean definitions
  (`scripts/c-fixtures.sh`, with self-tests). The axiom check
  covers `LeanFFIC` and `LeanFFICTests`; the audit covers `c/`.
  Waiting on kim-em/lean-verified-c-compiler#236 and #261 (the C-level
  part of compiler milestone 14: `CImplements`, `CallInTotal`, `c_exec`)
  for the rest of the milestone: `LeanEnv`, `LeanCImplements`,
  `LeanFnSpec.of` with its coverage proofs, `LeanCImplements.link` and
  `.transport`, and the exit (`LeanCImplementsAll` for the two
  fixtures, `StartupOK` and `StartupEstablishes`); see *Waiting on*.
- **Milestone 2, `c`, the `lean.h` smoke test, its first half:**
  `#include <lean/lean.h>` with `-DNDEBUG` (`c/csrc/src/lean_h.c`)
  elaborates through `include_c` in the pinned environment with no
  diagnostic (`LeanFFIC.leanH`), and its frozen AST holds the runtime
  prototypes and read accessors above. Its second half, that the layout
  lemmas still hold, comes with those lemmas (milestone 2). Its record
  uses the minimal `math.h` wrapper that milestone 2's profile pins
  (lean-c-frontend #299, closing kim-em/lean-c-frontend#296): `lean.h`'s
  float min and max call its pragma-free `isnan` helper. Its frozen AST
  has 27 fewer functions than under the default wrapper (1503, the
  default wrapper's `fpclassify`, `isinf`, `isfinite`, `isunordered` and
  comparison helpers gone) and, printed by the frontend's C printer
  (`Emit.emitC`, a one-off check, not in `scripts/check.sh`), no
  `FENV_ACCESS` or `FENV_ROUND` pragma and no infinity constant
  (`__builtin_inf`), which the default wrapper's helpers had;
  `Frozen.lean`'s theorems check the cheap part of that in the kernel.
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
- `c` (`leanffi_c`): the header lock, the scalar fixtures frozen by
  `include_c` with their Lean definitions, and the `lean.h` smoke
  test's elaboration (`scripts/check-c.sh`).
- `scripts/check.sh` runs locally everything CI runs.
- `scripts/fixtures.sh`: runtime objects checked against `Encodes` and
  `LeanRepr` (needs a host C compiler).

## Open items

- `RCSoundMT`, the domain of a drop, assumes no reference is in flight
  between threads (PLAN.md's open item on the ledger's transfer
  entries).
- **Deviations PLAN.md states (decision 13, PR #22):**
  - **The frontend pin.** `c` takes lean-c-frontend 85c8b06 (package
    `LeanCFrontend`; lean-c-frontend #299, the minimal `<math.h>`, the
    commit `verified_extern` is to take too, which includes #291, the
    header cache's aliases, #284, the predefined-macro set each
    record hashes, #272, `inline_c`, #271, the header cache's bundled
    headers only, the frontend's headers on disk and the manifest
    locator, and #270, the
    kernel-friendly `WellTyped` checker and its compositional entry,
    with #255, kernel reduction of frozen ASTs, and #254, roots files),
    with the same `hardwarefloat` revision as the compiler (030807f). The
    compiler's main pins f8a2f9da (lean-verified-c-compiler #526, lean-c-frontend
    #281), 11 commits earlier, which has the toolchain's Clang headers
    (lean-c-frontend #213) that `lean.h`'s `<stdatomic.h>` uses; its
    earlier pin, 521a0a90, 37 commits earlier, did not. PLAN.md allows
    the difference until `c` requires the compiler; the pins are made
    equal before it does.
  - **`core` by path.** `c` requires `leanffi_core` from `../core`,
    relative to `c/`: PLAN.md's one local-path exception.
  - **The dialect.** GNU C17, PLAN.md's header profile: the frontend's
    ISO modes act as `-pedantic-errors` and reject `lean.h`'s
    `LEAN_CASSERT(...);` at lean.h:155 (an extra `;`,
    `parse.empty-declaration`). `verified_extern`'s C backend (its
    branch `c-backend`, verified_extern #18) compiles with `-std=gnu17`
    too (`pinnedFlags`, `c/lakefile.lean`:178).
- **The header lock's C library headers.** The records hash the host's
  glibc headers that `lean.h` reaches (34 files, through `<stdint.h>`,
  `<limits.h>`, `<math.h>` and `mimalloc.h`'s `<assert.h>`), recorded on
  Amazon Linux 2023 with `glibc-devel` 2.34-231.amzn2023.0.8, whose
  `linux/limits.h` is also that of its `kernel-headers`. CI's `c` job
  runs in that image, pinned by digest, with that `glibc-devel`; this
  stands in for the hashed header tree that compiler milestone 14 is to
  pin (PLAN.md, *Header profile*). On another host, `include_c` reports
  the first header that differs. The local binding of the root `usr`
  (`c/csrc/lean.local.json`) is not checked in; `scripts/check-c.sh`
  writes it. A workspace that has `leanffi_c` in its `.lake/packages`
  binds it from its root directory, with a roots file
  `cfrontend-roots.local.json` (lean-c-frontend #252, from #254); a
  checkout of `leanffi_c` outside the workspace (required by a path) is
  bound in that checkout, by `c/csrc/lean.local.json` or a roots file.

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
  kim-em/lean-verified-c-compiler#261. Both are open. In milestone 1,
  `LeanEnv`, `LeanCImplements`, `LeanFnSpec.of` and its coverage proofs,
  `LeanCImplements.link` and `.transport`, and the exit's proofs for the
  two fixtures wait on them; so does `c`'s requirement of the compiler,
  which also needs the frontend pins reconciled (*Open items*).
- **`c` package, binding through `verified_extern`:** its C backend
  (branch `c-backend`, 7d1c93f), at both levels (`checkUnit` and
  `writeFrontendHeaders` come before the `clang` and `lvcc` paths
  split), cannot yet bind units of a manifest with `"minimalMath":true`,
  as `c`'s are. Its frontend pin, e6b879d, refuses the member as
  unknown. It writes the frontend's default headers
  (`lean-cfront-embed headers` without `--minimal-math`) and refuses a
  unit whose record read `frontend/math.h` with another hash. And its
  macro check (`checkMacros`, on `frontendMacroArgs`) would also have to
  carry the option, for `__LEAN_C_FRONTEND_MINIMAL_MATH__`. It has agreed
  to pin 85c8b06; the other two are its changes to make (docs/TRUST.md,
  the header lock's row).
- **`c` package:** `lean-c-frontend` milestone 16 (kim-em/lean-c-frontend#225:
  `include_c`, pinned environments, the frozen AST, typedef names; and
  declaration provenance, kim-em/lean-c-frontend#194) is published and
  used by `c` (milestone 1's header lock and fixtures). It is no longer a
  blocker.
- **`core`, merge:** kim-em/lean-ffi-proofs#10 (`EncodesView`, for
  asm_extern) changes `docs/TRUST.md` and waits for the human.

## Coordination

- kim-em/asm_extern#124: what asm_extern is expected to do with `core`,
  and when.
