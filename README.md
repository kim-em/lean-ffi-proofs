# lean-ffi-proofs

A Lean 4 library for proving that foreign functions written against Lean's runtime compute their
Lean definitions and follow Lean's reference-counting discipline. It covers C code that uses
`lean.h`, and x86-64 assembly proved with `asm_extern`. The C proof is in
`lean-verified-c-compiler`'s C semantics. At `verified_extern`'s default `clang` level it stops
there, and clang and the frontend's C printer are trusted; at the `lvcc` level `lean-cc`'s
correctness theorem carries it to the bytes of an image that passed the image check.

It has two Lake packages, in the directories `core/` and `c/`:
- `leanffi_core` (in `core/`) has no C dependency. It holds the heap model, object layouts, `LeanRepr`, the RC
  discipline and the runtime contracts.
- `leanffi_c` (in `c/`) holds the C-side proofs: `LeanEnv`, the `lean.h` specification library, `rc_balance` and
  `LeanCImplements`.

**Status.** No milestone is complete yet; [STATUS.md](STATUS.md) has
the details.
- `core` work in progress across milestones 1–3:
  - the heap encoding;
  - `LeanRepr` for the common types, with `deriving LeanRepr`;
  - the RC primitives and discipline;
  - allocation and count-update contracts, spot-checked against the
    runtime;
  - the footprint-only view that `asm_extern` uses.
- The `core` parts of milestones 4 and 5 are in review.
- `c` has its milestone 1 parts that need only `lean-c-frontend`: the
  header lock, and SipHash-1-3 and FNV-1a in C, frozen with `include_c`.
  `LeanEnv` and `LeanCImplements` wait on `lean-verified-c-compiler`'s
  C-level milestone 14.

See also [PLAN.md](PLAN.md).

## Checking

`scripts/check.sh` runs everything CI runs:
- builds `core` and its tests;
- runs the axiom check (`#check_axioms_under`);
- runs the fixtures and their self-tests;
- for `c` (`scripts/check-c.sh`): replays the header lock, builds the
  library and its tests, runs the axiom check and the fixtures' C;
- audits the sources for forbidden constructs.

**The axiom check** selects declarations by their defining module's
prefix, `LeanFFICore`, `LeanFFICoreTests`, `LeanFFIC` and
`LeanFFICTests`.
- A selected declaration may use only the three standard axioms,
  transitively.
- It must not itself be an axiom, `opaque`, `@[extern]` or
  `@[implemented_by]`. The exception is the `@[implemented_by]` that
  Lean generates for a `ctorIdx`.
- Modules outside those prefixes are not selected: the
  `deriving LeanRepr` handler and the checker entry points. The source
  audit scans them instead.

### The runtime fixtures

`scripts/fixtures.sh` runs only the fixtures, against the real runtime
of the pinned toolchain (`core/lean-toolchain`).

**Encoding fixtures.**
- `core/fixtures/Values.lean` is compiled with `lean -c`.
- `core/fixtures/dump.c` dumps the salient bytes of values built by the
  runtime, by Lean's compiled code, as static closed terms and from
  compacted regions.
- `fixturecheck` decides that each dump is an `Encodes` heap. At each
  fixture's root it checks that the heap represents the expected value
  and not a chosen wrong one. Closures and thunks, which have no
  `LeanRepr`, are checked by kind and object slots.

**Contract fixtures.** These are spot checks, not a validation of the
full contracts.
- `core/fixtures/contracts.c` calls the runtime's allocation and count
  functions on selected cases around the count thresholds and on both
  allocator paths.
- `contractcheck` compares the observed counts with the functions in
  `core/LeanFFICore/RC.lean`, and the observed allocation fields with
  the helpers of `core/LeanFFICore/Runtime.lean`. It does not establish
  the contracts' freshness or frame conditions.

**Self-tests.** Both checkers must reject a set of mutated dumps, and
the script names any mutation that was wrongly accepted.

The host C compiler (`$CC`, default `cc`) compiles the C. The script
explains why it uses that compiler and not the toolchain's.

## Using `core` from `asm_extern`

`asm_extern` states its object facts over a snapshot of memory. Since
other threads may change reference counts, those facts must not depend
on `m_rc`. `core/LeanFFICore/View.lean` gives a view of the heap
restricted to each object's footprint:
- a scalar array's `m_size` and data;
- a string's `m_size`, `m_length` and bytes;
- an array's `m_size` and element words;
- a constructor's fields and scalar area, so a box's footprint is its
  payload.

**The view.** `EncodesView H roots view` says that some full encoding of
`H` agrees with `view` on the footprint of every object reachable from
`roots` through constructor fields and array elements. It constrains no
other byte. The snapshot reader, or `maskView`, is what makes headers,
`m_capacity` and a string's NUL unreadable.

**Facts about an argument.** A fact about an argument `p` reads
`∃ H, EncodesView H (· = p) mem ∧ IsByteArray H p x`.
- `IsByteArray.footprintView hV .self h` gives `m_size` and the bytes
  over `mem`, and likewise for `IsFloatArray`, `IsString` and `IsArray`.
- `BoxedBytes.footprintView` gives a box's payload bytes.

**Framing and uniqueness.**
- `EncodesView.mono` extends the view, for framing.
- `IsX.unique` says the footprint determines the value. `IsArray.unique`
  needs `LeanRepr.ViewUnique` for its element type, which holds for the
  scalar, `ByteArray`, `FloatArray`, `String` and `Array` instances, but
  not for, say, `Sum UInt8 UInt8`, whose tag is in the header.

**Building test heaps.**
- One object: `IsByteArray.ofView`, `IsFloatArray.ofView` or
  `IsString.ofView`.
- An array with its element boxes: `IsArray.ofView_uint64` or
  `IsArray.ofView_float`.
- A whole finite heap: `EncodesViewList.toView`, or `.toViewAll`, from
  the decidable `EncodesViewList` and a no-duplicate-address proof.

`asm_extern` depends on `leanffi_core` alone, with no C dependency.

## Stating and proving `LeanCImplements`

This lives in the `c` package, whose proofs have not started yet: they need
`lean-verified-c-compiler`'s `CImplements` and `CallInTotal`. The
intended shape is in PLAN.md (*Goal*, and *The packages*, `c`).
- An extern's C file is embedded with `include_c`.
- Its specification is a `LeanRepr`-typed relation between the Lean
  function and the C function's behaviour under `LeanEnv`.
- The proof discharges the C-level obligations with the `lean.h`
  specification library and `rc_balance`.

This section will be filled in with a worked example when the package
lands.

Sibling repositories:
- [lean-c-frontend](https://github.com/kim-em/lean-c-frontend): C preprocessing, parsing and
  elaboration, and `include_c`.
- [lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler): `lean-cc`, a
  verified C compiler, and its C function specifications.
- [verified_extern](https://github.com/kim-em/verified_extern): the `@[verified_extern]`
  attribute, which binds a proof here to a Lean declaration.
- [asm_extern](https://github.com/kim-em/asm_extern): verified assembly behind `@[extern]`,
  which uses `core`.

Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
