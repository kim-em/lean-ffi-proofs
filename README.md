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

**Status.** `core` covers milestones 2 and 3:
- the heap encoding;
- `LeanRepr` for the common types, with `deriving LeanRepr`;
- the RC primitives and discipline;
- allocation and count-update contracts, checked against the runtime;
- the footprint-only view that `asm_extern` uses.

Milestones 4 and 5 (`core` parts) are in review. `c` waits on
`lean-verified-c-compiler`'s C-level milestone 14. See [PLAN.md](PLAN.md)
and [STATUS.md](STATUS.md).

## Checking

`scripts/check.sh` runs everything CI runs:
- builds `core` and its tests;
- checks every declaration's axioms (`#check_axioms_under`; only the
  three standard axioms, no `opaque`, `@[extern]` or `@[implemented_by]`
  under the package prefixes);
- runs the fixtures and their self-tests;
- audits the sources for forbidden constructs.

### The runtime fixtures

`scripts/fixtures.sh` runs only the fixtures, which check the trusted
definitions against the real runtime of the pinned toolchain
(`core/lean-toolchain`).

**Encoding fixtures.**
- `core/fixtures/Values.lean` is compiled with `lean -c`.
- `core/fixtures/dump.c` dumps the salient bytes of values built by the
  runtime, by Lean's compiled code, as static closed terms and from
  compacted regions.
- `fixturecheck` decides that each dump is an `Encodes` heap whose
  objects represent the expected value and not a corrupted one.

**Contract fixtures.**
- `core/fixtures/contracts.c` calls the runtime's allocation and count
  functions near every threshold.
- `contractcheck` checks each observed effect against its contract in
  `core/LeanFFICore/Runtime.lean`.

**Self-tests.** Both checkers must reject a set of mutated dumps. A
failure prints the fixture, the object and the field that disagree.

The host C compiler (`$CC`, default `cc`) compiles the C. The script
explains why it uses that compiler and not the toolchain's.

## Using `core` from `asm_extern`

`asm_extern` states its object facts over a snapshot of memory in which
an object's header (so `m_rc`), its `m_capacity` and a string's
terminating NUL are not readable, since other threads may change the
counts. `core/LeanFFICore/View.lean` provides that view:

- `EncodesView H roots view` says that some full encoding of `H` agrees
  with `view` on the footprint of every object reachable from `roots`
  through constructor fields and array elements. The footprint is:
  - a scalar array's `m_size` and data;
  - a string's `m_size`, `m_length` and bytes;
  - an array's `m_size` and element words;
  - a constructor's fields and scalar area.
- A fact about an argument `p` reads
  `∃ H, EncodesView H (· = p) mem ∧ IsByteArray H p x`.
  `IsByteArray.footprintView hV .self h` then gives `m_size` and the
  bytes over `mem` (likewise for `IsFloatArray`, `IsString`, `IsArray`
  and boxes).
- `EncodesView.mono` extends the view, for framing; `IsX.unique` gives
  uniqueness of the represented value. To build test heaps, use
  `IsX.ofView` for one object, or the decidable `EncodesViewList` for a
  whole heap.

`asm_extern` depends on `leanffi_core` alone, with no C dependency.

## Stating and proving `LeanCImplements`

This lives in the `c` package, which has not started yet: it needs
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
