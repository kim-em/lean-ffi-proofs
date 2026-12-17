# lean-ffi-proofs

A Lean 4 library for proving that foreign functions written against Lean's runtime compute their
Lean definitions and follow Lean's reference-counting discipline. It covers C code that uses
`lean.h`, compiled by `lean-cc`, and x86-64 assembly proved with `asm_extern`.

It has two Lake packages, in the directories `core/` and `c/`:
- `leanffi_core` (in `core/`) has no C dependency. It holds the heap model, object layouts, `LeanRepr`, the RC
  discipline and the runtime contracts.
- `leanffi_c` (in `c/`) holds the C-side proofs: `LeanEnv`, the `lean.h` specification library, `rc_balance` and
  `LeanCImplements`.

**Status: planning.** There is no code yet. See [PLAN.md](PLAN.md).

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
