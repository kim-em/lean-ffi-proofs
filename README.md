# lean-ffi-proofs

A Lean 4 library for proving that foreign functions written against Lean's runtime compute their
Lean definitions and follow Lean's reference-counting discipline. It covers C code that uses
`lean.h`, and x86-64 assembly proved with `asm_extern`. The C proof is in
`lean-verified-c-compiler`'s C semantics. At `verified_extern`'s default `clang` level it stops
there, and clang and the frontend's C printer are trusted; at the `lvcc` level `lean-cc`'s
correctness theorem carries it to the bytes of an image that passed the image check, except for
an entry the image accepts only with safety evidence, which has no functional guarantee there
(`verified_extern`'s safety-only marking, at both levels; nor, without separate evidence, any
totality or `reuses` claim). For a fully certified entry, the guarantee is about normal return:
a returned result is correct, and the spec's permitted ends (a traced out-of-memory end) are the
other outcomes it allows; for concurrent calls, another thread may also end the process, and
termination is promised only under fair scheduling and runtime progress (PLAN.md, *The trust
story*). At the `lvcc` level `toImage` also allows a witnessed stack-exhaustion fault,
which a stack-bound certificate with the entry headroom premise rules out (PLAN.md); at the
`clang` level, applying the result to a running image needs enough native stack at each call
(the entry headroom premise), with no certificate.

It has two Lake packages, in the directories `core/` and `c/`:
- `leanffi_core` (in `core/`) has no C dependency. It holds the heap model, object layouts, `LeanRepr`, the RC
  discipline and the runtime contracts.
- `leanffi_c` (in `c/`) holds the C-side proofs: `LeanEnv`, the `lean.h` specification library, `rc_balance` and
  `LeanCImplements`.

**Status: milestone 1 in progress.** `core` builds alone. See [PLAN.md](PLAN.md) and
[STATUS.md](STATUS.md).

To build and check everything CI checks: `scripts/check.sh`. It builds `core`
and its tests, checks every declaration's axioms, and audits the sources.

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
