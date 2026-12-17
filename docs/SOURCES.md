# Sources

The sources this repository is written from (PLAN.md, *Ground rules*).
Nothing else is used. In particular, nothing in the exclusion of
`lean-verified-c-compiler`'s ground rules is used.

- The pinned toolchain `leanprover/lean4:v4.37.0`:
  - `include/lean/lean.h`, `config.h` and `mimalloc.h`;
  - Lean's own sources at that tag: the compiler's layout and signature
    code (`ToImpureType`, `EmitC`, `InferBorrow`), the runtime
    (`src/runtime`), and its RC model (`tests/verif/Verif/runtime/RC.lean`);
  - the core library, for the definitions of `Float.ofBits`, `String`,
    `ByteArray` and the other types represented here.
- The companion repositories and their documentation:
  - `kim-em/lean-c-frontend`;
  - `kim-em/lean-verified-c-compiler`;
  - `kim-em/asm_extern`, in particular `AsmExtern/ABI/Object.lean`, whose
    footprint predicates `core`'s footprint lemmas are stated for;
  - `kim-em/verified_extern`, for its guarantee levels (decision 6d,
    kim-em/verified_extern#8).
- ISO C: N1570, and the C17 final draft.
- The System V AMD64 psABI, for bit-field allocation and the calling
  convention, and the ELF gABI.
