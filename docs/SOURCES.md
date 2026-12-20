# Sources

The sources this repository is written from (PLAN.md, *Ground rules*).
Nothing else is used. In particular, nothing in the exclusion of
`lean-verified-c-compiler`'s ground rules is used.

- The pinned toolchain `leanprover/lean4:v4.38.0-rc1`:
  - `include/lean/lean.h`, `config.h` and `mimalloc.h`;
  - Lean's own sources at that tag: the compiler's layout and signature
    code (`ToImpureType`, `EmitC`, `InferBorrow`), the runtime
    (`src/runtime`), its RC model (`tests/verif/Verif/runtime/RC.lean`)
    and its big-number representation premise
    (`tests/verif/Verif/Init/Data/Nat/BigRuntime.lean`, `NumRepr.Lawful`);
  - the core library, for the definitions of `Float.ofBits`, `String`,
    `ByteArray` and the other types represented here, and the big-number
    primitives (`Init/Data/Nat/BigRuntime.lean`, `Init/Data/Nat/Big/`)
    with their compiled IR;
  - v4.37.0's `lean.h` and runtime, only to diff against when re-deriving
    the transcriptions.
- The companion repositories and their documentation:
  - `kim-em/lean-c-ffi-proofs`, which uses this package;
  - `kim-em/lean-c-frontend`;
  - `kim-em/lean-verified-c-compiler`;
  - `kim-em/asm_extern`, in particular `AsmExtern/ABI/Object.lean`, whose
    footprint predicates this package's footprint lemmas are stated for;
  - `kim-em/verified_extern`, for its guarantee levels (decision 6d,
    kim-em/verified_extern#8).
- For the C side, which moved to kim-em/lean-c-ffi-proofs with the `c`
  package (kept here as its provenance until that repository records
  them):
  - the fixtures' algorithms: SipHash (Aumasson and Bernstein,
    *SipHash: a fast short-input PRF*, 2012, and its reference test
    vectors), with SipHash-1-3's values on a `u64` under the zero key as
    asm_extern's SipHash example records them (Rust's
    `std::hash::DefaultHasher`); and FNV-1a (Fowler, Noll and Vo, the FNV
    specification, with its published 64-bit test values);
  - the host's C library headers that `lean.h` reaches (glibc 2.34, as
    Amazon Linux 2023 ships it), only as inputs of the header lock,
    hashed in its records.
- ISO C: N1570, and the C17 final draft.
- The System V AMD64 psABI, for bit-field allocation and the calling
  convention. (The ELF gABI, for the image-level work, moved to
  kim-em/lean-c-ffi-proofs.)
