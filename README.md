# lean-object-model

A Lean 4 library of Lean's object model, for proofs about code that works with Lean objects in
memory: the object layouts of `lean.h`, the heap model, the representation of Lean values
(`LeanRepr`, with `deriving LeanRepr`), the reference-counting discipline, and the contracts of the
runtime functions over the heap model. `asm_extern` uses it for x86-64 assembly, and
[lean-c-ffi-proofs](https://github.com/kim-em/lean-c-ffi-proofs) for C written against `lean.h`.

It is one Lake package, `lean_object_model`, at the repository root, with no dependencies beyond
Lean core and `Std`:
- `LeanObjectModel`, the library (namespace `LeanObjectModel`);
- `LeanObjectModelDerive`, the `deriving LeanRepr` handler (`derive/`);
- `LeanObjectModelTests`, the tests (`tests/`);
- `LeanObjectModelVerif` (this repository's `verif/`), copies of lean4's proofs about its
  big-number operations, taken from lean4's `tests/verif/Verif/Init/Data/Nat/Big/` at the
  toolchain's commit (Apache-2.0, see NOTICE), which the library may import. They are unchanged but for their imports' module prefix and one
  proof that used `bv_decide` (`scripts/check_copies.py` checks this), and are built with
  `autoImplicit` on as upstream builds them; no other module is. Not trusted (docs/TRUST.md).

**The split.** This repository was kim-em/lean-ffi-proofs. Its `core` package is now this
repository. The `c` package (`LeanEnv`, the `lean.h` specification library and `LeanCImplements`)
moved to [lean-c-ffi-proofs](https://github.com/kim-em/lean-c-ffi-proofs)
([PLAN.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/PLAN.md),
[STATUS.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/STATUS.md),
[TRUST.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/TRUST.md)), which depends on this
repository. The names changed with the split: the package `leanffi_core` is now `lean_object_model`,
the library `LeanFFICore` is now `LeanObjectModel`, and the namespace `LeanFFI` is now
`LeanObjectModel`. `scripts/rename-from-leanffi.sed` renames downstream code (GNU sed:
`LC_ALL=C.UTF-8 sed -i -E -f scripts/rename-from-leanffi.sed -- FILE...`; macOS's BSD sed:
`LC_ALL=en_US.UTF-8 sed -i '' -E -f ...`; in an installed UTF-8 locale), on every text file that
mentions the old names, the `lake-manifest.json` files included, untracked ones too. Its header says
what to change by hand: re-pin the Lake `require` to a revision with the split, drop `core/` from
paths into the dependency (the package is now at the repository root; the script renames names, not
paths), then, once the script has renamed the manifests, run `lake update lean_object_model` in each
workspace that uses the dependency, in dependency order: the root first, then each nested workspace
after every workspace it inherits from. Skip workspaces that do not use it; one that inherits it but
whose manifest has no entry for it yet, or has no manifest, takes a plain `lake update` instead.
Keep the script out of its own file list (the header's command excludes it). It is for code whose
`LeanFFI` names are all this package's, such as asm_extern's: lean-c-ffi-proofs keeps its own
definitions in the namespace `LeanFFI` (`LeanFFI.LeanCImplements`, `LeanFFI.LeanFnSpec`,
`LeanFFI.LeanEnv`), which code that also uses them must keep.

**Status.** This package's parts of milestones 1–4 are complete. Milestone 5 is in progress.
Some of their remaining items are in open PRs, some have no PR yet, and the concurrent ones wait
on compiler work (`lean-verified-c-compiler` milestone 10). No Lean release is waited on: `lean.h`'s
plain reference-count accesses are a trusted premise instead (`docs/TRUST.md`), chosen over changing `lean.h`. [STATUS.md](STATUS.md) has the per-milestone evidence and
the gaps.

See also [PLAN.md](PLAN.md).

## Using this package

Require it by git, pinned to a commit of `main`, with the toolchain of its `lean-toolchain`:

```lean
require lean_object_model from git
  "https://github.com/kim-em/lean-object-model" @ "<commit>"
```

Then `import LeanObjectModel` (everything, namespace `LeanObjectModel`). To write `deriving
LeanRepr`, also `import LeanObjectModelDerive` in a file without a `module` header. In a `module`,
use `public import LeanObjectModel` and `meta import LeanObjectModelDerive`, as in
`tests/LeanObjectModelTests/DeriveModule.lean`. Write `open LeanObjectModel` first, or
`deriving LeanObjectModel.LeanRepr`. The handler's module documentation
(`derive/LeanObjectModelDerive.lean`) says what each generated lemma's statement needs imported.
The main entry points:
- **Representation.** `LeanRepr α` (`LeanObjectModel/Repr.lean`) says when an ABI value
  (`AbiVal`) or a field word represents a value of `α` in a heap (`LeanHeap`). Instances exist for
  the scalars, `ByteArray`, `FloatArray`, `String`, `Array α`, `Nat`, `Int` (big numbers
  included), `Option`, `Prod`, `Sum`, `Except` and `List` (`Repr/Objects.lean`).
- **`IO` results.** `BaseIOResult`, `EIOResult`, `IOResultOk` and `IOResultError`
  (`Repr/IO.lean`) give a `BaseIO`, `EIO` or `IO` entry point's C result, which has no world.
  `IO.Error` has a derived `LeanRepr`, with its generated lemmas (`IO.Error.leanField_*`,
  `leanInv_*` and so on). `Repr/IOError.lean` also reads an `EIO` result through a view:
  `ValueAt.estOut_*` and `EIOResult.error_reads`, whose field is `ValueAt` the thrown
  value (for an `IO α` result, the `IO.Error`).
- **Bytes.** `Encodes` (`Encodes.lean`) relates a heap to the bytes a reader sees.
  `Footprint.lean` has the footprint lemmas over a full encoding, and `View.lean` has them over
  a view of the reachable footprints (`EncodesView`, below).
- **The value-level assertion.** `p ⇝[A; mem] x` (`ValueAt`, `PointsTo.lean`, at the address
  profile `A`), with read,
  uniqueness and converse lemmas. `asm_extern` states its object facts with it, and
  lean-c-ffi-proofs is to.
- **`deriving LeanRepr`** for user structures and inductives. Some types are rejected with an
  error, among them indexed families, mutual and nested inductives, and single-field wrappers over
  a bare parameter or a definition; the handler's module documentation lists them. It generates
  the representation
  and, for a type `T` with a constructor stored as an object, lemmas usually named:
  - `T.leanField_*`, with `_of_word` and `_of_bytes`: object and scalar field reads;
  - `T.leanTag_*` and `T.leanAddr_*`: the tag byte and the address;
  - `T.leanMk_*`: construction;
  - `T.leanInv_*`: inversion, for a type with two or more constructors (any number);
  - `T.leanSet_*`: in-place update of a structure's object field (any number of fields). It
    needs `RCSound`, `Uniq` and `Ref` (the caller holds the only reference), and a new word
    other than the object's own address. It is generated under the same conditions as `LeanRepr.Local`
    (below), for a structure without a recursive field, and not for a field another field's
    type depends on.

  It also generates `LeanRepr.Local` when each non-recursive object field's type has a
  `LeanRepr.Local` instance and each scalar field's `repr` reads no heap at the values its
  bytes give (a scalar type's own `Local` instance does not matter). In a module, a lemma
  whose statement names what is not imported publicly is not generated. The handler's module
  documentation lists these cases. Any other lemma that does not elaborate is an error naming
  the type and the lemma, except in the few cases listed there (a constructor with an
  instance or class-typed field, a type with an instance parameter, a private instance
  shadowing a field's public one).
  `set_option deriving.leanRepr.lemmas.lenient true` drops every such lemma instead.
  On a name clash, the indexed names `T.leanFieldIdx_<cidx>_<i>` and so on are used
  instead (the handler's module documentation). `tests/LeanObjectModelTests/DeriveFields.lean`
  shows each lemma.
- **The RC discipline** (`RC.lean`): `RCSound`, `RCBalanced` (`consumed` and `produced`) and
  `FrameOK`. The ownership predicates `Ref`, `Uniq` and `RightToMutate` are in `Ownership.lean`,
  with the framing theorem `exclusive_frame`, which needs the right to mutate, not only an
  exclusive count. Their forms over the global invariant, for states with other threads'
  transfers in flight, are `Uniq.sole_global` and `exclusive_frame_global`
  (`OwnershipGlobal.lean`). The `rc_balance` tactic is in `FreeFacts.lean`.
- **The runtime contracts** over an `AllocView`: allocation, panics and count updates, drops and
  deletion, frees, the copies and `ensure_exclusive` (`Runtime.lean`, with their facts in
  `RuntimeFacts.lean`, `ResultFacts.lean`, `FreeFacts.lean` and `CopyFacts.lean`). The
  big-number entry points are in `BigNum.lean`, `lean_apply_n`, forced thunks and completed tasks
  in `Closure.lean` (with applications at every arity, heap arguments included,
  in `ClosureArity.lean` and `FixArgsEntry.lean`), and the interference statement for calls from several threads in
  `Interference.lean`.

[docs/TRUST.md](docs/TRUST.md) lists the definitions a user of these statements trusts.

### What the consumers use

As of asm_extern's main at af9b63b (requiring this package at a0d0ca0) and lean-c-ffi-proofs's
main at 64c9ecf (requiring it at 6c9b322). Neither consumes a runtime contract: nothing of
`Runtime.lean`, `BigNum.lean`, `Closure.lean`, the drops, the copies, `GlobalInv` or the
interference statement. Each uses representations and reads only.

- **lean-c-ffi-proofs** requires the package from `c/` and `bridge/`; only
  `bridge/LffiBridge/Statement.lean` imports it (`LeanObjectModel.Repr`). Its statement layer
  (`LeanFnSpec`, `LeanCImplements`) uses:
  - `LeanRepr`, its `repr` and `Dom`, at the scalar instances of `UInt8`, `UInt16`, `UInt32`,
    `UInt64`, `USize`, `Bool` and `Float`;
  - `AbiVal`, all seven constructors (matched by its `AbiVal.toC`), and the injectivity of
    `u8`, `u16`, `u32` and `u64`, and of `f64` through `cases` (its `repr_injective`);
  - `Own`, the element type of the `LeanFnSpec.own` field (`List Own × Own`), which `LeanFnSpec.of` sets to `.scalar` for
    every argument and the result (`toCSpec`, and so `LeanCImplements`, does not read it);
  - `LeanHeap.empty`, the heap it reads every spec at, justified by `LeanRepr.HeapIndep`.

  It defines `LeanObjectModel.AbiVal.toC` itself, the map to lean-verified-c-compiler's ABI values,
  so this package must not add a declaration of that name. Its later milestones are to build the
  `lean.h` specification library on `ValueAt` and the runtime contracts here. That is planned, not
  yet on its main.
- **asm_extern** requires the package in its `lakefile.lean`; one module imports it
  (`AsmExtern/ABI/Object.lean`, `public import LeanObjectModel`). It uses:
  - the address profile `AddrProfile.x86_64_4level`, `ByteReader`, `ObjAddrOK`, `WordAt`,
    `BytesAt`, `WordsAt`, `leBytes`, `leBytes_length`, `wordBytes`, `wordBytes_length`,
    `box_of_lt`, and the offsets `Layout.offSize`, `Layout.offLength`, `Layout.sarrayDataOff`,
    `Layout.stringDataOff` and `Layout.arrayDataOff`;
  - `LeanRepr`, in its statements of object arguments (through `ValueAt`), and
    `LeanRepr.ViewUnique`, an explicit premise of its uniqueness lemma `Array.At.unique`; its
    documentation of what `ValueAt` unfolds to cites `EncodesView`, `LeanHeap`,
    `IsByteArray`, `IsFloatArray`, `IsString` and `IsArray`, which no statement or proof uses
    directly;
  - `ValueAt` (`p ⇝[A; mem] x`) with `ValueAt.mono` and `ValueAt.unique`, and the reads:
    `byteArray_size`, `byteArray_bytes`, `byteArray_addr`, `byteArray_unique`;
    `string_length`, `string_utf8ByteSize`, `string_toByteArray`, `string_addr`, `string_unique`;
    `floatArray_size`, `floatArray_words`, `floatArray_addr`, `floatArray_unique`; `array_size`,
    `array_words`, `array_addr`; `uint64_payload`, `uint64_addr`, `float_payload`, `float_addr`
    (not their `ValueAt.InScope` forms);
  - the converses `ValueAt.byteArray_ofView`, `string_ofView`, `floatArray_ofView`,
    `arrayUInt64_ofView` and `arrayEmpty_ofView`, for its non-vacuity witnesses;
  - `valueAt_uint8`, `valueAt_uint32`, and `viewUnique_uint8`, `viewUnique_uint32`,
    `viewUnique_uint64`, `viewUnique_float`, `viewUnique_array`.

  Its documentation also cites `Uniq.sole` (`Ownership.lean`) as the reason an exclusive argument
  is not reachable from another thread or the heap, and `Uniq.not_borrowed` (from the compiler
  premise `BorrowKept`) as the reason it is not also passed borrowed; no proof of it uses either
  lemma. The section *Using this
  package from `asm_extern`* below explains these reads.

## Checking

Prerequisites, as on CI (`ubuntu-latest`):
- [elan](https://github.com/leanprover/elan), which installs the toolchain that `lean-toolchain`
  pins;
- Python 3.6 or later (`python3`);
- Bash 4.4 or later (`mapfile -d`), and GNU `mktemp`, `sed`, `grep` and `sort` (`mktemp -p`, `sed '0,/re/'`, NUL-delimited
  lists). macOS's BSD tools do not work;
- a writable `/var/tmp` that allows running the fixture binaries built there;
- for the fixtures, a 64-bit little-endian System V host (x86-64 or AArch64 Linux; the
  scalar calling convention the ABI fixtures check is claimed for x86-64 only, the `AbiVal`
  row in `docs/TRUST.md`), a host C
  compiler with GNU C17 (`$CC`, default `cc`), and a linker that accepts GNU `--wrap` (the
  toolchain's `leanc` passes it). A macOS host does not qualify;
- for `scripts/check.sh`, also Python 3.11 or later (`scripts/no-dependencies.py` reads
  `lakefile.toml` with `tomllib`), and `git` (the source audit lists the files with
  `git ls-files`);
- for `scripts/check.sh`'s runtime source audit, a git checkout of
  [leanprover/lean4](https://github.com/leanprover/lean4) holding the commit
  `scripts/runtime_audit.pins` pins, named by `LOM_LEAN4_SRC` (below).

Run the scripts from a checkout. They find the repository root themselves.

To build only the tests, run `lake build LeanObjectModelTests`. That also builds what the tests
import (the library, the `verif/` copies and the `deriving LeanRepr` handler), but runs none of the
checks below. To build a single test module and its imports, name it instead, for example
`lake build LeanObjectModelTests.GcdProv`.

`scripts/check.sh` runs everything CI runs:
- checks that the package has no dependencies (`scripts/no-dependencies.py`,
  with its self-test);
- checks docs/TRUST.md's coverage of the library's definitions, with its self-test
  (`scripts/trust-coverage.py`);
- checks the copied relations against the legacy ones (docs/TRUST.md, *Copied relations*),
  with its self-test (`scripts/check_copies.py`);
- builds the library, the `deriving LeanRepr` handler and the tests;
- checks that what a trusted definition uses is trusted, from a dump of the built library
  (`tools/TrustDeps.lean`, `scripts/trust-coverage.py --deps`), with the check's self-test and
  the dump's on its probe (`probe/TrustDepsProbe.lean`);
- runs the axiom check (`#check_axioms_under`) and its self-test on the audit probe;
- runs the compiled-chain check of docs/TRUST.md's gcd row (`checks/CheckChain.lean`), with
  its self-test on planted constants (`probe/ChainProbe.lean`);
- runs the agreement check of the RC predicates with Lean's own RC model
  (`rcagree`, `tests/RCAgree.lean`), and its self-test: a mutated count
  or deletion primitive must disagree with the model;
- runs the fixtures and their self-tests;
- runs the closure fixtures and their mutants (`scripts/closures.sh`);
- runs the layout check and its self-test (`scripts/layout-check.sh`, below);
- runs the codegen check behind docs/TRUST.md's `m_rc` premise, and its self-test
  (`scripts/rc-codegen-check.sh`);
- audits the sources for forbidden constructs, with the audit's self-test;
- runs the runtime source audit and its self-test (`scripts/runtime_audit.py`, below).

**The axiom check** selects declarations by their defining module's
prefix, `LeanObjectModel`, `LeanObjectModelTests` and
`LeanObjectModelVerif` (whole name components, so `LeanObjectModelDerive`
is not selected). The copies in `verif/` declare into lean4's namespaces
(`Lean.Runtime.Big`, `ByteArray`) and are selected by their modules all
the same: `check.sh` requires the summary to count their six modules, and
`scripts/verif-axiom-selftest.sh` plants an axiom in one and requires it
reported.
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
of the pinned toolchain (`lean-toolchain`). It builds `fixturecheck` and
`contractcheck` itself.

**Encoding fixtures.**
- `fixtures/Values.lean` is compiled with `lean -c`.
- `fixtures/dump.c` dumps the salient bytes of values built by the
  runtime, by Lean's compiled code, as static closed terms and from
  compacted regions.
- `fixturecheck` decides that each dump is an `Encodes` heap. At each
  fixture's root it checks that the heap represents the expected value
  and not a chosen wrong one. Closures and thunks, which have no
  `LeanRepr`, are checked by kind and object slots.
- The scalar ABI: every builtin scalar type (`UInt8` to `UInt64`,
  `USize`, `Int8` to `Int64`, `ISize`, `Float`, `Float32`, `Bool`,
  `Char`; and `Unit`, which passes as the object `lean_box(0)`) at its
  boundary values, passed unboxed between C and
  Lean's compiled code as an `@[export]` function's result and argument
  and an `@[extern]` function's argument and result. Each C value must
  be the `AbiVal` that `LeanRepr.repr` relates to the Lean value, and to
  no other value of the table. Also every scalar type in one derived
  constructor (`AllScalars`), at its scalar offsets.

**Contract fixtures.** These are spot checks, not a validation of the
full contracts.
- `fixtures/contracts.c` calls the runtime's allocation and count
  functions on selected cases around the count thresholds and on both
  allocator paths.
- `contractcheck` compares the observed counts with the functions in
  `LeanObjectModel/RC.lean`, and the observed allocation fields with
  the helpers of `LeanObjectModel/Runtime.lean`. It does not establish
  the contracts' freshness or frame conditions.

**Self-tests.** Both checkers must reject a set of mutated dumps, and
the script names any mutation that was wrongly accepted.

The host C compiler (`$CC`, default `cc`) compiles the C. The script
explains why it uses that compiler and not the toolchain's.

### The closure fixtures

`scripts/closures.sh` runs only the closure fixtures, the operation
rules' third stage. It takes no arguments and builds `closurecheck`
itself:

```
scripts/closures.sh
```

- It compiles `fixtures/Closures.lean` with the pinned `lean -c`.
- `scripts/closures.py` instruments the emitted C: it includes
  `fixtures/closures_shim.h` after `lean.h` and wraps every closure's
  code to log its calls.
- The script links the result with the driver `fixtures/closures.c` and
  the toolchain's runtime, wrapping the allocator at link time
  (`-Wl,--wrap`, so a GNU-compatible linker).
- It runs the driver, and `closurecheck` checks every logged call
  against the operation rules.
- A self-test requires the checker to reject each corrupted trace, and
  the symbol check to name each inserted reach.

The script's header lists the claims it checks, what accepts each, and
the mutants each must kill. The C is compiled with the host C compiler
(`$CC`, default `cc`), as `scripts/fixtures.sh` compiles its fixtures.

### The layout check

`scripts/layout-check.sh` checks every constant of `LeanObjectModel.Layout`,
and the opaque kinds' sizes, slots and tags, against the pinned `lean.h`
(the two big-number constants, which are `Init`'s, and mimalloc's smallest block, which is
mimalloc's, are listed as such).
`lake exe layoutheader` prints them as a C header, and
`fixtures/layout.c` compares each with `lean.h`'s structs and macros
(`offsetof`, `sizeof` and `_Static_assert`; the header's bit-fields at
run time), citing the `lean.h` line. It is compiled and run with the
toolchain's clang under the extern profile's flags (GNU C17, `-O2
-fPIC -DNDEBUG`, only the toolchain's own headers), and with the host's
clang and gcc when installed. Its self-test perturbs one constant at a
time and requires the check to fail.

### The runtime source audit

The audit's grammars are the trusted sources that cite the runtime by line:
`LeanObjectModel/DecGrammar.lean` (`dec.`) and `LeanObjectModel/GcdGrammar.lean` (`gcd.`), the
trusted readings of the runtime's decimal printing and `lean_nat_gcd`;
`LeanObjectModel/OwnDel.lean` (`del.`), the labelled steps of `lean_dec_ref_cold`'s deletion loop;
and two rows of `docs/TRUST.md`, the target-platform row (`plat.`), the premise that the model's
target is little-endian LP64, and the `m_rc` premise row (`rc.`), the premise on `lean.h`'s inline
count accesses (each row located by its Definition cell, exactly one row of the
trusted-definitions table). Every other row of `docs/TRUST.md` that cites the runtime by line is
a grammar as well (the script's `ROWS`, 48 rows, each with its own site prefix), located by the
start of its Definition cell (the copied relation `OwnStepS` `alloc` by its row of the
copied-relations table). A line of `docs/TRUST.md` that cites a source by line but is no row the
audit reads fails, as does a row with a line number and no file (`` `fn` 1896 ``, `lines 454-471`)
or with a file and its line number apart (`object.cpp 478`); each paragraph is also read joined across
its line breaks, so a citation broken by soft wraps is seen. The cited files include the build
template `src/stdlib.make.in`; a citation by line of another build file (`CMakeLists.txt`, a
`.cmake` or `.mk` file) fails until it is pinned. One kind of citation is not hashed: citations of mimalloc's sources
(`src/alloc/alloc.c`, `src/alloc/free.c`, `src/alloc/page-queue.c`, `doc/mimalloc-doc.h`,
mimalloc v3.6.1, which Lean builds), in the allocation row only (`FOREIGN_ROWS`), are listed by
exact name and counted on each run: no checkout of mimalloc is pinned, so their text is not
checked. Anywhere else they fail as files of no canonical path, as does a citation by line of
this repository's own files.
`scripts/runtime_audit.py` reads each pinned row's range from the commit
pinned in `scripts/runtime_audit.pins`, with `git show COMMIT:PATH`, and
requires the range's text to match the row's digest; only pinned rows are
hashed, and a citation is covered by the digest of the pinned range it lies
in (`Div.lean:380` by the row for `344-383`). It also requires each pinned range of
the Lean sources and `lean.h` to equal the installed toolchain's copy of it, every citation to lie in a pinned range of its own
grammar's sites (the script's `GRAMMARS`, by site prefix: `dec.`, `plat.`, `gcd.`, `del.`, `rc.` and each `ROWS` row's) in the one
file its name stands for (a bare name the script's `CANON`, a path suffix such
as `Big/Div.lean` or `ByteArray/Basic.c` the one canonical path ending in it, `PATHS`), every
`.lean`, `.c`, `.cpp`, `.h`, `.in`, `.txt`, `.cmake` or `.mk` followed by a colon and a digit, with
spaces, emphasis or backticks either side of the colon, or within three other characters by a digit (as in `Div.c: 3` or `object.cpp (478-483)`), by `L` and a digit (a permalink's `#L478`) or by `line`
and a digit to lie inside a citation it parses, a citation's range to end with no
other range syntax after it, every pinned range to be
cited by its grammar with exactly its endpoints, and a review line naming the
pinned toolchain and commit. That line
records that the pins were reviewed at that commit as a whole; it binds no
row. A row's digest detects a change of the cited text at a fixed range; a
row edited to a new range together with its new digest passes the digest
check (the canonical path, citation and toolchain checks still apply to
it), and is a change to review like any other change to the pins. Set `LOM_LEAN4_SRC` to a checkout holding that commit, for example:

```
git init lean4 && git -C lean4 fetch --depth 1 https://github.com/leanprover/lean4 COMMIT
LOM_LEAN4_SRC=$PWD/lean4 scripts/check.sh
```

Without `LOM_LEAN4_SRC` the audit fails. `LOM_AUDIT_OPTOUT=1` skips it, and
`scripts/check.sh` then says so on its last line. Such a run is not evidence
for a change to the pins, to a grammar (`DecGrammar.lean`, `GcdGrammar.lean`, `OwnDel.lean`) or to
a row of `docs/TRUST.md` that cites the runtime.

To run the audit alone, with its self-test:

```
LOM_LEAN4_SRC=$PWD/lean4 python3 -I scripts/runtime_audit.py .
LOM_LEAN4_SRC=$PWD/lean4 python3 -I scripts/runtime_audit.py --self-test .
```

It reads no build: it needs `git`, the checkout `LOM_LEAN4_SRC` names, and the toolchain's `lean`
on `PATH` (for `lean --print-prefix`, whose sources and `lean.h` the `toolchain-lean` rows are
compared with).

## Using this package from `asm_extern`

`asm_extern` states its object facts over a snapshot of memory. Since
other threads may change reference counts, those facts must not depend
on `m_rc`. `LeanObjectModel/View.lean` gives a view of the heap
restricted to each object's footprint:
- a scalar array's `m_size` and data;
- a string's `m_size`, `m_length` and bytes;
- an array's `m_size` and element words;
- a constructor's tag byte `m_tag` (header byte 7), fields and scalar
  area, so a box's footprint is its tag byte (0) and payload. No other
  header byte, `m_rc` in particular, is in any footprint.

**The address profile.** Every storage address is a coordinate of the
target's address profile `A : AddrProfile` (`Address.lean`): `[0, A.top)`,
one coordinate per byte, with no tag bits and no wrap. The library takes
`A` explicitly everywhere (`ObjAddrOK A`, `Encodes A`, `EncodesView A`,
`p ⇝[A; mem] x`, `AllocView.WF A`, `RuntimeEnv A`). `asm_extern` uses
`AddrProfile.x86_64_4level` (`2 ^ 47`); lean-c-ffi-proofs is at a pin of this
package that has no address profile. `AddrProfile.flat` (`2 ^ 64`) is
sound only for an adapter whose coordinates are already free of aliases
(`docs/design/address-profile.md`, docs/TRUST.md).

**The view.** `EncodesView A H roots view` says that some full encoding of
`H` agrees with `view` on the footprint of every object reachable from
`roots` through constructor fields and array elements. It constrains no
other byte. The snapshot reader, or `maskView`, is what makes `m_rc`
and the other header bytes, `m_capacity` and a string's NUL unreadable.

**Facts about an argument.** A fact about an argument `p` reads
`∃ H, EncodesView A H (· = p) mem ∧ IsByteArray H p x`.
- `IsByteArray.footprintView hV .self h` gives `m_size` and the bytes
  over `mem`, and likewise for `IsFloatArray`, `IsString` and `IsArray`.
- `BoxedBytes.footprintView` gives a box's payload bytes.

**The value-level assertion.** `LeanObjectModel/PointsTo.lean` names
that fact `p ⇝[A; mem] x` (`ValueAt A mem p x`), which C proofs use too. It is
`∃ H, EncodesView A H (· = p) mem ∧ LeanRepr.boxed H x p`, so it works for
any `LeanRepr` type. The address is a `Nat` and the type is `x`'s, as in
`ByteArray.At p b m := p ⇝[A; memReader m] b`. For a `BitVec 64` pointer,
write `p.toNat ⇝[A; memReader m] b`.
- Unfolding: `valueAt_byteArray`, `valueAt_string`, `valueAt_floatArray`,
  `valueAt_array` and `valueAt_uint64` give the `IsX`/`BoxedBytes` form.
  The tagged scalars' assertions are `@[simp]` iffs with `p = box ...`:
  `valueAt_uint8`, `_uint16`, `_uint32`, `_int8`, `_int16`, `_int32`,
  `_bool`, `_char` and `_unit`.
- Reads, over the value, from `h : p ⇝[A; mem] x`:
  - `ByteArray`: `h.byteArray_size`, the word `b.size` at `p + 8`;
    `h.byteArray_get hi`, `mem (p + 24 + i) = some b[i]`.
  - `String`: `h.string_size` (`s.toUTF8.size + 1`), `h.string_length`
    (`s.length` at `p + 24`) and `h.string_get hi` (byte `i` at `p + 32 + i`).
    `h.string_utf8ByteSize` and `h.string_toByteArray` are the same facts
    in simp's normal form.
  - `FloatArray`: `h.floatArray_get hi`, some `w` with
    `Float.ofBits w = a.data[i]` at `p + 24 + 8 * i`, and
    `h.floatArray_of_word` for a word you have read. These use `a.data`
    because a module cannot unfold `FloatArray.size` or `FloatArray.get`.
  - `Array α`: `h.array_elem hi` says the word `w` at `p + 24 + 8 * i`
    has `w ⇝[A; mem] xs[i]`, and `h.array_elem_of_word` does the same for a
    word you have read. `h.arrayUInt64_elem` and `h.arrayFloat_elem`
    also give the box's payload at `w + 8`. Two elements whose slots hold
    the same word `w < 2 ^ 64` (one shared box) are equal, for an element
    type a view determines:
    `h.array_eq_of_word viewUnique_uint64 hi hj hwi hwj hlt`, or
    `viewUnique_float`, and so on. `WordAt` fixes only `w`'s low 64 bits,
    hence the bound.
  - Boxes: `h.uint64_payload`, `h.float_payload`, and, for a word you
    have read, `h.uint64_of_word` and `h.float_of_word`. `USize`, `Int64`
    and `ISize` have `_payload` and `_addr` only, and so does `Float32`,
    whose payload is four bytes (`BytesAt`), not a word.
  - Addresses: `h.byteArray_addr` ... `h.uint64_addr`, each an
    `ObjAddrOK` (with `.ne_zero`, `.aligned` and `.end_le`).
    `h.string_addr_nul` gives the bound with the NUL that
    `string_ofView` needs.
  - `simp [h]` closes the unindexed facts that mention the reader: the
    sizes, `m_length`, the byte lists and the box payloads that are words.
    The address facts are not `@[simp]`, since they do not mention the
    reader. Neither are the indexed reads (`_get`, `_elem`, `_of_word`),
    since their left-hand side does not fix the value. Apply both
    directly, e.g. `rw [h.byteArray_get hi]`. The lemmas use the
    `Layout` constants (`p + Layout.sarrayDataOff + i`, not `p + 24 + i`):
    against a goal with literal offsets, apply the lemma as a term, or
    first `simp only [Layout.offSize, Layout.sarrayDataOff, ...]` both. Through a wrapper such as
    `ByteArray.At`, use the lemmas directly (`h.byteArray_size`), or
    unfold the wrapper before `simp`.
- Uniqueness: `h.unique hα h'` for a type with `LeanRepr.ViewUnique`,
  `h.unique_of_le` across an extended reader, `h.unique_of_agree` across
  readers that agree on the footprint, and per type `h.byteArray_unique h'`,
  `h.string_unique h'`, and so on.
- Converse: `ValueAt.byteArray_ofView`, `.string_ofView`,
  `.floatArray_ofView`, `.arrayUInt64_ofView` and `.arrayFloat_ofView`
  take the arguments of the matching `ofView`. `.uint64_ofView` and
  `.float_ofView` cover a box.
  - `ValueAt.arrayEmpty_ofView hok hsz : p ⇝[A; view] (#[] : Array α)`, for
    any element type, from `m_size = 0` at `p + 8`.
  - `ValueAt.array_ofView ws hl hok hsz hws H₀ hel hword hdisA` needs
    `[LeanRepr.Local α]`. This package has it for the scalars, `ByteArray`,
    `FloatArray`, `String`, `Nat` and `Int`, and for `Option`, `×`, `⊕`,
    `Except`, `List` and `Array` of local types. `deriving LeanRepr`
    provides it when its generated proof elaborates (each non-recursive
    object field's type local, each scalar's `repr` reading no heap;
    directly recursive fields are handled by the proof's recursion). The theorem takes the element words `ws` and one heap
    `H₀` that sees every element:
    `hel i hw hx : EncodesView A H₀ (· = ws[i]) view ∧ LeanRepr.boxed H₀ xs[i] ws[i]`
    (`hw : i < ws.length`, `hx : i < xs.size`),
    which is `ws[i] ⇝[A; view] xs[i]` with `H₀` as the witness. A view of
    `H₀` from all the words gives each slot's by `EncodesView.reroot`. A
    shared box is one object of `H₀`. Each word must be a tagged scalar
    below `2 ^ 64` or an object of `H₀` (`hword`).
  - `hdisA` says that no object reached from `ws`, along every reference
    and over its whole extent (header included), overlaps the array. The
    view cannot supply this, since its bytes need not rule out an element
    object inside the array. It needs placement facts, such as known
    addresses. `H₀` may be `.empty` for tagged scalars, or `.ofList l`.
    `EncodesViewList.toView` gives only the view half of `hel`. The
    `boxed` half and `hdisA` are separate. For a concrete heap and an
    element type with `LeanReprDec`, `boxed` is `decide +revert` once the
    index is fixed (tests/LeanObjectModelTests/PointsTo.lean, `optArr_at`).
  - The elements need one heap. Separate facts `ws[i] ⇝[A; view] xs[i]`,
    each with its own heap, do not give the array: their heaps may
    disagree on what no footprint holds (`m_other`, an object's size), and
    two elements' objects may overlap.

**Framing and uniqueness.**
- `EncodesView.mono` extends the view, for framing.
- `IsX.unique` says the footprint determines the value. `IsArray.unique`
  needs `LeanRepr.ViewUnique` for its element type, which holds for the
  scalar, `ByteArray`, `FloatArray`, `String` and `Array` instances. It
  is not provided for constructor types such as `Sum UInt8 UInt8`.

**Building test heaps.**
- One object: `IsByteArray.ofView`, `IsFloatArray.ofView` or
  `IsString.ofView`.
- An array with its element boxes: `IsArray.ofView_uint64` or
  `IsArray.ofView_float`. An `Array α` with `LeanRepr.Local α` whose
  elements are in one heap: `IsArray.ofView`. The empty array: `IsArray.ofView_empty`.
- A whole finite heap: `EncodesViewList.toView`, or `.toViewAll`, from
  the decidable `EncodesViewList` and a no-duplicate-address proof.

`asm_extern` depends on `lean_object_model` alone, with no C dependency.

## Stating and proving `LeanCImplements`

This moved to lean-c-ffi-proofs with the `c` package: see its [README.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/README.md) and
[PLAN.md](https://github.com/kim-em/lean-c-ffi-proofs/blob/main/PLAN.md).

Sibling repositories:
- [lean-c-ffi-proofs](https://github.com/kim-em/lean-c-ffi-proofs): the C side, `LeanEnv`, the
  `lean.h` specification library and `LeanCImplements`, which uses this package.
- [lean-c-frontend](https://github.com/kim-em/lean-c-frontend): C preprocessing, parsing and
  elaboration, and `include_c`.
- [lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler): `lean-cc`, a
  verified C compiler, and its C function specifications.
- [verified_extern](https://github.com/kim-em/verified_extern): the `@[verified_extern]`
  attribute, which binds a proof to a Lean declaration.
- [asm_extern](https://github.com/kim-em/asm_extern): verified assembly behind `@[extern]`,
  which uses this package.

Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
