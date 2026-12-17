# What a user of lean-ffi-proofs trusts

PLAN.md, *The trust story*, gives the design. This file lists each
trusted definition that exists so far, with its evidence. Changes to this
file, and to the definitions it lists, wait for the human
(`needs-human-review`).

## Trusted definitions in `core`

| Definition | File | What it claims | Evidence |
|---|---|---|---|
| `Layout.*` | `core/LeanFFICore/Layout.lean` | the tags, header and body offsets, small-number bounds and RC thresholds of the pinned `lean.h` (v4.37.0) on the 64-bit target | each one cites its `lean.h` line. Planned: proved from the frontend's layout of `lean.h` (`c`, milestone 2); fixtures against runtime objects (milestone 2), which are load-bearing at the `clang` level |
| `ObjHdr`, `ObjBody`, `Obj.WF`, `Obj.extent`, `ObjBody.refs` | `core/LeanFFICore/Heap.lean` | the runtime's objects have these headers, bodies and outgoing references; `extent` is the bytes an object occupies (a constructor rounded up to a word, as `lean_alloc_ctor_memory` does, and equal to its `m_cs_sz`; a closure its fixed part and one word per capture (`m_cs_sz` is 0: `lean_alloc_object`), any other opaque object exactly its struct, `OpaqueKind.fixedSize`, equal to its `m_cs_sz`); big numbers, tasks and external objects are not modelled until milestone 5 (a compacted big number's limbs are inline; a task's `m_imp` and an external object's data hold references), so `Encodes` rejects them; only a thunk's and a ref's slots may be null; live objects only, not those on a deletion worklist, which distinct objects do not share; scalar arrays only with a positive element size | `lean.h`'s object structs and allocation functions (`lean_alloc_ctor`, `lean_alloc_array`, ...). the fixtures (`scripts/fixtures.sh`) |
| `box`, `unbox`, `IsScalar`, `IsObjPtr` | `core/LeanFFICore/Basic.lean` | `lean_box` is `(n << 1) \| 1` in a 64-bit `size_t` (it wraps), `lean_unbox` is `>> 1`, `lean_is_scalar` tests the low bit, and objects are at nonzero 8-aligned addresses | lean.h:366-368 |
| `AbiVal` | `core/LeanFFICore/Basic.lean` | the C ABI values of Lean's extern calling convention on x86-64 SysV | Lean's `EmitC` type mapping. Planned: checked against the compiler's ABI values in `c` |
| scalar `LeanRepr` instances (`UInt8` ... `UInt64`, `USize`, `Int8` ... `Int64`, `ISize`, `Bool`, `Char`, `Float`, `Float32`, `Unit`) | `core/LeanFFICore/Repr.lean` | how Lean passes and boxes each scalar on the 64-bit target | `lean.h`'s `lean_box*` functions (lean.h:3225-3281) and `EmitC`; the fixtures: boxed `UInt64` and `Float` values built by Lean's compiled code and read back from compacted regions |
| `Encodes`, `ObjAt`, `BodyAt`, `hdrBytes`, `ObjAddrOK`, `BytesAt`, `WordAt` | `core/LeanFFICore/Encodes.lean` | the runtime lays out headers and bodies in bytes as these say, little-endian, at nonzero 8-aligned addresses, with distinct objects disjoint and every reference to an object of the heap | `lean.h`'s structs; the fixtures (`scripts/fixtures.sh`): objects built by the runtime's constructors, by Lean's compiled code (static closed terms included) and by compaction, closures and thunks among them, decode to `ObjAt` their bytes, with `Obj.extent` equal to `lean_object_byte_size` |
| `EncodesView`, `EncodesViewAll`, `Obj.footprint`, `ObjBody.stableFields`, `LeanHeap.Reaches`, `FootAgree`, `FootAt`, `Agree` | `core/LeanFFICore/View.lean`, `core/LeanFFICore/Frame.lean` | a reader that holds only the footprints of the objects reachable from the roots through stable edges (constructor fields and array elements; not a thunk's, a ref's or a task's slots, nor a closure's captures) sees them: a scalar array's `m_size` and data, a string's `m_size`, `m_length` and UTF-8 bytes (not the NUL), an array's `m_size` and element words, a constructor object's fields and scalar area (so a box's payload); no header byte (`m_rc` changes while an object is shared; `m_tag` and `m_other` are read from the heap, not bytes), no `m_capacity`, nothing of an opaque object. The footprint bytes of the reached objects stay fixed, and the objects stay live, during the call. `EncodesView` does not make any byte unreadable: that the snapshot holds no `m_rc`, `m_capacity` or NUL is the snapshot reader's business (`asm_extern`'s, or `maskView`) | defined from `Encodes`: some encoding reader agrees with the view on the reachable footprints. Stability rests on the compiler's and the runtime's ownership discipline: objects are updated in place (`lean_ctor_set`, the scalar setters, `lean_array_set`, ...) only through an owned reference whose count makes them exclusive. A borrow adds no count, so a borrowed root, or a child owned only by its parent, may have `m_rc = 1` and pass `lean_is_exclusive`; it is stable not because that check fails but because the only owned reference is the one keeping the borrow alive, which its owner does not use during the call, and so nothing mutates, frees or tears it down. The setters do not check exclusivity themselves; code that calls them without such an owned reference, and `lean_compacted_region_free` (which overwrites constructor fields of a region while aliases remain), are excluded. Thunks, refs and tasks change while shared, so their slots are not followed. The converse `encodesView_ofList_iff` and the tests (`tests/LeanFFICoreTests/View.lean`) show a view need hold nothing else |
| object `LeanRepr` instances (`ByteArray`, `FloatArray`, `String`, `Array α`, small `Nat` and `Int`, `Option`, `Prod`, `Sum`, `Except`, `List`) | `core/LeanFFICore/Repr/Objects.lean` | how the runtime represents each value; each domain is the values representable in some encoded heap (`Representable`), with small `Nat` and `Int` only | `lean.h`'s constructors and the compiler's constructor layout for types without scalar fields; the fixtures: 81 values built by the runtime, by Lean's compiled code and by compaction, including multi-threaded, persistent and static objects, represent their expected values and not a different one |
| `BoxedBytes` | `core/LeanFFICore/Repr.lean` | `lean_box_uint64`, `lean_box_usize`, `lean_box_float` and `lean_box_float32` build a tag-0 constructor with no object fields (`m_other = 0`) and the value's bytes, at an object pointer (`IsObjPtr`: nonzero, 8-aligned, below `2^64`) | `lean.h`:3247-3281 |
| `rcKind`, `RcKind`, `incRefN`, `incRefHugeN`, `incRefHugeMt`, `decRef`, `decRefCold`, `wrap32` | `core/LeanFFICore/RC.lean` | `lean.h`'s count updates (`lean_inc_ref_n`, `lean_inc_ref_huge_n`, `lean_dec_ref`, `lean_dec_ref_cold`) on a 32-bit `m_rc`, sans concurrency | transcribe Lean's own model `tests/verif/Verif/runtime/RC.lean`; `tests/LeanFFICoreTests/RCModel.lean` checks agreement with a verbatim copy of it near every threshold; the contract fixtures (`contractcheck`) check 524 runtime calls, `lean_dec_ref_cold` directly among them |
| `RCSound`, `RCBalanced`, `CountStep`, `DeletionClosure`, `FrameOK`, `Support`, `edgesFrom`, `BorrowedLive`, `ownedRefs`, `resultRef` | `core/LeanFFICore/RC.lean` | the RC discipline an extern must follow (PLAN.md, *RC discipline*) | a specification, not a fact about the runtime: what the examples prove |
| `Outcome`, `RuntimeEnv`, `AllocView` (`WF`, `Apart`, `Allocated`, `publish`), `AllocSmallObjectCore`, `MiMalloc`, `AllocObject`, `smallObjectCsSz`, `objectCsSz`, `NoReturn` (`PanicOutOfMemory`, `PanicOverflow`, `InternalPanic`), `IncHeartbeat`, `AllocCtor`, `ctorSize`, `ctorHdr`, `LeanHeap.setRc`, `RcUpdate`, `IncRefN`, `Inc`, `DecRefLive`, `Layout.miSmallSizeMax` | `core/LeanFFICore/Runtime.lean` | each runtime function's effect on the heap and the caller-visible bytes (the adapter's projection, without the runtime's private memory), with fresh storage as the adapter's `RuntimeEnv` defines it: allocation of fresh, 8-aligned blocks apart from every object and pending block, with `m_cs_sz` as `mimalloc.cpp` and `object.cpp` set it; aborts only where the runtime may abort; count updates touch only `m_rc`'s four bytes | the runtime sources (`lean.h`, `src/runtime/object.cpp`, `mimalloc.cpp`); the contract fixtures (`scripts/fixtures.sh`): headers, padding words (in reused storage poisoned beforehand) and `m_cs_sz` of `lean_alloc_ctor`, `lean_alloc_small_object_core` and `lean_alloc_object` (for the last, the value only: mimalloc clears a block's first word when it hands the block out, so no fixture can tell `object.cpp`'s write apart, and the source is the evidence that it happens); non-vacuity and consistency theorems in `RuntimeFacts.lean` (`allocCtor_satisfiable`, `some_nat_result`, `AllocView.WF.*`) |
| `ScalarKind`, `scalarField`, `CtorObjAt` | `core/LeanFFICore/Repr/Derive.lean` | a constructor object (`lean_alloc_ctor(cidx, size, 8 * usize + ssize)`) holds its object fields as words, then its scalar area of exactly `8 * usize + ssize` bytes: the `usize` fields, a word each, then the other scalars at their layout offsets, each the little-endian bytes of the C value an extern receives for the field | `lean.h`'s `lean_ctor_set_usize` / `lean_ctor_set_uint8` ... (offsets from `m_objs`); `EmitC`'s `lean_alloc_ctor` and `sset` offsets (`sizeof(void*)*(size + usize) + offset`); the fixtures below |
| definitions generated by `deriving LeanRepr` (`T.leanBoxed`, `T.leanDom`, `T.leanCidx` and the `LeanRepr` instances) | the user's module | the runtime represents `T` as the compiler's persisted constructor layouts (`getCtorLayout`) say: enumerations as `uint8_t`/`uint16_t`/`uint32_t` by constructor count and `lean_box(cidx)` boxed, a single constructor without relevant fields as `lean_box(0)`, single-field structures as their field (accepted only when the field type, as written, is a builtin scalar type or an applied inductive type, recursively for wrapped wrappers), nullary constructors as `lean_box(cidx)`, others as `CtorObjAt` with the layout's tag, sizes and offsets; domains as `LeanRepr.ofBoxedR`. Rejected: indexed families, mutual and nested types, types outside `Type` or without constructors, private types, spilled and `void` fields, and single-field structures over anything else (definitions, aliases included; casts and transports; bare parameters), whose ABI the compiler can choose differently in different contexts. `repr` is the value at a declared `@[export]` or `@[extern]` entry point's boundary; entry points the optimizer generates (`___redArg` helpers, specializations, `_boxed` wrappers) may use other conventions and are out of scope; `[LeanRepr α]` only for parameters a relevant field mentions | the layouts are the data `EmitC` emits from; `scripts/fixtures.sh` checks that, in the C the compiler emits for each fixture builder, every allocation of the test types' constructors has the derived scalar size (with a self-test), and the fixtures: values of a structure with object, `usize` and scalar fields, an enumeration (boxed and unboxed), a parameterised type with nullary and scalar constructors, a trivial structure and a recursive type, built by Lean's compiled code, as static closed terms and read back from compacted regions, represent their expected values and none that differs from it in a single stored field (each field in turn). For types other than these, the evidence is an independent review of the generated layout, or trust in the handler (*Not trusted*, below) |

## Not trusted

- Every proof, including the lemmas about `leBytes` and `box`, heap
  independence, non-vacuity, the footprint lemmas
  (`LeanFFICore/Footprint.lean`, and over a view, `LeanFFICore/View.lean`,
  with its uniqueness lemmas, for the types with `LeanRepr.ViewUnique`,
  and converse, whose `Obj.encode`, `readerOf`, `HeapListOK`,
  `EncodesViewList` and `maskView` are proof devices) and the decision procedures
  (`LeanFFICore/Repr/Decide.lean`).
- The fixture harness (`core/fixtures/dump.c`, `core/fixtures/Values.lean`,
  `core/tests/FixtureCheck.lean`)
  is evidence, not a definition. Its self-test checks that it reports
  corrupted dumps.
- The `deriving LeanRepr` handler (`core/derive/LeanFFIDerive.lean`, lib
  `LeanFFIDerive`). It is meta code (`initialize`), outside the prefixes
  `#check_axioms_under` covers; `scripts/audit.sh` scans its source for
  the forbidden constructs like every package source. What it generates
  is trusted (above), and three separate checks apply to it, none of
  which validates a layout:
  - `#check_axioms_under P₁ ...` (`core/tools/AxiomCheck.lean`) selects
    the constants of the environment, imported ones included, by their
    defining module: those whose module name starts with one of the
    prefixes (so `core/checks/CheckAxioms.lean` checks the test modules'
    declarations by importing them, and a user runs it in a module
    importing theirs). Each selected constant must be neither an axiom
    nor opaque and carry neither `@[extern]` nor `@[implemented_by]`,
    except the `@[implemented_by]` Lean generates on an inductive's
    `ctorIdx`. Constants defined in modules outside the prefixes are not
    selected, so a generated definition may use one of them that is
    `@[implemented_by]` or `@[extern]`;
  - the same command's transitive axiom check: every selected constant
    depends, through everything it uses, only on the axioms `propext`,
    `Classical.choice` and `Quot.sound`;
  - the source audit (`scripts/audit.sh`) of this repository's files;
    generated definitions have no source.
  None of them can tell whether a generated layout's ABI kind, tag,
  field counts or offsets match what Lean emits. The fixtures check that
  only for the test types. For any other type, either its generated
  layout is reviewed independently against the compiler's output
  (`T.leanBoxed`, `T.leanCidx` and the instance are short and read as
  the layout), or the handler is trusted for that agreement, as the
  derived `LeanRepr` row of PLAN.md's *The trust story* says.
- The axiom check (`core/tools/AxiomCheck.lean`) and `scripts/audit.sh` are checks, not
  definitions. They have self-tests (`scripts/check.sh`).

## Guarantee levels

`verified_extern` uses these proofs at a `clang` level and an `lvcc`
level. PLAN.md (kim-em/lean-ffi-proofs#3) states what each level adds.
The rows above hold at both.
