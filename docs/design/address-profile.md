# Design: address profiles (canonical byte coordinates)

Status: proposal, for review by the two adapter sessions (lean-c-ffi-proofs
and asm_extern) before implementation. It replaces PR #70's numeric
premise (`untaggedBound`, `ByteReader.Untagged`, ...), following the
review in which Kim's delegate adopted Codex's ideal design. Step 1 (this
note, plus the `MiMalloc E 0` fix below) lands on #70's branch. Step 2,
the implementation, comes after the downstream feedback and after #64,
#66, #68 and #71 merge, since they touch the same files.

## The problem, in one paragraph

Addresses are `Nat`, and every separation claim compares them as
numbers: `LeanHeap.Disjoint`, `AllocView.Apart`, `WritesOnly`, `Agree`
and `FootAgree`. `ObjAddrOK` bounds an object only by `2 ^ 64`, and no
definition says that the reader's coordinates are free of aliases. A flat
projection of AArch64 memory under Top Byte Ignore, or of x86-64 memory
under LAM, therefore satisfies `AllocView.WF` with an object at `8` and
its alias at `8 + 2 ^ 56`. `Inc 8` then allows no return the hardware
can produce (`tests/LeanObjectModelTests/Untagged.lean`,
`inc_rejects_tbi`). Wraparound is ruled out for objects and blocks by
`ObjAddrOK`, but not for `Scratch`, which only `E.Fresh` bounds. Until
this note's fix, it was also not ruled out for the zero-size `mi_malloc`
reservation, which took no grant at all.

## Principle

The core model works in canonical byte coordinates: one coordinate per
byte of storage, with no tag bits and no wrap. A target-parameterised
address profile fixes which coordinates exist. Each adapter's refinement
maps its memory semantics onto these coordinates: machine resolution
(TBI, LAM, paging mode) for assembly, and provenance-carrying
allocations for C. The numeric interval proofs in the core stay as they
are. Lean value words keep their full 64-bit width: `IsScalar`
classifies the low-bit immediates first, and only a word that is not a
scalar is read as an object coordinate.

## New definitions (`LeanObjectModel/Address.lean`, imported by `Encodes.lean`)

```lean
/-- A target's address profile: the coordinates are `[0, top)`, the
untagged lower-half (user) addresses the target uses as they are.
`top ≤ 2 ^ 64`, so a range within the profile cannot wrap. -/
structure AddrProfile where
  top : Nat
  top_pos : 0 < top
  top_le : top ≤ 2 ^ 64

namespace AddrProfile
/-- Today's model: every 64-bit value is a coordinate. Sound only for an
adapter whose coordinates are already free of aliases (no ignored
address bits, one mapping per byte). This is the migration default. -/
def flat : AddrProfile := ⟨2 ^ 64, by decide, by decide⟩
/-- x86-64, four-level paging (with LAM off, `LAM_U48` or `LAM_U57`:
LAM changes how an access resolves, not which coordinates exist). -/
def x86_64_4level : AddrProfile := ⟨2 ^ 47, by decide, by decide⟩
/-- x86-64, five-level paging (`LAM_U57` likewise); under `LAM_U48` use
`x86_64_4level`, since bit 47 is then the sign bit. -/
def x86_64_5level : AddrProfile := ⟨2 ^ 56, by decide, by decide⟩
/-- AArch64 Linux with a 48-bit and with a 52-bit user VA (TBI strips bits
56-63 when an access resolves). -/
def aarch64_va48 : AddrProfile := ⟨2 ^ 48, by decide, by decide⟩
def aarch64_va52 : AddrProfile := ⟨2 ^ 52, by decide, by decide⟩

/-- The whole half-open range `[p, p + n)` is in the profile: no wrap, no
coordinate outside it. Checked wherever a storage range enters the model. -/
def RangeOK (A : AddrProfile) (p n : Nat) : Prop := p + n ≤ A.top
end AddrProfile

/-- A reader holds bytes only at the profile's coordinates. -/
def ByteReader.Within (A : AddrProfile) (rd : ByteReader) : Prop :=
  ∀ x b, rd x = some b → x < A.top
```

`ByteReader` itself stays `Nat → Option UInt8`. Membership is a proved
support restriction (`Within`), carried by `AllocView.WF`, not a subtype.
That keeps `fun x => ...` readers and the decision procedures
(`readerOf`, `EncodesList`, `decide`) working.

## Signatures that change

The profile is written `A` below, since `P` is already `CallPolicy` in
`CallPost`.

| Today | After | Notes |
|---|---|---|
| `ObjAddrOK a n` (`a + n ≤ addrSpace`) | `ObjAddrOK A a n` (`a ≠ 0 ∧ a % 8 = 0 ∧ A.RangeOK a n`) | the layout conditions plus `RangeOK` |
| `ObjAt rd a o`, `Encodes H rd`, `EncodesList l rd`, `HeapListOK l` | `ObjAt A rd a o`, `Encodes A H rd`, `EncodesList A l rd`, `HeapListOK A l` | through `ObjAddrOK A` |
| `EncodesView H roots view`, `EncodesViewAll`, `EncodesViewList` | `EncodesView A H roots view`, ... | **core API.** The witness reader is `∃ rd, Encodes A H rd ∧ FootAgree ...`. Its footprints are in range through `ObjAddrOK A`, so `view` needs no `Within` of its own |
| `ValueAt view p x`, `p ⇝[view] x` | `ValueAt A view p x`, `p ⇝[A; view] x` | **core API.** The read lemmas keep their names. `ValueAt.*_addr` returns `ObjAddrOK A`. The `ofView` constructors take `A`. `LeanRepr.ViewUnique` quantifies over `A` |
| `AllocView.WF V rd`, `BlockOK`, `Apart` | `AllocView.WF A V rd` (adds `rd.Within A`; pending blocks and `BlockOK` use `ObjAddrOK A`); `Apart` unchanged | `Apart` stays numeric, which is meaningful once both ranges are `RangeOK` |
| `RuntimeEnv` (`Fresh`, `Reserve`: this step) | `RuntimeEnv A` with `fresh_ok : Fresh p n → A.RangeOK p n` and `reserve_ok : Reserve p n → A.RangeOK p n` | separate grants. `Fresh` is writable storage; `Reserve` is storage the caller may only free |
| `AllocView.Reserved V rd n p V' rd'` | `AllocView.Reserved E V rd n p V' rd'`, requiring `E.Reserve p n` | step 1 puts `E.Reserve` in `MiMalloc`'s arm instead; step 2 moves it into `Reserved` |
| `Allocated`, `FreshBlock`, `Scratch`, `ScratchOnly` | unchanged in shape, over `E : RuntimeEnv A` | each range now comes with `RangeOK` from the grant |
| `RuntimeEnv.anyRoom` | `RuntimeEnv.anyRoom A := ⟨A.RangeOK, A.RangeOK, id, id⟩` | the closure legality and progress checks (`CodeSpec.Legal`, `CodeSpec.Progress`) use the profile's placement, not every range |
| `CallState`, `CallStep E G`, `LegalRun`, `CallInv F G s`, `CallPost E G P ...` | the same, over `E : RuntimeEnv A`; `CallInv` gets its `wf` at `A` | closure by construction (below) |
| `IsObjPtr w` (`w < 2 ^ 64`), `AbiVal`, `AbiVal.toC`, `box` | unchanged | words stay 64-bit; `AbiVal.toC` is not touched |
| `Packable c` (`c < 2 ^ 48`) | unchanged, a separate runtime constraint | see below |
| `addrSpace` | kept for words (`IsObjPtr`, `n < addrSpace` in `CallStep.retain`); no longer used for storage ranges | |

Contracts that write only inside an existing object's or block's range
(`RcUpdate`, `Inc`, `DecRef`, `FreeObject`, `MiFree`, `Force`'s thunk
writes) need no new hypothesis: their ranges are `RangeOK` because the
object or block is.

## `Packable` and the 48-bit worklist

`Packable` is not an address-domain condition. It is the runtime's
pointer encoding: object.cpp's `get_next` and `set_next` (287-322) keep a
worklist link in six header bytes. It stays a separate premise. In
profiles with `top ≤ 2 ^ 48` it follows from `RangeOK` (a lemma
`AddrProfile.packable_of_le`). In wide profiles (`x86_64_5level`,
`aarch64_va52`) it is a real restriction, and it is stated as a
deployment premise: the runtime, as built, cannot free objects above
`2 ^ 48` through the worklist.

The three uses are audited together, and each keeps its conservative form
unless the runtime policy changes:
- `DropPre` and `DropStorage` (`CallSummary.lean:71`) ask `Packable` of
  every tracked object a drop may free. That is conservative: the root of
  `lean_dec_ref_cold` and `lean_free_object`'s argument are never linked.
  It is kept, since narrowing it means modelling exactly which objects
  get enqueued.
- `CallStep.alloc` (`CallRules.lean:234`) and `CallInv.raw_packable`
  (`CallSummary.lean:85`) ask it of a raw block's base. That is the right
  condition: a raw block can be published, and the object is then freed
  through the worklist. A block's end has no worklist bound; its
  `RangeOK` comes from the grant. The docstring's "user-space addresses
  are below `2 ^ 48`" is replaced by this reason.

## Closure under every transition (proved in step 2)

The invariant is `AllocView.WF A V rd`. It now includes `rd.Within A`
and `ObjAddrOK A` for every object, pending block and allocator block.
- Primitive effects, proved once:
  - `WritesOnly` inside a `RangeOK` range keeps `Within`.
  - `setRc` keeps extents.
  - `publish` moves a pending range, which is admitted, into the heap.
  - `freeObj` and `retire` only remove ranges.
  - `Allocated` and `Reserved` add a range granted by `E`, so it is
    `RangeOK`.
- The public contracts follow from these:
  - `IncRefN`, `Inc`, `DecRefLive`;
  - `DropBy` (`Deletion`, `DeletionBytes`: byte changes confined to
    freed, admitted blocks);
  - `FreeObject`, `MiFree`, `MiMalloc`, `AllocCtor`, `AllocObject`;
  - the copies (`CopySarray`, `CopyString`, `CopyExpandArray`, `IncEach`:
    a granted range, then the other effects);
  - the big-number contracts (`ScratchOnly` through `E.Fresh`);
  - the closure contracts (`Apply*`, `FixArgs`, `FreeRetired`).

  The existing `AllocView.WF.*` theorems (RuntimeFacts.lean and others)
  become these, generalised over `A`.
- Calls: `CallStep.inv` keeps `CallInv` (whose `wf` is at `A`). From
  that, `LegalRun.summary` and `CallPost.trace` give `WF A` at every
  state of the observed trace, the prefix of an abort included, not only
  at the endpoints.

## Migration

1. The library takes `A` explicitly everywhere, with no defaults inside
   it, so every library lemma is generic. Proofs change only where they
   used `addrSpace` for a range. They now use `A.top_le` or `RangeOK`,
   which `omega` handles once unfolded.
2. For downstream code, `LeanObjectModel/Compat.lean` (not imported by
   `LeanObjectModel.lean`) provides the old arities at `AddrProfile.flat`:
   `abbrev Compat.Encodes := Encodes .flat`, ..., and the notation
   `p ⇝[view] x` for `p ⇝[.flat; view] x`. Lemmas apply unchanged,
   because the abbreviations unfold reducibly. Code that imports it
   compiles as before and keeps today's meaning, which is sound only for
   an alias-free adapter. It is deprecated once both adapters have
   switched, and then removed.
3. `RuntimeEnv` constructions gain the grant proofs. A test environment
   uses `RuntimeEnv.anyRoom A`, or `⟨F, R, hF, hR⟩`.
4. `untaggedBound`, `ByteReader.Untagged`, `AllocView.Untagged` and
   `RuntimeEnv.Untagged` (#70) are removed, replaced by
   `aarch64_va48.top`, `Within`, `WF A` and `RuntimeEnv A`. The TBI test
   becomes: the flat TBI projection is not `Within aarch64_va48`, and
   under `flat` it still has no allowed `Inc` return (kept as a
   regression, documenting why `flat` asks for an alias-free adapter).

Tests added in step 2:
- the TBI regression (kept);
- an allocation whose range crosses a profile's `top` is rejected;
- an object at a valid high address in a wide profile (`2 ^ 50` in
  `aarch64_va52`) is accepted, and is not `Packable`, so a drop that may
  free it is outside the domain;
- `miMalloc_zero_not_high` (this step), restated for `RuntimeEnv A`.

## What each adapter must prove

Both adapters prove a refinement theorem. It takes a concrete execution
within the declared deployment assumptions and produces a legal model
observation (`CallPost E G P args V rd obs out`, with `WF A` along the
trace). Adding well-formedness to a postcondition is not enough. Each
adapter also supplies a checked example covering:
- an allocation;
- a framed write;
- a free;
- the zero-size reservation, wherever it is supported.

**Shared obligation: frame preservation in concrete memory.** Distinct
coordinates in the ranges the proof relies on, and in the observable
frame, denote distinct byte locations. Those ranges include the full
extents of tracked blocks whose bytes the reader omits. The
interpretation must stay stable while the ranges are live. Two mappings
of one backing store are excluded by hypothesis, or accounted for at the
visible coordinate. That includes a runtime-private mapping. The
read/write/free authority is kept separate: `Fresh` gives write access,
and `Reserve` gives the right to free only.

**lean-c-ffi-proofs (C).**
- Choose a profile. `flat` is sound if the C semantics' concretisation
  of pointers is injective on live storage. A target profile is needed
  if the theorem is to be read about the compiled machine.
- Relate each admitted range to a live allocation or other valid storage,
  preserving provenance, offsets and permissions.
- `Fresh` is the environment's new block. `Reserve` is `mi_malloc(0)`'s
  block, with only free permission.
- Lean references cross the ABI, and sit in reference fields, as their
  coordinates (the pointer's integer value).
- The checked example also covers `mi_malloc(0)` followed by
  `mi_free_size(p, 0)`.

**asm_extern (x86-64 assembly via Kraken).**
- Profile `x86_64_4level`, with LAM's mode a declared deployment
  assumption. With LAM off, a non-canonical access faults. Under
  `LAM_U48` or `LAM_U57`, an access resolves by masking to its
  coordinate.
- Prove that every Kraken access resolves to a coordinate or a fault.
- The reader holds one entry per coordinate. An instruction that uses an
  admitted tagged alias then affects that same entry. This matches the
  peer project's "memory holds only untagged addresses" assumption.
- Lean pointers crossing the runtime ABI are canonical, untagged
  coordinates, as are the pointers stored in reference fields.
- The deployment assumptions exclude a second mapping of the heap's
  backing store (no `mremap` or shared aliasing of admitted ranges).
- The checked example also covers a write through a tagged alias under
  LAM, if LAM is supported.

## Questions for the adapter sessions

1. Is a support restriction on `Nat → Option UInt8` (`Within`) workable
   for you, or do you want a subtype of coordinates?
2. C: `flat`, or a target profile?
3. asm_extern: is LAM in scope, or is "LAM off" a deployment assumption?
4. Is the `Compat` module, with a deprecation window, enough for the
   migration, or do you want the default profile as an optional argument
   instead (`(A : AddrProfile := .flat)` last)? That variant compiles
   unchanged downstream with no extra import. Its cost is that a library
   lemma could silently be stated at `flat`.
