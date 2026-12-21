# Design: address profiles (canonical byte coordinates)

Status: step 2 implemented (#70, and its follow-ups), after the
downstream feedback (both adapters: `Within` as a support restriction,
`x86_64_4level`, LAM out of scope, and neither a `Compat` module nor a
default argument, so the library is explicit in `A` everywhere and
*Migration* item 2 below is dropped). Implemented: the profile, the
signature changes of the table below, `RangeOK` through every grant and
standalone span, `WF A` kept by every contract and call step, #68's
`userMax` replaced by the profile's `top` (`oomMax A`, `CallStep.alloc`,
`AllocView.Room A`), the free-only reservation in the call rules
(`CallState.resv`, the `reserve` and `freeReserved` steps, and their
`CallInv` and `CallPost` clauses), `CodeSpec.Legal` under the adapter's
`E`, and the tests listed at the end. Application and thunk forcing
(`Apply*`, `ThunkForce`, `ThunkGetAny`, `ThunkGetOwn`) keep `WF A` as
theorems that take the callee's legality as a premise
(`CodeSpecs.Legal E S`, with `RuntimeEnv.Packable` and the callees'
declared globals among the caller's: `Apply.wf`,
`ThunkForce.wf`, `ThunkGetAny.wf`, `ThunkGetOwn.wf`), rather than as a
premise added to the trusted contracts: the contracts still accept any
post of the callee's spec, and the theorems say that under legality
every such post is an entry state again: for an application, from an
entry state on the closure and 64-bit arguments; for a thunk call, from
an entry state of a call holding no tokens whose thunk's reach is in a
drop's domain (`DropStorage V (· = t)`). `AllocView.Room` and
`AllocServes` stay at the geometric room (`RuntimeEnv.anyRoom A`): they
say where storage exists. The abort-side request tie is covered by
#68's allocation events (`CallObs.requests`) and allocator premise
(`AllocServes`).

## The problem, in one paragraph

Addresses are `Nat`, and every separation claim compares them as
numbers: `LeanHeap.Disjoint`, `AllocView.Apart`, `WritesOnly`, `Agree`
and `FootAgree`. `ObjAddrOK` bounds an object only by `2 ^ 64`, and no
definition says that the reader's coordinates are free of aliases. A flat
projection of AArch64 memory under Top Byte Ignore, or of x86-64 memory
under `LAM_U48`, therefore satisfies `AllocView.WF` with an object at `8` and
its alias at `8 + 2 ^ 56`. `Inc 8` then allows no return the hardware
can produce (`tests/LeanObjectModelTests/AddressProfile.lean`,
`inc_rejects_tbi`). Wraparound is ruled out for objects and blocks by
`ObjAddrOK`, but not for `Scratch`, which only `E.Fresh` bounds. A
separate gap, not a wraparound one, was that the zero-size `mi_malloc`
reservation took no adapter grant. It was bounded only by `ObjAddrOK`'s
`2 ^ 64`, so under #70's `E.Untagged` it could still sit at `2 ^ 48`.
This step closes it (`RuntimeEnv.Reserve`, below).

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
/-- x86-64, four-level paging. With LAM off, or with LAM in either mode,
the user coordinates are `[0, 2 ^ 47)`. LAM masks only eligible data
addresses (not instruction fetches or branch targets), and paging
canonicality is checked after the metadata field is replaced by the
sign bit. So under `LAM_U57` with four-level paging, bits 56:47 must
still equal bit 63, and a data access at `2 ^ 56 + 8` faults (Intel SDM
Vol. 3A, 4.4-4.5.2). -/
def x86_64_4level : AddrProfile := ⟨2 ^ 47, by decide, by decide⟩
/-- x86-64, five-level paging, with LAM off or `LAM_U57`. Under
`LAM_U48` use `x86_64_4level`, since bit 47 is then the sign bit. -/
def x86_64_5level : AddrProfile := ⟨2 ^ 56, by decide, by decide⟩
/-- AArch64 Linux with an active 48-bit or 52-bit user VA. The profile
is a deployment check, not a build option: a kernel built for 52 bits
can fall back to 48 at boot. TBI for user data is a separate setting
from VA width, and with it on an access ignores bits 56-63 when it
resolves. Ignoring the top byte does not mean an access passes MTE tag
checking, and MTE is out of scope. -/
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
`AddrProfile` and `RangeOK` live in `Address.lean`, which `Encodes.lean`
imports. `ByteReader.Within` is defined in `Encodes.lean`, after
`ByteReader`.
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
| `CallState`, `CallStep E G`, `LegalRun`, `CallInv F G s`, `CallPost E G P ...` | the same, over `E : RuntimeEnv A`; `CallInv` gets its `wf` at `A`, and new clauses for `resv`: `s.resv.Nodup`, every entry pending, none in `F.reserved` or `s.raw`. `CallPost`'s return check asks `s.resv = []` as it asks `s.raw = []` | closure by construction (below). Without the `resv` clauses, `freeReserved` could free a caller's pending block (`V.pending = F.reserved = s.resv = [(8, 8)]`). Without the return check, a call could reserve and return, leaving a block no one can free |
| `CodeSpec.Legal`, `CodeSpec.Progress`, `ApplyPre` and the `Apply*` contracts | over `E : RuntimeEnv A`; `Apply*` takes the callee's `spec.Legal E` (and its entry premises) as a premise | today the exact-arity arm (`Closure.lean:215-218`) accepts any post of the callee's spec, including one with `pending = [(A.top, 8)]`. Closure of `WF A` through `Apply` needs the callee to be legal under the adapter's `E`, not under geometric room |
| the abort side of `CodeSpec.Progress` (`.outOfMemory n`, `Closure.lean:378-381`) | `n` is the size of the request the run makes at its last state: the observed trace records the failed attempt (a new `CallObs` event `allocFailed n`, which `CallPost.trace` ties to that state), and the no-room test is about that state | neither a profile-fit guard nor a code-wide bound (`n ≤ spec.allocBound`) is enough. Code that asks 16 bytes for `box 0` and `2 ^ 47` for `box 1` has an accurate bound of `2 ^ 47`, yet on `[box 0]` from an empty entry view an always-aborting spec could claim `.outOfMemory (2 ^ 47)`. And a profile-fit guard alone admits `n = 2 ^ 47 - 8` on an entry that holds a live object, since `8` is then the only aligned base. Today `n` is existential, so `n = 2 ^ 47` passes under `anyRoom x86_64_4level` on any heap |
| `CallState`, `CallStep` | gain a free-only reservation: a `reserve` step (`MiMalloc`'s zero-size arm, under `E.Reserve`) adds the block to a new `CallState.resv`, and a `freeReserved` step (`mi_free_size(p, 0)`) consumes it. `init` and `publish` see only `raw`, never `resv` | today the only step that adds a block is `alloc`, which needs `Fresh`, so `mi_malloc(0); mi_free_size(p, 0)` cannot be projected |
| `CStrAt rd p bs` (`p + bs.length + 1 ≤ 2 ^ 64`, `BigNumOps.lean:245`) and the conversions that take it (`CstrToNatPre`, ...) | `CStrAt A rd p bs` with `A.RangeOK p (bs.length + 1)` | a standalone borrowed span, not under `WF`. Today a string at `x86_64_4level.top` satisfies `CstrToNatPre`. Every other standalone span gets the same treatment |
| size bounds such as `Layout.stringDataOff + cap < 2 ^ 64` (`GlobalDomains.lean:805, 814`, `ArrayGlobal.lean:694`, `BigNumMore.lean:366`) | unchanged | these bound `size_t` arithmetic in the runtime, not a range. The range the allocation then returns is `RangeOK` through `Fresh` |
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
profiles with `top ≤ 2 ^ 48` it follows from `RangeOK` for a nonempty
range (`AddrProfile.packable_of_le : A.top ≤ 2 ^ 48 → 0 < n →
A.RangeOK p n → Packable p`). `RangeOK (2 ^ 48) 0` holds, but
`Packable (2 ^ 48)` does not. In wide profiles (`x86_64_5level`,
`aarch64_va52`) it is a real restriction, and it is stated as a
deployment premise: the runtime, as built, cannot free objects above
`2 ^ 48` through the worklist.

The three uses are audited together, and each keeps its conservative form
unless the runtime policy changes:
- `DropStorage` (`CallSummary.lean:71`) asks `Packable` of every
  tracked object a call's roots reach, and `DropPre` of every object a
  drop may free but its root (the root of `lean_dec_ref_cold` and
  `lean_free_object`'s argument are never linked). That is
  conservative, and kept, since narrowing it means modelling exactly
  which objects get enqueued. So a direct drop of an unpackable root is
  in `DropPre`'s domain; a call whose entry reaches one is not
  (`high_not_dropStorage`).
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
  - `publish p o` moves an admitted range into the heap, given its
    premise `(p, o.extent) ∈ V.pending`.
  - `freeObj` only removes ranges. `retire p n` prepends `(p, n)` to
    `pending` (`Closure.lean:136-137`). It keeps `WF A` only given
    `(p, n) ∈ V.blocks` (its extent is admitted) and given that no
    object refers to `p` (else `LeanHeap.Closed` fails: a constructor at
    `64` with a field `8` and an exclusive closure at `8`). The first
    comes from `OverCall`. The second is derived from the caller's
    ownership (`OwnsRef`, `RCSoundMT` and the count 1), not from
    `OverCall` alone.
  - `Allocated` and `Reserved` add a range granted by `E`, so it is
    `RangeOK`.
- The public contracts follow from these:
  - `IncRefN`, `Inc`, `DecRefLive`;
  - `DropBy` (`Deletion`, `DeletionBytes`: byte changes are confined to
    the freed, admitted blocks and to the `m_rc` bytes of surviving
    objects whose counts the deletion lowers, `Runtime.lean:419-430`;
    both are inside admitted ranges);
  - `FreeObject`, `MiFree`, `MiMalloc`, `AllocCtor`, `AllocObject`;
  - the copies (`CopySarray`, `CopyString`, `CopyExpandArray`, `IncEach`:
    a granted range, then the other effects);
  - the big-number contracts (`ScratchOnly` through `E.Fresh`);
  - the closure contracts (`FixArgs`, `FreeRetired`), and `Apply*` and
    thunk forcing only once they take the callee's legality (*Status*:
    not yet; today they accept any post of the callee's spec).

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
   because the abbreviations unfold reducibly. The compatibility is of
   arities and names, not exact meaning: `WF .flat` adds
   `rd.Within .flat`, so a reader with a byte at or above `2 ^ 64` is
   rejected where today it is not. Theorems that build a `WF` view from
   an arbitrary reader (`AllocView.wf_empty rd`, `RuntimeFacts.lean:443`)
   gain the premise `rd.Within A`. `RuntimeEnv` constructions gain grant
   proofs, and `CallState` gains `resv`. So downstream proofs may need
   small edits even under `Compat`. Everything at `.flat` stays sound
   only for an alias-free adapter. The module is deprecated once both
   adapters have switched, and then removed.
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
  `aarch64_va52`) is accepted, and is not `Packable`, so a call whose
  entry reaches it is outside the domain (`DropStorage`);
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
  `LAM_U48` or `LAM_U57`, an eligible data access is masked and then
  checked for canonicality (so under `LAM_U57` with four-level paging,
  `2 ^ 56 + 8` still faults). An instruction fetch or branch target is
  never masked.
- Prove that every Kraken access resolves to a coordinate or a fault.
- The reader holds one entry per coordinate. An instruction that uses an
  admitted tagged alias then affects that same entry. This matches the
  peer project's "memory holds only untagged addresses" assumption.
- Lean pointers crossing the runtime ABI are canonical, untagged
  coordinates, as are the pointers stored in reference fields.
- Kraken's memory is flat. `Mem.loadInt` and `MachineData.store` use the
  raw address, so under LAM a data load at `8 + 2 ^ 57` finds no byte in
  Kraken, while the hardware reads byte `8`. There are two options:
  - (i) The proved subset is canonical accesses only. The full span of
    every access the code makes is `RangeOK` (not only its first
    address: a two-byte load at `2 ^ 47 - 1` starts at a coordinate but
    touches the non-canonical `2 ^ 47`, which Kraken's flat
    `Mem.loadInt` would read). A tagged access, or one crossing `top`,
    is outside the theorem.
  - (ii) A resolution layer at the execution boundary. Each data
    access's effective address (after the address arithmetic) is
    resolved under the active LAM mode, over its full span, to
    coordinates or a fault. Instruction fetches and branch targets are
    not masked. A proof relates this to Kraken's flat accesses.

  (i) is recommended first.
- The deployment assumptions exclude a second mapping of the heap's
  backing store (no `mremap` or shared aliasing of admitted ranges).
- The checked example also covers a write through a tagged alias under
  LAM, if option (ii) is taken.

## Questions for the adapter sessions

1. Is a support restriction on `Nat → Option UInt8` (`Within`) workable
   for you, or do you want a subtype of coordinates?
2. C: `flat`, or a target profile?
3. asm_extern: is LAM in scope, or is "LAM off" a deployment assumption?
4. Is the `Compat` module, with a deprecation window, enough for the
   migration, or do you want the default profile as an optional argument
   instead (`(A : AddrProfile := .flat)` last, only in signatures with no
   earlier argument indexed by `A`; where an `E : RuntimeEnv A` is
   present, `A` is inferred from `E`)? That variant needs no
   extra import or explicit profile, but it has `Compat`'s caveats (the
   `Within` premise, the grant proofs, `resv`), so downstream code does
   not compile entirely unchanged either. Its extra cost is that a
   library lemma could silently be stated at `flat`.
