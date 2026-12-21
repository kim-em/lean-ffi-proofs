/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Basic

/-!
# Address profiles

The model's storage addresses are canonical byte coordinates: one
coordinate per byte of storage, with no tag bits and no wrap
(`docs/design/address-profile.md`). An address profile fixes which
coordinates exist on a target: `[0, top)`, the untagged lower-half
(user) addresses it uses as they are. Every separation claim compares
coordinates as numbers (`LeanHeap.Disjoint`, `AllocView.Apart`,
`WritesOnly`, `Agree`, `FootAgree`), which is meaningful because every
storage range that enters the model is checked against the profile
(`AddrProfile.RangeOK`), and the adapter's refinement maps its memory
onto these coordinates: machine resolution (AArch64's Top Byte Ignore,
paging mode) for assembly, provenance-carrying allocations for C. Lean
value words keep their full 64-bit width (`IsObjPtr`, `addrSpace`).

Not the profile's: `Packable`, the runtime's 48-bit encoding of a
worklist link's base, a constraint of its own (`packable_of_le`).
-/

@[expose] public section

namespace LeanObjectModel

/-- A target's address profile: its coordinates are `[0, top)`, and
`top ≤ 2 ^ 64`, so no range within the profile wraps. -/
structure AddrProfile where
  top : Nat
  top_pos : 0 < top
  top_le : top ≤ 2 ^ 64

namespace AddrProfile

/-- Every 64-bit value a coordinate: sound only for an adapter whose
coordinates are already free of aliases (no ignored address bits, one
mapping per byte). The TBI regression
(`tests/LeanObjectModelTests/Untagged.lean`) shows why. -/
def flat : AddrProfile := ⟨2 ^ 64, by decide, by decide⟩

/-- x86-64, four-level paging: the user coordinates are `[0, 2 ^ 47)`.
LAM is out of scope (a deployment premise of both adapters); it would
not change the coordinates, since it masks only eligible data addresses
and checks canonicality after masking (Intel SDM Vol. 3A, 4.4-4.5.2).
The profile of both adapters (lean-c-ffi-proofs and asm_extern). -/
def x86_64_4level : AddrProfile := ⟨2 ^ 47, by decide, by decide⟩

/-- x86-64, five-level paging: `[0, 2 ^ 56)`. -/
def x86_64_5level : AddrProfile := ⟨2 ^ 56, by decide, by decide⟩

/-- AArch64 Linux with an active 48-bit user VA: `[0, 2 ^ 48)`. Which VA
width is active is a deployment check (a kernel built for 52 bits can
fall back to 48 at boot). With Top Byte Ignore an access ignores bits
56-63 when it resolves; the adapter resolves it to a coordinate. MTE is
out of scope. -/
def aarch64_va48 : AddrProfile := ⟨2 ^ 48, by decide, by decide⟩

/-- AArch64 Linux with an active 52-bit user VA: `[0, 2 ^ 52)`. -/
def aarch64_va52 : AddrProfile := ⟨2 ^ 52, by decide, by decide⟩

/-- The whole half-open range `[p, p + n)` is in the profile: no
coordinate outside it, so no wrap. Checked wherever a storage range
enters the model. -/
def RangeOK (A : AddrProfile) (p n : Nat) : Prop := p + n ≤ A.top

instance (A : AddrProfile) (p n : Nat) : Decidable (A.RangeOK p n) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem RangeOK.le_addrSpace {A : AddrProfile} {p n : Nat} (h : A.RangeOK p n) :
    p + n ≤ addrSpace :=
  Nat.le_trans h A.top_le

end AddrProfile

end LeanObjectModel
