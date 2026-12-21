/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Address profiles

Tests of the address profile (`LeanObjectModel/Address.lean`,
docs/design/address-profile.md).

The TBI regression, kept from #70's first counterexample: a flat
projection of AArch64 memory under Top Byte Ignore (`tbi`), where the
byte at `x` is the byte at `x` with bits 56-63 cleared, encodes one
boxed `UInt64` at `8` and its alias at `8 + 2 ^ 56`. Under the `flat`
profile that is a well-formed view (`wf_flat`), and `lean_inc(8)` has no
return the contract allows whose reader is such a projection
(`inc_rejects_tbi`): the contract keeps the alias's count byte while the
hardware changes it. That is why `flat` asks for an alias-free adapter.
Under `aarch64_va48` the projection is not a reader of the profile
(`tbi_not_within`), so `AllocView.WF` excludes it; the reader of the heap
without the alias is one (`rd0_within`).

Then: a reservation or an allocation whose range crosses a profile's
`top` is not granted (`miMalloc_zero_not_high`, `fresh_not_crossing`);
and an object at a valid high address of a wide profile is accepted
(`high_encodes`), allocator-backed (`high_allocBacked`), but not
`Packable`, so a call whose entry reaches it is outside the domain
(`high_not_dropStorage`).
-/

open LeanObjectModel

namespace LeanObjectModelTests.AddressProfile

/-- A flat projection of memory under Top Byte Ignore. -/
def tbi (rd : ByteReader) : ByteReader := fun x => if x < 2 ^ 64 then rd (x % 2 ^ 56) else none

def o : Obj := boxObj 7
def l : List (Nat × Obj) := [(8, o), (8 + 2 ^ 56, o)]
def rd0 : ByteReader := readerOf [(8, o)]
def V : AllocView := AllocView.ofHeap (.ofList l)

theorem enc_flat : EncodesList .flat l (tbi rd0) := by decide

theorem wf_flat : V.WF .flat (tbi rd0) := by
  refine ⟨(encodes_ofList_iff (by decide) _).mpr enc_flat, ?_, ?_, ?_, ?_, fun x b h => ?_⟩ <;>
    try simp [V, AllocView.ofHeap]
  simp only [tbi] at h
  split at h
  · simpa [AddrProfile.flat] using ‹x < 2 ^ 64›
  · cases h

/-- A count update at `a` leaves the byte at `a + 2 ^ 56` unchanged. On
AArch64 with Top Byte Ignore that byte is `a`'s own, so the claim is
false of a reader holding bytes at both. -/
theorem RcUpdate.alias_unchanged {f : Int → Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : RcUpdate f a V rd V' rd') : rd' (a + 2 ^ 56) = rd (a + 2 ^ 56) := by
  obtain ⟨_, _, _, hw, _⟩ := h
  exact hw _ (Or.inr (by omega))

/-- Every return of `lean_inc(8)` the contract allows has a reader that
no memory under Top Byte Ignore projects to. -/
theorem inc_rejects_tbi (V' : AllocView) (rd' : ByteReader) (h : Inc 8 V (tbi rd0) (.ok (V', rd'))) :
    ¬ ∃ rd1, rd' = tbi rd1 := by
  rintro ⟨rd1, rfl⟩
  have hnot : ¬ IsScalar 8 := by decide
  simp only [Inc, hnot, ite_false] at h
  have hal := RcUpdate.alias_unchanged h
  obtain ⟨o', ho', _, _, hb⟩ := h
  have ho : o' = o := by simp [V, AllocView.ofHeap, LeanHeap.ofList, l] at ho'; exact ho'.symm
  subst ho
  have h0 := hb 0 (by decide)
  have : (8 + 2 ^ 56) % 2 ^ 56 = 8 := by decide
  have c1 : (8 : Nat) < 2 ^ 64 := by decide
  have c2 : (8 + 2 ^ 56 : Nat) < 2 ^ 64 := by decide
  simp only [tbi, this, c1, c2, ite_true, Nat.add_zero] at hal h0
  rw [h0] at hal
  revert hal; decide

/-- In `aarch64_va48` the projection is not a reader of the profile: it
holds a byte at the alias, past the profile's `top`. -/
theorem tbi_not_within : ¬ (tbi rd0).Within .aarch64_va48 := fun hu => by
  have h := hu (8 + 2 ^ 56) (Obj.encode o)[0]! (by decide)
  revert h; decide

/-- So no well-formed view of `aarch64_va48` has it as its reader. -/
theorem tbi_not_wf (V : AllocView) : ¬ V.WF .aarch64_va48 (tbi rd0) := fun h =>
  tbi_not_within h.within

/-- The reader of the heap without the alias is a reader of the profile. -/
theorem rd0_within : rd0.Within .aarch64_va48 := by
  intro x b hx
  simp only [rd0, readerOf] at hx
  split at hx
  · rename_i q hq
    have hp := List.find?_some hq
    have hm := List.mem_of_find?_eq_some hq
    simp only [decide_eq_true_eq] at hp
    simp only [List.mem_singleton] at hm
    subst hm
    have : (Obj.encode o).length = 16 := by decide
    simp only [this] at hp
    simp only [AddrProfile.aarch64_va48]; omega
  · simp at hx

/-- The zero-size reservation is within the profile: `mi_malloc(0)`
cannot reserve at `2 ^ 48` in `aarch64_va48` (before
`RuntimeEnv.Reserve`, its reserved arm took no grant, so it could). -/
theorem miMalloc_zero_not_high (E : RuntimeEnv .aarch64_va48) (rd rd' : ByteReader)
    (V' : AllocView) : ¬ MiMalloc E 0 (.ofHeap .empty) rd (.ok (2 ^ 48, V', rd')) := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨-, hr, -⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have := E.reserve_ok _ _ hr
    simp [AddrProfile.RangeOK, AddrProfile.aarch64_va48, miMallocExtent, Layout.miMinBlock] at this

/-- An allocation whose range crosses the profile's `top` is not
granted: in `x86_64_4level` no fresh block of 16 bytes starts 8 bytes
below `2 ^ 47`, whatever the environment. -/
theorem fresh_not_crossing (E : RuntimeEnv .x86_64_4level) (V : AllocView) :
    ¬ V.FreshBlock E 16 (2 ^ 47 - 8) := fun ⟨_, hf, _⟩ => by
  have := E.fresh_ok _ _ hf
  simp [AddrProfile.RangeOK, AddrProfile.x86_64_4level] at this

/-- An object at `2 ^ 50`, valid in `aarch64_va52`. -/
def hi : Nat := 2 ^ 50
def Vh : AllocView := ⟨.ofList [(hi, o)], [], [(hi, o.extent)]⟩

/-- The object at a high address is accepted by the wide profile. -/
theorem high_encodes : EncodesList .aarch64_va52 [(hi, o)] (readerOf [(hi, o)]) := by decide

/-- It is not `Packable`: the runtime's worklist encodes a base in 48
bits, whatever the profile. -/
theorem high_not_packable : ¬ Packable hi := by unfold Packable hi; decide

/-- It is allocator-backed in `Vh`, so of `DropStorage`'s conditions only
packability fails. -/
theorem high_allocBacked : AllocBacked Vh hi o := by
  simp [AllocBacked, Vh, o, boxObj]

/-- So a call whose entry reaches it is outside the domain: the storage
condition of a call's entry (`DropStorage`) fails of it, for its address
alone. (`DropPre` does not ask packability of a drop's root, which the
runtime never links into the worklist.) -/
theorem high_not_dropStorage : ¬ DropStorage Vh (· = hi) := fun h =>
  high_not_packable (h hi (.root rfl) o (by simp [Vh, LeanHeap.ofList, hi])
    (by decide)).2

end LeanObjectModelTests.AddressProfile
