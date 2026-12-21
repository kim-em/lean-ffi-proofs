/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Runtime

/-!
# The untagged-address premise

Addresses here are natural numbers, and every separation claim compares
them as such: `LeanHeap.Disjoint`, `AllocView.Apart`, `WritesOnly`,
`Agree` and `FootAgree` take two distinct addresses to be two distinct
bytes. The hardware need not. Linux on AArch64 enables Top Byte Ignore,
so a load or store ignores bits 56-63 of its address; x86-64 Linear
Address Masking, once a process enables it, ignores bits 57-62
(`LAM_U57`) or 48-62 (`LAM_U48`); and an address is taken modulo
`2 ^ 64`. Nothing in the definitions excludes a reader that holds a
byte at both `a` and an alias of it: `ObjAddrOK` bounds an object only
by `2 ^ 64`, so `Encodes` admits objects at `a` and `a + 2 ^ 56`, and
`AllocView.WF` holds when their bytes are equal, as aliased bytes are.
The contracts then claim that a write at `a` leaves the alias unchanged
(`RcUpdate.alias_unchanged`), which is false of the hardware.

So the adapter's projection (the reader, `LeanObjectModel.Runtime`'s
module docstring) must be untagged: docs/TRUST.md, *the
untagged-address premise*. Each address at which a reader holds a byte
names a memory byte of its own, so the reader holds bytes only at user
addresses the hardware uses as they are, below `untaggedBound`
(`2 ^ 48`): with bits 48-63 clear, no two of them differ only in bits
the hardware ignores (TBI, either LAM mode, or past `2 ^ 64`), and the
non-canonical range of x86-64 (from `2 ^ 47`) is not readable, so not in
the projection. `ByteReader.Untagged` is the part of the premise that
can be stated over a reader. It is the bound the runtime already
assumes of every object it frees (`Packable`, object.cpp's 48-bit
deletion worklist).

What it gives (proved here): every object of an encoded heap is at a
packable address, with its first word below the bound
(`ByteReader.Untagged.packable`); and a write inside the bound, a count
update in particular, keeps the reader untagged
(`ByteReader.Untagged.writesOnly`, `ByteReader.Untagged.rcUpdate`). The
allocation contracts bound a block only by `2 ^ 64` (`ObjAddrOK`); that
its bytes are below `untaggedBound` is the premise's, for the adapter's
`RuntimeEnv.Fresh` to discharge.
-/

@[expose] public section

namespace LeanObjectModel

/-- The bound below which an untagged reader's addresses lie: `2 ^ 48`,
below every address bit that AArch64's Top Byte Ignore (56-63) or x86-64's
Linear Address Masking (57-62 or 48-62) ignores, and the bound of
`Packable`. -/
def untaggedBound : Nat := 2 ^ 48

/-- The untagged-address premise, over a reader: it holds bytes only
below `untaggedBound`. -/
def ByteReader.Untagged (rd : ByteReader) : Prop :=
  ∀ x b, rd x = some b → x < untaggedBound

/-- The frame claim that an untagged reader makes safe: a count update
at `a` leaves the byte at `a + 2 ^ 56` unchanged. On AArch64 with Top
Byte Ignore that byte is `a`'s own, so the claim is false of a reader
holding bytes at both. -/
theorem RcUpdate.alias_unchanged {f : Int → Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : RcUpdate f a V rd V' rd') : rd' (a + 2 ^ 56) = rd (a + 2 ^ 56) := by
  obtain ⟨_, _, _, hw, _⟩ := h
  exact hw _ (Or.inr (by omega))

/-- Every object of a heap an untagged reader encodes is at a packable
address, with its header word below `untaggedBound`. -/
theorem ByteReader.Untagged.packable {rd : ByteReader} {H : LeanHeap} (hu : rd.Untagged)
    (hE : Encodes H rd) {a : Nat} {o : Obj} (h : H a = some o) :
    Packable a ∧ a + 8 ≤ untaggedBound := by
  obtain ⟨⟨_, hal, _⟩, _, hhdr, _⟩ := hE.objAt h
  have h0 := hu _ _ (by simpa using hhdr 0 (by simp [hdrBytes_length]))
  simp only [untaggedBound] at h0 ⊢
  exact ⟨h0, by omega⟩

/-- A write inside `untaggedBound` keeps a reader untagged. -/
theorem ByteReader.Untagged.writesOnly {rd rd' : ByteReader} {p n : Nat} (hu : rd.Untagged)
    (hw : WritesOnly rd rd' p n) (hn : p + n ≤ untaggedBound) : rd'.Untagged := by
  intro x b hx
  by_cases hin : p ≤ x ∧ x < p + n
  · omega
  · exact hu x b (by rw [← hw x (by omega)]; exact hx)

/-- A count update of an encoded object keeps a reader untagged. -/
theorem ByteReader.Untagged.rcUpdate {f : Int → Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hu : rd.Untagged) (hE : Encodes V.heap rd)
    (h : RcUpdate f a V rd V' rd') : rd'.Untagged := by
  obtain ⟨o, ho, _, hw, _⟩ := h
  exact hu.writesOnly hw (by have := (hu.packable hE ho).2; omega)

end LeanObjectModel
