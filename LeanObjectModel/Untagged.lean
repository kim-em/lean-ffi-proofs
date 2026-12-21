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

So the adapter's projection must be untagged: docs/TRUST.md, *the
untagged-address premise*. One address interpretation covers the
readers the adapter supplies and every range the state tracks, a
contract reserves or `Fresh` grants, the bytes a reader omits
included: each address names a memory byte of its own, no two
addresses name the same byte (no two mappings of one backing store),
and the ranges
the state tracks and the storage the adapter grants lie below
`untaggedBound` (`2 ^ 48`). Below it no two addresses differ only in
bits the hardware ignores (TBI, either LAM mode, or past `2 ^ 64`). The
parts of the premise that can be stated over the model:
- `ByteReader.Untagged`: a reader holds bytes only below the bound (the
  state's reader, and a view an extern reads through; `EncodesView`'s
  witness reader is existential and constrains nothing outside the
  view's footprints, so it is not bounded);
- `AllocView.Untagged`: every object's extent, pending block and
  allocator block ends at or below the bound;
- `RuntimeEnv.Untagged`: so does every range `RuntimeEnv.Fresh` grants,
  which bounds the allocation contracts' blocks and the scratch storage
  of the big-number contracts (`Scratch`), and every range
  `RuntimeEnv.Reserve` grants, which bounds a zero-size `mi_malloc`'s
  reservation (`AllocView.Untagged.miMalloc`).
A further obligation of the adapter's, not stated here: the reader
holds bytes only at addresses that are mapped and readable, and every
range the state tracks or a contract returns (objects, pending and
reserved blocks, allocator blocks) is real storage at canonical
addresses under the active addressing mode, whether or not the reader
exposes its bytes; so none is at x86-64's non-canonical addresses (from
`2 ^ 47` under four-level paging, and under five-level paging from
`2 ^ 56`, or from `2 ^ 47` with `LAM_U48` enabled). The lemmas below
preserve the numeric predicates only; they discharge none of these
obligations.

The bound is that of `Packable`, which the model already asks of every
object a drop may free; it is stronger than what `object.cpp`'s 48-bit
deletion worklist needs, since not every freed address is stored in a
link.

What it gives (proved here): every object of a heap an untagged reader
encodes is at a packable address, with its header word below the bound
(`ByteReader.Untagged.packable`); a write inside the bound, a count
update in particular, keeps the reader untagged
(`ByteReader.Untagged.writesOnly`, `ByteReader.Untagged.rcUpdate`); and
an allocation under an untagged environment, a reservation below the
bound and a count update keep the view untagged
(`AllocView.Untagged.allocated`, `AllocView.Untagged.reserved`,
`AllocView.Untagged.rcUpdate`).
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

/-- The untagged-address premise, over an allocation view: every
object's extent, pending block and allocator block ends at or below
`untaggedBound`. -/
def AllocView.Untagged (V : AllocView) : Prop :=
  (∀ a o, V.heap a = some o → a + o.extent ≤ untaggedBound) ∧
  (∀ b ∈ V.pending, b.1 + b.2 ≤ untaggedBound) ∧ ∀ b ∈ V.blocks, b.1 + b.2 ≤ untaggedBound

/-- The untagged-address premise, over the adapter's storage: every
range it grants, fresh or reserved, ends at or below `untaggedBound`. -/
def RuntimeEnv.Untagged (E : RuntimeEnv) : Prop :=
  (∀ p n, E.Fresh p n → p + n ≤ untaggedBound) ∧ ∀ p n, E.Reserve p n → p + n ≤ untaggedBound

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

/-- A reservation below the bound keeps the view untagged. -/
theorem AllocView.Untagged.reserved {V V' : AllocView} {rd rd' : ByteReader} {n p : Nat}
    (hu : V.Untagged) (h : V.Reserved rd n p V' rd') (hn : p + n ≤ untaggedBound) : V'.Untagged := by
  obtain ⟨-, -, -, rfl, -⟩ := h
  obtain ⟨hH, hP, hB⟩ := hu
  refine ⟨hH, fun b hb => ?_, hB⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hn
  · exact hP b hb

/-- An allocation under an untagged environment keeps the view and the
reader untagged. -/
theorem AllocView.Untagged.allocated {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {n p : Nat} (hE : E.Untagged) (hu : V.Untagged) (h : V.Allocated E rd n p V' rd') :
    V'.Untagged ∧ (rd.Untagged → rd'.Untagged) := by
  obtain ⟨hn, hf, hok, hap, hV', hw⟩ := h
  have hb := hE.1 p n hf
  exact ⟨hu.reserved ⟨hn, hok, hap, hV', hw⟩ hb, fun hr => hr.writesOnly hw hb⟩

/-- A count update keeps the view untagged: the extents do not change. -/
theorem AllocView.Untagged.rcUpdate {f : Int → Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hu : V.Untagged) (h : RcUpdate f a V rd V' rd') : V'.Untagged := by
  obtain ⟨o, ho, rfl, -, -⟩ := h
  obtain ⟨hH, hP, hB⟩ := hu
  refine ⟨fun c oc hc => ?_, hP, hB⟩
  simp only [LeanHeap.setRc] at hc
  split at hc
  · subst_vars
    rw [ho] at hc
    obtain rfl := (Option.some.inj hc).symm
    have := hH _ _ ho
    obtain ⟨hd, b⟩ := o
    cases b <;> simpa [Obj.extent, ObjHdr.elemSize] using this
  · exact hH c oc hc

/-- `mi_malloc` under an untagged environment keeps the view untagged,
its zero-size reservation included (which takes `E.Reserve`, not
`E.Fresh`). -/
theorem AllocView.Untagged.miMalloc {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {sz p : Nat} (hE : E.Untagged) (hu : V.Untagged) (h : MiMalloc E sz V rd (.ok (p, V', rd'))) :
    V'.Untagged := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, h⟩ | ⟨-, hr, h⟩
  · exact hu
  · exact (hu.allocated hE h).1
  · exact hu.reserved h (hE.2 _ _ hr)

end LeanObjectModel
