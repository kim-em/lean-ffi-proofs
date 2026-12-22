/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.PointsTo

/-!
# Writing a `ByteArray`'s data in place

An in-place update of a `ByteArray` at `p` (an `@[asm_extern]` routine
that checks `m_rc == 1` and writes the data) changes only the data
bytes, `[p + 24, p + 24 + r.size)`. `ValueAt.byteArray_write` says the
new view holds the new bytes as a `ByteArray` of the same size at `p`:
`p ⇝[A; view] r` reads `m_size`, outside the written span, and the data,
which the write replaces. `WritesOnly` gives the bytes outside the span.

The write keeps the values at the other words, at the same level:
`ValueAt.frame_exclusive` for a write inside the extent of an exclusive
object `p` the caller holds a reference to, from the memory `rd` that
encodes the heap (`Encodes`, the call's entry state), and
`ValueAt.frame_borrowed` for every word passed borrowed to a call with
the right to mutate `p`, under `BorrowKept`. `IsByteArray.data_in_extent`
puts a `ByteArray`'s data inside its extent. These are the view-level
forms of `exclusive_frame` and `exclusive_frame_borrowed`: the heap is
unchanged, and only bytes of `p`'s extent are written.

Only writes that keep the size are covered: `ValueAt` carries no
`m_capacity`, so a growth within capacity is not expressible here.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {view view' : ByteReader} {p : Nat}

/-- A write of the data of the `ByteArray` at `p`, keeping its size: a
view that agrees with `view` outside the data span
`[p + 24, p + 24 + r.size)` and holds the bytes of `r'` there, with
`r'.size = r.size`, holds `r'` at `p`. -/
theorem ValueAt.byteArray_write_of_size {r r' : ByteArray} (h : p ⇝[A; view] r)
    (hw : WritesOnly view view' (p + Layout.sarrayDataOff) r.size)
    (hd : BytesAt view' (p + Layout.sarrayDataOff) r'.data.toList) (hsz : r'.size = r.size) :
    p ⇝[A; view'] r' := by
  refine ValueAt.byteArray_ofView (hsz ▸ h.byteArray_addr) (fun i hi => ?_) hd
  have hi8 : i < 8 := by simpa using hi
  have e := h.byteArray_size i (by simpa using hi8)
  rw [hw _ (.inl (by simp [Layout.offSize, Layout.sarrayDataOff]; omega)), hsz]
  exact e

/-- `ValueAt.byteArray_write_of_size` for the bytes as a list: a view that
agrees with `view` outside `[p + 24, p + 24 + r.size)` and holds there
`r.size` bytes `bs` holds `⟨bs.toArray⟩` at `p`. -/
theorem ValueAt.byteArray_write {r : ByteArray} {bs : List UInt8} (h : p ⇝[A; view] r)
    (hw : WritesOnly view view' (p + Layout.sarrayDataOff) r.size)
    (hd : BytesAt view' (p + Layout.sarrayDataOff) bs) (hlen : bs.length = r.size) :
    p ⇝[A; view'] (⟨bs.toArray⟩ : ByteArray) :=
  h.byteArray_write_of_size hw hd (by rw [← hlen]; rfl)

/-- A stable edge to an object is a reference to it: an object is at an
aligned address, so not a tagged scalar. -/
theorem ObjBody.mem_refs_of_stable {b : ObjBody} {f : Nat} (hf : f ∈ b.stableFields)
    (hns : ¬ IsScalar f) : f ∈ b.refs := by
  cases b with
  | ctor objs sc => exact ctor_refs_of_field hf hns
  | array cap elems => exact array_refs_of_field hf hns
  | _ => simp [ObjBody.stableFields] at hf

/-- `exclusive_frame` at the level of values: from the memory `rd` that
encodes `H`, a write inside the extent of an exclusive object `p` the
caller holds a reference to (`Uniq`, `Ref`, under `RCSound`) keeps the
value at every other word `w`. Nothing refers to `p`, so no object
reachable from `w` is `p`, and the objects are disjoint. -/
theorem ValueAt.frame_exclusive {α : Type} [LeanRepr α] {H : LeanHeap} {rd : ByteReader}
    {ext : Nat → Nat} {w q n : Nat} {x : α} (hE : Encodes A H rd) (hS : RCSound H ext)
    (hu : Uniq H p) (hr : Ref ext p) (hw : w ≠ p)
    (hin : ∀ o, H p = some o → p ≤ q ∧ q + n ≤ p + o.extent)
    (hW : WritesOnly rd view' q n) (hx : LeanRepr.boxed H x w) : w ⇝[A; view'] x := by
  have hno := (hu.sole hS hr).2
  obtain ⟨op, hop, -⟩ := hu
  have hns : ¬ IsScalar p := by
    have := (hE.objAt hop).1.2.1; unfold IsScalar; omega
  refine ⟨H, ⟨rd, hE, fun a o ha hao s hs => ?_⟩, hx⟩
  have hap : a ≠ p := by
    intro e
    cases ha with
    | root h => exact hw (h.symm.trans e)
    | step _ hc hb => exact hno _ _ hc (ObjBody.mem_refs_of_stable (e ▸ hb) hns)
  have hag : Agree rd view' a o.extent := fun y h1 h2 => hW y (by
    have := hin op hop
    rcases hE.2.2 a p o op hao hop hap with h | h <;> omega)
  exact ((hE.objAt hao).footAt s hs).agree (((hE.objAt hao).frame hag).footAt s hs)

/-- `exclusive_frame_borrowed` at the level of values: under
`BorrowKept`, a write inside the extent of the exclusive `p` the call
has the right to mutate keeps the value at every word passed borrowed. -/
theorem ValueAt.frame_borrowed {α : Type} [LeanRepr α] {H : LeanHeap} {rd : ByteReader}
    {ext : Nat → Nat} {own : List Own} {args : List AbiVal} {w q n : Nat} {x : α}
    (hE : Encodes A H rd) (hS : RCSound H ext) (hu : Uniq H p)
    (hown : RightToMutate own args p) (hext : ∀ q, ownedRefs own args q ≤ ext q)
    (hk : BorrowKept H own args) (hb : BorrowedArg own args w)
    (hin : ∀ o, H p = some o → p ≤ q ∧ q + n ≤ p + o.extent)
    (hW : WritesOnly rd view' q n) (hx : LeanRepr.boxed H x w) : w ⇝[A; view'] x :=
  ValueAt.frame_exclusive hE hS hu (Nat.le_trans hown (hext p)) (hb.ne_of_uniq hu hk hown) hin hW hx

/-- A `ByteArray`'s data, `[p + 24, p + 24 + r.size)`, is inside its
object's extent. -/
theorem IsByteArray.data_in_extent {H : LeanHeap} {rd : ByteReader} {r : ByteArray}
    (hE : Encodes A H rd) (h : IsByteArray H p r) :
    ∀ o, H p = some o →
      p ≤ p + Layout.sarrayDataOff ∧ p + Layout.sarrayDataOff + r.size ≤ p + o.extent := by
  intro o ho
  obtain ⟨-, hdr, cap, hp, -, he⟩ := h
  rw [hp] at ho; cases ho
  have hwf := (hE.objAt hp).2.1
  simp only [Obj.WF] at hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, hle⟩ := hwf
  simp only [Obj.extent, he, Nat.one_mul] at hle ⊢
  have : r.size = r.data.toList.length := by rw [Array.length_toList]; rfl
  omega

end LeanObjectModel
