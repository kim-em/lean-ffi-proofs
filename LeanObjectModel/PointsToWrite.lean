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
which the write replaces. The bytes outside the span are `WritesOnly`'s.

That the write keeps the facts at other words (`exclusive_frame`,
`exclusive_frame_borrowed`) is a heap-level matter, for the caller to
state with the heap the new view encodes.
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

end LeanObjectModel
