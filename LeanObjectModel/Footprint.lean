/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Objects

/-!
# Footprint lemmas

From `Encodes A H rd` and a representation fact, the bytes of the object's
read-only footprint (PLAN.md, *Footprint lemmas, for asm_extern*). These
are stated over the byte reader only, with no Kraken import. They are
the shape of `asm_extern`'s `leanByteArray`, `leanFloatArray` and
`leanString` (`AsmExtern/ABI/Object.lean`): the object's address
conditions, `m_size` at `p + 8`, `m_length` at `p + 24` for a string,
and the data. The header (in particular `m_rc`) and `m_capacity` are not
part of the footprint. The lemmas that name `asm_extern`'s own
predicates belong in `asm_extern`.

Only this direction holds without more: the converse needs a premise that
the whole object is valid. `LeanObjectModel.View` restates these lemmas from
`EncodesView`, a view that holds only the footprints, and has the
converse.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

variable {H : LeanHeap} {rd : ByteReader} {p : Nat}

/-- The footprint of a `ByteArray`: `m_size` and the bytes. -/
theorem IsByteArray.footprint {x : ByteArray} (hE : Encodes A H rd) (h : IsByteArray H p x) :
    ObjAddrOK A p (Layout.sarrayDataOff + x.size) ∧ WordAt rd (p + Layout.offSize) x.size ∧
      BytesAt rd (p + Layout.sarrayDataOff) x.data.toList := by
  obtain ⟨-, hdr, cap, hH, _, he⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, hwf, _, hsz, _, hdata⟩ := hE.objAt hH
  simp only [Obj.WF] at hwf
  have hle := hwf.2.2.2.2.2.2.2.2.2
  simp only [Obj.extent, he, Nat.one_mul] at hext hle
  have hs : x.size = x.data.toList.length := by rw [Array.length_toList]; rfl
  simp only [he, Nat.div_one] at hsz
  refine ⟨⟨h0, h8, ?_⟩, ?_, hdata⟩
  · have hext' : p + (24 + cap) ≤ A.top := hext
    show p + (24 + x.size) ≤ A.top; omega
  · rwa [hs]

/-- The footprint of a `FloatArray`: `m_size`, and one binary64
encoding of each element. -/
theorem IsFloatArray.footprint {x : FloatArray} (hE : Encodes A H rd) (h : IsFloatArray H p x) :
    ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
      ObjAddrOK A p (Layout.sarrayDataOff + 8 * ws.length) ∧
      WordAt rd (p + Layout.offSize) ws.length ∧
      BytesAt rd (p + Layout.sarrayDataOff) (wordBytes (ws.map UInt64.toNat)) := by
  obtain ⟨-, hdr, cap, ws, hws, hH, _, he⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, hwf, _, hsz, _, hdata⟩ := hE.objAt hH
  simp only [Obj.WF] at hwf
  have hle := hwf.2.2.2.2.2.2.2.2.2
  simp only [Obj.extent, he, wordBytes_length, List.length_map] at hext hle hsz
  refine ⟨ws, hws, ⟨h0, h8, ?_⟩, ?_, hdata⟩
  · have hext' : p + (24 + 8 * cap) ≤ A.top := hext
    show p + (24 + 8 * ws.length) ≤ A.top; omega
  · rwa [Nat.mul_div_cancel_left _ (by decide)] at hsz

/-- The footprint of a `String`: `m_size` (the bytes and the NUL),
`m_length` (the number of characters) and the UTF-8 bytes, without the
NUL. -/
theorem IsString.footprint {s : String} (hE : Encodes A H rd) (h : IsString H p s) :
    ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size) ∧
      WordAt rd (p + Layout.offSize) (s.toUTF8.size + 1) ∧
      WordAt rd (p + Layout.offLength) s.length ∧
      BytesAt rd (p + Layout.stringDataOff) s.toUTF8.data.toList := by
  obtain ⟨-, hdr, cap, hH, _⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, hwf, _, hsz, _, hlen, hdata⟩ := hE.objAt hH
  simp only [Obj.WF] at hwf
  have hle := hwf.2.2.2.2.2.2.2.1
  simp only [Obj.extent] at hext
  have hs : s.toUTF8.size = s.toUTF8.data.toList.length := by rw [Array.length_toList]; rfl
  refine ⟨⟨h0, h8, ?_⟩, ?_, hlen, (BytesAt.append.mp hdata).1⟩
  · have hext' : p + (32 + cap) ≤ A.top := hext
    show p + (32 + s.toUTF8.size) ≤ A.top; omega
  · rwa [hs]

/-- The immediate footprint of an `Array α`: `m_size` and the element
words, each of which represents its element in `H`. The bytes of boxed
elements (`UInt64`, `Float`) are in `LeanObjectModel.View`
(`IsArray.footprintView_uint64`, `IsArray.footprintView_float`). -/
theorem IsArray.footprint {α : Type} [LeanRepr α] {xs : Array α} (hE : Encodes A H rd)
    (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt rd (p + Layout.offSize) xs.size ∧ WordsAt rd (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), LeanRepr.boxed H xs[i] ws[i] := by
  obtain ⟨-, hdr, cap, ws, hH, _, hlen, hel⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, hwf, _, hsz, _, hdata⟩ := hE.objAt hH
  simp only [Obj.WF] at hwf
  have hle := hwf.2.2.2.2.2.2.2
  simp only [Obj.extent] at hext
  refine ⟨ws, hlen, ⟨h0, h8, ?_⟩, hlen ▸ hsz, hdata, hel⟩
  have hext' : p + (24 + 8 * cap) ≤ A.top := hext
  show p + (24 + 8 * xs.size) ≤ A.top; omega

end LeanObjectModel
