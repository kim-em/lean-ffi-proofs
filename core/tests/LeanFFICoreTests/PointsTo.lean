/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanFFICore

/-! Tests of `p ⇝[view] x` (`LeanFFICore.PointsTo`): the assertion over
views that hold only footprints, its read lemmas, uniqueness and
converse, and the definition `asm_extern` writes with it. -/

namespace LeanFFICoreTests.PointsTo

open LeanFFI

/-- A reader that holds the given spans and nothing else. -/
def viewOf (spans : List (Nat × List UInt8)) : ByteReader := fun x =>
  spans.findSome? fun s => if s.1 ≤ x then s.2[x - s.1]? else none

/-- The shape `asm_extern` uses, over some reader of its memory. -/
def ByteArrayAt (rd : ByteReader) (p : Nat) (b : ByteArray) : Prop := p ⇝[rd] b

/-- The notation is `ValueAt`, and the type is the value's. -/
example (rd : ByteReader) (p : Nat) (b : ByteArray) : (p ⇝[rd] b) = ValueAt rd p b := rfl
example (rd : ByteReader) (p : Nat) : (p + 8 ⇝[rd] (7 : UInt64)) = ValueAt rd (p + 8) (7 : UInt64) :=
  rfl
example (rd : ByteReader) (p q : Nat) (b : ByteArray) (s : String) :
    (p ⇝[rd] b ∧ q ⇝[rd] s) = (ValueAt rd p b ∧ ValueAt rd q s) := rfl

/-! ## A `ByteArray` -/

def bytesView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, [1, 2, 3])]

theorem bytes_at : ByteArrayAt bytesView 0x40 ⟨#[1, 2, 3]⟩ :=
  ValueAt.byteArray_ofView (by decide) (by decide) (by decide)

example : WordAt bytesView (0x40 + Layout.offSize) 3 := bytes_at.byteArray_size

example : bytesView (0x40 + Layout.sarrayDataOff + 2) = some 3 :=
  bytes_at.byteArray_get (i := 2) (by decide)

example : (0x40 : Nat) ≠ 0 ∧ 0x40 % 8 = 0 :=
  ⟨bytes_at.byteArray_addr.ne_zero, bytes_at.byteArray_addr.aligned⟩

/-- `simp` closes the footprint facts from the assertion. The address
facts do not mention the view, so they are not `@[simp]`: give them. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[view] b) :
    WordAt view (p + Layout.offSize) b.size ∧ ObjAddrOK p (Layout.sarrayDataOff + b.size) := by
  simp [h, h.byteArray_addr]

/-- The view determines the value. -/
example {b : ByteArray} (h : 0x40 ⇝[bytesView] b) : b = ⟨#[1, 2, 3]⟩ :=
  h.byteArray_unique bytes_at

/-- A view that also holds a header byte still holds it. -/
example : 0x40 ⇝[fun x => if x = 0x40 then some 1 else bytesView x] (⟨#[1, 2, 3]⟩ : ByteArray) :=
  bytes_at.mono fun x b h => by
    have : x ≠ 0x40 := by rintro rfl; simp [bytesView, viewOf] at h
    simp [this, h]

/-! ## A `String`, without its NUL -/

def strView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, leBytes 8 2), (0x60, [104, 105])]

theorem str_at : 0x40 ⇝[strView] "hi" :=
  ValueAt.string_ofView (by decide) (by decide) (by decide) (by decide)

example : WordAt strView (0x40 + Layout.offLength) "hi".length := str_at.string_length
example : WordAt strView (0x40 + Layout.offSize) ("hi".toUTF8.size + 1) := str_at.string_size
example : strView (0x40 + Layout.stringDataOff + 1) = some ("hi".toUTF8[1]'(by decide)) :=
  str_at.string_get (by decide)

/-- With a symbolic string, `simp [h]` closes the read facts, in simp's
normal form (`utf8ByteSize`, `toByteArray`) or as stated. -/
example {view : ByteReader} {p : Nat} {s : String} (h : p ⇝[view] s) :
    WordAt view (p + Layout.offSize) (s.toUTF8.size + 1) ∧
      WordAt view (p + Layout.offLength) s.length ∧
      BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList := by
  simp [h]

/-- The facts read back rebuild the assertion (`string_addr_nul` gives
the bound with the NUL that the converse needs). -/
example {view : ByteReader} {p : Nat} {s : String} (h : p ⇝[view] s) : p ⇝[view] s :=
  ValueAt.string_ofView h.string_addr_nul h.string_size h.string_length h.string_bytes

/-- Likewise for the other types. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[view] b) : p ⇝[view] b :=
  ValueAt.byteArray_ofView h.byteArray_addr h.byteArray_size h.byteArray_bytes

example {view : ByteReader} {p : Nat} {a : FloatArray} {xs : Array UInt64} {x : UInt64}
    (ha : p ⇝[view] a) (hx : p ⇝[view] xs) (hu : p ⇝[view] x) :
    WordAt view (p + Layout.offSize) a.data.size ∧ WordAt view (p + Layout.offSize) xs.size ∧
      WordAt view (p + Layout.ctorObjsOff) x.toNat := by
  simp [ha, hx, hu]

/-- Through a wrapper such as `ByteArrayAt`, apply the lemmas directly,
or unfold the wrapper first for `simp`. -/
example {rd : ByteReader} {p : Nat} {b : ByteArray} (h : ByteArrayAt rd p b) :
    WordAt rd (p + Layout.offSize) b.size := h.byteArray_size

example {rd : ByteReader} {p : Nat} {b : ByteArray} (h : ByteArrayAt rd p b) :
    WordAt rd (p + Layout.offSize) b.size := by
  simp only [ByteArrayAt] at h; simp [h]

/-! ## An `Array UInt64` whose two elements share one box -/

def arrView : ByteReader :=
  viewOf [(0x48, leBytes 8 2), (0x58, leBytes 8 0x80), (0x60, leBytes 8 0x80), (0x88, leBytes 8 7)]

theorem arr_at : 0x40 ⇝[arrView] #[(7 : UInt64), 7] :=
  ValueAt.arrayUInt64_ofView [0x80, 0x80] rfl (by decide) (by decide) (by decide)
    (fun i hw _ => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hw; omega
      all_goals decide +revert)
    (fun i j hi hj hne => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
      all_goals exact absurd rfl hne)
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
      all_goals decide +revert)

/-- Element 1's word is the box at `0x80`, whose payload is the element. -/
example : ObjAddrOK 0x80 16 ∧ WordAt arrView (0x80 + Layout.ctorObjsOff) 7 :=
  arr_at.arrayUInt64_of_word (i := 1) (by decide) (by decide) (by decide)

/-- Two elements sharing a box are equal, in any `Array UInt64` this view
holds. -/
example {xs : Array UInt64} (h : 0x40 ⇝[arrView] xs) (h1 : 1 < xs.size) : xs[0] = xs[1] :=
  h.array_eq_of_word viewUnique_uint64 (w := 0x80) (by omega) h1 (by decide) (by decide)
    (by decide)

example {xs : Array UInt64} (h : 0x40 ⇝[arrView] xs) : xs = #[7, 7] :=
  h.arrayUInt64_unique arr_at

/-! ## Boxes -/

def boxView : ByteReader := viewOf [(0x88, leBytes 8 0x3FF8000000000000)]

theorem uint64_at : 0x80 ⇝[boxView] (0x3FF8000000000000 : UInt64) :=
  ValueAt.uint64_ofView (by decide) (by decide)

theorem float_at : 0x80 ⇝[boxView] Float.ofBits 0x3FF8000000000000 :=
  ValueAt.float_ofView 0x3FF8000000000000 rfl (by decide) (by decide)

example : ObjAddrOK 0x80 16 := float_at.float_addr

/-- The same bytes read as either box. -/
example {x : Float} (h : 0x80 ⇝[boxView] x) : x = Float.ofBits 0x3FF8000000000000 :=
  h.float_unique float_at

example {x : UInt64} (h : 0x80 ⇝[boxView] x) : x = 0x3FF8000000000000 :=
  h.uint64_of_word (n := 0x3FF8000000000000) (by decide) (by decide)

/-- An unboxed scalar's assertion is the tagged word alone. -/
example (view : ByteReader) : 0x0F ⇝[view] (7 : UInt8) := by simp [box]
example (view : ByteReader) : 0x0F ⇝[view] (7 : Int8) := by simp only [valueAt_int8]; decide
example (view : ByteReader) : 1 ⇝[view] () := by simp [box]

/-- With literal offsets, the read lemmas apply as terms. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[view] b) {i : Nat}
    (hi : i < b.size) : view (p + 24 + i) = some b[i] := h.byteArray_get hi

end LeanFFICoreTests.PointsTo
