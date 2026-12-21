/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanObjectModel

/-! Tests of `p ⇝[A; view] x` (`LeanObjectModel.PointsTo`): the assertion over
views that hold only footprints, its read lemmas, uniqueness and
converse, and the definition `asm_extern` writes with it. -/

namespace LeanObjectModelTests.PointsTo

open LeanObjectModel

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-- A reader that holds the given spans and nothing else. -/
def viewOf (spans : List (Nat × List UInt8)) : ByteReader := fun x =>
  spans.findSome? fun s => if s.1 ≤ x then s.2[x - s.1]? else none

/-- The shape `asm_extern` uses, over some reader of its memory. -/
def ByteArrayAt (rd : ByteReader) (p : Nat) (b : ByteArray) : Prop := p ⇝[A; rd] b

/-- The notation is `ValueAt`, and the type is the value's. -/
example (rd : ByteReader) (p : Nat) (b : ByteArray) : (p ⇝[A; rd] b) = ValueAt A rd p b := rfl
example (rd : ByteReader) (p : Nat) : (p + 8 ⇝[A; rd] (7 : UInt64)) = ValueAt A rd (p + 8) (7 : UInt64) :=
  rfl
example (rd : ByteReader) (p q : Nat) (b : ByteArray) (s : String) :
    (p ⇝[A; rd] b ∧ q ⇝[A; rd] s) = (ValueAt A rd p b ∧ ValueAt A rd q s) := rfl

/-! ## A `ByteArray` -/

def bytesView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, [1, 2, 3])]

theorem bytes_at : ByteArrayAt bytesView 0x40 ⟨#[1, 2, 3]⟩ :=
  ValueAt.byteArray_ofView (by decide) (by decide) (by decide)

example : WordAt bytesView (0x40 + Layout.offSize) 3 := bytes_at.byteArray_size

example : bytesView (0x40 + Layout.sarrayDataOff + 2) = some 3 :=
  bytes_at.byteArray_get (i := 2) (by decide)

example : (0x40 : Nat) ≠ 0 ∧ 0x40 % 8 = 0 :=
  ⟨bytes_at.byteArray_addr.ne_zero, bytes_at.byteArray_addr.aligned⟩

/-- The read lemmas give the footprint facts from the assertion. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[A; view] b) :
    WordAt view (p + Layout.offSize) b.size ∧ ObjAddrOK A p (Layout.sarrayDataOff + b.size) :=
  ⟨h.byteArray_size, h.byteArray_addr⟩

/-- Their profile appears only in the hypothesis, so without a profile in
scope `simp [h]` does not use them (the side condition `p ⇝[?A; view] b`
has a metavariable); `simp (disch := assumption)` does. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[A; view] b) :
    WordAt view (p + Layout.offSize) b.size := by
  fail_if_success simp [h]
  simp (disch := assumption)

section InScope

/-- With the profile in scope (`AddrProfile.InScope`), `simp [h]` uses the
read lemmas' `simp` forms. -/
local instance : AddrProfile.InScope A := ⟨⟩

example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[A; view] b) :
    WordAt view (p + Layout.offSize) b.size ∧ BytesAt view (p + Layout.sarrayDataOff) b.data.toList := by
  simp [h]

example {view : ByteReader} {p : Nat} {s : String} (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offSize) (s.utf8ByteSize + 1) ∧ WordAt view (p + Layout.offLength) s.length ∧
      BytesAt view (p + Layout.stringDataOff) s.toByteArray.data.toList := by
  simp [h]

example {view : ByteReader} {p q r : Nat} {a : FloatArray} {xs : Array Nat} {x : UInt64}
    (ha : p ⇝[A; view] a) (hx : q ⇝[A; view] xs) (hu : r ⇝[A; view] x) :
    WordAt view (p + Layout.offSize) a.data.size ∧ WordAt view (q + Layout.offSize) xs.size ∧
      WordAt view (r + Layout.ctorObjsOff) x.toNat := by
  simp [ha, hx, hu]

example {view : ByteReader} {p q r : Nat} {u : USize} {i : Int64} {j : ISize}
    (hu : p ⇝[A; view] u) (hi : q ⇝[A; view] i) (hj : r ⇝[A; view] j) :
    WordAt view (p + Layout.ctorObjsOff) u.toNat ∧ WordAt view (q + Layout.ctorObjsOff) i.toUInt64.toNat ∧
      WordAt view (r + Layout.ctorObjsOff) j.toUSize.toNat := by
  simp [hu, hi, hj]

/-- For a profile variable too: as an instance argument, or inside the
proof. -/
example {B : AddrProfile} [AddrProfile.InScope B] {view : ByteReader} {p : Nat} {b : ByteArray}
    (h : p ⇝[B; view] b) : WordAt view (p + Layout.offSize) b.size := by
  simp [h]

example {B : AddrProfile} {view : ByteReader} {p : Nat} {b : ByteArray}
    (h : p ⇝[B; view] b) : WordAt view (p + Layout.offSize) b.size := by
  letI : AddrProfile.InScope B := ⟨⟩
  simp [h]

end InScope

/-- The view determines the value. -/
example {b : ByteArray} (h : 0x40 ⇝[A; bytesView] b) : b = ⟨#[1, 2, 3]⟩ :=
  h.byteArray_unique bytes_at

/-- A view that also holds a header byte still holds it. -/
example : 0x40 ⇝[A; fun x => if x = 0x40 then some 1 else bytesView x] (⟨#[1, 2, 3]⟩ : ByteArray) :=
  bytes_at.mono fun x b h => by
    have : x ≠ 0x40 := by rintro rfl; simp [bytesView, viewOf] at h
    simp [this, h]

/-! ## A `String`, without its NUL -/

def strView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, leBytes 8 2), (0x60, [104, 105])]

theorem str_at : 0x40 ⇝[A; strView] "hi" :=
  ValueAt.string_ofView (by decide) (by decide) (by decide) (by decide)

example : WordAt strView (0x40 + Layout.offLength) "hi".length := str_at.string_length
example : WordAt strView (0x40 + Layout.offSize) ("hi".toUTF8.size + 1) := str_at.string_size
example : strView (0x40 + Layout.stringDataOff + 1) = some ("hi".toUTF8[1]'(by decide)) :=
  str_at.string_get (by decide)

/-- With a symbolic string, the read lemmas give the read facts. -/
example {view : ByteReader} {p : Nat} {s : String} (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offSize) (s.toUTF8.size + 1) ∧
      WordAt view (p + Layout.offLength) s.length ∧
      BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList :=
  ⟨h.string_size, h.string_length, h.string_bytes⟩

/-- The facts read back rebuild the assertion (`string_addr_nul` gives
the bound with the NUL that the converse needs). -/
example {view : ByteReader} {p : Nat} {s : String} (h : p ⇝[A; view] s) : p ⇝[A; view] s :=
  ValueAt.string_ofView h.string_addr_nul h.string_size h.string_length h.string_bytes

/-- Likewise for the other types. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[A; view] b) : p ⇝[A; view] b :=
  ValueAt.byteArray_ofView h.byteArray_addr h.byteArray_size h.byteArray_bytes

example {view : ByteReader} {p : Nat} {a : FloatArray} {xs : Array UInt64} {x : UInt64}
    (ha : p ⇝[A; view] a) (hx : p ⇝[A; view] xs) (hu : p ⇝[A; view] x) :
    WordAt view (p + Layout.offSize) a.data.size ∧ WordAt view (p + Layout.offSize) xs.size ∧
      WordAt view (p + Layout.ctorObjsOff) x.toNat :=
  ⟨ha.floatArray_size, hx.array_size, hu.uint64_payload⟩

/-- Through a wrapper such as `ByteArrayAt`, apply the lemmas directly,
or unfold the wrapper first. -/
example {rd : ByteReader} {p : Nat} {b : ByteArray} (h : ByteArrayAt rd p b) :
    WordAt rd (p + Layout.offSize) b.size := h.byteArray_size

example {rd : ByteReader} {p : Nat} {b : ByteArray} (h : ByteArrayAt rd p b) :
    WordAt rd (p + Layout.offSize) b.size := by
  simp only [ByteArrayAt] at h; exact h.byteArray_size

/-! ## An `Array UInt64` whose two elements share one box -/

def arrView : ByteReader :=
  viewOf [(0x48, leBytes 8 2), (0x58, leBytes 8 0x80), (0x60, leBytes 8 0x80), (0x87, [0]),
    (0x88, leBytes 8 7)]

theorem arr_at : 0x40 ⇝[A; arrView] #[(7 : UInt64), 7] :=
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
example : ObjAddrOK A 0x80 16 ∧ WordAt arrView (0x80 + Layout.ctorObjsOff) 7 :=
  arr_at.arrayUInt64_of_word (i := 1) (by decide) (by decide) (by decide)

/-- Two elements sharing a box are equal, in any `Array UInt64` this view
holds. -/
example {xs : Array UInt64} (h : 0x40 ⇝[A; arrView] xs) (h1 : 1 < xs.size) : xs[0] = xs[1] :=
  h.array_eq_of_word viewUnique_uint64 (w := 0x80) (by omega) h1 (by decide) (by decide)
    (by decide)

example {xs : Array UInt64} (h : 0x40 ⇝[A; arrView] xs) : xs = #[7, 7] :=
  h.arrayUInt64_unique arr_at

/-! ## Boxes -/

def boxView : ByteReader := viewOf [(0x87, [0]), (0x88, leBytes 8 0x3FF8000000000000)]

theorem uint64_at : 0x80 ⇝[A; boxView] (0x3FF8000000000000 : UInt64) :=
  ValueAt.uint64_ofView (by decide) (by decide) (by decide)

theorem float_at : 0x80 ⇝[A; boxView] Float.ofBits 0x3FF8000000000000 :=
  ValueAt.float_ofView 0x3FF8000000000000 rfl (by decide) (by decide) (by decide)

example : ObjAddrOK A 0x80 16 := float_at.float_addr

/-- The box's tag byte is read through the view. -/
example : boxView (0x80 + Layout.offTag) = some 0 := uint64_at.uint64_tag
example : boxView (0x80 + Layout.offTag) = some 0 := float_at.float_tag

/-- The same bytes read as either box. -/
example {x : Float} (h : 0x80 ⇝[A; boxView] x) : x = Float.ofBits 0x3FF8000000000000 :=
  h.float_unique float_at

example {x : UInt64} (h : 0x80 ⇝[A; boxView] x) : x = 0x3FF8000000000000 :=
  h.uint64_of_word (n := 0x3FF8000000000000) (by decide) (by decide)

/-- An unboxed scalar's assertion is the tagged word alone. -/
example (view : ByteReader) : 0x0F ⇝[A; view] (7 : UInt8) := by simp [box]
example (view : ByteReader) : 0x0F ⇝[A; view] (7 : Int8) := by simp only [valueAt_int8]; decide
example (view : ByteReader) : 1 ⇝[A; view] () := by simp [box]

/-! ## An `Array α` from its elements (`ValueAt.array_ofView`) -/

/-- The empty array, of any element type, is its `m_size` alone. -/
def emptyView : ByteReader := viewOf [(0x48, leBytes 8 0)]

theorem empty_at : 0x40 ⇝[A; emptyView] (#[] : Array ByteArray) :=
  ValueAt.arrayEmpty_ofView (by decide) (by decide)

example {α : Type} [LeanRepr α] : 0x40 ⇝[A; emptyView] (#[] : Array α) :=
  ValueAt.arrayEmpty_ofView (by decide) (by decide)

example : WordAt emptyView (0x40 + Layout.offSize) 0 := empty_at.array_size

/-- The heap of the shared box: one object at `0x80`. -/
def boxHeap : List (Nat × Obj) := [(0x80, boxObj 7)]

/-- `arrView`, two elements sharing the box at `0x80`, from the generic
constructor: each element is seen in the one heap `boxHeap`. -/
theorem arr_at' : 0x40 ⇝[A; arrView] #[(7 : UInt64), 7] :=
  ValueAt.array_ofView [0x80, 0x80] rfl (by decide) (by decide) (by decide)
    (.ofList boxHeap)
    (fun i hw _ => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hw; omega
      all_goals exact ⟨EncodesViewList.toView (S := [0x80]) (by decide) (by decide)
        (fun a h => .inl (by simp_all)), by decide +revert⟩)
    (fun w hw => .inr (by simp at hw; subst hw; rfl))
    (fun a o _ h => by
      obtain ⟨rfl, rfl⟩ : a = 0x80 ∧ o = boxObj 7 := by
        simpa [boxHeap, LeanHeap.ofList, List.lookup] using mem_of_lookup_eq_some h
      decide)

/-- An array of a `ByteArray` twice: both words are the one object at
`0x80`, seen once. -/
def bytesArrView : ByteReader :=
  viewOf [(0x48, leBytes 8 2), (0x58, leBytes 8 0x80), (0x60, leBytes 8 0x80),
    (0x88, leBytes 8 2), (0x98, [1, 2])]

def bytesHeap : List (Nat × Obj) :=
  [(0x80, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 2 [1, 2]))]

theorem bytesArr_at : 0x40 ⇝[A; bytesArrView] #[(⟨#[1, 2]⟩ : ByteArray), ⟨#[1, 2]⟩] :=
  ValueAt.array_ofView [0x80, 0x80] rfl (by decide) (by decide) (by decide)
    (.ofList bytesHeap)
    (fun i hw _ => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hw; omega
      all_goals exact ⟨EncodesViewList.toView (S := [0x80]) (by decide) (by decide)
        (fun a h => .inl (by simp_all)), by decide +revert⟩)
    (fun w hw => .inr (by simp at hw; subst hw; rfl))
    (fun a o _ h => by
      obtain ⟨rfl, rfl⟩ : a = 0x80 ∧ o = bytesHeap[0].2 := by
        simpa [bytesHeap, LeanHeap.ofList, List.lookup] using mem_of_lookup_eq_some h
      decide)

/-- The element read back is the `ByteArray`. -/
example : 0x80 ⇝[A; bytesArrView] (⟨#[1, 2]⟩ : ByteArray) :=
  bytesArr_at.array_elem_of_word (i := 1) (by decide) (by decide) (by decide)

/-- An element whose object reaches another: `some b` is a constructor
at `0x80` (tag byte 1) whose field is the `ByteArray` at `0xA0`. `H₀` also holds an
unrelated empty `ByteArray` at `0x40`, where the array goes; it is
discarded, since no word reaches it. -/
def optView : ByteReader :=
  viewOf [(0x48, leBytes 8 1), (0x58, leBytes 8 0x80), (0x87, [1]), (0x88, leBytes 8 0xA0),
    (0xA8, leBytes 8 2), (0xB8, [1, 2])]

def optHeap : List (Nat × Obj) :=
  [(0x40, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 0 [])),
    (0x80, (⟨1, 16, 1, 1⟩, .ctor [0xA0] [])),
    (0xA0, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 2 [1, 2]))]

/-- What the word `0x80` reaches in `optHeap`: not `0x40`. -/
theorem optHeap_reach {a : Nat} (h : Reachable (.ofList optHeap) (· ∈ [0x80]) a) :
    a = 0x80 ∨ a = 0xA0 := by
  induction h with
  | root h => simp at h; exact .inl h
  | @edge a b o _ ho hb ih =>
    rcases ih with rfl | rfl <;>
      simp [optHeap, LeanHeap.ofList, List.lookup] at ho <;> subst ho <;>
      simp [ObjBody.refs, ObjBody.fields, IsScalar] at hb
    exact .inr hb

theorem optArr_at : 0x40 ⇝[A; optView] #[some (⟨#[1, 2]⟩ : ByteArray)] :=
  ValueAt.array_ofView [0x80] rfl (by decide) (by decide) (by decide) (.ofList optHeap)
    (fun i hw _ => by
      obtain rfl : i = 0 := by simp at hw; omega
      exact ⟨EncodesViewList.toView (S := [0x80, 0xA0]) (by decide) (by decide)
        (fun a h => .inl (by simp_all)), by decide +revert⟩)
    (fun w hw => .inr (by simp at hw; subst hw; rfl))
    (fun a o hr h => by
      rcases optHeap_reach hr with rfl | rfl <;>
        simp [optHeap, LeanHeap.ofList, List.lookup] at h <;> subst h <;> decide)

/-- The element's field is read back through the element. -/
example : 0x80 ⇝[A; optView] some (⟨#[1, 2]⟩ : ByteArray) :=
  optArr_at.array_elem_of_word (i := 0) (by decide) (by decide) (by decide)

/-- Tagged scalars need no heap: `H₀` is empty. -/
def bytes8View : ByteReader :=
  viewOf [(0x48, leBytes 8 2), (0x58, leBytes 8 (box 3)), (0x60, leBytes 8 (box 4))]

theorem uint8Arr_at : 0x40 ⇝[A; bytes8View] #[(3 : UInt8), 4] :=
  ValueAt.array_ofView [box 3, box 4] rfl (by decide) (by decide) (by decide) .empty
    (fun i hw _ => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hw; omega
      all_goals exact ⟨(encodes_empty _ _).toView, rfl⟩)
    (fun w hw => .inl (by simp at hw; rcases hw with rfl | rfl <;> decide)) (fun _ _ _ h => by simp [LeanHeap.empty] at h)

/-- With literal offsets, the read lemmas apply as terms. -/
example {view : ByteReader} {p : Nat} {b : ByteArray} (h : p ⇝[A; view] b) {i : Nat}
    (hi : i < b.size) : view (p + 24 + i) = some b[i] := h.byteArray_get hi

end LeanObjectModelTests.PointsTo
