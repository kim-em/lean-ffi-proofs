/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanObjectModel

/-! Tests of `EncodesView`: views that hold only the footprint, with no
header byte but a constructor's `m_tag` (`m_rc` undefined), no
`m_capacity` and no NUL, are views of their heaps, and the footprint
lemmas and uniqueness apply to them. -/

namespace LeanObjectModelTests.View

open LeanObjectModel

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-- A reader that holds the given spans and nothing else. -/
def viewOf (spans : List (Nat × List UInt8)) : ByteReader := fun x =>
  spans.findSome? fun s => if s.1 ≤ x then s.2[x - s.1]? else none

/-! ## A `ByteArray`, from its footprint alone -/

def bytesView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, [1, 2, 3])]

/-- The view holds no header, and in particular no `m_rc`. -/
example : ∀ i < 8, bytesView (0x40 + i) = none := by decide
/-- Nor `m_capacity`. -/
example : ∀ i < 8, bytesView (0x50 + i) = none := by decide

/-- Non-vacuity: some heap holding `[1, 2, 3]` at `0x40` is seen by the
view (`IsByteArray.ofView`). -/
theorem bytes_nonvacuous :
    ∃ H, EncodesView A H (· = 0x40) bytesView ∧ IsByteArray H 0x40 ⟨#[1, 2, 3]⟩ :=
  IsByteArray.ofView (by decide) (by decide) (by decide)

/-- Every heap the view sees holds `[1, 2, 3]` there, if any `ByteArray`. -/
example {H : LeanHeap} {x : ByteArray} (hV : EncodesView A H (· = 0x40) bytesView)
    (h : IsByteArray H 0x40 x) : x = ⟨#[1, 2, 3]⟩ := by
  obtain ⟨H₀, hV₀, h₀⟩ := bytes_nonvacuous
  exact IsByteArray.unique hV .self h hV₀ .self h₀ .refl

/-! ## A `String`, without its NUL -/

def strObj : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 3 2 [104, 105])

def strHeap : List (Nat × Obj) := [(0x40, strObj)]

def strView : ByteReader := viewOf [(0x48, leBytes 8 3), (0x58, leBytes 8 2), (0x60, [104, 105])]

theorem strView_ok : EncodesView A (.ofList strHeap) (· = 0x40) strView :=
  EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])

/-- No `m_rc`, no `m_capacity`, no NUL. -/
example : strView 0x40 = none ∧ strView 0x50 = none ∧ strView 0x62 = none := by decide

theorem str_isString : IsString (.ofList strHeap) 0x40 "hi" :=
  ⟨by decide, strObj.1, 3, by decide, rfl⟩

/-- The footprint lemma, over the view. -/
example : WordAt strView (0x40 + Layout.offLength) 2 :=
  (str_isString.footprintView strView_ok .self).2.2.1

/-- A view that also holds the header (here, `m_rc = 1`) still sees the
heap (`EncodesView.mono`). -/
example : EncodesView A (.ofList strHeap) (· = 0x40)
    (fun x => if 0x40 ≤ x ∧ x < 0x48 then (hdrBytes strObj.1)[x - 0x40]? else strView x) :=
  strView_ok.mono fun x b h => by
    have : ¬ (0x40 ≤ x ∧ x < 0x48) := by
      intro hx
      have : strView x = none := by
        obtain ⟨h1, h2⟩ := hx
        have : x - 0x40 < 8 := by omega
        have e : x = 0x40 + (x - 0x40) := by omega
        rw [e]; generalize x - 0x40 = i at this; revert i; decide
      simp_all
    simp [this, h]

/-- A view without the footprint's `m_length` is not a view of the heap. -/
example : ¬ EncodesView A (.ofList strHeap) (· = 0x40)
    (viewOf [(0x48, leBytes 8 3), (0x60, [104, 105])]) := fun hV => by
  have := hV.footAt (o := strObj) .self rfl
  revert this; decide

/-- Nor is a view whose `m_size` is wrong. -/
example : ¬ EncodesView A (.ofList strHeap) (· = 0x40)
    (viewOf [(0x48, leBytes 8 4), (0x58, leBytes 8 2), (0x60, [104, 105])]) := fun hV => by
  have := hV.footAt (o := strObj) .self rfl
  revert this; decide

/-! ## An `Array UInt64`: the element box's tag byte and payload, not the rest of its header -/

def arrHeap : List (Nat × Obj) :=
  [(0x40, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x80])),
   (0x80, (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 7)))]

def arrView : ByteReader :=
  viewOf [(0x48, leBytes 8 1), (0x58, leBytes 8 0x80), (0x87, [0]), (0x88, leBytes 8 7)]

theorem arrView_ok : EncodesView A (.ofList arrHeap) (· = 0x40) arrView :=
  EncodesViewList.toView (S := [0x40, 0x80]) (by decide) (by decide) fun _ h => .inl (by simp [h])

/-- The whole heap's view, too. -/
example : EncodesViewAll A (.ofList arrHeap) arrView :=
  EncodesViewList.toViewAll (by decide) (by decide)

/-- The array's header is not in the view; of the box's, only its tag
byte `m_tag` (byte 7) is. -/
example : (∀ i < 8, arrView (0x40 + i) = none) ∧ (∀ i < 7, arrView (0x80 + i) = none) ∧
    arrView (0x80 + Layout.offTag) = some 0 := by decide

/-- So a full 8-byte header read (`movq (%rax), %rax` on the box, as
`asm_extern`'s `readBoxRc` does) reads bytes outside the footprint: the
exact-footprint view, which is a view of the heap (`arrView_ok`), holds
no word at the box's header. -/
example : ¬ ∃ v, WordAt arrView 0x80 v := fun ⟨_, h⟩ => by
  have := h 0 (by simp)
  rw [show arrView (0x80 + 0) = none by decide] at this
  cases this

/-- The same in general: no footprint span starts below byte 7, so none
covers `m_rc`, `m_cs_sz` or `m_other`, and the one that starts in the
header is a constructor's tag byte. -/
example (o : Obj) (s : Nat × List UInt8) (hs : s ∈ o.footprint) (i : Nat) :
    Layout.offTag ≤ s.1 + i := Nat.le_trans (o.footprint_ge s hs) (Nat.le_add_right _ _)

theorem arr_isArray : IsArray (.ofList arrHeap) 0x40 #[(7 : UInt64)] :=
  ⟨by decide, _, 1, [0x80], rfl, rfl, rfl, fun i hw _ => by
    obtain rfl : i = 0 := by simpa using hw
    exact ⟨show IsObjPtr 0x80 by decide, _, rfl, rfl, rfl⟩⟩

/-- The element's box holds `7` at offset 8, in the view. -/
example : ∃ w, ObjAddrOK A w 16 ∧ WordAt arrView (w + Layout.ctorObjsOff) 7 := by
  obtain ⟨ws, hl, -, -, -, hel⟩ := arr_isArray.footprintView_uint64 arrView_ok .self
  have := hel 0 (by simp [hl]) (by decide)
  exact ⟨_, this.1, this.2.2⟩

/-- Every heap the view sees holds `#[7]` there, if any `Array UInt64`. -/
example {H : LeanHeap} {xs : Array UInt64} (hV : EncodesView A H (· = 0x40) arrView)
    (h : IsArray H 0x40 xs) : xs = #[7] :=
  IsArray.unique viewUnique_uint64 hV .self h arrView_ok .self arr_isArray .refl

/-! ## Liveness: nothing behind a thunk is in the view

A shared thunk at `0x40` (`m_rc = 2`), unevaluated: `m_value` is null and
`m_closure` is a closure at `0x80` whose one capture is the only
reference to a `ByteArray` at `0xC0`. Another thread may force the
thunk (`lean_thunk_get_core` applies the closure and then releases it)
and so free the closure and the array during the call. Neither is
reached from the thunk, and the empty reader is a view rooted at it. -/

def arrObj : Obj := (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [1, 2, 3])

def thunkHeap : List (Nat × Obj) :=
  [(0x40, (⟨2, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0x80])),
   (0x80, (⟨1, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0xC0])),
   (0xC0, arrObj)]

/-- The heap is a valid encodable heap: the closure is well formed. -/
example : HeapListOK A thunkHeap := by decide

/-- Only the thunk itself is reached from it: not its closure, nor the
array the closure captures. -/
theorem thunk_reaches {a : Nat} (h : (LeanHeap.ofList thunkHeap).Reaches (· = 0x40) a) :
    a = 0x40 := by
  induction h with
  | root h => exact h
  | step _ hH hb ih =>
    subst ih
    simp only [LeanHeap.ofList, thunkHeap, List.lookup] at hH
    cases hH
    simp [ObjBody.stableFields] at hb

example : ¬ (LeanHeap.ofList thunkHeap).Reaches (· = 0x40) 0x80 := fun h => by
  have := thunk_reaches h; omega

example : ¬ (LeanHeap.ofList thunkHeap).Reaches (· = 0x40) 0xC0 := fun h => by
  have := thunk_reaches h; omega

/-- Non-vacuity: the empty reader is a view rooted at the thunk. -/
example : EncodesView A (.ofList thunkHeap) (· = 0x40) (fun _ => none) :=
  EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])

/-- From the array itself as a root, its footprint is needed. -/
example : ¬ EncodesView A (.ofList thunkHeap) (· = 0xC0) (fun _ => none) := fun hV => by
  have := hV.footAt (o := arrObj) .self rfl
  revert this; decide

/-! ## Constructors from a view

Each `ofView` builds a heap from the footprint alone, here for the
views above, none of which holds a header byte other than a box's
`m_tag`, an `m_capacity` or a NUL. -/

/-- A `FloatArray` holding `1.5` (`0x3FF8000000000000`). -/
def floatView : ByteReader :=
  viewOf [(0x48, leBytes 8 1), (0x58, leBytes 8 0x3FF8000000000000)]

example : ∃ H, EncodesView A H (· = 0x40) floatView ∧
    IsFloatArray H 0x40 ⟨#[Float.ofBits 0x3FF8000000000000]⟩ :=
  IsFloatArray.ofView [0x3FF8000000000000] rfl (by decide) (by decide) (by decide)

/-- The string `"hi"` from `strView`, which lacks the NUL; the extent
bound leaves room for it. -/
example : ∃ H, EncodesView A H (· = 0x40) strView ∧ IsString H 0x40 "hi" :=
  IsString.ofView (by decide) (by decide) (by decide) (by decide)

/-- Every heap seen from `0x40` by `strView` holds `"hi"` there, if any
string. -/
example {H : LeanHeap} {s : String} (hV : EncodesView A H (· = 0x40) strView)
    (h : IsString H 0x40 s) : s = "hi" := by
  obtain ⟨H₀, hV₀, h₀⟩ := IsString.ofView (A := A) (roots := (· = 0x40)) (view := strView) (p := 0x40)
    (s := "hi") (by decide) (by decide) (by decide) (by decide)
  exact IsString.unique hV .self h hV₀ .self h₀ .refl

/-- `#[7] : Array UInt64` from `arrView`: one box at `0x80`. -/
example : ∃ H, EncodesView A H (· = 0x40) arrView ∧ IsArray H 0x40 #[(7 : UInt64)] :=
  IsArray.ofView_uint64 [0x80] rfl (by decide) (by decide) (by decide)
    (fun i hw _ => by obtain rfl : i = 0 := by simpa using hw
                      decide +revert)
    (fun i j hi hj hne => by
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : j = 0 := by simpa using hj
      exact absurd rfl hne)
    (fun i hi => by obtain rfl : i = 0 := by simpa using hi
                    decide +revert)

/-- Two elements sharing one box, and a second box: `#[7, 7, 9]`. -/
def arr3View : ByteReader :=
  viewOf [(0x48, leBytes 8 3), (0x58, wordBytes [0x80, 0x80, 0x90]), (0x87, [0]), (0x88, leBytes 8 7),
    (0x97, [0]), (0x98, leBytes 8 9)]

example : ∃ H, EncodesView A H (· = 0x40) arr3View ∧ IsArray H 0x40 #[(7 : UInt64), 7, 9] := by
  refine IsArray.ofView_uint64 [0x80, 0x80, 0x90] rfl (by decide) (by decide) (by decide)
    ?_ ?_ ?_
  · intro i hw _
    simp only [List.length_cons, List.length_nil] at hw
    match i, hw with
    | 0, _ | 1, _ | 2, _ => decide +revert
  · intro i j hi hj
    simp only [List.length_cons, List.length_nil] at hi hj
    match i, hi, j, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => decide +revert
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ => decide +revert

/-- `#[1.5] : Array Float`, with its box at `0x80`. -/
def farrView : ByteReader :=
  viewOf [(0x48, leBytes 8 1), (0x58, leBytes 8 0x80), (0x87, [0]),
    (0x88, leBytes 8 0x3FF8000000000000)]

example : ∃ H, EncodesView A H (· = 0x40) farrView ∧
    IsArray H 0x40 #[Float.ofBits 0x3FF8000000000000] :=
  IsArray.ofView_float [0x80] [0x3FF8000000000000] rfl rfl
    (fun i hb _ => by obtain rfl : i = 0 := by simpa using hb
                      rfl)
    (by decide) (by decide) (by decide)
    (fun i hw _ => by obtain rfl : i = 0 := by simpa using hw
                      decide +revert)
    (fun i j hi hj hne => by
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : j = 0 := by simpa using hj
      exact absurd rfl hne)
    (fun i hi => by obtain rfl : i = 0 := by simpa using hi
                    decide +revert)

end LeanObjectModelTests.View
