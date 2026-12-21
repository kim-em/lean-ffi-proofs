/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.View

/-!
# `p ⇝[A; view] x`: a value at an address, over a byte reader

`ValueAt A view p x`, written `p ⇝[A; view] x`, says that the byte reader
`view` sees, from the root `p`, some heap in which the word `p`
represents `x`:

  `∃ H, EncodesView A H (· = p) view ∧ LeanRepr.boxed H x p`.

It is the value-level assertion of PLAN.md (*Proof tools*, `p ⇝ v : α`),
shared by the C proofs (kim-em/lean-c-ffi-proofs) and the assembly proofs (`asm_extern`). It
is generic over `[LeanRepr α]`, through `LeanRepr.boxed`, so for an
object type it is the existing representation predicate (`IsByteArray`,
`IsString`, `IsArray`, ...; `valueAt_byteArray` ... unfold it), and for
a boxed scalar (`UInt64`, `USize`, `Int64`, `ISize`, `Float`, `Float32`)
it is `BoxedBytes`. The type is that of `x`, so `p ⇝[A; view] (b : ByteArray)`
is the `p ⇝ v : α` of PLAN.md.

Like `EncodesView`, it reads only the footprints of the objects reached
from `p` (`Obj.footprint`): of the header only a constructor's tag byte
`m_tag`; no `m_rc`, no other header byte, no `m_capacity` or NUL.

- **Read lemmas**, over the value: `ValueAt.byteArray_size`,
  `ValueAt.byteArray_get`, `ValueAt.string_size`, `ValueAt.string_length`,
  `ValueAt.string_get`, `ValueAt.floatArray_get`, `ValueAt.array_elem`
  (the element word at `p + 24 + 8 * i` points to the element),
  `ValueAt.arrayUInt64_elem`, `ValueAt.arrayFloat_elem`, the boxes'
  `ValueAt.uint64_payload` and `ValueAt.float_payload`, and the address
  facts `ValueAt.*_addr` (`ObjAddrOK`: nonzero, 8-aligned, the extent
  within `2 ^ 64`).
- **Uniqueness.** `ValueAt.unique`, for element types with
  `LeanRepr.ViewUnique`, and the per-type `ValueAt.*_unique`.
- **Converse.** `ValueAt.byteArray_ofView` ..., from the footprint bytes;
  `ValueAt.array_ofView` for an `Array α` whose elements one heap sees,
  and `ValueAt.arrayEmpty_ofView` for `#[]`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- `p ⇝[A; view] x`: the byte reader `view` sees, from `p`, some heap in
which the word `p` represents `x` (`LeanRepr.boxed`). It constrains only
the footprints of the objects reached from `p` (`EncodesView`). -/
def ValueAt {α : Type} [LeanRepr α] (A : AddrProfile) (view : ByteReader) (p : Nat) (x : α) : Prop :=
  ∃ H, EncodesView A H (· = p) view ∧ LeanRepr.boxed H x p

@[inherit_doc ValueAt]
notation:50 p:51 " ⇝[" A "; " view "] " x:51 => ValueAt A view p x

variable {view view' : ByteReader} {p : Nat}

/-! ## Words of a word list, and address facts -/

/-- The word at index `i` of a word list. -/
theorem WordsAt.get {rd : ByteReader} {a : Nat} {ws : List Nat} (h : WordsAt rd a ws) {i : Nat}
    (hi : i < ws.length) : WordAt rd (a + 8 * i) ws[i] := by
  induction ws generalizing a i with
  | nil => simp at hi
  | cons w ws ih =>
    have h' : BytesAt rd a (leBytes 8 w ++ wordBytes ws) := by
      simpa [WordsAt, wordBytes, List.flatMap_cons] using h
    obtain ⟨h1, h2⟩ := BytesAt.append.mp h'
    cases i with
    | zero => simpa [WordAt] using h1
    | succ i =>
      have := ih (a := a + 8) h2 (i := i) (by simpa using hi)
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 8] using this

theorem ObjAddrOK.ne_zero {a n : Nat} (h : ObjAddrOK A a n) : a ≠ 0 := h.1

theorem ObjAddrOK.aligned {a n : Nat} (h : ObjAddrOK A a n) : a % 8 = 0 := h.2.1

theorem ObjAddrOK.end_le {a n : Nat} (h : ObjAddrOK A a n) : a + n ≤ A.top := h.2.2

/-! ## Generic facts -/

section Generic

variable {α : Type} [LeanRepr α] {x y : α}

/-- The definition, as an equation. -/
theorem valueAt_iff : (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧ LeanRepr.boxed H x p :=
  Iff.rfl

/-- **Monotonicity**: a view that holds every byte `view` holds. -/
theorem ValueAt.mono (h : p ⇝[A; view] x) (hext : ∀ a b, view a = some b → view' a = some b) :
    p ⇝[A; view'] x :=
  let ⟨H, hV, hb⟩ := h; ⟨H, hV.mono hext, hb⟩

/-- A view that agrees with `view` on the footprints `p ⇝[A; view] x` reads. -/
theorem ValueAt.congr (h : p ⇝[A; view] x)
    (hag : ∀ H, EncodesView A H (· = p) view → LeanRepr.boxed H x p → FootAgree H (· = p) view view') :
    p ⇝[A; view'] x :=
  let ⟨H, hV, hb⟩ := h; ⟨H, hV.congr (hag H hV hb), hb⟩

/-- **Uniqueness**: for a type with `LeanRepr.ViewUnique`, a view
determines the value at an address. -/
theorem ValueAt.unique (hα : LeanRepr.ViewUnique α) (h : p ⇝[A; view] x) (h' : p ⇝[A; view] y) :
    x = y :=
  let ⟨H, hV, hb⟩ := h; let ⟨H', hV', hb'⟩ := h'; hα A view H H' x y p hV hb hV' hb'

/-- Uniqueness under two views that agree on the footprint the first
assertion reads (for whichever heap it is about). -/
theorem ValueAt.unique_of_agree (hα : LeanRepr.ViewUnique α) (h : p ⇝[A; view] x)
    (h' : p ⇝[A; view'] y)
    (hag : ∀ H, EncodesView A H (· = p) view → LeanRepr.boxed H x p → FootAgree H (· = p) view view') :
    x = y :=
  (h.congr hag).unique hα h'

/-- Uniqueness under a view and an extension of it. -/
theorem ValueAt.unique_of_le (hα : LeanRepr.ViewUnique α) (h : p ⇝[A; view] x) (h' : p ⇝[A; view'] y)
    (hext : ∀ a b, view a = some b → view' a = some b) : x = y :=
  (h.mono hext).unique hα h'

end Generic

/-! ## Unfolding, per type -/

section Unfold

variable {view : ByteReader} {p : Nat}

theorem valueAt_byteArray {x : ByteArray} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧ IsByteArray H p x := Iff.rfl

theorem valueAt_floatArray {x : FloatArray} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧ IsFloatArray H p x := Iff.rfl

theorem valueAt_string {s : String} :
    (p ⇝[A; view] s) ↔ ∃ H, EncodesView A H (· = p) view ∧ IsString H p s := Iff.rfl

theorem valueAt_array {α : Type} [LeanRepr α] {xs : Array α} :
    (p ⇝[A; view] xs) ↔ ∃ H, EncodesView A H (· = p) view ∧ IsArray H p xs := Iff.rfl

theorem valueAt_uint64 {x : UInt64} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧ BoxedBytes H p (leBytes 8 x.toNat) :=
  Iff.rfl

theorem valueAt_usize {x : USize} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧ BoxedBytes H p (leBytes 8 x.toNat) :=
  Iff.rfl

theorem valueAt_int64 {x : Int64} :
    (p ⇝[A; view] x) ↔
      ∃ H, EncodesView A H (· = p) view ∧ BoxedBytes H p (leBytes 8 x.toUInt64.toNat) :=
  Iff.rfl

theorem valueAt_isize {x : ISize} :
    (p ⇝[A; view] x) ↔
      ∃ H, EncodesView A H (· = p) view ∧ BoxedBytes H p (leBytes 8 x.toUSize.toNat) :=
  Iff.rfl

theorem valueAt_float {x : Float} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧
      ∃ bits : UInt64, Float.ofBits bits = x ∧ BoxedBytes H p (leBytes 8 bits.toNat) :=
  Iff.rfl

theorem valueAt_float32 {x : Float32} :
    (p ⇝[A; view] x) ↔ ∃ H, EncodesView A H (· = p) view ∧
      ∃ bits : UInt32, Float32.ofBits bits = x ∧ BoxedBytes H p (leBytes 4 bits.toNat) :=
  Iff.rfl

/-- A value whose boxed form reads no heap: the assertion is the word
alone, whatever the view (the empty heap is a view of any reader). -/
theorem valueAt_of_heapFree {α : Type} [LeanRepr α] {x : α} {b : Nat → Prop}
    (hb : ∀ H, LeanRepr.boxed H x p ↔ b p) : (p ⇝[A; view] x) ↔ b p :=
  ⟨fun ⟨H, _, h⟩ => (hb H).mp h, fun h => ⟨.empty, (encodes_empty A view).toView, (hb _).mpr h⟩⟩

@[simp] theorem valueAt_uint8 {x : UInt8} : (p ⇝[A; view] x) ↔ p = box x.toNat :=
  valueAt_of_heapFree (b := (· = box x.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_uint16 {x : UInt16} : (p ⇝[A; view] x) ↔ p = box x.toNat :=
  valueAt_of_heapFree (b := (· = box x.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_uint32 {x : UInt32} : (p ⇝[A; view] x) ↔ p = box x.toNat :=
  valueAt_of_heapFree (b := (· = box x.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_bool {x : Bool} : (p ⇝[A; view] x) ↔ p = box (if x then 1 else 0) :=
  valueAt_of_heapFree (b := (· = box (if x then 1 else 0))) fun _ => Iff.rfl

@[simp] theorem valueAt_char {c : Char} : (p ⇝[A; view] c) ↔ p = box c.val.toNat :=
  valueAt_of_heapFree (b := (· = box c.val.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_int8 {x : Int8} : (p ⇝[A; view] x) ↔ p = box x.toUInt8.toNat :=
  valueAt_of_heapFree (b := (· = box x.toUInt8.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_int16 {x : Int16} : (p ⇝[A; view] x) ↔ p = box x.toUInt16.toNat :=
  valueAt_of_heapFree (b := (· = box x.toUInt16.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_int32 {x : Int32} : (p ⇝[A; view] x) ↔ p = box x.toUInt32.toNat :=
  valueAt_of_heapFree (b := (· = box x.toUInt32.toNat)) fun _ => Iff.rfl

@[simp] theorem valueAt_unit {x : Unit} : (p ⇝[A; view] x) ↔ p = box 0 :=
  valueAt_of_heapFree (b := (· = box 0)) fun _ => Iff.rfl

end Unfold

/-! ## `ByteArray` -/

section ByteArray

variable {b : ByteArray}

/-- The object's extent fits: `p` is nonzero and 8-aligned, and
`p + 24 + b.size ≤ A.top`. -/
theorem ValueAt.byteArray_addr (h : p ⇝[A; view] b) :
    ObjAddrOK A p (Layout.sarrayDataOff + b.size) :=
  let ⟨_, hV, hb⟩ := h; (IsByteArray.footprintView hV .self hb).1

/-- `m_size` is the number of bytes. -/
@[simp] theorem ValueAt.byteArray_size (h : p ⇝[A; view] b) :
    WordAt view (p + Layout.offSize) b.size :=
  let ⟨_, hV, hb⟩ := h; (IsByteArray.footprintView hV .self hb).2.1

/-- The data, as bytes. -/
@[simp] theorem ValueAt.byteArray_bytes (h : p ⇝[A; view] b) :
    BytesAt view (p + Layout.sarrayDataOff) b.data.toList :=
  let ⟨_, hV, hb⟩ := h; (IsByteArray.footprintView hV .self hb).2.2

/-- Byte `i` of the data is `b[i]`. -/
theorem ValueAt.byteArray_get (h : p ⇝[A; view] b) {i : Nat} (hi : i < b.size) :
    view (p + Layout.sarrayDataOff + i) = some b[i] := by
  have := h.byteArray_bytes i (by simpa using hi)
  simp only [Array.getElem_toList] at this
  rw [ByteArray.getElem_eq_getElem_data]; exact this

end ByteArray

/-! ## `String` -/

section String

variable {s : String}

/-- The object's extent up to the NUL fits: `p` is nonzero and 8-aligned,
and `p + 32 + s.toUTF8.size ≤ A.top`. -/
theorem ValueAt.string_addr (h : p ⇝[A; view] s) :
    ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size) :=
  let ⟨_, hV, hb⟩ := h; (IsString.footprintView hV .self hb).1

/-- The object's extent with the NUL fits, as `ValueAt.string_ofView`
needs: `p + 32 + s.toUTF8.size + 1 ≤ A.top`. The NUL is not in the
view, but the object holds it (its capacity covers it). -/
theorem ValueAt.string_addr_nul (h : p ⇝[A; view] s) :
    ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size + 1) := by
  obtain ⟨_, hV, hb⟩ := h
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, hdr, cap, hH, _⟩ := hb
  obtain ⟨⟨h0, h8, hext⟩, hwf, -⟩ := hE.objAt hH
  simp only [Obj.WF] at hwf
  have hle := hwf.2.2.2.2.2.2.2.1
  simp only [Obj.extent] at hext
  have hs : s.toUTF8.size = s.toUTF8.data.toList.length := by rw [Array.length_toList]; rfl
  refine ⟨h0, h8, ?_⟩
  have hext' : p + (32 + cap) ≤ A.top := hext
  show p + (32 + s.toUTF8.size + 1) ≤ A.top; omega

/-- `m_size` is the number of UTF-8 bytes and the NUL. Simp's normal
form is `ValueAt.string_utf8ByteSize`. -/
theorem ValueAt.string_size (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offSize) (s.toUTF8.size + 1) :=
  let ⟨_, hV, hb⟩ := h; (IsString.footprintView hV .self hb).2.1

/-- `ValueAt.string_size` in simp normal form. -/
@[simp] theorem ValueAt.string_utf8ByteSize (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offSize) (s.utf8ByteSize + 1) := by
  simpa using h.string_size

/-- `m_length` is the number of characters. -/
@[simp] theorem ValueAt.string_length (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offLength) s.length :=
  let ⟨_, hV, hb⟩ := h; (IsString.footprintView hV .self hb).2.2.1

/-- The UTF-8 bytes, without the NUL. Simp's normal form is
`ValueAt.string_toByteArray`. -/
theorem ValueAt.string_bytes (h : p ⇝[A; view] s) :
    BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList :=
  let ⟨_, hV, hb⟩ := h; (IsString.footprintView hV .self hb).2.2.2

/-- `ValueAt.string_bytes` in simp normal form. -/
@[simp] theorem ValueAt.string_toByteArray (h : p ⇝[A; view] s) :
    BytesAt view (p + Layout.stringDataOff) s.toByteArray.data.toList := by
  simpa using h.string_bytes

/-- UTF-8 byte `i` is `s.toUTF8[i]`. -/
theorem ValueAt.string_get (h : p ⇝[A; view] s) {i : Nat} (hi : i < s.toUTF8.size) :
    view (p + Layout.stringDataOff + i) = some s.toUTF8[i] := by
  have := h.string_bytes i (by simpa using hi)
  simp only [Array.getElem_toList] at this
  rw [ByteArray.getElem_eq_getElem_data]; exact this

end String

/-! ## `FloatArray`

Stated over `a.data` (`a.data.size`, `a.data[i]`). In the module system
`FloatArray.size` and `FloatArray.get` do not expose their bodies to an
ordinary import, so these lemmas do not mention them: bridging
`a.size = a.data.size` and `a[i] = a.data[i]` needs either a non-module
file (where both are `rfl`) or `import all Init.Data.FloatArray.Basic`,
which this library avoids. -/

section FloatArray

variable {a : FloatArray}

/-- The footprint: some binary64 encoding `ws` of the elements. -/
theorem ValueAt.floatArray_words (h : p ⇝[A; view] a) :
    ∃ ws : List UInt64, ws.length = a.data.size ∧ ws.map Float.ofBits = a.data.toList ∧
      ObjAddrOK A p (Layout.sarrayDataOff + 8 * a.data.size) ∧
      WordAt view (p + Layout.offSize) a.data.size ∧
      WordsAt view (p + Layout.sarrayDataOff) (ws.map UInt64.toNat) := by
  obtain ⟨_, hV, hb⟩ := h
  obtain ⟨ws, hws, hok, hsz, hd⟩ := IsFloatArray.footprintView hV .self hb
  have hl : ws.length = a.data.size := by
    have := congrArg List.length hws
    simp only [List.length_map, Array.length_toList] at this
    exact this
  exact ⟨ws, hl, hws, hl ▸ hok, hl ▸ hsz, hd⟩

/-- The object's extent fits: `p` is nonzero and 8-aligned, and
`p + 24 + 8 * a.data.size ≤ 2 ^ 64`. -/
theorem ValueAt.floatArray_addr (h : p ⇝[A; view] a) :
    ObjAddrOK A p (Layout.sarrayDataOff + 8 * a.data.size) :=
  let ⟨_, _, _, hok, _⟩ := h.floatArray_words; hok

/-- `m_size` is the number of elements. -/
@[simp] theorem ValueAt.floatArray_size (h : p ⇝[A; view] a) :
    WordAt view (p + Layout.offSize) a.data.size :=
  let ⟨_, _, _, _, hsz, _⟩ := h.floatArray_words; hsz

/-- The eight bytes of element `i` are some binary64 encoding of
`a.data[i]`. -/
theorem ValueAt.floatArray_get (h : p ⇝[A; view] a) {i : Nat} (hi : i < a.data.size) :
    ∃ w : UInt64, Float.ofBits w = a.data[i] ∧
      WordAt view (p + Layout.sarrayDataOff + 8 * i) w.toNat := by
  obtain ⟨ws, hl, hws, -, -, hd⟩ := h.floatArray_words
  have hi' : i < ws.length := hl ▸ hi
  have hw := hd.get (i := i) (by simpa using hi')
  simp only [List.getElem_map] at hw
  refine ⟨ws[i], ?_, hw⟩
  have := List.getElem_of_eq hws (i := i) (by simpa using hi')
  simpa only [List.getElem_map, Array.getElem_toList] using this

/-- Any word `n < 2 ^ 64` read at element `i` decodes to `a.data[i]`. -/
theorem ValueAt.floatArray_of_word (h : p ⇝[A; view] a) {i n : Nat} (hi : i < a.data.size)
    (hw : WordAt view (p + Layout.sarrayDataOff + 8 * i) n) (hn : n < 2 ^ 64) :
    Float.ofBits (UInt64.ofNat n) = a.data[i] := by
  obtain ⟨w, hw', hr⟩ := h.floatArray_get hi
  rw [hw.unique hr hn w.toNat_lt, UInt64.ofNat_toNat, hw']

end FloatArray

/-! ## `Array α` -/

section Array

variable {α : Type} [LeanRepr α] {xs : Array α}

/-- The footprint of an array: `m_size`, the element words `ws`, each
below `2 ^ 64`, and at each the element. -/
theorem ValueAt.array_words (h : p ⇝[A; view] xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧ ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      (∀ w ∈ ws, w < 2 ^ 64) ∧ ∀ i (hw : i < ws.length) (hx : i < xs.size), ws[i] ⇝[A; view] xs[i] := by
  obtain ⟨H, hV, hb⟩ := h
  obtain ⟨-, -, hok, -⟩ := IsArray.footprintView hV .self hb
  obtain ⟨-, hdr, cap, ws, hH, -, hl, hel⟩ := hb
  have hf := hV.footAt .self hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨rd, hE⟩ := hV.encodes
  have hlt : ∀ w ∈ ws, w < 2 ^ 64 := (hE.objAt hH).2.1.2.2.2.2.2.1
  exact ⟨ws, hl, hok, hl ▸ hf.1, hf.2, hlt, fun i hw hx =>
    ⟨H, hV.reroot fun _ e => e ▸ LeanHeap.Reaches.self.elem hH hw, hel i hw hx⟩⟩

/-- The object's extent fits: `p` is nonzero and 8-aligned, and
`p + 24 + 8 * xs.size ≤ 2 ^ 64`. -/
theorem ValueAt.array_addr (h : p ⇝[A; view] xs) :
    ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) :=
  let ⟨_, _, hok, _⟩ := h.array_words; hok

/-- `m_size` is the number of elements. -/
@[simp] theorem ValueAt.array_size (h : p ⇝[A; view] xs) :
    WordAt view (p + Layout.offSize) xs.size :=
  let ⟨_, _, _, hsz, _⟩ := h.array_words; hsz

/-- Element `i`: the word at `p + 24 + 8 * i` is a word `w < 2 ^ 64` that
holds `xs[i]`. -/
theorem ValueAt.array_elem (h : p ⇝[A; view] xs) {i : Nat} (hi : i < xs.size) :
    ∃ w, WordAt view (p + Layout.arrayDataOff + 8 * i) w ∧ w < 2 ^ 64 ∧ (w ⇝[A; view] xs[i]) := by
  obtain ⟨ws, hl, -, -, hws, hlt, hel⟩ := h.array_words
  have hw : i < ws.length := hl ▸ hi
  exact ⟨ws[i], hws.get hw, hlt _ (List.getElem_mem hw), hel i hw hi⟩

/-- Any word `w < 2 ^ 64` read at element `i` holds `xs[i]`. -/
theorem ValueAt.array_elem_of_word (h : p ⇝[A; view] xs) {i w : Nat} (hi : i < xs.size)
    (hw : WordAt view (p + Layout.arrayDataOff + 8 * i) w) (hlt : w < 2 ^ 64) : w ⇝[A; view] xs[i] := by
  obtain ⟨w', hw', hlt', hv⟩ := h.array_elem hi
  rwa [hw.unique hw' hlt hlt']

/-- **Sharing**: two elements whose words are the same `w` (the same box,
for a boxed element type) are equal, for an element type a view
determines. -/
theorem ValueAt.array_eq_of_word (hα : LeanRepr.ViewUnique α) (h : p ⇝[A; view] xs) {i j w : Nat}
    (hi : i < xs.size) (hj : j < xs.size)
    (hwi : WordAt view (p + Layout.arrayDataOff + 8 * i) w)
    (hwj : WordAt view (p + Layout.arrayDataOff + 8 * j) w) (hlt : w < 2 ^ 64) :
    xs[i] = xs[j] :=
  (h.array_elem_of_word hi hwi hlt).unique hα (h.array_elem_of_word hj hwj hlt)

end Array

/-! ## Boxed scalars

`lean_box_uint64`, `lean_box_usize`, `lean_box_float` and
`lean_box_float32` allocate a box: an object pointer (`BoxedBytes`,
never a tagged scalar), whose payload at offset 8 is the value. -/

section Boxes

/-- The payload bytes of a box, and its address. -/
theorem ValueAt.boxedBytes {α : Type} [LeanRepr α] {x : α} {bs : List UInt8}
    (hb : ∀ H, LeanRepr.boxed H x p → BoxedBytes H p bs) (h : p ⇝[A; view] x) :
    ObjAddrOK A p (Layout.ctorObjsOff + bs.length) ∧ BytesAt view (p + Layout.ctorObjsOff) bs :=
  let ⟨H, hV, h⟩ := h; BoxedBytes.footprintView hV .self (hb H h)

theorem ValueAt.box_word {α : Type} [LeanRepr α] {x : α} {v : Nat}
    (hb : ∀ H, LeanRepr.boxed H x p → BoxedBytes H p (leBytes 8 v)) (h : p ⇝[A; view] x) :
    ObjAddrOK A p 16 ∧ WordAt view (p + Layout.ctorObjsOff) v :=
  let ⟨H, hV, h⟩ := h; BoxedBytes.word_footprintView hV .self (hb H h)

/-- A box's tag byte, at `p + 7`, is 0. -/
theorem ValueAt.box_tag {α : Type} [LeanRepr α] {x : α} {bs : List UInt8}
    (hb : ∀ H, LeanRepr.boxed H x p → BoxedBytes H p bs) (h : p ⇝[A; view] x) :
    view (p + Layout.offTag) = some 0 := by
  obtain ⟨H, hV, h⟩ := h
  obtain ⟨-, hdr, hH, ht, -⟩ := hb H h
  simpa [ht] using hV.ctor_tag .self hH

variable {x : UInt64}

/-- A boxed `UInt64` is a 16-byte object: `p` is nonzero, 8-aligned, and
`p + 16 ≤ 2 ^ 64`. -/
theorem ValueAt.uint64_addr (h : p ⇝[A; view] x) : ObjAddrOK A p 16 :=
  (h.box_word fun _ h => h).1

/-- The payload at `p + 8` is the value. -/
@[simp] theorem ValueAt.uint64_payload (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toNat :=
  (h.box_word fun _ h => h).2

/-- The box's tag byte, at `p + 7`, is 0. -/
theorem ValueAt.uint64_tag (h : p ⇝[A; view] x) : view (p + Layout.offTag) = some 0 :=
  h.box_tag fun _ h => h

/-- Any word read at `p + 8` is the value. -/
theorem ValueAt.uint64_of_word (h : p ⇝[A; view] x) {n : Nat}
    (hw : WordAt view (p + Layout.ctorObjsOff) n) (hn : n < 2 ^ 64) : x = UInt64.ofNat n := by
  rw [hw.unique h.uint64_payload hn x.toNat_lt, UInt64.ofNat_toNat]

theorem ValueAt.usize_addr {x : USize} (h : p ⇝[A; view] x) : ObjAddrOK A p 16 :=
  (h.box_word fun _ h => h).1

@[simp] theorem ValueAt.usize_payload {x : USize} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toNat :=
  (h.box_word fun _ h => h).2

theorem ValueAt.int64_addr {x : Int64} (h : p ⇝[A; view] x) : ObjAddrOK A p 16 :=
  (h.box_word fun _ h => h).1

@[simp] theorem ValueAt.int64_payload {x : Int64} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toUInt64.toNat :=
  (h.box_word fun _ h => h).2

theorem ValueAt.isize_addr {x : ISize} (h : p ⇝[A; view] x) : ObjAddrOK A p 16 :=
  (h.box_word fun _ h => h).1

@[simp] theorem ValueAt.isize_payload {x : ISize} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toUSize.toNat :=
  (h.box_word fun _ h => h).2

/-- A boxed `Float` is a 16-byte object: `p` is nonzero, 8-aligned, and
`p + 16 ≤ 2 ^ 64`. -/
theorem ValueAt.float_addr {x : Float} (h : p ⇝[A; view] x) : ObjAddrOK A p 16 :=
  let ⟨_, hV, _, _, hb⟩ := h; (BoxedBytes.word_footprintView hV .self hb).1

/-- The payload at `p + 8` is some binary64 encoding of the value. -/
theorem ValueAt.float_payload {x : Float} (h : p ⇝[A; view] x) :
    ∃ bits : UInt64, Float.ofBits bits = x ∧ WordAt view (p + Layout.ctorObjsOff) bits.toNat :=
  let ⟨_, hV, bits, hx, hb⟩ := h; ⟨bits, hx, (BoxedBytes.word_footprintView hV .self hb).2⟩

/-- The box's tag byte, at `p + 7`, is 0. -/
theorem ValueAt.float_tag {x : Float} (h : p ⇝[A; view] x) : view (p + Layout.offTag) = some 0 := by
  obtain ⟨H, hV, bits, -, -, hdr, hH, ht, -⟩ := h
  simpa [ht] using hV.ctor_tag .self hH

/-- Any word read at `p + 8` decodes to the value. -/
theorem ValueAt.float_of_word {x : Float} (h : p ⇝[A; view] x) {n : Nat}
    (hw : WordAt view (p + Layout.ctorObjsOff) n) (hn : n < 2 ^ 64) :
    Float.ofBits (UInt64.ofNat n) = x := by
  obtain ⟨bits, hx, hb⟩ := h.float_payload
  rw [hw.unique hb hn bits.toNat_lt, UInt64.ofNat_toNat, hx]

/-- A boxed `Float32` is an object of 12 bytes (16 with the padding the
allocator adds): `p` is nonzero, 8-aligned, and `p + 12 ≤ 2 ^ 64`. -/
theorem ValueAt.float32_addr {x : Float32} (h : p ⇝[A; view] x) :
    ObjAddrOK A p (Layout.ctorObjsOff + 4) :=
  let ⟨_, hV, _, _, hb⟩ := h; by simpa using (BoxedBytes.footprintView hV .self hb).1

/-- The payload at `p + 8` is some binary32 encoding of the value. -/
theorem ValueAt.float32_payload {x : Float32} (h : p ⇝[A; view] x) :
    ∃ bits : UInt32, Float32.ofBits bits = x ∧
      BytesAt view (p + Layout.ctorObjsOff) (leBytes 4 bits.toNat) :=
  let ⟨_, hV, bits, hx, hb⟩ := h; ⟨bits, hx, (BoxedBytes.footprintView hV .self hb).2⟩

end Boxes

/-! ## Arrays of boxes -/

section ArrayBoxes

/-- Element `i` of an `Array UInt64`: the word `w` at `p + 24 + 8 * i`
is a box, whose payload at `w + 8` is `xs[i]`. -/
theorem ValueAt.arrayUInt64_elem {xs : Array UInt64} (h : p ⇝[A; view] xs) {i : Nat}
    (hi : i < xs.size) :
    ∃ w, WordAt view (p + Layout.arrayDataOff + 8 * i) w ∧ ObjAddrOK A w 16 ∧
      WordAt view (w + Layout.ctorObjsOff) xs[i].toNat :=
  let ⟨w, hw, _, hv⟩ := h.array_elem hi; ⟨w, hw, hv.uint64_addr, hv.uint64_payload⟩

/-- Any word `w < 2 ^ 64` read at element `i` of an `Array UInt64` is a
box whose payload is `xs[i]`. -/
theorem ValueAt.arrayUInt64_of_word {xs : Array UInt64} (h : p ⇝[A; view] xs) {i w : Nat}
    (hi : i < xs.size) (hw : WordAt view (p + Layout.arrayDataOff + 8 * i) w) (hlt : w < 2 ^ 64) :
    ObjAddrOK A w 16 ∧ WordAt view (w + Layout.ctorObjsOff) xs[i].toNat :=
  let hv := h.array_elem_of_word hi hw hlt; ⟨hv.uint64_addr, hv.uint64_payload⟩

/-- Element `i` of an `Array Float`: the word `w` at `p + 24 + 8 * i` is
a box, whose payload at `w + 8` is some binary64 encoding of `xs[i]`. -/
theorem ValueAt.arrayFloat_elem {xs : Array Float} (h : p ⇝[A; view] xs) {i : Nat}
    (hi : i < xs.size) :
    ∃ w, WordAt view (p + Layout.arrayDataOff + 8 * i) w ∧ ObjAddrOK A w 16 ∧
      ∃ bits : UInt64, Float.ofBits bits = xs[i] ∧ WordAt view (w + Layout.ctorObjsOff) bits.toNat :=
  let ⟨w, hw, _, hv⟩ := h.array_elem hi; ⟨w, hw, hv.float_addr, hv.float_payload⟩

/-- Any word `w < 2 ^ 64` read at element `i` of an `Array Float` is a box
whose payload encodes `xs[i]`. -/
theorem ValueAt.arrayFloat_of_word {xs : Array Float} (h : p ⇝[A; view] xs) {i w : Nat}
    (hi : i < xs.size) (hw : WordAt view (p + Layout.arrayDataOff + 8 * i) w) (hlt : w < 2 ^ 64) :
    ObjAddrOK A w 16 ∧
      ∃ bits : UInt64, Float.ofBits bits = xs[i] ∧ WordAt view (w + Layout.ctorObjsOff) bits.toNat :=
  let hv := h.array_elem_of_word hi hw hlt; ⟨hv.float_addr, hv.float_payload⟩

end ArrayBoxes

/-! ## Uniqueness, per type

`LeanRepr.ViewUnique` for the other boxed scalars, and the uniqueness of
each assertion. Two elements of an `Array UInt64` or `Array Float` that
share a box are equal (`ValueAt.array_eq_of_word` with
`viewUnique_uint64` or `viewUnique_float`); for `Float` the box's bits
are the same, so the two elements are the same `Float`. -/

theorem viewUnique_usize : LeanRepr.ViewUnique USize := by
  intro _ view _ _ x y w hV h hV' h'
  have e := (BoxedBytes.word_footprintView hV .self h).2.unique
    (BoxedBytes.word_footprintView hV' .self h').2 x.toNat_lt y.toNat_lt
  exact USize.toNat_inj.mp e

theorem viewUnique_int64 : LeanRepr.ViewUnique Int64 := by
  intro _ view _ _ x y w hV h hV' h'
  have e := (BoxedBytes.word_footprintView hV .self h).2.unique
    (BoxedBytes.word_footprintView hV' .self h').2 x.toUInt64.toNat_lt y.toUInt64.toNat_lt
  have e' : x.toUInt64 = y.toUInt64 := UInt64.toNat_inj.mp e
  cases x; cases y; cases e'; rfl

theorem viewUnique_isize : LeanRepr.ViewUnique ISize := by
  intro _ view _ _ x y w hV h hV' h'
  have e := (BoxedBytes.word_footprintView hV .self h).2.unique
    (BoxedBytes.word_footprintView hV' .self h').2 x.toUSize.toNat_lt y.toUSize.toNat_lt
  have e' : x.toUSize = y.toUSize := USize.toNat_inj.mp e
  cases x; cases y; cases e'; rfl

theorem viewUnique_float32 : LeanRepr.ViewUnique Float32 := by
  intro _ view _ _ x y w hV h hV' h'
  obtain ⟨b, rfl, hb⟩ := h
  obtain ⟨b', rfl, hb'⟩ := h'
  have e := BytesAt.unique (BoxedBytes.footprintView hV .self hb).2
    (BoxedBytes.footprintView hV' .self hb').2 (by simp)
  have := congrArg ofLeBytes e
  rw [ofLeBytes_leBytes, ofLeBytes_leBytes, Nat.mod_eq_of_lt b.toNat_lt,
    Nat.mod_eq_of_lt b'.toNat_lt] at this
  rw [UInt32.toNat_inj.mp this]

section UniquePerType

variable {view : ByteReader} {p : Nat}

theorem ValueAt.byteArray_unique {x y : ByteArray} (h : p ⇝[A; view] x) (h' : p ⇝[A; view] y) : x = y :=
  h.unique viewUnique_byteArray h'

theorem ValueAt.floatArray_unique {x y : FloatArray} (h : p ⇝[A; view] x) (h' : p ⇝[A; view] y) :
    x = y :=
  h.unique viewUnique_floatArray h'

theorem ValueAt.string_unique {s t : String} (h : p ⇝[A; view] s) (h' : p ⇝[A; view] t) : s = t :=
  h.unique viewUnique_string h'

theorem ValueAt.arrayUInt64_unique {xs ys : Array UInt64} (h : p ⇝[A; view] xs)
    (h' : p ⇝[A; view] ys) : xs = ys :=
  h.unique (viewUnique_array viewUnique_uint64) h'

theorem ValueAt.arrayFloat_unique {xs ys : Array Float} (h : p ⇝[A; view] xs) (h' : p ⇝[A; view] ys) :
    xs = ys :=
  h.unique (viewUnique_array viewUnique_float) h'

theorem ValueAt.uint64_unique {x y : UInt64} (h : p ⇝[A; view] x) (h' : p ⇝[A; view] y) : x = y :=
  h.unique viewUnique_uint64 h'

theorem ValueAt.float_unique {x y : Float} (h : p ⇝[A; view] x) (h' : p ⇝[A; view] y) : x = y :=
  h.unique viewUnique_float h'

end UniquePerType

/-! ## Converse: from the footprint bytes

The `ofView` constructors of `LeanObjectModel.View`, concluding the
assertion, and the same for the `UInt64` and `Float` boxes. -/

section Converse

variable {view : ByteReader} {p : Nat}

theorem ValueAt.byteArray_ofView {x : ByteArray}
    (hok : ObjAddrOK A p (Layout.sarrayDataOff + x.size))
    (hsz : WordAt view (p + Layout.offSize) x.size)
    (hd : BytesAt view (p + Layout.sarrayDataOff) x.data.toList) : p ⇝[A; view] x :=
  IsByteArray.ofView hok hsz hd

theorem ValueAt.floatArray_ofView {x : FloatArray} (ws : List UInt64)
    (hws : ws.map Float.ofBits = x.data.toList)
    (hok : ObjAddrOK A p (Layout.sarrayDataOff + 8 * ws.length))
    (hsz : WordAt view (p + Layout.offSize) ws.length)
    (hd : BytesAt view (p + Layout.sarrayDataOff) (wordBytes (ws.map UInt64.toNat))) :
    p ⇝[A; view] x :=
  IsFloatArray.ofView ws hws hok hsz hd

theorem ValueAt.string_ofView {s : String}
    (hok : ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size + 1))
    (hsz : WordAt view (p + Layout.offSize) (s.toUTF8.size + 1))
    (hlen : WordAt view (p + Layout.offLength) s.length)
    (hd : BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList) : p ⇝[A; view] s :=
  IsString.ofView hok hsz hlen hd

theorem ValueAt.arrayUInt64_ofView {xs : Array UInt64} (ws : List Nat) (hl : ws.length = xs.size)
    (hok : ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size))
    (hsz : WordAt view (p + Layout.offSize) xs.size)
    (hws : WordsAt view (p + Layout.arrayDataOff) ws)
    (hbox : ∀ i (hw : i < ws.length) (hx : i < xs.size),
      ObjAddrOK A ws[i] 16 ∧ view (ws[i] + Layout.offTag) = some 0 ∧
        WordAt view (ws[i] + Layout.ctorObjsOff) xs[i].toNat)
    (hdis : ∀ i j (hi : i < ws.length) (hj : j < ws.length), ws[i] ≠ ws[j] →
      ws[i] + 16 ≤ ws[j] ∨ ws[j] + 16 ≤ ws[i])
    (hdisA : ∀ i (hi : i < ws.length),
      ws[i] + 16 ≤ p ∨ p + (Layout.arrayDataOff + 8 * xs.size) ≤ ws[i]) :
    p ⇝[A; view] xs :=
  IsArray.ofView_uint64 ws hl hok hsz hws hbox hdis hdisA

theorem ValueAt.arrayFloat_ofView {xs : Array Float} (ws : List Nat) (bits : List UInt64)
    (hl : ws.length = xs.size) (hbl : bits.length = xs.size)
    (hof : ∀ i (hb : i < bits.length) (hx : i < xs.size), Float.ofBits bits[i] = xs[i])
    (hok : ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size))
    (hsz : WordAt view (p + Layout.offSize) xs.size)
    (hws : WordsAt view (p + Layout.arrayDataOff) ws)
    (hbox : ∀ i (hw : i < ws.length) (hb : i < bits.length),
      ObjAddrOK A ws[i] 16 ∧ view (ws[i] + Layout.offTag) = some 0 ∧
        WordAt view (ws[i] + Layout.ctorObjsOff) bits[i].toNat)
    (hdis : ∀ i j (hi : i < ws.length) (hj : j < ws.length), ws[i] ≠ ws[j] →
      ws[i] + 16 ≤ ws[j] ∨ ws[j] + 16 ≤ ws[i])
    (hdisA : ∀ i (hi : i < ws.length),
      ws[i] + 16 ≤ p ∨ p + (Layout.arrayDataOff + 8 * xs.size) ≤ ws[i]) :
    p ⇝[A; view] xs :=
  IsArray.ofView_float ws bits hl hbl hof hok hsz hws hbox hdis hdisA

/-- An `Array α`, for a local element type, from its footprint and its
elements seen in one heap `H₀` (`IsArray.ofView`). -/
theorem ValueAt.array_ofView {α : Type} [LeanRepr α] [LeanRepr.Local α] {xs : Array α}
    (ws : List Nat) (hl : ws.length = xs.size)
    (hok : ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size))
    (hsz : WordAt view (p + Layout.offSize) xs.size)
    (hws : WordsAt view (p + Layout.arrayDataOff) ws) (H₀ : LeanHeap)
    (hel : ∀ i (hw : i < ws.length) (hx : i < xs.size),
      EncodesView A H₀ (· = ws[i]) view ∧ LeanRepr.boxed H₀ xs[i] ws[i])
    (hword : ∀ w ∈ ws, (IsScalar w ∧ w < 2 ^ 64) ∨ H₀.Live w)
    (hdisA : ∀ a o, Reachable H₀ (· ∈ ws) a → H₀ a = some o →
      a + o.extent ≤ p ∨ p + (Layout.arrayDataOff + 8 * xs.size) ≤ a) :
    p ⇝[A; view] xs :=
  IsArray.ofView ws hl hok hsz hws H₀ hel hword hdisA

/-- The empty array of any element type, from its `m_size` of 0. -/
theorem ValueAt.arrayEmpty_ofView {α : Type} [LeanRepr α]
    (hok : ObjAddrOK A p Layout.arrayDataOff) (hsz : WordAt view (p + Layout.offSize) 0) :
    p ⇝[A; view] (#[] : Array α) :=
  IsArray.ofView_empty hok hsz

set_option linter.unusedSimpArgs false in
/-- A view holding a box's tag byte (0) at `p + 7` and payload word `v`
at `p + 8` sees a heap holding that box at `p`. -/
theorem boxedBytes_ofView {v : Nat} (hok : ObjAddrOK A p 16)
    (ht : view (p + Layout.offTag) = some 0) (hw : WordAt view (p + Layout.ctorObjsOff) v) :
    ∃ H, EncodesView A H (· = p) view ∧ BoxedBytes H p (leBytes 8 v) := by
  have hbWF : (boxObj v).WF ∧ (boxObj v).extent = 16 := by
    simp [boxObj, Obj.WF, Obj.extent, ObjBody.fields, align8, Layout.ctorObjsOff, Layout.intMin,
      Layout.intMax, Layout.maxCtorTag, Layout.maxCtorScalarsSize]
  have hok' := hok
  have _htl := A.top_le; simp only [ObjAddrOK] at hok'
  refine ⟨.ofList [(p, boxObj v)],
    (encodesView_ofList_iff (by simp) (· = p) view).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨hbWF.2 ▸ hok, hbWF.1, trivial⟩
  · simp [boxObj, ObjBody.refs, ObjBody.fields]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    intro _
    simp only [FootAt, boxObj, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, wordBytes, List.flatMap_nil, List.nil_append]
    exact ⟨byteAt_single ht, hw⟩
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, (boxObj v).1, by simp [LeanHeap.ofList, List.lookup, boxObj],
      rfl, rfl⟩

/-- A view holding a `UInt64` at `p + 8`, and the box's tag byte 0 at
`p + 7`, with `p` a 16-byte object address, holds the box. -/
theorem ValueAt.uint64_ofView {x : UInt64} (hok : ObjAddrOK A p 16)
    (ht : view (p + Layout.offTag) = some 0)
    (hw : WordAt view (p + Layout.ctorObjsOff) x.toNat) : p ⇝[A; view] x :=
  boxedBytes_ofView hok ht hw

/-- A view holding a binary64 encoding of a `Float` at `p + 8`, and the
box's tag byte 0 at `p + 7`, with `p` a 16-byte object address, holds
the box. -/
theorem ValueAt.float_ofView {x : Float} (bits : UInt64) (hx : Float.ofBits bits = x)
    (hok : ObjAddrOK A p 16) (ht : view (p + Layout.offTag) = some 0)
    (hw : WordAt view (p + Layout.ctorObjsOff) bits.toNat) : p ⇝[A; view] x :=
  let ⟨H, hV, hb⟩ := boxedBytes_ofView hok ht hw; ⟨H, hV, bits, hx, hb⟩

end Converse

/-! ## `simp` with a read fact's hypothesis -/

section InScope

/-- The address profile of the proofs in scope, for `simp`. A read lemma
such as `ValueAt.byteArray_size` gives a fact about the bytes from
`h : p ⇝[A; view] b`, where the profile `A` appears only in `h`. So when
`simp` meets the fact it cannot discharge the side condition
`p ⇝[?A; view] b`, because `simp` does not discharge a side condition
that has a metavariable, and `simp [h]` does not use the lemma. The
lemmas of this section are the `simp` forms of the read lemmas. They take
`A` from this class (an `outParam`, so instance search assigns it), and
then `h` discharges the side condition. A local instance fixes the
profile:
`instance : AddrProfile.InScope .aarch64_va48 := ⟨⟩` for a concrete
profile; for a profile variable `A`, an instance argument
`[AddrProfile.InScope A]` or, inside a proof,
`letI : AddrProfile.InScope A := ⟨⟩` (a declared instance's `outParam`
must be concrete). Without one, apply the read lemmas, or use
`simp (disch := assumption)`, with which the read lemmas, themselves
`@[simp]`, fire. The class has no content: an instance for the wrong
profile only makes the side condition unprovable. -/
class AddrProfile.InScope (A : outParam AddrProfile) : Prop

variable {view : ByteReader} {p : Nat}

@[simp] theorem ValueAt.InScope.byteArray_size [AddrProfile.InScope A] {b : ByteArray} (h : p ⇝[A; view] b) :
    WordAt view (p + Layout.offSize) b.size := h.byteArray_size

@[simp] theorem ValueAt.InScope.byteArray_bytes [AddrProfile.InScope A] {b : ByteArray} (h : p ⇝[A; view] b) :
    BytesAt view (p + Layout.sarrayDataOff) b.data.toList := h.byteArray_bytes

@[simp] theorem ValueAt.InScope.string_utf8ByteSize [AddrProfile.InScope A] {s : String} (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offSize) (s.utf8ByteSize + 1) := h.string_utf8ByteSize

@[simp] theorem ValueAt.InScope.string_length [AddrProfile.InScope A] {s : String} (h : p ⇝[A; view] s) :
    WordAt view (p + Layout.offLength) s.length := h.string_length

@[simp] theorem ValueAt.InScope.string_toByteArray [AddrProfile.InScope A] {s : String} (h : p ⇝[A; view] s) :
    BytesAt view (p + Layout.stringDataOff) s.toByteArray.data.toList := h.string_toByteArray

@[simp] theorem ValueAt.InScope.floatArray_size [AddrProfile.InScope A] {a : FloatArray} (h : p ⇝[A; view] a) :
    WordAt view (p + Layout.offSize) a.data.size := h.floatArray_size

@[simp] theorem ValueAt.InScope.array_size [AddrProfile.InScope A] {α : Type} [LeanRepr α] {xs : Array α} (h : p ⇝[A; view] xs) :
    WordAt view (p + Layout.offSize) xs.size := h.array_size

@[simp] theorem ValueAt.InScope.uint64_payload [AddrProfile.InScope A] {x : UInt64} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toNat := h.uint64_payload

@[simp] theorem ValueAt.InScope.usize_payload [AddrProfile.InScope A] {x : USize} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toNat := h.usize_payload

@[simp] theorem ValueAt.InScope.int64_payload [AddrProfile.InScope A] {x : Int64} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toUInt64.toNat := h.int64_payload

@[simp] theorem ValueAt.InScope.isize_payload [AddrProfile.InScope A] {x : ISize} (h : p ⇝[A; view] x) :
    WordAt view (p + Layout.ctorObjsOff) x.toUSize.toNat := h.isize_payload

end InScope

end LeanObjectModel
