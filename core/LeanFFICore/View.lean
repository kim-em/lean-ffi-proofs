/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Frame
public import LeanFFICore.Footprint
public import LeanFFICore.Repr.Decide

/-!
# `EncodesView`: the heap seen through its footprint

`Encodes H rd` reads every byte the runtime writes for an object of `H`:
its header, `m_rc` included, an array's `m_capacity` and a string's NUL.
A routine that reads only some of them sees a memory that holds only
those. `EncodesView H view` says that `view` agrees, on the footprint of
every object of `H` (`Obj.footprint`), with some reader that encodes
`H`. Outside the footprint `view` may be undefined, or hold anything.

This is how `asm_extern` states its object facts: its memory is one
snapshot, so it must not hold bytes another thread may change during a
call (`m_rc`), nor bytes a routine may not rely on (the NUL), lest a
proof rely on them.

- **Footprint lemmas.** `IsByteArray.footprintView` ... `IsArray.footprintView`,
  and for the boxes of an array's elements `BoxedBytes.footprintView`
  (`IsArray.footprintView_uint64`, `IsArray.footprintView_float`).
- **Monotonicity.** `EncodesView.mono`: a view that holds more bytes.
- **Uniqueness.** `IsByteArray.unique` ... `IsArray.unique`: the value
  at an address is determined by the footprint, in any heap.
- **Converse.** `encodesView_ofList_iff`: for a finite heap, a decidable
  form, which reads only the view's footprints (the reader that encodes
  the heap is built, `readerOf`). `IsByteArray.ofView`: a view holding a
  `ByteArray`'s footprint sees some heap holding it.
-/

@[expose] public section

namespace LeanFFI

/-! ## The footprint -/

/-- The footprint of an object: the spans of its bytes that a reader of
its value may read, each as its offset from the object's address and the
bytes the runtime keeps there. Each is fixed while the object is shared.

- A scalar array: `m_size`, and its data.
- A string: `m_size`, `m_length` and the UTF-8 bytes, not the NUL.
- An array: `m_size`, and its element words.
- A constructor object: its object fields and its scalar area, not the
  padding after them. The fields are what a reader of a `List` or an
  `Option` reads, and none changes while the object is shared. A boxed `UInt64`, `USize` or `Float` (`BoxedBytes`)
  is one, so the footprint of an array's elements includes the eight
  payload bytes of each box.
- An opaque object: nothing. A thunk's slots, a ref's value and a task's
  value change while they are shared (another thread evaluates the
  thunk, or sets the ref). A closure's fields do not, but no
  representation reads them. Big numbers, tasks and external objects are
  not encoded at all (`BodyAt`).

No header is part of a footprint: `m_rc` changes while an object is
shared, and the representations read only `m_tag` and `m_other` from
the heap (`H`), not from bytes. Nor is an array's or a string's
`m_capacity`. -/
def Obj.footprint : Obj → List (Nat × List UInt8)
  | (_, .ctor objs scalars) => [(Layout.ctorObjsOff, wordBytes objs ++ scalars)]
  | (_, .array _ elems) =>
    [(Layout.offSize, leBytes 8 elems.length), (Layout.arrayDataOff, wordBytes elems)]
  | (h, .sarray _ data) =>
    [(Layout.offSize, leBytes 8 (data.length / h.elemSize)), (Layout.sarrayDataOff, data)]
  | (_, .string _ length data) =>
    [(Layout.offSize, leBytes 8 (data.length + 1)), (Layout.offLength, leBytes 8 length),
      (Layout.stringDataOff, data)]
  | (_, .sealed ..) => []

/-- `view` holds the footprint of `o` at `a`. -/
def FootAt (view : ByteReader) (a : Nat) (o : Obj) : Prop :=
  ∀ s ∈ o.footprint, BytesAt view (a + s.1) s.2

instance (view : ByteReader) (a : Nat) (o : Obj) : Decidable (FootAt view a o) := by
  unfold FootAt; infer_instance

/-- `view` agrees with `rd` on the footprint of every object of `H`. -/
def FootAgree (H : LeanHeap) (rd view : ByteReader) : Prop :=
  ∀ a o, H a = some o → ∀ s ∈ o.footprint, Agree rd view (a + s.1) s.2.length

/-- The byte reader `view` agrees, on the footprint of every object of
`H` (all of them: `H` is the heap the caller's state describes), with
some reader that encodes `H`. Outside the footprints it is
unconstrained. -/
def EncodesView (H : LeanHeap) (view : ByteReader) : Prop :=
  ∃ rd, Encodes H rd ∧ FootAgree H rd view

/-! ## Basic facts -/

variable {H H' : LeanHeap} {rd view view' : ByteReader} {p : Nat}

theorem Agree.bytesAt {b : Nat} {bs : List UInt8} (hag : Agree rd view b bs.length)
    (h : BytesAt rd b bs) : BytesAt view b bs :=
  h.frame hag (Nat.le_refl _) (Nat.le_refl _)

theorem BytesAt.agree {b : Nat} {bs : List UInt8} (h : BytesAt rd b bs)
    (h' : BytesAt view b bs) : Agree rd view b bs.length := fun x h1 h2 => by
  have e := h (x - b) (by omega)
  have e' := h' (x - b) (by omega)
  rw [Nat.add_sub_cancel' h1] at e e'
  rw [e, e']

theorem ByteArray.ext_toList {x y : ByteArray} (h : x.data.toList = y.data.toList) : x = y := by
  obtain ⟨a⟩ := x; obtain ⟨b⟩ := y
  exact congrArg ByteArray.mk (Array.toList_inj.mp h)

/-- Two byte lists of the same length at the same address are equal. -/
theorem BytesAt.unique {a : Nat} {bs bs' : List UInt8} (h : BytesAt rd a bs)
    (h' : BytesAt rd a bs') (hl : bs.length = bs'.length) : bs = bs' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := (h i h1).symm.trans (h' i h2)
  exact Option.some.inj this

/-- Two words below `2 ^ 64` at the same address are equal. -/
theorem WordAt.unique {a v v' : Nat} (h : WordAt rd a v) (h' : WordAt rd a v')
    (hv : v < 2 ^ 64) (hv' : v' < 2 ^ 64) : v = v' := by
  have e := BytesAt.unique h h' (by simp)
  have := congrArg ofLeBytes e
  rw [ofLeBytes_leBytes, ofLeBytes_leBytes, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at this
  exact this

/-- An encoded object's footprint holds its bytes. -/
theorem ObjAt.footAt {a : Nat} {o : Obj} (h : ObjAt rd a o) : FootAt rd a o := by
  obtain ⟨-, -, -, hbody⟩ := h
  obtain ⟨hd, b⟩ := o
  intro s hs
  cases b with
  | ctor objs sc =>
    simp only [Obj.footprint, List.mem_singleton] at hs; subst hs
    obtain ⟨h1, h2⟩ := hbody
    exact BytesAt.append.mpr ⟨h1, by simpa [wordBytes_length, Nat.add_assoc] using h2⟩
  | array cap elems =>
    simp only [Obj.footprint, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨h1, -, h3⟩ := hbody
    rcases hs with rfl | rfl
    · exact h1
    · exact h3
  | sarray cap data =>
    simp only [Obj.footprint, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨h1, -, h3⟩ := hbody
    rcases hs with rfl | rfl
    · exact h1
    · exact h3
  | string cap len data =>
    simp only [Obj.footprint, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨h1, -, h3, h4⟩ := hbody
    rcases hs with rfl | rfl | rfl
    · exact h1
    · exact h3
    · exact (BytesAt.append.mp h4).1
  | sealed => simp [Obj.footprint] at hs

/-- `EncodesView` is: some reader encodes `H`, and `view` holds the
footprint of every object of `H`. -/
theorem encodesView_iff :
    EncodesView H view ↔ (∃ rd, Encodes H rd) ∧ ∀ a o, H a = some o → FootAt view a o := by
  constructor
  · rintro ⟨rd, hE, hag⟩
    exact ⟨⟨rd, hE⟩, fun a o h s hs => (hag a o h s hs).bytesAt ((hE.objAt h).footAt s hs)⟩
  · rintro ⟨⟨rd, hE⟩, hf⟩
    exact ⟨rd, hE, fun a o h s hs => ((hE.objAt h).footAt s hs).agree (hf a o h s hs)⟩

/-- A reader that encodes `H` is a view of it. -/
theorem Encodes.toView (hE : Encodes H rd) : EncodesView H rd :=
  ⟨rd, hE, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem EncodesView.footAt (hV : EncodesView H view) {a : Nat} {o : Obj} (h : H a = some o) :
    FootAt view a o :=
  (encodesView_iff.mp hV).2 a o h

/-- Some reader encodes the heap of a view. -/
theorem EncodesView.encodes (hV : EncodesView H view) : ∃ rd, Encodes H rd :=
  (encodesView_iff.mp hV).1

/-- **Monotonicity**: a view that holds every byte `view` holds, and
maybe more, is a view of the same heap. -/
theorem EncodesView.mono (hV : EncodesView H view)
    (hext : ∀ x b, view x = some b → view' x = some b) : EncodesView H view' := by
  refine encodesView_iff.mpr ⟨hV.encodes, fun a o h s hs i hi => ?_⟩
  exact hext _ _ (hV.footAt h s hs i hi)

/-- A view that agrees with `view` on the footprint of `H` is a view of
`H`. -/
theorem EncodesView.congr (hV : EncodesView H view) (hag : FootAgree H view view') :
    EncodesView H view' :=
  encodesView_iff.mpr ⟨hV.encodes, fun a o h s hs => (hag a o h s hs).bytesAt (hV.footAt h s hs)⟩

/-! ## Footprint lemmas over a view

The lemmas of `LeanFFICore.Footprint`, from `EncodesView` in place of
`Encodes`. Each concludes over `view`. -/

/-- The footprint of a `ByteArray`: `m_size` and the bytes. -/
theorem IsByteArray.footprintView {x : ByteArray} (hV : EncodesView H view)
    (h : IsByteArray H p x) :
    ObjAddrOK p (Layout.sarrayDataOff + x.size) ∧ WordAt view (p + Layout.offSize) x.size ∧
      BytesAt view (p + Layout.sarrayDataOff) x.data.toList := by
  obtain ⟨rd, hE⟩ := hV.encodes
  refine ⟨(h.footprint hE).1, ?_⟩
  obtain ⟨-, hdr, cap, hH, _, he⟩ := h
  have hf := hV.footAt hH
  simp only [FootAt, Obj.footprint, he, Nat.div_one, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  have hs : x.size = x.data.toList.length := by rw [Array.length_toList]; rfl
  exact ⟨hs ▸ hf.1, hf.2⟩

/-- The footprint of a `FloatArray`: `m_size`, and one binary64
encoding of each element. -/
theorem IsFloatArray.footprintView {x : FloatArray} (hV : EncodesView H view)
    (h : IsFloatArray H p x) :
    ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
      ObjAddrOK p (Layout.sarrayDataOff + 8 * ws.length) ∧
      WordAt view (p + Layout.offSize) ws.length ∧
      BytesAt view (p + Layout.sarrayDataOff) (wordBytes (ws.map UInt64.toNat)) := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨ws, hws, hok, -⟩ := h.footprint hE
  obtain ⟨-, hdr, cap, ws', hws', hH, _, he⟩ := h
  have hf := hV.footAt hH
  simp only [FootAt, Obj.footprint, he, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, wordBytes_length, List.length_map] at hf
  rw [Nat.mul_div_cancel_left _ (by decide)] at hf
  refine ⟨ws', hws', ?_, hf.1, hf.2⟩
  have hl : ws'.length = ws.length := by
    have := congrArg List.length (hws'.trans hws.symm)
    simpa using this
  rwa [hl]

/-- The footprint of a `String`: `m_size` (the bytes and the NUL),
`m_length` (the number of characters) and the UTF-8 bytes, without the
NUL. -/
theorem IsString.footprintView {s : String} (hV : EncodesView H view) (h : IsString H p s) :
    ObjAddrOK p (Layout.stringDataOff + s.toUTF8.size) ∧
      WordAt view (p + Layout.offSize) (s.toUTF8.size + 1) ∧
      WordAt view (p + Layout.offLength) s.length ∧
      BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList := by
  obtain ⟨rd, hE⟩ := hV.encodes
  refine ⟨(h.footprint hE).1, ?_⟩
  obtain ⟨-, hdr, cap, hH, _⟩ := h
  have hf := hV.footAt hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  have hs : s.toUTF8.size = s.toUTF8.data.toList.length := by rw [Array.length_toList]; rfl
  exact ⟨hs ▸ hf.1, hf.2.1, hf.2.2⟩

/-- The immediate footprint of an `Array α`: `m_size` and the element
words, each of which represents its element in `H`. The bytes of boxed
elements are `BoxedBytes.footprintView`'s. -/
theorem IsArray.footprintView {α : Type} [LeanRepr α] {xs : Array α} (hV : EncodesView H view)
    (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), LeanRepr.boxed H xs[i] ws[i] := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, -, hok, -⟩ := h.footprint hE
  obtain ⟨-, hdr, cap, ws, hH, _, hlen, hel⟩ := h
  have hf := hV.footAt hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  exact ⟨ws, hlen, hok, hlen ▸ hf.1, hf.2, hel⟩

/-- The footprint of a box (`lean_box_uint64`, `lean_box_float`, ...):
its payload bytes at offset 8. Its header is not part of it. -/
theorem BoxedBytes.footprintView {w : Nat} {bs : List UInt8} (hV : EncodesView H view)
    (h : BoxedBytes H w bs) :
    ObjAddrOK w (Layout.ctorObjsOff + bs.length) ∧ BytesAt view (w + Layout.ctorObjsOff) bs := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, hdr, hH, -, -⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, -⟩ := hE.objAt hH
  have hf := hV.footAt hH
  simp only [FootAt, Obj.footprint, List.mem_singleton, forall_eq, wordBytes, List.flatMap_nil,
    List.nil_append] at hf
  refine ⟨⟨h0, h8, ?_⟩, hf⟩
  have := align8_ge (Layout.ctorObjsOff + 8 * ([] : List Nat).length + bs.length)
  simp only [Obj.extent] at hext
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this hext
  omega

/-- A boxed `UInt64` (or `USize`, `Int64`, `ISize`): an object of 16
bytes whose payload at offset 8 is the value. -/
theorem BoxedBytes.word_footprintView {w v : Nat} (hV : EncodesView H view)
    (h : BoxedBytes H w (leBytes 8 v)) :
    ObjAddrOK w 16 ∧ WordAt view (w + Layout.ctorObjsOff) v := by
  have := h.footprintView hV
  simpa [Layout.ctorObjsOff, WordAt] using this

/-- The full footprint of an `Array UInt64`: `m_size`, the element
words, and at each the box's payload, the element. -/
theorem IsArray.footprintView_uint64 {xs : Array UInt64} (hV : EncodesView H view)
    (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size),
        ObjAddrOK ws[i] 16 ∧ WordAt view (ws[i] + Layout.ctorObjsOff) xs[i].toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV
  exact ⟨ws, hl, hok, hsz, hws, fun i hw hx => (hel i hw hx).word_footprintView hV⟩

/-- The full footprint of an `Array Float`: `m_size`, the element
words, and at each the box's payload, some binary64 encoding of the
element. -/
theorem IsArray.footprintView_float {xs : Array Float} (hV : EncodesView H view)
    (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), ∃ bits : UInt64, Float.ofBits bits = xs[i] ∧
        ObjAddrOK ws[i] 16 ∧ WordAt view (ws[i] + Layout.ctorObjsOff) bits.toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV
  refine ⟨ws, hl, hok, hsz, hws, fun i hw hx => ?_⟩
  obtain ⟨bits, hb, hbx⟩ := hel i hw hx
  exact ⟨bits, hb, hbx.word_footprintView hV⟩

/-! ## Uniqueness

The value at an address is determined by the bytes of its footprint:
two representation facts, in two heaps, under views that agree on the
first heap's footprint, give the same value. `LeanRepr.ViewUnique α`
says so of an element type, which `IsArray.unique` needs. -/

/-- The boxed representation of `α` is determined by a view: in any two
heaps that the view sees, a word represents at most one value. -/
def LeanRepr.ViewUnique (α : Type) [LeanRepr α] : Prop :=
  ∀ (view : ByteReader) (H H' : LeanHeap) (x y : α) (w : Nat), EncodesView H view →
    LeanRepr.boxed H x w → EncodesView H' view → LeanRepr.boxed H' y w → x = y

theorem IsByteArray.unique {x y : ByteArray} (hV : EncodesView H view) (h : IsByteArray H p x)
    (hV' : EncodesView H' view') (h' : IsByteArray H' p y) (hag : FootAgree H view view') :
    x = y := by
  obtain ⟨hok, hsz, hd⟩ := h.footprintView (hV.congr hag)
  obtain ⟨hok', hsz', hd'⟩ := h'.footprintView hV'
  simp only [ObjAddrOK, addrSpace, Layout.sarrayDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : x.data.toList.length = y.data.toList.length := by
    simp only [Array.length_toList]; exact hs
  exact ByteArray.ext_toList (hd.unique hd' hl)

theorem IsFloatArray.unique {x y : FloatArray} (hV : EncodesView H view)
    (h : IsFloatArray H p x) (hV' : EncodesView H' view') (h' : IsFloatArray H' p y)
    (hag : FootAgree H view view') : x = y := by
  obtain ⟨ws, hws, hok, hsz, hd⟩ := h.footprintView (hV.congr hag)
  obtain ⟨ws', hws', hok', hsz', hd'⟩ := h'.footprintView hV'
  simp only [ObjAddrOK, addrSpace, Layout.sarrayDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have e := hd.unique hd' (by simp [hs])
  have hlt : ∀ (vs : List UInt64), ∀ n ∈ vs.map UInt64.toNat, n < 2 ^ 64 := by
    intro vs n hn
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hn
    exact v.toNat_lt
  have e2 := congrArg toWords e
  rw [toWords_wordBytes _ (hlt ws), toWords_wordBytes _ (hlt ws')] at e2
  have e3 : ws = ws' := (List.map_inj_right fun a b h => UInt64.toNat_inj.mp h).mp e2
  subst e3
  have : x.data.toList = y.data.toList := hws.symm.trans hws'
  cases x; cases y; simp_all

theorem IsString.unique {s t : String} (hV : EncodesView H view) (h : IsString H p s)
    (hV' : EncodesView H' view') (h' : IsString H' p t) (hag : FootAgree H view view') :
    s = t := by
  obtain ⟨hok, hsz, -, hd⟩ := h.footprintView (hV.congr hag)
  obtain ⟨hok', hsz', -, hd'⟩ := h'.footprintView hV'
  simp only [ObjAddrOK, addrSpace, Layout.stringDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : s.toUTF8.data.toList.length = t.toUTF8.data.toList.length := by
    simp only [Array.length_toList]; show s.toUTF8.size = t.toUTF8.size; omega
  have e2 : s.toUTF8 = t.toUTF8 := ByteArray.ext_toList (hd.unique hd' hl)
  exact String.toByteArray_inj.mp (by simpa using e2)

theorem IsArray.unique {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) {xs ys : Array α}
    (hV : EncodesView H view) (h : IsArray H p xs) (hV' : EncodesView H' view')
    (h' : IsArray H' p ys) (hag : FootAgree H view view') : xs = ys := by
  have hV2 := hV.congr hag
  obtain ⟨-, -, hok, -⟩ := h.footprintView hV2
  obtain ⟨-, -, hok', -⟩ := h'.footprintView hV'
  obtain ⟨-, hdr, cap, ws, hH, -, hl, hel⟩ := h
  obtain ⟨-, hdr', cap', ws', hH', -, hl', hel'⟩ := h'
  have hf := hV2.footAt hH
  have hf' := hV'.footAt hH'
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf hf'
  simp only [ObjAddrOK, addrSpace, Layout.arrayDataOff] at hok hok'
  have hs : ws.length = ws'.length := WordAt.unique hf.1 hf'.1 (by omega) (by omega)
  -- The element words are below `2 ^ 64` (`Obj.WF`), so their bytes give them.
  obtain ⟨rd, hE⟩ := hV2.encodes
  obtain ⟨rd', hE'⟩ := hV'.encodes
  have hlt : ∀ w ∈ ws, w < 2 ^ 64 := (hE.objAt hH).2.1.2.2.2.2.2.1
  have hlt' : ∀ w ∈ ws', w < 2 ^ 64 := (hE'.objAt hH').2.1.2.2.2.2.2.1
  have e := congrArg toWords (BytesAt.unique hf.2 hf'.2 (by simp [hs]))
  rw [toWords_wordBytes _ hlt, toWords_wordBytes _ hlt'] at e
  subst e
  apply Array.ext (hl.symm.trans hl')
  intro i hx hy
  exact hα view' H H' _ _ _ hV2 (hel i (hl ▸ hx) hx) hV' (hel' i (hl ▸ hx) hy)

theorem FootAgree.refl : FootAgree H view view := fun _ _ _ _ _ _ _ _ => rfl

/-! ### Element types whose values a view determines -/

theorem viewUnique_byteArray : LeanRepr.ViewUnique ByteArray :=
  fun _ _ _ _ _ _ hV h hV' h' => IsByteArray.unique hV h hV' h' .refl

theorem viewUnique_floatArray : LeanRepr.ViewUnique FloatArray :=
  fun _ _ _ _ _ _ hV h hV' h' => IsFloatArray.unique hV h hV' h' .refl

theorem viewUnique_string : LeanRepr.ViewUnique String :=
  fun _ _ _ _ _ _ hV h hV' h' => IsString.unique hV h hV' h' .refl

theorem viewUnique_array {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) :
    LeanRepr.ViewUnique (Array α) :=
  fun _ _ _ _ _ _ hV h hV' h' => IsArray.unique hα hV h hV' h' .refl

theorem viewUnique_uint8 : LeanRepr.ViewUnique UInt8 := by
  intro _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt8.toNat_inj.mp this

theorem viewUnique_uint16 : LeanRepr.ViewUnique UInt16 := by
  intro _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt16.toNat_inj.mp this

theorem viewUnique_uint32 : LeanRepr.ViewUnique UInt32 := by
  intro _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt32.toNat_inj.mp this

theorem viewUnique_uint64 : LeanRepr.ViewUnique UInt64 := by
  intro view _ _ x y w hV h hV' h'
  have e := (BoxedBytes.word_footprintView hV h).2.unique
    (BoxedBytes.word_footprintView hV' h').2 x.toNat_lt y.toNat_lt
  exact UInt64.toNat_inj.mp e

theorem viewUnique_float : LeanRepr.ViewUnique Float := by
  intro view _ _ x y w hV h hV' h'
  obtain ⟨b, rfl, hb⟩ := h
  obtain ⟨b', rfl, hb'⟩ := h'
  have e := (BoxedBytes.word_footprintView hV hb).2.unique
    (BoxedBytes.word_footprintView hV' hb').2 b.toNat_lt b'.toNat_lt
  rw [UInt64.toNat_inj.mp e]

/-! ## The converse, for a finite heap

`Obj.encode o` is the bytes of `o` up to the end of its last field
(the padding and the capacity beyond it are left out, and a closure's
`m_fun` and `m_arity` are zero). The reader `readerOf l` holds them for
every object of `l`, so a finite heap that is well formed, closed and
disjoint is encoded, and a view of it needs only the footprints
(`encodesView_ofList_iff`). -/

/-- An object `Encodes` can hold: not a big number, a task or an
external object (`BodyAt`). -/
def Obj.Encodable : Obj → Prop
  | (_, .sealed .mpz _ _) | (_, .sealed .task _ _) | (_, .sealed .external _ _) => False
  | _ => True

instance (o : Obj) : Decidable o.Encodable := by
  obtain ⟨h, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> (unfold Obj.Encodable; infer_instance)
  | _ => unfold Obj.Encodable; infer_instance

/-- The bytes of an encodable object, from its address to the end of its
last field. -/
def Obj.encode : Obj → List UInt8
  | (h, .ctor objs scalars) => hdrBytes h ++ (wordBytes objs ++ scalars)
  | (h, .array cap elems) =>
    hdrBytes h ++ (leBytes 8 elems.length ++ (leBytes 8 cap ++ wordBytes elems))
  | (h, .sarray cap data) =>
    hdrBytes h ++ (leBytes 8 (data.length / h.elemSize) ++ (leBytes 8 cap ++ data))
  | (h, .string cap length data) =>
    hdrBytes h ++ (leBytes 8 (data.length + 1) ++ (leBytes 8 cap ++ (leBytes 8 length ++
      (data ++ [0]))))
  | (h, .sealed .closure _ fields) =>
    hdrBytes h ++ (List.replicate 10 0 ++ (leBytes 2 fields.length ++
      (List.replicate 4 0 ++ wordBytes fields)))
  | (h, .sealed _ _ fields) => hdrBytes h ++ wordBytes fields

theorem BytesAt.addr {a b : Nat} {bs : List UInt8} (h : BytesAt rd a bs) (e : a = b) :
    BytesAt rd b bs := e ▸ h

set_option linter.unusedSimpArgs false in
/-- An object's bytes end within its extent. -/
theorem Obj.encode_length_le {o : Obj} (hwf : o.WF) : o.encode.length ≤ o.extent := by
  obtain ⟨h, b⟩ := o
  simp only [Obj.WF] at hwf
  obtain ⟨-, -, -, -, -, -, hw⟩ := hwf
  cases b with
  | ctor objs sc =>
    have := align8_ge (Layout.ctorObjsOff + 8 * objs.length + sc.length)
    simp only [Obj.encode, Obj.extent, List.length_append, hdrBytes_length, wordBytes_length,
      Layout.ctorObjsOff] at this ⊢
    omega
  | array cap elems =>
    simp only [Obj.encode, Obj.extent, List.length_append, hdrBytes_length, wordBytes_length,
      leBytes_length, Layout.arrayDataOff] at hw ⊢
    omega
  | sarray cap data =>
    simp only [Obj.encode, Obj.extent, List.length_append, hdrBytes_length, leBytes_length,
      Layout.sarrayDataOff] at hw ⊢
    omega
  | string cap len data =>
    simp only [Obj.encode, Obj.extent, List.length_append, hdrBytes_length, leBytes_length,
      List.length_cons, List.length_nil, Layout.stringDataOff] at hw ⊢
    omega
  | sealed k size fs =>
    cases k <;>
      simp_all [Obj.encode, Obj.extent, hdrBytes_length, wordBytes_length, OpaqueKind.fixedSize,
        OpaqueKind.slots] <;> omega

set_option linter.unusedSimpArgs false in
/-- A reader that holds an encodable object's bytes holds the object. -/
theorem ObjAt.of_encode {a : Nat} {o : Obj} (hok : ObjAddrOK a o.extent) (hwf : o.WF)
    (hen : o.Encodable) (h : BytesAt rd a o.encode) : ObjAt rd a o := by
  refine ⟨hok, hwf, ?_⟩
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor objs sc =>
    simp only [Obj.encode, BytesAt.append, hdrBytes_length, wordBytes_length] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3.addr (by simp only [Layout.ctorObjsOff])⟩
  | array cap elems =>
    simp only [Obj.encode, BytesAt.append, hdrBytes_length, leBytes_length] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3.addr (by simp only [Layout.offCapacity]),
      h4.addr (by simp only [Layout.arrayDataOff])⟩
  | sarray cap data =>
    simp only [Obj.encode, BytesAt.append, hdrBytes_length, leBytes_length] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3.addr (by simp only [Layout.offCapacity]),
      h4.addr (by simp only [Layout.sarrayDataOff])⟩
  | string cap len data =>
    simp only [Obj.encode, BytesAt.append, hdrBytes_length, leBytes_length] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, h3.addr (by simp only [Layout.offCapacity]),
      h4.addr (by simp only [Layout.offLength]),
      (BytesAt.append.mpr h5).addr (by simp only [Layout.stringDataOff])⟩
  | sealed k size fs =>
    cases k with
    | closure =>
      simp only [Obj.encode, BytesAt.append, hdrBytes_length, leBytes_length,
        List.length_replicate] at h
      obtain ⟨h1, -, h3, -, h5⟩ := h
      exact ⟨h1, h3.addr (by omega), h5.addr (by omega)⟩
    | thunk | ref =>
      simp only [Obj.encode, BytesAt.append, hdrBytes_length] at h
      exact h
    | mpz | task | external => exact absurd hen id

/-- The reader of a finite heap: at each address, the byte of the first
object of `l` whose bytes cover it. -/
def readerOf (l : List (Nat × Obj)) : ByteReader := fun x =>
  match l.find? (fun q => decide (q.1 ≤ x ∧ x < q.1 + q.2.encode.length)) with
  | some q => q.2.encode[x - q.1]?
  | none => none

theorem readerOf_bytesAt {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (hwf : ∀ q ∈ l, q.2.WF)
    (hdis : ∀ q ∈ l, ∀ r ∈ l, q.1 ≠ r.1 → q.1 + q.2.extent ≤ r.1 ∨ r.1 + r.2.extent ≤ q.1)
    {q : Nat × Obj} (hq : q ∈ l) : BytesAt (readerOf l) q.1 q.2.encode := by
  intro i hi
  simp only [readerOf]
  have hsome : (l.find? (fun r => decide (r.1 ≤ q.1 + i ∧ q.1 + i < r.1 + r.2.encode.length))).isSome := by
    rw [List.find?_isSome]; exact ⟨q, hq, by simp; omega⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  rw [hr]
  have hrl := List.mem_of_find?_eq_some hr
  have hrp := List.find?_some hr
  simp only [decide_eq_true_eq] at hrp
  have hqr : q = r := by
    by_cases he : q.1 = r.1
    · have l1 := (lookup_eq_some_iff hnd).mpr (show (q.1, q.2) ∈ l from hq)
      have l2 := (lookup_eq_some_iff hnd).mpr (show (r.1, r.2) ∈ l from hrl)
      rw [he, l2] at l1
      exact Prod.ext he (Option.some.inj l1).symm
    · have := Obj.encode_length_le (hwf q hq)
      have := Obj.encode_length_le (hwf r hrl)
      rcases hdis q hq r hrl he with h | h <;> omega
  subst hqr
  simp [hi]

/-- `EncodesView` of a finite heap, as checks over its list and the
view's footprints. -/
def EncodesViewList (l : List (Nat × Obj)) (view : ByteReader) : Prop :=
  (∀ p ∈ l, ObjAddrOK p.1 p.2.extent ∧ p.2.WF ∧ p.2.Encodable ∧ FootAt view p.1 p.2) ∧
  (∀ p ∈ l, ∀ r ∈ p.2.2.refs, (l.lookup r).isSome) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1)

instance (l : List (Nat × Obj)) (view : ByteReader) : Decidable (EncodesViewList l view) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ObjAt.encodable {a : Nat} {o : Obj} (h : ObjAt rd a o) : o.Encodable := by
  obtain ⟨-, -, -, hb⟩ := h
  obtain ⟨hd, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> first | trivial | exact hb.elim
  | _ => trivial

/-- **Converse**: a view of a finite heap is exactly a well-formed,
closed and disjoint heap of encodable objects whose footprints the view
holds. No byte outside the footprints is needed. -/
theorem encodesView_ofList_iff {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (view : ByteReader) : EncodesView (.ofList l) view ↔ EncodesViewList l view := by
  have hl := fun a o => lookup_eq_some_iff (l := l) hnd (a := a) (o := o)
  constructor
  · intro hV
    obtain ⟨rd, hE⟩ := hV.encodes
    obtain ⟨h1, h2, h3⟩ := (encodes_ofList_iff hnd rd).mp hE
    refine ⟨fun p hp => ?_, h2, h3⟩
    obtain ⟨hok, hwf, -, -⟩ := h1 p hp
    exact ⟨hok, hwf, (h1 p hp).encodable, hV.footAt ((hl _ _).mpr hp)⟩
  · rintro ⟨h1, h2, h3⟩
    refine encodesView_iff.mpr ⟨⟨readerOf l, (encodes_ofList_iff hnd _).mpr ⟨?_, h2, h3⟩⟩, ?_⟩
    · intro p hp
      obtain ⟨hok, hwf, hen, -⟩ := h1 p hp
      exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp)
    · intro a o h
      exact (h1 (a, o) ((hl _ _).mp h)).2.2.2

/-- A view that holds a `ByteArray`'s footprint is a view of a heap
holding it there. -/
theorem IsByteArray.ofView {x : ByteArray}
    (hok : ObjAddrOK p (Layout.sarrayDataOff + x.size))
    (hsz : WordAt view (p + Layout.offSize) x.size)
    (hd : BytesAt view (p + Layout.sarrayDataOff) x.data.toList) :
    ∃ H, EncodesView H view ∧ IsByteArray H p x := by
  let o : Obj := (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray x.size x.data.toList)
  have hs : x.data.toList.length = x.size := by rw [Array.length_toList]; rfl
  have hok' := hok
  simp only [ObjAddrOK, addrSpace, Layout.sarrayDataOff] at hok'
  refine ⟨.ofList [(p, o)], (encodesView_ofList_iff (by simp) view).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, trivial, ?_⟩
    · simpa [o, Obj.extent, ObjHdr.elemSize, Layout.linearMarkMask] using hok
    · simp [o, Obj.WF, ObjHdr.elemSize, Layout.linearMarkMask, Layout.tagScalarArray,
        Layout.intMin, Layout.intMax, ObjBody.fields, hs, Nat.mod_one]
    · simp only [FootAt, o, Obj.footprint, ObjHdr.elemSize, Layout.linearMarkMask,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by simpa [hs, WordAt] using hsz, hd⟩
  · simp [o, ObjBody.refs, ObjBody.fields]
  · simp
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, o.1, x.size, by simp [LeanHeap.ofList, List.lookup, o],
      rfl, rfl⟩

end LeanFFI
