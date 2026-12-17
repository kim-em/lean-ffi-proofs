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
those. `EncodesView H roots view` says that `view` agrees with some
reader that encodes `H`, on the footprint (`Obj.footprint`) of every
object reachable from `roots` through stable edges (`LeanHeap.Reaches`).
Outside those footprints `view` may be undefined, or hold anything.

This is how `asm_extern` states its object facts, as
`∃ H, EncodesView H (· = p) view ∧ IsByteArray H p x`: its memory is one
snapshot, which may hold only bytes that stay fixed during the call.

**What `EncodesView` does not say.** It does not make any byte
unreadable: a reader that encodes all of `H` is a view of it
(`Encodes.toView`), `m_rc` and all. It says only that the view's
footprint bytes are consistent with some encoding. That the snapshot
holds no `m_rc`, `m_capacity` or NUL is the business of whoever builds
the view: `asm_extern`'s snapshot reader, or `maskView`, the encoding
reader restricted to the footprints.

**Stability.** The footprint bytes of the objects reached stay fixed
during the call only under the compiler's and the runtime's ownership
discipline. An object is updated in place (`lean_ctor_set`, the scalar
setters, `lean_array_set`, ...) only through an owned reference whose
count makes it exclusive. A borrowed root adds no count, so it, or a
child owned only by its parent, may well have `m_rc = 1` and pass
`lean_is_exclusive`: stability comes not from that check failing but
from the mutation rule, since no owned reference to it exists apart
from the one keeping the borrow alive, which its owner does not use
during the call. For the same reason nothing frees or tears down such
an object during the call. The setters do not check exclusivity
themselves, so code that calls them without such an owned reference,
or `lean_compacted_region_free` (which overwrites a constructor field
of the region's objects while aliases remain), is outside this model.
The edges followed are only those of objects with this discipline:
constructor fields and array elements. A thunk's, a ref's or a task's
slots change while they are shared (another thread forces the thunk, or
swaps the ref, and may free what only it reached), and a closure's
captures are not followed either.

- **Footprint lemmas.** `IsByteArray.footprintView` ... `IsArray.footprintView`,
  and for the boxes of an array's elements `BoxedBytes.footprintView`
  (`IsArray.footprintView_uint64`, `IsArray.footprintView_float`).
- **Monotonicity.** `EncodesView.mono`: a view that holds more bytes;
  `EncodesView.reroot`: fewer roots.
- **Uniqueness.** `IsByteArray.unique`, `IsFloatArray.unique`,
  `IsString.unique` and `IsArray.unique` for element types with
  `LeanRepr.ViewUnique` (`UInt8` ... `UInt64`, `Float`, `ByteArray`,
  `FloatArray`, `String`, and arrays of these): the value at an address
  is determined by the footprint, in any heap. Not every representation
  is: no header byte is in a footprint, so a constructor's tag is not,
  and `.inl 7` and `.inr 7 : Sum UInt8 UInt8` can have the same
  footprint in two heaps.
- **Converse.** `encodesView_ofList_iff`, for a finite heap, and its
  decidable sufficient form `EncodesViewList.toView`, which reads only
  the view's footprints (the reader that encodes the heap is built,
  `readerOf`). `IsByteArray.ofView`: a view holding a `ByteArray`'s
  footprint sees some heap holding it.
-/

@[expose] public section

namespace LeanFFI

/-! ## The footprint -/

/-- The footprint of an object: the spans of its bytes that a reader of
its value may read, each as its offset from the object's address and the
bytes the runtime keeps there. Each is fixed while the object is shared,
under the ownership discipline of the module docstring.

- A scalar array: `m_size`, and its data.
- A string: `m_size`, `m_length` and the UTF-8 bytes, not the NUL.
- An array: `m_size`, and its element words.
- A constructor object: its object fields and its scalar area, not the
  padding after them. The fields are what a reader of a `List` or an
  `Option` reads. A boxed `UInt64`, `USize` or `Float` (`BoxedBytes`) is
  one, so the footprint of an array's elements includes the eight
  payload bytes of each box.
- An opaque object: nothing. A thunk's slots, a ref's value and a task's
  value change while they are shared. A closure's fields do not, but no
  representation reads them. Big numbers, tasks and external objects are
  not encoded at all (`BodyAt`).

No header byte is part of a footprint (`asm_extern` reads none): `m_rc`
changes while an object is shared, and the representations read
`m_tag` and `m_other` from the heap (`H`), not from bytes. Nor is an
array's or a string's `m_capacity`. -/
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

/-- The stable edges of a body: a constructor's object fields and an
array's elements, which change only while the object is exclusive. Not
a thunk's, a ref's or a task's slots, nor a closure's captures. Tagged
scalars are included; no object is at their (odd) addresses. -/
def ObjBody.stableFields : ObjBody → List Nat
  | .ctor objs _ => objs
  | .array _ elems => elems
  | _ => []

/-- `a` is reachable in `H` from `roots` through stable edges. -/
inductive LeanHeap.Reaches (H : LeanHeap) (roots : Nat → Prop) : Nat → Prop
  | root {a : Nat} : roots a → LeanHeap.Reaches H roots a
  | step {a b : Nat} {o : Obj} : LeanHeap.Reaches H roots a → H a = some o →
      b ∈ o.2.stableFields → LeanHeap.Reaches H roots b

/-- `view` holds the footprint of `o` at `a`. -/
def FootAt (view : ByteReader) (a : Nat) (o : Obj) : Prop :=
  ∀ s ∈ o.footprint, BytesAt view (a + s.1) s.2

instance (view : ByteReader) (a : Nat) (o : Obj) : Decidable (FootAt view a o) := by
  unfold FootAt; infer_instance

/-- `view` agrees with `rd` on the footprint of every object of `H`
reachable from `roots`. -/
def FootAgree (H : LeanHeap) (roots : Nat → Prop) (rd view : ByteReader) : Prop :=
  ∀ a o, H.Reaches roots a → H a = some o → ∀ s ∈ o.footprint, Agree rd view (a + s.1) s.2.length

/-- The byte reader `view` agrees with some reader that encodes `H`, on
the footprint of every object of `H` reachable from `roots` through
stable edges. Outside those footprints it is unconstrained: in
particular this does not say that `m_rc` is unreadable (the module
docstring). -/
def EncodesView (H : LeanHeap) (roots : Nat → Prop) (view : ByteReader) : Prop :=
  ∃ rd, Encodes H rd ∧ FootAgree H roots rd view

/-- The whole heap's view: every object is a root. -/
abbrev EncodesViewAll (H : LeanHeap) (view : ByteReader) : Prop :=
  EncodesView H (fun _ => True) view

/-! ## Basic facts -/

variable {H H' : LeanHeap} {roots roots' : Nat → Prop} {rd view view' : ByteReader} {p : Nat}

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


/-! ## Reachability -/

/-- Reachability from roots that are themselves reachable from `roots`. -/
theorem LeanHeap.Reaches.trans {a : Nat} (h : H.Reaches roots' a)
    (hr : ∀ r, roots' r → H.Reaches roots r) : H.Reaches roots a := by
  induction h with
  | root h => exact hr _ h
  | step _ hH hb ih => exact .step ih hH hb

/-- Every address reaches itself. -/
theorem LeanHeap.Reaches.self {a : Nat} : H.Reaches (· = a) a := .root rfl

/-- Every object is reached from all of the heap. -/
theorem LeanHeap.Reaches.all {a : Nat} : H.Reaches (fun _ => True) a := .root trivial

/-- An array's elements are reached from it. -/
theorem LeanHeap.Reaches.elem {a : Nat} {hdr : ObjHdr} {cap : Nat} {ws : List Nat}
    (h : H.Reaches roots a) (hH : H a = some (hdr, .array cap ws)) {i : Nat} (hi : i < ws.length) :
    H.Reaches roots ws[i] :=
  .step h hH (List.getElem_mem hi)

/-! ## `EncodesView` -/

/-- `EncodesView` is: some reader encodes `H`, and `view` holds the
footprint of every object of `H` reachable from `roots`. -/
theorem encodesView_iff :
    EncodesView H roots view ↔ (∃ rd, Encodes H rd) ∧
      ∀ a o, H.Reaches roots a → H a = some o → FootAt view a o := by
  constructor
  · rintro ⟨rd, hE, hag⟩
    exact ⟨⟨rd, hE⟩, fun a o hr h s hs =>
      (hag a o hr h s hs).bytesAt ((hE.objAt h).footAt s hs)⟩
  · rintro ⟨⟨rd, hE⟩, hf⟩
    exact ⟨rd, hE, fun a o hr h s hs => ((hE.objAt h).footAt s hs).agree (hf a o hr h s hs)⟩

/-- A reader that encodes `H` is a view of it, from any roots. It holds
`m_rc` too: `EncodesView` does not make bytes unreadable. -/
theorem Encodes.toView (hE : Encodes H rd) : EncodesView H roots rd :=
  ⟨rd, hE, fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem EncodesView.footAt (hV : EncodesView H roots view) {a : Nat} {o : Obj}
    (hr : H.Reaches roots a) (h : H a = some o) : FootAt view a o :=
  (encodesView_iff.mp hV).2 a o hr h

/-- Some reader encodes the heap of a view. -/
theorem EncodesView.encodes (hV : EncodesView H roots view) : ∃ rd, Encodes H rd :=
  (encodesView_iff.mp hV).1

/-- **Monotonicity**: a view that holds every byte `view` holds, and
maybe more, is a view of the same heap. -/
theorem EncodesView.mono (hV : EncodesView H roots view)
    (hext : ∀ x b, view x = some b → view' x = some b) : EncodesView H roots view' := by
  refine encodesView_iff.mpr ⟨hV.encodes, fun a o hr h s hs i hi => ?_⟩
  exact hext _ _ (hV.footAt hr h s hs i hi)

/-- Fewer roots: roots reachable from `roots`. -/
theorem EncodesView.reroot (hV : EncodesView H roots view)
    (h : ∀ a, roots' a → H.Reaches roots a) : EncodesView H roots' view :=
  encodesView_iff.mpr ⟨hV.encodes, fun _ _ hr hH => hV.footAt (hr.trans h) hH⟩

/-- The whole heap's view is a view from any roots. -/
theorem EncodesViewAll.toView (hV : EncodesViewAll H view) : EncodesView H roots view :=
  hV.reroot fun _ _ => .all

/-- A view that agrees with `view` on the reachable footprints is a view
of `H`. -/
theorem EncodesView.congr (hV : EncodesView H roots view) (hag : FootAgree H roots view view') :
    EncodesView H roots view' :=
  encodesView_iff.mpr ⟨hV.encodes, fun a o hr h s hs =>
    (hag a o hr h s hs).bytesAt (hV.footAt hr h s hs)⟩

theorem FootAgree.refl : FootAgree H roots view view := fun _ _ _ _ _ _ _ _ _ => rfl

/-! ### The masked reader -/

/-- `x` is in the footprint of an object of `H` reachable from `roots`. -/
def InFootprint (H : LeanHeap) (roots : Nat → Prop) (x : Nat) : Prop :=
  ∃ a o, H.Reaches roots a ∧ H a = some o ∧
    ∃ s ∈ o.footprint, a + s.1 ≤ x ∧ x < a + s.1 + s.2.length

/-- `rd` restricted to the reachable footprints of `H`: undefined
everywhere else, headers (`m_rc`) included where no footprint covers
them. -/
noncomputable def maskView (H : LeanHeap) (roots : Nat → Prop) (rd : ByteReader) : ByteReader :=
  open Classical in fun x => if InFootprint H roots x then rd x else none

theorem maskView_of_not {x : Nat} (h : ¬ InFootprint H roots x) :
    maskView H roots rd x = none := by
  simp [maskView, h]

/-- The masked encoding reader is a view of the heap. -/
theorem Encodes.maskView (hE : Encodes H rd) : EncodesView H roots (maskView H roots rd) :=
  ⟨rd, hE, fun a o hr h s hs x h1 h2 => by
    simp only [LeanFFI.maskView]
    rw [ite_eq_left ⟨a, o, hr, h, s, hs, h1, h2⟩]⟩

/-! ## Footprint lemmas over a view

The lemmas of `LeanFFICore.Footprint`, from `EncodesView` in place of
`Encodes`, for an object reachable from the roots. Each concludes over
`view`. -/

/-- The footprint of a `ByteArray`: `m_size` and the bytes. -/
theorem IsByteArray.footprintView {x : ByteArray} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsByteArray H p x) :
    ObjAddrOK p (Layout.sarrayDataOff + x.size) ∧ WordAt view (p + Layout.offSize) x.size ∧
      BytesAt view (p + Layout.sarrayDataOff) x.data.toList := by
  obtain ⟨rd, hE⟩ := hV.encodes
  refine ⟨(h.footprint hE).1, ?_⟩
  obtain ⟨-, hdr, cap, hH, _, he⟩ := h
  have hf := hV.footAt hp hH
  simp only [FootAt, Obj.footprint, he, Nat.div_one, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  have hs : x.size = x.data.toList.length := by rw [Array.length_toList]; rfl
  exact ⟨hs ▸ hf.1, hf.2⟩

/-- The footprint of a `FloatArray`: `m_size`, and one binary64
encoding of each element. -/
theorem IsFloatArray.footprintView {x : FloatArray} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsFloatArray H p x) :
    ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
      ObjAddrOK p (Layout.sarrayDataOff + 8 * ws.length) ∧
      WordAt view (p + Layout.offSize) ws.length ∧
      BytesAt view (p + Layout.sarrayDataOff) (wordBytes (ws.map UInt64.toNat)) := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨ws, hws, hok, -⟩ := h.footprint hE
  obtain ⟨-, hdr, cap, ws', hws', hH, _, he⟩ := h
  have hf := hV.footAt hp hH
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
theorem IsString.footprintView {s : String} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsString H p s) :
    ObjAddrOK p (Layout.stringDataOff + s.toUTF8.size) ∧
      WordAt view (p + Layout.offSize) (s.toUTF8.size + 1) ∧
      WordAt view (p + Layout.offLength) s.length ∧
      BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList := by
  obtain ⟨rd, hE⟩ := hV.encodes
  refine ⟨(h.footprint hE).1, ?_⟩
  obtain ⟨-, hdr, cap, hH, _⟩ := h
  have hf := hV.footAt hp hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  have hs : s.toUTF8.size = s.toUTF8.data.toList.length := by rw [Array.length_toList]; rfl
  exact ⟨hs ▸ hf.1, hf.2.1, hf.2.2⟩

/-- The immediate footprint of an `Array α`: `m_size` and the element
words, each of which represents its element in `H` and is reached from
the roots. The bytes of boxed elements are `BoxedBytes.footprintView`'s. -/
theorem IsArray.footprintView {α : Type} [LeanRepr α] {xs : Array α}
    (hV : EncodesView H roots view) (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size),
        LeanRepr.boxed H xs[i] ws[i] ∧ H.Reaches roots ws[i] := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, -, hok, -⟩ := h.footprint hE
  obtain ⟨-, hdr, cap, ws, hH, _, hlen, hel⟩ := h
  have hf := hV.footAt hp hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hf
  exact ⟨ws, hlen, hok, hlen ▸ hf.1, hf.2, fun i hw hx => ⟨hel i hw hx, hp.elem hH hw⟩⟩

/-- The footprint of a box (`lean_box_uint64`, `lean_box_float`, ...):
its payload bytes at offset 8. Its header is not part of it. -/
theorem BoxedBytes.footprintView {w : Nat} {bs : List UInt8} (hV : EncodesView H roots view)
    (hw : H.Reaches roots w) (h : BoxedBytes H w bs) :
    ObjAddrOK w (Layout.ctorObjsOff + bs.length) ∧ BytesAt view (w + Layout.ctorObjsOff) bs := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, hdr, hH, -, -⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, -⟩ := hE.objAt hH
  have hf := hV.footAt hw hH
  simp only [FootAt, Obj.footprint, List.mem_singleton, forall_eq, wordBytes, List.flatMap_nil,
    List.nil_append] at hf
  refine ⟨⟨h0, h8, ?_⟩, hf⟩
  have := align8_ge (Layout.ctorObjsOff + 8 * ([] : List Nat).length + bs.length)
  simp only [Obj.extent] at hext
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this hext
  omega

/-- A boxed `UInt64` (or `USize`, `Int64`, `ISize`): an object of 16
bytes whose payload at offset 8 is the value. -/
theorem BoxedBytes.word_footprintView {w v : Nat} (hV : EncodesView H roots view)
    (hw : H.Reaches roots w) (h : BoxedBytes H w (leBytes 8 v)) :
    ObjAddrOK w 16 ∧ WordAt view (w + Layout.ctorObjsOff) v := by
  have := h.footprintView hV hw
  simpa [Layout.ctorObjsOff, WordAt] using this

/-- The full footprint of an `Array UInt64`: `m_size`, the element
words, and at each the box's payload, the element. -/
theorem IsArray.footprintView_uint64 {xs : Array UInt64} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size),
        ObjAddrOK ws[i] 16 ∧ WordAt view (ws[i] + Layout.ctorObjsOff) xs[i].toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV hp
  exact ⟨ws, hl, hok, hsz, hws, fun i hw hx =>
    (hel i hw hx).1.word_footprintView hV (hel i hw hx).2⟩

/-- The full footprint of an `Array Float`: `m_size`, the element
words, and at each the box's payload, some binary64 encoding of the
element. -/
theorem IsArray.footprintView_float {xs : Array Float} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), ∃ bits : UInt64, Float.ofBits bits = xs[i] ∧
        ObjAddrOK ws[i] 16 ∧ WordAt view (ws[i] + Layout.ctorObjsOff) bits.toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV hp
  refine ⟨ws, hl, hok, hsz, hws, fun i hw hx => ?_⟩
  obtain ⟨⟨bits, hb, hbx⟩, hr⟩ := hel i hw hx
  exact ⟨bits, hb, hbx.word_footprintView hV hr⟩

/-! ## Uniqueness

For the types below, the value at an address is determined by the bytes
of its footprint: two representation facts, in two heaps, under views
that agree on the first heap's reachable footprints, give the same
value. `LeanRepr.ViewUnique α` says so of an element type, which
`IsArray.unique` needs. It holds for the types proved below, not for
every `LeanRepr`: the constructor tag is in the header, which no
footprint includes, so `Sum UInt8 UInt8` does not have it. -/

/-- The boxed representation of `α` is determined by a view: in any two
heaps that the view sees from the word, the word represents at most one
value. -/
def LeanRepr.ViewUnique (α : Type) [LeanRepr α] : Prop :=
  ∀ (view : ByteReader) (H H' : LeanHeap) (x y : α) (w : Nat), EncodesView H (· = w) view →
    LeanRepr.boxed H x w → EncodesView H' (· = w) view → LeanRepr.boxed H' y w → x = y

theorem IsByteArray.unique {x y : ByteArray} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsByteArray H p x) (hV' : EncodesView H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsByteArray H' p y) (hag : FootAgree H roots view view') :
    x = y := by
  obtain ⟨hok, hsz, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨hok', hsz', hd'⟩ := h'.footprintView hV' hp'
  simp only [ObjAddrOK, addrSpace, Layout.sarrayDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : x.data.toList.length = y.data.toList.length := by
    simp only [Array.length_toList]; exact hs
  exact ByteArray.ext_toList (hd.unique hd' hl)

theorem IsFloatArray.unique {x y : FloatArray} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsFloatArray H p x) (hV' : EncodesView H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsFloatArray H' p y) (hag : FootAgree H roots view view') :
    x = y := by
  obtain ⟨ws, hws, hok, hsz, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨ws', hws', hok', hsz', hd'⟩ := h'.footprintView hV' hp'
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

theorem IsString.unique {s t : String} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : IsString H p s) (hV' : EncodesView H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsString H' p t) (hag : FootAgree H roots view view') :
    s = t := by
  obtain ⟨hok, hsz, -, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨hok', hsz', -, hd'⟩ := h'.footprintView hV' hp'
  simp only [ObjAddrOK, addrSpace, Layout.stringDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : s.toUTF8.data.toList.length = t.toUTF8.data.toList.length := by
    simp only [Array.length_toList]; show s.toUTF8.size = t.toUTF8.size; omega
  have e2 : s.toUTF8 = t.toUTF8 := ByteArray.ext_toList (hd.unique hd' hl)
  exact String.toByteArray_inj.mp (by simpa using e2)

theorem IsArray.unique {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) {xs ys : Array α}
    (hV : EncodesView H roots view) (hp : H.Reaches roots p) (h : IsArray H p xs)
    (hV' : EncodesView H' roots' view') (hp' : H'.Reaches roots' p) (h' : IsArray H' p ys)
    (hag : FootAgree H roots view view') : xs = ys := by
  have hV2 := hV.congr hag
  obtain ⟨-, -, hok, -⟩ := h.footprintView hV2 hp
  obtain ⟨-, -, hok', -⟩ := h'.footprintView hV' hp'
  obtain ⟨-, hdr, cap, ws, hH, -, hl, hel⟩ := h
  obtain ⟨-, hdr', cap', ws', hH', -, hl', hel'⟩ := h'
  have hf := hV2.footAt hp hH
  have hf' := hV'.footAt hp' hH'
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
  have hw : i < ws.length := hl ▸ hx
  exact hα view' H H' _ _ _ (hV2.reroot fun _ e => e ▸ hp.elem hH hw) (hel i hw hx)
    (hV'.reroot fun _ e => e ▸ hp'.elem hH' hw) (hel' i hw hy)

/-! ### Element types whose values a view determines -/

theorem viewUnique_byteArray : LeanRepr.ViewUnique ByteArray :=
  fun _ _ _ _ _ _ hV h hV' h' => IsByteArray.unique hV .self h hV' .self h' .refl

theorem viewUnique_floatArray : LeanRepr.ViewUnique FloatArray :=
  fun _ _ _ _ _ _ hV h hV' h' => IsFloatArray.unique hV .self h hV' .self h' .refl

theorem viewUnique_string : LeanRepr.ViewUnique String :=
  fun _ _ _ _ _ _ hV h hV' h' => IsString.unique hV .self h hV' .self h' .refl

theorem viewUnique_array {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) :
    LeanRepr.ViewUnique (Array α) :=
  fun _ _ _ _ _ _ hV h hV' h' => IsArray.unique hα hV .self h hV' .self h' .refl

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
  have e := (BoxedBytes.word_footprintView hV .self h).2.unique
    (BoxedBytes.word_footprintView hV' .self h').2 x.toNat_lt y.toNat_lt
  exact UInt64.toNat_inj.mp e

theorem viewUnique_float : LeanRepr.ViewUnique Float := by
  intro view _ _ x y w hV h hV' h'
  obtain ⟨b, rfl, hb⟩ := h
  obtain ⟨b', rfl, hb'⟩ := h'
  have e := (BoxedBytes.word_footprintView hV .self hb).2.unique
    (BoxedBytes.word_footprintView hV' .self hb').2 b.toNat_lt b'.toNat_lt
  rw [UInt64.toNat_inj.mp e]

/-! ## The converse, for a finite heap

`Obj.encode o` is the bytes of `o` up to the end of its last field
(the padding and the capacity beyond it are left out, and a closure's
`m_fun` and `m_arity` are zero). The reader `readerOf l` holds them for
every object of `l`, so a finite heap that is well formed, closed and
disjoint is encoded (`encodes_ofList_exists`), and a view of it needs
only the reachable footprints (`encodesView_ofList_iff`). -/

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


theorem ObjAt.encodable {a : Nat} {o : Obj} (h : ObjAt rd a o) : o.Encodable := by
  obtain ⟨-, -, -, hb⟩ := h
  obtain ⟨hd, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> first | trivial | exact hb.elim
  | _ => trivial

/-- A finite heap that some reader encodes, as checks over its list:
its objects are well formed and encodable, and the heap is closed and
disjoint. -/
def HeapListOK (l : List (Nat × Obj)) : Prop :=
  (∀ p ∈ l, ObjAddrOK p.1 p.2.extent ∧ p.2.WF ∧ p.2.Encodable) ∧
  (∀ p ∈ l, ∀ r ∈ p.2.2.refs, (l.lookup r).isSome) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1)

instance (l : List (Nat × Obj)) : Decidable (HeapListOK l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Some reader encodes a finite heap exactly when its list passes the
checks: `readerOf` is one. -/
theorem encodes_ofList_exists {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) :
    (∃ rd, Encodes (.ofList l) rd) ↔ HeapListOK l := by
  constructor
  · rintro ⟨rd, hE⟩
    obtain ⟨h1, h2, h3⟩ := (encodes_ofList_iff hnd rd).mp hE
    exact ⟨fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).encodable⟩, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨readerOf l, (encodes_ofList_iff hnd _).mpr ⟨fun p hp => ?_, h2, h3⟩⟩
    obtain ⟨hok, hwf, hen⟩ := h1 p hp
    exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp)

/-- **Converse**: a view of a finite heap from `roots` is exactly a heap
that passes the checks, and a view that holds the footprints of the
objects reachable from `roots`. No other byte is needed. -/
theorem encodesView_ofList_iff {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (roots : Nat → Prop) (view : ByteReader) :
    EncodesView (.ofList l) roots view ↔ HeapListOK l ∧
      ∀ p ∈ l, (LeanHeap.ofList l).Reaches roots p.1 → FootAt view p.1 p.2 := by
  have hl := fun a o => lookup_eq_some_iff (l := l) hnd (a := a) (o := o)
  rw [encodesView_iff, encodes_ofList_exists hnd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hr => h2 _ _ hr ((hl _ _).mpr hp)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a o hr h => h2 (a, o) ((hl _ _).mp h) hr⟩

/-- A decidable sufficient form of `encodesView_ofList_iff`, for the roots
in a list `S` closed under the stable edges (up to addresses with no
object): the heap passes the checks, and the view holds the footprint of
every object at an address of `S`. With `S` the heap's addresses it is
the whole heap's view. -/
def EncodesViewList (l : List (Nat × Obj)) (S : List Nat) (view : ByteReader) : Prop :=
  HeapListOK l ∧ (∀ p ∈ l, p.1 ∈ S → FootAt view p.1 p.2) ∧
  (∀ p ∈ l, p.1 ∈ S → ∀ b ∈ p.2.2.stableFields, b ∈ S ∨ (l.lookup b).isNone)

instance (l : List (Nat × Obj)) (S : List Nat) (view : ByteReader) :
    Decidable (EncodesViewList l S view) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem EncodesViewList.toView {l : List (Nat × Obj)} {S : List Nat}
    (hnd : (l.map (·.1)).Nodup) (h : EncodesViewList l S view)
    (hr : ∀ a, roots a → a ∈ S ∨ l.lookup a = none) : EncodesView (.ofList l) roots view := by
  obtain ⟨hok, hf, hc⟩ := h
  have hl := fun a o => lookup_eq_some_iff (l := l) hnd (a := a) (o := o)
  -- Every reachable address with an object is in `S`.
  have key : ∀ a, (LeanHeap.ofList l).Reaches roots a → a ∈ S ∨ l.lookup a = none := by
    intro a ha
    induction ha with
    | root h => exact hr _ h
    | @step a b o _ hH hb ih =>
      have hmem := (hl _ _).mp hH
      have haS : a ∈ S := by
        rcases ih with h | h
        · exact h
        · simp [LeanHeap.ofList, h] at hH
      rcases hc (a, o) hmem haS b hb with h | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  refine (encodesView_ofList_iff hnd roots view).mpr ⟨hok, fun p hp hra => ?_⟩
  rcases key _ hra with h | h
  · exact hf p hp h
  · have := (hl p.1 p.2).mpr hp
    simp [h] at this

theorem lookup_eq_none_or_mem (l : List (Nat × Obj)) (a : Nat) :
    a ∈ l.map (·.1) ∨ l.lookup a = none := by
  induction l with
  | nil => simp [List.lookup]
  | cons q l ih =>
    obtain ⟨b, ob⟩ := q
    by_cases hab : a = b
    · subst hab; simp
    · have : (a == b) = false := by simpa using hab
      simp only [List.lookup, this, List.map_cons, List.mem_cons]
      rcases ih with h | h
      · exact .inl (.inr h)
      · exact .inr h

/-- The whole heap's view, decidably: `S` is every address of the heap. -/
theorem EncodesViewList.toViewAll {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (h : EncodesViewList l (l.map (·.1)) view) : EncodesViewAll (.ofList l) view :=
  h.toView hnd fun a _ => lookup_eq_none_or_mem l a

/-- A view that holds a `ByteArray`'s footprint is a view, from any roots,
of a heap holding it there. -/
theorem IsByteArray.ofView {x : ByteArray}
    (hok : ObjAddrOK p (Layout.sarrayDataOff + x.size))
    (hsz : WordAt view (p + Layout.offSize) x.size)
    (hd : BytesAt view (p + Layout.sarrayDataOff) x.data.toList) :
    ∃ H, EncodesView H roots view ∧ IsByteArray H p x := by
  let o : Obj := (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray x.size x.data.toList)
  have hs : x.data.toList.length = x.size := by rw [Array.length_toList]; rfl
  have hok' := hok
  simp only [ObjAddrOK, addrSpace, Layout.sarrayDataOff] at hok'
  refine ⟨.ofList [(p, o)], (encodesView_ofList_iff (by simp) roots view).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, trivial⟩
    · simpa [o, Obj.extent, ObjHdr.elemSize, Layout.linearMarkMask] using hok
    · simp [o, Obj.WF, ObjHdr.elemSize, Layout.linearMarkMask, Layout.tagScalarArray,
        Layout.intMin, Layout.intMax, ObjBody.fields, hs, Nat.mod_one]
  · simp [o, ObjBody.refs, ObjBody.fields]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    intro _
    simp only [FootAt, o, Obj.footprint, ObjHdr.elemSize, Layout.linearMarkMask,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simpa [hs, WordAt] using hsz, hd⟩
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, o.1, x.size, by simp [LeanHeap.ofList, List.lookup, o],
      rfl, rfl⟩

end LeanFFI
