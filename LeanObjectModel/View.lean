/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Frame
public import LeanObjectModel.Footprint
public import LeanObjectModel.Repr.Decide
public import LeanObjectModel.Ownership

/-!
# `EncodesView`: the heap seen through its footprint

`Encodes A H rd` reads every byte the runtime writes for an object of `H`:
its header, `m_rc` included, an array's `m_capacity` and a string's NUL.
A routine that reads only some of them sees a memory that holds only
those. `EncodesView A H roots view` says that `view` agrees with some
reader that encodes `H`, on the footprint (`Obj.footprint`) of every
object reachable from `roots` through stable edges (`LeanHeap.Reaches`).
Outside those footprints `view` may be undefined, or hold anything.

This is how `asm_extern` states its object facts, as
`∃ H, EncodesView A H (· = p) view ∧ IsByteArray H p x`: its memory is one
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
  is determined by the footprint, in any heap. Uniqueness lemmas for
  constructor types are not provided here; a constructor's tag byte is in
  its footprint, so `.inl 7` and `.inr 7 : Sum UInt8 UInt8` have
  different footprints.
- **Converse.** `encodesView_ofList_iff`, for a finite heap, and its
  decidable sufficient form `EncodesViewList.toView`, which reads only
  the view's footprints (the reader that encodes the heap is built,
  `readerOf`). `IsByteArray.ofView`: a view holding a `ByteArray`'s
  footprint sees some heap holding it; likewise `IsFloatArray.ofView`,
  `IsString.ofView`, `IsArray.ofView_uint64`, `IsArray.ofView_float`,
  `IsArray.ofView_empty`, and `IsArray.ofView` for an `Array α` of a local
  element type (`LeanRepr.Local`) whose elements one heap sees.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The footprint -/

/-- The footprint of an object: the spans of its bytes that a reader of
its value may read, each as its offset from the object's address and the
bytes the runtime keeps there. Each is fixed while the object is shared,
under the ownership discipline of the module docstring.

- A scalar array: `m_size`, and its data.
- A string: `m_size`, `m_length` and the UTF-8 bytes, not the NUL.
- An array: `m_size`, and its element words.
- A constructor object: its tag byte `m_tag` (header byte 7), its object
  fields and its scalar area, not the padding after them. The fields are
  what a reader of a `List` or an `Option` reads, and the tag is what a
  reader dispatching on the constructor (`lean_obj_tag`, `lean_ptr_tag`)
  reads. A boxed `UInt64`, `USize` or `Float` (`BoxedBytes`) is one, so
  the footprint of an array's elements includes the tag byte (0) and the
  eight payload bytes of each box.
- A big number, a closure or an opaque object: nothing. A thunk's
  slots, a ref's value and a task's value change while they are shared.
  A big number's struct and a closure's fields do not, but no
  representation reads them as bytes (a big number's value is read only
  through the runtime's big-number functions, and a closure's through
  `lean_apply_*`). External objects are not encoded at all (`BodyAt`).

Of the header, only a constructor's `m_tag` is part of a footprint
(for the tag and inversion lemmas). It is fixed while the object is shared: it is written
at allocation and changed only by `lean_ctor_set_tag`, which the
compiler's reset/reuse applies to an exclusive cell (lean.h:907). No other header
byte is: not `m_rc` (bytes 0-3), which changes while an object is
shared, so a reader of a borrowed object's footprint never reads its
count (`asm_extern`'s soundness argument for borrowed objects rests on
this), nor `m_cs_sz` or `m_other` (bytes 4-6), which the representations
read from the heap (`H`), not from bytes, nor any header byte of a
non-constructor object. Nor is an array's or a string's `m_capacity`. -/
def Obj.footprint : Obj → List (Nat × List UInt8)
  | (h, .ctor objs scalars) =>
    [(Layout.offTag, [UInt8.ofNat h.tag]), (Layout.ctorObjsOff, wordBytes objs ++ scalars)]
  | (_, .array _ elems) =>
    [(Layout.offSize, leBytes 8 elems.length), (Layout.arrayDataOff, wordBytes elems)]
  | (h, .sarray _ data) =>
    [(Layout.offSize, leBytes 8 (data.length / h.elemSize)), (Layout.sarrayDataOff, data)]
  | (_, .string _ length data) =>
    [(Layout.offSize, leBytes 8 (data.length + 1)), (Layout.offLength, leBytes 8 length),
      (Layout.stringDataOff, data)]
  | (_, .closure ..) | (_, .sealed ..) => []

/-- No footprint holds a header byte other than a constructor's `m_tag`:
every span starts at byte 7 or later, so `m_rc` (bytes 0-3), `m_cs_sz`
and `m_other` (bytes 4-6) are in none. -/
theorem Obj.footprint_ge (o : Obj) : ∀ s ∈ o.footprint, Layout.offTag ≤ s.1 := by
  obtain ⟨h, b⟩ := o
  cases b <;> simp [Obj.footprint, Layout.offTag, Layout.ctorObjsOff, Layout.offSize,
    Layout.arrayDataOff, Layout.sarrayDataOff, Layout.offLength, Layout.stringDataOff]

/-- The only span that starts inside the header is a constructor's tag
byte. -/
theorem Obj.footprint_hdr (o : Obj) (s : Nat × List UInt8) (hs : s ∈ o.footprint)
    (h : s.1 < Layout.hdrSize) :
    s = (Layout.offTag, [UInt8.ofNat o.1.tag]) ∧ ∃ objs sc, o.2 = .ctor objs sc := by
  obtain ⟨hd, b⟩ := o
  cases b <;> simp only [Obj.footprint, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl | rfl <;>
    simp_all [Layout.offTag, Layout.ctorObjsOff, Layout.offSize, Layout.offLength, Layout.hdrSize,
      Layout.arrayDataOff, Layout.sarrayDataOff, Layout.stringDataOff]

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
def EncodesView (A : AddrProfile) (H : LeanHeap) (roots : Nat → Prop) (view : ByteReader) : Prop :=
  ∃ rd, Encodes A H rd ∧ FootAgree H roots rd view

/-- The whole heap's view: every object is a root. -/
abbrev EncodesViewAll (A : AddrProfile) (H : LeanHeap) (view : ByteReader) : Prop :=
  EncodesView A H (fun _ => True) view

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

/-- A reader holding a header holds its tag byte, at `Layout.offTag`. -/
theorem hdr_tagAt {a : Nat} {h : ObjHdr} (hh : BytesAt rd a (hdrBytes h)) :
    BytesAt rd (a + Layout.offTag) [UInt8.ofNat h.tag] := by
  intro i hi
  have hl : i = 0 := by simpa using hi
  subst hl
  have := hh Layout.offTag (by simp [hdrBytes, rcBytes, Layout.offTag])
  simpa [hdrBytes, rcBytes, Layout.offTag] using this

/-- One byte, as `BytesAt`. -/
theorem byteAt_single {a : Nat} {b : UInt8} (h : rd a = some b) : BytesAt rd a [b] := by
  intro i hi
  have hl : i = 0 := by simpa using hi
  subst hl; simpa using h

/-- An encoded object's footprint holds its bytes. -/
theorem ObjAt.footAt {a : Nat} {o : Obj} (h : ObjAt A rd a o) : FootAt rd a o := by
  obtain ⟨-, -, hhdr, hbody⟩ := h
  obtain ⟨hd, b⟩ := o
  intro s hs
  cases b with
  | ctor objs sc =>
    simp only [Obj.footprint, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hdr_tagAt hhdr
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
  | closure | sealed => simp [Obj.footprint] at hs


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
    EncodesView A H roots view ↔ (∃ rd, Encodes A H rd) ∧
      ∀ a o, H.Reaches roots a → H a = some o → FootAt view a o := by
  constructor
  · rintro ⟨rd, hE, hag⟩
    exact ⟨⟨rd, hE⟩, fun a o hr h s hs =>
      (hag a o hr h s hs).bytesAt ((hE.objAt h).footAt s hs)⟩
  · rintro ⟨⟨rd, hE⟩, hf⟩
    exact ⟨rd, hE, fun a o hr h s hs => ((hE.objAt h).footAt s hs).agree (hf a o hr h s hs)⟩

/-- A reader that encodes `H` is a view of it, from any roots. It holds
`m_rc` too: `EncodesView` does not make bytes unreadable. -/
theorem Encodes.toView (hE : Encodes A H rd) : EncodesView A H roots rd :=
  ⟨rd, hE, fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem EncodesView.footAt (hV : EncodesView A H roots view) {a : Nat} {o : Obj}
    (hr : H.Reaches roots a) (h : H a = some o) : FootAt view a o :=
  (encodesView_iff.mp hV).2 a o hr h

/-- A reachable constructor object's tag byte (`m_tag`, header byte 7) is
in the view: the only header byte that is (`Obj.footprint`). -/
theorem EncodesView.ctor_tag (hV : EncodesView A H roots view) {a : Nat} {hdr : ObjHdr}
    {objs : List Nat} {sc : List UInt8} (hr : H.Reaches roots a)
    (h : H a = some (hdr, .ctor objs sc)) : view (a + Layout.offTag) = some (UInt8.ofNat hdr.tag) := by
  simpa using hV.footAt hr h _ (List.mem_cons_self ..) 0 (by simp)

/-- Some reader encodes the heap of a view. -/
theorem EncodesView.encodes (hV : EncodesView A H roots view) : ∃ rd, Encodes A H rd :=
  (encodesView_iff.mp hV).1

/-- **Monotonicity**: a view that holds every byte `view` holds, and
maybe more, is a view of the same heap. -/
theorem EncodesView.mono (hV : EncodesView A H roots view)
    (hext : ∀ x b, view x = some b → view' x = some b) : EncodesView A H roots view' := by
  refine encodesView_iff.mpr ⟨hV.encodes, fun a o hr h s hs i hi => ?_⟩
  exact hext _ _ (hV.footAt hr h s hs i hi)

/-- Fewer roots: roots reachable from `roots`. -/
theorem EncodesView.reroot (hV : EncodesView A H roots view)
    (h : ∀ a, roots' a → H.Reaches roots a) : EncodesView A H roots' view :=
  encodesView_iff.mpr ⟨hV.encodes, fun _ _ hr hH => hV.footAt (hr.trans h) hH⟩

/-- The whole heap's view is a view from any roots. -/
theorem EncodesViewAll.toView (hV : EncodesViewAll A H view) : EncodesView A H roots view :=
  hV.reroot fun _ _ => .all

/-- A view that agrees with `view` on the reachable footprints is a view
of `H`. -/
theorem EncodesView.congr (hV : EncodesView A H roots view) (hag : FootAgree H roots view view') :
    EncodesView A H roots view' :=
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
theorem Encodes.maskView (hE : Encodes A H rd) : EncodesView A H roots (maskView H roots rd) :=
  ⟨rd, hE, fun a o hr h s hs x h1 h2 => by
    simp only [LeanObjectModel.maskView]
    rw [ite_eq_left ⟨a, o, hr, h, s, hs, h1, h2⟩]⟩

/-! ## Footprint lemmas over a view

The lemmas of `LeanObjectModel.Footprint`, from `EncodesView` in place of
`Encodes`, for an object reachable from the roots. Each concludes over
`view`. -/

/-- The footprint of a `ByteArray`: `m_size` and the bytes. -/
theorem IsByteArray.footprintView {x : ByteArray} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsByteArray H p x) :
    ObjAddrOK A p (Layout.sarrayDataOff + x.size) ∧ WordAt view (p + Layout.offSize) x.size ∧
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
theorem IsFloatArray.footprintView {x : FloatArray} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsFloatArray H p x) :
    ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
      ObjAddrOK A p (Layout.sarrayDataOff + 8 * ws.length) ∧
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
theorem IsString.footprintView {s : String} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsString H p s) :
    ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size) ∧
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
    (hV : EncodesView A H roots view) (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) ∧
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
its payload bytes at offset 8 (its tag byte, 0, is in it too:
`EncodesView.ctor_tag`). -/
theorem BoxedBytes.footprintView {w : Nat} {bs : List UInt8} (hV : EncodesView A H roots view)
    (hw : H.Reaches roots w) (h : BoxedBytes H w bs) :
    ObjAddrOK A w (Layout.ctorObjsOff + bs.length) ∧ BytesAt view (w + Layout.ctorObjsOff) bs := by
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨-, hdr, hH, -, -⟩ := h
  obtain ⟨⟨h0, h8, hext⟩, -⟩ := hE.objAt hH
  have hf := hV.footAt hw hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, wordBytes, List.flatMap_nil, List.nil_append] at hf
  refine ⟨⟨h0, h8, ?_⟩, hf.2⟩
  have := align8_ge (Layout.ctorObjsOff + 8 * ([] : List Nat).length + bs.length)
  simp only [Obj.extent] at hext
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this hext
  omega

/-- A boxed `UInt64` (or `USize`, `Int64`, `ISize`): an object of 16
bytes whose payload at offset 8 is the value. -/
theorem BoxedBytes.word_footprintView {w v : Nat} (hV : EncodesView A H roots view)
    (hw : H.Reaches roots w) (h : BoxedBytes H w (leBytes 8 v)) :
    ObjAddrOK A w 16 ∧ WordAt view (w + Layout.ctorObjsOff) v := by
  have := h.footprintView hV hw
  simpa [Layout.ctorObjsOff, WordAt] using this

/-- A box's tag byte, 0, is in the view. -/
theorem BoxedBytes.tag_footprintView {w : Nat} {bs : List UInt8} (hV : EncodesView A H roots view)
    (hw : H.Reaches roots w) (h : BoxedBytes H w bs) : view (w + Layout.offTag) = some 0 := by
  obtain ⟨-, hdr, hH, ht, -⟩ := h
  simpa [ht] using hV.ctor_tag hw hH

/-- The full footprint of an `Array UInt64`: `m_size`, the element
words, and at each the box's tag byte (0) and payload, the element. -/
theorem IsArray.footprintView_uint64 {xs : Array UInt64} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size),
        ObjAddrOK A ws[i] 16 ∧ view (ws[i] + Layout.offTag) = some 0 ∧
          WordAt view (ws[i] + Layout.ctorObjsOff) xs[i].toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV hp
  refine ⟨ws, hl, hok, hsz, hws, fun i hw hx => ?_⟩
  have hb := (hel i hw hx).1.word_footprintView hV (hel i hw hx).2
  exact ⟨hb.1, (hel i hw hx).1.tag_footprintView hV (hel i hw hx).2, hb.2⟩

/-- The full footprint of an `Array Float`: `m_size`, the element
words, and at each the box's tag byte (0) and payload, some binary64
encoding of the element. -/
theorem IsArray.footprintView_float {xs : Array Float} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsArray H p xs) :
    ∃ ws : List Nat, ws.length = xs.size ∧
      ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt view (p + Layout.offSize) xs.size ∧ WordsAt view (p + Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), ∃ bits : UInt64, Float.ofBits bits = xs[i] ∧
        ObjAddrOK A ws[i] 16 ∧ view (ws[i] + Layout.offTag) = some 0 ∧
          WordAt view (ws[i] + Layout.ctorObjsOff) bits.toNat := by
  obtain ⟨ws, hl, hok, hsz, hws, hel⟩ := h.footprintView hV hp
  refine ⟨ws, hl, hok, hsz, hws, fun i hw hx => ?_⟩
  obtain ⟨⟨bits, hb, hbx⟩, hr⟩ := hel i hw hx
  have hw' := hbx.word_footprintView hV hr
  exact ⟨bits, hb, hw'.1, hbx.tag_footprintView hV hr, hw'.2⟩

/-! ## Uniqueness

For the types below, the value at an address is determined by the bytes
of its footprint: two representation facts, in two heaps, under views
that agree on the first heap's reachable footprints, give the same
value. `LeanRepr.ViewUnique α` says so of an element type, which
`IsArray.unique` needs. It is proved for the types below; lemmas for
constructor types are not provided here. -/

/-- The boxed representation of `α` is determined by a view: in any two
heaps that the view sees from the word, the word represents at most one
value. -/
def LeanRepr.ViewUnique (α : Type) [LeanRepr α] : Prop :=
  ∀ (A : AddrProfile) (view : ByteReader) (H H' : LeanHeap) (x y : α) (w : Nat), EncodesView A H (· = w) view →
    LeanRepr.boxed H x w → EncodesView A H' (· = w) view → LeanRepr.boxed H' y w → x = y

theorem IsByteArray.unique {x y : ByteArray} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsByteArray H p x) (hV' : EncodesView A H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsByteArray H' p y) (hag : FootAgree H roots view view') :
    x = y := by
  obtain ⟨hok, hsz, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨hok', hsz', hd'⟩ := h'.footprintView hV' hp'
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.sarrayDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : x.data.toList.length = y.data.toList.length := by
    simp only [Array.length_toList]; exact hs
  exact ByteArray.ext_toList (hd.unique hd' hl)

theorem IsFloatArray.unique {x y : FloatArray} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsFloatArray H p x) (hV' : EncodesView A H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsFloatArray H' p y) (hag : FootAgree H roots view view') :
    x = y := by
  obtain ⟨ws, hws, hok, hsz, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨ws', hws', hok', hsz', hd'⟩ := h'.footprintView hV' hp'
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.sarrayDataOff] at hok hok'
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

theorem IsString.unique {s t : String} (hV : EncodesView A H roots view)
    (hp : H.Reaches roots p) (h : IsString H p s) (hV' : EncodesView A H' roots' view')
    (hp' : H'.Reaches roots' p) (h' : IsString H' p t) (hag : FootAgree H roots view view') :
    s = t := by
  obtain ⟨hok, hsz, -, hd⟩ := h.footprintView (hV.congr hag) hp
  obtain ⟨hok', hsz', -, hd'⟩ := h'.footprintView hV' hp'
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.stringDataOff] at hok hok'
  have hs := hsz.unique hsz' (by omega) (by omega)
  have hl : s.toUTF8.data.toList.length = t.toUTF8.data.toList.length := by
    simp only [Array.length_toList]; show s.toUTF8.size = t.toUTF8.size; omega
  have e2 : s.toUTF8 = t.toUTF8 := ByteArray.ext_toList (hd.unique hd' hl)
  exact String.toByteArray_inj.mp (by simpa using e2)

theorem IsArray.unique {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) {xs ys : Array α}
    (hV : EncodesView A H roots view) (hp : H.Reaches roots p) (h : IsArray H p xs)
    (hV' : EncodesView A H' roots' view') (hp' : H'.Reaches roots' p) (h' : IsArray H' p ys)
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
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.arrayDataOff] at hok hok'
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
  exact hα _ view' H H' _ _ _ (hV2.reroot fun _ e => e ▸ hp.elem hH hw) (hel i hw hx)
    (hV'.reroot fun _ e => e ▸ hp'.elem hH' hw) (hel' i hw hy)

/-! ### Element types whose values a view determines -/

theorem viewUnique_byteArray : LeanRepr.ViewUnique ByteArray :=
  fun _ _ _ _ _ _ _ hV h hV' h' => IsByteArray.unique hV .self h hV' .self h' .refl

theorem viewUnique_floatArray : LeanRepr.ViewUnique FloatArray :=
  fun _ _ _ _ _ _ _ hV h hV' h' => IsFloatArray.unique hV .self h hV' .self h' .refl

theorem viewUnique_string : LeanRepr.ViewUnique String :=
  fun _ _ _ _ _ _ _ hV h hV' h' => IsString.unique hV .self h hV' .self h' .refl

theorem viewUnique_array {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α) :
    LeanRepr.ViewUnique (Array α) :=
  fun _ _ _ _ _ _ _ hV h hV' h' => IsArray.unique hα hV .self h hV' .self h' .refl

theorem viewUnique_uint8 : LeanRepr.ViewUnique UInt8 := by
  intro _ _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt8.toNat_inj.mp this

theorem viewUnique_uint16 : LeanRepr.ViewUnique UInt16 := by
  intro _ _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt16.toNat_inj.mp this

theorem viewUnique_uint32 : LeanRepr.ViewUnique UInt32 := by
  intro _ _ _ _ x y w _ h _ h'
  have := box_injective (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
    ((show w = _ from h).symm.trans h')
  exact UInt32.toNat_inj.mp this

theorem viewUnique_uint64 : LeanRepr.ViewUnique UInt64 := by
  intro _ view _ _ x y w hV h hV' h'
  have e := (BoxedBytes.word_footprintView hV .self h).2.unique
    (BoxedBytes.word_footprintView hV' .self h').2 x.toNat_lt y.toNat_lt
  exact UInt64.toNat_inj.mp e

theorem viewUnique_float : LeanRepr.ViewUnique Float := by
  intro _ view _ _ x y w hV h hV' h'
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

/-- An object `Encodes` can hold: not an external object (`BodyAt`).
A task is encodable; `ObjAt` holds of it only when it is completed. -/
def Obj.Encodable : Obj → Prop
  | (_, .sealed .external _ _) => False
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
  | (h, .closure fn arity fixed) =>
    hdrBytes h ++ (leBytes 8 fn ++ (leBytes 2 arity ++ (leBytes 2 fixed.length ++
      (List.replicate 4 0 ++ wordBytes fixed))))
  | (h, .sealed .task _ fields) => hdrBytes h ++ (wordBytes fields ++ leBytes 8 0)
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
  | closure fn ar fs =>
    simp only [Obj.encode, Obj.extent, List.length_append, hdrBytes_length, leBytes_length,
      wordBytes_length, List.length_replicate, Layout.closureObjsOff]
    omega
  | sealed k size fs =>
    cases k <;>
      simp_all [Obj.encode, Obj.extent, hdrBytes_length, wordBytes_length, OpaqueKind.fixedSize,
        OpaqueKind.slots] <;> omega

set_option linter.unusedSimpArgs false in
/-- A reader that holds an encodable object's bytes holds the object. -/
theorem ObjAt.of_encode {a : Nat} {o : Obj} (hok : ObjAddrOK A a o.extent) (hwf : o.WF)
    (hen : o.Encodable) (h : BytesAt rd a o.encode) : ObjAt A rd a o := by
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
  | closure fn ar fs =>
    simp only [Obj.encode, BytesAt.append, hdrBytes_length, leBytes_length,
      List.length_replicate] at h
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
    exact ⟨h1, h2.addr (by simp only [Layout.offFun]), h3.addr (by simp only [Layout.offArity]),
      h4.addr (by simp only [Layout.offNumFixed]), h6.addr (by simp only [Layout.closureObjsOff])⟩
  | sealed k size fs =>
    cases k with
    | thunk | ref =>
      simp only [Obj.encode, BytesAt.append, hdrBytes_length] at h
      exact h
    | task =>
      simp only [Obj.encode, BytesAt.append, hdrBytes_length, wordBytes_length] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [Obj.WF, OpaqueKind.slots] at hwf
      refine ⟨h1, h2, h3.addr ?_⟩
      omega
    | external => exact absurd hen id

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


theorem ObjAt.encodable {a : Nat} {o : Obj} (h : ObjAt A rd a o) : o.Encodable := by
  obtain ⟨-, -, -, hb⟩ := h
  obtain ⟨hd, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> simp_all [Obj.Encodable, BodyAt]
  | _ => simp [Obj.Encodable]

/-- A finite heap that some reader encodes, as checks over its list:
its objects are well formed and encodable, and the heap is closed and
disjoint. -/
def HeapListOK (A : AddrProfile) (l : List (Nat × Obj)) : Prop :=
  (∀ p ∈ l, ObjAddrOK A p.1 p.2.extent ∧ p.2.WF ∧ p.2.Encodable) ∧
  (∀ p ∈ l, ∀ r ∈ p.2.2.refs, (l.lookup r).isSome) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1)

instance (l : List (Nat × Obj)) : Decidable (HeapListOK A l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Some reader encodes a finite heap exactly when its list passes the
checks: `readerOf` is one. -/
theorem encodes_ofList_exists {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) :
    (∃ rd, Encodes A (.ofList l) rd) ↔ HeapListOK A l := by
  constructor
  · rintro ⟨rd, hE⟩
    obtain ⟨h1, h2, h3⟩ := (encodes_ofList_iff hnd rd).mp hE
    exact ⟨fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).encodable⟩, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨readerOf l, (encodes_ofList_iff hnd _).mpr ⟨fun p hp => ?_, h2, h3⟩⟩
    obtain ⟨hok, hwf, hen⟩ := h1 p hp
    exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp)

/-- The reader `readerOf` builds of a list that passes the checks holds
bytes only inside its objects' extents, so only within the profile. -/
theorem HeapListOK.readerOf_within {l : List (Nat × Obj)} (h : HeapListOK A l) :
    (readerOf l).Within A := by
  intro x b hx
  simp only [readerOf] at hx
  split at hx
  · rename_i q hq
    have hp := List.find?_some hq
    have hm := List.mem_of_find?_eq_some hq
    simp only [decide_eq_true_eq] at hp
    have hok := (h.1 q hm).1.2.2
    have := Obj.encode_length_le (h.1 q hm).2.1
    omega
  · cases hx

/-- A reader of the profile encodes a finite heap whose list passes the
checks: `readerOf`. -/
theorem HeapListOK.encodes_within {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (h : HeapListOK A l) : ∃ rd, Encodes A (.ofList l) rd ∧ rd.Within A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨readerOf l, (encodes_ofList_iff hnd _).mpr ⟨fun p hp => ?_, h2, h3⟩,
    HeapListOK.readerOf_within ⟨h1, h2, h3⟩⟩
  obtain ⟨hok, hwf, hen⟩ := h1 p hp
  exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp)

/-- **Converse**: a view of a finite heap from `roots` is exactly a heap
that passes the checks, and a view that holds the footprints of the
objects reachable from `roots`. No other byte is needed. -/
theorem encodesView_ofList_iff {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (roots : Nat → Prop) (view : ByteReader) :
    EncodesView A (.ofList l) roots view ↔ HeapListOK A l ∧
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
def EncodesViewList (A : AddrProfile) (l : List (Nat × Obj)) (S : List Nat) (view : ByteReader) : Prop :=
  HeapListOK A l ∧ (∀ p ∈ l, p.1 ∈ S → FootAt view p.1 p.2) ∧
  (∀ p ∈ l, p.1 ∈ S → ∀ b ∈ p.2.2.stableFields, b ∈ S ∨ (l.lookup b).isNone)

instance (l : List (Nat × Obj)) (S : List Nat) (view : ByteReader) :
    Decidable (EncodesViewList A l S view) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem EncodesViewList.toView {l : List (Nat × Obj)} {S : List Nat}
    (hnd : (l.map (·.1)).Nodup) (h : EncodesViewList A l S view)
    (hr : ∀ a, roots a → a ∈ S ∨ l.lookup a = none) : EncodesView A (.ofList l) roots view := by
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
    (h : EncodesViewList A l (l.map (·.1)) view) : EncodesViewAll A (.ofList l) view :=
  h.toView hnd fun a _ => lookup_eq_none_or_mem l a

/-- A view that holds a `ByteArray`'s footprint is a view, from any roots,
of a heap holding it there. -/
theorem IsByteArray.ofView {x : ByteArray}
    (hok : ObjAddrOK A p (Layout.sarrayDataOff + x.size))
    (hsz : WordAt view (p + Layout.offSize) x.size)
    (hd : BytesAt view (p + Layout.sarrayDataOff) x.data.toList) :
    ∃ H, EncodesView A H roots view ∧ IsByteArray H p x := by
  let o : Obj := (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray x.size x.data.toList)
  have hs : x.data.toList.length = x.size := by rw [Array.length_toList]; rfl
  have hok' := hok
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.sarrayDataOff] at hok'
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

/-! ### Constructors from a view

`IsByteArray.ofView` above, and the same for the other object
representations: a view holding the footprint of a value sees some heap
holding it. Any heap whose objects pass the checks is encoded
(`encodes_exists_iff`, through `readerOfHeap`). -/

/-- A reader of any heap: at each address, the byte of an object whose
bytes (`Obj.encode`) cover it. -/
noncomputable def readerOfHeap (H : LeanHeap) : ByteReader := open Classical in fun x =>
  if h : ∃ a o, H a = some o ∧ a ≤ x ∧ x < a + o.encode.length then
    match H h.choose with
    | some o => o.encode[x - h.choose]?
    | none => none
  else none

theorem readerOfHeap_bytesAt (hwf : ∀ a o, H a = some o → o.WF) (hdis : H.Disjoint) {a : Nat}
    {o : Obj} (hH : H a = some o) : BytesAt (readerOfHeap H) a o.encode := by
  intro i hi
  have hex : ∃ a' o', H a' = some o' ∧ a' ≤ a + i ∧ a + i < a' + o'.encode.length :=
    ⟨a, o, hH, by omega, by omega⟩
  simp only [readerOfHeap, hex, ↓reduceDIte]
  obtain ⟨o', ho', h1, h2⟩ := hex.choose_spec
  generalize hex.choose = c at ho' h1 h2 ⊢
  have he : c = a := by
    apply Classical.byContradiction
    intro hne
    have := Obj.encode_length_le (hwf _ _ hH)
    have := Obj.encode_length_le (hwf _ _ ho')
    rcases hdis _ _ _ _ ho' hH hne with h | h <;> omega
  subst he
  simp [hH, hi]

/-- Some reader encodes a heap exactly when its objects are well formed
and encodable, and the heap is closed and disjoint. -/
theorem encodes_exists_iff : (∃ rd, Encodes A H rd) ↔
    (∀ a o, H a = some o → ObjAddrOK A a o.extent ∧ o.WF ∧ o.Encodable) ∧ H.Closed ∧ H.Disjoint := by
  constructor
  · rintro ⟨rd, hE⟩
    exact ⟨fun a o h => ⟨(hE.objAt h).1, (hE.objAt h).2.1, (hE.objAt h).encodable⟩, hE.2.1, hE.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨readerOfHeap H, fun a o h => .of_encode (h1 a o h).1 (h1 a o h).2.1 (h1 a o h).2.2
      (readerOfHeap_bytesAt (fun a o h => (h1 a o h).2.1) h3 h), h2, h3⟩

/-- A view that holds a `FloatArray`'s footprint, some binary64 encoding
`ws` of its elements, is a view, from any roots, of a heap holding it
there. -/
theorem IsFloatArray.ofView {x : FloatArray} (ws : List UInt64)
    (hws : ws.map Float.ofBits = x.data.toList)
    (hok : ObjAddrOK A p (Layout.sarrayDataOff + 8 * ws.length))
    (hsz : WordAt view (p + Layout.offSize) ws.length)
    (hd : BytesAt view (p + Layout.sarrayDataOff) (wordBytes (ws.map UInt64.toNat))) :
    ∃ H, EncodesView A H roots view ∧ IsFloatArray H p x := by
  let o : Obj := (⟨1, 0, 8, Layout.tagScalarArray⟩,
    .sarray ws.length (wordBytes (ws.map UInt64.toNat)))
  have he : (⟨1, 0, 8, Layout.tagScalarArray⟩ : ObjHdr).elemSize = 8 := rfl
  have hok' := hok
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.sarrayDataOff] at hok'
  refine ⟨.ofList [(p, o)], (encodesView_ofList_iff (by simp) roots view).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, trivial⟩
    · simpa [o, Obj.extent, he] using hok
    · simp only [o, Obj.WF, he, ObjBody.fields, wordBytes_length, List.length_map]
      and_intros <;> first | decide | rfl | trivial | omega | simp
  · simp [o, ObjBody.refs, ObjBody.fields]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    intro _
    simp only [FootAt, o, Obj.footprint, he, wordBytes_length, List.length_map,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨hsz, hd⟩
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, o.1, ws.length, ws, hws,
      by simp [LeanHeap.ofList, List.lookup, o], rfl, rfl⟩

/-- A string has at most as many characters as UTF-8 bytes. -/
theorem String.length_le_toUTF8_size (s : String) : s.length ≤ s.toUTF8.size := by
  have e : s.toUTF8 = s.toList.utf8Encode := by
    rw [String.toUTF8_eq_toByteArray]
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  rw [e, ← String.length_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar, List.length_cons]
    have := Char.utf8Size_pos c; omega

/-- A view that holds a `String`'s footprint is a view, from any roots,
of a heap holding it there. The NUL is not in the view, but the heap's
string has it, so its address must fit: the extent bound covers it. -/
theorem IsString.ofView {s : String}
    (hok : ObjAddrOK A p (Layout.stringDataOff + s.toUTF8.size + 1))
    (hsz : WordAt view (p + Layout.offSize) (s.toUTF8.size + 1))
    (hlen : WordAt view (p + Layout.offLength) s.length)
    (hd : BytesAt view (p + Layout.stringDataOff) s.toUTF8.data.toList) :
    ∃ H, EncodesView A H roots view ∧ IsString H p s := by
  let o : Obj := (⟨1, 0, 0, Layout.tagString⟩,
    .string (s.toUTF8.size + 1) s.length s.toUTF8.data.toList)
  have hs : s.toUTF8.data.toList.length = s.toUTF8.size := by rw [Array.length_toList]; rfl
  have hl := String.length_le_toUTF8_size s
  have hok' := hok
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.stringDataOff] at hok'
  refine ⟨.ofList [(p, o)], (encodesView_ofList_iff (by simp) roots view).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, trivial⟩
    · simpa [o, Obj.extent, Nat.add_assoc] using hok
    · simp only [o, Obj.WF, ObjBody.fields, hs]
      and_intros <;> first | decide | rfl | trivial | omega | simp
  · simp [o, ObjBody.refs, ObjBody.fields]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    intro _
    simp only [FootAt, o, Obj.footprint, hs,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hsz, hlen, hd⟩
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, o.1, s.toUTF8.size + 1,
      by simp [LeanHeap.ofList, List.lookup, o], rfl⟩

theorem mem_of_lookup_eq_some {l : List (Nat × Obj)} {a : Nat} {o : Obj}
    (h : l.lookup a = some o) : (a, o) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons q l ih =>
    obtain ⟨b, ob⟩ := q
    by_cases hab : a = b
    · subst hab; simp [List.lookup] at h; simp [h]
    · have : (a == b) = false := by simpa using hab
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome_of_mem {l : List (Nat × Obj)} {a : Nat} {o : Obj} (h : (a, o) ∈ l) :
    (l.lookup a).isSome := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨b, ob⟩ := q
    by_cases hab : a = b
    · subst hab; simp [List.lookup]
    · have : (a == b) = false := by simpa using hab
      simp only [List.lookup, this]
      simp only [List.mem_cons, Prod.mk.injEq, hab, false_and, false_or] at h
      exact ih h

/-- The box `lean_box_uint64` and `lean_box_float` allocate for the word
`v`. -/
def boxObj (v : Nat) : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 v))

/-- The header of the arrays `IsArray.boxesView` builds. -/
def arrayHdr : ObjHdr := ⟨1, 0, 0, Layout.tagArray⟩

set_option linter.unusedSimpArgs false in
/-- A view that holds an array's footprint, element words `ws`, and at
each a box's tag byte (0) and payload `vs[i]`, is a view, from any roots, of a heap
holding the array at `p` and a box at each `ws[i]`. Two elements may
share a box; distinct boxes, and the array, must not overlap. -/
theorem IsArray.boxesView {ws vs : List Nat} (hlen : ws.length = vs.length)
    (hok : ObjAddrOK A p (Layout.arrayDataOff + 8 * ws.length))
    (hsz : WordAt view (p + Layout.offSize) ws.length)
    (hws : WordsAt view (p + Layout.arrayDataOff) ws)
    (hbox : ∀ i (hw : i < ws.length) (hv : i < vs.length),
      ObjAddrOK A ws[i] 16 ∧ vs[i] < 2 ^ 64 ∧ view (ws[i] + Layout.offTag) = some 0 ∧
        WordAt view (ws[i] + Layout.ctorObjsOff) vs[i])
    (hdis : ∀ i j (hi : i < ws.length) (hj : j < ws.length), ws[i] ≠ ws[j] →
      ws[i] + 16 ≤ ws[j] ∨ ws[j] + 16 ≤ ws[i])
    (hdisA : ∀ i (hi : i < ws.length),
      ws[i] + 16 ≤ p ∨ p + (Layout.arrayDataOff + 8 * ws.length) ≤ ws[i]) :
    ∃ H, EncodesView A H roots view ∧ H p = some (arrayHdr, .array ws.length ws) ∧
      ∀ i (hw : i < ws.length) (hv : i < vs.length), BoxedBytes H ws[i] (leBytes 8 vs[i]) := by
  let arr : Obj := (arrayHdr, .array ws.length ws)
  let l : List (Nat × Obj) := (p, arr) :: (ws.zip vs).map fun q => (q.1, boxObj q.2)
  have hmemT : ∀ {a o}, (a, o) ∈ (ws.zip vs).map (fun q => (q.1, boxObj q.2)) ↔
      ∃ i, ∃ (hw : i < ws.length) (hv : i < vs.length), a = ws[i] ∧ o = boxObj vs[i] := by
    intro a o
    constructor
    · intro h
      obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      simp only [List.length_zip] at hi
      exact ⟨i, by omega, by omega, he.1.symm, he.2.symm⟩
    · rintro ⟨i, hw, hv, rfl, rfl⟩
      exact List.mem_map.mpr ⟨(ws[i], vs[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩,
        rfl⟩
  have hmem : ∀ {a o}, (a, o) ∈ l ↔ (a = p ∧ o = arr) ∨
      ∃ i, ∃ (hw : i < ws.length) (hv : i < vs.length), a = ws[i] ∧ o = boxObj vs[i] := by
    intro a o
    simp only [l, List.mem_cons, Prod.mk.injEq, hmemT]
  have hlt : ∀ i (hw : i < ws.length), ws[i] < 2 ^ 64 := fun i hw => by
    have := (hbox i hw (hlen ▸ hw)).1.2.2; have _htl := A.top_le; omega
  have hp : ws.length * 8 + 24 + p ≤ 2 ^ 64 := by
    have := hok.2.2; have _htl := A.top_le; simp only [Layout.arrayDataOff] at this; omega
  -- The heap's object at a box address is the box of that element.
  have hH : ∀ {a o}, LeanHeap.ofList l a = some o → (a = p ∧ o = arr) ∨
      ∃ i, ∃ (hw : i < ws.length) (hv : i < vs.length), a = ws[i] ∧ o = boxObj vs[i] :=
    fun h => hmem.mp (mem_of_lookup_eq_some h)
  have hbx : ∀ i (hw : i < ws.length) (hv : i < vs.length),
      LeanHeap.ofList l ws[i] = some (boxObj vs[i]) := by
    intro i hw hv
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
      (lookup_isSome_of_mem (hmem.mpr (.inr ⟨i, hw, hv, rfl, rfl⟩)))
    rcases hH ho with ⟨he, -⟩ | ⟨j, hj, hjv, he, rfl⟩
    · have := hdisA i hw; simp only [Layout.arrayDataOff] at this; omega
    · have e := (hbox i hw hv).2.2.2.unique (he ▸ (hbox j hj hjv).2.2.2) (hbox i hw hv).2.1
        (hbox j hj hjv).2.1
      exact (show LeanHeap.ofList l ws[i] = some (boxObj vs[j]) from ho).trans (by rw [e])
  have hbWF : ∀ v, (boxObj v).WF ∧ (boxObj v).extent = 16 := fun v => by
    simp [boxObj, Obj.WF, Obj.extent, ObjBody.fields, align8, Layout.ctorObjsOff, Layout.intMin,
      Layout.intMax, Layout.maxCtorTag, Layout.maxCtorScalarsSize]
  refine ⟨LeanHeap.ofList l, encodesView_iff.mpr ⟨encodes_exists_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩,
    by simp [l, arr, LeanHeap.ofList, List.lookup], fun i hw hv => ?_⟩
  · intro a o h
    rcases hH h with ⟨rfl, rfl⟩ | ⟨i, hw, hv, rfl, rfl⟩
    · refine ⟨hok, ?_, trivial⟩
      simp only [arr, arrayHdr, Obj.WF, ObjBody.fields]
      and_intros <;> try first | decide | rfl | trivial | omega
      intro w hw'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact hlt i hi
    · exact ⟨(hbWF _).2 ▸ (hbox i hw hv).1, (hbWF _).1, trivial⟩
  · intro a o h r hr
    rcases hH h with ⟨rfl, rfl⟩ | ⟨i, hw, hv, rfl, rfl⟩
    · simp only [arr, ObjBody.refs, ObjBody.fields, List.mem_filter] at hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr.1
      exact lookup_isSome_of_mem (hmem.mpr (.inr ⟨i, hi, hlen ▸ hi, rfl, rfl⟩))
    · simp [boxObj, ObjBody.refs, ObjBody.fields] at hr
  · intro a b oa ob ha hb hne
    rcases hH ha with ⟨rfl, rfl⟩ | ⟨i, hw, hv, rfl, rfl⟩ <;>
      rcases hH hb with ⟨rfl, rfl⟩ | ⟨j, hj, hjv, rfl, rfl⟩
    · exact absurd rfl hne
    · have := hdisA j hj
      rw [(hbWF _).2]; simp only [arr, Obj.extent, Layout.arrayDataOff] at this ⊢; omega
    · have := hdisA i hw
      rw [(hbWF _).2]; simp only [arr, Obj.extent, Layout.arrayDataOff] at this ⊢; omega
    · simp only [(hbWF _).2]; exact hdis i j hw hj hne
  · intro a o _ h
    rcases hH h with ⟨rfl, rfl⟩ | ⟨i, hw, hv, rfl, rfl⟩
    · simp only [FootAt, arr, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨hsz, hws⟩
    · simp only [FootAt, boxObj, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, wordBytes, List.flatMap_nil, List.nil_append]
      exact ⟨byteAt_single (hbox i hw hv).2.2.1, (hbox i hw hv).2.2.2⟩
  · have hk := (hbox i hw hv).1
    exact ⟨⟨hk.1, hk.2.1, hlt i hw⟩, _, hbx i hw hv, rfl, rfl⟩

/-- A view that holds an `Array UInt64`'s full footprint (that of
`IsArray.footprintView_uint64`, and each box's tag byte, 0) is a view, from any roots, of a heap
holding it there, if distinct boxes, and the array, do not overlap. -/
theorem IsArray.ofView_uint64 {xs : Array UInt64} (ws : List Nat) (hl : ws.length = xs.size)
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
    ∃ H, EncodesView A H roots view ∧ IsArray H p xs := by
  have hvl : ws.length = (xs.toList.map UInt64.toNat).length := by simp [hl]
  obtain ⟨H, hV, hH, hb⟩ := IsArray.boxesView (roots := roots) hvl (hl ▸ hok) (hl ▸ hsz) hws
    (fun i hw hv => by
      obtain ⟨h1, ht, h2⟩ := hbox i hw (hl ▸ hw)
      simp only [List.getElem_map, Array.getElem_toList]
      exact ⟨h1, UInt64.toNat_lt _, ht, h2⟩) hdis (fun i hi => hl ▸ hdisA i hi)
  refine ⟨H, hV, ⟨?_, _, _, ws, hH, rfl, hl, fun i hw hx => ?_⟩⟩
  · have := hok; have _htl := A.top_le; simp only [ObjAddrOK, Layout.arrayDataOff] at this
    exact ⟨this.1, this.2.1, by omega⟩
  · have := hb i hw (hvl ▸ hw)
    simp only [List.getElem_map, Array.getElem_toList] at this
    exact this

/-- A view that holds an `Array Float`'s full footprint (that of
`IsArray.footprintView_float`, and each box's tag byte, 0), with the binary64 encodings `bits` of
the elements, is a view, from any roots, of a heap holding it there, if
distinct boxes, and the array, do not overlap. -/
theorem IsArray.ofView_float {xs : Array Float} (ws : List Nat) (bits : List UInt64)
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
    ∃ H, EncodesView A H roots view ∧ IsArray H p xs := by
  have hvl : ws.length = (bits.map UInt64.toNat).length := by simp [hl, hbl]
  obtain ⟨H, hV, hH, hb⟩ := IsArray.boxesView (roots := roots) hvl (hl ▸ hok) (hl ▸ hsz) hws
    (fun i hw hv => by
      obtain ⟨h1, ht, h2⟩ := hbox i hw (by simp at hv; exact hv)
      simp only [List.getElem_map]
      exact ⟨h1, UInt64.toNat_lt _, ht, h2⟩) hdis (fun i hi => hl ▸ hdisA i hi)
  refine ⟨H, hV, ⟨?_, _, _, ws, hH, rfl, hl, fun i hw hx => ?_⟩⟩
  · have := hok; have _htl := A.top_le; simp only [ObjAddrOK, Layout.arrayDataOff] at this
    exact ⟨this.1, this.2.1, by omega⟩
  · have hb' : i < bits.length := by omega
    refine ⟨bits[i], hof i hb' hx, ?_⟩
    have := hb i hw (hvl ▸ hw)
    simpa only [List.getElem_map] using this

/-- A view that holds an empty array's footprint, its `m_size` of 0, is a
view, from any roots, of a heap holding the empty array there, for any
element type. -/
theorem IsArray.ofView_empty {α : Type} [LeanRepr α]
    (hok : ObjAddrOK A p Layout.arrayDataOff) (hsz : WordAt view (p + Layout.offSize) 0) :
    ∃ H, EncodesView A H roots view ∧ IsArray H p (#[] : Array α) := by
  let o : Obj := (arrayHdr, .array 0 [])
  have hok' := hok
  have _htl := A.top_le; simp only [ObjAddrOK, Layout.arrayDataOff] at hok'
  refine ⟨.ofList [(p, o)], (encodesView_ofList_iff (by simp) roots view).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, trivial⟩
    · simpa [o, Obj.extent] using hok
    · simp only [o, arrayHdr, Obj.WF, ObjBody.fields]
      and_intros <;> first | decide | rfl | trivial | omega | simp
  · simp [o, ObjBody.refs, ObjBody.fields]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    intro _
    simp only [FootAt, o, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨hsz, fun i h => by simp [wordBytes] at h⟩
  · exact ⟨⟨hok'.1, hok'.2.1, by omega⟩, o.1, 0, [], by simp [LeanHeap.ofList, List.lookup, o],
      rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

set_option linter.unusedSimpArgs false in
/-- **An `Array α` from a view, for any local element type.** A view that
holds an array's footprint at `p` (`m_size` and the element words `ws`),
and sees, in one heap `H₀`, each element `xs[i]` at its word `ws[i]`
(`ws[i] ⇝[A; view] xs[i]`, with the same witness heap for every element),
is a view of a heap holding the array at `p`.

The elements must share one heap: two facts `ws[i] ⇝[A; view] xs[i]` with
their own heaps need not be compatible (they may disagree on what no
footprint holds, such as `m_other`, and two elements' objects may
overlap), so no heap need hold both. In `H₀`, a shared box is one object. The other
hypotheses are what the array object adds to `H₀`: each word is a
tagged scalar below `2 ^ 64` or an object of `H₀`, and the array does
not overlap the objects reached from the words (`Reachable`, through
every reference). Only those objects are kept, so `H₀` may hold others. -/
theorem IsArray.ofView {α : Type} [LeanRepr α] [LeanRepr.Local α] {xs : Array α}
    (ws : List Nat) (hl : ws.length = xs.size)
    (hok : ObjAddrOK A p (Layout.arrayDataOff + 8 * xs.size))
    (hsz : WordAt view (p + Layout.offSize) xs.size)
    (hws : WordsAt view (p + Layout.arrayDataOff) ws) (H₀ : LeanHeap)
    (hel : ∀ i (hw : i < ws.length) (hx : i < xs.size),
      EncodesView A H₀ (· = ws[i]) view ∧ LeanRepr.boxed H₀ xs[i] ws[i])
    (hword : ∀ w ∈ ws, (IsScalar w ∧ w < 2 ^ 64) ∨ H₀.Live w)
    (hdisA : ∀ a o, Reachable H₀ (· ∈ ws) a → H₀ a = some o →
      a + o.extent ≤ p ∨ p + (Layout.arrayDataOff + 8 * xs.size) ≤ a) :
    ∃ H, EncodesView A H (· = p) view ∧ IsArray H p xs := by
  classical
  let arr : Obj := (arrayHdr, .array ws.length ws)
  let R : Nat → Prop := Reachable H₀ (· ∈ ws)
  let H : LeanHeap := fun a => if a = p then some arr else if R a then H₀ a else none
  -- A heap that some element's view sees is encoded.
  have hE0 : ∀ a, R a → ∃ rd, Encodes A H₀ rd := fun a ha => by
    have : ∃ w, w ∈ ws := by
      induction ha with
      | root h => exact ⟨_, h⟩
      | edge _ _ _ ih => exact ih
    obtain ⟨w, hw⟩ := this
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (hel i hi (hl ▸ hi)).1.encodes
  -- No reached object is at `p`.
  have hne : ∀ a o, R a → H₀ a = some o → a ≠ p := by
    rintro a o ha ho rfl
    obtain ⟨rd, hE⟩ := hE0 _ ha
    have := Obj.extent_ge (hE.objAt ho).2.1
    rcases hdisA _ _ ha ho with h | h
    · omega
    · simp only [Layout.arrayDataOff] at h; omega
  have hHa : ∀ {a o}, H a = some o → (a = p ∧ o = arr) ∨ (a ≠ p ∧ R a ∧ H₀ a = some o) := by
    intro a o h
    simp only [H] at h
    split at h
    · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
    · split at h
      · exact .inr ⟨‹_›, ‹_›, h⟩
      · cases h
  have hHp : H p = some arr := by simp [H]
  have hHR : ∀ {a o}, R a → H₀ a = some o → H a = some o := fun ha ho => by
    simp [H, hne _ _ ha ho, ha, ho]
  -- The words of `ws` are below `2 ^ 64`.
  have hlt : ∀ w ∈ ws, w < 2 ^ 64 := fun w hw => by
    rcases hword w hw with h | h
    · exact h.2
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
      have hR : R w := .root hw
      obtain ⟨rd, hE⟩ := hE0 _ hR
      have := (hE.objAt ho).1.2.2
      have := Obj.extent_ge (hE.objAt ho).2.1
      have _htl := A.top_le; omega
  have hp : ws.length * 8 + 24 + p ≤ 2 ^ 64 := by
    have := hok.2.2; have _htl := A.top_le; simp only [Layout.arrayDataOff] at this; omega
  have hEnc : ∃ rd, Encodes A H rd := by
    refine encodes_exists_iff.mpr ⟨fun a o h => ?_, fun a o h r hr => ?_, ?_⟩
    · rcases hHa h with ⟨rfl, rfl⟩ | ⟨-, hR, ho⟩
      · refine ⟨by simpa [arr, Obj.extent, hl] using hok, ?_, trivial⟩
        simp only [arr, arrayHdr, Obj.WF, ObjBody.fields]
        refine ⟨?_, ?_, ?_, ?_, ?_, hlt, ?_, ?_⟩ <;> first | decide | rfl | exact Nat.le_refl _
      · obtain ⟨rd, hE⟩ := hE0 _ hR
        exact ⟨(hE.objAt ho).1, (hE.objAt ho).2.1, (hE.objAt ho).encodable⟩
    · show (H r).isSome
      by_cases hrp : r = p
      · simp [hrp, hHp]
      rcases hHa h with ⟨rfl, rfl⟩ | ⟨-, hR, ho⟩
      · simp only [arr, ObjBody.refs, ObjBody.fields, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not] at hr
        rcases hword r hr.1 with h' | h'
        · exact absurd h'.1 hr.2
        · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp h'
          rw [hHR (.root hr.1) ho']; rfl
      · obtain ⟨rd, hE⟩ := hE0 _ hR
        have hlr := hE.2.1 a o ho r hr
        obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlr
        rw [hHR (.edge hR ho hr) ho']; rfl
    · intro a b oa ob ha hb hab
      rcases hHa ha with ⟨rfl, rfl⟩ | ⟨-, hRa, hoa⟩ <;>
        rcases hHa hb with ⟨rfl, rfl⟩ | ⟨-, hRb, hob⟩
      · exact absurd rfl hab
      · have := hdisA _ _ hRb hob
        simp only [arr, Obj.extent, Layout.arrayDataOff] at this ⊢; omega
      · have := hdisA _ _ hRa hoa
        simp only [arr, Obj.extent, Layout.arrayDataOff] at this ⊢; omega
      · obtain ⟨rd, hE⟩ := hE0 _ hRa
        exact hE.2.2 a b oa ob hoa hob hab
  -- What `H` reaches from `p` is `p`, or what `H₀` reaches from a word.
  have hreach : ∀ a, H.Reaches (· = p) a → a = p ∨ ∃ i, ∃ (hi : i < ws.length),
      H₀.Reaches (· = ws[i]) a := by
    intro a ha
    induction ha with
    | root h => exact .inl h
    | @step a b o _ hH hb ih =>
      rcases hHa hH with ⟨rfl, rfl⟩ | ⟨hap, -, ho⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show b ∈ ws from hb)
        exact .inr ⟨i, hi, .root rfl⟩
      · rcases ih with h | ⟨i, hi, h⟩
        · exact absurd h hap
        · exact .inr ⟨i, hi, .step h ho hb⟩
  refine ⟨H, encodesView_iff.mpr ⟨hEnc, fun a o hr h => ?_⟩, ?_⟩
  · rcases hHa h with ⟨rfl, rfl⟩ | ⟨hap, -, ho⟩
    · simp only [FootAt, arr, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨hl ▸ hsz, hws⟩
    · rcases hreach a hr with h' | ⟨i, hi, h'⟩
      · exact absurd h' hap
      · exact (hel i hi (hl ▸ hi)).1.footAt h' ho
  · refine ⟨?_, arrayHdr, ws.length, ws, hHp, rfl, hl, fun i hw hx => ?_⟩
    · have := hok; have _htl := A.top_le; simp only [ObjAddrOK, Layout.arrayDataOff] at this
      exact ⟨this.1, this.2.1, by omega⟩
    refine LeanRepr.Local.frame (fun a ha => ?_) (hel i hw hx).2
    -- A footprint address of `ws[i]` is reached from `ws`, and is an
    -- object of `H₀`: the root is one (`hword`), and `H₀` is closed.
    have hRa : R a := by
      induction ha with
      | root h => exact .root (h.1 ▸ List.getElem_mem hw)
      | edge _ hb hr ih => exact .edge ih hb hr
    have hlv : (H₀ a).isSome := by
      induction ha with
      | root h =>
        obtain ⟨rfl, hns⟩ := h
        rcases hword _ (List.getElem_mem hw) with h' | h'
        · exact absurd h'.1 hns
        · exact h'
      | @edge c b o hc hb hr ih =>
        obtain ⟨rd, hE⟩ := (hel i hw hx).1.encodes
        exact hE.2.1 c o hb b hr
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hlv
    simp [SameShape, ho, hHR hRa ho]

end LeanObjectModel
