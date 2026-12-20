/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.PointsTo
public import LeanObjectModel.Repr.Derive

/-!
# Constructor objects: reads, construction, locality and update

Generic facts about a constructor object stated as `CtorObjAt` (the
vocabulary `deriving LeanRepr` writes its representations in). The
handler (`derive/LeanObjectModelDerive.lean`) generates, for each derived
type, thin per-constructor and per-field lemmas that instantiate these;
each is proved in the user's module, and none is a definition.

The reads through a view take the representation as a hypothesis
`hb : ∀ H, LeanRepr.boxed H x p → CtorObjAt H p t n s (P H)`, with `P H`
the whole conjunction or the conjunct for one field (so that it can say
`LeanRepr.boxed H y …` or `LeanRepr.repr H y …` in the witness heap),
which a derived type meets by unfolding; `ValueAt.box_eq` takes
`∀ H, LeanRepr.boxed H x p → p = box c`, and the locality and update
lemmas take `CtorObjAt` facts in a given heap.

- **Through a view** (`p ⇝[view] x`): the tag byte (`ValueAt.ctor_tag`,
  at `p + 7`, which is in the footprint), the address
  (`ValueAt.ctor_addr`), an object field's word and the value it holds
  (`ValueAt.ctor_field`, `ValueAt.ctor_field_of_word`), a scalar's bytes
  and the value they encode (`ValueAt.ctor_scalar`,
  `ValueAt.ctor_scalar_of_bytes`); and, for the inversion of a type with
  several constructors, that another constructor's tag or a tagged
  scalar is not read (`ValueAt.ctor_tag_ne`, `ValueAt.ctor_not_scalar`,
  `ValueAt.box_eq`).
- **Locality**: `CtorObjAt.frame`, for `LeanRepr.Local` instances.
- **In-place update** of an object field of an object nothing else refers
  to (`NoRefsTo`, which `Uniq.sole` gives from `Uniq`, `RCSound` and
  `Ref`): `CtorObjAt.set_other` and `CtorObjAt.set_self`, in the heap
  `H.set p (hdr, .ctor (objs.set j q) sc)`.
- **A new object** at an address outside the fields' footprints keeps
  their facts (`LeanRepr.boxed_set_of_not_footprint`).
-/

@[expose] public section

namespace LeanObjectModel

variable {view : ByteReader} {p : Nat}

/-! ## Byte lists -/

/-- A sub-range of a byte list held from `a`. -/
theorem BytesAt.drop_take {rd : ByteReader} {a : Nat} {l : List UInt8} (h : BytesAt rd a l)
    (off m : Nat) : BytesAt rd (a + off) ((l.drop off).take m) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have := h (off + i) (by omega)
  simpa [Nat.add_assoc] using this

/-! ## The object at a constructor fact -/

theorem CtorObjAt.mono {H : LeanHeap} {w t n s : Nat} {P Q : List Nat → List UInt8 → Prop}
    (h : CtorObjAt H w t n s P)
    (hPQ : ∀ objs sc, objs.length = n → sc.length = s → P objs sc → Q objs sc) :
    CtorObjAt H w t n s Q :=
  let ⟨hw, hdr, objs, sc, hH, ht, ho, hl, hs, hP⟩ := h
  ⟨hw, hdr, objs, sc, hH, ht, ho, hl, hs, hPQ objs sc hl hs hP⟩

/-- A constructor fact read at the object the heap holds. -/
theorem CtorObjAt.of_at {H : LeanHeap} {w t n s : Nat} {P : List Nat → List UInt8 → Prop}
    {hdr : ObjHdr} {objs : List Nat} {sc : List UInt8} (h : CtorObjAt H w t n s P)
    (hH : H w = some (hdr, .ctor objs sc)) :
    IsObjPtr w ∧ hdr.tag = t ∧ hdr.other = n ∧ objs.length = n ∧ sc.length = s ∧ P objs sc := by
  obtain ⟨hw, hdr', objs', sc', hH', ht, ho, hl, hs, hP⟩ := h
  rw [hH] at hH'
  cases hH'
  exact ⟨hw, ht, ho, hl, hs, hP⟩

/-- A constructor object through a view: its tag byte, its object words
(each below `2 ^ 64` and reached), and its scalar area are in the view,
and its extent fits. -/
theorem CtorObjAt.footprintView {H : LeanHeap} {roots : Nat → Prop} {t n s : Nat}
    {P : List Nat → List UInt8 → Prop} (hV : EncodesView H roots view)
    (hp : H.Reaches roots p) (h : CtorObjAt H p t n s P) :
    ∃ hdr objs sc, H p = some (hdr, .ctor objs sc) ∧ objs.length = n ∧ sc.length = s ∧
      P objs sc ∧ ObjAddrOK p (align8 (Layout.ctorObjsOff + 8 * n + s)) ∧
      view (p + Layout.offTag) = some (UInt8.ofNat t) ∧
      WordsAt view (p + Layout.ctorObjsOff) objs ∧
      BytesAt view (p + Layout.ctorObjsOff + 8 * n) sc ∧
      ∀ q ∈ objs, q < 2 ^ 64 ∧ H.Reaches roots q := by
  obtain ⟨-, hdr, objs, sc, hH, ht, -, hl, hs, hP⟩ := h
  obtain ⟨rd, hE⟩ := hV.encodes
  obtain ⟨hok, hwf, -⟩ := hE.objAt hH
  have hf := hV.footAt hp hH
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hf
  obtain ⟨-, hb⟩ := hf
  obtain ⟨hws, hsc⟩ := BytesAt.append.mp hb
  have hlt : ∀ q ∈ objs, q < 2 ^ 64 := fun q hq => hwf.2.2.2.2.2.1 q (by simpa [ObjBody.fields] using hq)
  refine ⟨hdr, objs, sc, hH, hl, hs, hP, ?_, ?_, hws, ?_, fun q hq => ⟨hlt q hq, .step hp hH hq⟩⟩
  · simpa [Obj.extent, hl, hs] using hok
  · simpa [ht] using hV.ctor_tag hp hH
  · simpa [wordBytes_length, hl] using hsc

section ValueAt

variable {α : Type} [LeanRepr α] {x : α} {t n s : Nat}

/-- The tag byte, at `p + 7`, is the constructor's tag. -/
theorem ValueAt.ctor_tag {P : LeanHeap → List Nat → List UInt8 → Prop}
    (hb : ∀ H, LeanRepr.boxed H x p → CtorObjAt H p t n s (P H)) (h : p ⇝[view] x) :
    view (p + Layout.offTag) = some (UInt8.ofNat t) :=
  let ⟨H, hV, h⟩ := h
  let ⟨_, _, _, _, _, _, _, _, ht, _⟩ := (hb H h).footprintView hV .self; ht

/-- The object's extent fits: `p` is nonzero and 8-aligned, and its
rounded size `align8 (8 + 8 * n + s)` ends within `2 ^ 64`. -/
theorem ValueAt.ctor_addr {P : LeanHeap → List Nat → List UInt8 → Prop}
    (hb : ∀ H, LeanRepr.boxed H x p → CtorObjAt H p t n s (P H)) (h : p ⇝[view] x) :
    ObjAddrOK p (align8 (Layout.ctorObjsOff + 8 * n + s)) :=
  let ⟨H, hV, h⟩ := h
  let ⟨_, _, _, _, _, _, _, hok, _⟩ := (hb H h).footprintView hV .self; hok

/-- The word `p` itself (the pointer, not a word loaded from address
`p`, which would be the header) is an object, not a tagged scalar. -/
theorem ValueAt.ctor_not_scalar {P : LeanHeap → List Nat → List UInt8 → Prop}
    (hb : ∀ H, LeanRepr.boxed H x p → CtorObjAt H p t n s (P H)) (h : p ⇝[view] x) :
    ¬ IsScalar p :=
  let ⟨H, _, h⟩ := h; (hb H h).1.not_isScalar

/-- Another constructor's tag is not read. -/
theorem ValueAt.ctor_tag_ne {P : LeanHeap → List Nat → List UInt8 → Prop} {t' : Nat}
    (hb : ∀ H, LeanRepr.boxed H x p → CtorObjAt H p t n s (P H)) (h : p ⇝[view] x)
    (ht : view (p + Layout.offTag) = some (UInt8.ofNat t')) (hne : UInt8.ofNat t ≠ UInt8.ofNat t') :
    False :=
  hne (Option.some.inj ((h.ctor_tag hb).symm.trans ht))

/-- A nullary constructor's word is its box. -/
theorem ValueAt.box_eq {c : Nat} (hb : ∀ H, LeanRepr.boxed H x p → p = box c)
    (h : p ⇝[view] x) : p = box c :=
  let ⟨H, _, h⟩ := h; hb H h

/-- An object field `j`: the word at `p + 8 + 8 * j` (written `p + a`)
is a word below `2 ^ 64` that holds the field. -/
theorem ValueAt.ctor_field {β : Type} [LeanRepr β] {y : β} {j a : Nat}
    (hb : ∀ H, LeanRepr.boxed H x p →
      CtorObjAt H p t n s fun objs _ => LeanRepr.boxed H y (objs.getD j 0))
    (hj : j < n) (ha : a = Layout.ctorObjsOff + 8 * j) (h : p ⇝[view] x) :
    ∃ q, WordAt view (p + a) q ∧ q < 2 ^ 64 ∧ (q ⇝[view] y) := by
  obtain ⟨H, hV, h⟩ := h
  obtain ⟨-, objs, -, hH, hl, -, hy, -, -, hws, -, hq⟩ := (hb H h).footprintView hV .self
  have hj' : j < objs.length := hl ▸ hj
  have hm : objs[j] ∈ objs := List.getElem_mem hj'
  have hg : objs.getD j 0 = objs[j] := by simp [List.getD_eq_getElem?_getD, hj']
  refine ⟨objs[j], ?_, (hq _ hm).1, H, hV.reroot fun _ e => e ▸ (hq _ hm).2, hg ▸ hy⟩
  have := hws.get hj'
  rwa [ha, ← Nat.add_assoc]

/-- Any word below `2 ^ 64` read at object field `j` holds the field. -/
theorem ValueAt.ctor_field_of_word {β : Type} [LeanRepr β] {y : β} {j a q : Nat}
    (hb : ∀ H, LeanRepr.boxed H x p →
      CtorObjAt H p t n s fun objs _ => LeanRepr.boxed H y (objs.getD j 0))
    (hj : j < n) (ha : a = Layout.ctorObjsOff + 8 * j) (h : p ⇝[view] x)
    (hw : WordAt view (p + a) q) (hq : q < 2 ^ 64) : q ⇝[view] y := by
  obtain ⟨q', hw', hq', hv⟩ := h.ctor_field hb hj ha
  rwa [hw.unique hw' hq hq']

/-- A scalar field of kind `k` at offset `off` of the scalar area: the
`k.size` bytes at `p + 8 + 8 * n + off` (written `p + a`) encode it. The
field's `repr` holds in some heap (the one `p ⇝[view] x` is witnessed
by), with no fact tying it to the view or to a heap the caller knows:
enough for the scalar types, whose `repr` reads no heap, not for a custom
scalar representation that reads one. -/
theorem ValueAt.ctor_scalar {β : Type} [LeanRepr β] {y : β} {k : ScalarKind} {off a : Nat}
    (hb : ∀ H, LeanRepr.boxed H x p →
      CtorObjAt H p t n s fun _ sc => LeanRepr.repr H y (scalarField k sc off))
    (hoff : off + k.size ≤ s) (ha : a = Layout.ctorObjsOff + 8 * n + off) (h : p ⇝[view] x) :
    ∃ bs : List UInt8, bs.length = k.size ∧ BytesAt view (p + a) bs ∧
      ∃ H, LeanRepr.repr H y (k.abiVal (ofLeBytes bs)) := by
  obtain ⟨H, hV, h⟩ := h
  obtain ⟨-, -, sc, -, -, hs, hy, -, -, -, hsc, -⟩ := (hb H h).footprintView hV .self
  refine ⟨(sc.drop off).take k.size, by simp; omega, ?_, H, hy⟩
  have := hsc.drop_take off k.size
  rw [ha]; simpa only [Nat.add_assoc] using this

/-- Any `k.size` bytes read at a scalar field encode it. -/
theorem ValueAt.ctor_scalar_of_bytes {β : Type} [LeanRepr β] {y : β} {k : ScalarKind}
    {off a : Nat} {bs : List UInt8}
    (hb : ∀ H, LeanRepr.boxed H x p →
      CtorObjAt H p t n s fun _ sc => LeanRepr.repr H y (scalarField k sc off))
    (hoff : off + k.size ≤ s) (ha : a = Layout.ctorObjsOff + 8 * n + off) (h : p ⇝[view] x)
    (hbs : BytesAt view (p + a) bs) (hl : bs.length = k.size) :
    ∃ H, LeanRepr.repr H y (k.abiVal (ofLeBytes bs)) := by
  obtain ⟨bs', hl', hbs', hy⟩ := h.ctor_scalar hb hoff ha
  rwa [hbs.unique hbs' (hl.trans hl'.symm)]

end ValueAt

/-! ## Locality -/

/-- A constructor fact in a heap with the same shapes on its footprint:
the object has the same tag, `m_other` and body there (`SameShape`; its
count and `m_cs_sz` may differ, so they are not carried across), and
each field's footprint is inside its footprint, so the fields' facts can
be moved along (`LeanRepr.Local.frame`). -/
theorem CtorObjAt.frame {H H' : LeanHeap} {w t n s : Nat} {P Q : List Nat → List UInt8 → Prop}
    (hag : ∀ a, Footprint H w a → SameShape H H' a) (h : CtorObjAt H w t n s P)
    (hPQ : ∀ objs sc, objs.length = n →
      (∀ j, j < n → ∀ a, Footprint H (objs.getD j 0) a → SameShape H H' a) →
      P objs sc → Q objs sc) :
    CtorObjAt H' w t n s Q := by
  obtain ⟨hw, hd, objs, sc, ho, ht, hn, hl, hs, hP⟩ := h
  obtain ⟨hd', ho', ht', hn'⟩ := (hag w (.root hw)).some ho
  refine ⟨hw, hd', objs, sc, ho', ht'.trans ht, hn'.trans hn, hl, hs,
    hPQ objs sc hl (fun j hj a ha => hag a ?_) hP⟩
  have hj' : j < objs.length := hl ▸ hj
  have hg : objs.getD j 0 = objs[j] := by simp [List.getD_eq_getElem?_getD, hj']
  refine Footprint.field hw ho (show objs.getD j 0 ∈ objs by rw [hg]; exact List.getElem_mem hj')
    (fun b hb hfb hns => ?_) ha
  subst hb; exact ctor_refs_of_field (by simpa [ObjBody.fields] using hfb) hns

/-! ## In-place update of an object field

An object nothing refers to (`NoRefsTo H p`; `Uniq.sole` gives it for an
exclusive object the caller holds a reference to) is outside every other
word's footprint (`NoRefsTo.not_footprint`), so replacing it keeps every
`LeanRepr.Local` fact at another word (a fact that reads only its
footprint's shapes; another representation could read `H p` itself). -/

/-- Replacing the object at `p` keeps the shapes of another word's
footprint. -/
theorem NoRefsTo.set_sameShape {H : LeanHeap} {w : Nat} {o : Obj} (hno : NoRefsTo H p)
    (hw : w ≠ p) : ∀ a, Footprint H w a → SameShape H (H.set p o) a := fun a ha => by
  have hap : a ≠ p := fun e => hno.not_footprint hw (e ▸ ha)
  simp [SameShape, LeanHeap.set, hap]

/-- Adding or replacing the object at an address `w` outside a word's
footprint keeps every `LeanRepr.Local` fact at that word: the lemma a
constructor build uses to carry its fields' facts into the heap holding
the new object (the allocator's fresh address is outside every live
footprint). -/
theorem LeanRepr.boxed_set_of_not_footprint {β : Type} [LeanRepr β] [LeanRepr.Local β] {y : β}
    {H : LeanHeap} {q w : Nat} {o : Obj} (hw : ∀ a, Footprint H q a → a ≠ w)
    (h : LeanRepr.boxed H y q) : LeanRepr.boxed (H.set w o) y q :=
  LeanRepr.Local.frame (fun a ha => by simp [SameShape, LeanHeap.set, hw a ha]) h

/-- An object nothing refers to is not one of its own fields. -/
theorem NoRefsTo.ctor_field_ne {H : LeanHeap} {hdr : ObjHdr} {objs : List Nat} {sc : List UInt8}
    (hno : NoRefsTo H p) (hp : IsObjPtr p) (hH : H p = some (hdr, .ctor objs sc)) {f : Nat}
    (hf : f ∈ objs) : f ≠ p := fun e =>
  hno p _ hH (ctor_refs_of_field (e ▸ hf) hp.not_isScalar)

theorem List.getD_set_ne' {l : List Nat} {i j q : Nat} (hij : i ≠ j) :
    (l.set j q).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm hij]

theorem List.getD_set_self' {l : List Nat} {j q : Nat} (hj : j < l.length) :
    (l.set j q).getD j 0 = q := by
  simp [List.getD_eq_getElem?_getD, hj]

section Update

variable {H : LeanHeap} {hdr : ObjHdr} {objs : List Nat} {sc sc' : List UInt8} {j q : Nat}
  {β : Type} [LeanRepr β] [LeanRepr.Local β] {y : β}

/-- Another object field keeps its fact when field `j` is replaced. -/
theorem CtorObjAt.set_other (hno : NoRefsTo H p) (hp : IsObjPtr p)
    (hH : H p = some (hdr, .ctor objs sc)) {i : Nat} (hi : i < objs.length) (hij : i ≠ j)
    (h : LeanRepr.boxed H y (objs.getD i 0)) :
    LeanRepr.boxed (H.set p (hdr, .ctor (objs.set j q) sc')) y ((objs.set j q).getD i 0) := by
  rw [List.getD_set_ne' hij]
  have hg : objs.getD i 0 = objs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  exact LeanRepr.Local.frame (hno.set_sameShape
    (hg ▸ hno.ctor_field_ne hp hH (List.getElem_mem hi))) h

/-- The new word `q` of field `j`, which holds `y` in the old heap and is
not `p`, holds it in the new one. -/
theorem CtorObjAt.set_self (hno : NoRefsTo H p) (hj : j < objs.length) (hq : q ≠ p)
    (h : LeanRepr.boxed H y q) :
    LeanRepr.boxed (H.set p (hdr, .ctor (objs.set j q) sc')) y ((objs.set j q).getD j 0) := by
  rw [List.getD_set_self' hj]
  exact LeanRepr.Local.frame (hno.set_sameShape hq) h

/-- The new heap holds the updated object at `p`. -/
theorem CtorObjAt.set_at : (H.set p (hdr, .ctor (objs.set j q) sc')) p =
    some (hdr, .ctor (objs.set j q) sc') := by
  simp [LeanHeap.set]

end Update

end LeanObjectModel
