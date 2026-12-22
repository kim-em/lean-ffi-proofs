/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.FreeFacts
public import LeanObjectModel.Repr.Objects

/-!
# Ownership assertions

The assertions of the proof tools (PLAN.md, *Proof tools*), as plain
predicates over the heap and the caller's references, with their
soundness against `RCSound`, `RCBalanced` and `FrameOK`:
- `PointsTo H p o`, `p ↦ₒ o`: the heap holds `o` at `p`;
- `Ref ext p`: one counted reference to `p` held outside the heap;
- `Uniq H p`: what `lean_is_exclusive(p) == 1` shows, a single-threaded
  count of 1. With `Ref`, under `RCSound`, it is the only reference:
  nothing in the heap refers to `p` (`Uniq.sole`);
- `exclusive_frame`: writing the object at `p` preserves every
  representation fact at another word, given `uniq p` and the right to
  mutate `p` (an owned argument, whose reference the caller passed). The
  count check alone does not say who holds the one reference: a borrowed
  `p` at count 1 is the caller's, whose fact about `p` must survive;
- `Uniq.not_borrowed`: under `BorrowKept` (at entry, a borrowed
  argument is counted by a reference the call does not consume, a
  premise about the compiler), an exclusive owned argument is not also passed borrowed, so
  `exclusive_frame_borrowed` covers every borrowed argument;
- `Reuses`: the no-allocation, in-place guarantee of `reuses`.

`OwnershipGlobal.lean` restates `Uniq.sole` and `exclusive_frame` over
the global invariant (`GlobalInv`), where other threads may have
transfers in flight.

Representation facts are local (`LeanRepr.Local`): they read only the
tags, `m_other` and bodies of the objects reachable from their word
(`Footprint`), never a count.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Assertions -/

/-- `p ↦ₒ o`: the heap holds the object `o` at `p`. -/
def PointsTo (H : LeanHeap) (p : Nat) (o : Obj) : Prop := H p = some o

/-- `ref p`: the caller holds a counted reference to `p` (`ext` as in
`RCSound`). -/
def Ref (ext : Nat → Nat) (p : Nat) : Prop := 1 ≤ ext p

/-- `uniq p`: `lean_is_exclusive(p)` returned 1 (lean.h:790-796): `p` is
an object with a single-threaded count of 1. -/
def Uniq (H : LeanHeap) (p : Nat) : Prop := ∃ o, H p = some o ∧ o.1.rc = 1

instance (H : LeanHeap) (p : Nat) : Decidable (Uniq H p) :=
  match h : H p with
  | none => .isFalse fun ⟨o, ho, _⟩ => by rw [h] at ho; cases ho
  | some o => if hr : o.1.rc = 1 then .isTrue ⟨o, h, hr⟩ else
      .isFalse fun ⟨o', ho, hr'⟩ => by rw [h] at ho; cases ho; exact hr hr'

theorem RCSoundMT.toRCSound {H : LeanHeap} {ext : Nat → Nat} (h : RCSoundMT H ext) :
    RCSound H ext := by
  obtain ⟨S, hS, hb⟩ := h
  exact ⟨S, hS, fun a o n ha hk => hb a o n ha (by rw [hk]; rfl)⟩

/-- A unique object the caller holds a reference to has no other
reference: the caller's is its only one, and no object refers to it. -/
theorem Uniq.sole {H : LeanHeap} {ext : Nat → Nat} {p : Nat} (hS : RCSound H ext)
    (hu : Uniq H p) (hr : Ref ext p) : ext p = 1 ∧ NoRefsTo H p := by
  obtain ⟨S, hSup, hb⟩ := hS
  obtain ⟨o, ho, h1⟩ := hu
  have := hb p o 1 ho (by rw [h1]; rfl)
  refine ⟨by unfold Ref at hr; omega, fun c oc hc hm => ?_⟩
  have := edgesFrom_pos_of_mem (hSup.2 c (by simp [hc])) hc hm
  unfold Ref at hr; omega

/-- The right to mutate `p` (PLAN.md, `exclusive_frame`): it is passed as
an owned argument, so the caller's reference to it passes to the call. -/
def RightToMutate (own : List Own) (args : List AbiVal) (p : Nat) : Prop :=
  0 < ownedRefs own args p

/-! ## Footprints and locality -/

/-- The objects a representation fact at the word `w` may read: those
reachable from `w` when it is an object pointer. A tagged scalar reads
nothing. -/
def Footprint (H : LeanHeap) (w : Nat) : Nat → Prop :=
  Reachable H fun a => a = w ∧ ¬ IsScalar a

/-- `H'` holds an object of the same shape as `H` at `a`: the same tag,
`m_other` and body, or none in both. Counts and `m_cs_sz` may differ. -/
def SameShape (H H' : LeanHeap) (a : Nat) : Prop :=
  ((H a).map fun o => (o.1.tag, o.1.other, o.2)) = ((H' a).map fun o => (o.1.tag, o.1.other, o.2))

theorem SameShape.some {H H' : LeanHeap} {a : Nat} {hd : ObjHdr} {b : ObjBody}
    (h : SameShape H H' a) (ha : H a = some (hd, b)) :
    ∃ hd', H' a = some (hd', b) ∧ hd'.tag = hd.tag ∧ hd'.other = hd.other := by
  unfold SameShape at h; rw [ha] at h
  cases h' : H' a with
  | none => rw [h'] at h; cases h
  | some o' =>
    rw [h'] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hd', b'⟩ := o'
    obtain ⟨e1, e2, e3⟩ := h
    subst e3; exact ⟨hd', rfl, e1.symm, e2.symm⟩

/-- What `H` reaches from any roots, a heap of the same shape on what
`H` reaches from them reaches. -/
theorem Reachable.of_shape {H H' : LeanHeap} {R : Nat → Prop}
    (hsh : ∀ c, Reachable H R c → SameShape H H' c) {d : Nat} (h : Reachable H R d) :
    Reachable H' R d := by
  induction h with
  | root e => exact .root e
  | @edge b c ob hr hb hm ih =>
    obtain ⟨hd', hb', -, -⟩ := (hsh b hr).some hb
    exact .edge ih hb' hm

/-- A representation that reads only the shapes of its footprint. Every
instance here is local: none reads a count. -/
class LeanRepr.Local (α : Type) [LeanRepr α] : Prop where
  frame {H H' : LeanHeap} {x : α} {w : Nat} :
    (∀ a, Footprint H w a → SameShape H H' a) → LeanRepr.boxed H x w → LeanRepr.boxed H' x w

theorem Footprint.root {H : LeanHeap} {w : Nat} (h : IsObjPtr w) : Footprint H w w :=
  Reachable.root ⟨rfl, h.not_isScalar⟩

/-- A field's footprint is inside its parent's. -/
theorem Footprint.field {H : LeanHeap} {w f : Nat} {o : Obj} (hw : IsObjPtr w) (ho : H w = some o)
    (hf : f ∈ o.2.fields) (hs : ∀ (b : ObjBody), b = o.2 → f ∈ b.fields → ¬ IsScalar f → f ∈ b.refs)
    {a : Nat} (h : Footprint H f a) : Footprint H w a := by
  induction h with
  | root h => obtain ⟨rfl, hns⟩ := h; exact .edge (Reachable.root ⟨rfl, hw.not_isScalar⟩) ho (hs _ rfl hf hns)
  | edge _ hb hr ih => exact .edge ih hb hr

theorem ctor_refs_of_field {objs : List Nat} {sc : List UInt8} {f : Nat} (hf : f ∈ objs)
    (hns : ¬ IsScalar f) : f ∈ (ObjBody.ctor objs sc).refs := by
  simp [ObjBody.refs, ObjBody.fields, List.mem_filter, hf, hns]

theorem array_refs_of_field {cap : Nat} {elems : List Nat} {f : Nat} (hf : f ∈ elems)
    (hns : ¬ IsScalar f) : f ∈ (ObjBody.array cap elems).refs := by
  simp [ObjBody.refs, ObjBody.fields, List.mem_filter, hf, hns]

/-- A constructor fact is local, and each field's footprint is inside
the constructor's. -/
theorem CtorAt.local {H H' : LeanHeap} {w tag : Nat} {fields : List Nat}
    (hag : ∀ a, Footprint H w a → SameShape H H' a) (h : CtorAt H w tag fields) :
    CtorAt H' w tag fields ∧ ∀ f ∈ fields, ∀ a, Footprint H f a → Footprint H w a := by
  obtain ⟨hw, hd, ho, ht, hn⟩ := h
  obtain ⟨hd', ho', ht', hn'⟩ := (hag w (.root hw)).some ho
  refine ⟨⟨hw, hd', ho', ht'.trans ht, hn'.trans hn⟩, fun f hf a ha => ?_⟩
  refine Footprint.field hw ho hf (fun b hb hfb hns => ?_) ha
  subst hb; exact ctor_refs_of_field hf hns

theorem BoxedBytes.local {H H' : LeanHeap} {w : Nat} {bytes : List UInt8}
    (hag : ∀ a, Footprint H w a → SameShape H H' a) (h : BoxedBytes H w bytes) :
    BoxedBytes H' w bytes := by
  obtain ⟨hw, hd, ho, ht, hn⟩ := h
  obtain ⟨hd', ho', ht', hn'⟩ := (hag w (.root hw)).some ho
  exact ⟨hw, hd', ho', ht'.trans ht, hn'.trans hn⟩

instance : LeanRepr.Local UInt8 := ⟨fun _ h => h⟩
instance : LeanRepr.Local UInt16 := ⟨fun _ h => h⟩
instance : LeanRepr.Local UInt32 := ⟨fun _ h => h⟩
instance : LeanRepr.Local Int8 := ⟨fun _ h => h⟩
instance : LeanRepr.Local Int16 := ⟨fun _ h => h⟩
instance : LeanRepr.Local Int32 := ⟨fun _ h => h⟩
instance : LeanRepr.Local Bool := ⟨fun _ h => h⟩
instance : LeanRepr.Local Char := ⟨fun _ h => h⟩
instance : LeanRepr.Local Unit := ⟨fun _ h => h⟩
theorem IsBigNum.local {H H' : LeanHeap} {w : Nat} {bs : List UInt8}
    (hag : ∀ a, Footprint H w a → SameShape H H' a) (h : IsBigNum H w bs) : IsBigNum H' w bs := by
  obtain ⟨⟨hw, hd, cap, ho, ht, he⟩, hl⟩ := h
  obtain ⟨hd', ho', ht', hn'⟩ := (hag _ (.root hw)).some ho
  exact ⟨⟨hw, hd', cap, ho', ht'.trans ht, by simp only [ObjHdr.elemSize, hn']; exact he⟩, hl⟩

instance : LeanRepr.Local Nat where
  frame hag h := by
    show IsNat _ _ _; have h : IsNat _ _ _ := h
    unfold IsNat at h ⊢; split at h <;> rename_i hs <;> simp only [hs, ite_true, ite_false]
    · exact h
    · exact IsBigNum.local hag h
instance : LeanRepr.Local Int where
  frame hag h := by
    show IsInt _ _ _; have h : IsInt _ _ _ := h
    unfold IsInt at h ⊢; split at h <;> rename_i hs <;> simp only [hs, ite_true, ite_false]
    · exact h
    · exact IsBigNum.local hag h
instance : LeanRepr.Local UInt64 := ⟨fun hag h => BoxedBytes.local hag h⟩
instance : LeanRepr.Local USize := ⟨fun hag h => BoxedBytes.local hag h⟩
instance : LeanRepr.Local Int64 := ⟨fun hag h => BoxedBytes.local hag h⟩
instance : LeanRepr.Local ISize := ⟨fun hag h => BoxedBytes.local hag h⟩
instance : LeanRepr.Local Float :=
  ⟨fun hag ⟨bits, hb, h⟩ => ⟨bits, hb, BoxedBytes.local hag h⟩⟩
instance : LeanRepr.Local Float32 :=
  ⟨fun hag ⟨bits, hb, h⟩ => ⟨bits, hb, BoxedBytes.local hag h⟩⟩

instance : LeanRepr.Local ByteArray where
  frame hag h := by
    obtain ⟨hw, hd, cap, ho, ht, he⟩ := h
    obtain ⟨hd', ho', ht', hn'⟩ := (hag _ (.root hw)).some ho
    exact ⟨hw, hd', cap, ho', ht'.trans ht, by simp only [ObjHdr.elemSize, hn']; exact he⟩

instance : LeanRepr.Local FloatArray where
  frame hag h := by
    obtain ⟨hw, hd, cap, ws, hws, ho, ht, he⟩ := h
    obtain ⟨hd', ho', ht', hn'⟩ := (hag _ (.root hw)).some ho
    exact ⟨hw, hd', cap, ws, hws, ho', ht'.trans ht, by simp only [ObjHdr.elemSize, hn']; exact he⟩

instance : LeanRepr.Local String where
  frame hag h := by
    obtain ⟨hw, hd, cap, ho, ht⟩ := h
    obtain ⟨hd', ho', ht', -⟩ := (hag _ (.root hw)).some ho
    exact ⟨hw, hd', cap, ho', ht'.trans ht⟩

instance {α : Type} [LeanRepr α] [LeanRepr.Local α] : LeanRepr.Local (Option α) where
  frame {H H' x w} hag h := by
    cases x with
    | none => exact h
    | some x =>
      obtain ⟨f, hc, hf⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf⟩

instance {α β : Type} [LeanRepr α] [LeanRepr β] [LeanRepr.Local α] [LeanRepr.Local β] :
    LeanRepr.Local (α × β) where
  frame {H H' x w} hag h := by
    obtain ⟨f, g, hc, hf, hg⟩ := h
    obtain ⟨hc', hsub⟩ := hc.local hag
    exact ⟨f, g, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf,
      LeanRepr.Local.frame (fun a ha => hag a (hsub g (by simp) a ha)) hg⟩

instance {α β : Type} [LeanRepr α] [LeanRepr β] [LeanRepr.Local α] [LeanRepr.Local β] :
    LeanRepr.Local (α ⊕ β) where
  frame {H H' x w} hag h := by
    cases x with
    | inl x =>
      obtain ⟨f, hc, hf⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf⟩
    | inr x =>
      obtain ⟨f, hc, hf⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf⟩

instance {ε α : Type} [LeanRepr ε] [LeanRepr α] [LeanRepr.Local ε] [LeanRepr.Local α] :
    LeanRepr.Local (Except ε α) where
  frame {H H' x w} hag h := by
    cases x with
    | error x =>
      obtain ⟨f, hc, hf⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf⟩
    | ok x =>
      obtain ⟨f, hc, hf⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf⟩

instance {α : Type} [LeanRepr α] [LeanRepr.Local α] : LeanRepr.Local (List α) where
  frame {H H' x w} hag h := by
    induction x generalizing w with
    | nil => exact h
    | cons x xs ih =>
      obtain ⟨f, t, hc, hf, ht⟩ := h
      obtain ⟨hc', hsub⟩ := hc.local hag
      exact ⟨f, t, hc', LeanRepr.Local.frame (fun a ha => hag a (hsub f (by simp) a ha)) hf,
        ih (fun a ha => hag a (hsub t (by simp) a ha)) ht⟩

instance {α : Type} [LeanRepr α] [LeanRepr.Local α] : LeanRepr.Local (Array α) where
  frame {H H' x w} hag h := by
    obtain ⟨hw, hd, cap, ws, ho, ht, hlen, hel⟩ := h
    obtain ⟨hd', ho', ht', -⟩ := (hag _ (.root hw)).some ho
    refine ⟨hw, hd', cap, ws, ho', ht'.trans ht, hlen, fun i hi hx => ?_⟩
    refine LeanRepr.Local.frame (fun a ha => hag a ?_) (hel i hi hx)
    refine Footprint.field hw ho (by simp [ObjBody.fields]) (fun b hb hfb hns => ?_) ha
    subst hb; exact array_refs_of_field (List.getElem_mem hi) hns

/-! ## `exclusive_frame` -/

/-- An object nothing refers to is outside the footprint of every other
word. -/
theorem NoRefsTo.not_footprint {H : LeanHeap} {p w : Nat} (hno : NoRefsTo H p) (hw : w ≠ p) :
    ¬ Footprint H w p := by
  intro h
  cases h with
  | root h => exact hw h.1.symm
  | edge _ hb hr => exact hno _ _ hb hr

/-- `exclusive_frame` (PLAN.md, *Proof tools*): a write that changes only
the object at `p` (its count, payload or body) preserves every
representation fact at another word `w`, given `uniq p` and the right to
mutate `p`: the call holds `p` as an owned argument, among the caller's
references `ext` (`RCSound`). Then `p` has no other reference, so no
other fact can read it. -/
theorem exclusive_frame {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {ext : Nat → Nat} {own : List Own} {args : List AbiVal} {p w : Nat} {x : α}
    (hS : RCSound H ext) (hu : Uniq H p) (hown : RightToMutate own args p)
    (hext : ∀ q, ownedRefs own args q ≤ ext q) (hw : w ≠ p)
    (hH' : ∀ a, a ≠ p → SameShape H H' a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w := by
  have hr : Ref ext p := Nat.le_trans hown (hext p)
  have hno := (hu.sole hS hr).2
  exact LeanRepr.Local.frame (fun a ha => hH' a fun e => (hno.not_footprint hw) (e ▸ ha)) hx

/-! ## Borrowed arguments of an exclusive call -/

/-- `BorrowKept` from references: when every borrowed object's references
in the heap (`edgesFrom`, over a support `S`) and held outside it
(`ext`, as in `RCSound`) exceed those the call consumes, every borrowed
object's count does. The heap edges are a derived borrow's reference. -/
theorem BorrowKept.of_edges {H : LeanHeap} {ext : Nat → Nat} {own : List Own}
    {args : List AbiVal} {S : List Nat} (hS : RCSound H ext) (hsup : Support H S)
    (h : ∀ a, BorrowedArg own args a → ownedRefs own args a + 1 ≤ edgesFrom H S a + ext a) :
    BorrowKept H own args := by
  intro a hb o n ha hk
  obtain ⟨S', hS', hbd⟩ := hS
  have := hbd a o n ha hk
  have := h a hb
  rw [edgesFrom_support hsup hS' a] at this
  omega

/-- `BorrowKept` from counted references held outside the heap alone
(`ext`): the case of a variable that stays live or a frame further up,
not of a derived borrow, whose reference is a heap edge
(`BorrowKept.of_edges`). -/
theorem BorrowKept.of_refs {H : LeanHeap} {ext : Nat → Nat} {own : List Own}
    {args : List AbiVal} (hS : RCSound H ext)
    (h : ∀ a, BorrowedArg own args a → ownedRefs own args a + 1 ≤ ext a) :
    BorrowKept H own args := by
  obtain ⟨S, hsup, -⟩ := id hS
  exact BorrowKept.of_edges hS hsup fun a hb => Nat.le_trans (h a hb) (Nat.le_add_left _ _)

/-- An exclusive object the call has the right to mutate is not also
passed borrowed: a borrowed argument is counted by a reference the call
does not consume (`BorrowKept`), and a count of 1 leaves none besides
the owned one. `Uniq` is about the entry heap `BorrowKept` is about. -/
theorem Uniq.not_borrowed {H : LeanHeap} {own : List Own} {args : List AbiVal} {p : Nat}
    (hu : Uniq H p) (hk : BorrowKept H own args) (hown : RightToMutate own args p) :
    ¬ BorrowedArg own args p := by
  intro hb
  obtain ⟨o, ho, h1⟩ := hu
  have := hk p hb o 1 ho (by rw [h1]; rfl)
  unfold RightToMutate at hown
  omega

/-- Every borrowed argument of a call with the right to mutate an
exclusive `p` is another word than `p`. -/
theorem BorrowedArg.ne_of_uniq {H : LeanHeap} {own : List Own} {args : List AbiVal} {p w : Nat}
    (hb : BorrowedArg own args w) (hu : Uniq H p) (hk : BorrowKept H own args)
    (hown : RightToMutate own args p) : w ≠ p :=
  fun e => hu.not_borrowed hk hown (e ▸ hb)

/-- `exclusive_frame` for a borrowed argument: under `BorrowKept`, a
write that changes only the exclusive object at `p` preserves every
representation fact at a word passed borrowed to the call. -/
theorem exclusive_frame_borrowed {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {ext : Nat → Nat} {own : List Own} {args : List AbiVal} {p w : Nat} {x : α}
    (hS : RCSound H ext) (hu : Uniq H p) (hown : RightToMutate own args p)
    (hext : ∀ q, ownedRefs own args q ≤ ext q) (hk : BorrowKept H own args)
    (hb : BorrowedArg own args w)
    (hH' : ∀ a, a ≠ p → SameShape H H' a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  exclusive_frame hS hu hown hext (hb.ne_of_uniq hu hk hown) hH' hx

/-- Representation facts survive any step that keeps the shape of their
footprint, a count update or a drop that frees nothing in it. -/
theorem LeanRepr.Local.of_sameShape {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {x : α} {w : Nat} (hH' : ∀ a, Footprint H w a → SameShape H H' a)
    (hx : LeanRepr.boxed H x w) : LeanRepr.boxed H' x w :=
  LeanRepr.Local.frame hH' hx

/-! ## `reuses` -/

/-- `reuses` (PLAN.md, *The statement*, now kim-em/lean-c-ffi-proofs's):
for each listed argument whose object is exclusive at entry (`Uniq`), the
call returns that object, in place, and the call's allocator events (`allocs`, the blocks its trace
shows handed out; an allocate-and-free pair counts) are none. `allocs`
must come from an allocation-complete trace of the execution (PLAN.md,
*Proof tools*): the runtime contracts here carry no trace yet, so a
theorem that chooses `allocs` itself proves pointer reuse only. -/
def Reuses (reuses : List Nat) (args : List AbiVal) (H : LeanHeap) (r : Option AbiVal)
    (allocs : List (Nat × Nat)) : Prop :=
  ∀ i ∈ reuses, ∀ p, args[i]? = some (.obj p) → Uniq H p → r = some (.obj p) ∧ allocs = []

/-- Counting over a sublist counts at most as much. -/
theorem edgesFrom_le_of_sub {H : LeanHeap} {L S : List Nat} (hL : L.Nodup) (hS : S.Nodup)
    (hsub : ∀ x ∈ L, x ∈ S) (a : Nat) : edgesFrom H L a ≤ edgesFrom H S a := by
  have hperm : (L ++ S.filter fun x => !decide (x ∈ L)).Perm S := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hL, hS.filter _,
      fun x hx y hy hxy => ?_⟩) hS).mpr fun x => ?_
    · subst hxy; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (h | h)
        · exact hsub x h
        · exact h.1
      · intro h; by_cases hx : x ∈ L
        · exact .inl hx
        · exact .inr ⟨h, hx⟩
  rw [← edgesFrom_perm hperm, edgesFrom_append]; omega

/-- A drop keeps every object that the caller still holds a reference to
besides the dropped one: such an object is not freed. -/
theorem Deletion.keeps_held {H H' : LeanHeap} {ext : Nat → Nat} {a q : Nat} {F : List Nat}
    (hS : RCSoundMT H ext) (hD : Deletion H a F H') (hq : single a q < ext q) : q ∉ F := by
  intro hm
  obtain ⟨o, n, ho, hn, hle⟩ := hD.count_le hm
  obtain ⟨S, hSup, hb⟩ := hS
  have := hb q o n ho hn
  have hF := edgesFrom_le_of_sub (H := H) hD.nodup hSup.1 (fun x hx => hSup.2 x (by
    obtain ⟨o, h'⟩ := hD.mem_live hx; simp [h'])) q
  omega

/-! ## Leaves -/

/-- From an object without references, only itself is reachable. -/
theorem Reachable.eq_of_leaf {H : LeanHeap} {a c : Nat} {o : Obj} (ha : H a = some o)
    (hl : o.2.refs = []) (h : Reachable H (· = a) c) : c = a := by
  induction h with
  | root h => exact h
  | edge _ hb hm ih => subst ih; rw [ha] at hb; cases hb; simp [hl] at hm

/-- Dropping a reference to an object without references can free only
that object. -/
theorem DeletionClosure.eq_of_leaf {H : LeanHeap} {a c : Nat} {o : Obj} (ha : H a = some o)
    (hl : o.2.refs = []) (h : DeletionClosure H (single a) c) : c = a := by
  induction h with
  | root h => simp only [single] at h; split at h <;> simp_all
  | child _ hb hm ih => subst ih; rw [ha] at hb; cases hb; simp [hl] at hm

/-- The footprint of a word whose object has no references is that
object. -/
theorem Footprint.eq_of_leaf {H : LeanHeap} {w c : Nat} {o : Obj} (hw : H w = some o)
    (hl : o.2.refs = []) (h : Footprint H w c) : c = w := by
  induction h with
  | root h => exact h.1
  | edge _ hb hm ih => subst ih; rw [hw] at hb; cases hb; simp [hl] at hm

end LeanObjectModel
