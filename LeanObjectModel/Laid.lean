/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CopyFacts
public import LeanObjectModel.FreeFacts
public import LeanObjectModel.Mark

/-!
# A view laid out in its bytes, closed or not (milestone 5)

`AllocView.WF` asks the heap to be closed (`Encodes`: every reference of
every object to an object). Between the runtime's steps the global heap
need not be: a `stale` slot, whose ownership is elsewhere, may outlive
its target, a slot mid `lean_ctor_release` (dropped, not yet
overwritten) or a deletion's node whose children are freed before it,
and `GlobalInv` admits it (an address without an object is
`Unreferenced`: only `stale` edges point to it). So the bytes of a run
among other threads are described by the rest of `AllocView.WF`:
`AllocView.Laid`, each object encoded at its address
(`LeanHeap.LaidOut`), the objects disjoint, and the pending and
allocator blocks and the reader's support as `AllocView.WF` has them.

- `AllocView.LaidOff A X`: `Laid` asking nothing of the bytes of the
  objects at addresses in `X` (their headers overwritten by another
  agent's bookkeeping, a deletion's worklist link, say, or midway
  through another thread's update of several stores), only that they
  sit at object addresses, apart from the others. `Laid` is the case of
  no exception (`AllocView.laid_iff_laidOff`), and every step lemma
  holds for `LaidOff` with any `X`, with no premise about `X`, the
  markings' included (`LaidOff.markMt`, `LaidOff.markPersistent`, given
  only their domain's layout). The exceptions may be restricted to the
  objects present (`LaidOff.present`, `LaidOff.mono_on`) and two
  layouts combined (`LaidOff.inter`), so that a step's fresh objects
  are encoded whatever the exceptions after it.
- `AllocView.wf_iff_laid`: `WF` is `Laid` with a closed heap, and
  `LeanHeap.LaidOut.encodes` gives `Encodes` of a closed sub-heap.
- Every runtime contract the global steps use keeps `Laid` with no
  premise about references (the sequential proofs, `AllocView.WF.*`,
  ask `RCSoundMT` only to keep the heap closed): a count update
  (`Laid.rcUpdate`, so `lean_inc_ref_n` and the live decrement), a
  deletion (`Laid.deletion`) and every drop (`Laid.dropBy`), the frees
  (`Laid.freeObject`, `Laid.miFree`), a fresh object (`Laid.addObj`), the
  increments of a copy's elements (`Laid.incEach`), the three copies and
  the three `ensure_exclusive` functions.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- Every object of `H` is encoded at its address in `rd`, and distinct
objects do not overlap: `Encodes` without its closure clause. -/
def LeanHeap.LaidOut (A : AddrProfile) (H : LeanHeap) (rd : ByteReader) : Prop :=
  (∀ a o, H a = some o → ObjAt A rd a o) ∧ H.Disjoint

/-- `AllocView.WF` without the heap's closure: the objects laid out in
`rd` (`LeanHeap.LaidOut`), and the pending blocks, the allocator blocks
and the reader's support as `AllocView.WF` states them. -/
def AllocView.Laid (A : AddrProfile) (V : AllocView) (rd : ByteReader) : Prop :=
  V.heap.LaidOut A rd ∧ V.pending.Nodup ∧
  (∀ b ∈ V.pending, 0 < b.2 ∧ ObjAddrOK A b.1 b.2 ∧
    (∀ a o, V.heap a = some o → b.1 + b.2 ≤ a ∨ a + o.extent ≤ b.1) ∧
    ∀ c ∈ V.pending, c ≠ b → b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1) ∧
  (V.blocks.map (·.1)).Nodup ∧ (∀ b ∈ V.blocks, V.BlockOK A b) ∧ rd.Within A

section Basic

variable {H : LeanHeap} {V V' : AllocView} {rd rd' : ByteReader}

theorem LeanHeap.LaidOut.objAt (h : H.LaidOut A rd) {a : Nat} {o : Obj} (ha : H a = some o) :
    ObjAt A rd a o := h.1 a o ha

theorem Encodes.laidOut (h : Encodes A H rd) : H.LaidOut A rd := ⟨h.1, h.2.2⟩

/-- A laid-out closed heap is encoded. -/
theorem LeanHeap.LaidOut.encodes (h : H.LaidOut A rd) (hc : H.Closed) : Encodes A H rd :=
  ⟨h.1, hc, h.2⟩

/-- Objects outside the written bytes are still laid out. -/
theorem LeanHeap.LaidOut.frame (hag : ∀ a o, H a = some o → Agree rd rd' a o.extent)
    (h : H.LaidOut A rd) : H.LaidOut A rd' :=
  ⟨fun a o ha => (h.objAt ha).frame (hag a o ha), h.2⟩

/-- A write to a block apart from every object keeps the layout. -/
theorem LeanHeap.LaidOut.writesOnly {p n : Nat} (hw : WritesOnly rd rd' p n)
    (hdis : ∀ a o, H a = some o → p + n ≤ a ∨ a + o.extent ≤ p) (h : H.LaidOut A rd) :
    H.LaidOut A rd' :=
  h.frame fun a o ha x hx1 hx2 => hw x (by rcases hdis a o ha with h' | h' <;> omega)

theorem AllocView.WF.laid (h : V.WF A rd) : V.Laid A rd := ⟨h.1.laidOut, h.2⟩

theorem AllocView.Laid.wf (h : V.Laid A rd) (hc : V.heap.Closed) : V.WF A rd :=
  ⟨h.1.encodes hc, h.2⟩

/-- `AllocView.WF` is `AllocView.Laid` with a closed heap. -/
theorem AllocView.wf_iff_laid : V.WF A rd ↔ V.Laid A rd ∧ V.heap.Closed :=
  ⟨fun h => ⟨h.laid, h.1.2.1⟩, fun h => h.1.wf h.2⟩

theorem AllocView.Laid.within (h : V.Laid A rd) : rd.Within A := h.2.2.2.2.2

end Basic

/-! ## A layout with exceptions

`LeanHeap.LaidOff A X` is `LeanHeap.LaidOut` that asks nothing of the
bytes of the objects at addresses in `X`: those are only at object
addresses with room for a header, apart from the others. It is for
objects whose bytes are no longer their encoding while they stay in the
heap: another agent's bookkeeping has overwritten their headers (a
deletion's worklist link, written over `m_rc` and `m_cs_sz`, say), or
another thread is midway through updating them by several stores.
`LeanHeap.LaidOut` and `AllocView.Laid` are the case of no exception
(`AllocView.Laid.laidOff`, `AllocView.LaidOff.laid`), and every lemma
below holds for any `X`, with no premise that the step leaves `X`
alone: an object in `X` keeps only its address and extent, which every
step that keeps the object keeps. -/

section Off

variable {X Y : Nat → Prop} {H : LeanHeap} {V : AllocView} {rd rd' : ByteReader}

/-- Every object of `H` off `X` is encoded at its address in `rd`; every
object is at an object address with room for a header; distinct objects
do not overlap. -/
def LeanHeap.LaidOff (A : AddrProfile) (X : Nat → Prop) (H : LeanHeap) (rd : ByteReader) : Prop :=
  (∀ a o, H a = some o → ¬ X a → ObjAt A rd a o) ∧
  (∀ a o, H a = some o → ObjAddrOK A a o.extent ∧ 8 ≤ o.extent) ∧ H.Disjoint

/-- `AllocView.Laid` with the exceptions `X` (`LeanHeap.LaidOff`). -/
def AllocView.LaidOff (A : AddrProfile) (X : Nat → Prop) (V : AllocView) (rd : ByteReader) :
    Prop :=
  V.heap.LaidOff A X rd ∧ V.pending.Nodup ∧
  (∀ b ∈ V.pending, 0 < b.2 ∧ ObjAddrOK A b.1 b.2 ∧
    (∀ a o, V.heap a = some o → b.1 + b.2 ≤ a ∨ a + o.extent ≤ b.1) ∧
    ∀ c ∈ V.pending, c ≠ b → b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1) ∧
  (V.blocks.map (·.1)).Nodup ∧ (∀ b ∈ V.blocks, V.BlockOK A b) ∧ rd.Within A

theorem LeanHeap.LaidOff.objAt (h : H.LaidOff A X rd) {a : Nat} {o : Obj} (ha : H a = some o)
    (hX : ¬ X a) : ObjAt A rd a o := h.1 a o ha hX

theorem LeanHeap.LaidOff.ok (h : H.LaidOff A X rd) {a : Nat} {o : Obj} (ha : H a = some o) :
    ObjAddrOK A a o.extent ∧ 8 ≤ o.extent := h.2.1 a o ha

theorem LeanHeap.LaidOut.laidOff (h : H.LaidOut A rd) : H.LaidOff A X rd :=
  ⟨fun _ _ ha _ => h.objAt ha, fun _ _ ha => ⟨(h.objAt ha).1, Obj.extent_ge (h.objAt ha).2.1⟩, h.2⟩

theorem LeanHeap.LaidOff.laidOut (h : H.LaidOff A (fun _ => False) rd) : H.LaidOut A rd :=
  ⟨fun a o ha => h.1 a o ha id, h.2.2⟩

/-- More exceptions, a weaker layout. -/
theorem LeanHeap.LaidOff.mono (hXY : ∀ a, X a → Y a) (h : H.LaidOff A X rd) : H.LaidOff A Y rd :=
  ⟨fun a o ha hY => h.1 a o ha fun hX => hY (hXY a hX), h.2⟩

/-- Objects outside the written bytes are still laid out. -/
theorem LeanHeap.LaidOff.frame (hag : ∀ a o, H a = some o → ¬ X a → Agree rd rd' a o.extent)
    (h : H.LaidOff A X rd) : H.LaidOff A X rd' :=
  ⟨fun a o ha hX => (h.objAt ha hX).frame (hag a o ha hX), h.2⟩

/-- A write to a block apart from every object keeps the layout. -/
theorem LeanHeap.LaidOff.writesOnly {p n : Nat} (hw : WritesOnly rd rd' p n)
    (hdis : ∀ a o, H a = some o → p + n ≤ a ∨ a + o.extent ≤ p) (h : H.LaidOff A X rd) :
    H.LaidOff A X rd' :=
  h.frame fun a o ha _ x hx1 hx2 => hw x (by rcases hdis a o ha with h' | h' <;> omega)

theorem AllocView.Laid.laidOff (h : V.Laid A rd) : V.LaidOff A X rd := ⟨h.1.laidOff, h.2⟩

theorem AllocView.LaidOff.laid (h : V.LaidOff A (fun _ => False) rd) : V.Laid A rd :=
  ⟨h.1.laidOut, h.2⟩

/-- `AllocView.Laid` is the layout with no exception. -/
theorem AllocView.laid_iff_laidOff : V.Laid A rd ↔ V.LaidOff A (fun _ => False) rd :=
  ⟨fun h => h.laidOff, fun h => h.laid⟩

theorem AllocView.LaidOff.mono (hXY : ∀ a, X a → Y a) (h : V.LaidOff A X rd) :
    V.LaidOff A Y rd := ⟨h.1.mono hXY, h.2⟩

theorem AllocView.LaidOff.within (h : V.LaidOff A X rd) : rd.Within A := h.2.2.2.2.2

/-- Exceptions matter only where the heap holds an object: fewer at
those addresses, a stronger layout, when the objects concerned are
encoded. -/
theorem AllocView.LaidOff.mono_on (hXY : ∀ a, (V.heap a).isSome → X a → Y a)
    (h : V.LaidOff A X rd) : V.LaidOff A Y rd :=
  ⟨⟨fun a o ha hY => h.1.1 a o ha fun hX => hY (hXY a (by simp [ha]) hX), h.1.2⟩, h.2⟩

/-- Two layouts of the same bytes, with the exceptions `X` and `Y`, are
one with the exceptions both make. -/
theorem AllocView.LaidOff.inter (hX : V.LaidOff A X rd) (hY : V.LaidOff A Y rd) :
    V.LaidOff A (fun a => X a ∧ Y a) rd :=
  ⟨⟨fun a o ha h => (Classical.em (X a)).elim (fun hx => hY.1.1 a o ha fun hy => h ⟨hx, hy⟩)
      (hX.1.1 a o ha), hX.1.2⟩, hX.2⟩

/-- An exception at an address without an object asks nothing: the
exceptions may be cut down to the objects of the view, so that whatever
a step adds at a free address is encoded. -/
theorem AllocView.LaidOff.present (h : V.LaidOff A X rd) :
    V.LaidOff A (fun a => X a ∧ (V.heap a).isSome) rd :=
  h.mono_on fun _ ha hX => ⟨hX, ha⟩

end Off

/-! ## Count updates and frees -/

section Steps

variable {X : Nat → Prop} {V V' : AllocView} {rd rd' : ByteReader}

/-- A count update to a 32-bit count keeps the layout (as
`AllocView.WF.rcUpdate`); the count's range is asked only of an object
off `X`, whose header is encoded. -/
theorem AllocView.LaidOff.rcUpdate {f : Int → Int} {a : Nat} (hV : V.LaidOff A X rd)
    (h : RcUpdate f a V rd V' rd')
    (hf : ¬ X a → ∀ rc, Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax →
      Layout.intMin ≤ f rc ∧ f rc ≤ Layout.intMax) : V'.LaidOff A X rd' := by
  obtain ⟨⟨hd, b⟩, ha, rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨hoka, h8a⟩ := hE.ok ha
  have hapart : ∀ c oc, V.heap c = some oc → c ≠ a → Agree rd rd' c oc.extent :=
    fun c oc hc hne x h1 h2 => hw x (by
      rcases hE.2.2 a c _ _ ha hc (Ne.symm hne) with h | h <;> omega)
  refine ⟨⟨fun c o h hX => ?_, fun c o h => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd, ?_,
    hbnd, fun b hb => (hblive b hb).of_sub (fun o h => ?_) (fun c o' h => ?_) (fun _ h => h),
    hW.of_agree hw (by have := hoka.2.2; omega)⟩
  · obtain ⟨o₀, h₀, -, -, hne₀⟩ := setRc_some h
    by_cases hca : c = a
    · subst hca
      have hoa := hE.objAt ha hX
      have hr : Layout.intMin ≤ f hd.rc ∧ f hd.rc ≤ Layout.intMax := by
        have := hoa.2.1; simp only [Obj.WF] at this; exact hf hX _ ⟨this.1, this.2.1⟩
      rw [ha] at h₀; cases h₀
      simp only [LeanHeap.setRc, ha, Option.map_some, ite_true, Option.some.injEq] at h
      subst h
      exact hoa.withRc hr hrc fun x h1 _ => hw x (.inr (by omega))
    · rw [hne₀ hca]
      exact (hE.objAt h₀ hX).frame (hapart c o₀ h₀ hca)
  · obtain ⟨o₀, h₀, -, hec, -⟩ := setRc_some h
    rw [hec]; exact hE.ok h₀
  · obtain ⟨oc₀, hc₀, -, hec, -⟩ := setRc_some hc
    obtain ⟨od₀, hd₀, -, hed, -⟩ := setRc_some hd'
    rw [hec, hed]
    exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · intro p hp
    obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, -, hec, -⟩ := setRc_some hc
    rw [hec]; exact hpH c oc₀ hc₀
  · simp only [LeanHeap.setRc]
    split
    · next e => rw [← e, h]; exact ⟨_, rfl, Obj.extent_setRc _ _ _⟩
    · exact ⟨o, h, rfl⟩
  · obtain ⟨o₀, h₀, -, he, -⟩ := setRc_some h
    exact ⟨o₀, h₀, he⟩

/-- `lean_inc_ref_n` keeps the layout. -/
theorem AllocView.LaidOff.incRefN {a n : Nat} (hV : V.LaidOff A X rd)
    (h : IncRefN a n V rd (.ok (V', rd'))) : V'.LaidOff A X rd' :=
  hV.rcUpdate (f := fun rc => LeanObjectModel.incRefN rc n) h fun _ _ hr => incRefN_range n hr

/-- A `lean_dec_ref` that does not free keeps the layout. -/
theorem AllocView.LaidOff.decRefLive {a : Nat} (hV : V.LaidOff A X rd)
    (h : DecRefLive a V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, rc', ha, hd, hu⟩ := h
  refine hV.rcUpdate hu fun hX _ _ => ?_
  have hr := (hV.1.objAt ha hX).2.1
  simp only [Obj.WF] at hr
  exact decRef_range ⟨hr.1, hr.2.1⟩ hd

/-- A deletion keeps the layout, whatever refers to what it frees (as
`AllocView.WF.deletion`, which needs `RCSoundMT` only for the heap's
closure). -/
theorem AllocView.LaidOff.deletion {a : Nat} {F : List Nat} {H' : LeanHeap}
    (hV : V.LaidOff A X rd) (hD : Deletion V.heap a F H')
    (hB : DeletionBytes V.blocks V.heap H' F rd rd') :
    ({ V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ F } : AllocView).LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have surv : ∀ c o', H' c = some o' → ∃ hd b rc', V.heap c = some (hd, b) ∧ c ∉ F ∧
      decN hd.rc (edgesFrom V.heap F c) = some rc' ∧ o' = ({ hd with rc := rc' }, b) := by
    intro c o' h'
    have hc : c ∉ F := fun hc => by rw [hD.freed c hc] at h'; cases h'
    cases h : V.heap c with
    | none => rw [hD.absent c h] at h'; cases h'
    | some o =>
      obtain ⟨hd₀, b₀⟩ := o
      obtain ⟨rc', hd, h''⟩ := hD.survivors c _ h hc
      rw [h'] at h''; cases h''
      exact ⟨hd₀, b₀, rc', rfl, hc, hd, rfl⟩
  have hext' : ∀ c o', H' c = some o' → ∃ o, V.heap c = some o ∧ o'.extent = o.extent ∧
      o'.2 = o.2 := fun c o' h' => by
    obtain ⟨hd, b, rc', h, -, -, rfl⟩ := surv c o' h'
    exact ⟨_, h, Obj.extent_setRc _ _ _, rfl⟩
  have hagree : ∀ c hd b, V.heap c = some (hd, b) → c ∉ F → ∀ x, c ≤ x →
      x < c + Obj.extent (hd, b) →
      (∀ d od od', V.heap d = some od → H' d = some od' → od'.1.rc ≠ od.1.rc → d ≠ c) →
      rd' x = rd x := by
    intro c hd b h hc x h1 h2 hne
    refine hB.1 x (fun d hd' od hod => ?_) (fun d hd' n hn => ?_)
      (fun d od od' hod hod' hrc => ?_)
    · have hdc : d ≠ c := fun e => hc (e ▸ hd')
      rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
    · have hdc : c ≠ d := fun e => hc (e ▸ hd')
      rcases (hblive _ hn).2.1 c _ h hdc with h3 | h3 <;> simp only at h3 <;> omega
    · have hdc := hne d od od' hod hod' hrc
      have := (hE.ok hod).2
      rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h' hX => ?_, fun c o' h' => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, blocks_filter_nodup hbnd _, fun c hc => ?_, hW.of_eq_above fun x hx =>
      hB.1 x (fun d _ od hod => .inr (by have := (hE.ok hod).1.2.2; omega))
        (fun d _ n hn => .inr (by have := (hblive _ hn).2.2.2.2.2; simp only at this; omega))
        (fun d od _ hod _ _ => .inr (by
          have := (hE.ok hod).1.2.2; have := (hE.ok hod).2; omega))⟩
  · obtain ⟨hd, b, rc', h, hc, hdec, rfl⟩ := surv c o' h'
    have hoa := hE.objAt h hX
    have hr := (decN_countStep (Obj.rcRange hoa.2.1) hdec).2
    by_cases hrc : rc' = hd.rc
    · subst hrc
      have e : ({ hd with rc := hd.rc } : ObjHdr) = hd := rfl
      rw [e]
      refine hoa.frame fun x h1 h2 => hagree c hd b h hc x h1 h2 fun d od od' hod hod' hne' e' => ?_
      subst e'; rw [h] at hod; cases hod
      simp only at h'; rw [h'] at hod'; cases hod'; exact hne' rfl
    · refine hoa.withRc hr (hB.2 c (hd, b) _ h h' hrc) fun x h1 h2 =>
        hB.1 x (fun d hd' od hod => ?_) (fun d hd' n hn => ?_) (fun d od od' hod hod' hne' => ?_)
      · have hdc : d ≠ c := fun e => hc (e ▸ hd')
        rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
      · have hdc : c ≠ d := fun e => hc (e ▸ hd')
        rcases (hblive _ hn).2.1 c _ h hdc with h3 | h3 <;> simp only at h3 <;> omega
      · by_cases hdc : d = c
        · subst hdc; omega
        · have := (hE.ok hod).2
          rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
  · obtain ⟨o, h, he, -⟩ := hext' c o' h'
    rw [he]; exact hE.ok h
  · obtain ⟨oc₀, hc₀, hec, -⟩ := hext' c oc hc
    obtain ⟨od₀, hd₀, hed, -⟩ := hext' d od hd'
    rw [hec, hed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, hec, -⟩ := hext' c oc hc
    rw [hec]; exact hpH c oc₀ hc₀
  · simp only [List.mem_filter, decide_eq_true_eq] at hc
    refine (hblive c hc.1).of_sub (fun o ho => ?_) (fun d o' h' => ?_) fun _ h => h
    · obtain ⟨rc', -, h''⟩ := hD.survivors c.1 o ho hc.2
      exact ⟨_, h'', Obj.extent_setRc _ _ _⟩
    · obtain ⟨o, h, he, -⟩ := hext' d o' h'
      exact ⟨o, h, he⟩

/-- Every drop keeps the layout, for a count primitive `f` that keeps a
32-bit count one (`lean_dec_ref`'s `decRef`, `decRef_range`). -/
theorem AllocView.LaidOff.dropBy {f : Int → Option Int} {a : Nat} (hV : V.LaidOff A X rd)
    (hf : ∀ rc rc', RcRange rc → f rc = some rc' → RcRange rc')
    (h : DropBy f a V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, ho, h⟩ := h
  split at h
  · next rc' hd =>
    split at h
    · obtain ⟨rfl, rfl⟩ := h; exact hV
    · exact hV.rcUpdate h fun hX _ _ => hf _ _ (Obj.rcRange (hV.1.objAt ho hX).2.1) hd
  · obtain ⟨F, H', hD, rfl, hB⟩ := h
    exact hV.deletion hD hB

/-- `lean_dec_ref`, with its deletion, keeps the layout. -/
theorem AllocView.LaidOff.drop {a : Nat} (hV : V.LaidOff A X rd)
    (h : DecRef a V rd (.ok (V', rd'))) : V'.LaidOff A X rd' :=
  hV.dropBy (fun _ _ hr hd => decRef_range hr hd) h

/-- `lean_dec_ref_cold` called directly, in its domain (the root
single-threaded at 1 or negative), keeps the layout. -/
theorem AllocView.LaidOff.decRefCold {a : Nat} (hV : V.LaidOff A X rd)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (h : DecRefCold a V rd (.ok (V', rd'))) : V'.LaidOff A X rd' :=
  hV.drop (DecRefCold.toDecRef hroot h)

/-- Freeing the object at `p`, writing only within a range `[p, p + n)`
apart from every other object and every allocator block at another
address, and inside the profile, keeps the layout. (A free of a
recorded block, `LaidOff.freeObj`, or of the object's own extent.) -/
theorem AllocView.LaidOff.freeObjWrites {p n : Nat} (hV : V.LaidOff A X rd)
    (hO : ∀ c oc, V.heap c = some oc → c ≠ p → p + n ≤ c ∨ c + oc.extent ≤ p)
    (hok : p + n ≤ A.top) (hw : WritesOnly rd rd' p n) : (V.freeObj p).LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hsub : ∀ c oc, (V.heap.erase p) c = some oc → c ≠ p ∧ V.heap c = some oc :=
    fun c oc h => by
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact ⟨by assumption, h⟩
  refine ⟨⟨fun c oc h hX => ?_, fun c oc h => hE.ok (hsub c oc h).2,
    fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, blocks_filter_nodup hbnd _, fun c hc => ?_, hW.of_agree hw hok⟩
  · obtain ⟨hcp, h⟩ := hsub c oc h
    refine (hE.objAt h hX).frame fun x h1 h2 => hw x ?_
    rcases hO c oc h hcp with h3 | h3 <;> omega
  · exact hE.2.2 c d oc od (hsub c oc hc).2 (hsub d od hd).2 hne
  · obtain ⟨h0, hok', hqH, hqP⟩ := hb q hq
    exact ⟨h0, hok', fun c oc hc => hqH c oc (hsub c oc hc).2, hqP⟩
  · simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq] at hc
    refine (hblive c hc.1).of_sub (fun o ho => ⟨o, ?_, rfl⟩) (fun d o' h' => ?_) fun _ h => h
    · simpa [AllocView.freeObj, LeanHeap.erase, hc.2] using ho
    · exact ⟨o', (hsub d o' h').2, rfl⟩

/-- Freeing the allocator block `(p, n)` of the object at `p` keeps the
layout (as `AllocView.WF.freeObj`, which needs no reference to `p` only
for the heap's closure). -/
theorem AllocView.LaidOff.freeObj {p n : Nat} (hV : V.LaidOff A X rd) (hn : (p, n) ∈ V.blocks)
    (hw : WritesOnly rd rd' p n) : (V.freeObj p).LaidOff A X rd' :=
  hV.freeObjWrites (fun c oc hc hne => by
      rcases (hV.2.2.2.2.1 _ hn).2.1 c oc hc hne with h | h
      · exact .inl h
      · exact .inr h)
    (by have := (hV.2.2.2.2.1 _ hn).2.2.2.2.2; simpa using this) hw

/-- `lean_free_object` keeps the layout. -/
theorem AllocView.LaidOff.freeObject {p : Nat} (hV : V.LaidOff A X rd)
    (h : FreeObject p V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, n, ho, hn, rfl, hw⟩ := h
  exact hV.freeObj hn hw

/-- Freeing a pending block keeps the layout. -/
theorem AllocView.LaidOff.freePending {p n : Nat} (hV : V.LaidOff A X rd)
    (hp : (p, n) ∈ V.pending) (hw : WritesOnly rd rd' p n) :
    ({ V with pending := V.pending.erase (p, n) } : AllocView).LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly hw hpH, hnd.erase _, fun q hq => ?_, hbnd, fun b hb' =>
    (hbl b hb').of_sub (fun o ho => ⟨o, ho, rfl⟩) (fun c o h => ⟨o, h, rfl⟩)
      (fun _ h => List.mem_of_mem_erase h), hW.of_agree hw hpok.2.2⟩
  obtain ⟨h0, hok, hqH, hqP⟩ := hb q (List.mem_of_mem_erase hq)
  exact ⟨h0, hok, hqH, fun c hc hne => hqP c (List.mem_of_mem_erase hc) hne⟩

/-- A new pending block, apart from everything, keeps the layout. -/
theorem AllocView.LaidOff.addPending {p n : Nat} (hV : V.LaidOff A X rd) (h0 : 0 < n)
    (hok : ObjAddrOK A p n) (hap : V.Apart p n) (hw : WritesOnly rd rd' p n) :
    ({ V with pending := (p, n) :: V.pending } : AllocView).LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨hH, hP, hB⟩ := hap
  refine ⟨hE.writesOnly hw hH, List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun q hq => ?_, hbnd,
    fun b hb' => (hbl b hb').transfer (fun o ho => ⟨o, ho, rfl⟩) (fun c o h _ => .inl ⟨o, h, rfl⟩)
      fun q hq => ?_, hW.of_agree hw hok.2.2⟩
  · have := (hb _ hm).1; rcases hP _ hm with h | h <;> simp at h <;> omega
  · rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨h0, hok, hH, fun c hc hne => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl hne
      · exact hP c hc
    · obtain ⟨h0', hok', hqH, hqP⟩ := hb q hq
      refine ⟨h0', hok', hqH, fun c hc hne => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rcases hP q hq with h | h
        · exact .inr h
        · exact .inl h
      · exact hqP c hc hne
  · rcases List.mem_cons.mp hq with rfl | hq
    · rcases hB b hb' with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · exact .inl hq

/-- Writes inside a pending block keep the layout: the heap's objects
are apart from it. -/
theorem AllocView.LaidOff.writePending {p n q m : Nat} (hV : V.LaidOff A X rd)
    (hp : (p, n) ∈ V.pending) (hq : p ≤ q) (hqm : q + m ≤ p + n) (hw : WritesOnly rd rd' q m) :
    V.LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly hw fun a o ha => ?_, hnd, hb, hbnd, hbl,
    hW.of_agree hw (by have := hpok.2.2; omega)⟩
  rcases hpH a o ha with h | h
  · exact .inl (by simp at h; omega)
  · exact .inr (by simp at h; omega)

/-- Publishing a pending block that holds the object `o`, whatever its
references. -/
theorem AllocView.LaidOff.publish {V : AllocView} {rd : ByteReader} {p : Nat} {o : Obj}
    (hV : V.LaidOff A X rd) (hp : (p, o.extent) ∈ V.pending) (ho : ObjAt A rd p o) :
    (V.publish p o).LaidOff A X rd := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨-, hpok, hpH, hpP⟩ := hb _ hp
  have hpnone : V.heap p = none := by
    cases h : V.heap p with
    | none => rfl
    | some o' =>
      have := hpH p o' h
      have := Obj.extent_ge ho.2.1
      have := (hE.ok h).2
      omega
  refine ⟨⟨fun a o' h hX => ?_, fun a o' h => ?_, fun a b oa ob ha hb' hne => ?_⟩, hnd.erase _,
    fun c hc => ?_, List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨b, hbm, hbp⟩ := List.mem_map.mp hm
      have := (hblive b hbm).live; rw [hbp] at this; simp [LeanHeap.Live, hpnone] at this, hbnd⟩,
      fun b hbm => ?_, hW⟩
  · simp only [AllocView.publish] at h
    split at h
    · cases h; subst a; exact ho
    · exact hE.objAt h hX
  · simp only [AllocView.publish] at h
    split at h
    · cases h; subst a; exact ⟨ho.1, Obj.extent_ge ho.2.1⟩
    · exact hE.ok h
  · simp only [AllocView.publish] at ha hb'
    split at ha <;> split at hb'
    · subst_vars; exact absurd rfl hne
    · cases ha; subst_vars
      rcases hpH b ob hb' with h | h
      · exact .inl h
      · exact .inr h
    · cases hb'; subst_vars
      rcases hpH a oa ha with h | h
      · exact .inr h
      · exact .inl h
    · exact hE.2.2 a b oa ob ha hb' hne
  · have hc' := (hnd.mem_erase_iff).mp hc
    obtain ⟨h0, hok, hcH, hcP⟩ := hb c hc'.2
    refine ⟨h0, hok, fun a o' h => ?_, fun d hd hne => hcP d (List.mem_of_mem_erase hd) hne⟩
    simp only [AllocView.publish] at h
    split at h
    · cases h; subst_vars
      rcases hcP _ hp (Ne.symm hc'.1) with h | h
      · exact .inl h
      · exact .inr h
    · exact hcH a o' h
  · rcases List.mem_cons.mp hbm with rfl | hbm
    · refine ⟨⟨o, by simp [AllocView.publish], Nat.le_refl _⟩, fun c oc h hne => ?_, fun q hq => ?_, hpok⟩
      · simp only [AllocView.publish] at h
        split at h
        · exact absurd (by assumption) hne
        · rcases hpH c oc h with h | h
          · exact .inl h
          · exact .inr h
      · have hq' := (hnd.mem_erase_iff).mp hq
        exact hpP q hq'.2 hq'.1
    · have hbp : b.1 ≠ p := fun e => by
        have := (hblive b hbm).live; rw [e] at this; simp [LeanHeap.Live, hpnone] at this
      refine (hblive b hbm).transfer (fun o' h => ⟨o', by simp [AllocView.publish, hbp, h], rfl⟩)
        (fun c oc' h hne => ?_) fun q hq => .inl (List.mem_of_mem_erase hq)
      simp only [AllocView.publish] at h
      split at h
      · next e =>
        cases h; rw [e]
        rcases (hblive b hbm).2.2.1 _ hp with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · exact .inl ⟨oc', h, rfl⟩

/-- A pending block of an object's extent becomes the object, an
exception to the layout (its bytes not asked), allocator-backed. -/
theorem AllocView.LaidOff.adopt {p : Nat} {o : Obj} (hV : V.LaidOff A X rd)
    (hp : (p, o.extent) ∈ V.pending) (h8 : 8 ≤ o.extent) (hX : X p) :
    (V.publish p o).LaidOff A X rd := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, hpP⟩ := hb _ hp
  have hpnone : V.heap p = none := by
    cases h : V.heap p with
    | none => rfl
    | some o' =>
      have := (hE.ok h).2
      rcases hpH p o' h with h' | h' <;> simp at h' <;> omega
  have hset : ∀ c oc, (V.publish p o).heap c = some oc →
      (c = p ∧ oc = o) ∨ (c ≠ p ∧ V.heap c = some oc) := fun c oc h => by
    simp only [AllocView.publish] at h; split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by assumption, h⟩
  have hpub : (V.publish p o).heap p = some o := by simp [AllocView.publish]
  have hne : ∀ q, q ∈ V.pending.erase (p, o.extent) → q ≠ (p, o.extent) := fun q hq e => by
    subst e; exact (List.Nodup.not_mem_erase hnd) hq
  refine ⟨⟨fun c oc h hc => ?_, fun c oc h => ?_, fun c d oc od hc hd hne' => ?_⟩, hnd.erase _,
    fun q hq => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hbnd⟩, fun c hc => ?_, hW⟩
  · rcases hset c oc h with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact absurd hX hc
    · exact hE.objAt h hc
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨hpok, h8⟩
    · exact hE.ok h
  · rcases hset c oc hc with ⟨e1, e2⟩ | ⟨hcr, hc'⟩ <;>
      rcases hset d od hd with ⟨e3, e4⟩ | ⟨hdr, hd'⟩
    · exact absurd (e1.trans e3.symm) hne'
    · rw [e1, e2]; exact hpH d od hd'
    · rw [e3, e4]; exact (hpH c oc hc').symm
    · exact hE.2.2 c d oc od hc' hd' hne'
  · have hqm := List.mem_of_mem_erase hq
    obtain ⟨h0, hok, hqH, hqP⟩ := hb q hqm
    refine ⟨h0, hok, fun c oc hc => ?_, fun c hc hne' => hqP c (List.mem_of_mem_erase hc) hne'⟩
    rcases hset c oc hc with ⟨rfl, rfl⟩ | ⟨-, hc'⟩
    · rcases hpP q hqm (hne q hq) with h | h
      · exact .inr h
      · exact .inl h
    · exact hqH c oc hc'
  · obtain ⟨b, hbm, hbp⟩ := List.mem_map.mp hm
    have := (hbl b hbm).live; rw [hbp] at this; simp [LeanHeap.Live, hpnone] at this
  · rcases List.mem_cons.mp hc with rfl | hcm
    · refine ⟨⟨o, hpub, Nat.le_refl _⟩, fun c oc h hcr => ?_, fun q hq => hpP q
        (List.mem_of_mem_erase hq) (hne q hq), hpok⟩
      rcases hset c oc h with ⟨e, -⟩ | ⟨-, h⟩
      · exact absurd e hcr
      · exact hpH c oc h
    · have hbr : c.1 ≠ p := fun e => by
        have := (hbl c hcm).live; rw [e] at this; simp [LeanHeap.Live, hpnone] at this
      refine (hbl c hcm).transfer (fun o' ho' => ⟨o', ?_, rfl⟩) (fun d od h _ => ?_)
        fun q hq => .inl (List.mem_of_mem_erase hq)
      · simpa [AllocView.publish, hbr] using ho'
      · rcases hset d od h with ⟨rfl, rfl⟩ | ⟨-, h⟩
        · rcases (hbl c hcm).2.2.1 _ hp with h3 | h3
          · exact .inr (.inl h3)
          · exact .inr (.inr h3)
        · exact .inl ⟨od, h, rfl⟩

/-- `mi_free` and `mi_free_size` keep the layout. -/
theorem AllocView.LaidOff.miFree {p : Nat} (hV : V.LaidOff A X rd)
    (h : MiFree p V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  rcases h with ⟨n, hp, rfl, hw⟩ | h
  · exact hV.freePending hp hw
  · exact hV.freeObject h

/-- A fresh object in a fresh block keeps the layout, whatever it refers
to (as `AllocView.WF.addObj`). -/
theorem AllocView.LaidOff.addObj {E : RuntimeEnv A} {rd₁ : ByteReader} {r : Nat} {o : Obj}
    (hV : V.LaidOff A X rd) (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent)
    (ho : ObjAt A rd₁ r o) : (V.addObj r o).LaidOff A X rd₁ ∧ V.heap r = none := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨-, -, hrok, hH, hP, hPB⟩ := hf
  have h8 := Obj.extent_ge ho.2.1
  have hrnone : V.heap r = none := by
    cases h : V.heap r with
    | none => rfl
    | some o' => have := hH r o' h; have := (hE.ok h).2; omega
  have hset : ∀ c oc, (V.heap.set r o) c = some oc → (c = r ∧ oc = o) ∨ (c ≠ r ∧ V.heap c = some oc) :=
    fun c oc h => by
      simp only [LeanHeap.set] at h; split at h
      · cases h; exact .inl ⟨by assumption, rfl⟩
      · exact .inr ⟨by assumption, h⟩
  refine ⟨⟨⟨fun c oc h hX => ?_, fun c oc h => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hbnd⟩, fun c hc => ?_,
    hW.of_agree hw hrok.2.2⟩, hrnone⟩
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨hcr, h⟩
    · exact ho
    · refine (hE.objAt h hX).frame fun x h1 h2 => hw x ?_
      rcases hH c oc h with h3 | h3 <;> omega
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨ho.1, h8⟩
    · exact hE.ok h
  · rcases hset c oc hc with ⟨e1, e2⟩ | ⟨hcr, hc'⟩ <;>
      rcases hset d od hd with ⟨e3, e4⟩ | ⟨hdr, hd'⟩
    · exact absurd (e1.trans e3.symm) hne
    · rw [e1, e2]; exact hH d od hd'
    · rw [e3, e4]; exact (hH c oc hc').symm
    · exact hE.2.2 c d oc od hc' hd' hne
  · obtain ⟨h0, hok, hqH, hqP⟩ := hb q hq
    refine ⟨h0, hok, fun c oc hc => ?_, hqP⟩
    rcases hset c oc hc with ⟨rfl, rfl⟩ | ⟨-, hc'⟩
    · rcases hP q hq with h3 | h3
      · exact .inr h3
      · exact .inl h3
    · exact hqH c oc hc'
  · obtain ⟨b, hbm, hbp⟩ := List.mem_map.mp hm
    have := (hblive b hbm).live; rw [hbp] at this; simp [LeanHeap.Live, hrnone] at this
  · rcases List.mem_cons.mp hc with rfl | hcm
    · refine ⟨⟨o, by simp [AllocView.addObj, LeanHeap.set], Nat.le_refl _⟩,
        fun c oc h hcr => ?_, fun q hq => hP q hq, hrok⟩
      rcases hset c oc h with ⟨e, -⟩ | ⟨-, h⟩
      · exact absurd e hcr
      · exact hH c oc h
    · have hbr : c.1 ≠ r := fun e => by
        have := (hblive c hcm).live; rw [e] at this; simp [LeanHeap.Live, hrnone] at this
      refine (hblive c hcm).transfer (fun o' ho' => ⟨o', ?_, rfl⟩) (fun d od h _ => ?_)
        fun q hq => .inl hq
      · simpa [AllocView.addObj, LeanHeap.set, hbr] using ho'
      · rcases hset d od h with ⟨rfl, rfl⟩ | ⟨-, h⟩
        · rcases hPB c hcm with h3 | h3
          · exact .inr (.inr h3)
          · exact .inr (.inl h3)
        · exact .inl ⟨od, h, rfl⟩

/-- `lean_inc` of each of a list of references keeps the layout. -/
theorem AllocView.LaidOff.incEach {ws : List Nat} (hV : V.LaidOff A X rd)
    (h : IncEach ws V rd V' rd') : V'.LaidOff A X rd' := by
  obtain ⟨rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hother : ∀ c hd b d od x, V.heap c = some (hd, b) → V.heap d = some od → d ≠ c →
      c ≤ x → x < c + Obj.extent (hd, b) → x < d ∨ d + 4 ≤ x := by
    intro c hd b d od x h0 hod hdc h1 h2
    have := (hE.ok hod).2
    rcases hE.2.2 c d _ od h0 hod (Ne.symm hdc) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h hX => ?_, fun c o' h => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd, fun b hbm => (hblive b hbm).of_sub (fun o h => ?_) (fun c o' h => ?_)
      (fun _ h => h), hW.of_eq_above fun x hx => hw x fun c o hc _ => .inr (by
        have := (hE.ok hc).1.2.2; have := (hE.ok hc).2; omega)⟩
  · obtain ⟨hd, b, h0, rfl⟩ := incHeap_some h
    have hoa := hE.objAt h0 hX
    by_cases hch : incIter hd.rc (ws.count c) = hd.rc
    · rw [hch]
      have e : ({ hd with rc := hd.rc } : ObjHdr) = hd := rfl
      rw [e]
      refine hoa.frame fun x h1 h2 => hw x fun d od hod hne => ?_
      by_cases hdc : d = c
      · subst hdc; rw [h0] at hod; cases hod; exact absurd hch hne
      · exact hother c hd b d od x h0 hod hdc h1 h2
    · refine hoa.withRc (incIter_countStep (Obj.rcRange hoa.2.1) _).2 (hrc c _ h0 hch)
        fun x h1 h2 => hw x fun d od hod hne => ?_
      by_cases hdc : d = c
      · subst hdc; omega
      · exact hother c hd b d od x h0 hod hdc (by omega) h2
  · obtain ⟨hd, b, h₀, rfl⟩ := incHeap_some h
    rw [Obj.extent_setRc]; exact hE.ok h₀
  · obtain ⟨hdc, bc, hc₀, rfl⟩ := incHeap_some hc
    obtain ⟨hdd, bd, hd₀, rfl⟩ := incHeap_some hd'
    simpa only [Obj.extent_setRc] using hE.2.2 c d _ _ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨hd, b, h₀, rfl⟩ := incHeap_some hc
    rw [Obj.extent_setRc]; exact hpH c _ h₀
  · exact ⟨({ o.1 with rc := incIter o.1.rc (ws.count b.1) }, o.2), by simp [h],
      Obj.extent_setRc _ _ _⟩
  · obtain ⟨hd, b, h₀, rfl⟩ := incHeap_some h
    exact ⟨_, h₀, Obj.extent_setRc _ _ _⟩

/-! ## Copies and `ensure_exclusive` -/

/-- `lean_copy_sarray_nonlinear` keeps the layout. -/
theorem AllocView.LaidOff.copySarray {E : RuntimeEnv A} {a cap r : Nat} (hV : V.LaidOff A X rd)
    (h : CopySarray E a cap V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨hdr, cap0, data, -, hf, rd₁, hw, ho, hd⟩ := h
  exact (hV.addObj hf hw ho).1.drop hd

/-- `lean_copy_string_nonlinear` keeps the layout. -/
theorem AllocView.LaidOff.copyString {E : RuntimeEnv A} {s cap r : Nat} (hV : V.LaidOff A X rd)
    (h : CopyString E s cap V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨hdr, cap0, len, data, -, hf, rd₁, hw, ho, hd⟩ := h
  exact (hV.addObj hf hw ho).1.drop hd

/-- `lean_copy_expand_array_nonlinear` keeps the layout, on both of its
paths: the exclusive source's block freed (`lean_dealloc`, writing only
its extent), or each element incremented and the source dropped. -/
theorem AllocView.LaidOff.copyExpandArray {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    (hV : V.LaidOff A X rd) (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    V'.LaidOff A X rd' := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, hw, ho, hrest⟩ := h
  obtain ⟨hV₁, hrnone⟩ := hV.addObj hf hw ho
  split at hrest
  · obtain ⟨rfl, hw'⟩ := hrest
    have har : a ≠ r := fun e => by subst e; rw [ha] at hrnone; cases hrnone
    have ha₁ : (V.addObj r (copyArrayObj hdr (expandCap cap expand) elems)).heap a =
        some (hdr, .array cap elems) := by simp [AllocView.addObj, LeanHeap.set, har, ha]
    refine hV₁.freeObjWrites (fun c oc hc hne => ?_)
      (by have := (hV₁.1.ok ha₁).1.2.2; omega) hw'
    rcases hV₁.1.2.2 a c _ oc ha₁ hc (Ne.symm hne) with h3 | h3
    · exact .inl h3
    · exact .inr h3
  · obtain ⟨V₂, rd₂, hinc, hd⟩ := hrest
    exact (hV₁.incEach hinc).drop hd

/-- `lean_sarray_ensure_exclusive` keeps the layout. -/
theorem AllocView.LaidOff.sarrayEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.LaidOff A X rd)
    (h : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, -, h⟩ := h
  split at h
  · cases h; exact hV
  · exact hV.copySarray h

/-- `lean_string_ensure_exclusive` keeps the layout. -/
theorem AllocView.LaidOff.stringEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.LaidOff A X rd)
    (h : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, -, h⟩ := h
  split at h
  · cases h; exact hV
  · exact hV.copyString h

/-- `lean_ensure_exclusive_array` keeps the layout. -/
theorem AllocView.LaidOff.arrayEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.LaidOff A X rd)
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨o, -, h⟩ := h
  split at h
  · cases h; exact hV
  · exact hV.copyExpandArray h

/-! ## Markings -/

/-- Rewriting the counts of objects of the heap keeps the layout, when
each new count of an object off `X` is a 32-bit one (as
`AllocView.WF.markWrites`). -/
theorem AllocView.LaidOff.markWrites {M : List Nat} {f : Int → Int} (hV : V.LaidOff A X rd)
    (hM : ∀ c ∈ M, V.heap.Live c)
    (hf : ∀ c ∈ M, ∀ o, V.heap c = some o → ¬ X c → RcRange (f o.1.rc))
    (h : MarkWrites M f V rd V' rd') : V'.LaidOff A X rd' := by
  obtain ⟨rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hlive : ∀ c ∈ M, ∃ oc, V.heap c = some oc := fun c hc => by
    have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
  have hother : ∀ a o x, V.heap a = some o → a + 4 ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha h1 h2 c hc
    by_cases hca : c = a
    · subst hca; omega
    · obtain ⟨oc, hoc⟩ := hlive c hc
      have := (hE.ok hoc).2
      rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  have hunm : ∀ a o x, V.heap a = some o → a ∉ M → a ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha haM h1 h2 c hc
    have hca : c ≠ a := fun e => haM (e ▸ hc)
    obtain ⟨oc, hoc⟩ := hlive c hc
    have := (hE.ok hoc).2
    rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h hX => ?_, fun c o' h => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd, fun b hbm => (hblive b hbm).of_sub (fun o h => ?_) (fun c o' h => ?_)
      (fun _ h => h), hW.of_eq_above fun x hx => hw x fun c hc => .inr (by
        obtain ⟨oc, hoc⟩ := hlive c hc
        have := (hE.ok hoc).1.2.2
        have := (hE.ok hoc).2
        omega)⟩
  · simp only at h
    by_cases hcM : c ∈ M
    · obtain ⟨⟨hd, b⟩, h0, -⟩ := LeanHeap.markRc_some h
      rw [LeanHeap.markRc_of_mem hcM h0] at h; cases h
      exact (hE.objAt h0 hX).withRc (hf c hcM _ h0 hX) (hrc c hcM _ h0)
        fun x h1 h2 => hw x (hother c _ x h0 h1 h2)
    · rw [LeanHeap.markRc_of_not_mem hcM] at h
      exact (hE.objAt h hX).frame fun x h1 h2 => hw x (hunm c o' x h hcM h1 h2)
  · obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent h
    rw [ec]; exact hE.ok hc₀
  · obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    obtain ⟨od₀, hd₀, ed⟩ := LeanHeap.markRc_extent hd'
    rw [ec, ed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    rw [ec]; exact hpH c oc₀ hc₀
  · by_cases hcM : b.1 ∈ M
    · exact ⟨({ o.1 with rc := f o.1.rc }, o.2), LeanHeap.markRc_of_mem hcM h,
        Obj.extent_setRc _ _ _⟩
    · exact ⟨o, by simp only; rw [LeanHeap.markRc_of_not_mem hcM]; exact h, rfl⟩
  · exact LeanHeap.markRc_extent h

/-- `lean_mark_mt` keeps the layout. -/
theorem AllocView.LaidOff.markMt {w : Nat} (hV : V.LaidOff A X rd)
    (h : MarkMt w V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun c _ o ho hX => markMtRc_range (Obj.rcRange (hV.1.objAt ho hX).2.1)) hw

/-- `lean_mark_persistent` keeps the layout. -/
theorem AllocView.LaidOff.markPersistent {w : Nat} (hV : V.LaidOff A X rd)
    (h : MarkPersistent w V rd (.ok (V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun _ _ _ _ _ => by simp [RcRange, Layout.intMin, Layout.intMax]) hw

end Steps

/-! ## The same, with no exception

Each step lemma for `AllocView.Laid`, the layout with no exception
(`AllocView.laid_iff_laidOff`). -/

section NoException

variable {V V' : AllocView} {rd rd' : ByteReader}

/-- A count update to a 32-bit count keeps the layout (as
`AllocView.WF.rcUpdate`). -/
theorem AllocView.Laid.rcUpdate {f : Int → Int} {a : Nat} (hV : V.Laid A rd)
    (h : RcUpdate f a V rd V' rd')
    (hf : ∀ rc, Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax →
      Layout.intMin ≤ f rc ∧ f rc ≤ Layout.intMax) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).rcUpdate h fun _ => hf).laid

/-- `lean_inc_ref_n` keeps the layout. -/
theorem AllocView.Laid.incRefN {a n : Nat} (hV : V.Laid A rd) (h : IncRefN a n V rd (.ok (V', rd'))) :
    V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).incRefN h).laid

/-- A `lean_dec_ref` that does not free keeps the layout. -/
theorem AllocView.Laid.decRefLive {a : Nat} (hV : V.Laid A rd)
    (h : DecRefLive a V rd (.ok (V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).decRefLive h).laid

/-- A deletion keeps the layout, whatever refers to what it frees. -/
theorem AllocView.Laid.deletion {a : Nat} {F : List Nat} {H' : LeanHeap} (hV : V.Laid A rd)
    (hD : Deletion V.heap a F H') (hB : DeletionBytes V.blocks V.heap H' F rd rd') :
    ({ V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ F } : AllocView).Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).deletion hD hB).laid

/-- Every drop keeps the layout, for a count primitive `f` that keeps a
32-bit count one. -/
theorem AllocView.Laid.dropBy {f : Int → Option Int} {a : Nat} (hV : V.Laid A rd)
    (hf : ∀ rc rc', RcRange rc → f rc = some rc' → RcRange rc')
    (h : DropBy f a V rd (.ok (V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).dropBy hf h).laid

/-- `lean_dec_ref`, with its deletion, keeps the layout. -/
theorem AllocView.Laid.drop {a : Nat} (hV : V.Laid A rd) (h : DecRef a V rd (.ok (V', rd'))) :
    V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).drop h).laid

/-- `lean_dec_ref_cold` called directly, in its domain, keeps the layout. -/
theorem AllocView.Laid.decRefCold {a : Nat} (hV : V.Laid A rd)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (h : DecRefCold a V rd (.ok (V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).decRefCold hroot h).laid

/-- Freeing the object at `p`, writing only within a range apart from
every other object and inside the profile, keeps the layout. -/
theorem AllocView.Laid.freeObjWrites {p n : Nat} (hV : V.Laid A rd)
    (hO : ∀ c oc, V.heap c = some oc → c ≠ p → p + n ≤ c ∨ c + oc.extent ≤ p)
    (hok : p + n ≤ A.top) (hw : WritesOnly rd rd' p n) : (V.freeObj p).Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).freeObjWrites hO hok hw).laid

/-- Freeing the allocator block `(p, n)` of the object at `p` keeps the
layout. -/
theorem AllocView.Laid.freeObj {p n : Nat} (hV : V.Laid A rd) (hn : (p, n) ∈ V.blocks)
    (hw : WritesOnly rd rd' p n) : (V.freeObj p).Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).freeObj hn hw).laid

/-- `lean_free_object` keeps the layout. -/
theorem AllocView.Laid.freeObject {p : Nat} (hV : V.Laid A rd)
    (h : FreeObject p V rd (.ok (V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).freeObject h).laid

/-- Freeing a pending block keeps the layout. -/
theorem AllocView.Laid.freePending {p n : Nat} (hV : V.Laid A rd) (hp : (p, n) ∈ V.pending)
    (hw : WritesOnly rd rd' p n) :
    ({ V with pending := V.pending.erase (p, n) } : AllocView).Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).freePending hp hw).laid

/-- `mi_free` and `mi_free_size` keep the layout. -/
theorem AllocView.Laid.miFree {p : Nat} (hV : V.Laid A rd) (h : MiFree p V rd (.ok (V', rd'))) :
    V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).miFree h).laid

/-- A fresh object in a fresh block keeps the layout. -/
theorem AllocView.Laid.addObj {E : RuntimeEnv A} {rd₁ : ByteReader} {r : Nat} {o : Obj}
    (hV : V.Laid A rd) (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent)
    (ho : ObjAt A rd₁ r o) : (V.addObj r o).Laid A rd₁ ∧ V.heap r = none :=
  let h := (hV.laidOff (X := fun _ => False)).addObj hf hw ho
  ⟨h.1.laid, h.2⟩

/-- `lean_inc` of each of a list of references keeps the layout. -/
theorem AllocView.Laid.incEach {ws : List Nat} (hV : V.Laid A rd) (h : IncEach ws V rd V' rd') :
    V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).incEach h).laid

/-- `lean_copy_sarray_nonlinear` keeps the layout. -/
theorem AllocView.Laid.copySarray {E : RuntimeEnv A} {a cap r : Nat} (hV : V.Laid A rd)
    (h : CopySarray E a cap V rd (.ok (r, V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).copySarray h).laid

/-- `lean_copy_string_nonlinear` keeps the layout. -/
theorem AllocView.Laid.copyString {E : RuntimeEnv A} {s cap r : Nat} (hV : V.Laid A rd)
    (h : CopyString E s cap V rd (.ok (r, V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).copyString h).laid

/-- `lean_copy_expand_array_nonlinear` keeps the layout. -/
theorem AllocView.Laid.copyExpandArray {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    (hV : V.Laid A rd) (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).copyExpandArray h).laid

/-- `lean_sarray_ensure_exclusive` keeps the layout. -/
theorem AllocView.Laid.sarrayEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.Laid A rd)
    (h : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).sarrayEnsure h).laid

/-- `lean_string_ensure_exclusive` keeps the layout. -/
theorem AllocView.Laid.stringEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.Laid A rd)
    (h : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).stringEnsure h).laid

/-- `lean_ensure_exclusive_array` keeps the layout. -/
theorem AllocView.Laid.arrayEnsure {E : RuntimeEnv A} {a r : Nat} (hV : V.Laid A rd)
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : V'.Laid A rd' :=
  ((hV.laidOff (X := fun _ => False)).arrayEnsure h).laid

end NoException

end LeanObjectModel
