/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplySBatch

/-!
# `fix_args` as its operations (milestone 5, A3d-3b)

`fix_args`'s batch contract (`FixArgs`: the release on the view with the
fresh closure added) is its operations in the runtime's order with no
inner step, the release running while the closure's block is pending
(`FixArgs.toSteps`, from the release with the block pending,
`ReleaseClosure.toPending`), and back (`FixArgs.ofSteps`, by the
reverse moves `…fromPending`); its operations' post-states compose to
`ApplyEnd` (`ApplyPostWalk.under`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## A pending block's object added back -/

/-- `delLoop_set` the other way: the deletion loop on a heap frees the
same objects with an object `R` added at an address `r` that no freed
object refers to and that the loop does not start at. -/
theorem delLoop_unset {H : LeanHeap} {r : Nat} {R : Obj} (hr : H r = none) :
    ∀ (fuel : Nat) (cnt cnt' : Nat → Int) (o : Nat) (todo F : List Nat),
      (∀ x, x ≠ r → cnt x = cnt' x) → o ≠ r → r ∉ todo →
      (∀ c ∈ F, ∀ oc, H c = some oc → r ∉ oc.2.refs) →
      delLoop H fuel cnt' o todo = some F → delLoop (H.set r R) fuel cnt o todo = some F
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [delLoop] at h
  | fuel + 1, cnt, cnt', o, todo, F, hc, ho, ht, hF, h => by
    have hset : (H.set r R) o = H o := by simp [LeanHeap.set, ho]
    simp only [delLoop, hset] at h ⊢
    cases hob : H o with
    | none => simp [hob] at h
    | some ob =>
      simp only [hob, bind, Option.bind] at h ⊢
      have hoF : o ∈ F := by
        split at h
        · cases h; exact List.mem_cons_self
        · obtain ⟨F', -, rfl⟩ := Option.map_eq_some_iff.mp h; exact List.mem_cons_self
      have hrd : r ∉ delRefs ob.2 := by
        have := hF o hoF ob hob
        unfold delRefs; split <;> simpa using this
      obtain ⟨e2, e1, e3⟩ := decChildren_congr (delRefs ob.2) cnt cnt' todo hrd hc
      have ht' := e3 ht
      generalize decChildren cnt todo (delRefs ob.2) = d at e1 e2 ht' ⊢
      generalize decChildren cnt' todo (delRefs ob.2) = d' at h e1 e2
      obtain ⟨k, l⟩ := d
      obtain ⟨k', l'⟩ := d'
      simp only at e1 e2 ht' h ⊢
      subst e2
      cases l with
      | nil => exact h
      | cons o' rest =>
        simp only at h ⊢
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp h
        have ho' : o' ≠ r := fun e => ht' (e ▸ List.mem_cons_self)
        have hrest : r ∉ rest := fun hm => ht' (List.mem_cons_of_mem _ hm)
        rw [delLoop_unset hr fuel k k' o' rest F' e1 ho' hrest
          (fun c hc => hF c (List.mem_cons_of_mem _ hc)) hF']
        rfl

/-- **`Deletion.of_set` the other way**: a deletion from `a` frees the
same objects with `R` added at an address `r` with no object,
which no object the drop can exhaust refers to, and keeps `R`. -/
theorem Deletion.to_set {H H' : LeanHeap} {a r : Nat} {R : Obj} {F : List Nat}
    (hD : Deletion H a F H') (hr : H r = none) (hra : r ≠ a)
    (hno : ∀ b, DropExhausts H a b → ∀ ob, H b = some ob → ob.2.refs.count r = 0) :
    r ∉ F ∧ Deletion (H.set r R) a F (H'.set r R) := by
  have hFr : ∀ c ∈ F, c ≠ r := fun c hc e => by
    obtain ⟨o, ho⟩ := hD.mem_live hc; rw [e, hr] at ho; cases ho
  have hrF : r ∉ F := fun hm => hFr r hm rfl
  have hsetne : ∀ c, c ≠ r → (H.set r R) c = H c := fun c hc => by simp [LeanHeap.set, hc]
  have hnoF : ∀ c ∈ F, ∀ oc, H c = some oc → r ∉ oc.2.refs := fun c hc oc hoc hm => by
    have := hno c (hD.dropExhausts hc) oc hoc; have := List.count_pos_iff.mpr hm; omega
  refine ⟨hrF, ⟨hD.nodup, hD.head, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨fuel, hl⟩ := hD.lifo
    exact ⟨fuel, delLoop_unset hr fuel _ _ a [] F (fun x hx => by simp [LeanHeap.set, hx])
      (Ne.symm hra) (by simp) hnoF hl⟩
  · intro i hi
    obtain ⟨o, ho, hd⟩ := hD.order i hi
    refine ⟨o, by rw [hsetne _ (hFr _ (List.getElem_mem hi))]; exact ho, ?_⟩
    rwa [edgesFrom_set_off fun c hc => hFr c (List.mem_of_mem_take hc)]
  · intro c hc; simp [LeanHeap.set, hFr c hc, hD.freed c hc]
  · intro c o hc hcF
    by_cases e : c = r
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc
      refine ⟨R.1.rc, ?_, by simp [LeanHeap.set]⟩
      rw [edgesFrom_set_off hFr, edgesFrom_eq_zero fun b hb ob hob => hno b (hD.dropExhausts hb) ob hob]
      rfl
    · obtain ⟨rc', h1, h2⟩ := hD.survivors c o (by rwa [hsetne c e] at hc) hcF
      exact ⟨rc', by rwa [edgesFrom_set_off hFr], by simp [LeanHeap.set, e, h2]⟩
  · intro c hc
    by_cases e : c = r
    · subst e; simp [LeanHeap.set] at hc
    · simp only [LeanHeap.set, e, ite_false] at hc ⊢; exact hD.absent c hc

/-- `FreeObject.toPending` the other way: the free of `f` on the view
with `r`'s block pending is the same free on the view with the object
`R` at `r` instead. -/
theorem FreeObject.fromPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hrf : r ≠ f)
    (h : FreeObject f { U with pending := (r, R.extent) :: U.pending } rd (.ok (V', rd'))) :
    V' = { U.freeObj f with pending := (r, R.extent) :: (U.freeObj f).pending } ∧
      FreeObject f (U.addObj r R) rd (.ok ((U.freeObj f).addObj r R, rd')) := by
  obtain ⟨of, n, hof, hn, rfl, hw⟩ := h
  refine ⟨rfl, of, n, by simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using hof,
    List.mem_cons_of_mem _ hn, ?_, hw⟩
  cases U
  simp only [AllocView.freeObj, AllocView.addObj, AllocView.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext c
    simp only [LeanHeap.erase, LeanHeap.set]
    by_cases hcf : c = f
    · subst hcf; simp [Ne.symm hrf]
    · simp [hcf]
  · simp [hrf]

/-- `IncEach.toPending` the other way: increments of each of `ws`, none
of them `r`, on the view with `r`'s block pending are the same
increments on the view with the object `R` at `r` instead. -/
theorem IncEach.fromPending {U V₂ : AllocView} {rd rd₂ : ByteReader} {r : Nat} {R : Obj}
    {ws : List Nat} (hr : U.heap r = none) (hcnt : ws.count r = 0)
    (h : IncEach ws { U with pending := (r, R.extent) :: U.pending } rd V₂ rd₂) :
    ∃ U₂ : AllocView, V₂ = { U₂ with pending := (r, R.extent) :: U₂.pending } ∧
      U₂.pending = U.pending ∧ U₂.blocks = U.blocks ∧ U₂.heap = U.heap.incEach ws ∧
      IncEach ws (U.addObj r R) rd (U₂.addObj r R) rd₂ := by
  obtain ⟨rfl, hw₂, hrc₂⟩ := h
  refine ⟨{ U with heap := U.heap.incEach ws }, rfl, rfl, rfl, rfl, ?_, fun x hx => hw₂ x
    fun c oc hc hne => hx c oc ?_ hne, fun c oc hc hne => ?_⟩
  · cases U
    simp only [AllocView.addObj, AllocView.mk.injEq, and_true]
    funext c
    by_cases hc' : c = r
    · subst hc'
      simp [LeanHeap.set, hcnt, incIter]
    · simp [LeanHeap.set, hc', LeanHeap.incEach]
  · have e : c ≠ r := fun e => by subst e; rw [hr] at hc; cases hc
    simpa [AllocView.addObj, LeanHeap.set, e] using hc
  · by_cases e : c = r
    · subst e
      simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc; rw [hcnt] at hne; exact absurd rfl hne
    · exact hrc₂ c oc (by simpa [AllocView.addObj, LeanHeap.set, e] using hc) hne

/-- `DecRef.toPending` the other way: the drop of `f` on the view with
`r`'s block pending is the same drop on the view with the object `R` at
`r` instead, when no object the drop can exhaust refers to `r`: the
deletion frees the same objects (`Deletion.to_set`). -/
theorem DecRef.fromPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hr : U.heap r = Option.none) (hrf : r ≠ f)
    (hno : ∀ b, DropExhausts U.heap f b → ∀ ob, U.heap b = some ob → ob.2.refs.count r = 0)
    (h : DecRef f { U with pending := (r, R.extent) :: U.pending } rd (.ok (V', rd'))) :
    ∃ U' : AllocView, V' = { U' with pending := (r, R.extent) :: U'.pending } ∧
      U'.pending = U.pending ∧ U'.heap r = Option.none ∧
      DecRef f (U.addObj r R) rd (.ok (U'.addObj r R, rd')) := by
  obtain ⟨o, ho, hm⟩ := h
  have ho' : (U.addObj r R).heap f = some o := by
    simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using ho
  cases hd : decRef o.1.rc with
  | some rc' =>
    rw [hd] at hm
    simp only at hm
    by_cases he : rc' = o.1.rc
    · rw [iteT he] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨U, rfl, rfl, hr, o, ho', by rw [hd]; simp [he]⟩
    · rw [iteF he] at hm
      obtain ⟨o₁, ho₁, rfl, hw, hb⟩ := hm
      have ho₁' : U.heap f = some o₁ := ho₁
      rw [ho] at ho₁'; cases ho₁'
      refine ⟨{ U with heap := U.heap.setRc f rc' }, rfl, rfl, by simp [LeanHeap.setRc, hrf, hr],
        o, ho', ?_⟩
      rw [hd]; simp only [iteF he]
      refine ⟨o, ho', ?_, hw, hb⟩
      cases U
      simp only [AllocView.addObj, AllocView.mk.injEq, and_true]
      funext c
      simp only [LeanHeap.setRc, LeanHeap.set]
      by_cases e : c = r
      · subst e; simp [hrf]
      · by_cases e' : c = f
        · subst e'; simp [e]
        · simp [e, e']
  | none =>
    rw [hd] at hm
    obtain ⟨F, H'', hD, rfl, hbytes⟩ := hm
    have hD₀ : Deletion U.heap f F H'' := hD
    obtain ⟨hrF, hD'⟩ := hD₀.to_set (R := R) hr hrf hno
    have hr'' : H'' r = Option.none := hD₀.absent r hr
    refine ⟨{ U with heap := H'', blocks := U.blocks.filter fun b => b.1 ∉ F }, rfl, rfl, hr'', o, ho', ?_⟩
    rw [hd]
    refine ⟨F, H''.set r R, hD', ?_, ?_, ?_⟩
    · cases U
      simp [AllocView.addObj, hrF]
    · intro x h1 h2 h3
      refine hbytes.1 x (fun c hc oc hoc => ?_) (fun c hc n hn => ?_) (fun c oc oc' hoc hoc' hne => ?_)
      · have hcr : c ≠ r := fun e => hrF (e ▸ hc)
        exact h1 c hc oc (by simpa [AllocView.addObj, LeanHeap.set, hcr] using hoc)
      · exact h2 c hc n (List.mem_cons_of_mem _ hn)
      · have e : c ≠ r := fun e => by subst e; rw [hr] at hoc; cases hoc
        exact h3 c oc oc' (by simpa [AllocView.addObj, LeanHeap.set, e] using hoc)
          (by simpa [LeanHeap.set, e] using hoc') hne
    · intro c oc oc' hoc hoc' hne
      have e : c ≠ r := fun e => by
        subst e
        simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hoc hoc'
        subst hoc hoc'; exact hne rfl
      exact hbytes.2 c oc oc' (by simpa [AllocView.addObj, LeanHeap.set, e] using hoc)
        (by simpa [LeanHeap.set, e] using hoc') hne

/-- **`ReleaseClosure.toPending` the other way**: the release of `f` on
the view with `r`'s block pending is the same release on the view with
the object `R` at `r` instead, when `f` does not refer to `r` and no
object the drop of a shared `f` can exhaust, after the increments,
does. -/
theorem ReleaseClosure.fromPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hr : U.heap r = Option.none) (hrf : r ≠ f)
    (hnf : ∀ of, U.heap f = some of → of.2.refs.count r = 0)
    (hno : ∀ of, U.heap f = some of → of.1.rc ≠ 1 → ∀ b, DropExhausts (U.heap.incEach of.2.refs) f b →
      ∀ ob, U.heap b = some ob → ob.2.refs.count r = 0)
    (h : ReleaseClosure f { U with pending := (r, R.extent) :: U.pending } rd V' rd') :
    ∃ U' : AllocView, V' = { U' with pending := (r, R.extent) :: U'.pending } ∧
      U'.pending = U.pending ∧ U'.heap r = Option.none ∧
      ReleaseClosure f (U.addObj r R) rd (U'.addObj r R) rd' := by
  obtain ⟨hdr, fn, ar, fixed, ho, hif⟩ := h
  have ho₀ : U.heap f = some (hdr, .closure fn ar fixed) := ho
  have ho' : (U.addObj r R).heap f = some (hdr, .closure fn ar fixed) := by
    simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using ho₀
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1] at hif
    obtain ⟨rfl, hfree⟩ := FreeObject.fromPending hrf hif
    exact ⟨U.freeObj f, rfl, rfl, by simp [AllocView.freeObj, LeanHeap.erase, hrf, hr],
      hdr, fn, ar, fixed, ho', by rw [iteT h1]; exact hfree⟩
  · rw [iteF h1] at hif
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
    obtain ⟨U₂, rfl, hp₂, -, hh₂, hinc'⟩ := IncEach.fromPending hr (hnf _ ho₀) hinc
    have hr₂ : U₂.heap r = Option.none := by rw [hh₂]; simp [LeanHeap.incEach, hr]
    have hno₂ : ∀ b, DropExhausts U₂.heap f b → ∀ ob, U₂.heap b = some ob →
        ob.2.refs.count r = 0 := fun b hb ob hob => by
      rw [hh₂] at hob
      obtain ⟨o₀, h0, rfl⟩ := LeanHeap.incEach_some hob
      rw [hh₂] at hb; exact hno _ ho₀ h1 b hb o₀ h0
    obtain ⟨U', rfl, hp', hr', hdec'⟩ := DecRef.fromPending hr₂ hrf hno₂ hdec
    refine ⟨U', rfl, ?_, hr', hdr, fn, ar, fixed, ho', ?_⟩
    · rw [hp', hp₂]
    · rw [iteF h1]
      exact ⟨_, rd₂, hinc', hdec'⟩

/-! ## `fix_args` both ways -/

/-- The counts the increments read are laid out the same with a block
apart from every object pending, the bytes outside it kept. -/
theorem IncLaid.pend {V : AllocView} {rd rd' : ByteReader} {r n : Nat} {ws : List Nat}
    (h : IncLaid A V rd ws) (hap : V.Apart r n)
    (hagr : ∀ x, (x < r ∨ r + n ≤ x) → rd' x = rd x) :
    IncLaid A { V with pending := (r, n) :: V.pending } rd' ws := by
  intro w hw
  obtain ⟨⟨o, ho, hok, hrr, hb, hh, -⟩, hca⟩ := h w hw
  have hfar := hap.1 w o ho
  have h8 : 8 ≤ o.extent := hh
  have hca' : AllocView.CountApart { V with pending := (r, n) :: V.pending } w :=
    ⟨hca.1, fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only; omega
      · exact hca.2.1 q hq, hca.2.2⟩
  refine ⟨⟨o, ho, hok, hrr, fun i hi => ?_, hh, fun _ => hca'⟩, hca'⟩
  rw [rcBytes_length] at hi
  rw [hagr (w + i) (by omega)]; exact hb i (by rw [rcBytes_length]; exact hi)

/-- No reference from `f`, nor from what the drop of a shared `f` can
exhaust after its captures' increments, is to an address with no
object (`Unreferenced`; what the drop can exhaust is visible). -/
theorem Discipline.freshRefs {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} {f r : Nat}
    (hd : Discipline Q hf s) (hf1 : 1 ≤ s.mine f) (hr0 : s.g.V.heap r = Option.none) :
    (∀ of, s.g.V.heap f = some of → of.2.refs.count r = 0) ∧
    (∀ of, s.g.V.heap f = some of → of.1.rc ≠ 1 → ∀ b,
      DropExhausts (s.g.V.heap.incEach of.2.refs) f b → ∀ ob, s.g.V.heap b = some ob →
        ob.2.refs.count r = 0) := by
  have hunr := hd.inv.1.unref (.inr hr0)
  have hsrc := hd.noSrc_of_mine hf1
  refine ⟨fun of hof => ?_, fun of _ _ b hb ob hob => ?_⟩
  · rw [hunr.2.2 f of hof]; exact List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  · have hv := hd.visible_of_exhausts hf1 (sameBodies_incEach _ _) hb
    rw [hunr.2.2 b ob hob]
    exact List.count_eq_zero.mpr fun hm => hd.noSrc_of_visible hv _ hm rfl

theorem fixArgsObj_extent (fn ar : Nat) (fixed args : List Nat) :
    (fixArgsObj fn ar (fixed ++ args)).extent =
      Layout.closureObjsOff + 8 * fixed.length + 8 * args.length := by
  simp [fixArgsObj, Obj.extent]; omega

/-- **`fix_args`'s operations in order, with no inner step, are
`FixArgs`**, from a reached state holding `f`: the release, run while
the block is pending, is the release on the view with the closure added
(`ReleaseClosure.fromPending`), from the bytes with the whole closure
written (`ReleaseClosure.reframe`). -/
theorem FixArgs.ofSteps {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    {log : ApplyPhaseLog} {t : ApplySnap}
    (hr : ApplyReady A Q hf s) (hf1 : 1 ≤ s.mine f)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (h : ApplyStepsI A E (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args))
      (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log) :
    FixArgs E f args s.g.V s.g.rd (.ok (r, t.1, t.2)) := by
  obtain ⟨hd, hl, -, -⟩ := hr
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hextR := fixArgsObj_extent fn ar fixed args
  cases h with
  | @cons _ _ _ t₁ _ g₁ log₁ hp₁ h₁ =>
  obtain ⟨hg₁, hn₁⟩ := hn.tail
  subst hg₁
  cases h₁ with
  | @cons _ _ _ t₂ _ g₂ log₂ hp₂ h₂ =>
  obtain ⟨hg₂, hn₂⟩ := hn₁.tail
  subst hg₂
  simp only [ApplyGap.endAt] at hp₁ hp₂
  obtain ⟨hfb, -, hV₁, hw₁⟩ := hp₁
  obtain ⟨-, -, -, hV₂, hw₂⟩ := hp₂
  obtain ⟨t₃, l₁, l₂, rfl, hs₁, hs₂⟩ := h₂.split
  obtain ⟨hn₃, hn₄⟩ := hn₂.of_append
  simp only [fixArgsTail] at hs₂
  cases hs₂ with
  | @cons _ _ _ t₄ _ g₄ log₄ hp₄ h₄ =>
  cases h₄ with
  | @cons _ _ _ t₅ _ g₅ log₅ hp₅ h₅ =>
  cases h₅
  obtain ⟨hg₄, hn₅⟩ := hn₄.tail
  obtain ⟨hg₅, -⟩ := hn₅.tail
  subst hg₄ hg₅
  simp only [ApplyGap.endAt] at hp₄ hp₅
  obtain ⟨-, -, -, hV₄, hw₄⟩ := hp₄
  obtain ⟨-, -, hobjA, -, rfl⟩ := hp₅
  rcases t₂ with ⟨V₂, rd₂⟩
  simp only at hV₂ hw₂
  rw [hV₁] at hV₂
  subst hV₂
  have hr0 : s.g.V.heap r = Option.none := hfb.heap_none hext
  have hrf : r ≠ f := fun e => by rw [← e, hr0] at ho; cases ho
  have hout : ∀ x, (x < r ∨ r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ x) → rd₂ x = s.g.rd x :=
    fun x hx => by rw [hw₂ x (by omega), hw₁ x hx]
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  have hRC := ReleaseClosure.ofSteps (V := { s.g.V with pending :=
      (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending }) ho hs₁ hn₃
    fun _ => hlaidS.pend hfb.2.2.2 hout
  let rd₁ : ByteReader := fun x =>
    if r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent then t₄.2 x else s.g.rd x
  have hrel' := ReleaseClosure.reframe (V := { s.g.V with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending }) (rdA := rd₁) (p := r) (m := (fixArgsObj fn ar (fixed ++ args)).extent)
    (fun a o ha => hfb.2.2.2.1 a o ha) hext
    (fun x hx => by
      show (if r ≤ x ∧ x < r + _ then t₄.2 x else s.g.rd x) = rd₂ x
      rw [iteF (by omega), hout x hx]) hRC
  obtain ⟨hnf, hno⟩ := hd.freshRefs hf1 hr0
  obtain ⟨U', hU', -, -, hrelA⟩ := ReleaseClosure.fromPending (R := fixArgsObj fn ar (fixed ++ args))
    hr0 hrf hnf hno hrel'
  refine ⟨hdr, fn, ar, fixed, ho, hfb, rd₁, fun x hx => by
      show (if r ≤ x ∧ x < r + _ then t₄.2 x else s.g.rd x) = s.g.rd x
      rw [iteF (by omega)],
    hobjA.frame fun x h1 h2 => by
      show (if r ≤ x ∧ x < r + _ then t₄.2 x else s.g.rd x) = t₄.2 x
      rw [iteT ⟨h1, h2⟩], ?_⟩
  simp only
  rw [hV₄, hU', AllocView.publish_allocated]
  have e : (fun x => if r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent then rd₁ x
      else t₃.2 x) = t₄.2 := funext fun x => by
    by_cases hx : r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent
    · rw [iteT hx]; show (if r ≤ x ∧ x < r + _ then t₄.2 x else s.g.rd x) = t₄.2 x; rw [iteT hx]
    · rw [iteF hx]; exact (hw₄ x (by omega)).symm
  rw [e] at hrelA
  exact hrelA

/-- **`FixArgs` is its operations in order**, with no inner step, from
a reached state holding `f`: the grant with the header and fixed
arguments written (all of the closure's bytes but the new arguments'),
the release with the block pending (`ReleaseClosure.toPending`, then
`ReleaseClosure.reframe` to the bytes without the new arguments, as
`FixArgs.ownRun`), the new arguments' stores and the adoption. -/
theorem FixArgs.toPhaseS {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {V' : AllocView} {rd' : ByteReader}
    (hr : ApplyReady A Q hf s) (hf1 : 1 ≤ s.mine f)
    (h : FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd'))) :
    ∃ log, ApplyPhaseLog.NoInner log ∧
      ApplyPhaseS A E (.under f args r) (s.g.V, s.g.rd) log (.ok (V', rd')) := by
  obtain ⟨hd, hl, -, -⟩ := hr
  obtain ⟨hdr, fn, ar, fixed, ho, hfb, rd₁, hw, hobj, hrc⟩ := h
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hr0 : s.g.V.heap r = Option.none := hfb.heap_none hext
  have hrf : r ≠ f := fun e => by rw [← e, hr0] at ho; cases ho
  have hextR := fixArgsObj_extent fn ar fixed args
  obtain ⟨hnf, hno⟩ := hd.freshRefs hf1 hr0
  obtain ⟨U', rfl, -, hr', hag, hrel₁⟩ :=
    ReleaseClosure.toPending hr0 rfl hrf hfb.2.2.2 hext hnf hno hrc
  let pA := r + Layout.closureObjsOff + 8 * fixed.length
  let mA := 8 * args.length
  let rdA : ByteReader := fun x => if pA ≤ x ∧ x < pA + mA then s.g.rd x else rd₁ x
  have hwA : WritesOnly s.g.rd rdA r (fixArgsObj fn ar (fixed ++ args)).extent := fun x hx => by
    show (if pA ≤ x ∧ x < pA + mA then s.g.rd x else rd₁ x) = _
    rw [iteF (by simp only [pA, mA]; omega)]; exact hw x hx
  have hrel' := ReleaseClosure.reframe (V := { s.g.V with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending }) (h := hrel₁) (rdA := rdA) (p := pA) (m := mA)
    (fun a o ha => by
      have := hfb.2.2.2.1 a o ha; simp only [pA, mA]; rw [hextR] at this; omega)
    hext (fun x hx => iteF (by omega))
  have hmx : (fixArgsObj fn ar (fixed ++ args)).extent ≤ mallocMax := by
    have hwf := hobj.2.1
    simp only [fixArgsObj, Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, har, hlt⟩ := hwf
    rw [hextR]; simp only [List.length_append] at hlt
    simp only [mallocMax, Layout.closureObjsOff]; omega
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  obtain ⟨hdr', fn', ar', fixed', ho', rlog, hrn, hrs⟩ := ReleaseClosure.toSteps (E := E) hrel'
    fun o ho'' _ => by
      have e : s.g.V.heap f = some o := ho''
      rw [ho] at e; cases e
      exact hlaidS.pend hfb.2.2.2 hwA
  have e : s.g.V.heap f = some (hdr', .closure fn' ar' fixed') := ho'
  rw [ho] at e; cases e
  let Vp : AllocView := { s.g.V with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending }
  let Up : AllocView := { U' with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: U'.pending }
  refine ⟨([], (Vp, rdA)) :: ([], (Vp, rdA)) :: (rlog ++ [([], (Up, rd')),
      ([], (U'.addObj r (fixArgsObj fn ar (fixed ++ args)), rd'))]),
    (hrn.append ApplyPhaseLog.NoInner.nil.cons.cons).cons.cons, _, _,
    ApplyPhaseProg.under_eq ho, rfl, by simp, ?_, fun _ _ _ h => by cases h⟩
  refine .cons ⟨hfb, hmx, rfl, hwA⟩ (.cons ⟨List.mem_cons_self, Nat.le_refl _, by omega, rfl,
    fun _ _ => rfl⟩ (ApplyStepsI.append hrs ?_))
  refine .cons ⟨List.mem_cons_self, show r ≤ r + Layout.closureObjsOff + 8 * fixed.length by omega,
    show r + Layout.closureObjsOff + 8 * fixed.length + 8 * args.length ≤ r + _ by omega, rfl,
    fun x hx => by
      show rd' x = if pA ≤ x ∧ x < pA + mA then rdA x else rd' x
      rw [iteF (by omega)]⟩ (.cons ⟨List.mem_cons_self, hr', hobj.frame hag,
      ZeroPadded.of_not_ctor fun _ _ h => by simp [fixArgsObj] at h,
      by simp only [ApplyGap.endAt, Up, AllocView.publish_allocated]⟩ (.nil _))

/-! ## `fix_args`'s post-states -/

/-- **`fix_args`'s post-states, with no inner step, compose to
`ApplyEnd`**, with the release's skips on the heap before the fresh
closure (the release runs while its block is pending, on the same heap),
to the end's less it. -/
theorem ApplyPostWalk.under {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    {log : ApplyPhaseLog} {t : ApplySnap} {K : RunState → Prop}
    (hr : ApplyReady A Q hf s) (hfs : ¬ IsScalar f)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (h : ApplyStepsI A E (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args))
      (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hK : ∀ u, ApplyEnd A Q hf s f args r t.1 t.2 (ReleaseSkips s.g.V.heap (t.1.heap.erase r) f) u → K u) :
    ApplyPostWalk A Q hf (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args)) log s K := by
  have hd := hr.1
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  have hR : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q =
      argRefs fixed q + argRefs args q := fun q => by
    rw [fixArgsObj_refs_count, argRefs_append]
  cases h with
  | @cons _ _ _ t₁ _ g₁ log₁ hp₁ h₁ =>
  obtain ⟨hg₁, hn₁⟩ := hn.tail
  subst hg₁
  cases h₁ with
  | @cons _ _ _ t₂ _ g₂ log₂ hp₂ h₂ =>
  obtain ⟨hg₂, hn₂⟩ := hn₁.tail
  subst hg₂
  simp only [ApplyGap.endAt] at hp₁ hp₂
  obtain ⟨hfb, -, hV₁, -⟩ := hp₁
  obtain ⟨-, -, -, hV₂, -⟩ := hp₂
  obtain ⟨t₃, l₁, l₂, rfl, hs₁, hs₂⟩ := h₂.split
  obtain ⟨hn₃, hn₄⟩ := hn₂.of_append
  simp only [fixArgsTail] at hs₂
  cases hs₂ with
  | @cons _ _ _ t₄ _ g₄ log₄ hp₄ h₄ =>
  cases h₄ with
  | @cons _ _ _ t₅ _ g₅ log₅ hp₅ h₅ =>
  cases h₅
  obtain ⟨hg₄, hn₅⟩ := hn₄.tail
  obtain ⟨hg₅, -⟩ := hn₅.tail
  subst hg₄ hg₅
  simp only [ApplyGap.endAt] at hp₄ hp₅
  obtain ⟨-, -, -, hV₄, -⟩ := hp₄
  obtain ⟨-, hr₄, -, -, rfl⟩ := hp₅
  have hrs : ¬ IsScalar r := fun hsc => by
    have := hfb.2.2.1.2.1; unfold IsScalar at hsc; omega
  have hnot : (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∉ s.g.raw ++ s.g.resv := fun hm => by
    have := hfb.1; have := hfb.2.2.2.2.1 _ (hr.2.2.1.2.1 _ hm); simp at this; omega
  refine ⟨rfl, fun _ u₁ hP₁ _ => ⟨rfl, fun _ u₂ hP₂ hr₂ => ?_⟩⟩
  subst hP₁ hP₂
  have ho₂ : t₂.1.heap f = some (hdr, .closure fn ar fixed) := by rw [hV₂, hV₁]; exact ho
  refine ApplyPostWalk.append (ApplyPostWalk.release (t := t₃) hr₂ ho₂ hf1 hs₁ hn₃
    fun u₃ _ hu₃t hRE _ => ⟨rfl, fun _ u₄ hP₄ _ => ⟨rfl, fun _ u₅ hP₅ hr₅ => ?_⟩⟩) hr₂
  subst hP₄ hP₅
  obtain ⟨-, -, Kr, hKS, hu₃⟩ := hRE
  obtain ⟨⟨V₃, rd₃, held₃, L₃, D₃, dels₃, raw₃, resv₃, marks₃, pend₃⟩, mine₃, mt₃, hft₃⟩ := u₃
  cases hu₃
  cases hu₃t
  refine hK _ ⟨hr₅.1, hr₅.2.1, hr₅.2.2.1, hr₅.2.2.2, rfl, rfl, fun q => ?_, rfl, fun q => ?_,
    ⟨Kr, ?_, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · have := hargs q
    simp only [hR]
    rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
    by_cases e : q = r
    · subst e; simp only [single_self, ↓reduceIte]; omega
    · simp only [e, ↓reduceIte, single_ne e]; omega
  · have := hargs q; have := hd.held_ge q
    simp only [hR]
    rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
    by_cases e : q = r
    · subst e; simp only [single_self, ↓reduceIte]; omega
    · simp only [e, ↓reduceIte, single_ne e]; omega
  · have hH : (t₄.1.publish r (fixArgsObj fn ar (fixed ++ args))).heap.erase r = t₄.1.heap := by
      funext c
      by_cases e : c = r
      · subst e; simp [LeanHeap.erase, hr₄]
      · simp [LeanHeap.erase, AllocView.publish, e]
    rw [hH, hV₄]
    rw [hV₂, hV₁] at hKS; exact hKS
  · simp
  · have herase : ((r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw).erase
        (r, (fixArgsObj fn ar (fixed ++ args)).extent) = s.g.raw := List.erase_cons_head _ _
    funext b
    apply propext
    by_cases hb : b ∈ s.g.raw ++ s.g.resv
    · have hne : b ≠ (r, (fixArgsObj fn ar (fixed ++ args)).extent) := fun e => hnot (e ▸ hb)
      simp only [herase, List.cons_append, List.mem_cons, hne, false_or, hb, not_true_eq_false,
        or_false, and_true]
    · have hm : ¬ s.mineTok b := fun h => hb (hd.tokens.2 b (.inl h))
      simp only [herase]
      exact ⟨fun h => absurd h.2 hb, fun h => absurd h hm⟩

/-! ## `fix_args`'s domains -/

/-- An operation's post-state is at its outcome's view and bytes. -/
theorem ApplyPrimPost.snap {p : ApplyPrim} {e u : RunState} {t : ApplySnap}
    (h : ApplyPrimPost p e t u) : (u.g.V, u.g.rd) = t := by
  cases p <;> simp only [ApplyPrimPost] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

/-- A domain walk with no inner step, from its operations' domains (with
any end) and every end the operations' post-states reach along their
logs. -/
theorem ApplyDomWalk.of_post {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {K : RunState → Prop} :
    ∀ {ps : List ApplyPrim} {u : RunState},
      ApplyDomWalk A Q₀ Q hf E ps u (fun _ => True) →
      (∀ log t, ApplyStepsI A E ps (u.g.V, u.g.rd) log t → ApplyPhaseLog.NoInner log →
        ApplyPostWalk A Q hf ps log u K) →
      ApplyDomWalk A Q₀ Q hf E ps u K
  | [], u, _, hP => fun _ => hP [] (u.g.V, u.g.rd) (.nil _) .nil
  | _ :: _, u, hD, hP => fun hr t hp => by
    obtain ⟨hd, hrest⟩ := hD hr t hp
    refine ⟨hd, fun u' hpost hr' => ApplyDomWalk.of_post (hrest u' hpost hr') fun log t' hs hn => ?_⟩
    rw [hpost.snap] at hs
    exact (hP (([], t) :: log) t' (.cons hp hs) hn.cons).2 hr u' hpost hr'

/-- `ReleaseDom` reads only the heap, the blocks and the ledger. -/
theorem ReleaseDom.congr {Q : Nat → Prop} {g g' : GState} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} (h : ReleaseDom Q g f hdr fn ar fixed) (hH : g'.V.heap = g.V.heap)
    (hB : g'.V.blocks = g.V.blocks) (hL : g'.L = g.L) : ReleaseDom Q g' f hdr fn ar fixed := by
  have hA : ∀ c o, AllocBacked g.V c o → AllocBacked g'.V c o := fun c o h => by
    unfold AllocBacked at h ⊢; rw [hB]; exact h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 e; exact ⟨by rw [hL]; exact a, hA _ _ b, c⟩
  · obtain ⟨a, b, c⟩ := h2 e
    exact ⟨fun w hw hq ow how => a w hw hq ow (by rw [← hH]; exact how), b,
      fun hx => hA _ _ (c (by rw [hH] at hx; exact hx))⟩

/-- **`fix_args`'s domains**, from A3d-3a's (`ApplyDomI`'s `fix_args`
arm: the release's, `ReleaseDom`, the grant, stores and adoption asking
none), with no inner step; the end `ApplyEnd`, on each of the phase's
logs. -/
theorem ApplyDomWalk.under {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {K : RunState → Prop}
    (hfs : ¬ IsScalar f) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hRD : ReleaseDom Q₀ s.g f hdr fn ar fixed)
    (hK : ∀ log t, ApplyStepsI A E (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args))
      (s.g.V, s.g.rd) log t → ApplyPhaseLog.NoInner log →
      ∀ u, ApplyEnd A Q hf s f args r t.1 t.2 (ReleaseSkips s.g.V.heap (t.1.heap.erase r) f) u → K u) :
    ApplyDomWalk A Q₀ Q hf E (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args)) s K := by
  refine ApplyDomWalk.of_ready fun hr => ApplyDomWalk.of_post ?_ fun log t hs hn =>
    ApplyPostWalk.under hr hfs ho hargs hs hn (hK log t hs hn)
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  intro _ t₁ hp₁
  refine ⟨trivial, fun u₁ hP₁ _ _ t₂ hp₂ => ⟨trivial, fun u₂ hP₂ _ => ?_⟩⟩
  subst hP₁ hP₂
  obtain ⟨-, -, hV₁, -⟩ := hp₁
  obtain ⟨-, -, -, hV₂, -⟩ := hp₂
  have hH : t₂.1.heap = s.g.V.heap := by rw [hV₂]; show t₁.1.heap = _; rw [hV₁]
  have hB : t₂.1.blocks = s.g.V.blocks := by rw [hV₂]; show t₁.1.blocks = _; rw [hV₁]
  have ho₂ : t₂.1.heap f = some (hdr, .closure fn ar fixed) := by rw [hH]; exact ho
  refine ApplyDomWalk.append (ApplyDomWalk.release ho₂ hf1 (hRD.congr hH hB rfl) fun _ _ _ => ?_)
  exact fun _ _ _ => ⟨trivial, fun _ _ _ _ _ _ => ⟨trivial, fun _ _ _ _ => trivial⟩⟩

end LeanObjectModel
