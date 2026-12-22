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

end LeanObjectModel
