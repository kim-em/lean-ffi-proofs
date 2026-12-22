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

/-! ## `fix_args`'s stores and slot loops -/

theorem writeBytes_self {rd : ByteReader} {p : Nat} {bs : List UInt8} (h : BytesAt rd p bs) :
    writeBytes rd p bs = rd := funext fun x => by
  unfold writeBytes
  split
  · rename_i hx
    have := h (x - p) (by omega)
    rw [show p + (x - p) = x by omega] at this
    rw [this, List.getElem?_eq_getElem (by omega)]
  · rfl

theorem WordsAt.cons {rd : ByteReader} {a w : Nat} {ws : List Nat} :
    WordsAt rd a (w :: ws) ↔ WordAt rd a w ∧ WordsAt rd (a + 8) ws := by
  unfold WordsAt WordAt
  rw [show wordBytes (w :: ws) = leBytes 8 w ++ wordBytes ws by simp [wordBytes], BytesAt.append,
    leBytes_length]

theorem WordsAt.append {rd : ByteReader} {a : Nat} {l₁ l₂ : List Nat} :
    WordsAt rd a (l₁ ++ l₂) ↔ WordsAt rd a l₁ ∧ WordsAt rd (a + 8 * l₁.length) l₂ := by
  unfold WordsAt
  rw [show wordBytes (l₁ ++ l₂) = wordBytes l₁ ++ wordBytes l₂ by simp [wordBytes], BytesAt.append,
    wordBytes_length]

theorem BytesAt.transfer {rd rd' : ByteReader} {a : Nat} {bs : List UInt8} (h : BytesAt rd a bs)
    (hagr : ∀ x, a ≤ x → x < a + bs.length → rd' x = rd x) : BytesAt rd' a bs := fun i hi => by
  rw [hagr (a + i) (by omega) (by omega)]; exact h i hi

/-- The increments a slot loop makes: in the shared branch, its words'
objects in order. -/
def slotIncs (inc : Bool) (ws : List Nat) : List Nat :=
  if inc then ws.filter fun w => !decide (IsScalar w) else []

theorem slotIncs_cons {inc : Bool} {w : Nat} {ws : List Nat} :
    slotIncs inc (w :: ws) = (if inc = true ∧ ¬ IsScalar w then [w] else []) ++ slotIncs inc ws := by
  cases inc <;> by_cases hw : IsScalar w <;> simp [slotIncs, hw]

theorem slotIncs_nil (inc : Bool) : slotIncs inc [] = [] := by cases inc <;> rfl

theorem slotIncs_false (ws : List Nat) : slotIncs false ws = [] := rfl

theorem slotIncs_true (fn ar : Nat) (fixed : List Nat) :
    slotIncs true fixed = (ObjBody.closure fn ar fixed).refs := rfl

theorem IncLaid.reframe {V : AllocView} {rd rd' : ByteReader} {ws : List Nat} {r n : Nat}
    (h : IncLaid A V rd ws) (hobj4 : ∀ a o, V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r)
    (hagr : ∀ x, (x < r ∨ r + n ≤ x) → rd' x = rd x) : IncLaid A V rd' ws := by
  intro w hw
  obtain ⟨⟨o, ho, hok, hrr, hb, hh, hc⟩, hca⟩ := h w hw
  refine ⟨⟨o, ho, hok, hrr, fun i hi => ?_, hh, hc⟩, hca⟩
  rw [rcBytes_length] at hi
  rw [hagr (w + i) (by have := hobj4 w o ho; omega)]
  exact hb i (by rw [rcBytes_length]; exact hi)

/-- An increment keeps every object's address. -/
theorem RcUpdate.heap_some {f : Int → Int} {w : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : RcUpdate f w V rd V' rd') {a : Nat} {o : Obj} (ha : V'.heap a = some o) :
    ∃ o₀, V.heap a = some o₀ := by
  obtain ⟨_, -, hV, -, -⟩ := h
  rw [hV] at ha
  obtain ⟨o₀, h0, -⟩ := setRc_some ha
  exact ⟨o₀, h0⟩

/-- **Stores into a block, with no inner step**: the view kept, the
bytes outside the block kept. -/
theorem ApplyStepsI.stores {E : RuntimeEnv A} {r n : Nat} :
    ∀ {ps : List ApplyPrim} {s t : ApplySnap} {log : ApplyPhaseLog}, ApplyStores r n ps →
      ApplyStepsI A E ps s log t → ApplyPhaseLog.NoInner log →
      t.1 = s.1 ∧ ∀ x, (x < r ∨ r + n ≤ x) → t.2 x = s.2 x
  | [], _, _, _, _, h, _ => by cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | _ :: _, _, _, _, hst, h, hn => by
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hr =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      obtain ⟨q, bs, rfl⟩ := hst _ List.mem_cons_self
      simp only [ApplyGap.endAt] at hp
      obtain ⟨-, h1, h2, rfl⟩ := hp
      obtain ⟨e1, e2⟩ := ApplyStepsI.stores hst.tail hr hn'
      exact ⟨e1, fun x hx => by rw [e2 x hx]; exact writeBytes_writesOnly _ _ _ x (by omega)⟩

/-- Stores of the bytes already there, with no inner step. -/
theorem ApplyStepsI.ofStores {E : RuntimeEnv A} {r n : Nat} {V : AllocView} {rd : ByteReader}
    (hp : (r, n) ∈ V.pending) :
    ∀ {ps : List ApplyPrim}, (∀ x ∈ ps, ∃ p bs, x = .store r n p bs ∧ r ≤ p ∧ p + bs.length ≤ r + n ∧
      BytesAt rd p bs) → ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyStepsI A E ps (V, rd) log (V, rd)
  | [], _ => ⟨[], .nil, .nil _⟩
  | x :: _, h => by
    obtain ⟨p, bs, rfl, h1, h2, hb⟩ := h x List.mem_cons_self
    obtain ⟨log, hn, hs⟩ := ApplyStepsI.ofStores hp fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨([], (V, rd)) :: log, hn.cons, .cons ⟨hp, h1, h2, by simp only [ApplyGap.endAt]; rw [writeBytes_self hb]⟩ hs⟩

/-- A loop of stores alone stores the words there. -/
theorem fixArgsSlotsProg_false_stores {r n : Nat} {rd : ByteReader} :
    ∀ {i : Nat} {ws : List Nat}, WordsAt rd (r + Layout.closureObjsOff + 8 * i) ws →
      r + Layout.closureObjsOff + 8 * (i + ws.length) ≤ r + n →
      ∀ x ∈ fixArgsSlotsProg r n false i ws, ∃ p bs, x = .store r n p bs ∧ r ≤ p ∧
        p + bs.length ≤ r + n ∧ BytesAt rd p bs
  | _, [], _, _ => fun _ h => by cases h
  | i, w :: ws, hW, hb => by
    obtain ⟨hw, hW'⟩ := WordsAt.cons.mp hW
    intro x hx
    simp only [fixArgsSlotsProg, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
      List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, _, rfl, by omega, by simp only [leBytes_length, List.length_cons] at hb ⊢; omega, hw⟩
    · exact fixArgsSlotsProg_false_stores (i := i + 1)
        (by rw [show r + Layout.closureObjsOff + 8 * (i + 1) = r + Layout.closureObjsOff + 8 * i + 8 by
          omega]; exact hW')
        (by simp only [List.length_cons] at hb; omega) x hx

/-- **A slot loop, with no inner step**: its increments' `IncEach`, from
bytes outside the block those before it, the bytes after it those
outside the block. -/
theorem ApplyStepsI.slots {E : RuntimeEnv A} {r n : Nat} {inc : Bool} :
    ∀ {ws : List Nat} {i : Nat} {s t : ApplySnap} {log : ApplyPhaseLog},
      ApplyStepsI A E (fixArgsSlotsProg r n inc i ws) s log t → ApplyPhaseLog.NoInner log →
      (∀ a o, s.1.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r) → IncLaid A s.1 s.2 (slotIncs inc ws) →
      ∃ rdI, IncEach (slotIncs inc ws) s.1 s.2 t.1 rdI ∧ ∀ x, (x < r ∨ r + n ≤ x) → t.2 x = rdI x
  | [], _, s, _, _, h, _, _, _ => by
    cases h; rw [slotIncs_nil]; exact ⟨s.2, IncEach.nil s.1 s.2, fun _ _ => rfl⟩
  | w :: ws, i, s, t, log, h, hn, hobj4, hl => by
    simp only [fixArgsSlotsProg] at h
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hr =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      simp only [ApplyGap.endAt] at hp
      obtain ⟨-, h1, h2, rfl⟩ := hp
      have hagr₁ : ∀ x, (x < r ∨ r + n ≤ x) →
          writeBytes s.2 (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w) x = s.2 x :=
        fun x hx => writeBytes_writesOnly _ _ _ x (by simp only [leBytes_length] at h2 ⊢; omega)
      rw [slotIncs_cons] at hl ⊢
      by_cases hiw : inc = true ∧ ¬ IsScalar w
      · rw [iteT hiw, List.singleton_append] at hr hl ⊢
        cases hr with
        | @cons _ _ _ t₂ _ g₂ log₂ hp₂ hr₂ =>
          obtain ⟨hg₂, hn₂⟩ := hn'.tail
          subst hg₂
          change RcUpdate (fun rc => incRefN rc 1) w _ _ t₂.1 t₂.2 at hp₂
          have hl₁ : IncLaid A s.1 (writeBytes s.2 (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w))
              (w :: slotIncs inc ws) := hl.reframe hobj4 hagr₁
          have hobj4₂ : ∀ a o, t₂.1.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r := fun a o ha => by
            obtain ⟨o₀, h0⟩ := RcUpdate.heap_some hp₂ ha
            exact hobj4 a o₀ h0
          obtain ⟨rdI, hinc, hout⟩ := ApplyStepsI.slots hr₂ hn₂ hobj4₂ (hl₁.step hp₂)
          have hc := IncEach.cons_of hl₁ hp₂ hinc
          exact ⟨_, hc.reframe hobj4 (fun x hx => (hagr₁ x hx).symm), fun x hx => by
            rw [hout x hx]; (try dsimp only); rw [iteF (by omega)]⟩
      · rw [iteF hiw, List.nil_append] at hr hl ⊢
        obtain ⟨rdI, hinc, hout⟩ := ApplyStepsI.slots hr hn' hobj4 (hl.reframe hobj4 hagr₁)
        exact ⟨_, hinc.reframe hobj4 (fun x hx => (hagr₁ x hx).symm), fun x hx => by
          rw [hout x hx]; (try dsimp only); rw [iteF (by omega)]⟩

/-- **A slot loop from its increments' `IncEach`**, the block holding
its words already: its stores those of the bytes there, with no inner
step. -/
theorem ApplyStepsI.ofSlots {E : RuntimeEnv A} {r n : Nat} {inc : Bool} :
    ∀ {ws : List Nat} {i : Nat} {V V' : AllocView} {rd rd' : ByteReader},
      IncEach (slotIncs inc ws) V rd V' rd' → IncLaid A V rd (slotIncs inc ws) →
      (∀ a o, V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r) → (r, n) ∈ V.pending →
      r + Layout.closureObjsOff + 8 * (i + ws.length) ≤ r + n →
      WordsAt rd (r + Layout.closureObjsOff + 8 * i) ws →
      ∃ log, ApplyPhaseLog.NoInner log ∧
        ApplyStepsI A E (fixArgsSlotsProg r n inc i ws) (V, rd) log (V', rd')
  | [], _, V, V', rd, rd', h, _, _, _, _, _ => by
    rw [slotIncs_nil] at h
    obtain ⟨rfl, rfl⟩ := h.nil_eq
    exact ⟨[], .nil, .nil _⟩
  | w :: ws, i, V, V', rd, rd', h, hl, hobj4, hp, hb, hW => by
    obtain ⟨hw, hW'⟩ := WordsAt.cons.mp hW
    have hst : ApplyPrimI A E (.store r n (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w)) (V, rd) (V, rd) :=
      ⟨hp, by omega, by simp only [leBytes_length, List.length_cons] at hb ⊢; omega,
        by rw [writeBytes_self hw]⟩
    have hb' : r + Layout.closureObjsOff + 8 * (i + 1 + ws.length) ≤ r + n := by
      simp only [List.length_cons] at hb; omega
    have hi8 : r + Layout.closureObjsOff + 8 * (i + 1) = r + Layout.closureObjsOff + 8 * i + 8 := by omega
    rw [slotIncs_cons] at h hl
    simp only [fixArgsSlotsProg]
    by_cases hiw : inc = true ∧ ¬ IsScalar w
    · rw [iteT hiw, List.singleton_append] at h hl ⊢
      obtain ⟨V₁, rd₁, hup, hr⟩ := IncEach.cons_split hl h
      have hobj4₁ : ∀ a o, V₁.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r := fun a o ha => by
        obtain ⟨o₀, h0⟩ := RcUpdate.heap_some hup ha
        exact hobj4 a o₀ h0
      obtain ⟨ow, how, hV₁, hwo, hbw⟩ := hup
      have hW₁ : WordsAt rd₁ (r + Layout.closureObjsOff + 8 * (i + 1)) ws := by
        rw [hi8]
        refine BytesAt.transfer hW' fun x h1 h2 => hwo x ?_
        have := hobj4 w ow how
        simp only [wordBytes_length] at h2
        omega
      have hp₁ : (r, n) ∈ V₁.pending := by rw [hV₁]; exact hp
      obtain ⟨log, hn, hs⟩ := ApplyStepsI.ofSlots hr (hl.step ⟨ow, how, hV₁, hwo, hbw⟩) hobj4₁ hp₁ hb' hW₁
      exact ⟨([], (V, rd)) :: ([], (V₁, rd₁)) :: log, hn.cons.cons,
        .cons hst (.cons ⟨ow, how, hV₁, hwo, hbw⟩ hs)⟩
    · rw [iteF hiw, List.nil_append] at h hl ⊢
      obtain ⟨log, hn, hs⟩ := ApplyStepsI.ofSlots h hl hobj4 hp hb' (by rw [hi8]; exact hW')
      exact ⟨([], (V, rd)) :: log, hn.cons, .cons hst hs⟩

/-- A closure `fix_args` builds, encoded at `r`: the bytes of each of its
header's stores, its fixed arguments' and its new ones', and `m_cs_sz`
zeroed. -/
theorem ObjAt.fixArgs {rd : ByteReader} {r fn ar : Nat} {fixed args : List Nat}
    (h : ObjAt A rd r (fixArgsObj fn ar (fixed ++ args))) :
    BytesAt rd (r + Layout.offCsSz) (leBytes 2 objectCsSz) ∧
    (∀ x ∈ fixArgsHdrProg r (fixArgsObj fn ar (fixed ++ args)).extent fn ar (fixed.length + args.length),
      ∃ p bs, x = .store r (fixArgsObj fn ar (fixed ++ args)).extent p bs ∧ r ≤ p ∧
        p + bs.length ≤ r + (fixArgsObj fn ar (fixed ++ args)).extent ∧ BytesAt rd p bs) ∧
    WordsAt rd (r + Layout.closureObjsOff + 8 * 0) fixed ∧
    WordsAt rd (r + Layout.closureObjsOff + 8 * fixed.length) args := by
  obtain ⟨-, -, hh, hfun, har, hnf, hws⟩ := h
  have hext := fixArgsObj_extent fn ar fixed args
  simp only [fixArgsObj, hdrBytes, BytesAt.append, rcBytes_length] at hh
  obtain ⟨⟨hrc, hcs⟩, hot⟩ := hh
  obtain ⟨h6, h7⟩ := BytesAt.append.mp (show BytesAt _ _ ([_] ++ [_]) from hot)
  obtain ⟨hW₁, hW₂⟩ := WordsAt.append.mp hws
  refine ⟨hcs, ?_, by simpa using hW₁, hW₂⟩
  intro x hx
  simp only [fixArgsHdrProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, rfl, by simp [Layout.offRc], by
      rw [rcBytes_length, hext]; simp only [Layout.offRc, Layout.closureObjsOff]; omega, by
      simpa [Layout.offRc] using hrc⟩
  · exact ⟨_, _, rfl, by simp [Layout.offTag], by
      rw [hext]; simp only [Layout.offTag, Layout.closureObjsOff, List.length_cons, List.length_nil]
      omega, by simpa [Layout.offTag, rcBytes_length] using h7⟩
  · exact ⟨_, _, rfl, by simp [Layout.offOther], by
      rw [hext]; simp only [Layout.offOther, Layout.closureObjsOff, List.length_cons, List.length_nil]
      omega, by simpa [Layout.offOther, rcBytes_length] using h6⟩
  · exact ⟨_, _, rfl, by simp [Layout.offFun], by
      rw [leBytes_length, hext]; simp only [Layout.offFun, Layout.closureObjsOff]; omega, hfun⟩
  · exact ⟨_, _, rfl, by simp [Layout.offArity], by
      rw [leBytes_length, hext]; simp only [Layout.offArity, Layout.closureObjsOff]; omega, har⟩
  · exact ⟨_, _, rfl, by simp [Layout.offNumFixed], by
      rw [leBytes_length, hext]; simp only [Layout.offNumFixed, Layout.closureObjsOff]; omega, by
      simpa using hnf⟩

/-- **`fix_args`'s operations in order, with no inner step, are
`FixArgs`**, from a reached state holding `f`: the release, run while
the block is pending and its stores made, is the release on the view
with the closure added (`ReleaseClosure.fromPending`), from the bytes
with the whole closure written (`ReleaseClosure.reframe`). -/
theorem FixArgs.ofSteps {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    {log : ApplyPhaseLog} {t : ApplySnap}
    (hr : ApplyReady A Q hf s) (hf1 : 1 ≤ s.mine f)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (h : ApplyStepsI A E (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args) (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log) :
    FixArgs E f args s.g.V s.g.rd (.ok (r, t.1, t.2)) := by
  obtain ⟨hd, hl, -, -⟩ := hr
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hextR := fixArgsObj_extent fn ar fixed args
  rw [fixArgsProg_eq] at h
  cases h with
  | @cons _ _ _ t₁ _ g₁ log₁ hp₁ h₁ =>
  obtain ⟨hg₁, hn₁⟩ := hn.tail
  subst hg₁
  simp only [ApplyGap.endAt] at hp₁
  obtain ⟨hfb, -, hV₁, hw₁, -⟩ := hp₁
  obtain ⟨t₂, l₂, l₂', rfl, hsH, h₂⟩ := h₁.split
  obtain ⟨hnH, hn₂⟩ := hn₁.of_append
  obtain ⟨t₃, l₃, l₃', rfl, hsS, h₃⟩ := h₂.split
  obtain ⟨hnS, hn₃⟩ := hn₂.of_append
  simp only [fixArgsRest, List.cons_append, List.nil_append] at h₃
  cases h₃ with
  | @cons _ _ _ t₄ _ g₄ log₄ hp₄ h₄ =>
  obtain ⟨hg₄, hn₄⟩ := hn₃.tail
  subst hg₄
  simp only [ApplyGap.endAt] at hp₄
  obtain ⟨t₅, l₅, l₅', rfl, hsN, h₅⟩ := h₄.split
  obtain ⟨hnN, hn₅⟩ := hn₄.of_append
  cases h₅ with
  | @cons _ _ _ t₆ _ g₆ log₆ hp₆ h₆ =>
  cases h₆
  obtain ⟨hg₆, -⟩ := hn₅.tail
  subst hg₆
  simp only [ApplyGap.endAt] at hp₆
  obtain ⟨-, -, hobjA, -, rfl⟩ := hp₆
  obtain ⟨eH1, eH2⟩ := ApplyStepsI.stores (ApplyStores.hdr _ _ _ _ _) hsH hnH
  obtain ⟨eN1, eN2⟩ := ApplyStepsI.stores (ApplyStores.slots _ _ _ _) hsN hnN
  have hr0 : s.g.V.heap r = Option.none := hfb.heap_none hext
  have hrf : r ≠ f := fun e => by rw [← e, hr0] at ho; cases ho
  -- the view with the block pending, its objects `s`'s
  have hVp : t₂.1 = { s.g.V with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending } := by
    rw [eH1, hV₁]
  have hobj4 : ∀ a o, t₂.1.heap a = some o →
      r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ a ∨ a + 4 ≤ r := fun a o ha => by
    rw [hVp] at ha
    have := hfb.2.2.2.1 a o ha; have := hext a o ha; omega
  have hout₂ : ∀ x, (x < r ∨ r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ x) → t₂.2 x = s.g.rd x :=
    fun x hx => by rw [eH2 x hx, hw₁ x hx]
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  have hlaid₂ : IncLaid A t₂.1 t₂.2 (slotIncs (!decide (hdr.rc = 1)) fixed) := by
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false]; exact fun _ h => by cases h
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar]
      rw [hVp]; exact hlaidS.pend hfb.2.2.2 hout₂
  obtain ⟨rdI, hinc, houtI⟩ := ApplyStepsI.slots hsS hnS hobj4 hlaid₂
  have hof₂ : t₂.1.heap f = some (hdr, .closure fn ar fixed) := by rw [hVp]; exact ho
  -- the release, from the bytes after the header's stores
  obtain ⟨rdR, hrel, houtR⟩ : ∃ rdR, ReleaseClosure f t₂.1 t₂.2 t₄.1 rdR ∧
      ∀ x, (x < r ∨ r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ x) → t₄.2 x = rdR x := by
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false, ↓reduceIte] at hinc hp₄
      obtain ⟨e1, e2⟩ := hinc.nil_eq
      have hfr := FreeObject.reframe (rdA := t₂.2) (p := r) (m := (fixArgsObj fn ar (fixed ++ args)).extent)
        (fun x hx => by rw [houtI x hx, e2])
        (show FreeObject f t₃.1 t₃.2 (.ok (t₄.1, t₄.2)) from hp₄)
      rw [e1] at hfr
      exact ⟨_, ⟨hdr, fn, ar, fixed, hof₂, by rw [iteT h1]; exact hfr⟩, fun x hx => by
        (try dsimp only); rw [iteF (by omega)]⟩
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar, Bool.false_eq_true,
        ↓reduceIte] at hinc hp₄
      have hobj4₃ : ∀ a o, t₃.1.heap a = some o →
          r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ a ∨ a + 4 ≤ r := fun a o ha => by
        rw [hinc.1] at ha
        obtain ⟨hd', b, h0, rfl⟩ := incHeap_some ha
        exact hobj4 a _ h0
      have hdec := DecRef.reframe (rdA := rdI) hobj4₃ (fun x hx => (houtI x hx).symm)
        (show DecRef f t₃.1 t₃.2 (.ok (t₄.1, t₄.2)) from hp₄)
      exact ⟨_, ⟨hdr, fn, ar, fixed, hof₂, by rw [iteF h1]; exact ⟨_, _, hinc, hdec⟩⟩, fun x hx => by
        (try dsimp only); rw [iteF (by omega)]⟩
  rw [hVp] at hrel
  let rd₁ : ByteReader := fun x =>
    if r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent then t₅.2 x else s.g.rd x
  have hrel' := ReleaseClosure.reframe (V := { s.g.V with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending }) (rdA := rd₁) (p := r) (m := (fixArgsObj fn ar (fixed ++ args)).extent)
    (fun a o ha => hfb.2.2.2.1 a o ha) hext
    (fun x hx => by
      show (if r ≤ x ∧ x < r + _ then t₅.2 x else s.g.rd x) = t₂.2 x
      rw [iteF (by omega), hout₂ x hx]) hrel
  obtain ⟨hnf, hno⟩ := Discipline.freshRefs hd hf1 hr0
  obtain ⟨U', hU', -, -, hrelA⟩ := ReleaseClosure.fromPending (R := fixArgsObj fn ar (fixed ++ args))
    hr0 hrf hnf hno hrel'
  refine ⟨hdr, fn, ar, fixed, ho, hfb, rd₁, fun x hx => by
      show (if r ≤ x ∧ x < r + _ then t₅.2 x else s.g.rd x) = s.g.rd x
      rw [iteF (by omega)],
    hobjA.frame fun x h1 h2 => by
      show (if r ≤ x ∧ x < r + _ then t₅.2 x else s.g.rd x) = t₅.2 x
      rw [iteT ⟨h1, h2⟩], ?_⟩
  simp only
  rw [eN1, hU', AllocView.publish_allocated]
  have e : (fun x => if r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent then rd₁ x
      else rdR x) = t₅.2 := funext fun x => by
    by_cases hx : r ≤ x ∧ x < r + (fixArgsObj fn ar (fixed ++ args)).extent
    · rw [iteT hx]; show (if r ≤ x ∧ x < r + _ then t₅.2 x else s.g.rd x) = t₅.2 x; rw [iteT hx]
    · rw [iteF hx, ← houtR x (by omega), eN2 x (by omega)]
  rw [e] at hrelA
  exact hrelA

/-- **`FixArgs` is its operations in order**, with no inner step, from
a reached state holding `f`: the grant with the closure's bytes there
(each store then one of the bytes already there), the release with the
block pending (`ReleaseClosure.toPending`, its increments one at a time
after their slots' stores), the new arguments' stores and the
adoption. -/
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
  obtain ⟨hnf, hno⟩ := Discipline.freshRefs hd hf1 hr0
  obtain ⟨U', rfl, -, hr', hag, hrel₁⟩ :=
    ReleaseClosure.toPending hr0 rfl hrf hfb.2.2.2 hext hnf hno hrc
  have hmx : (fixArgsObj fn ar (fixed ++ args)).extent ≤ mallocMax := by
    have hwf := hobj.2.1
    simp only [fixArgsObj, Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, har, hlt⟩ := hwf
    rw [hextR]; simp only [List.length_append] at hlt
    simp only [mallocMax, Layout.closureObjsOff]; omega
  obtain ⟨hcs, hH, hWf, hWa⟩ := hobj.fixArgs
  have hWa' : WordsAt rd' (r + Layout.closureObjsOff + 8 * fixed.length) args :=
    BytesAt.transfer hWa fun x h1 h2 => hag x (by omega) (by simp only [wordBytes_length] at h2; omega)
  let n := (fixArgsObj fn ar (fixed ++ args)).extent
  let Vp : AllocView := { s.g.V with pending := (r, n) :: s.g.V.pending }
  let Up : AllocView := { U' with pending := (r, n) :: U'.pending }
  have hpVp : (r, n) ∈ Vp.pending := List.mem_cons_self
  have hobj4 : ∀ a o, Vp.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r := fun a o ha => by
    have := hfb.2.2.2.1 a o ha; have := hext a o ha; omega
  -- the grant, the header's stores
  obtain ⟨lH, hnH, hsH⟩ := ApplyStepsI.ofStores (E := E) hpVp hH
  have hgrant : ApplyPrimI A E (.alloc r n) (s.g.V, s.g.rd) (Vp, rd₁) := ⟨hfb, hmx, rfl, hw, hcs⟩
  -- the slot loop and the release
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  obtain ⟨hdr', fn', ar', fixed', ho', hif⟩ := hrel₁
  have e : s.g.V.heap f = some (hdr', .closure fn' ar' fixed') := ho'
  rw [ho] at e; cases e
  have hbS : r + Layout.closureObjsOff + 8 * (0 + fixed.length) ≤ r + n := by
    simp only [n, hextR]; omega
  obtain ⟨lS, hnS, hsS⟩ : ∃ lS, ApplyPhaseLog.NoInner lS ∧
      ApplyStepsI A E (fixArgsSlotsProg r n (!decide (hdr.rc = 1)) 0 fixed ++
        [if decide (hdr.rc = 1) then ApplyPrim.free f else ApplyPrim.dec f]) (Vp, rd₁) lS (Up, rd') := by
    by_cases h1 : hdr.rc = 1
    · rw [iteT h1] at hif
      simp only [h1, decide_true, Bool.not_true, ↓reduceIte]
      obtain ⟨l, hn, hs⟩ := ApplyStepsI.ofSlots (E := E) (inc := false) (IncEach.nil Vp rd₁)
        (fun _ h => by cases h) hobj4 hpVp hbS hWf
      exact ⟨l ++ [([], (Up, rd'))], hn.append ApplyPhaseLog.NoInner.nil.cons,
        hs.append (.cons hif (.nil _))⟩
    · rw [iteF h1] at hif
      obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
      simp only [h1, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hl₁ : IncLaid A Vp rd₁ (slotIncs true fixed) := by
        rw [slotIncs_true fn ar]
        exact hlaidS.pend hfb.2.2.2 fun x hx => hw x hx
      obtain ⟨l, hn, hs⟩ := ApplyStepsI.ofSlots (E := E) (inc := true)
        (by rw [slotIncs_true fn ar]; exact hinc) hl₁ hobj4 hpVp hbS hWf
      exact ⟨l ++ [([], (Up, rd'))], hn.append ApplyPhaseLog.NoInner.nil.cons,
        hs.append (.cons hdec (.nil _))⟩
  -- the new arguments' stores
  obtain ⟨lN, hnN, hsN⟩ := ApplyStepsI.ofStores (E := E) (V := Up) (rd := rd') List.mem_cons_self
    (fixArgsSlotsProg_false_stores hWa' (by simp only [n, hextR]; omega))
  refine ⟨([], (Vp, rd₁)) :: (lH ++ (lS ++ (lN ++ [([], (U'.addObj r (fixArgsObj fn ar (fixed ++ args)), rd'))]))),
    (hnH.append (hnS.append (hnN.append ApplyPhaseLog.NoInner.nil.cons))).cons, _, _,
    ApplyPhaseProg.under_eq ho, rfl, by simp, ?_, fun _ _ _ h => by cases h⟩
  rw [fixArgsProg_eq]
  refine .cons hgrant (hsH.append ?_)
  have e' : fixArgsSlotsProg r n (!decide (hdr.rc = 1)) 0 fixed ++
      fixArgsRest f r (decide (hdr.rc = 1)) fn ar fixed args =
      (fixArgsSlotsProg r n (!decide (hdr.rc = 1)) 0 fixed ++
        [if decide (hdr.rc = 1) then ApplyPrim.free f else ApplyPrim.dec f]) ++
      (fixArgsSlotsProg r n false fixed.length args ++ [.adopt r (fixArgsObj fn ar (fixed ++ args))]) := by
    simp only [n, fixArgsRest, List.append_assoc]
  rw [e']
  refine (hsS.append (hsN.append (.cons ⟨List.mem_cons_self, hr', hobj.frame hag,
    ZeroPadded.of_not_ctor fun _ _ h => by simp [fixArgsObj] at h,
    by simp only [ApplyGap.endAt, Up, n, AllocView.publish_allocated]⟩ (.nil _))))

/-! ## `fix_args`'s post-states -/

/-- At a reached state, the call's tokens re-formed over unchanged token
lists are its tokens. -/
theorem ApplyReady.tokReform {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState}
    (hr : ApplyReady A Q hf u) :
    (fun b => (u.mineTok b ∨ b ∉ u.g.raw ++ u.g.resv) ∧ b ∈ u.g.raw ++ u.g.resv) = u.mineTok :=
  funext fun b => propext ⟨fun ⟨h, hm⟩ => h.resolve_right fun hn => hn hm,
    fun h => ⟨.inl h, hr.1.tokens.2 b (.inl h)⟩⟩

/-- A store's end, from a reached state: the state with its bytes. -/
theorem ApplyPrimPost.store_eq {Q : Nat → Prop} {hf : Nat → Nat} {r n p : Nat} {bs : List UInt8}
    {e u : RunState} {t : ApplySnap} (hP : ApplyPrimPost (.store r n p bs) e t u)
    (hr : ApplyReady A Q hf e) (hV : t.1 = e.g.V) :
    u = { e with g := { e.g with rd := t.2 } } := by
  subst hP; rw [hV, hr.tokReform]

/-- Stores' post-states, with no inner step: the state with other bytes. -/
theorem ApplyPostWalk.stores {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {r n : Nat}
    {K : RunState → Prop} :
    ∀ {ps : List ApplyPrim} {u : RunState} {log : ApplyPhaseLog} {t : ApplySnap}, ApplyStores r n ps →
      ApplyStepsI A E ps (u.g.V, u.g.rd) log t → ApplyPhaseLog.NoInner log →
      (∀ rd', ApplyReady A Q hf { u with g := { u.g with rd := rd' } } → t = (u.g.V, rd') →
        K { u with g := { u.g with rd := rd' } }) →
      ApplyReady A Q hf u → ApplyPostWalk A Q hf ps log u K
  | [], u, _, _, _, h, _, hK, hr => by cases h; exact hK u.g.rd hr rfl
  | _ :: _, u, _, _, hst, h, hn, hK, _ => by
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hrest =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      obtain ⟨q, bs, rfl⟩ := hst _ List.mem_cons_self
      simp only [ApplyGap.endAt] at hp
      obtain ⟨-, -, -, rfl⟩ := hp
      refine ⟨rfl, fun hr₀ u₁ hP hr₁ => ?_⟩
      obtain rfl := hP.store_eq hr₀ rfl
      exact ApplyPostWalk.stores hst.tail hrest hn' (fun rd' hr' ht => hK rd' hr' ht) hr₁

/-- The state a slot loop's operations leave, up to the bytes: its
increments' `ApplyIncsEnd`, from bytes those of `u` outside the block. -/
def ApplySlotsEnd (r n : Nat) (ws : List Nat) (u u' : RunState) : Prop :=
  ∃ rdA rdB, (∀ x, (x < r ∨ r + n ≤ x) → rdA x = u.g.rd x) ∧
    ApplyIncsEnd ws { u with g := { u.g with rd := rdA } } { u' with g := { u'.g with rd := rdB } }

theorem ApplyIncsEnd.reframe {r n : Nat} {ws : List Nat} {u u' : RunState} {rd : ByteReader}
    (h : ApplyIncsEnd ws u u') (hobj4 : ∀ a o, u.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r)
    (hagr : ∀ x, (x < r ∨ r + n ≤ x) → rd x = u.g.rd x) :
    ApplyIncsEnd ws { u with g := { u.g with rd := rd } }
      { u' with g := { u'.g with rd := fun x => if r ≤ x ∧ x < r + n then rd x else u'.g.rd x } } := by
  obtain ⟨hinc, rest⟩ := h
  exact ⟨hinc.reframe hobj4 hagr, rest⟩

theorem ApplySlotsEnd.nil (r n : Nat) (u : RunState) : ApplySlotsEnd r n [] u u :=
  ⟨u.g.rd, u.g.rd, fun _ _ => rfl, ApplyIncsEnd.refl u⟩

theorem ApplySlotsEnd.store {r n : Nat} {ws : List Nat} {u u' : RunState} {rd₁ : ByteReader}
    (hagr : ∀ x, (x < r ∨ r + n ≤ x) → rd₁ x = u.g.rd x)
    (h : ApplySlotsEnd r n ws { u with g := { u.g with rd := rd₁ } } u') : ApplySlotsEnd r n ws u u' := by
  obtain ⟨rdA, rdB, hA, hE⟩ := h
  exact ⟨rdA, rdB, fun x hx => (hA x hx).trans (hagr x hx), hE⟩

theorem ApplySlotsEnd.inc {r n w : Nat} {ws : List Nat} {u₁ u₂ u' : RunState} {t : ApplySnap}
    (hl : IncLaid A u₁.g.V u₁.g.rd (w :: ws))
    (hI : RcUpdate (fun rc => incRefN rc 1) w u₁.g.V u₁.g.rd t.1 t.2)
    (hP : ApplyPrimPost (.inc w) u₁ t u₂)
    (hobj4₂ : ∀ a o, u₂.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r)
    (h : ApplySlotsEnd r n ws u₂ u') : ApplySlotsEnd r n (w :: ws) u₁ u' := by
  obtain ⟨rdA, rdB, hA, hE⟩ := h
  have hE' := ApplyIncsEnd.reframe (rd := u₂.g.rd) hE hobj4₂ (fun x hx => (hA x hx).symm)
  exact ⟨u₁.g.rd, _, fun _ _ => rfl, ApplyIncsEnd.cons hl hI hP hE'⟩

/-- A slot loop's post-states, with no inner step, compose to
`ApplySlotsEnd`. -/
theorem ApplyPostWalk.slots {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {r n : Nat}
    {inc : Bool} {K : RunState → Prop} :
    ∀ {ws : List Nat} {i : Nat} {u : RunState} {log : ApplyPhaseLog} {t : ApplySnap},
      ApplyStepsI A E (fixArgsSlotsProg r n inc i ws) (u.g.V, u.g.rd) log t →
      ApplyPhaseLog.NoInner log →
      (∀ a o, u.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r) →
      IncLaid A u.g.V u.g.rd (slotIncs inc ws) →
      (∀ u', ApplyReady A Q hf u' → (u'.g.V, u'.g.rd) = t → ApplySlotsEnd r n (slotIncs inc ws) u u' →
        K u') →
      ApplyReady A Q hf u → ApplyPostWalk A Q hf (fixArgsSlotsProg r n inc i ws) log u K
  | [], _, u, _, _, h, _, _, _, hK, hr => by
    cases h; rw [slotIncs_nil] at hK; exact hK u hr rfl (ApplySlotsEnd.nil r n u)
  | w :: ws, i, u, log, t, h, hn, hobj4, hl, hK, _ => by
    simp only [fixArgsSlotsProg] at h ⊢
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hrest =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      simp only [ApplyGap.endAt] at hp
      obtain ⟨-, h1, h2, rfl⟩ := hp
      have hagr₁ : ∀ x, (x < r ∨ r + n ≤ x) →
          writeBytes u.g.rd (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w) x = u.g.rd x :=
        fun x hx => writeBytes_writesOnly _ _ _ x (by simp only [leBytes_length] at h2 ⊢; omega)
      refine ⟨rfl, fun hr₀ u₁ hP hr₁ => ?_⟩
      obtain rfl := hP.store_eq hr₀ rfl
      rw [slotIncs_cons] at hl hK
      by_cases hiw : inc = true ∧ ¬ IsScalar w
      · rw [iteT hiw, List.singleton_append] at hrest hl hK ⊢
        cases hrest with
        | @cons _ _ _ t₂ _ g₂ log₂ hp₂ hrest₂ =>
          obtain ⟨hg₂, hn₂⟩ := hn'.tail
          subst hg₂
          change RcUpdate (fun rc => incRefN rc 1) w _ _ t₂.1 t₂.2 at hp₂
          have hl₁ : IncLaid A u.g.V (writeBytes u.g.rd (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w))
              (w :: slotIncs inc ws) := hl.reframe hobj4 hagr₁
          refine ⟨rfl, fun _ u₂ hP₂ hr₂ => ?_⟩
          have hu₂ : (u₂.g.V, u₂.g.rd) = t₂ := by rw [hP₂]
          have hobj4₂ : ∀ a o, u₂.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r := fun a o ha => by
            rw [hP₂] at ha
            obtain ⟨o₀, h0⟩ := RcUpdate.heap_some hp₂ ha
            exact hobj4 a o₀ h0
          have hl₂ : IncLaid A u₂.g.V u₂.g.rd (slotIncs inc ws) := by
            have := hl₁.step hp₂; rw [hP₂]; exact this
          exact ApplyPostWalk.slots (by rw [hu₂]; exact hrest₂) hn₂ hobj4₂ hl₂
            (fun u' hr' ht hend => hK u' hr' ht
              (ApplySlotsEnd.store hagr₁ (ApplySlotsEnd.inc hl₁ hp₂ hP₂ hobj4₂ hend))) hr₂
      · rw [iteF hiw, List.nil_append] at hrest hl hK ⊢
        exact ApplyPostWalk.slots hrest hn' hobj4 (hl.reframe hobj4 hagr₁)
          (fun u' hr' ht hend => hK u' hr' ht (ApplySlotsEnd.store hagr₁ hend)) hr₁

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
    (h : ApplyStepsI A E (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args) (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hK : ∀ u, ApplyEnd A Q hf s f args r t.1 t.2 (ReleaseSkips s.g.V.heap (t.1.heap.erase r) f) u → K u) :
    ApplyPostWalk A Q hf (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args) log s K := by
  have hd := hr.1
  have hl := hr.2.1
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  have hR : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q =
      argRefs fixed q + argRefs args q := fun q => by
    rw [fixArgsObj_refs_count, argRefs_append]
  have hcl := closure_refs_count_eq fn ar fixed
  rw [fixArgsProg_eq] at h ⊢
  cases h with
  | @cons _ _ _ t₁ _ g₁ log₁ hp₁ h₁ =>
  obtain ⟨hg₁, hn₁⟩ := hn.tail
  subst hg₁
  simp only [ApplyGap.endAt] at hp₁
  obtain ⟨hfb, -, hV₁, hw₁, -⟩ := hp₁
  obtain ⟨t₂, l₂, l₂', rfl, hsH, h₂⟩ := h₁.split
  obtain ⟨hnH, hn₂⟩ := hn₁.of_append
  obtain ⟨t₃, l₃, l₃', rfl, hsS, h₃⟩ := h₂.split
  obtain ⟨hnS, hn₃⟩ := hn₂.of_append
  simp only [fixArgsRest, List.cons_append, List.nil_append] at h₃ ⊢
  cases h₃ with
  | @cons _ _ _ t₄ _ g₄ log₄ hp₄ h₄ =>
  obtain ⟨hg₄, hn₄⟩ := hn₃.tail
  subst hg₄
  obtain ⟨t₅, l₅, l₅', rfl, hsN, h₅⟩ := h₄.split
  obtain ⟨hnN, hn₅⟩ := hn₄.of_append
  cases h₅ with
  | @cons _ _ _ t₆ _ g₆ log₆ hp₆ h₆ =>
  cases h₆
  obtain ⟨hg₆, -⟩ := hn₅.tail
  subst hg₆
  simp only [ApplyGap.endAt] at hp₆
  obtain ⟨-, hr₆, -, -, rfl⟩ := hp₆
  obtain ⟨-, eH2⟩ := ApplyStepsI.stores (ApplyStores.hdr _ _ _ _ _) hsH hnH
  have hrs : ¬ IsScalar r := fun hsc => by
    have := hfb.2.2.1.2.1; unfold IsScalar at hsc; omega
  have hnot : (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∉ s.g.raw ++ s.g.resv := fun hm => by
    have := hfb.1; have := hfb.2.2.2.2.1 _ (hr.2.2.1.2.1 _ hm); simp at this; omega
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  -- the grant
  refine ⟨rfl, fun _ u₁ hP₁ hr₁ => ?_⟩
  obtain ⟨-, rfl⟩ := hP₁
  -- the header's stores
  refine ApplyPostWalk.append (ApplyPostWalk.stores (ApplyStores.hdr _ _ _ _ _) hsH hnH
    (fun rd₂ hr₂ ht₂ => fun _ => ?_) hr₁) hr₁
  subst ht₂
  have hout₂ : ∀ x, (x < r ∨ r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ x) → rd₂ x = s.g.rd x :=
    fun x hx => (eH2 x hx).trans (hw₁ x hx)
  have hobj4 : ∀ a o, t₁.1.heap a = some o →
      r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ a ∨ a + 4 ≤ r := fun a o ha => by
    rw [hV₁] at ha
    have := hfb.2.2.2.1 a o ha; have := hext a o ha; omega
  have hlaid₂ : IncLaid A t₁.1 rd₂ (slotIncs (!decide (hdr.rc = 1)) fixed) := by
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false]; exact fun _ h => by cases h
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar]
      rw [hV₁]; exact hlaidS.pend hfb.2.2.2 hout₂
  -- the fixed arguments' loop
  refine ApplyPostWalk.append (ApplyPostWalk.slots hsS hnS hobj4 hlaid₂
    (fun u₃ hr₃ ht₃ hend => fun _ => ?_) hr₂) hr₂
  -- the release of `f`'s reference
  refine ⟨rfl, fun _ u₄ hP₄ hr₄ => ?_⟩
  obtain ⟨rdA, rdB, -, hE⟩ := hend
  obtain ⟨hinc, hh, hL, hm, hD', hdl, hraw, hrv, hmk, hpd, hmt, hft⟩ := hE
  have hu₄ : u₄.g.V = t₄.1 ∧ u₄.g.rd = t₄.2 ∧
      (∀ q, u₄.g.held q = s.g.held q + argRefs fixed q - single f q) ∧
      (∀ q, u₄.mine q = s.mine q + argRefs fixed q - single f q) ∧
      (∃ Kr, ReleaseSkips s.g.V.heap t₄.1.heap f Kr ∧ u₄.g.L = s.g.L ++ Kr) ∧
      u₄.g.D = s.g.D ∧ u₄.g.dels = s.g.dels ∧
      u₄.g.raw = (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw ∧ u₄.g.resv = s.g.resv ∧
      u₄.g.marks = s.g.marks ∧ u₄.g.pend = s.g.pend ∧
      u₄.mineTok = (fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧
        b ∈ (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw ++ s.g.resv) ∧
      u₄.hfTok = s.hfTok := by
    obtain ⟨⟨V₃, rd₃, held₃, L₃, D₃, dels₃, raw₃, resv₃, marks₃, pend₃⟩, mine₃, mt₃, hft₃⟩ := u₃
    dsimp only at hinc hh hL hm hD' hdl hraw hrv hmk hpd hmt hft
    subst hD' hdl hraw hrv hmk hpd hmt hft
    have hH₃ : V₃.heap = s.g.V.heap.incEach (slotIncs (!decide (hdr.rc = 1)) fixed) := by
      rw [hinc.1, hV₁]; rfl
    have hof₃ : ∀ o, V₃.heap f = some o → o.2 = .closure fn ar fixed := fun o h => by
      rw [hH₃] at h
      obtain ⟨o₀, h0, rfl⟩ := LeanHeap.incEach_some h
      rw [ho] at h0; cases h0; rfl
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false, ↓reduceIte, List.count_nil,
        Nat.add_zero] at hP₄ hh hm hL hH₃
      obtain ⟨o, ho', rfl⟩ := hP₄
      have e : o = (hdr, .closure fn ar fixed) := by
        rw [hH₃] at ho'
        simp only [LeanHeap.incEach, List.count_nil, ho, Option.map_some, Option.some.injEq] at ho'
        rw [← ho']; rfl
      subst e
      refine ⟨rfl, rfl, fun q => by simp only; rw [hh, hcl], fun q => by simp only; rw [hm, hcl],
        ⟨[], ⟨_, ho, fun _ => rfl, fun h => absurd h1 h⟩, by simp only; rw [hL]; simp [incEachList]⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar, Bool.false_eq_true,
        ↓reduceIte] at hP₄ hh hm hL hH₃
      obtain ⟨L₂, hS, rfl⟩ := hP₄
      refine ⟨rfl, rfl, fun q => by simp only; rw [hh, hcl], fun q => by simp only; rw [hm, hcl],
        ⟨incEachList s.g.V.heap (ObjBody.closure fn ar fixed).refs ++ L₂,
          ⟨_, ho, fun h => absurd h h1, fun _ => ⟨L₂, rfl, by rw [← hH₃]; exact hS⟩⟩,
          by simp only; rw [hL, hV₁, List.append_assoc]⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hV₄, hrd₄, hh₄, hm₄, ⟨Kr, hKr, hL₄⟩, hD₄, hdl₄, hraw₄, hrv₄, hmk₄, hpd₄, hmt₄, hft₄⟩ := hu₄
  have ht₄ : t₄ = (u₄.g.V, u₄.g.rd) := by rw [hV₄, hrd₄]
  rw [ht₄] at hsN
  -- the new arguments' stores
  refine ApplyPostWalk.append (ApplyPostWalk.stores (ApplyStores.slots _ _ _ _) hsN hnN
    (fun rd₅ hr₅ ht₅ => fun _ => ?_) hr₄) hr₄
  subst ht₅
  -- the adoption
  refine ⟨rfl, fun _ u₆ hP₆ hr₆' => ?_⟩
  subst hP₆
  obtain ⟨⟨V₄, rd₄, held₄, L₄, D₄, dels₄, raw₄, resv₄, marks₄, pend₄⟩, mine₄, mt₄, hft₄'⟩ := u₄
  dsimp only at hV₄ hh₄ hm₄ hL₄ hD₄ hdl₄ hraw₄ hrv₄ hmk₄ hpd₄ hmt₄ hft₄ hr₆ hKr
  subst hD₄ hdl₄ hraw₄ hrv₄ hmk₄ hpd₄ hmt₄ hft₄ hL₄
  refine hK _ ⟨hr₆'.1, hr₆'.2.1, hr₆'.2.2.1, hr₆'.2.2.2, rfl, rfl, fun q => ?_, rfl, fun q => ?_,
    ⟨Kr, ?_, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · have := hargs q
    simp only [hR, hm₄]
    rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
    by_cases e : q = r
    · subst e; simp only [single_self, ↓reduceIte]; omega
    · simp only [e, ↓reduceIte, single_ne e]; omega
  · have := hargs q; have := hd.held_ge q
    simp only [hR, hh₄]
    rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
    by_cases e : q = r
    · subst e; simp only [single_self, ↓reduceIte]; omega
    · simp only [e, ↓reduceIte, single_ne e]; omega
  · have hH : (V₄.publish r (fixArgsObj fn ar (fixed ++ args))).heap.erase r = V₄.heap := by
      funext c
      by_cases e : c = r
      · subst e; simp [LeanHeap.erase, hr₆]
      · simp [LeanHeap.erase, AllocView.publish, e]
    rw [hH, hV₄]; exact hKr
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

/-- Stores' domains: none, the state with other bytes, outside the block
those before. -/
theorem ApplyDomWalk.stores {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {r n : Nat}
    {K : RunState → Prop} :
    ∀ {ps : List ApplyPrim} {u : RunState}, ApplyStores r n ps →
      (∀ rd', (∀ x, (x < r ∨ r + n ≤ x) → rd' x = u.g.rd x) →
        ApplyReady A Q hf { u with g := { u.g with rd := rd' } } → K { u with g := { u.g with rd := rd' } }) →
      ApplyDomWalk A Q₀ Q hf E ps u K
  | [], u, _, hK => fun hr => hK u.g.rd (fun _ _ => rfl) hr
  | _ :: _, u, hst, hK => fun hr t hp => by
    obtain ⟨q, bs, rfl⟩ := hst _ List.mem_cons_self
    obtain ⟨-, h1, h2, rfl⟩ := hp
    refine ⟨trivial, fun u₁ hP _ => ?_⟩
    obtain rfl := hP.store_eq hr rfl
    exact ApplyDomWalk.stores hst.tail fun rd' hagr hr' => hK rd' (fun x hx => (hagr x hx).trans
      (writeBytes_writesOnly _ _ _ x (by omega))) hr'

/-- A slot loop's domains: a protected object's count at most 0 at the
start stays so; the end `ApplySlotsEnd`. -/
theorem ApplyDomWalk.slots {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {r n : Nat}
    {inc : Bool} {K : RunState → Prop} :
    ∀ {ws : List Nat} {i : Nat} {u : RunState},
      (∀ a o, u.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r) →
      IncLaid A u.g.V u.g.rd (slotIncs inc ws) →
      (∀ w ∈ slotIncs inc ws, Q₀ w → ∀ o, u.g.V.heap w = some o → o.1.rc ≤ 0) →
      (∀ u', ApplyReady A Q hf u' → ApplySlotsEnd r n (slotIncs inc ws) u u' → K u') →
      ApplyDomWalk A Q₀ Q hf E (fixArgsSlotsProg r n inc i ws) u K
  | [], _, u, _, _, _, hK => fun hr => by
    rw [slotIncs_nil] at hK; exact hK u hr (ApplySlotsEnd.nil r n u)
  | w :: ws, i, u, hobj4, hl, hQ, hK => by
    simp only [fixArgsSlotsProg]
    intro hr₀ t₁ hp₁
    obtain ⟨-, h1, h2, rfl⟩ := hp₁
    have hagr₁ : ∀ x, (x < r ∨ r + n ≤ x) →
        writeBytes u.g.rd (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w) x = u.g.rd x :=
      fun x hx => writeBytes_writesOnly _ _ _ x (by simp only [leBytes_length] at h2 ⊢; omega)
    refine ⟨trivial, fun u₁ hP _ => ?_⟩
    obtain rfl := hP.store_eq hr₀ rfl
    rw [slotIncs_cons] at hl hQ hK
    by_cases hiw : inc = true ∧ ¬ IsScalar w
    · rw [iteT hiw, List.singleton_append] at hl hQ hK ⊢
      have hl₁ : IncLaid A u.g.V (writeBytes u.g.rd (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w))
          (w :: slotIncs inc ws) := hl.reframe hobj4 hagr₁
      intro _ t₂ hp₂
      change RcUpdate (fun rc => incRefN rc 1) w u.g.V
        (writeBytes u.g.rd (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w)) t₂.1 t₂.2 at hp₂
      refine ⟨hQ w List.mem_cons_self, fun u₂ hP₂ _ => ?_⟩
      have hobj4₂ : ∀ a o, u₂.g.V.heap a = some o → r + n ≤ a ∨ a + 4 ≤ r := fun a o ha => by
        rw [hP₂] at ha
        obtain ⟨o₀, h0⟩ := RcUpdate.heap_some hp₂ ha
        exact hobj4 a o₀ h0
      have hl₂ : IncLaid A u₂.g.V u₂.g.rd (slotIncs inc ws) := by
        have := hl₁.step hp₂; rw [hP₂]; exact this
      refine ApplyDomWalk.slots hobj4₂ hl₂ (fun w' hw' hq o' ho' => ?_)
        fun u' hr' hend => hK u' hr' (ApplySlotsEnd.store hagr₁ (ApplySlotsEnd.inc hl₁ hp₂ hP₂ hobj4₂ hend))
      obtain ⟨o, ho, hV, -, -⟩ := hp₂
      rw [hP₂] at ho'; simp only at ho'; rw [hV] at ho'
      simp only [LeanHeap.setRc] at ho'
      split at ho'
      · rename_i e; subst e
        rw [ho] at ho'; cases ho'
        obtain ⟨⟨o₂, ho₂, -, hrr, -⟩, -⟩ := hl₁ w' List.mem_cons_self
        rw [ho] at ho₂; cases ho₂
        exact incRefN_one_nonpos hrr (hQ w' List.mem_cons_self hq o ho)
      · exact hQ w' (List.mem_cons_of_mem _ hw') hq o' ho'
    · rw [iteF hiw, List.nil_append] at hl hQ hK ⊢
      exact ApplyDomWalk.slots hobj4 (hl.reframe hobj4 hagr₁) hQ
        fun u' hr' hend => hK u' hr' (ApplySlotsEnd.store hagr₁ hend)

/-- **`fix_args`'s domains**, from A3d-3a's (`ApplyDomI`'s `fix_args`
arm: the release's, `ReleaseDom`, the grant, stores and adoption asking
none), with no inner step: the increments' after their slots' stores,
the release of `f`'s reference after the loop; the end `ApplyEnd`, on
each of the phase's logs. -/
theorem ApplyDomWalk.under {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f r : Nat} {args : List Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {K : RunState → Prop}
    (hfs : ¬ IsScalar f) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hRD : ReleaseDom Q₀ s.g f hdr fn ar fixed)
    (hK : ∀ log t, ApplyStepsI A E (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args)
      (s.g.V, s.g.rd) log t → ApplyPhaseLog.NoInner log →
      ∀ u, ApplyEnd A Q hf s f args r t.1 t.2 (ReleaseSkips s.g.V.heap (t.1.heap.erase r) f) u → K u) :
    ApplyDomWalk A Q₀ Q hf E (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args) s K := by
  refine ApplyDomWalk.of_ready fun hr => ApplyDomWalk.of_post ?_ fun log t hs hn =>
    ApplyPostWalk.under hr hfs ho hargs hs hn (hK log t hs hn)
  have hd := hr.1
  have hl := hr.2.1
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  have hlaidS : IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  rw [fixArgsProg_eq]
  intro _ t₁ hp₁
  obtain ⟨hfb, -, hV₁, hw₁, -⟩ := hp₁
  refine ⟨trivial, fun u₁ hP₁ _ => ?_⟩
  obtain ⟨-, rfl⟩ := hP₁
  refine ApplyDomWalk.append (ApplyDomWalk.stores (ApplyStores.hdr _ _ _ _ _) fun rd₂ hagr₂ _ => ?_)
  have hout₂ : ∀ x, (x < r ∨ r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ x) → rd₂ x = s.g.rd x :=
    fun x hx => (hagr₂ x hx).trans (hw₁ x hx)
  have hobj4 : ∀ a o, t₁.1.heap a = some o →
      r + (fixArgsObj fn ar (fixed ++ args)).extent ≤ a ∨ a + 4 ≤ r := fun a o ha => by
    rw [hV₁] at ha
    have := hfb.2.2.2.1 a o ha; have := hext a o ha; omega
  have hlaid₂ : IncLaid A t₁.1 rd₂ (slotIncs (!decide (hdr.rc = 1)) fixed) := by
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false]; exact fun _ h => by cases h
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar]
      rw [hV₁]; exact hlaidS.pend hfb.2.2.2 hout₂
  have hQ₂ : ∀ w ∈ slotIncs (!decide (hdr.rc = 1)) fixed, Q₀ w → ∀ o, t₁.1.heap w = some o →
      o.1.rc ≤ 0 := by
    by_cases h1 : hdr.rc = 1
    · simp only [h1, decide_true, Bool.not_true, slotIncs_false]; exact fun _ h => by cases h
    · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar]
      rw [hV₁]; exact (hRD.2 h1).1
  refine ApplyDomWalk.append (ApplyDomWalk.slots hobj4 hlaid₂ hQ₂ fun u₃ _ hend => ?_)
  -- the release of `f`'s reference
  simp only [fixArgsRest, List.cons_append, List.nil_append]
  intro _ t₄ _
  obtain ⟨rdA, rdB, -, hE⟩ := hend
  obtain ⟨hinc, -, hL, -⟩ := hE
  dsimp only at hinc hL
  have hH₃ : u₃.g.V.heap = s.g.V.heap.incEach (slotIncs (!decide (hdr.rc = 1)) fixed) := by
    rw [hinc.1, hV₁]; rfl
  have hB₃ : u₃.g.V.blocks = s.g.V.blocks := by rw [hinc.1, hV₁]
  refine ⟨?_, fun u₄ _ _ => ApplyDomWalk.append (ApplyDomWalk.stores (ApplyStores.slots _ _ _ _)
    fun _ _ _ => fun _ _ _ => ⟨trivial, fun _ _ _ _ => trivial⟩)⟩
  by_cases h1 : hdr.rc = 1
  · simp only [h1, decide_true, Bool.not_true, slotIncs_false, ↓reduceIte] at hH₃ hL ⊢
    intro o ho'
    have e : o = (hdr, .closure fn ar fixed) := by
      rw [hH₃] at ho'
      simp only [LeanHeap.incEach, List.count_nil, ho, Option.map_some, Option.some.injEq] at ho'
      rw [← ho']; rfl
    subst e
    have hH' : u₃.g.V.heap = s.g.V.heap := by
      rw [hH₃]; funext c; simp only [LeanHeap.incEach, List.count_nil]; cases s.g.V.heap c <;> rfl
    have hL' : u₃.g.L = s.g.L := by rw [hL]; simp [incEachList]
    exact (hRD.congr hH' hB₃ hL').1 h1
  · simp only [h1, decide_false, Bool.not_false, slotIncs_true fn ar, Bool.false_eq_true,
      ↓reduceIte] at hH₃ ⊢
    obtain ⟨hQw, hQf', hfx⟩ := hRD.2 h1
    exact ReleaseDom.dropDom hd hl hf1 ho hQw hQf' hfx hH₃ hB₃

end LeanObjectModel
