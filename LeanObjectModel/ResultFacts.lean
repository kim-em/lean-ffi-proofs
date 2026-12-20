/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CopyFacts

/-!
# The RC discipline for results (milestone 3)

`RCBalanced` with `produced`, for the milestone 3 contracts that produce
references (PLAN.md, milestone 3: small `Nat` and `Option` results,
`lean_inc` of borrowed children):
- `incRefN_countStep`: `lean_inc_ref_n(o, n)` moves a count by `n`, on
  every path (the inline one, `lean_inc_ref_huge_n`'s, a single-threaded
  overflow into the stuck range, and the increments a sticky or frozen
  count skips, which still produce their references);
- `IncRefN.rcBalanced`, `Inc.rcBalanced`, `IncEach.rcBalanced`: an
  increment produces the references it adds, consumes none and changes
  no shape;
- `AllocView.WF.ctorResult_rcBalanced`: a constructor result
  (`lean_alloc_ctor`, its fields written, published) produces the
  reference to it and consumes the references its fields hold;
- `ctorResult_of_inc_rcBalanced`: when each field is first incremented
  (`lean_inc` of a borrowed child, `IncEach`), the constructor result
  only produces its own reference.
-/

@[expose] public section

namespace LeanObjectModel

/-- Prove a `CountStep` between the kinds of two counts by cases on both. -/
local macro "count_step" rc:term "," rc':term : tactic =>
  `(tactic| (rcases rcKind_cases $rc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    rcases rcKind_cases $rc' with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;>
    simp only [e, e', CountStep, Layout.rcStickyDrop, Layout.rcSticky, Layout.rcStuckSt,
      Layout.intMin, Layout.rcIncMax] at * <;> omega))

/-! ## Counts -/

/-- `lean_inc_ref_huge_n`'s thread-shared loop leaves a stuck count. -/
theorem incRefHugeMt_of_not {rc : Int} {n : Nat} (h : ¬ isUnstuckMt rc = true) :
    incRefHugeMt rc n = rc := by
  rw [incRefHugeMt]; simp [h]

/-- `lean_inc_ref_huge_n`'s thread-shared loop, from an unstuck count:
it subtracts `n` unless it reaches `LEAN_RC_STICKY`, where it stops,
less than one chunk below it. -/
theorem incRefHugeMt_bound {rc : Int} {n : Nat} (hu : isUnstuckMt rc = true) :
    Layout.rcSticky - Layout.rcIncMax < incRefHugeMt rc n ∧ incRefHugeMt rc n ≤ rc ∧
      (incRefHugeMt rc n = rc - n ∨ incRefHugeMt rc n ≤ Layout.rcSticky) := by
  induction n using Nat.strongRecOn generalizing rc with
  | _ n ih =>
    have hu' := hu
    simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu'
    rw [incRefHugeMt]
    split
    · next hc =>
      have hn : 0 < n := hc.1
      have hw : wrap32 (rc - (min n Layout.rcIncMax : Nat)) = rc - (min n Layout.rcIncMax : Nat) := by
        simp only [wrap32, Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at hu' ⊢; omega
      simp only [hw]
      by_cases hu2 : isUnstuckMt (rc - (min n Layout.rcIncMax : Nat)) = true
      · obtain ⟨h1, h2, h3⟩ := ih (n - min n Layout.rcIncMax)
          (by simp only [Layout.rcIncMax]; omega) hu2
        refine ⟨h1, by omega, ?_⟩
        rcases h3 with h3 | h3
        · left; rw [h3]; simp only [Layout.rcIncMax] at *; omega
        · exact .inr h3
      · rw [incRefHugeMt_of_not hu2]
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, not_and] at hu2
        simp only [Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at hu' hu2 ⊢
        omega
    · next hc =>
      have hn : n = 0 := by
        refine Classical.byContradiction fun h => hc ⟨by omega, hu⟩
      subst hn
      simp only [Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at hu' ⊢
      omega

/-- `lean_inc_ref_n(o, n)` moves a count by `n`, on every path: a
tracked count exactly, or into its saturated range; a persistent,
frozen or stuck count not at all (a skipped increment still produces
its references). -/
theorem incRefN_countStep {rc : Int} (hr : RcRange rc) (n : Nat) :
    CountStep (rcKind rc) (rcKind (incRefN rc n)) n := by
  simp only [RcRange, Layout.intMin, Layout.intMax] at hr
  unfold incRefN
  split
  · unfold incRefHugeN
    split
    · split
      · count_step rc, Layout.rcStuckSt
      · next h0 h1 =>
        simp only [Layout.intMax] at h1
        count_step rc, rc + (n : Int)
    · next h0 =>
      by_cases hu : isUnstuckMt rc = true
      · obtain ⟨h1, h2, h3⟩ := incRefHugeMt_bound (n := n) hu
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
        rcases h3 with h3 | h3
        · rw [h3]; count_step rc, rc - (n : Int)
        · count_step rc, incRefHugeMt rc n
      · rw [incRefHugeMt_of_not hu]
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, not_and] at hu
        count_step rc, rc
  · next hn =>
    simp only [Layout.rcIncMax] at hn
    split
    · next h0 =>
      by_cases hm : rc + n ≤ 2 ^ 31 - 1
      · have : wrap32 (rc + n) = rc + n := by simp only [wrap32]; omega
        rw [this]; count_step rc, rc + (n : Int)
      · have : wrap32 (rc + n) = rc + n - 2 ^ 32 := by simp only [wrap32]; omega
        rw [this]; count_step rc, rc + (n : Int) - 2 ^ 32
    · split
      · next h0 hu =>
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
        have : wrap32 (rc - n) = rc - n := by
          simp only [wrap32]; simp only [Layout.rcSticky, Layout.intMin] at hu; omega
        rw [this]; count_step rc, rc - (n : Int)
      · next h0 hu =>
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, not_and] at hu
        count_step rc, rc

/-! ## Increments -/

/-- `lean_inc_ref_n(a, n)` is balanced, producing `n` references to `a`
and consuming none; it changes no shape and nothing but `a`. -/
theorem IncRefN.rcBalanced {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a n : Nat}
    (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h : IncRefN a n V rd (.ok (V', rd'))) :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if c = a then n else 0) ∧
      Reshape V.heap V'.heap [] [] ∧ FrameOK V.heap V'.heap (· = a) := by
  obtain ⟨o, ho, rfl, -, -⟩ := h
  have hr := Obj.rcRange (hV.1.objAt ho).2.1
  refine ⟨rcBalanced_of_reshape hS hV.1.2.1 (Reshape.ofShape (setRc_shape _ _ _))
    (fun c o₁ o₂ h1 h2 => ?_) (by simp) (by simp), Reshape.ofShape (setRc_shape _ _ _),
    fun c hc => .inl ?_⟩
  · simp only [LeanHeap.setRc] at h2
    split at h2
    · subst c; rw [ho] at h1 h2; cases h1; simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      simpa [edgesFrom] using incRefN_countStep hr n
    · next hc => rw [h1] at h2; cases h2; simpa [edgesFrom, hc] using countStep_refl (rcKind o₁.1.rc)
  · simp only [LeanHeap.setRc, show ¬ c = a from hc, ite_false]

/-- `lean_inc(w)` is balanced, producing one reference to `w` when it is
an object (nothing for a tagged scalar). -/
theorem Inc.rcBalanced {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {w : Nat}
    (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h : Inc w V rd (.ok (V', rd'))) :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if c = w ∧ ¬ IsScalar w then 1 else 0) ∧
      Reshape V.heap V'.heap [] [] ∧ FrameOK V.heap V'.heap (· = w) := by
  simp only [Inc] at h
  split at h
  · next hs =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rcBalanced_of_reshape hS hV.1.2.1 (Reshape.ofShape fun _ => rfl)
      (fun c o₁ o₂ h1 h2 => ?_) (by simp) (by simp), Reshape.ofShape fun _ => rfl,
      frameOK_refl _ _⟩
    rw [h1] at h2; cases h2
    simpa [edgesFrom, hs] using countStep_refl (rcKind o₁.1.rc)
  · next hs =>
    have e : (fun c => if c = w ∧ ¬ IsScalar w then 1 else 0) = fun c => if c = w then 1 else 0 :=
      funext fun c => by simp [hs]
    rw [e]
    exact IncRefN.rcBalanced (n := 1) hV hS h

/-- `lean_inc` of each of the references `ws` (`IncEach`) is balanced,
producing them, and changes no shape. -/
theorem IncEach.rcBalanced {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h : IncEach ws V rd V' rd') :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => ws.count c) ∧
      Reshape V.heap V'.heap [] [] := by
  obtain ⟨rfl, -, -⟩ := h
  have hsh : ∀ c, ((V.heap c).map fun o => (o.1.tag, o.1.other, o.2.refs)) =
      (((V.heap c).map fun o => (({ o.1 with rc := incIter o.1.rc (ws.count c) } : ObjHdr), o.2)).map
        fun o => (o.1.tag, o.1.other, o.2.refs)) := fun c => by cases V.heap c <;> rfl
  refine ⟨rcBalanced_of_reshape hS hV.1.2.1 (Reshape.ofShape hsh) (fun c o₁ o₂ h1 h2 => ?_)
    (by simp) (by simp), Reshape.ofShape hsh⟩
  simp only [h1, Option.map_some, Option.some.injEq] at h2; subst h2
  simpa [edgesFrom] using (incIter_countStep (Obj.rcRange (hV.1.objAt h1).2.1) (ws.count c)).1

/-! ## Constructor results -/

/-- The block `lean_alloc_ctor` hands out holds no object. -/
theorem AllocCtor.fresh {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {p tag n ssz : Nat}
    (hV : V.WF rd) (ha : AllocCtor E tag n ssz V rd (.ok (p, V', rd'))) :
    V.heap p = none ∧ V'.heap = V.heap := by
  obtain ⟨⟨hpos, -, -, ⟨hap, -⟩, rfl, -⟩, -⟩ := ha
  refine ⟨?_, rfl⟩
  cases h : V.heap p with
  | none => rfl
  | some o =>
    have := hap p o h
    have := Obj.extent_ge (hV.1.objAt h).2.1
    omega

/-- The references of a constructor whose fields are tagged scalars or
objects of the heap do not include an address with no object. -/
theorem ctorObj_count_eq_zero {H : LeanHeap} {tag p : Nat} {fields : List Nat}
    (hfs : ∀ f ∈ fields, IsScalar f ∨ H.Live f) (hp : H p = none) :
    (ctorObj tag fields).2.refs.count p = 0 := by
  refine List.count_eq_zero.mpr fun hm => ?_
  simp only [ctorObj, ObjBody.refs, ObjBody.fields, List.mem_filter] at hm
  have h2 := hm.2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
  rcases hfs p hm.1 with h | h
  · exact h2 h
  · simp [LeanHeap.Live, hp] at h

/-- A constructor result (`lean_alloc_ctor(tag, n, 0)`, its fields
written, then published, as in `AllocView.WF.ctorResult`) is balanced:
it produces the reference to the new object and consumes the references
its fields hold, which move into it. -/
theorem AllocView.WF.ctorResult_rcBalanced {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {p tag : Nat} {fields : List Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (ha : AllocCtor E tag fields.length 0 V rd (.ok (p, V', rd')))
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCBalanced V.heap (V'.publish p (ctorObj tag fields)).heap
        (fun c => (ctorObj tag fields).2.refs.count c) (single p) ∧
      Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] := by
  obtain ⟨hp, hV'⟩ := AllocCtor.fresh hV ha
  have hH : ∀ c, (V'.publish p (ctorObj tag fields)).heap c =
      if c = p then some (ctorObj tag fields) else V.heap c := fun c => by
    simp only [AllocView.publish, hV']
  have hcount := ctorObj_count_eq_zero (tag := tag) hfs hp
  have hE : ∀ c, edgesFrom (V'.publish p (ctorObj tag fields)).heap [p] c =
      (ctorObj tag fields).2.refs.count c := fun c => by simp [edgesFrom, hH]
  have hR : Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] :=
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp [hp], by simp [hH],
      fun c _ hc => by
        simp only [List.mem_singleton] at hc
        rw [hH]; simp only [hc, ite_false]⟩
  refine ⟨rcBalanced_of_reshape hS hV.1.2.1 hR (fun c o₁ o₂ h1 h2 => ?_) (by simp)
    (fun c hc => ?_), hR⟩
  · have hcp : c ≠ p := fun e => by subst e; rw [hp] at h1; cases h1
    rw [hH] at h2; simp only [hcp, ite_false, h1, Option.some.injEq] at h2; subst h2
    rw [hE, edgesFrom_nil, single_ne hcp]
    simpa using countStep_refl (rcKind o₁.1.rc)
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨ctorObj tag fields, by simp [hH], ?_, hcount⟩
    rw [hE, hcount, single_self]; simp [ctorObj, rcKind]

/-- A constructor result whose fields are borrowed children, each
incremented first (`lean_inc`, as `IncEach`), then `lean_alloc_ctor`, the
fields written and the object published: balanced, producing only the
reference to the new object, and consuming nothing. -/
theorem ctorResult_of_inc_rcBalanced {E : RuntimeEnv} {V V₁ V' : AllocView}
    {rd rd₁ rd' : ByteReader} {ext : Nat → Nat} {p tag : Nat} {fields : List Nat}
    (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hinc : IncEach (ctorObj tag fields).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E tag fields.length 0 V₁ rd₁ (.ok (p, V', rd')))
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCBalanced V.heap (V'.publish p (ctorObj tag fields)).heap (fun _ => 0) (single p) ∧
      Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] := by
  have hV₁ := hV.incEach hinc
  obtain ⟨hp₁, hV'⟩ := AllocCtor.fresh hV₁ ha
  obtain ⟨rfl, -, -⟩ := hinc
  have hp : V.heap p = none := by
    cases h : V.heap p with
    | none => rfl
    | some o => simp [h] at hp₁
  have hH : ∀ c, (V'.publish p (ctorObj tag fields)).heap c =
      if c = p then some (ctorObj tag fields) else (V.heap c).map fun o =>
        (({ o.1 with rc := incIter o.1.rc ((ctorObj tag fields).2.refs.count c) } : ObjHdr), o.2) := fun c => by
    simp only [AllocView.publish, hV']
  have hcount := ctorObj_count_eq_zero (tag := tag) hfs hp
  have hE : ∀ c, edgesFrom (V'.publish p (ctorObj tag fields)).heap [p] c =
      (ctorObj tag fields).2.refs.count c := fun c => by
    simp [edgesFrom, hH]
  have hR : Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] :=
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp [hp], by simp [hH],
      fun c _ hc => by
        simp only [List.mem_singleton] at hc
        rw [hH]; simp only [hc, ite_false]
        cases V.heap c <;> rfl⟩
  refine ⟨rcBalanced_of_reshape hS hV.1.2.1 hR (fun c o₁ o₂ h1 h2 => ?_) (by simp)
    (fun c hc => ?_), hR⟩
  · have hcp : c ≠ p := fun e => by subst e; rw [hp] at h1; cases h1
    rw [hH] at h2; simp only [hcp, ite_false, h1, Option.map_some, Option.some.injEq] at h2
    subst h2
    rw [hE, edgesFrom_nil, single_ne hcp]
    simpa using (incIter_countStep (Obj.rcRange (hV.1.objAt h1).2.1)
      ((ctorObj tag fields).2.refs.count c)).1
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨ctorObj tag fields, by simp [hH], ?_, rfl⟩
    rw [hE, hcount]; simp [ctorObj, rcKind]

end LeanObjectModel
