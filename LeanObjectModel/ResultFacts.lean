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
- `incRefN_countStep`: `lean_inc_ref_n(o, n)` accounts for `n` added
  references on every path (`CountStep` by `n`). A tracked count moves
  by exactly `n` (the inline path, and `lean_inc_ref_huge_n`'s), unless
  it saturates: a single-threaded count past `INT_MAX` into the stuck
  range, a multi-threaded one into the sticky-drop band (where
  increments still run) or to `LEAN_RC_STICKY` (fully frozen). On a
  persistent, frozen or stuck count the modelled increment leaves the
  count unchanged (the runtime skips the write), and the skipped
  increment still produces its references (PLAN.md, *RC discipline*).
  `CountStep` relates count kinds: within a saturated band it does not
  say which value the count has;
- `IncRefN.rcBalanced`, `Inc.rcBalanced`, `IncEach.rcBalanced`: an
  increment of live objects produces the references it adds, consumes
  none and keeps every object's shape (`SameShape`, so every local
  representation survives it). These, and the constructor balances
  below, need only a consistent view (which gives a finite support,
  `Encodes.support`), not sound counts, so they also apply to a state
  with an edge still awaiting its increment;
- `AllocView.WF.ctorResult_rcBalanced`: a constructor result
  (`lean_alloc_ctor`, its fields written, published) is balanced,
  producing the reference to it and consuming the references its fields
  hold, and keeps the shape of every object of the input. That is count
  arithmetic only: that the caller held those references is
  `AllocView.WF.ctorResult_rcSoundMT`'s premise, under which the counts
  stay sound (and `AllocView.WF.ctorResult_rcSound`, for milestone 3's
  `RCSound`, which bounds only single-threaded counts);
- `ctorResult_of_inc_rcBalanced`: when each field is first incremented
  (`lean_inc` of a borrowed child, `IncEach`), the constructor result
  only produces its own reference, and the counts stay sound
  (`ctorResult_of_inc_rcSoundMT`, `ctorResult_of_inc_rcSound`);
- `RCSound.of_rcBalanced`: `RCSound` survives a balanced step, as
  `RCSoundMT.of_rcBalanced` does.
-/
@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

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

/-- `lean_inc_ref_n(o, n)` accounts for `n` added references, on every
path: a tracked count moves by exactly `n` or into its saturated range;
a persistent, frozen or stuck count is left unchanged (a skipped
increment still produces its references). -/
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

/-- Sound counts give a finite support. -/
theorem RCSoundMT.support {H : LeanHeap} {ext : Nat → Nat} (hS : RCSoundMT H ext) :
    ∃ S, Support H S :=
  let ⟨S, hS, _⟩ := hS; ⟨S, hS⟩

/-- An encoded heap has a finite support: every object is at an address
below `addrSpace`. -/
theorem Encodes.support {H : LeanHeap} {rd : ByteReader} (hE : Encodes A H rd) :
    ∃ S, Support H S := by
  refine ⟨List.range addrSpace, List.nodup_range, fun a ha => ?_⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
  have hok := (hE.objAt ho).1
  have := Obj.extent_ge (hE.objAt ho).2.1
  exact List.mem_range.mpr (by have := hok.2.2; have := A.top_le; simp only [addrSpace]; omega)

/-- `RCBalanced` for a step that frees and creates nothing, from a finite
support alone: each count moves by the produced references less the
consumed ones. -/
theorem rcBalanced_of_reshape_nil {H H' : LeanHeap} {consumed produced : Nat → Nat}
    (hSup : ∃ S, Support H S) (hR : Reshape H H' [] [])
    (hsurv : ∀ c o o', H c = some o → H' c = some o' →
      CountStep (rcKind o.1.rc) (rcKind o'.1.rc) ((produced c : Int) - consumed c)) :
    RCBalanced H H' consumed produced := by
  obtain ⟨S, hS⟩ := hSup
  have hlive : ∀ c, (H c).isSome ↔ (H' c).isSome := fun c => by
    have := hR.keep c (by simp) (by simp)
    cases h1 : H c <;> cases h2 : H' c <;> simp_all
  have hS' : Support H' S := ⟨hS.1, fun c hc => hS.2 c ((hlive c).mpr hc)⟩
  refine ⟨S, S, hS, hS', fun a o o' h h' => ?_, fun a o h h' => ?_, fun a o' h h' => ?_⟩
  · have hk := hR.keep a (by simp) (by simp)
    rw [h, h'] at hk; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    refine ⟨hk.1.symm, hk.2.1.symm, ?_⟩
    rw [hR.edges_eq hS hS' a]
    have e : ((edgesFrom H S a : Nat) : Int) - edgesFrom H S a - consumed a + produced a =
      (produced a : Int) - consumed a := by omega
    rw [e]; exact hsurv a o o' h h'
  · have := (hlive a).mp (by simp [h]); rw [h'] at this; cases this
  · have := (hlive a).mpr (by simp [h']); rw [h] at this; cases this

/-- `lean_inc_ref_n(a, n)` is balanced, producing `n` references to `a`
and consuming none; it keeps every object's shape and changes nothing
but `a`. -/
theorem IncRefN.rcBalanced {V V' : AllocView} {rd rd' : ByteReader} {a n : Nat}
    (hV : V.WF A rd) (h : IncRefN a n V rd (.ok (V', rd'))) :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if c = a then n else 0) ∧
      (∀ c, SameShape V.heap V'.heap c) ∧ Reshape V.heap V'.heap [] [] ∧
      FrameOK V.heap V'.heap (· = a) := by
  obtain ⟨o, ho, rfl, -, -⟩ := h
  have hr := Obj.rcRange (hV.1.objAt ho).2.1
  refine ⟨rcBalanced_of_reshape_nil hV.1.support (Reshape.ofShape (setRc_shape _ _ _))
    (fun c o₁ o₂ h1 h2 => ?_), setRc_sameShape _ _ _, Reshape.ofShape (setRc_shape _ _ _),
    fun c hc => .inl ?_⟩
  · simp only [LeanHeap.setRc] at h2
    split at h2
    · subst c; rw [ho] at h1 h2; cases h1; simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      simpa using incRefN_countStep hr n
    · next hc => rw [h1] at h2; cases h2; simpa [hc] using countStep_refl (rcKind o₁.1.rc)
  · simp only [LeanHeap.setRc, show ¬ c = a from hc, ite_false]

/-- `lean_inc(w)` is balanced, producing one reference to `w` when it is
an object (nothing for a tagged scalar), and keeps every object's
shape. -/
theorem Inc.rcBalanced {V V' : AllocView} {rd rd' : ByteReader} {w : Nat}
    (hV : V.WF A rd) (h : Inc w V rd (.ok (V', rd'))) :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if c = w ∧ ¬ IsScalar w then 1 else 0) ∧
      (∀ c, SameShape V.heap V'.heap c) ∧ Reshape V.heap V'.heap [] [] ∧
      FrameOK V.heap V'.heap (· = w) := by
  simp only [Inc] at h
  split at h
  · next hs =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rcBalanced_of_reshape_nil hV.1.support (Reshape.ofShape fun _ => rfl)
      (fun c o₁ o₂ h1 h2 => ?_), fun _ => rfl, Reshape.ofShape fun _ => rfl, frameOK_refl _ _⟩
    rw [h1] at h2; cases h2
    simpa [hs] using countStep_refl (rcKind o₁.1.rc)
  · next hs =>
    have e : (fun c => if c = w ∧ ¬ IsScalar w then 1 else 0) = fun c => if c = w then 1 else 0 :=
      funext fun c => by simp [hs]
    rw [e]
    exact IncRefN.rcBalanced (n := 1) hV h

/-- `lean_inc` of each of the references `ws` (`IncEach`) is balanced,
producing those to live objects (a word of `ws` with no object is not
incremented), and keeps every object's shape. -/
theorem IncEach.rcBalanced {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hV : V.WF A rd) (h : IncEach ws V rd V' rd') :
    RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if (V.heap c).isSome then ws.count c else 0) ∧
      (∀ c, SameShape V.heap V'.heap c) ∧ Reshape V.heap V'.heap [] [] := by
  obtain ⟨rfl, -, -⟩ := h
  have hsh : ∀ c, ((V.heap c).map fun o => (o.1.tag, o.1.other, o.2.refs)) =
      (((V.heap c).map fun o => (({ o.1 with rc := incIter o.1.rc (ws.count c) } : ObjHdr), o.2)).map
        fun o => (o.1.tag, o.1.other, o.2.refs)) := fun c => by cases V.heap c <;> rfl
  refine ⟨rcBalanced_of_reshape_nil hV.1.support (Reshape.ofShape hsh) (fun c o₁ o₂ h1 h2 => ?_),
    fun c => by unfold SameShape; rcases hc : V.heap c with _ | o <;> simp [hc],
    Reshape.ofShape hsh⟩
  simp only [h1, Option.map_some, Option.some.injEq] at h2; subst h2
  simpa [h1] using (incIter_countStep (Obj.rcRange (hV.1.objAt h1).2.1) (ws.count c)).1

/-! ## Constructor results -/

/-- `RCBalanced` for a step that frees nothing and creates the objects
`N`, from a finite support alone (`rcBalanced_of_reshape` without its
freed objects, whose bound is all that needs sound counts). -/
theorem rcBalanced_of_reshape_new {H H' : LeanHeap} {consumed produced : Nat → Nat}
    {N : List Nat} (hSup : ∃ S, Support H S) (hcl : H.Closed) (hR : Reshape H H' [] N)
    (hsurv : ∀ c o o', H c = some o → H' c = some o' →
      CountStep (rcKind o.1.rc) (rcKind o'.1.rc)
        ((edgesFrom H' N c : Int) - consumed c + produced c))
    (hnew : ∀ c ∈ N, ∃ o', H' c = some o' ∧
      rcKind o'.1.rc = .st (edgesFrom H' N c + produced c) ∧ consumed c = 0) :
    RCBalanced H H' consumed produced := by
  obtain ⟨S, hS⟩ := hSup
  let R := S.filter fun b => (H b).isSome
  have hRlive : ∀ c ∈ R, (H c).isSome := fun c hc => by
    simpa [R] using (List.mem_filter.mp hc).2
  have hE : ∀ a, edgesFrom H S a = edgesFrom H R a := fun a => (edgesFrom_filter_live H S a).symm
  have hRN : ∀ c ∈ R, c ∉ N := fun c hc hn => by
    have := hRlive c hc; rw [hR.newFresh c hn] at this; cases this
  have hkeepR : ∀ c ∈ R, ((H c).map fun o => o.2.refs) = ((H' c).map fun o => o.2.refs) :=
    fun c hc => by
      have hk := hR.keep c (by simp) (hRN c hc)
      cases h1 : H c <;> cases h2 : H' c <;> simp_all
  have hE' : ∀ a, edgesFrom H' (R ++ N) a = edgesFrom H R a + edgesFrom H' N a := fun a => by
    rw [edgesFrom_append, edgesFrom_congr hkeepR]
  have hSup' : Support H' (R ++ N) := by
    refine ⟨List.nodup_append.mpr ⟨hS.1.filter _, hR.newNodup, fun x hx y hy hxy => ?_⟩,
      fun c hc => ?_⟩
    · subst hxy; exact hRN x hx hy
    · by_cases hn : c ∈ N
      · exact List.mem_append_right _ hn
      · have hk := hR.keep c (by simp) hn
        refine List.mem_append_left _ ?_
        simp only [R, List.mem_filter]
        cases h1 : H c <;> cases h2 : H' c <;> simp_all
        exact hS.2 c (by simp [h1])
  refine ⟨S, R ++ N, hS, hSup', fun a o o' h h' => ?_, fun a o h h' => ?_, fun a o' h h' => ?_⟩
  · have hn : a ∉ N := fun hn => by rw [hR.newFresh a hn] at h; cases h
    have hk := hR.keep a (by simp) hn
    rw [h, h'] at hk
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    refine ⟨hk.1.symm, hk.2.1.symm, ?_⟩
    have := hsurv a o o' h h'
    rw [hE', hE]
    have e : ((edgesFrom H R a + edgesFrom H' N a : Nat) : Int) - (edgesFrom H R a : Nat) -
        consumed a + produced a = (edgesFrom H' N a : Int) - consumed a + produced a := by omega
    rw [e]; exact this
  · have hn : a ∉ N := fun hn => by rw [hR.newFresh a hn] at h; cases h
    have hk := hR.keep a (by simp) hn; rw [h, h'] at hk; cases hk
  · have hn : a ∈ N := by
      refine Classical.byContradiction fun hn => ?_
      have hk := hR.keep a (by simp) hn; rw [h, h'] at hk; cases hk
    obtain ⟨o₁, h₁, hk, hc0⟩ := hnew a hn
    rw [h'] at h₁; cases h₁
    refine ⟨?_, hc0⟩
    rw [hk, hE', edgesFrom_eq_zero_of_closed hcl h R, Nat.zero_add]

/-- The block `lean_alloc_ctor` hands out, for arguments in its domain,
holds no object. -/
theorem AllocCtor.fresh {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {p tag n ssz : Nat}
    (hV : V.WF A rd) (ha : AllocCtor E tag n ssz V rd (.ok (p, V', rd')))
    (hpre : AllocCtorPre tag n ssz) :
    V.heap p = none ∧ V'.heap = V.heap := by
  obtain ⟨⟨hpos, -, -, ⟨hap, -⟩, rfl, -⟩, -⟩ := ha hpre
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
its fields hold, which move into it. This is count arithmetic: that the
caller held the consumed references is the premise of
`AllocView.WF.ctorResult_rcSoundMT`. -/
theorem AllocView.WF.ctorResult_rcBalanced {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {p tag : Nat} {fields : List Nat} (hV : V.WF A rd)
    (ha : AllocCtor E tag fields.length 0 V rd (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCBalanced V.heap (V'.publish p (ctorObj tag fields)).heap
        (fun c => (ctorObj tag fields).2.refs.count c) (single p) ∧
      (∀ c, V.heap.Live c → SameShape V.heap (V'.publish p (ctorObj tag fields)).heap c) ∧
      Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] := by
  obtain ⟨hp, hV'⟩ := AllocCtor.fresh hV ha ⟨htag, hn, Nat.zero_le _⟩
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
  refine ⟨rcBalanced_of_reshape_new hV.1.support hV.1.2.1 hR (fun c o₁ o₂ h1 h2 => ?_)
    (fun c hc => ?_), fun c hc => ?_, hR⟩
  · have hcp : c ≠ p := fun e => by subst e; rw [hp] at h1; cases h1
    rw [hH] at h2; simp only [hcp, ite_false, h1, Option.some.injEq] at h2; subst h2
    rw [hE, single_ne hcp]
    simpa using countStep_refl (rcKind o₁.1.rc)
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨ctorObj tag fields, by simp [hH], ?_, hcount⟩
    rw [hE, hcount, single_self]; simp [ctorObj, rcKind]
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.Live, hp] at hc
    unfold SameShape; rw [hH]; simp only [hcp, ite_false]

/-- A constructor result whose fields are borrowed children, each
incremented first (`lean_inc`, as `IncEach`), then `lean_alloc_ctor`, the
fields written and the object published: balanced, producing only the
reference to the new object, and consuming nothing. -/
theorem ctorResult_of_inc_rcBalanced {E : RuntimeEnv A} {V V₁ V' : AllocView}
    {rd rd₁ rd' : ByteReader} {p tag : Nat} {fields : List Nat}
    (hV : V.WF A rd)
    (hinc : IncEach (ctorObj tag fields).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E tag fields.length 0 V₁ rd₁ (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCBalanced V.heap (V'.publish p (ctorObj tag fields)).heap (fun _ => 0) (single p) ∧
      (∀ c, V.heap.Live c → SameShape V.heap (V'.publish p (ctorObj tag fields)).heap c) ∧
      Reshape V.heap (V'.publish p (ctorObj tag fields)).heap [] [p] := by
  have hV₁ := hV.incEach hinc
  obtain ⟨hp₁, hV'⟩ := AllocCtor.fresh hV₁ ha ⟨htag, hn, Nat.zero_le _⟩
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
  refine ⟨rcBalanced_of_reshape_new hV.1.support hV.1.2.1 hR (fun c o₁ o₂ h1 h2 => ?_)
    (fun c hc => ?_), fun c hc => ?_, hR⟩
  · have hcp : c ≠ p := fun e => by subst e; rw [hp] at h1; cases h1
    rw [hH] at h2; simp only [hcp, ite_false, h1, Option.map_some, Option.some.injEq] at h2
    subst h2
    rw [hE, single_ne hcp]
    simpa using (incIter_countStep (Obj.rcRange (hV.1.objAt h1).2.1)
      ((ctorObj tag fields).2.refs.count c)).1
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨ctorObj tag fields, by simp [hH], ?_, rfl⟩
    rw [hE, hcount]; simp [ctorObj, rcKind]
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.Live, hp] at hc
    unfold SameShape; rw [hH]; simp only [hcp, ite_false]
    rcases h : V.heap c with _ | o <;> simp

/-- A constructor result whose fields' references the caller held (and
passes into it) keeps the counts sound: the references held outside
the heap lose the fields' and gain the result's. -/
theorem AllocView.WF.ctorResult_rcSoundMT {E : RuntimeEnv A} {V V' : AllocView}
    {rd rd' : ByteReader} {ext : Nat → Nat} {p tag : Nat} {fields : List Nat} (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (ha : AllocCtor E tag fields.length 0 V rd (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f)
    (hown : ∀ c, (ctorObj tag fields).2.refs.count c ≤ ext c) :
    RCSoundMT (V'.publish p (ctorObj tag fields)).heap fun c =>
      (if V.heap c = none then 0 else ext c - (ctorObj tag fields).2.refs.count c) + single p c :=
  RCSoundMT.of_rcBalanced hS (hV.ctorResult_rcBalanced ha htag hn hfs).1 hown

/-- A constructor result whose fields are borrowed children, each
incremented first, keeps the counts sound: the references held outside
the heap gain only the result's. -/
theorem ctorResult_of_inc_rcSoundMT {E : RuntimeEnv A} {V V₁ V' : AllocView}
    {rd rd₁ rd' : ByteReader} {ext : Nat → Nat} {p tag : Nat} {fields : List Nat}
    (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hinc : IncEach (ctorObj tag fields).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E tag fields.length 0 V₁ rd₁ (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCSoundMT (V'.publish p (ctorObj tag fields)).heap fun c =>
      (if V.heap c = none then 0 else ext c) + single p c := by
  have := RCSoundMT.of_rcBalanced hS (ctorResult_of_inc_rcBalanced hV hinc ha htag hn hfs).1
    (fun _ => Nat.zero_le _)
  simpa using this

/-! ## `RCSound` across a balanced step -/

/-- A count step that ends single-threaded starts single-threaded, and
moves exactly. -/
theorem CountStep.st {k : RcKind} {d : Int} {n' : Nat} (h : CountStep k (.st n') d) :
    ∃ n, k = .st n ∧ (n' : Int) = n + d := by
  cases k <;> simp_all [CountStep]

/-- `RCSound` (milestone 3's form, on single-threaded counts) survives a
balanced step: the references held outside the heap lose the consumed
ones and gain the produced ones. -/
theorem RCSound.of_rcBalanced {H H' : LeanHeap} {ext consumed produced : Nat → Nat}
    (hS : RCSound H ext) (hB : RCBalanced H H' consumed produced)
    (hc : ∀ x, consumed x ≤ ext x) :
    RCSound H' (fun x => (if H x = none then 0 else ext x - consumed x) + produced x) := by
  obtain ⟨T, hT, hb⟩ := hS
  obtain ⟨S, S', hS, hS', hsurv, -, hnew⟩ := hB
  refine ⟨S', hS', fun a o' n h' hn => ?_⟩
  cases h : H a with
  | none =>
    obtain ⟨hk, -⟩ := hnew a o' h h'
    rw [hk] at hn; cases hn
    simp only [h, ite_true]; omega
  | some o =>
    obtain ⟨-, -, hk⟩ := hsurv a o o' h h'
    rw [hn] at hk
    obtain ⟨m, hm, he⟩ := hk.st
    have := hb a o m h hm
    rw [edgesFrom_support hT hS] at this
    have := hc a
    simp only [h, reduceCtorEq, ite_false]
    omega

/-- `AllocView.WF.ctorResult_rcSoundMT` for `RCSound`. -/
theorem AllocView.WF.ctorResult_rcSound {E : RuntimeEnv A} {V V' : AllocView}
    {rd rd' : ByteReader} {ext : Nat → Nat} {p tag : Nat} {fields : List Nat} (hV : V.WF A rd)
    (hS : RCSound V.heap ext) (ha : AllocCtor E tag fields.length 0 V rd (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f)
    (hown : ∀ c, (ctorObj tag fields).2.refs.count c ≤ ext c) :
    RCSound (V'.publish p (ctorObj tag fields)).heap fun c =>
      (if V.heap c = none then 0 else ext c - (ctorObj tag fields).2.refs.count c) + single p c :=
  RCSound.of_rcBalanced hS (hV.ctorResult_rcBalanced ha htag hn hfs).1 hown

/-- `ctorResult_of_inc_rcSoundMT` for `RCSound`. -/
theorem ctorResult_of_inc_rcSound {E : RuntimeEnv A} {V V₁ V' : AllocView}
    {rd rd₁ rd' : ByteReader} {ext : Nat → Nat} {p tag : Nat} {fields : List Nat}
    (hV : V.WF A rd) (hS : RCSound V.heap ext)
    (hinc : IncEach (ctorObj tag fields).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E tag fields.length 0 V₁ rd₁ (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hfs : ∀ f ∈ fields, IsScalar f ∨ V.heap.Live f) :
    RCSound (V'.publish p (ctorObj tag fields)).heap fun c =>
      (if V.heap c = none then 0 else ext c) + single p c := by
  have := RCSound.of_rcBalanced hS (ctorResult_of_inc_rcBalanced hV hinc ha htag hn hfs).1
    (fun _ => Nat.zero_le _)
  simpa using this

end LeanObjectModel
