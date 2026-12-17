/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.RuntimeFacts
public import LeanFFICore.Balance

/-!
# Facts about the deletion, free and copy contracts

Under `RCSoundMT`, with the caller holding the dropped reference:
- a deletion frees exactly objects whose counts are their references
  from the freed objects (and the root's dropped one), so nothing that
  survives refers to a freed object; it is `RCBalanced` with the root's
  reference consumed, and frames everything outside the root's reach;
- every drop (`DropBy decRef`, so `lean_dec_ref`, `lean_dec`, and
  `lean_dec_ref_cold` in its domain) keeps `AllocView.WF`;
- a free with the right to free keeps `AllocView.WF`;
- the scalar-array and string copies keep `AllocView.WF` and are
  `RCBalanced`, consuming the argument and producing the copy.
-/

@[expose] public section

namespace LeanFFI

/-- The references one argument consumes: one to `a`. -/
def single (a : Nat) : Nat → Nat := fun c => if c = a then 1 else 0

@[simp] theorem single_self (a : Nat) : single a a = 1 := by simp [single]

theorem single_ne {a c : Nat} (h : c ≠ a) : single a c = 0 := by simp [single, h]

/-! ## Edges -/

theorem edgesFrom_take_le (H : LeanHeap) (F : List Nat) (i a : Nat) :
    edgesFrom H (F.take i) a ≤ edgesFrom H F a := by
  have := edgesFrom_append H (F.take i) (F.drop i) a
  rw [List.take_append_drop] at this; omega

/-- An object of the support that refers to `a` counts. -/
theorem edgesFrom_pos_of_mem {H : LeanHeap} {S : List Nat} {b a : Nat} {o : Obj}
    (hb : b ∈ S) (h : H b = some o) (ha : a ∈ o.2.refs) : 0 < edgesFrom H S a := by
  induction S with
  | nil => cases hb
  | cons c S ih =>
    rw [edgesFrom_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [h]; simp only [Option.map_some, Option.getD_some]
      have := List.count_pos_iff.mpr ha; omega
    · have := ih hb; omega

/-- The count depends only on the objects' reference counts to `a`. -/
theorem edgesFrom_congr_count {H H' : LeanHeap} {A : List Nat} {a : Nat}
    (h : ∀ b ∈ A, ((H b).map fun o => o.2.refs.count a).getD 0 =
      ((H' b).map fun o => o.2.refs.count a).getD 0) :
    edgesFrom H A a = edgesFrom H' A a := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [edgesFrom_cons, edgesFrom_cons, h b (by simp), ih fun c hc => h c (by simp [hc])]

/-! ## Counts -/

theorem decRefCold_eq_decRef {rc : Int} (h : rc = 1 ∨ rc < 0) : decRefCold rc = decRef rc := by
  unfold decRef
  rcases h with rfl | h
  · decide
  · simp only [show ¬ (1 < rc) by omega, show rc ≠ 0 by omega, ite_false, ne_eq,
      not_false_eq_true, ite_true]

theorem countStep_refl (k : RcKind) : CountStep k k 0 := by
  cases k <;> simp [CountStep]

theorem Obj.rcRange {o : Obj} (h : o.WF) : RcRange o.1.rc := by
  obtain ⟨hd, b⟩ := o; simp only [Obj.WF] at h; exact ⟨h.1, h.2.1⟩

/-! ## Deletions -/

section Deletion

variable {H H' : LeanHeap} {a : Nat} {F : List Nat}

theorem Deletion.mem_live (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) : ∃ o, H c = some o := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨o, ho, -⟩ := hD.order i hi
  exact ⟨o, ho⟩

theorem Deletion.root_mem (hD : Deletion H a F H') : a ∈ F := by
  have := hD.head
  cases F with
  | nil => cases this
  | cons b F => simp at this; simp [this]

/-- Each freed object's count is tracked and at most its references from
the freed objects, plus the root's dropped reference. -/
theorem Deletion.count_le (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) :
    ∃ o n, H c = some o ∧ (rcKind o.1.rc).logical = some n ∧
      n ≤ edgesFrom H F c + single a c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨o, ho, hd⟩ := hD.order i hi
  obtain ⟨n, hn, hle⟩ := decN_eq_none_iff.mp hd
  refine ⟨o, n, ho, hn, ?_⟩
  have := edgesFrom_take_le H F i F[i]
  simp only [single]; split <;> simp_all <;> omega

/-- Every freed object is in the deletion closure of the root's dropped
reference. -/
theorem Deletion.closure (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) :
    DeletionClosure H (single a) c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  clear hc
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hr : F[i] = a
    · rw [hr]; exact .root (by simp)
    · obtain ⟨o, ho, hd⟩ := hD.order i hi
      obtain ⟨n, hn, hle⟩ := decN_eq_none_iff.mp hd
      have hpos : 0 < n := by
        rcases rcKind_logical_iff.mp hn with h | h <;> omega
      simp only [hr, ite_false, Nat.add_zero] at hle
      obtain ⟨b, hb, ob, hob, href⟩ := edgesFrom_pos (show 0 < edgesFrom H (F.take i) F[i] by omega)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      simp only [List.length_take] at hj
      have := ih j (by omega) (by omega)
      rw [List.getElem_take] at hob
      exact .child this hob href

/-- Every freed object is reachable from the root. -/
theorem Deletion.reachable (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) :
    Reachable H (· = a) c := by
  have hdc := hD.closure hc
  clear hc
  induction hdc with
  | root h =>
    rename_i x
    by_cases hx : x = a
    · exact .root hx
    · simp [single, hx] at h
  | child _ hb hr ih => exact .edge ih hb hr

/-- A deletion under `RCSoundMT`, with the caller holding the dropped
reference, is balanced: the root's reference is consumed. -/
theorem Deletion.rcBalanced {rd : ByteReader} {ext : Nat → Nat} (hE : Encodes H rd)
    (hS : RCSoundMT H ext) (hext : 1 ≤ ext a) (hD : Deletion H a F H') :
    RCBalanced H H' (single a) (fun _ => 0) := by
  have haF := hD.root_mem
  refine rcBalanced_of_reshape hS hE.2.1 ⟨hD.nodup, List.nodup_nil,
    fun c hc => by obtain ⟨o, ho⟩ := hD.mem_live hc; simp [ho], hD.freed, by simp, by simp,
    fun c hc _ => ?_⟩ (fun c o o' h h' => ?_) (fun c hc => ?_) (by simp)
  · cases h : H c with
    | none => rw [hD.absent c h]
    | some o =>
      obtain ⟨rc', -, h'⟩ := hD.survivors c o h hc
      rw [h']; simp
  · have hc : c ∉ F := fun hc => by rw [hD.freed c hc] at h'; cases h'
    have hca : c ≠ a := fun e => hc (e ▸ haF)
    obtain ⟨rc', hd, h''⟩ := hD.survivors c o h hc
    rw [h'] at h''; cases h''
    have := (decN_countStep (Obj.rcRange (hE.objAt h).2.1) hd).1
    simp only [edgesFrom_nil, single_ne hca]
    simpa using this
  · obtain ⟨o, n, ho, hn, hle⟩ := hD.count_le hc
    refine ⟨o, n, ho, hn, hle, ?_, hD.closure hc, by simp [edgesFrom], rfl⟩
    simp only [single]; split
    · subst_vars; exact hext
    · exact Nat.zero_le _

/-- A deletion changes nothing outside the root's reach: such an object
has no reference from a freed one, so it keeps its count. -/
theorem Deletion.frame (hD : Deletion H a F H') : FrameOK H H' (Reachable H (· = a)) := by
  intro c hc
  cases h : H c with
  | none => exact .inl (hD.absent c h)
  | some o =>
    have hcF : c ∉ F := fun hm => hc (hD.reachable hm)
    obtain ⟨rc', hd, h'⟩ := hD.survivors c o h hcF
    have h0 : edgesFrom H F c = 0 := by
      rcases Nat.eq_zero_or_pos (edgesFrom H F c) with h0 | h0
      · exact h0
      · obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos h0
        exact absurd (.edge (hD.reachable hb) hob hr) hc
    rw [h0] at hd; cases hd
    exact .inl (by rw [h'])

/-- Nothing that survives a deletion refers to a freed object. -/
theorem Deletion.no_dangling {rd : ByteReader} {ext : Nat → Nat} (hE : Encodes H rd)
    (hS : RCSoundMT H ext) (hext : 1 ≤ ext a) (hD : Deletion H a F H') {c r : Nat} {o' : Obj}
    (hc : H' c = some o') (hr : r ∈ o'.2.refs) : r ∉ F := fun hrF => by
  obtain ⟨S, S', -, hS', -, hfree, -⟩ := hD.rcBalanced hE hS hext
  obtain ⟨o, ho⟩ := hD.mem_live hrF
  obtain ⟨-, -, h0, -⟩ := hfree r o ho (hD.freed r hrF)
  have := edgesFrom_pos_of_mem (hS'.2 c (by simp [hc])) hc hr
  omega

end Deletion

/-! ## Consistency of the view -/

/-- A deletion under `RCSoundMT`, with the caller holding the dropped
reference, keeps the view consistent. -/
theorem AllocView.WF.deletion {V : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a : Nat} {F : List Nat} {H' : LeanHeap} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (hD : Deletion V.heap a F H') (hB : DeletionBytes V.heap H' F rd rd') :
    ({ V with heap := H', blocks := V.blocks.filter fun c => c ∉ F } : AllocView).WF rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive⟩ := hV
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
  -- the bytes outside the freed objects and the changed counts of others
  have hagree : ∀ c hd b, V.heap c = some (hd, b) → c ∉ F → ∀ x, c ≤ x →
      x < c + Obj.extent (hd, b) →
      (∀ d od od', V.heap d = some od → H' d = some od' → od'.1.rc ≠ od.1.rc → d ≠ c) →
      rd' x = rd x := by
    intro c hd b h hc x h1 h2 hne
    refine hB.1 x (fun d hd' od hod => ?_) (fun d od od' hod hod' hrc => ?_)
    · have hdc : d ≠ c := fun e => hc (e ▸ hd')
      rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
    · have hdc := hne d od od' hod hod' hrc
      have := Obj.extent_ge (hE.objAt hod).2.1
      rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h' => ?_, fun c o' h' r hr => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd.filter _, fun c hc => ?_⟩
  · obtain ⟨hd, b, rc', h, hc, hdec, rfl⟩ := surv c o' h'
    have hoa := hE.objAt h
    have hr := (decN_countStep (Obj.rcRange hoa.2.1) hdec).2
    by_cases hrc : rc' = hd.rc
    · subst hrc
      have e : ({ hd with rc := hd.rc } : ObjHdr) = hd := rfl
      rw [e]
      refine hoa.frame fun x h1 h2 => hagree c hd b h hc x h1 h2 fun d od od' hod hod' hne' e' => ?_
      subst e'; rw [h] at hod; cases hod
      simp only at h'; rw [h'] at hod'; cases hod'; exact hne' rfl
    · refine hoa.withRc hr (hB.2 c (hd, b) _ h h' hrc) fun x h1 h2 =>
        hB.1 x (fun d hd' od hod => ?_) (fun d od od' hod hod' hne' => ?_)
      · have hdc : d ≠ c := fun e => hc (e ▸ hd')
        rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
      · by_cases hdc : d = c
        · subst hdc; omega
        · have := Obj.extent_ge (hE.objAt hod).2.1
          rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
  · obtain ⟨o, h, -, hb'⟩ := hext' c o' h'
    have hrF := hD.no_dangling hE hS hext h' hr
    have hlive := hE.2.1 c o h r (hb' ▸ hr)
    simp only [LeanHeap.Live] at hlive ⊢
    obtain ⟨or, hor⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨rc', -, h''⟩ := hD.survivors r or hor hrF
    simp [h'']
  · obtain ⟨oc₀, hc₀, hec, -⟩ := hext' c oc hc
    obtain ⟨od₀, hd₀, hed, -⟩ := hext' d od hd'
    rw [hec, hed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, hec, -⟩ := hext' c oc hc
    rw [hec]; exact hpH c oc₀ hc₀
  · simp only [List.mem_filter, decide_eq_true_eq] at hc
    have hlive := hblive c hc.1
    simp only [LeanHeap.Live] at hlive ⊢
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨rc', -, h''⟩ := hD.survivors c o ho hc.2
    simp [h'']

/-- Every drop keeps the view consistent, under `RCSoundMT` with the
caller holding the dropped reference. -/
theorem AllocView.WF.drop {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a : Nat}
    (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : DecRef a V rd (.ok (V', rd'))) : V'.WF rd' := by
  obtain ⟨o, ho, h⟩ := h
  split at h
  · next rc' hd =>
    split at h
    · obtain ⟨rfl, rfl⟩ := h; exact hV
    · have hr := Obj.rcRange (hV.1.objAt ho).2.1
      exact hV.rcUpdate h fun _ _ => decRef_range hr hd
  · obtain ⟨F, H', hD, rfl, hB⟩ := h
    exact hV.deletion hS hext hD hB

/-! ## Balance and frame of a drop -/

/-- A heap whose objects keep their shapes reshapes with nothing freed
or new. -/
theorem Reshape.ofShape {H H' : LeanHeap}
    (h : ∀ c, ((H c).map fun o => (o.1.tag, o.1.other, o.2.refs)) =
      ((H' c).map fun o => (o.1.tag, o.1.other, o.2.refs))) : Reshape H H' [] [] :=
  ⟨List.nodup_nil, List.nodup_nil, by simp, by simp, by simp, by simp, fun c _ _ => h c⟩

theorem setRc_shape (H : LeanHeap) (a : Nat) (r : Int) (c : Nat) :
    ((H c).map fun o => (o.1.tag, o.1.other, o.2.refs)) =
      (((H.setRc a r) c).map fun o => (o.1.tag, o.1.other, o.2.refs)) := by
  simp only [LeanHeap.setRc]; split
  · subst c; cases H a <;> rfl
  · rfl

theorem decN_one (rc : Int) : decN rc 1 = decRef rc := by simp [decN]

/-- A drop is balanced, consuming the dropped reference, and changes
nothing outside the root's reach. -/
theorem DecRef.rcBalanced {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a : Nat}
    (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : DecRef a V rd (.ok (V', rd'))) :
    RCBalanced V.heap V'.heap (single a) (fun _ => 0) ∧
      FrameOK V.heap V'.heap (Reachable V.heap (· = a)) := by
  obtain ⟨o, ho, h⟩ := h
  have hr := Obj.rcRange (hV.1.objAt ho).2.1
  split at h
  · next rc' hd =>
    have hstep := (decN_countStep hr (k := 1) (by rw [decN_one]; exact hd)).1
    split at h
    · next he =>
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rcBalanced_of_reshape hS hV.1.2.1 (Reshape.ofShape fun _ => rfl)
        (fun c o₁ o₂ h1 h2 => ?_) (by simp) (by simp), frameOK_refl _ _⟩
      rw [h1] at h2; cases h2
      by_cases hc : c = a
      · subst hc; rw [ho] at h1; cases h1; rw [he] at hstep; simpa [edgesFrom] using hstep
      · simpa [edgesFrom, single_ne hc] using countStep_refl (rcKind o₁.1.rc)
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := h
      rw [ho] at h₀; cases h₀
      refine ⟨rcBalanced_of_reshape hS hV.1.2.1 (Reshape.ofShape (setRc_shape _ _ _))
        (fun c o₁ o₂ h1 h2 => ?_) (by simp) (by simp), fun c hc => .inl ?_⟩
      · simp only [LeanHeap.setRc] at h2
        split at h2
        · subst c; rw [ho] at h1 h2; cases h1; simp at h2; subst h2
          simpa [edgesFrom] using hstep
        · next hc => rw [h1] at h2; cases h2; simpa [edgesFrom, single_ne hc] using
            countStep_refl (rcKind o₁.1.rc)
      · have hca : c ≠ a := fun e => hc (by subst e; exact .root rfl)
        simp only [LeanHeap.setRc, hca, ite_false]
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    exact ⟨hD.rcBalanced hV.1 hS hext, hD.frame⟩

/-- In its domain (the root single-threaded at 1 or negative),
`lean_dec_ref_cold` is the drop `lean_dec_ref` makes. -/
theorem DecRefCold.toDecRef {a : Nat} {V : AllocView} {rd : ByteReader}
    {out : Outcome (AllocView × ByteReader)}
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0) (h : DecRefCold a V rd out) :
    DecRef a V rd out := by
  cases out with
  | abort => exact h
  | ok p =>
    obtain ⟨V', rd'⟩ := p
    obtain ⟨o, ho, hm⟩ := h
    exact ⟨o, ho, by rw [← decRefCold_eq_decRef (hroot o ho)]; exact hm⟩

/-! ## Frees -/

/-- Freeing an object with the right to free it keeps the view
consistent. -/
theorem AllocView.WF.freeObj {V : AllocView} {rd rd' : ByteReader} {p : Nat} {o : Obj}
    (hV : V.WF rd) (hp : V.heap p = some o)
    (hno : ∀ c oc, V.heap c = some oc → p ∉ oc.2.refs) (hw : WritesOnly rd rd' p o.extent) :
    (V.freeObj p).WF rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive⟩ := hV
  have hsub : ∀ c oc, (V.heap.erase p) c = some oc → c ≠ p ∧ V.heap c = some oc :=
    fun c oc h => by
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact ⟨by assumption, h⟩
  refine ⟨⟨fun c oc h => ?_, fun c oc h r hr => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, hbnd.erase _, fun c hc => ?_⟩
  · obtain ⟨hcp, h⟩ := hsub c oc h
    refine (hE.objAt h).frame fun x h1 h2 => hw x ?_
    rcases hE.2.2 p c o oc hp h (Ne.symm hcp) with h3 | h3 <;> omega
  · obtain ⟨hcp, h⟩ := hsub c oc h
    have hrp : r ≠ p := fun e => hno c oc h (e ▸ hr)
    have := hE.2.1 c oc h r hr
    simpa [LeanHeap.Live, AllocView.freeObj, LeanHeap.erase, hrp] using this
  · exact hE.2.2 c d oc od (hsub c oc hc).2 (hsub d od hd).2 hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb q hq
    exact ⟨h0, hok, fun c oc h => hpH c oc (hsub c oc h).2, hpP⟩
  · have hcp : c ≠ p := fun e => by subst e; exact (List.Nodup.not_mem_erase hbnd) hc
    have := hblive c (List.mem_of_mem_erase hc)
    simpa [LeanHeap.Live, AllocView.freeObj, LeanHeap.erase, hcp] using this

/-- `lean_free_object` and the free of an object's block, with the right
to free, keep the view consistent. -/
theorem AllocView.WF.freeObject {V V' : AllocView} {rd rd' : ByteReader} {p : Nat}
    (hV : V.WF rd) (hr : FreeRight V p) (h : FreeObject p V rd (.ok (V', rd'))) : V'.WF rd' := by
  obtain ⟨o, ho, rfl, hw⟩ := h
  obtain ⟨-, o', ho', -, hno⟩ := hr
  exact hV.freeObj ho hno hw

/-- Freeing a pending block keeps the view consistent. -/
theorem AllocView.WF.freePending {V : AllocView} {rd rd' : ByteReader} {p n : Nat}
    (hV : V.WF rd) (hp : (p, n) ∈ V.pending) (hw : WritesOnly rd rd' p n) :
    ({ V with pending := V.pending.erase (p, n) } : AllocView).WF rd' := by
  obtain ⟨hE, hnd, hb, hbl⟩ := hV
  obtain ⟨-, -, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly hw hpH, hnd.erase _, fun q hq => ?_, hbl⟩
  obtain ⟨h0, hok, hqH, hqP⟩ := hb q (List.mem_of_mem_erase hq)
  exact ⟨h0, hok, hqH, fun c hc hne => hqP c (List.mem_of_mem_erase hc) hne⟩

/-- `mi_free` and `mi_free_size` in their domain keep the view
consistent. -/
theorem AllocView.WF.miFree {V V' : AllocView} {rd rd' : ByteReader} {p : Nat} {sz : Option Nat}
    (hV : V.WF rd) (hpre : MiFreePre V p sz) (h : MiFree p V rd (.ok (V', rd'))) : V'.WF rd' := by
  rcases h with ⟨n, hp, rfl, hw⟩ | h
  · exact hV.freePending hp hw
  · obtain ⟨o, ho, rfl, hw⟩ := h
    rcases hpre with ⟨n, hn, -⟩ | ⟨hr, -⟩
    · obtain ⟨-, -, hpH, -⟩ := hV.2.2.1 _ hn
      have := hpH p o ho
      have := Obj.extent_ge (hV.1.objAt ho).2.1
      have := (hV.2.2.1 _ hn).1
      simp at *; omega
    · obtain ⟨-, o', ho', -, hno⟩ := hr
      exact hV.freeObj ho hno hw

end LeanFFI
