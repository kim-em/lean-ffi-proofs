/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RuntimeFacts
public import LeanObjectModel.Balance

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

namespace LeanObjectModel

variable {A : AddrProfile}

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
theorem Deletion.rcBalanced {rd : ByteReader} {ext : Nat → Nat} (hE : Encodes A H rd)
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
theorem Deletion.no_dangling {rd : ByteReader} {ext : Nat → Nat} (hE : Encodes A H rd)
    (hS : RCSoundMT H ext) (hext : 1 ≤ ext a) (hD : Deletion H a F H') {c r : Nat} {o' : Obj}
    (hc : H' c = some o') (hr : r ∈ o'.2.refs) : r ∉ F := fun hrF => by
  obtain ⟨S, S', -, hS', -, hfree, -⟩ := hD.rcBalanced hE hS hext
  obtain ⟨o, ho⟩ := hD.mem_live hrF
  obtain ⟨-, -, h0, -⟩ := hfree r o ho (hD.freed r hrF)
  have := edgesFrom_pos_of_mem (hS'.2 c (by simp [hc])) hc hr
  omega

end Deletion

/-! ## What a deletion can free -/

/-- Every object a deletion frees has a count the drop can exhaust. -/
theorem Deletion.dropExhausts {H H' : LeanHeap} {a : Nat} {F : List Nat} (hD : Deletion H a F H')
    {c : Nat} (hc : c ∈ F) : DropExhausts H a c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  clear hc
  induction i using Nat.strongRecOn with
  | _ i ih =>
    obtain ⟨o, ho, hd⟩ := hD.order i hi
    obtain ⟨n, hn, hle⟩ := decN_eq_none_iff.mp hd
    refine .mk (F.take i) ho hn (hD.nodup.sublist (List.take_sublist i F)) (fun b hb => ?_) hle
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    exact ih j (by omega) (by omega)

/-- An object whose count the drop can exhaust has a tracked count. -/
theorem DropExhausts.tracked {H : LeanHeap} {a c : Nat} {o : Obj} (h : DropExhausts H a c)
    (ho : H c = some o) : (rcKind o.1.rc).logical.isSome := by
  cases h with
  | mk _ ho' hn _ _ _ => rw [ho] at ho'; cases ho'; simp [hn]

/-- An object at the single-threaded count 1 is one its drop can exhaust. -/
theorem DropExhausts.of_rc_one {H : LeanHeap} {a : Nat} {o : Obj} (ha : H a = some o)
    (hrc : o.1.rc = 1) : DropExhausts H a a :=
  .mk (n := 1) [] ha (by rw [hrc]; decide) List.nodup_nil (fun _ h => by cases h) (by simp [edgesFrom])

/-- If the drop can exhaust anything, its root has a tracked count of
one reference: the least fixpoint starts at the root, with no other
object's drop to count. -/
theorem DropExhausts.root {H : LeanHeap} {a c : Nat} (h : DropExhausts H a c) :
    ∃ o, H a = some o ∧ (rcKind o.1.rc).logical = some 1 := by
  induction h with
  | @mk c o n R ho hn _ _ hle ih =>
    cases R with
    | nil =>
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      by_cases e : c = a
      · subst e
        simp only [edgesFrom, List.map_nil, List.sum_nil, ite_true, Nat.zero_add] at hle
        exact ⟨o, ho, by rw [hn, show n = 1 by omega]⟩
      · simp only [edgesFrom, List.map_nil, List.sum_nil, e, ite_false] at hle; omega
    | cons b R => exact ih b List.mem_cons_self

/-- Every object whose count the drop can exhaust is reachable from the
root. -/
theorem DropExhausts.reachable {H : LeanHeap} {a c : Nat} (h : DropExhausts H a c) :
    Reachable H (· = a) c := by
  induction h with
  | @mk c o n R _ hn _ _ hle ih =>
    by_cases e : c = a
    · exact .root e
    · simp only [e, ite_false, Nat.add_zero] at hle
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos (show 0 < edgesFrom H R c by omega)
      exact .edge (ih b hb) hob hr


/-! ## Consistency of the view -/

/-- Filtering the allocator blocks keeps their addresses distinct. -/
theorem blocks_filter_nodup {bs : List (Nat × Nat)} (h : (bs.map (·.1)).Nodup)
    (q : Nat × Nat → Bool) : ((bs.filter q).map (·.1)).Nodup :=
  List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) h

/-- A deletion under `RCSoundMT`, with the caller holding the dropped
reference, keeps the view consistent. -/
theorem AllocView.WF.deletion {V : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a : Nat} {F : List Nat} {H' : LeanHeap} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (hD : Deletion V.heap a F H') (hB : DeletionBytes V.blocks V.heap H' F rd rd') :
    ({ V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ F } : AllocView).WF A rd' := by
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
  -- the bytes outside the freed objects and the changed counts of others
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
      have := Obj.extent_ge (hE.objAt hod).2.1
      rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h' => ?_, fun c o' h' r hr => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, blocks_filter_nodup hbnd _, fun c hc => ?_, hW.of_eq_above fun x hx =>
      hB.1 x (fun d _ od hod => .inr (by have := (hE.objAt hod).1.2.2; omega))
        (fun d _ n hn => .inr (by have := (hblive _ hn).2.2.2.2.2; simp only at this; omega))
        (fun d od _ hod _ _ => .inr (by
          have := (hE.objAt hod).1.2.2; have := Obj.extent_ge (hE.objAt hod).2.1; omega))⟩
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
        hB.1 x (fun d hd' od hod => ?_) (fun d hd' n hn => ?_) (fun d od od' hod hod' hne' => ?_)
      · have hdc : d ≠ c := fun e => hc (e ▸ hd')
        rcases hE.2.2 c d _ od h hod (Ne.symm hdc) with h3 | h3 <;> omega
      · have hdc : c ≠ d := fun e => hc (e ▸ hd')
        rcases (hblive _ hn).2.1 c _ h hdc with h3 | h3 <;> simp only at h3 <;> omega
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
    refine (hblive c hc.1).of_sub (fun o ho => ?_) (fun d o' h' => ?_) fun _ h => h
    · obtain ⟨rc', -, h''⟩ := hD.survivors c.1 o ho hc.2
      exact ⟨_, h'', Obj.extent_setRc _ _ _⟩
    · obtain ⟨o, h, he, -⟩ := hext' d o' h'
      exact ⟨o, h, he⟩

/-- Every drop keeps the view consistent, under `RCSoundMT` with the
caller holding the dropped reference. -/
theorem AllocView.WF.drop {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a : Nat}
    (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : DecRef a V rd (.ok (V', rd'))) : V'.WF A rd' := by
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
    (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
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
theorem AllocView.WF.freeObj {V : AllocView} {rd rd' : ByteReader} {p n : Nat}
    (hV : V.WF A rd) (hn : (p, n) ∈ V.blocks)
    (hno : ∀ c oc, V.heap c = some oc → p ∉ oc.2.refs) (hw : WritesOnly rd rd' p n) :
    (V.freeObj p).WF A rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hsub : ∀ c oc, (V.heap.erase p) c = some oc → c ≠ p ∧ V.heap c = some oc :=
    fun c oc h => by
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact ⟨by assumption, h⟩
  refine ⟨⟨fun c oc h => ?_, fun c oc h r hr => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, blocks_filter_nodup hbnd _, fun c hc => ?_,
    hW.of_agree hw (by have := (hblive _ hn).2.2.2.2.2; simpa using this)⟩
  · obtain ⟨hcp, h⟩ := hsub c oc h
    refine (hE.objAt h).frame fun x h1 h2 => hw x ?_
    rcases (hblive _ hn).2.1 c oc h hcp with h3 | h3 <;> simp only at h3 <;> omega
  · obtain ⟨hcp, h⟩ := hsub c oc h
    have hrp : r ≠ p := fun e => hno c oc h (e ▸ hr)
    have := hE.2.1 c oc h r hr
    simpa [LeanHeap.Live, AllocView.freeObj, LeanHeap.erase, hrp] using this
  · exact hE.2.2 c d oc od (hsub c oc hc).2 (hsub d od hd).2 hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb q hq
    exact ⟨h0, hok, fun c oc h => hpH c oc (hsub c oc h).2, hpP⟩
  · simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq] at hc
    refine (hblive c hc.1).of_sub (fun o ho => ⟨o, ?_, rfl⟩) (fun d o' h' => ?_) fun _ h => h
    · simpa [AllocView.freeObj, LeanHeap.erase, hc.2] using ho
    · exact ⟨o', (hsub d o' h').2, rfl⟩

/-- `lean_free_object` and the free of an object's block, with the right
to free, keep the view consistent. -/
theorem AllocView.WF.freeObject {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {p : Nat} (hV : V.WF A rd) (hr : FreeRight V ext own p) (h : FreeObject p V rd (.ok (V', rd'))) :
    V'.WF A rd' := by
  obtain ⟨o, n, ho, hn, rfl, hw⟩ := h
  obtain ⟨-, -, o', ho', -, hno⟩ := hr
  exact hV.freeObj hn hno hw

/-- Freeing a pending block keeps the view consistent. -/
theorem AllocView.WF.freePending {V : AllocView} {rd rd' : ByteReader} {p n : Nat}
    (hV : V.WF A rd) (hp : (p, n) ∈ V.pending) (hw : WritesOnly rd rd' p n) :
    ({ V with pending := V.pending.erase (p, n) } : AllocView).WF A rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly hw hpH, hnd.erase _, fun q hq => ?_, hbnd, fun b hb' =>
    (hbl b hb').of_sub (fun o ho => ⟨o, ho, rfl⟩) (fun c o h => ⟨o, h, rfl⟩)
      (fun _ h => List.mem_of_mem_erase h), hW.of_agree hw hpok.2.2⟩
  obtain ⟨h0, hok, hqH, hqP⟩ := hb q (List.mem_of_mem_erase hq)
  exact ⟨h0, hok, hqH, fun c hc hne => hqP c (List.mem_of_mem_erase hc) hne⟩

/-- `mi_free` and `mi_free_size` in their domain keep the view
consistent. -/
theorem AllocView.WF.miFree {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {p : Nat} {sz : Option Nat} (hV : V.WF A rd) (hpre : MiFreePre V ext own p sz) (h : MiFree p V rd (.ok (V', rd'))) : V'.WF A rd' := by
  rcases h with ⟨n, hp, rfl, hw⟩ | h
  · exact hV.freePending hp hw
  · obtain ⟨o, n', ho, hn', rfl, hw⟩ := h
    rcases hpre with ⟨n, hn, -⟩ | ⟨hr, -⟩
    · obtain ⟨-, -, hpH, -⟩ := hV.2.2.1 _ hn
      have := hpH p o ho
      have := Obj.extent_ge (hV.1.objAt ho).2.1
      have := (hV.2.2.1 _ hn).1
      simp at *; omega
    · obtain ⟨-, -, o', ho', -, hno⟩ := hr
      exact hV.freeObj hn' hno hw

/-! ## Fresh objects and copies -/

/-- After a drop, every object is one that was there before, with the
same body. -/
theorem DecRef.sub {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (h : DecRef a V rd (.ok (V', rd'))) :
    ∀ c o', V'.heap c = some o' → ∃ o, V.heap c = some o ∧ o'.2 = o.2 ∧ o'.1.tag = o.1.tag ∧
      o'.1.other = o.1.other := by
  intro c o' h'
  obtain ⟨o, ho, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨o', h', rfl, rfl, rfl⟩
    · obtain ⟨o₀, -, rfl, -, -⟩ := h
      obtain ⟨o₁, h₁, hb, -, hne⟩ := setRc_some h'
      refine ⟨o₁, h₁, hb, ?_, ?_⟩ <;>
      · simp only [LeanHeap.setRc] at h'; split at h'
        · subst c; rw [h₁] at h'; simp at h'; subst h'; rfl
        · rw [h₁] at h'; cases h'; rfl
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    have hc : c ∉ F := fun hc => by simp only at h'; rw [hD.freed c hc] at h'; cases h'
    cases h₀ : V.heap c with
    | none => have := hD.absent c h₀; simp only at h'; rw [this] at h'; cases h'
    | some o₀ =>
      obtain ⟨rc', -, h''⟩ := hD.survivors c o₀ h₀ hc
      simp only at h'; rw [h'] at h''; cases h''
      exact ⟨o₀, rfl, rfl, rfl, rfl⟩

/-- Adding a fresh object in a fresh block, whose references are to
objects of the heap, keeps the view consistent. -/
theorem AllocView.WF.addObj {E : RuntimeEnv A} {V : AllocView} {rd rd₁ : ByteReader} {r : Nat}
    {o : Obj} (hV : V.WF A rd) (hf : V.FreshBlock E o.extent r)
    (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : ∀ x ∈ o.2.refs, V.heap.Live x) : (V.addObj r o).WF A rd₁ ∧ V.heap r = none := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨-, -, hrok, hH, hP, hPB⟩ := hf
  have h8 := Obj.extent_ge ho.2.1
  have hrnone : V.heap r = none := by
    cases h : V.heap r with
    | none => rfl
    | some o' => have := hH r o' h; have := Obj.extent_ge (hE.objAt h).2.1; omega
  have hset : ∀ c oc, (V.heap.set r o) c = some oc → (c = r ∧ oc = o) ∨ (c ≠ r ∧ V.heap c = some oc) :=
    fun c oc h => by
      simp only [LeanHeap.set] at h; split at h
      · cases h; exact .inl ⟨by assumption, rfl⟩
      · exact .inr ⟨by assumption, h⟩
  have hlive : ∀ x, V.heap.Live x → (V.heap.set r o).Live x := fun x hx => by
    simp only [LeanHeap.Live, LeanHeap.set] at hx ⊢; split <;> simp_all
  refine ⟨⟨⟨fun c oc h => ?_, fun c oc h x hx => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hbnd⟩, fun c hc => ?_,
    hW.of_agree hw hrok.2.2⟩, hrnone⟩
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨hcr, h⟩
    · exact ho
    · refine (hE.objAt h).frame fun x h1 h2 => hw x ?_
      rcases hH c oc h with h3 | h3 <;> omega
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨hcr, h⟩
    · exact hlive x (hrefs x hx)
    · exact hlive x (hE.2.1 c oc h x hx)
  · rcases hset c oc hc with ⟨e1, e2⟩ | ⟨hcr, hc'⟩ <;>
      rcases hset d od hd with ⟨e3, e4⟩ | ⟨hdr, hd'⟩
    · exact absurd (e1.trans e3.symm) hne
    · rw [e1, e2]; exact hH d od hd'
    · rw [e3, e4]; exact (hH c oc hc').symm
    · exact hE.2.2 c d oc od hc' hd' hne
  · obtain ⟨h0, hok, hqH, hqP⟩ := hb q hq
    refine ⟨h0, hok, fun c oc h => ?_, hqP⟩
    rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · rcases hP q hq with h3 | h3
      · exact .inr h3
      · exact .inl h3
    · exact hqH c oc h
  · obtain ⟨b, hbm, hbr⟩ := List.mem_map.mp hm
    have := (hblive b hbm).live; rw [hbr] at this; simp [LeanHeap.Live, hrnone] at this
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

/-- Nothing in the heap refers to `r`. -/
def NoRefsTo (H : LeanHeap) (r : Nat) : Prop := ∀ c o, H c = some o → r ∉ o.2.refs

theorem NoRefsTo.edges {H : LeanHeap} {r : Nat} (h : NoRefsTo H r) (L : List Nat) :
    edgesFrom H L r = 0 := by
  rcases Nat.eq_zero_or_pos (edgesFrom H L r) with h0 | h0
  · exact h0
  · obtain ⟨b, -, o, hb, hr⟩ := edgesFrom_pos h0; exact absurd hr (h b o hb)

/-- `RCSoundMT` holds after adding a fresh object without references,
at a count of 1, with no reference to it held outside. -/
theorem RCSoundMT.addFresh {H : LeanHeap} {ext : Nat → Nat} {r : Nat} {o : Obj}
    (hS : RCSoundMT H ext) (hcl : H.Closed) (hr : H r = none) (hrefs : o.2.refs = []) :
    RCSoundMT (H.set r o) (fun c => if c = r then 0 else ext c) := by
  obtain ⟨S, hSup, hb⟩ := hS
  have hSup' : Support (H.set r o) (r :: S.erase r) := by
    refine ⟨List.nodup_cons.mpr ⟨hSup.1.not_mem_erase, hSup.1.erase _⟩, fun c hc => ?_⟩
    by_cases hcr : c = r
    · simp [hcr]
    · simp only [LeanHeap.set, hcr, ite_false] at hc
      exact List.mem_cons_of_mem _ ((List.Nodup.mem_erase_iff hSup.1).mpr ⟨hcr, hSup.2 c hc⟩)
  have hSupH : Support H (r :: S.erase r) := ⟨hSup'.1, fun c hc => by
    have hcr : c ≠ r := fun e => by subst e; rw [hr] at hc; cases hc
    exact hSup'.2 c (by simp [LeanHeap.set, hcr, hc])⟩
  have hedges : ∀ x, edgesFrom (H.set r o) (r :: S.erase r) x = edgesFrom H S x := fun x => by
    rw [edgesFrom_support hSup hSupH]
    refine edgesFrom_congr_count fun b _ => ?_
    by_cases hbr : b = r
    · subst hbr; simp [LeanHeap.set, hr, hrefs]
    · simp [LeanHeap.set, hbr]
  refine ⟨_, hSup', fun c oc n h hn => ?_⟩
  rw [hedges]
  by_cases hcr : c = r
  · subst hcr
    simp only [LeanHeap.set, ite_true, Option.some.injEq] at h; subst h
    rw [edgesFrom_eq_zero_of_closed hcl hr]; simp <;> omega
  · simp only [LeanHeap.set, hcr, ite_false] at h
    simpa [hcr] using hb c oc n h hn

/-- A balanced step from the heap with a fresh object added, which keeps
that object as it is and leaves nothing referring to it, is balanced
from the heap without it, producing the reference to it. -/
theorem rcBalanced_addFresh {H H' : LeanHeap} {consumed produced : Nat → Nat} {r : Nat}
    {o : Obj} (hr : H r = none) (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (h : RCBalanced (H.set r o) H' consumed produced) (hr' : H' r = some o)
    (hno : NoRefsTo H' r) (hc0 : consumed r = 0) (hp0 : produced r = 0) :
    RCBalanced H H' consumed (fun c => produced c + single r c) := by
  obtain ⟨S, S', hS, hS', hsurv, hfree, hnew⟩ := h
  have hSH : Support H S := ⟨hS.1, fun c hc => hS.2 c (by
    have hcr : c ≠ r := fun e => by subst e; rw [hr] at hc; cases hc
    simpa [LeanHeap.set, hcr] using hc)⟩
  have hedges : ∀ x, edgesFrom (H.set r o) S x = edgesFrom H S x := fun x =>
    edgesFrom_congr_count fun b _ => by
      by_cases hbr : b = r
      · subst hbr; simp [LeanHeap.set, hr, hrefs]
      · simp [LeanHeap.set, hbr]
  have hset : ∀ c, c ≠ r → (H.set r o) c = H c := fun c hc => by simp [LeanHeap.set, hc]
  refine ⟨S, S', hSH, hS', fun a oa oa' ha ha' => ?_, fun a oa ha ha' => ?_,
    fun a oa' ha ha' => ?_⟩
  · have har : a ≠ r := fun e => by subst e; rw [hr] at ha; cases ha
    have := hsurv a oa oa' (by rw [hset a har]; exact ha) ha'
    rw [hedges] at this; simpa [single_ne har] using this
  · have har : a ≠ r := fun e => by subst e; rw [hr] at ha; cases ha
    obtain ⟨hdc, hlog, h0, hp⟩ := hfree a oa (by rw [hset a har]; exact ha) ha'
    refine ⟨?_, by rw [← hedges]; exact hlog, h0, by simp [hp, single_ne har]⟩
    clear hlog h0 hp ha ha' har
    induction hdc with
    | root h => exact .root h
    | @child x b ob _ hb hra ih =>
      have hbr : b ≠ r := fun e => by subst e; simp [LeanHeap.set] at hb; subst hb; simp [hrefs] at hra
      exact .child ih (by rw [← hset b hbr]; exact hb) hra
  · by_cases har : a = r
    · subst har; rw [hr'] at ha'; cases ha'
      rw [hrc, hno.edges]; simp [hp0, hc0, rcKind]
    · obtain ⟨hk, hc⟩ := hnew a oa' (by rw [hset a har]; exact ha) ha'
      exact ⟨by simpa [single_ne har] using hk, hc⟩

/-- A drop keeps the allocator block of every object that survives it. -/
theorem DecRef.blocks_of_live {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (h : DecRef a V rd (.ok (V', rd'))) {b : Nat × Nat} (hb : b ∈ V.blocks)
    (hl : V'.heap b.1 ≠ none) : b ∈ V'.blocks := by
  obtain ⟨oa, hoa, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := h; exact hb
    · obtain ⟨-, -, rfl, -, -⟩ := h; exact hb
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hb, fun hm => hl (hD.freed _ hm)⟩

/-- A fresh object without references, at count 1, then the drop of a
reference the caller holds: the view stays consistent, the call is
balanced, consuming the dropped reference and producing the fresh
object, the fresh object is unchanged, in an allocator block of its
extent, every surviving object keeps its block record, and nothing
outside the dropped object's reach and the fresh storage changes, which
held no object. This is the shape of the scalar-array and string
copies. -/
theorem freshThenDrop {E : RuntimeEnv A} {V V' : AllocView} {rd rd₁ rd' : ByteReader}
    {ext : Nat → Nat} {a r : Nat} {o : Obj} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (ha : V.heap.Live a) (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent)
    (ho : ObjAt A rd₁ r o) (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) :
    V'.WF A rd' ∧ RCBalanced V.heap V'.heap (single a) (single r) ∧ V'.heap r = some o ∧
      FrameOK V.heap V'.heap (fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      V.heap r = none ∧ (r, o.extent) ∈ V'.blocks ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨hV₁, hrnone⟩ := hV.addObj hf hw ho (by simp [hrefs])
  have hcl := hV.1.2.1
  have har : a ≠ r := fun e => by subst e; simp [LeanHeap.Live, hrnone] at ha
  have hS₁ := hS.addFresh hcl hrnone hrefs
  have hext₁ : 1 ≤ (fun c => if c = r then 0 else ext c) a := by simp [har]; exact hext
  have hno₁ : NoRefsTo (V.addObj r o).heap r := fun c oc h hm => by
    simp only [AllocView.addObj, LeanHeap.set] at h; split at h
    · cases h; simp [hrefs] at hm
    · have := hcl c oc h r hm; simp [LeanHeap.Live, hrnone] at this
  have hsub := DecRef.sub hd
  have hno' : NoRefsTo V'.heap r := fun c oc h hm => by
    obtain ⟨o₀, h₀, hb, -⟩ := hsub c oc h
    exact hno₁ c o₀ h₀ (hb ▸ hm)
  -- the fresh object survives the drop unchanged
  have hr' : V'.heap r = some o := by
    obtain ⟨oa, hoa, h⟩ := hd
    split at h
    · split at h
      · obtain ⟨rfl, rfl⟩ := h; simp [AllocView.addObj, LeanHeap.set]
      · obtain ⟨-, -, rfl, -, -⟩ := h
        simp [AllocView.addObj, LeanHeap.setRc, LeanHeap.set, Ne.symm har]
    · obtain ⟨F, H', hD, rfl, -⟩ := h
      have hrF : r ∉ F := fun hm => by
        obtain ⟨o₀, n, h₀, hn, hle⟩ := hD.count_le hm
        rw [hno₁.edges, single_ne (Ne.symm har)] at hle
        rcases rcKind_logical_iff.mp hn with h | h <;> omega
      have h₀ : (V.addObj r o).heap r = some o := by simp [AllocView.addObj, LeanHeap.set]
      obtain ⟨rc', hdec, h'⟩ := hD.survivors r o h₀ hrF
      rw [hno₁.edges] at hdec; cases hdec
      simpa using h'
  obtain ⟨hbal, hfr⟩ := DecRef.rcBalanced hV₁ hS₁ hext₁ hd
  refine ⟨hV₁.drop hS₁ hext₁ hd, ?_, hr', fun c hc => ?_, hrnone,
    hd.blocks_of_live (by simp [AllocView.addObj]) (by simp [hr']),
    fun b hb hl => hd.blocks_of_live (by simp [AllocView.addObj, hb]) hl⟩
  · have := rcBalanced_addFresh hrnone hrefs hrc hbal hr' hno' (single_ne (Ne.symm har))
      rfl
    simpa using this
  · have hcr : c ≠ r := fun e => by subst e; exact hc (.inr hrnone)
    have hnr : ¬ Reachable (V.addObj r o).heap (· = a) c := fun hR => by
      apply hc; refine .inl ?_
      clear hc hcr
      induction hR with
      | root h => exact .root h
      | @edge x y ob _ hb hm ih =>
        have hxr : x ≠ r := fun e => by
          subst e; simp [AllocView.addObj, LeanHeap.set] at hb; subst hb; simp [hrefs] at hm
        exact .edge ih (by simpa [AllocView.addObj, LeanHeap.set, hxr] using hb) hm
    rcases hfr c hnr with h | h
    · exact .inl (by rw [h]; simp [AllocView.addObj, LeanHeap.set, hcr])
    · exact .inr h

/-- `lean_copy_sarray_nonlinear`, from a consistent view under
`RCSoundMT` with the caller holding the reference to `a`: the view stays
consistent, the call consumes `a`'s reference and produces the copy's,
the copy holds `a`'s elements at count 1, in an allocator block of its
extent, every surviving object keeps its block record, and nothing
outside `a`'s reach and the fresh storage (which held no object)
changes. -/
theorem CopySarray.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a cap r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 data, V.heap a = some (hdr, .sarray cap0 data) ∧ V'.WF A rd' ∧
      RCBalanced V.heap V'.heap (single a) (single r) ∧
      V'.heap r = some (copySarrayObj hdr cap data) ∧
      FrameOK V.heap V'.heap (fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      V.heap r = none ∧ (r, (copySarrayObj hdr cap data).extent) ∈ V'.blocks ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨hdr, cap0, data, ha, hf, rd₁, hw, ho, hd⟩ := h
  exact ⟨hdr, cap0, data, ha, freshThenDrop hV hS hext (by simp [LeanHeap.Live, ha]) hf hw ho
    (by simp [copySarrayObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

/-- `lean_copy_string_nonlinear`, as `CopySarray.facts`. -/
theorem CopyString.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {s cap r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext s)
    (h : CopyString E s cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 len data, V.heap s = some (hdr, .string cap0 len data) ∧ V'.WF A rd' ∧
      RCBalanced V.heap V'.heap (single s) (single r) ∧
      V'.heap r = some (copyStringObj hdr cap len data) ∧
      FrameOK V.heap V'.heap (fun c => Reachable V.heap (· = s) c ∨ V.heap c = none) ∧
      V.heap r = none ∧ (r, (copyStringObj hdr cap len data).extent) ∈ V'.blocks ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨hdr, cap0, len, data, ha, hf, rd₁, hw, ho, hd⟩ := h
  exact ⟨hdr, cap0, len, data, ha, freshThenDrop hV hS hext (by simp [LeanHeap.Live, ha]) hf hw ho
    (by simp [copyStringObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

/-- Returning an owned argument unchanged consumes and produces its
reference: balanced. -/
theorem rcBalanced_return {H : LeanHeap} {ext : Nat → Nat} {a : Nat} (hS : RCSoundMT H ext)
    (hcl : H.Closed) : RCBalanced H H (single a) (single a) :=
  rcBalanced_of_reshape hS hcl (Reshape.ofShape fun _ => rfl)
    (fun c o o' h h' => by
      rw [h] at h'; cases h'
      have e : ((edgesFrom H [] c : Nat) : Int) - edgesFrom H [] c - single a c + single a c = 0 := by
        omega
      rw [e]; exact countStep_refl _)
    (by simp) (by simp)

/-- `lean_sarray_ensure_exclusive(a)` on a scalar array: the result `r`
is a scalar array with the same elements, element size and kind, at
count 1, the view stays consistent, the call consumes `a`'s reference
and produces `r`'s, and when `a` was exclusive it is `a` itself, with
the final view and bytes equal to the initial ones (pointer reuse; that
no block was allocated and freed on the way needs an allocation trace,
PLAN.md, *Proof tools*); otherwise it is fresh, in an allocator block of
its extent. Every surviving object keeps its block record. -/
theorem SarrayEnsureExclusive.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a r : Nat} {hdr : ObjHdr} {cap : Nat} {data : List UInt8} (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a) (ha : V.heap a = some (hdr, .sarray cap data))
    (h : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ RCBalanced V.heap V'.heap (single a) (single r) ∧
      (∃ hdr' cap', V'.heap r = some (hdr', .sarray cap' data) ∧ hdr'.rc = 1 ∧
        hdr'.tag = hdr.tag ∧ hdr'.other = hdr.other) ∧
      (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd) ∧
      (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copySarrayObj hdr cap data) ∧
        (r, (copySarrayObj hdr cap data).extent) ∈ V'.blocks) ∧
      (FrameOK V.heap V'.heap fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨o, ho, h⟩ := h
  rw [ha] at ho; cases ho
  split at h
  · next h1 =>
    cases h
    exact ⟨hV, rcBalanced_return hS hV.1.2.1, ⟨hdr, cap, ha, h1, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩, fun e => absurd h1 e, frameOK_refl _ _, fun _ hb _ => hb⟩
  · next h1 =>
    obtain ⟨hdr₀, cap0, data₀, ha₀, hW, hB, hr, hF, hfresh, hbl, hkeep⟩ := CopySarray.facts hV hS hext h
    rw [ha] at ha₀; cases ha₀
    have htag : hdr.tag = Layout.tagScalarArray := by
      have := (hV.1.objAt ha).2.1; simp only [Obj.WF] at this; exact this.2.2.2.2.2.2.1
    exact ⟨hW, hB, ⟨_, _, hr, rfl, htag.symm, rfl⟩, fun e => absurd e h1, fun _ => ⟨hfresh, hr, hbl⟩,
      hF, hkeep⟩

/-! ## The `rc_balance` tactic -/

theorem LeanHeap.ofList_nil_apply (c : Nat) : LeanHeap.ofList [] c = none := rfl

theorem LeanHeap.ofList_cons_apply (b : Nat) (o : Obj) (l : List (Nat × Obj)) (c : Nat) :
    LeanHeap.ofList ((b, o) :: l) c = if c = b then some o else LeanHeap.ofList l c := by
  simp only [LeanHeap.ofList, List.lookup]
  by_cases h : c = b
  · simp [h]
  · have : (c == b) = false := by simpa using h
    simp [h, this]

theorem LeanHeap.setRc_apply (H : LeanHeap) (a : Nat) (rc : Int) (c : Nat) :
    H.setRc a rc c = if c = a then (H a).map fun o => ({ o.1 with rc }, o.2) else H c := rfl

theorem LeanHeap.set_apply (H : LeanHeap) (p : Nat) (o : Obj) (c : Nat) :
    H.set p o c = if c = p then some o else H c := rfl

theorem LeanHeap.erase_apply (H : LeanHeap) (p c : Nat) :
    H.erase p c = if c = p then none else H c := rfl

/-- Heap lookups as conditionals on the address. -/
macro "rc_heap" : tactic => `(tactic|
  simp only [LeanHeap.ofList_nil_apply, LeanHeap.ofList_cons_apply, LeanHeap.setRc_apply,
    LeanHeap.set_apply, LeanHeap.erase_apply, List.mem_cons, List.not_mem_nil, or_false,
    false_implies, true_implies, implies_true, not_true_eq_false, not_false_eq_true])

theorem ObjBody.refs_ctor (objs : List Nat) (s : List UInt8) :
    (ObjBody.ctor objs s).refs = objs.filter fun w => !decide (IsScalar w) := rfl

theorem ObjBody.refs_array (cap : Nat) (elems : List Nat) :
    (ObjBody.array cap elems).refs = elems.filter fun w => !decide (IsScalar w) := rfl

theorem ObjBody.refs_sarray (cap : Nat) (data : List UInt8) :
    (ObjBody.sarray cap data).refs = [] := rfl

theorem ObjBody.refs_string (cap length : Nat) (data : List UInt8) :
    (ObjBody.string cap length data).refs = [] := rfl

theorem ObjBody.refs_sealed (k : OpaqueKind) (size : Nat) (fs : List Nat) :
    (ObjBody.sealed k size fs).refs =
      if k = .thunk ∨ k = .ref then fs.filter fun w => !decide (IsScalar w) && w != 0
      else fs.filter fun w => !decide (IsScalar w) := by
  cases k <;> rfl

/-- Evaluate references, counts and the arithmetic forms on known objects. -/
macro "rc_eval" : tactic => `(tactic|
  simp_all [edgesFrom, ObjBody.refs_ctor, ObjBody.refs_array, ObjBody.refs_sarray,
    ObjBody.refs_string, ObjBody.refs_sealed, IsScalar, LeanHeap.ofList_nil_apply,
    LeanHeap.ofList_cons_apply, LeanHeap.setRc_apply, LeanHeap.set_apply, LeanHeap.erase_apply,
    single, CountArith, TrackedLe, Layout.rcStickyDrop, Layout.rcSticky, Layout.rcStuckSt,
    Layout.rcIncMax, Layout.intMin])

/-- A `DeletionClosure` goal: a root, or a reference from one of the
listed objects (each used at most once on a path) that is in the
closure. -/
syntax "rc_closure" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rc_closure [$bs,*]) => do
    let bs := bs.getElems
    let mut tac : Lean.TSyntax `tactic ← `(tactic| (refine DeletionClosure.root ?_; rc_eval; done))
    for i in [0:bs.size] do
      let b := bs[i]!
      let rest := (bs.toList.eraseIdx i).toArray
      tac ← `(tactic| first
        | $tac:tactic
        | (refine @DeletionClosure.child _ _ _ $b _ ?_ rfl ?_
           · rc_closure [$rest,*]
           · rc_eval; done))
    return tac

/-- Close the goals `rcBalanced_of_reshape_arith` leaves: turn heap
lookups into conditionals on the address, split on them, evaluate, and
finish by arithmetic or by the deletion closure (through the freed
objects `F`). -/
syntax "rc_close" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rc_close [$F,*]) => `(tactic| (
    intro c
    rc_heap
    repeat' (split <;> (try subst_vars) <;> (try rc_heap) <;> (try (exfalso; omega)))
    all_goals intros
    all_goals subst_vars
    all_goals try (exfalso; omega)
    all_goals try rc_eval
    all_goals try subst_vars
    all_goals try rc_eval
    all_goals first
      | done
      | omega
      | (and_intros
         all_goals first | rfl | omega | rc_closure [$F,*])))

/-- `rc_balance` closes an `RCBalanced H H' consumed produced` goal when
`RCSoundMT H ext` and `H.Closed` are hypotheses, every object other than
those freed (`freed`, default none) and created (`new`, default none)
keeps its tag, `m_other` and references, and the heaps and counts are
explicit enough for `simp` and `omega`. No manual arithmetic is needed:
it applies `rcBalanced_of_reshape_arith` and closes every side
condition. -/
syntax "rc_balance" (&" freed " "[" term,* "]")? (&" new " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| rc_balance) => `(tactic| rc_balance freed [] new [])
  | `(tactic| rc_balance freed [$F,*]) => `(tactic| rc_balance freed [$F,*] new [])
  | `(tactic| rc_balance new [$N,*]) => `(tactic| rc_balance freed [] new [$N,*])
  | `(tactic| rc_balance freed [$F,*] new [$N,*]) => `(tactic|
    (refine rcBalanced_of_reshape_arith (F := [$F,*]) (N := [$N,*]) (by assumption)
      (by assumption) ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ <;> rc_close [$F,*]))

end LeanObjectModel
