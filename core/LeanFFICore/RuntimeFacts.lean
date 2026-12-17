/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Runtime

/-!
# Facts about the runtime contracts

`AllocView.WF` is preserved by an allocation, by publishing an
initialized block and by a count update; the count primitives stay in
the 32-bit range.
-/

@[expose] public section

namespace LeanFFI

/-! ## Allocation -/

theorem AllocView.WF.allocated {V V' : AllocView} {rd rd' : ByteReader} {n p : Nat}
    (hV : V.WF rd) (hn : 0 < n) (h : V.Allocated rd n p V' rd') : V'.WF rd' := by
  obtain ⟨hok, ⟨hH, hP⟩, rfl, hw⟩ := h
  obtain ⟨hE, hnd, hb⟩ := hV
  refine ⟨hE.writesOnly hw hH, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
    rcases hP _ hm with h | h <;> simp at h <;> omega
  · intro b hbm
    rcases List.mem_cons.mp hbm with rfl | hbm
    · refine ⟨hn, hok, hH, fun c hc hne => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl hne
      · rcases hP c hc with h | h
        · exact .inl h
        · exact .inr h
    · obtain ⟨h0, hbok, hbH, hbP⟩ := hb b hbm
      refine ⟨h0, hbok, hbH, fun c hc hne => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rcases hP b hbm with h | h
        · exact .inr h
        · exact .inl h
      · exact hbP c hc hne

/-! ## Publishing -/

/-- Publishing a pending block that holds the object `o`, whose
references are to objects of the heap, keeps the view consistent. -/
theorem AllocView.WF.publish {V : AllocView} {rd : ByteReader} {p : Nat} {o : Obj}
    (hV : V.WF rd) (hp : (p, o.extent) ∈ V.pending) (ho : ObjAt rd p o)
    (hrefs : ∀ r ∈ o.2.refs, V.heap.Live r) : (V.publish p o).WF rd := by
  obtain ⟨hE, hnd, hb⟩ := hV
  obtain ⟨-, -, hpH, hpP⟩ := hb _ hp
  have hpnone : V.heap p = none := by
    cases h : V.heap p with
    | none => rfl
    | some o' =>
      have := hpH p o' h
      have := Obj.extent_ge ho.2.1
      have := Obj.extent_ge (hE.objAt h).2.1
      omega
  have hlive : ∀ r, V.heap.Live r → (V.publish p o).heap.Live r := fun r hr => by
    simp only [LeanHeap.Live, AllocView.publish] at hr ⊢
    split <;> simp_all
  refine ⟨⟨fun a o' h => ?_, fun a o' h r hr => ?_, fun a b oa ob ha hb' hne => ?_⟩, hnd.erase _,
    fun c hc => ?_⟩
  · simp only [AllocView.publish] at h
    split at h
    · cases h; subst a; exact ho
    · exact hE.objAt h
  · simp only [AllocView.publish] at h
    split at h
    · cases h; exact hlive r (hrefs r hr)
    · exact hlive r (hE.2.1 a o' h r hr)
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

/-! ## Count updates -/

theorem Obj.extent_setRc (h : ObjHdr) (b : ObjBody) (r : Int) :
    Obj.extent ({ h with rc := r }, b) = Obj.extent (h, b) := by
  cases b <;> rfl

theorem Obj.wf_setRc {h : ObjHdr} {b : ObjBody} {r : Int} (hwf : Obj.WF (h, b))
    (hr : Layout.intMin ≤ r ∧ r ≤ Layout.intMax) : Obj.WF ({ h with rc := r }, b) := by
  simp only [Obj.WF] at hwf ⊢
  exact ⟨hr.1, hr.2, hwf.2.2⟩

theorem BodyAt_setRc {rd : ByteReader} {a : Nat} {h : ObjHdr} {b : ObjBody} {r : Int} :
    BodyAt rd a ({ h with rc := r }, b) ↔ BodyAt rd a (h, b) := by
  cases b with
  | sealed k _ _ => cases k <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem setRc_some {H : LeanHeap} {a c : Nat} {r : Int} {o : Obj} (h : H.setRc a r c = some o) :
    ∃ o₀, H c = some o₀ ∧ o.2 = o₀.2 ∧ o.extent = o₀.extent ∧ (c ≠ a → o = o₀) := by
  simp only [LeanHeap.setRc] at h
  split at h
  · subst c
    cases hc : H a with
    | none => simp [hc] at h
    | some o₀ =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨o₀, rfl, rfl, Obj.extent_setRc _ _ _, fun hne => absurd rfl hne⟩
  · exact ⟨o, h, rfl, rfl, fun _ => rfl⟩

theorem setRc_live {H : LeanHeap} {a c : Nat} {r : Int} :
    (H.setRc a r).Live c ↔ H.Live c := by
  simp only [LeanHeap.Live, LeanHeap.setRc]
  split
  · subst c; cases H a <;> simp
  · exact Iff.rfl

/-- A count update to a 32-bit count keeps the view consistent. -/
theorem AllocView.WF.rcUpdate {V V' : AllocView} {rd rd' : ByteReader} {f : Int → Int} {a : Nat}
    (hV : V.WF rd) (h : RcUpdate f a V rd V' rd')
    (hf : ∀ rc, Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax →
      Layout.intMin ≤ f rc ∧ f rc ≤ Layout.intMax) : V'.WF rd' := by
  obtain ⟨⟨hd, b⟩, ha, rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb⟩ := hV
  have hoa := hE.objAt ha
  have h8a := Obj.extent_ge hoa.2.1
  have hr : Layout.intMin ≤ f hd.rc ∧ f hd.rc ≤ Layout.intMax := by
    have := hoa.2.1; simp only [Obj.WF] at this; exact hf _ ⟨this.1, this.2.1⟩
  -- every other object is apart from the four written bytes
  have hapart : ∀ c oc, V.heap c = some oc → c ≠ a → Agree rd rd' c oc.extent :=
    fun c oc hc hne x h1 h2 => hw x (by
      rcases hE.2.2 a c _ _ ha hc (Ne.symm hne) with h | h <;> omega)
  refine ⟨⟨fun c o h => ?_, fun c o h r hr' => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd, ?_⟩
  · obtain ⟨o₀, h₀, hb₀, he₀, hne₀⟩ := setRc_some h
    by_cases hca : c = a
    · subst hca
      rw [ha] at h₀; cases h₀
      simp only [LeanHeap.setRc, ha, Option.map_some, ite_true, Option.some.injEq] at h
      subst h
      obtain ⟨hok, hwf, hhdr, hbody⟩ := hoa
      refine ⟨by rw [Obj.extent_setRc]; exact hok, Obj.wf_setRc hwf hr, ?_, ?_⟩
      · have hsplit : hdrBytes { hd with rc := f hd.rc } =
            rcBytes (f hd.rc) ++ (leBytes 2 hd.csSz ++ [UInt8.ofNat hd.other, UInt8.ofNat hd.tag]) := by
          simp [hdrBytes]
        have hold : hdrBytes hd = rcBytes hd.rc ++ (leBytes 2 hd.csSz ++ [UInt8.ofNat hd.other, UInt8.ofNat hd.tag]) := by
          simp [hdrBytes]
        rw [hold, BytesAt.append] at hhdr
        rw [hsplit, BytesAt.append]
        have h4 : (rcBytes (f hd.rc)).length = 4 := by simp [rcBytes]
        have h4' : (rcBytes hd.rc).length = 4 := by simp [rcBytes]
        refine ⟨hrc, ?_⟩
        rw [h4]; rw [h4'] at hhdr
        exact hhdr.2.frame (show Agree rd rd' (c + 4) 4 from fun x h1 _ => hw x (.inr (by omega))) (Nat.le_refl _) (by simp)
      · rw [BodyAt_setRc]
        exact hbody.frame hwf fun x h1 _ => hw x (.inr (by omega))
    · rw [hne₀ hca]
      exact (hE.objAt h₀).frame (hapart c o₀ h₀ hca)
  · obtain ⟨o₀, h₀, hb₀, -, -⟩ := setRc_some h
    rw [hb₀] at hr'
    exact setRc_live.mpr (hE.2.1 c o₀ h₀ r hr')
  · obtain ⟨oc₀, hc₀, -, hec, -⟩ := setRc_some hc
    obtain ⟨od₀, hd₀, -, hed, -⟩ := setRc_some hd'
    rw [hec, hed]
    exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · intro p hp
    obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, -, hec, -⟩ := setRc_some hc
    rw [hec]; exact hpH c oc₀ hc₀

/-! ## Counts -/

theorem wrap32_range (x : Int) : Layout.intMin ≤ wrap32 x ∧ wrap32 x ≤ Layout.intMax := by
  simp only [wrap32, Layout.intMin, Layout.intMax]; omega

theorem incRefHugeMt_range {rc : Int} (n : Nat) (h : Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax) :
    Layout.intMin ≤ incRefHugeMt rc n ∧ incRefHugeMt rc n ≤ Layout.intMax := by
  induction n using Nat.strongRecOn generalizing rc with
  | _ n ih =>
    rw [incRefHugeMt]
    split
    · next hc =>
      exact ih _ (by simp [Layout.rcIncMax] at hc ⊢; omega) (wrap32_range _)
    · exact h

/-- Every count primitive stays a 32-bit count. -/
theorem incRefN_range {rc : Int} (n : Nat) (h : Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax) :
    Layout.intMin ≤ incRefN rc n ∧ incRefN rc n ≤ Layout.intMax := by
  unfold incRefN incRefHugeN
  split
  · split
    · split
      · simp [Layout.rcStuckSt, Layout.intMin, Layout.intMax, Layout.rcIncMax]
      · simp only [Layout.intMin, Layout.intMax] at *; omega
    · exact incRefHugeMt_range n h
  · split
    · exact wrap32_range _
    · split
      · exact wrap32_range _
      · exact h

set_option linter.unusedSimpArgs false in
theorem decRef_range {rc rc' : Int} (h : Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax)
    (hd : decRef rc = some rc') : Layout.intMin ≤ rc' ∧ rc' ≤ Layout.intMax := by
  unfold decRef decRefCold at hd
  simp only [Layout.intMin, Layout.intMax, Layout.rcStickyDrop] at *
  by_cases h1 : 1 < rc
  · simp only [h1, ite_true, Option.some.injEq] at hd; omega
  by_cases h0 : rc = 0
  · subst h0; simp at hd; subst hd; omega
  by_cases h2 : rc = 1
  · simp [h2] at hd
  by_cases h3 : rc ≤ -2 ^ 31 + 536870912
  · simp only [h1, h0, h2, h3, ite_false, ite_true, ne_eq, not_false_eq_true, Option.some.injEq] at hd
    omega
  by_cases h4 : rc = -1
  · simp [h4] at hd
  · simp only [h1, h0, h2, h3, h4, ite_false, ne_eq, not_false_eq_true, ite_true,
      Option.some.injEq] at hd
    omega

/-- `lean_inc_ref_n` keeps the view consistent. -/
theorem AllocView.WF.incRefN {V V' : AllocView} {rd rd' : ByteReader} {a n : Nat}
    (hV : V.WF rd) (h : IncRefN a n V rd (.ok (V', rd'))) : V'.WF rd' :=
  hV.rcUpdate (f := fun rc => LeanFFI.incRefN rc n) h fun _ hr => incRefN_range n hr

/-- `lean_inc` keeps the view consistent. -/
theorem AllocView.WF.inc {V V' : AllocView} {rd rd' : ByteReader} {w : Nat}
    (hV : V.WF rd) (h : Inc w V rd (.ok (V', rd'))) : V'.WF rd' := by
  simp only [Inc] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; exact hV
  · exact hV.rcUpdate h fun _ hr => incRefN_range 1 hr

/-- A `lean_dec_ref` that does not free keeps the view consistent. -/
theorem AllocView.WF.decRefLive {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (hV : V.WF rd) (h : DecRefLive a V rd (.ok (V', rd'))) : V'.WF rd' := by
  obtain ⟨o, rc', ha, hd, hu⟩ := h
  have hr := (hV.1.objAt ha).2.1
  simp only [Obj.WF] at hr
  exact hV.rcUpdate hu fun _ _ => decRef_range ⟨hr.1, hr.2.1⟩ hd

end LeanFFI
