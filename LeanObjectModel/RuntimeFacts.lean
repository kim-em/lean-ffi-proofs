/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Runtime
public import LeanObjectModel.Repr.Objects

/-!
# Facts about the runtime contracts

`AllocView.WF` is preserved by an allocation, by publishing an
initialized block and by a count update; the count primitives stay in
the 32-bit range.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- The reader of a consistent view holds bytes only in the profile. -/
theorem AllocView.WF.within {V : AllocView} {rd : ByteReader} (hV : V.WF A rd) : rd.Within A :=
  hV.2.2.2.2.2

/-! ## Allocator blocks -/

/-- A block stays consistent across a step that keeps its object (with
its extent), and whose other objects and pending blocks are old ones
(with their extents) or apart from it. -/
theorem AllocView.BlockOK.transfer {V V' : AllocView} {b : Nat × Nat} (h : V.BlockOK A b)
    (hself : ∀ o, V.heap b.1 = some o → ∃ o', V'.heap b.1 = some o' ∧ o'.extent = o.extent)
    (hobj : ∀ c oc', V'.heap c = some oc' → c ≠ b.1 →
      (∃ oc, V.heap c = some oc ∧ oc'.extent = oc.extent) ∨ b.1 + b.2 ≤ c ∨ c + oc'.extent ≤ b.1)
    (hpend : ∀ q ∈ V'.pending, q ∈ V.pending ∨ b.1 + b.2 ≤ q.1 ∨ q.1 + q.2 ≤ b.1) :
    V'.BlockOK A b := by
  obtain ⟨⟨o, ho, hle⟩, hO, hP, hA⟩ := h
  obtain ⟨o', ho', he⟩ := hself o ho
  refine ⟨⟨o', ho', he ▸ hle⟩, fun c oc' hc hne => ?_, fun q hq => ?_, hA⟩
  · rcases hobj c oc' hc hne with ⟨oc, hc0, he'⟩ | h
    · rw [he']; exact hO c oc hc0 hne
    · exact h
  · rcases hpend q hq with h | h
    · exact hP q h
    · exact h

/-- A block stays consistent across a step whose objects are old ones,
with their extents, keeping the block's own, and whose pending blocks
are old ones. -/
theorem AllocView.BlockOK.of_sub {V V' : AllocView} {b : Nat × Nat} (h : V.BlockOK A b)
    (hself : ∀ o, V.heap b.1 = some o → ∃ o', V'.heap b.1 = some o' ∧ o'.extent = o.extent)
    (hsub : ∀ c o', V'.heap c = some o' → ∃ o, V.heap c = some o ∧ o'.extent = o.extent)
    (hpend : ∀ q ∈ V'.pending, q ∈ V.pending) : V'.BlockOK A b :=
  h.transfer hself (fun c o' hc _ => .inl (hsub c o' hc)) fun q hq => .inl (hpend q hq)

theorem AllocView.BlockOK.live {V : AllocView} {b : Nat × Nat} (h : V.BlockOK A b) :
    V.heap.Live b.1 := by
  obtain ⟨⟨o, ho, -⟩, -⟩ := h; simp [LeanHeap.Live, ho]

/-- In a consistent view, the ranges of two recorded blocks at
different addresses are apart. -/
theorem AllocView.WF.blocks_apart {V : AllocView} {rd : ByteReader} (hV : V.WF A rd)
    {b c : Nat × Nat} (hb : b ∈ V.blocks) (hc : c ∈ V.blocks) (hne : b.1 ≠ c.1) :
    b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1 := by
  obtain ⟨⟨ob, hob, -⟩, hbO, -⟩ := hV.2.2.2.2.1 b hb
  obtain ⟨⟨oc, hoc, -⟩, hcO, -⟩ := hV.2.2.2.2.1 c hc
  have := Obj.extent_ge (hV.1.objAt hob).2.1
  have := Obj.extent_ge (hV.1.objAt hoc).2.1
  rcases hbO c.1 oc hoc (Ne.symm hne) with h | h
  · exact .inl h
  · rcases hcO b.1 ob hob hne with h' | h'
    · exact .inr h'
    · omega

/-! ## Allocation -/

theorem AllocView.WF.allocated {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {n p : Nat} (hV : V.WF A rd) (h : V.Allocated E rd n p V' rd') : V'.WF A rd' := by
  obtain ⟨hn, -, hok, ⟨hH, hP, hB⟩, rfl, hw⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  refine ⟨hE.writesOnly hw hH, ?_, ?_, hbnd, fun b hbm => (hbl b hbm).transfer
    (fun o ho => ⟨o, ho, rfl⟩) (fun c oc' hc _ => .inl ⟨oc', hc, rfl⟩) (fun q hq => ?_),
    hW.of_agree hw hok.2.2⟩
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
  · rcases List.mem_cons.mp hq with rfl | hq
    · rcases hB b hbm with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · exact .inl hq

/-! ## Publishing -/

/-- Publishing a pending block that holds the object `o`, whose
references are to objects of the heap, keeps the view consistent. -/
theorem AllocView.WF.publish {V : AllocView} {rd : ByteReader} {p : Nat} {o : Obj}
    (hV : V.WF A rd) (hp : (p, o.extent) ∈ V.pending) (ho : ObjAt A rd p o)
    (hrefs : ∀ r ∈ o.2.refs, V.heap.Live r) : (V.publish p o).WF A rd := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨-, hpok, hpH, hpP⟩ := hb _ hp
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
    fun c hc => ?_, List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨b, hbm, hbp⟩ := List.mem_map.mp hm
      have := (hblive b hbm).live; rw [hbp] at this; simp [LeanHeap.Live, hpnone] at this, hbnd⟩,
      fun b hbm => ?_, hW⟩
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

/-- An object whose `m_rc` bytes now hold `r`, and whose other bytes are
unchanged, is encoded with the count `r`. -/
theorem ObjAt.withRc {rd rd' : ByteReader} {a : Nat} {hd : ObjHdr} {b : ObjBody} {r : Int}
    (h : ObjAt A rd a (hd, b)) (hr : Layout.intMin ≤ r ∧ r ≤ Layout.intMax)
    (hrc : BytesAt rd' a (rcBytes r)) (hag : ∀ x, a + 4 ≤ x → x < a + Obj.extent (hd, b) → rd' x = rd x) :
    ObjAt A rd' a ({ hd with rc := r }, b) := by
  obtain ⟨hok, hwf, hhdr, hbody⟩ := h
  have h8 := Obj.extent_ge hwf
  refine ⟨by rw [Obj.extent_setRc]; exact hok, Obj.wf_setRc hwf hr, ?_, ?_⟩
  · have hsplit : hdrBytes { hd with rc := r } =
        rcBytes r ++ (leBytes 2 hd.csSz ++ [UInt8.ofNat hd.other, UInt8.ofNat hd.tag]) := by
      simp [hdrBytes]
    have hold : hdrBytes hd = rcBytes hd.rc ++ (leBytes 2 hd.csSz ++ [UInt8.ofNat hd.other, UInt8.ofNat hd.tag]) := by
      simp [hdrBytes]
    rw [hold, BytesAt.append] at hhdr
    rw [hsplit, BytesAt.append]
    have h4 : (rcBytes r).length = 4 := by simp [rcBytes]
    have h4' : (rcBytes hd.rc).length = 4 := by simp [rcBytes]
    refine ⟨hrc, ?_⟩
    rw [h4]; rw [h4'] at hhdr
    exact hhdr.2.frame (show Agree rd rd' (a + 4) 4 from fun x h1 h2 => hag x h1 (by omega))
      (Nat.le_refl _) (by simp)
  · rw [BodyAt_setRc]
    exact hbody.frame hwf fun x h1 h2 => hag x (by omega) (by omega)

/-- A count update to a 32-bit count keeps the view consistent. -/
theorem AllocView.WF.rcUpdate {V V' : AllocView} {rd rd' : ByteReader} {f : Int → Int} {a : Nat}
    (hV : V.WF A rd) (h : RcUpdate f a V rd V' rd')
    (hf : ∀ rc, Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax →
      Layout.intMin ≤ f rc ∧ f rc ≤ Layout.intMax) : V'.WF A rd' := by
  obtain ⟨⟨hd, b⟩, ha, rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hoa := hE.objAt ha
  have h8a := Obj.extent_ge hoa.2.1
  have hr : Layout.intMin ≤ f hd.rc ∧ f hd.rc ≤ Layout.intMax := by
    have := hoa.2.1; simp only [Obj.WF] at this; exact hf _ ⟨this.1, this.2.1⟩
  -- every other object is apart from the four written bytes
  have hapart : ∀ c oc, V.heap c = some oc → c ≠ a → Agree rd rd' c oc.extent :=
    fun c oc hc hne x h1 h2 => hw x (by
      rcases hE.2.2 a c _ _ ha hc (Ne.symm hne) with h | h <;> omega)
  refine ⟨⟨fun c o h => ?_, fun c o h r hr' => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd, ?_,
    hbnd, fun b hb => (hblive b hb).of_sub (fun o h => ?_) (fun c o' h => ?_) (fun _ h => h),
    hW.of_agree hw (by have := hoa.1.2.2; omega)⟩
  · obtain ⟨o₀, h₀, hb₀, he₀, hne₀⟩ := setRc_some h
    by_cases hca : c = a
    · subst hca
      rw [ha] at h₀; cases h₀
      simp only [LeanHeap.setRc, ha, Option.map_some, ite_true, Option.some.injEq] at h
      subst h
      exact hoa.withRc hr hrc fun x h1 _ => hw x (.inr (by omega))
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
  · simp only [LeanHeap.setRc]
    split
    · next e => rw [← e, h]; exact ⟨_, rfl, Obj.extent_setRc _ _ _⟩
    · exact ⟨o, h, rfl⟩
  · obtain ⟨o₀, h₀, -, he, -⟩ := setRc_some h
    exact ⟨o₀, h₀, he⟩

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
  · simp [h1] at hd; omega
  by_cases h0 : rc = 0
  · subst h0; simp at hd; omega
  by_cases h2 : rc = 1
  · simp [h2] at hd
  by_cases h3 : 0 ≤ rc ∨ rc ≤ -1610612736
  · simp [h1, h0, h2, h3] at hd; omega
  by_cases h4 : rc = -1
  · simp [h4] at hd
  · simp [h1, h0, h2, h3, h4] at hd; omega

/-! ## Initializing a pending block -/

/-- Writes inside a pending block keep the view consistent: the heap's
objects are apart from it. -/
theorem AllocView.WF.writePending {V : AllocView} {rd rd' : ByteReader} {p n q m : Nat}
    (hV : V.WF A rd) (hp : (p, n) ∈ V.pending) (hq : p ≤ q) (hm : q + m ≤ p + n)
    (hw : WritesOnly rd rd' q m) : V.WF A rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly (p := q) (n := m) hw fun a o h => ?_, hnd, hb, hbnd, hbl,
    hW.of_agree hw (by have := hpok.2.2; omega)⟩
  rcases hpH a o h with h | h
  · exact .inl (by simp at h; omega)
  · exact .inr (by simp at h; omega)

/-- The constructor `lean_alloc_ctor(tag, n, 0)` makes, once its fields
are written. -/
def ctorObj (tag : Nat) (fields : List Nat) : Obj :=
  (⟨1, align8 (ctorSize fields.length 0), fields.length, tag⟩, .ctor fields [])

/-- A constructor result: allocate with `lean_alloc_ctor(tag, n, 0)`,
write the `n` fields (each a tagged scalar or an object of the heap),
and publish. The view stays consistent and holds the constructor. -/
theorem AllocView.WF.ctorResult {E : RuntimeEnv A} {V V' : AllocView} {rd rd' rd'' : ByteReader} {p tag : Nat}
    {fields : List Nat} (hV : V.WF A rd)
    (ha : AllocCtor E tag fields.length 0 V rd (.ok (p, V', rd')))
    (htag : tag ≤ Layout.maxCtorTag) (hn : fields.length ≤ Layout.maxCtorNumObjs)
    (hw : WritesOnly rd' rd'' (p + 8) (8 * fields.length)) (hf : WordsAt rd'' (p + 8) fields)
    (hfs : ∀ f ∈ fields, f < addrSpace ∧ (IsScalar f ∨ V.heap.Live f)) :
    (V'.publish p (ctorObj tag fields)).WF A rd'' ∧
      (V'.publish p (ctorObj tag fields)).heap p = some (ctorObj tag fields) := by
  obtain ⟨hal, hhdr, -⟩ := ha ⟨htag, hn, Nat.zero_le _⟩
  have hsz : align8 (ctorSize fields.length 0) = 8 + 8 * fields.length := by
    simp only [align8, ctorSize, Layout.ctorObjsOff]; omega
  have hV' := hV.allocated hal
  obtain ⟨-, -, hok, -, rfl, -⟩ := hal
  have hmem : (p, align8 (ctorSize fields.length 0)) ∈
      ({ V with pending := (p, align8 (ctorSize fields.length 0)) :: V.pending } : AllocView).pending :=
    List.mem_cons_self
  have hV'' := hV'.writePending hmem (by omega) (by rw [hsz]; omega) hw
  have hext : (ctorObj tag fields).extent = align8 (ctorSize fields.length 0) := by
    simp [ctorObj, Obj.extent, ctorSize]
  refine ⟨hV''.publish (by rw [hext]; exact hmem) ?_ ?_, by simp [AllocView.publish]⟩
  · refine ⟨by rw [hext]; exact hok, ?_, ?_, ?_⟩
    · simp only [ctorObj, Obj.WF, Layout.intMin, Layout.intMax, Layout.maxCtorScalarsSize]
      simp only [Layout.maxCtorNumObjs] at hn
      simp only [Layout.maxCtorTag] at htag
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsz]; omega
      · omega
      · omega
      · intro w hw'; exact (hfs w (by simpa [ObjBody.fields] using hw')).1
      · simp [Layout.ctorObjsOff, ctorSize, Layout.maxCtorTag, htag]
    · exact hhdr.frame (show Agree rd' rd'' p 8 from fun x _ h2 => hw x (.inl (by omega)))
        (Nat.le_refl _) (by simp [hdrBytes_length])
    · simp only [ctorObj, BodyAt, Layout.ctorObjsOff]
      exact ⟨hf, fun i hi => by simp at hi⟩
  · intro r hr
    simp only [ctorObj, ObjBody.refs, ObjBody.fields, List.mem_filter] at hr
    rcases (hfs r hr.1).2 with h | h
    · simp [h] at hr
    · exact h

/-- The deletion loop drops each reference of a body once: its order
(`delRefs`) has the body's references. -/
theorem delRefs_count (b : ObjBody) (x : Nat) : (delRefs b).count x = b.refs.count x := by
  unfold delRefs; split <;> simp

/-! ## Non-vacuity -/

/-- `rd` with the bytes `bs` written from `a`. -/
def writeBytes (rd : ByteReader) (a : Nat) (bs : List UInt8) : ByteReader := fun x =>
  if a ≤ x ∧ x < a + bs.length then bs[x - a]? else rd x

theorem writeBytes_bytesAt (rd : ByteReader) (a : Nat) (bs : List UInt8) :
    BytesAt (writeBytes rd a bs) a bs := fun i hi => by
  simp [writeBytes, hi]

theorem writeBytes_writesOnly (rd : ByteReader) (a : Nat) (bs : List UInt8) :
    WritesOnly rd (writeBytes rd a bs) a bs.length := fun x hx => by
  simp only [writeBytes]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

set_option linter.unusedSimpArgs false in
/-- `lean_alloc_ctor`'s contract has a return from the empty view, for
arguments in its domain, in an environment where the block at 8 is
fresh storage. -/
theorem allocCtor_satisfiable (E : RuntimeEnv A) (tag n ssz : Nat) (hpre : AllocCtorPre tag n ssz)
    (hE : E.Fresh 8 (align8 (ctorSize n ssz))) (rd : ByteReader) :
    ∃ V' rd', AllocCtor E tag n ssz (.ofHeap .empty) rd (.ok (8, V', rd')) := by
  obtain ⟨-, hn, hs⟩ := hpre
  let sz := align8 (ctorSize n ssz)
  have hsz : 8 ≤ sz := Nat.le_trans (by simp only [ctorSize, Layout.ctorObjsOff]; omega) (align8_ge _)
  have hsz' : sz ≤ 8 + 8 * 255 + 1023 + 7 := by
    simp only [sz, align8, ctorSize, Layout.ctorObjsOff, Layout.maxCtorNumObjs,
      Layout.maxCtorScalarsSize] at *; omega
  let bs := hdrBytes ⟨1, sz, n, tag⟩ ++ List.replicate (sz - 8) 0
  have hbs : bs.length = sz := by simp [bs, hdrBytes_length]; omega
  refine ⟨_, writeBytes rd 8 bs, fun _ => ⟨⟨by omega, hE, ?_, ?_, rfl, by have := writeBytes_writesOnly rd 8 bs; rwa [hbs] at this⟩, ?_, ?_⟩⟩
  · exact ⟨by decide, by decide, E.fresh_ok _ _ hE⟩
  · exact ⟨fun _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h, by simp [AllocView.ofHeap],
      by simp [AllocView.ofHeap]⟩
  · exact (BytesAt.append.mp (writeBytes_bytesAt rd 8 bs)).1
  · intro hpad i hi
    have h16 : 16 ≤ sz := by
      simp only [sz, align8, ctorSize, Layout.ctorObjsOff] at hpad ⊢; omega
    have := writeBytes_bytesAt rd 8 bs (sz - 8 + i) (by rw [hbs]; simp at hi; omega)
    rw [show 8 + (sz - 8 + i) = 8 + sz - 8 + i by omega] at this
    rw [this]
    simp only [leBytes_length] at hi
    simp [bs, List.getElem_append_right, hdrBytes_length, leBytes]
    have hz : ∀ j (hj : j < 8), ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8)[j] = 0 := by decide
    rw [hz i (by simpa using hi), List.getElem_append_right (by simp [hdrBytes_length]; omega)]
    simp

theorem AllocView.wf_empty {rd : ByteReader} (hW : rd.Within A) : (AllocView.ofHeap .empty).WF A rd :=
  ⟨encodes_empty A rd, List.nodup_nil, fun _ h => by simp [AllocView.ofHeap] at h,
    List.nodup_nil, fun _ h => by simp [AllocView.ofHeap] at h, hW⟩

/-- A reservation keeps the view consistent: it is an allocation in an
environment whose fresh storage is the reservation's. -/
theorem AllocView.WF.reserved {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {n p : Nat}
    (hV : V.WF A rd) (h : V.Reserved E rd n p V' rd') : V'.WF A rd' :=
  let ⟨hn, hr, hok, hap, hV', hw⟩ := h
  hV.allocated (E := ⟨E.Reserve, E.Reserve, E.reserve_ok, E.reserve_ok⟩) ⟨hn, hr, hok, hap, hV', hw⟩

/-- `mi_malloc` keeps the view consistent, on its null return too. -/
theorem AllocView.WF.miMalloc {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {sz p : Nat} (hV : V.WF A rd) (h : MiMalloc E sz V rd (.ok (p, V', rd'))) : V'.WF A rd' := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact hV
  · exact hV.allocated h
  · exact hV.reserved h

/-- `mi_malloc(0)` has a non-null return from the empty view, in an
environment that lets the allocator reserve its block: a pending block of mimalloc's smallest size, reserved, not
fresh storage, which `mi_free_size` frees with size 0. -/
theorem miMalloc_zero_satisfiable (E : RuntimeEnv A) (hE : E.Reserve 8 Layout.miMinBlock)
    (rd : ByteReader) :
    ∃ V', MiMalloc E 0 (.ofHeap .empty) rd (.ok (8, V', rd)) ∧
      V'.pending = [(8, Layout.miMinBlock)] ∧
      MiFreePre V' (fun _ => 0) (fun _ => 0) 8 (some 0) := by
  refine ⟨_, .inr (.inr ⟨rfl, by decide, hE, ⟨by decide, by decide, E.reserve_ok _ _ hE⟩, ?_, rfl,
    fun _ _ => rfl⟩), rfl,
    .inl ⟨Layout.miMinBlock, by simp [miMallocExtent], fun m hm => by cases hm; rfl⟩⟩
  · exact ⟨fun _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h, by simp [AllocView.ofHeap],
      by simp [AllocView.ofHeap]⟩

/-- The contracts are satisfiable together: from the empty view, a
`lean_alloc_ctor(1, 1, 0)` return, a written field and publishing give a
consistent view whose object at 8 represents `some k`, for any small `k`. -/
theorem some_nat_result (E : RuntimeEnv A) (hE : E.Fresh 8 16) (k : Nat)
    (hk : k ≤ Layout.maxSmallNat) {rd : ByteReader} (hW : rd.Within A) :
    ∃ (V : AllocView) (rd' : ByteReader), V.WF A rd' ∧ LeanRepr.boxed V.heap (some k) 8 := by
  obtain ⟨V', rd', ha⟩ := allocCtor_satisfiable E 1 1 0 (by decide) hE rd
  have hbox : box k < addrSpace := box_lt k
  let rd'' := writeBytes rd' 16 (leBytes 8 (box k))
  have hres := (AllocView.wf_empty hW).ctorResult (fields := [box k]) (rd'' := rd'') ha
    (by decide) (by simp [Layout.maxCtorNumObjs]) (by have := writeBytes_writesOnly rd' 16 (leBytes 8 (box k)); simpa using this)
    (by simpa [WordsAt, wordBytes] using writeBytes_bytesAt rd' 16 (leBytes 8 (box k)))
    (fun f hf => by simp at hf; subst hf; exact ⟨hbox, .inl (box_isScalar k)⟩)
  exact ⟨_, rd'', hres.1, box k, ⟨by decide, _, hres.2, rfl, rfl⟩, (IsNat.small hk).mpr rfl⟩

/-- `lean_inc_ref_n` keeps the view consistent. -/
theorem AllocView.WF.incRefN {V V' : AllocView} {rd rd' : ByteReader} {a n : Nat}
    (hV : V.WF A rd) (h : IncRefN a n V rd (.ok (V', rd'))) : V'.WF A rd' :=
  hV.rcUpdate (f := fun rc => LeanObjectModel.incRefN rc n) h fun _ hr => incRefN_range n hr

/-- `lean_inc` keeps the view consistent. -/
theorem AllocView.WF.inc {V V' : AllocView} {rd rd' : ByteReader} {w : Nat}
    (hV : V.WF A rd) (h : Inc w V rd (.ok (V', rd'))) : V'.WF A rd' := by
  simp only [Inc] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; exact hV
  · exact hV.rcUpdate h fun _ hr => incRefN_range 1 hr

/-- A `lean_dec_ref` that does not free keeps the view consistent. -/
theorem AllocView.WF.decRefLive {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (hV : V.WF A rd) (h : DecRefLive a V rd (.ok (V', rd'))) : V'.WF A rd' := by
  obtain ⟨o, rc', ha, hd, hu⟩ := h
  have hr := (hV.1.objAt ha).2.1
  simp only [Obj.WF] at hr
  exact hV.rcUpdate hu fun _ _ => decRef_range ⟨hr.1, hr.2.1⟩ hd

end LeanObjectModel
