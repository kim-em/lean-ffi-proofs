/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Laid
public import LeanObjectModel.CallGlobal

/-!
# The call rules' contracts keep a view laid out (milestone 5)

`Laid.lean` keeps `AllocView.LaidOff` (the layout off an exception set,
`AllocView.Laid` with none) through the runtime's count updates,
drops, frees and copies. A call's other operations (`CallStep`) keep it
too, for any exception set and with no premise about references: an
allocation and a reservation (`LaidOff.allocated`, `LaidOff.reserved`),
writes inside a pending block (`LaidOff.writePending`), the publication
of an initialized block (`LaidOff.publish`), and an in-place replacement
(`LaidOff.replace`). Each is `AllocView.WF`'s lemma of the same name
(`RuntimeFacts.lean`, `CallSummary.lean`) without the closure clause,
which is all those ask of the new object's references; so are the
thunk's slot writes and `apply_oversat`'s retirement of a closure.

A call over the global invariant keeps the layout of what it reads
(`CallState.ReadsLaid`): the bytes lay out the view off exceptions none
of which it reads. Each step keeps it (`CallStep.readsLaid`), the
exceptions cut down to the state's objects so that what a step adds at
a free address is encoded, and what the next state reads the state
read or is fresh (`StepBack`); so a legal run over the global invariant
does (`LegalRun.readsLaid`, `CallPost.readsLaid`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {X : Nat → Prop}

theorem AllocView.LaidOff.allocated {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {n p : Nat} (hV : V.LaidOff A X rd) (h : V.Allocated E rd n p V' rd') : V'.LaidOff A X rd' := by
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

/-- A reservation: an allocation in an environment whose fresh storage
is the reservation's. -/
theorem AllocView.LaidOff.reserved {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {n p : Nat} (hV : V.LaidOff A X rd) (h : V.Reserved E rd n p V' rd') : V'.LaidOff A X rd' :=
  let ⟨hn, hr, hok, hap, hV', hw⟩ := h
  hV.allocated (E := ⟨E.Reserve, E.Reserve, E.reserve_ok, E.reserve_ok⟩) ⟨hn, hr, hok, hap, hV', hw⟩

/-- Writes inside a pending block: the heap's objects are apart from it. -/
theorem AllocView.LaidOff.writePending {V : AllocView} {rd rd' : ByteReader} {p n q m : Nat}
    (hV : V.LaidOff A X rd) (hp : (p, n) ∈ V.pending) (hq : p ≤ q) (hm : q + m ≤ p + n)
    (hw : WritesOnly rd rd' q m) : V.LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  obtain ⟨-, hpok, hpH, -⟩ := hb _ hp
  refine ⟨hE.writesOnly (p := q) (n := m) hw fun a o h => ?_, hnd, hb, hbnd, hbl,
    hW.of_agree hw (by have := hpok.2.2; omega)⟩
  rcases hpH a o h with h | h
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

/-- Replacing an object in place by one of the same extent, writing only
its extent, whatever the new object's references. -/
theorem AllocView.LaidOff.replace {V : AllocView} {rd rd' : ByteReader} {a : Nat} {o o' : Obj}
    (hV : V.LaidOff A X rd) (ha : V.heap a = some o) (he : o'.extent = o.extent)
    (hw : WritesOnly rd rd' a o.extent) (ho' : ObjAt A rd' a o') :
    ({ V with heap := V.heap.set a o' } : AllocView).LaidOff A X rd' := by
  obtain ⟨⟨hobj, hok, hdis⟩, hnd, hb, hbnd, hbl, hW⟩ := hV
  have hsome : ∀ c oc, (V.heap.set a o') c = some oc →
      ∃ oc₀, V.heap c = some oc₀ ∧ oc.extent = oc₀.extent ∧ (c ≠ a → oc = oc₀) := fun c oc h => by
    simp only [LeanHeap.set] at h
    split at h
    · cases h; subst_vars; exact ⟨o, ha, he, fun h => absurd rfl h⟩
    · exact ⟨oc, h, rfl, fun _ => rfl⟩
  refine ⟨⟨fun c oc h hX => ?_, fun c oc h => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, hbnd, fun b hbm => ?_, hW.of_agree hw (hok a o ha).1.2.2⟩
  · simp only [LeanHeap.set] at h
    split at h
    · cases h; subst_vars; exact ho'
    · next hca =>
      refine (hobj c oc h hX).frame fun x h1 h2 => hw x ?_
      rcases hdis a c o oc ha h (Ne.symm hca) with h3 | h3 <;> omega
  · simp only [LeanHeap.set] at h
    split at h
    · cases h; subst_vars; exact ⟨ho'.1, Obj.extent_ge ho'.2.1⟩
    · exact hok c oc h
  · obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc hc
    obtain ⟨od₀, hd0, hde, -⟩ := hsome d od hd
    rw [hce, hde]; exact hdis c d oc₀ od₀ hc0 hd0 hne
  · obtain ⟨h0, hok, hqH, hqP⟩ := hb q hq
    refine ⟨h0, hok, fun c oc h => ?_, hqP⟩
    obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc h
    rw [hce]; exact hqH c oc₀ hc0
  · refine (hbl b hbm).transfer (fun o₀ h0 => ?_) (fun c oc' h _ => .inl ?_) fun q hq => .inl hq
    · by_cases hba : b.1 = a
      · rw [hba] at h0 ⊢; rw [ha] at h0; cases h0
        exact ⟨o', by simp [LeanHeap.set], he⟩
      · exact ⟨o₀, by simp [LeanHeap.set, hba, h0], rfl⟩
    · obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc' h
      exact ⟨oc₀, hc0, hce⟩

/-- Storing a forced thunk's value (`m_value`, offset 8) in a thunk with
both slots null, the value a word (`AllocView.WF.setThunkValue` without
the value's liveness). -/
theorem AllocView.LaidOff.setThunkValue {V : AllocView} {rd rd' : ByteReader} {t : Nat} {hdr : ObjHdr}
    {size r : Nat} (hV : V.LaidOff A X rd) (hX : ¬ X t) (ht : V.heap t = some (hdr, .sealed .thunk size [0, 0]))
    (hw : WritesOnly rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hr : r < addrSpace) :
    (V.setThunk t hdr size r 0).LaidOff A X rd' := by
  obtain ⟨haddr, hwf, hhdr, hbody⟩ := hV.1.objAt ht hX
  have hsz : size = 24 := hwf.2.2.2.2.2.2.2.2.1
  subst hsz
  have hag : Agree rd rd' t 8 := fun x _ hx => hw x (.inl (by omega))
  have hag2 : Agree rd rd' (t + 16) 8 := fun x hx _ => hw x (.inr (by omega))
  have hwo : WritesOnly rd rd' t (Obj.extent (hdr, .sealed .thunk 24 [0, 0])) := fun x hx =>
    hw x (by simp only [Obj.extent] at hx; omega)
  refine hV.replace ht rfl hwo ⟨haddr, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hwf
    refine ⟨h1, h2, h3, h4, h5, fun w hw' => ?_, h7⟩
    simp only [ObjBody.fields, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact hr
    · simp [addrSpace]
  · exact BytesAt.frame hag (Nat.le_refl _) (by simp [hdrBytes_length]) hhdr
  · have hb : WordsAt rd (t + 8) [0, 0] := hbody
    simp only [BodyAt, WordsAt, wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb ⊢
    rw [BytesAt.append] at hb ⊢
    have e1 : t + 8 + (leBytes 8 r).length = t + 16 := by simp
    have e0 : t + 8 + (leBytes 8 0).length = t + 16 := by simp
    rw [e0] at hb; rw [e1]
    exact ⟨hv, BytesAt.frame hag2 (Nat.le_refl _) (by simp) hb.2⟩

/-- Clearing a thunk's closure slot (`m_closure`, offset 16). -/
theorem AllocView.LaidOff.clearThunkSlot {V : AllocView} {rd rd₁ : ByteReader} {t : Nat} {hdr : ObjHdr}
    {size v c : Nat} (hV : V.LaidOff A X rd) (hX : ¬ X t) (ht : V.heap t = some (hdr, .sealed .thunk size [v, c]))
    (hw : WritesOnly rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) :
    (V.setThunk t hdr size v 0).LaidOff A X rd₁ := by
  obtain ⟨haddr, hwf, hhdr, hbody⟩ := hV.1.objAt ht hX
  have hsz : size = 24 := hwf.2.2.2.2.2.2.2.2.1
  subst hsz
  have hag : Agree rd rd₁ t 16 := fun x _ hx => hw x (.inl (by omega))
  have hwo : WritesOnly rd rd₁ t (Obj.extent (hdr, .sealed .thunk 24 [v, c])) := fun x hx =>
    hw x (by simp only [Obj.extent] at hx; omega)
  refine hV.replace ht rfl hwo ⟨haddr, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hwf
    refine ⟨h1, h2, h3, h4, h5, fun w hw' => ?_, h7⟩
    simp only [ObjBody.fields, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact h6 _ (by simp [ObjBody.fields])
    · simp [addrSpace]
  · exact BytesAt.frame hag (Nat.le_refl _) (by simp [hdrBytes, rcBytes, leBytes]) hhdr
  · have hb : WordsAt rd (t + 8) [v, c] := hbody
    simp only [BodyAt, WordsAt, wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb ⊢
    rw [BytesAt.append] at hb ⊢
    refine ⟨BytesAt.frame hag (by omega) (by simp [leBytes]) hb.1, ?_⟩
    have : t + 8 + (leBytes 8 v).length = t + 16 := by simp [leBytes]
    rw [this]; exact hz

theorem AllocView.LaidOff.blocks_apart {V : AllocView} {rd : ByteReader} (hV : V.LaidOff A X rd)
    {b c : Nat × Nat} (hb : b ∈ V.blocks) (hc : c ∈ V.blocks) (hne : b.1 ≠ c.1) :
    b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1 := by
  obtain ⟨⟨ob, hob, -⟩, hbO, -⟩ := hV.2.2.2.2.1 b hb
  obtain ⟨⟨oc, hoc, -⟩, hcO, -⟩ := hV.2.2.2.2.1 c hc
  have := (hV.1.ok hob).2
  have := (hV.1.ok hoc).2
  rcases hbO c.1 oc hoc (Ne.symm hne) with h | h
  · exact .inl h
  · rcases hcO b.1 ob hob hne with h' | h'
    · exact .inr h'
    · omega

/-- `apply_oversat`'s retirement of an exclusive closure: its object
gone, its block reserved (as `CallInv.retire`); and that block was not
pending before. -/
theorem AllocView.LaidOff.retire {V : AllocView} {rd : ByteReader} {f n : Nat} {o : Obj}
    (hV : V.LaidOff A X rd) (ho : V.heap f = some o) (hn : (f, n) ∈ V.blocks) :
    (V.retire f n).LaidOff A X rd ∧ (f, n) ∉ V.pending := by
  have hfree : FreeObject f V rd (.ok (V.freeObj f, rd)) := ⟨o, n, ho, hn, rfl, fun _ _ => rfl⟩
  have hV' := hV.freeObject hfree
  obtain ⟨⟨o', ho', hle⟩, hobj, hpend, hok⟩ := hV.2.2.2.2.1 _ hn
  rw [ho] at ho'; cases ho'
  have h8 := (hV.1.ok ho).2
  have hap : (V.freeObj f).Apart f n := by
    refine ⟨fun c oc hc => ?_, hpend, fun b hb => ?_⟩
    · simp only [AllocView.freeObj, LeanHeap.erase] at hc
      split at hc
      · cases hc
      · exact hobj c oc hc ‹_›
    · simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq] at hb
      rcases hV.blocks_apart hn hb.1 (Ne.symm hb.2) with h | h
      · exact .inl h
      · exact .inr h
  refine ⟨hV'.reserved (E := .anyRoom A) (n := n) (p := f) ⟨by omega, hok.2.2, hok, hap, rfl,
    fun _ _ => rfl⟩, fun hm => ?_⟩
  obtain ⟨-, -, hH, -⟩ := hV.2.2.1 _ hm
  rcases hH f o ho with h | h <;> simp at h <;> omega

/-! ## Every operation of a call -/

/-- **Every operation of a call keeps the layout**, off any exception set
and whatever the references: the call's raw and reserved blocks pending,
as the call rules' invariants have them. -/
theorem CallStep.laidOff {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState}
    (hs : CallStep E G s t) (hV : s.view.LaidOff A X s.bytes)
    (hraw : ∀ b ∈ s.raw, b ∈ s.view.pending) (hresv : ∀ b ∈ s.resv, b ∈ s.view.pending) :
    t.view.LaidOff A X t.bytes := by
  cases hs with
  | retain _ _ hi => exact hV.incRefN hi
  | drop _ _ hd => exact hV.drop hd
  | alloc _ _ _ ha => exact hV.allocated ha
  | init hb hq hm hw => exact hV.writePending (hraw _ hb) hq hm hw
  | publish hb ho _ _ _ _ _ => exact hV.publish (hraw _ hb) ho
  | write _ ho _ _ hext _ _ _ _ _ hw ho' _ => exact hV.replace ho hext hw ho'
  | free _ _ _ _ hf => exact hV.freeObject hf
  | freeRaw hb hw => exact hV.freePending (hraw _ hb) hw
  | reserve hr => exact hV.reserved hr
  | freeReserved hb hw => exact hV.freePending (hresv _ hb) hw

/-- A pending block apart from the call's raw and reserved blocks (one
its caller reserved) stays pending and apart from them. -/
theorem CallStep.reservedKeep {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState}
    (hs : CallStep E G s t) (hV : s.view.LaidOff A X s.bytes) {b : Nat × Nat}
    (hb : b ∈ s.view.pending) (hr : b ∉ s.raw) (hv : b ∉ s.resv) :
    b ∈ t.view.pending ∧ b ∉ t.raw ∧ b ∉ t.resv := by
  have hb0 : 0 < b.2 := (hV.2.2.1 b hb).1
  have hfresh : ∀ {p n : Nat}, 0 < n → (∀ c ∈ s.view.pending, p + n ≤ c.1 ∨ c.1 + c.2 ≤ p) →
      b ≠ (p, n) := fun hn hP e => by
    subst e; rcases hP _ hb with h | h <;> simp at h hb0 <;> omega
  cases hs with
  | retain _ _ hi =>
    obtain ⟨o, -, rfl, -⟩ := hi; exact ⟨hb, hr, hv⟩
  | drop _ _ hd => exact ⟨by rw [DecRef.pending hd]; exact hb, hr, hv⟩
  | alloc _ _ _ ha =>
    obtain ⟨hn, -, -, ⟨-, hP, -⟩, rfl, -⟩ := ha
    have hne := hfresh hn hP
    exact ⟨List.mem_cons_of_mem _ hb, fun hm => (List.mem_cons.mp hm).elim hne hr, hv⟩
  | init => exact ⟨hb, hr, hv⟩
  | publish hraw =>
    have hne : b ≠ _ := fun e => hr (e ▸ hraw)
    exact ⟨(List.mem_erase_of_ne hne).mpr hb, fun hm => hr (List.mem_of_mem_erase hm), hv⟩
  | write => exact ⟨hb, hr, hv⟩
  | free _ _ _ _ hf =>
    obtain ⟨-, -, -, -, rfl, -⟩ := hf; exact ⟨hb, hr, hv⟩
  | freeRaw hraw =>
    have hne : b ≠ _ := fun e => hr (e ▸ hraw)
    exact ⟨(List.mem_erase_of_ne hne).mpr hb, fun hm => hr (List.mem_of_mem_erase hm), hv⟩
  | reserve hres =>
    obtain ⟨hn, -, -, ⟨-, hP, -⟩, rfl, -⟩ := hres
    have hne := hfresh hn hP
    exact ⟨List.mem_cons_of_mem _ hb, hr, fun hm => (List.mem_cons.mp hm).elim hne hv⟩
  | freeReserved hres =>
    have hne : b ≠ _ := fun e => hv (e ▸ hres)
    exact ⟨(List.mem_erase_of_ne hne).mpr hb, hr, fun hm => hv (List.mem_of_mem_erase hm)⟩

/-! ## The layout of what a call reads -/

/-- **The layout of a call's state over the global invariant** (trusted,
docs/TRUST.md), with read roots `R` and its caller's reserved blocks
`resv`: the bytes lay out the view off some exceptions (`LaidOff`),
none of them an object the call reads from its tokens and the roots
(`CallState.Reads`); and the caller's reserved blocks pending, neither
raw nor reserved by the call. So every object the call reads is encoded
at its address, every object is at an object address and apart from the
others, and the blocks and pending blocks are as `AllocView.WF` has
them; an object the call does not read need not be encoded (one on the
deletion list, whose header the worklist has overwritten, or another
thread's private object midway through an update, as `RunState.Laid`
has them), nor need its references be objects (no `LeanHeap.Closed`). -/
def CallState.ReadsLaid (A : AddrProfile) (R : Nat → Prop) (resv : List (Nat × Nat))
    (s : CallState) : Prop :=
  (∃ X : Nat → Prop, s.view.LaidOff A X s.bytes ∧
    ∀ c o, s.Reads R c → s.view.heap c = some o → ¬ X c) ∧
  ∀ b ∈ resv, b ∈ s.view.pending ∧ b ∉ s.raw ∧ b ∉ s.resv

section ReadsLaid

variable {R R' : Nat → Prop} {resv resv' : List (Nat × Nat)} {s t : CallState}

/-- An object the call reads is encoded at its address. -/
theorem CallState.ReadsLaid.objAt (h : s.ReadsLaid A R resv) {c : Nat} {o : Obj}
    (hc : s.Reads R c) (ho : s.view.heap c = some o) : ObjAt A s.bytes c o := by
  obtain ⟨⟨X, hl, hX⟩, -⟩ := h
  exact hl.1.objAt ho (hX c o hc ho)

/-- Every object is at an object address with room for a header. -/
theorem CallState.ReadsLaid.ok (h : s.ReadsLaid A R resv) {c : Nat} {o : Obj}
    (ho : s.view.heap c = some o) : ObjAddrOK A c o.extent ∧ 8 ≤ o.extent := by
  obtain ⟨⟨X, hl, -⟩, -⟩ := h
  exact hl.1.ok ho

/-- The layout off some exceptions. -/
theorem CallState.ReadsLaid.laidOff (h : s.ReadsLaid A R resv) :
    ∃ X, s.view.LaidOff A X s.bytes := ⟨_, h.1.choose_spec.1⟩

/-- A state whose bytes lay out the whole view. -/
theorem CallState.ReadsLaid.of_laid (hV : s.view.Laid A s.bytes)
    (hres : ∀ b ∈ resv, b ∈ s.view.pending ∧ b ∉ s.raw ∧ b ∉ s.resv) : s.ReadsLaid A R resv :=
  ⟨⟨fun _ => False, hV.laidOff, fun _ _ _ _ h => h⟩, hres⟩

/-- On the same view and bytes, reading no more. -/
theorem CallState.ReadsLaid.mono (h : s.ReadsLaid A R resv) (hv : t.view = s.view)
    (hd : t.bytes = s.bytes) (hr : ∀ c, t.Reads R' c → s.Reads R c)
    (hres : ∀ b ∈ resv', b ∈ t.view.pending ∧ b ∉ t.raw ∧ b ∉ t.resv) : t.ReadsLaid A R' resv' := by
  obtain ⟨⟨X, hl, hX⟩, -⟩ := h
  refine ⟨⟨X, by rw [hv, hd]; exact hl, fun c o hc ho => hX c o (hr c hc) (by rw [← hv]; exact ho)⟩,
    hres⟩

/-- **The layout carries over a transition** that keeps every layout
whose exceptions are none of the objects the state reads, and whose next
state reads what the state read or what is at an address that had no
object: the exceptions cut down to the state's objects
(`AllocView.LaidOff.present`), so whatever the transition adds at a free
address is encoded. -/
theorem CallState.ReadsLaid.next (h : s.ReadsLaid A R resv)
    (hV : ∀ X : Nat → Prop, (∀ c o, s.Reads R c → s.view.heap c = some o → ¬ X c) →
      s.view.LaidOff A X s.bytes → t.view.LaidOff A X t.bytes)
    (hb : ∀ c, t.Reads R c → s.Reads R c ∨ s.view.heap c = none)
    (hres : ∀ b ∈ resv, b ∈ t.view.pending ∧ b ∉ t.raw ∧ b ∉ t.resv) : t.ReadsLaid A R resv := by
  obtain ⟨⟨X, hl, hX⟩, -⟩ := h
  refine ⟨⟨fun c => X c ∧ (s.view.heap c).isSome, hV _ (fun c o hc ho hx => hX c o hc ho hx.1)
    hl.present, fun c o hc _ hx => ?_⟩, hres⟩
  simp only at hx
  rcases hb c hc with hc' | hn
  · cases hs : s.view.heap c with
    | none => rw [hs] at hx; simp at hx
    | some o' => exact hX c o' hc' hs hx.1
  · rw [hn] at hx; simp at hx

/-- What a transition's next state reads, from tokens and roots the
state read or at addresses without an object, through objects that are
the state's with their bodies or whose references the state reads: the
state read, or is at an address that had no object. -/
theorem CallState.reads_back
    (hroot : ∀ q, 0 < t.held q ∨ R q → s.Reads R q ∨ s.view.heap q = none)
    (hbody : ∀ b ob', t.view.heap b = some ob' → (∃ ob, s.view.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, s.Reads R c) :
    ∀ c, t.Reads R c → s.Reads R c ∨ s.view.heap c = none := fun _ hc =>
  Reachable.back_fresh hroot (fun b ob' c hb hob' hm => by
    rcases hbody b ob' hob' with ⟨ob, hob, he⟩ | hr
    · rcases hb with hb | hb
      · exact .inl (.edge hb hob (he ▸ hm))
      · rw [hb] at hob; cases hob
    · exact .inl (hr c hm)) hc

end ReadsLaid

/-! ## A run over the global invariant -/

section Run

variable {E : RuntimeEnv A} {G R : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {resv : List (Nat × Nat)}

/-- Every operation keeps the layout of what the call reads, when what
the next state reads the state read or is fresh (`StepBack`, which every
operation over the global invariant gives, `CallStep.callGlobal`). -/
theorem CallStep.readsLaid {s t : CallState} (hs : CallStep E G s t) (hl : s.ReadsLaid A R resv)
    (hraw : ∀ b ∈ s.raw, b ∈ s.view.pending) (hresv : ∀ b ∈ s.resv, b ∈ s.view.pending)
    (hb : StepBack R s t) : t.ReadsLaid A R resv := by
  obtain ⟨X, hX⟩ := hl.laidOff
  exact hl.next (fun _ _ hV => hs.laidOff hV hraw hresv) hb.1 fun b hm =>
    hs.reservedKeep hX (hl.2 b hm).1 (hl.2 b hm).2.1 (hl.2 b hm).2.2

/-- **A legal run over the global invariant keeps the layout of what the
call reads**, for read roots `R` that include the call's globals, each
step meeting its ledger condition (`RunLedgerOK`), which gives the
invariant at each state and what each step reads (`CallStep.callGlobal`). -/
theorem LegalRun.readsLaid {G₀ : Nat → Prop} {s t : CallState} {tr : List CallState}
    (hr : LegalRun E G₀ s tr t) (hG₀ : ∀ g, G₀ g → R g) :
    ∀ {K : List InFlight}, RunLedgerOK G₀ L D s tr → CallGlobal ext L D s K →
      s.ReadsLaid A R resv → t.ReadsLaid A R resv := by
  induction hr with
  | refl s => exact fun _ _ h => h
  | step hs _ ih =>
    intro K hok h hl
    obtain ⟨hok₁, hok₂⟩ := hok
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ hok₁ h
    exact ih hok₂ h₁ (hs.readsLaid hl h.raw_pending h.resv_pending hb)

/-- At a return, the state on the result. -/
theorem CallPost.readsLaid {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : RunLedgerOK G₀ L D (CallState.entry args V rd) obs.states)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : CallPost E G₀ P args V rd obs (.ok (r, V', rd'))) :
    (⟨V', rd', resultRefs r, [], []⟩ : CallState).ReadsLaid A R resv := by
  obtain ⟨-, -, t, hrun, rfl, rfl, hheld, hraw, hresv⟩ := h
  have ht := hrun.readsLaid hG₀ hok h₀ hl
  refine ht.mono rfl rfl (fun c hc => ?_) fun b hb => ?_
  · unfold CallState.Reads at hc ⊢; rw [hheld]; exact hc
  · obtain ⟨h1, -, -⟩ := ht.2 b hb
    exact ⟨h1, List.not_mem_nil, List.not_mem_nil⟩

end Run

end LeanObjectModel
