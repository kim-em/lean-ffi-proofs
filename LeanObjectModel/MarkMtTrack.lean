/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkMtCall
public import LeanObjectModel.RelyPublish

/-!
# The call's own marking among other threads is the sequential walk

`MarkMtCall.Inv` tracks what the call's walk has marked; this file tracks
the walk itself. Among other threads' steps the call's record takes the
iterations the sequential walk from its root over the heap at its start
takes (`MarkRun` from `MarkWalk.start H₀ w`): the objects it pops that
it reserves are as the replay has them (they are reserved, and only the
walk writes them), and every other object it pops, a field of a marked
object outside the `MarkSet`, is allocated and shared both at the start
and now (the reserved parent's owning edge keeps it allocated, and no
step makes a shared count unshared). The walk's own iterations write
only the count words of what they mark, and other threads' steps write
no byte of what the call's record reserves, in a laid-out heap.

So a walk run to its finish returns as the contract's mark event says
(`MarkRet`, `OwnStepM.markMtTrack`), and a walk whose growth request is
refused fails as the contract's `markFailed` end says (`MarkFailRet`,
`MarkMtCall.Track.fail`). The invariant is `MarkMtCall.Track`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The sequential walk on two heaps -/

/-- Pushes keep the heap, and their lists are the lists' alone. -/
theorem MarkWalk.foldl_push_lists (l : List Nat) {s s' : MarkWalk} (ht : s.todo = s'.todo)
    (hc : s.cap = s'.cap) (hr : s.reqs = s'.reqs) (hd : s.done = s'.done) :
    (l.foldl MarkWalk.push s).todo = (l.foldl MarkWalk.push s').todo ∧
      (l.foldl MarkWalk.push s).cap = (l.foldl MarkWalk.push s').cap ∧
      (l.foldl MarkWalk.push s).reqs = (l.foldl MarkWalk.push s').reqs ∧
      (l.foldl MarkWalk.push s).done = (l.foldl MarkWalk.push s').done := by
  induction l generalizing s s' with
  | nil => exact ⟨ht, hc, hr, hd⟩
  | cons x l ih =>
    apply ih <;> simp only [MarkWalk.push] <;> rw [ht, hc] <;> split <;> simp [hr, hd]

/-- **An iteration on one heap is one on another** that agrees with it
at the popped word, or classifies it as skipped too: the two iterations
leave the same lists. -/
theorem MarkStep.transfer {P : Int → Bool} {f : Int → Int} {s t : MarkWalk} (Hr : LeanHeap)
    (h : MarkStep P f s t)
    (hx : ∀ x rest, s.todo = x :: rest → ¬ IsScalar x →
      Hr x = s.heap x ∨ ((∃ o, s.heap x = some o ∧ P o.1.rc = false) ∧
        ∃ o, Hr x = some o ∧ P o.1.rc = false)) :
    ∃ t', MarkStep P f { s with heap := Hr } t' ∧ t'.todo = t.todo ∧ t'.cap = t.cap ∧
      t'.reqs = t.reqs ∧ t'.done = t.done := by
  cases h with
  | @skip x rest he hsk =>
    refine ⟨{ s with heap := Hr, todo := rest }, .skip he ?_, rfl, rfl, rfl, rfl⟩
    by_cases hs : IsScalar x
    · exact .inl hs
    rcases hsk with hs' | ⟨o, ho, hp⟩
    · exact absurd hs' hs
    rcases hx x rest he hs with e | ⟨-, o', ho', hp'⟩
    · exact .inr ⟨o, show Hr x = some o by rw [e]; exact ho, hp⟩
    · exact .inr ⟨o', ho', hp'⟩
  | @mark x rest o he hns ho hp =>
    rcases hx x rest he hns with e | ⟨⟨o', ho', hp'⟩, -⟩
    · refine ⟨_, .mark he hns (show Hr x = some o by rw [e]; exact ho) hp, ?_⟩
      exact MarkWalk.foldl_push_lists _ rfl rfl rfl rfl
    · rw [ho] at ho'; cases ho'; rw [hp] at hp'; cases hp'

/-! ## The invariant -/

/-- **What the call's record `r` of its walk from `w`, over the heap
`H₀` and bytes `rd₀` at its start, tracks at `s`**: `w` an object
(`H₀ w` none at a scalar), of its `MarkSet` `M`; the record's lists
those of a run of the sequential walk from `w` over `H₀` (the replay);
every field of an object of `M` outside `M` allocated and shared, at the
start and at `s` (the boundary, which the walk skips on both heaps);
and every byte of an object of `M`'s extent at the start as it was,
but for the count word of one the walk has written. -/
def MarkMtCall.TrackRec (H₀ : LeanHeap) (rd₀ : ByteReader) (w : Nat) (M : List Nat) (r : Marking)
    (s : RunState) : Prop :=
  (IsScalar w → H₀ w = none) ∧ w ∈ M ∧
    (∃ t, MarkRun isUnshared markMtRc (.start H₀ w) t ∧ t.todo = r.todo ∧ t.cap = r.cap ∧
      t.reqs = r.reqs ∧ t.done = r.done) ∧
    (∀ c ∈ M, ∀ o, H₀ c = some o → ∀ x ∈ o.2.refs, x ∉ M →
      (∃ ox, H₀ x = some ox ∧ isUnshared ox.1.rc = false) ∧
        ∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∧
    ∀ c ∈ M, ∀ o, H₀ c = some o → ∀ y, c ≤ y → y < c + o.extent → (c ∉ r.done ∨ c + 4 ≤ y) →
      s.g.rd y = rd₀ y

/-- **The call's walk among other threads, tracked** (`MarkMtCall.Inv`,
and `MarkMtCall.TrackRec` of its one record). -/
def MarkMtCall.Track (H₀ : LeanHeap) (rd₀ : ByteReader) (w : Nat) (M : List Nat) (s : RunState) :
    Prop :=
  MarkMtCall.Inv H₀ w M s ∧ ∀ r, s.g.marks.filter (·.byCall) = [r] → MarkMtCall.TrackRec H₀ rd₀ w M r s

/-- The record of the walk's invariant is the call's one record. -/
theorem MarkMtCall.Inv.rec {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) {r : Marking} (hc : s.g.marks.filter (·.byCall) = [r]) :
    r.root = w ∧ r.res = M ∧ r.failed = false ∧ MarkSet isUnshared H₀ w M ∧ (∀ x ∈ r.done, x ∈ M) ∧
      r.done.Nodup ∧ ∀ c ∈ M, s.g.V.heap c = (H₀.markRc r.done markMtRc) c := by
  obtain ⟨r', hc', h1⟩ := h
  rw [hc] at hc'; cases hc'; exact h1

/-- An object of `M` at the start is at the walk's heap with the same body
and extent. -/
theorem MarkMtCall.Inv.at_heap {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) {c : Nat} (hc : c ∈ M) {o : Obj} (ho : H₀ c = some o) :
    ∃ oc, s.g.V.heap c = some oc ∧ oc.2 = o.2 ∧ oc.extent = o.extent := by
  obtain ⟨r, -, -, -, -, -, -, -, hH⟩ := h
  have e := hH c hc
  by_cases hd : c ∈ r.done
  · have hs : (H₀.markRc r.done markMtRc) c = some ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
      simp [LeanHeap.markRc, hd, ho]
    refine ⟨({ o.1 with rc := markMtRc o.1.rc }, o.2), by rw [e, hs], rfl, ?_⟩
    obtain ⟨o₁, h₁, hx⟩ := LeanHeap.markRc_extent hs
    rw [ho] at h₁; cases h₁; exact hx
  · exact ⟨o, by rw [e]; simp [LeanHeap.markRc, hd, ho], rfl, rfl⟩

/-- An object of `M` is reserved by the call's record. -/
theorem MarkMtCall.Inv.reservedByCall {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) {c : Nat} (hc : c ∈ M) : s.g.CallReserved c := by
  obtain ⟨r, hcf, -, hres, -⟩ := h
  have hr := List.mem_filter.mp (by rw [hcf]; exact List.mem_singleton_self r)
  exact ⟨r, hr.1, hr.2, by rw [hres]; exact hc⟩

/-- **The boundary stays allocated and shared** across a step that keeps
the call's reservation's entries, from the discipline after it: a
reserved object's field is an owning edge (it is visible, so it has no
`stale` slot), whose target is allocated (`GlobalCount.owning_live`).
At a general run index `P`; `MarkMtCall.boundary_live` is its instance at `P = ⊥`. -/
theorem MarkMtCall.boundary_liveP {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s' : RunState}
    (hd' : DisciplineP Q Pw hf s') {r : Marking} (hr : r ∈ s'.g.marks) (hb : r.byCall = true)
    {c : Nat} (hc : c ∈ r.res) {oc : Obj} (hoc : s'.g.V.heap c = some oc) {x : Nat}
    (hx : x ∈ oc.2.refs) : (s'.g.V.heap x).isSome := by
  have hv := hd'.callReserved_visible hr hb hc
  have h0 := hd'.noStale hv x
  have hpos : 0 < oc.2.refs.count x := List.count_pos_iff.mpr hx
  exact (hd'.inv.1.owning_live hoc (by omega)).1

/-- **The boundary stays allocated and shared** across a step that keeps
the call's reservation's entries, from the discipline after it: a
reserved object's field is an owning edge (it is visible, so it has no
`stale` slot), whose target is allocated (`GlobalCount.owning_live`). -/
theorem MarkMtCall.boundary_live {Q : Nat → Prop} {hf : Nat → Nat} {s' : RunState}
    (hd' : Discipline Q hf s') {r : Marking} (hr : r ∈ s'.g.marks) (hb : r.byCall = true)
    {c : Nat} (hc : c ∈ r.res) {oc : Obj} (hoc : s'.g.V.heap c = some oc) {x : Nat}
    (hx : x ∈ oc.2.refs) : (s'.g.V.heap x).isSome :=
  MarkMtCall.boundary_liveP hd' hr hb hc hoc hx

/-- **A step that leaves the call's walk alone keeps it tracked**: one
that keeps the call's records, the entries and bytes of what they
reserve, and every shared count shared, into a state of the discipline.
At a general run index `P`; `MarkMtCall.Track.frame` is its instance at `P = ⊥`. -/
theorem MarkMtCall.Track.frameP {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {H₀ : LeanHeap} {rd₀ : ByteReader}
    {w : Nat} {M : List Nat} {s s' : RunState} (hT : MarkMtCall.Track H₀ rd₀ w M s)
    (hd' : DisciplineP Q Pw hf s')
    (hcm : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall))
    (hkeep : ∀ x, s.g.CallReserved x → s'.g.V.heap x = s.g.V.heap x)
    (hbytes : ∀ x, s.g.CallReserved x → ∀ o, s.g.V.heap x = some o → Agree s.g.rd s'.g.rd x o.extent)
    (hsh : ∀ x o o', s.g.V.heap x = some o → s'.g.V.heap x = some o' → isUnshared o.1.rc = false →
      isUnshared o'.1.rc = false) :
    MarkMtCall.Track H₀ rd₀ w M s' := by
  obtain ⟨hI, hR⟩ := hT
  refine ⟨hI.keep hcm hkeep, fun r hc' => ?_⟩
  have hc : s.g.marks.filter (·.byCall) = [r] := by rw [← hcm]; exact hc'
  obtain ⟨hsc, hwM, hrep, hbd, hby⟩ := hR r hc
  obtain ⟨-, hres, -, -, -, -, -⟩ := hI.rec hc
  have hr' := List.mem_filter.mp (by rw [hc']; exact List.mem_singleton_self r)
  refine ⟨hsc, hwM, hrep, fun c hcM o ho x hx hxM => ?_, fun c hcM o ho y h1 h2 h3 => ?_⟩
  · obtain ⟨h0, ox, hox, hu⟩ := hbd c hcM o ho x hx hxM
    refine ⟨h0, ?_⟩
    obtain ⟨oc, hoc, hb, -⟩ := hI.at_heap hcM ho
    have hoc' : s'.g.V.heap c = some oc := by rw [hkeep c (hI.reservedByCall hcM)]; exact hoc
    have hl := MarkMtCall.boundary_liveP hd' hr'.1 (by simpa using hr'.2) (by rw [hres]; exact hcM) hoc'
      (x := x) (by rw [hb]; exact hx)
    obtain ⟨ox', hox'⟩ := Option.isSome_iff_exists.mp hl
    exact ⟨ox', hox', hsh x ox ox' hox hox' hu⟩
  · obtain ⟨oc, hoc, -, he⟩ := hI.at_heap hcM ho
    rw [hbytes c (hI.reservedByCall hcM) oc hoc y h1 (by omega)]
    exact hby c hcM o ho y h1 h2 h3

/-- **A step that leaves the call's walk alone keeps it tracked**: one
that keeps the call's records, the entries and bytes of what they
reserve, and every shared count shared, into a state of the discipline. -/
theorem MarkMtCall.Track.frame {Q : Nat → Prop} {hf : Nat → Nat} {H₀ : LeanHeap} {rd₀ : ByteReader}
    {w : Nat} {M : List Nat} {s s' : RunState} (hT : MarkMtCall.Track H₀ rd₀ w M s)
    (hd' : Discipline Q hf s')
    (hcm : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall))
    (hkeep : ∀ x, s.g.CallReserved x → s'.g.V.heap x = s.g.V.heap x)
    (hbytes : ∀ x, s.g.CallReserved x → ∀ o, s.g.V.heap x = some o → Agree s.g.rd s'.g.rd x o.extent)
    (hsh : ∀ x o o', s.g.V.heap x = some o → s'.g.V.heap x = some o' → isUnshared o.1.rc = false →
      isUnshared o'.1.rc = false) :
    MarkMtCall.Track H₀ rd₀ w M s' :=
  MarkMtCall.Track.frameP hT hd' hcm hkeep hbytes hsh

/-- **Another thread's step keeps the call's walk tracked**, from a
laid-out state of the discipline.
At a general run index `P`; `OtherStep.markMtTrack` is its instance at `P = ⊥`. -/
theorem OtherStepP.markMtTrack {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf)
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) : MarkMtCall.Track H₀ rd₀ w M s' :=
  hT.frameP (h.discipline hd).2.1 h.callMarks (fun _ hx => (h.callFrame hd hx).1)
    (fun _ hx _ ho => h.callBytes hd hl.1 hx ho) fun _ _ _ ho ho' hu => h.step.shared_fwd ho ho' hu

/-- **Another thread's step keeps the call's walk tracked**, from a
laid-out state of the discipline. -/
theorem OtherStep.markMtTrack {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hl : s.Laid A hf)
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) : MarkMtCall.Track H₀ rd₀ w M s' :=
  OtherStepP.markMtTrack h hd hl hT

/-- **An own step from between the start and the finish keeps the walk
tracked, or is the finish**, the call idle after it and the contract's
mark event's return there (`MarkRet`, its requests the record's), from a
laid-out state of the discipline.
At a general run index `P`; `OwnStepM.markMtTrack` is its instance at `P = ⊥`. -/
theorem OwnStepM.markMtTrackP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf)
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    MarkMtCall.Track H₀ rd₀ w M s' ∨
      (s'.g.CallIdle ∧ ∀ r ∈ s.g.marks, r.byCall = true →
        MarkRet H₀ rd₀ w r.reqs s'.g.V.heap s'.g.rd) := by
  have hd' := (h.discipline_mut hQ₀ hM hd).2.1
  have hmc := h.markMtCallP hd hT.1
  obtain ⟨hI, hR⟩ := hT
  have hni := hI.notIdle
  obtain ⟨r, hc, hw, hres, hfl, hM, hdn, hnd, hH⟩ := hI
  have hI : MarkMtCall.Inv H₀ w M s := ⟨r, hc, hw, hres, hfl, hM, hdn, hnd, hH⟩
  obtain ⟨hsc, hwM, ⟨tr, hrun, et, ec, er, ed⟩, hbd, hby⟩ := hR r hc
  have hPf : ∀ rc, isUnshared rc = true → isUnshared (markMtRc rc) = false :=
    fun _ h => isUnshared_markMtRc h
  have hIR := MarkInv.start.run hPf hsc hrun
  -- a step of another thread's record leaves the call's walk alone
  have hother : ∀ {Q' : Nat → Prop}, MarkSplit A Q' s.g s'.g →
      s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall) →
      MarkMtCall.Track H₀ rd₀ w M s' := fun hstep hcm =>
    MarkMtCall.Track.frameP ⟨hI, hR⟩ hd' hcm
      (fun _ hx => (hstep.callFrame hcm hd.disjoint hx (hd.reservedLive _ hx.reserved)).1)
      (fun _ hx _ ho => hstep.callBytes hcm hd.disjoint hl.1 hx ho)
      fun _ _ _ ho ho' hu => by
        rw [hstep.shared_fwd ho hu] at ho'; cases ho'; exact hu
  cases h with
  | prim _ _ _ _ _ _ _ hid => exact absurd hid hni
  | alloc _ _ _ _ _ _ _ _ _ hid => exact absurd hid hni
  | update _ _ _ _ _ _ _ hid => exact absurd hid hni
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hid _ => exact absurd hid hni
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hid, _, _⟩ := hrefx
    exact absurd hid hni
  | walk step others calls one hmine hmt hht c0 p0 =>
    have hstep := step
    cases step with
    | @start w' o' M' parked b _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
      exfalso
      cases b
      · have := congrArg List.length others
        rw [hmk, List.filter_append] at this
        simp at this
      · rw [hmk, List.filter_append, hc] at one
        simp at one
    | @step i ri t x rest S hi _ hx hst _ hy _ hW _ _ _ _ _ _ hmk =>
      left
      cases hb : ri.byCall
      · exact hother hstep (by rw [hmk]; exact List.filter_set_of_false hi hb hb)
      · have e := GState.callRecord hc hi hb
        subst e
        have hc' : s'.g.marks.filter (·.byCall) =
            [{ ri with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done }] := by
          rw [hmk]; exact List.filter_set_single hi hc hb
        have hI' := hmc.resolve_right fun h' => by
          rw [GState.callIdle_iff.mp h'.1] at hc'; cases hc'
        obtain ⟨u, hu⟩ := hst.done_prefix
        have hN : t.done.drop ri.done.length = u := by
          show t.done.drop (ri.walk s.g.V.heap).done.length = u
          rw [← hu, List.drop_left]
        rw [hN] at hy hW
        have hdone : t.done = ri.done ++ u := by rw [← hu]; rfl
        have huM : ∀ y ∈ u, y ∈ M := fun y hyu => by rw [← hres]; exact (hy y hyu).1
        -- the replay takes the iteration the record takes
        have hwalk : ({ ri.walk s.g.V.heap with heap := tr.heap } : MarkWalk) = tr := by
          cases tr; simp_all [Marking.walk]
        obtain ⟨t', hst', e1, e2, e3, e4⟩ := MarkStep.transfer tr.heap hst fun x' rest' he' hns => by
          by_cases hxM : x' ∈ M
          · left
            show tr.heap x' = s.g.V.heap x'
            rw [hIR.heap, ed]; exact (hH x' hxM).symm
          · right
            have hx'tr : x' ∈ tr.todo := by
              rw [et]; exact (show ri.todo = x' :: rest' from he') ▸ List.mem_cons_self
            rcases hIR.todo x' hx'tr with rfl | ⟨c', hcd, o, ho, hpush⟩
            · exact absurd hwM hxM
            · have hcM : c' ∈ M := hdn c' (ed ▸ hcd)
              have hxr : x' ∈ o.2.refs := ObjBody.mem_refs_iff.mpr ⟨hpush, hns⟩
              obtain ⟨⟨ox, hox, hu₀⟩, ox', hox', hu'⟩ := hbd c' hcM o ho x' hxr hxM
              have hxd : x' ∉ tr.done := fun h => hxM (hdn x' (ed ▸ h))
              refine ⟨⟨ox', hox', hu'⟩, ox, ?_, hu₀⟩
              rw [hIR.heap]; simp [LeanHeap.markRc, hxd, hox]
        rw [hwalk] at hst'
        refine .intro hI' fun r₁ hc₁ => ?_
        rw [hc'] at hc₁; cases hc₁
        refine ⟨hsc, hwM, ⟨t', hrun.snoc hst', e1, e2, e3, e4⟩, fun c' hcM o ho x' hx' hxM => ?_,
          fun c' hcM o ho y h1 h2 h3 => ?_⟩
        · obtain ⟨h0, ox, hox, hu₀⟩ := hbd c' hcM o ho x' hx' hxM
          refine ⟨h0, ox, ?_, hu₀⟩
          rw [hW.1]
          have hxu : x' ∉ u := fun h => hxM (huM x' h)
          simp [LeanHeap.markRc, hxu, hox]
        · show s'.g.rd y = rd₀ y
          rw [hW.2.1 y fun c'' hc'' => ?_]
          · refine hby c' hcM o ho y h1 h2 (h3.imp_left fun h hcd => h ?_)
            show c' ∈ t.done
            rw [hdone]; exact List.mem_append_left _ hcd
          · refine Classical.byContradiction fun hne => ?_
            have hlo : c'' ≤ y ∧ y < c'' + 4 := by omega
            by_cases e : c'' = c'
            · subst e
              rcases h3 with h3 | h3
              · exact h3 (show c'' ∈ t.done by rw [hdone]; exact List.mem_append_right _ hc'')
              · omega
            · obtain ⟨oc, hoc, -, hext⟩ := hI.at_heap hcM ho
              obtain ⟨o₂, ho₂, -⟩ := hM.live (huM c'' hc'')
              obtain ⟨oc'', hoc'', -, -⟩ := hI.at_heap (huM c'' hc'') ho₂
              have h8 := (hl.1.2.1 c'' oc'' hoc'').2
              rcases hl.1.2.2 c' c'' oc oc'' hoc hoc'' (Ne.symm e) with h | h <;> omega
    | @fail i ri t x rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
      left
      cases hb : ri.byCall
      · exact hother hstep (by rw [hmk]; exact List.filter_set_of_false hi hb hb)
      · exfalso
        rw [hmk] at calls
        have := (calls _ (List.mem_append_right _
          (List.mem_set (List.getElem?_eq_some_iff.mp hi).1 _)) hb).1
        simp at this
    | @finish i ri hi hf0 he hpub hV hrd _ _ _ _ _ _ hmk _ hall =>
      right
      have hbc : ri.byCall = true :=
        OwnWalk.erased_byCall ⟨hstep, others, calls, one, hmine, hmt, hht, c0, p0⟩ hi hmk
      have e := GState.callRecord hc hi hbc
      subst e
      have hidle : s'.g.CallIdle := by
        have h1 := List.countP_eraseIdx_add (fun r : Marking => r.byCall) s.g.marks i hi
        have h2 : s.g.marks.countP (fun r : Marking => r.byCall) = 1 := by
          rw [List.countP_eq_length_filter, hc]; rfl
        simp only [hbc, ↓reduceIte] at h1
        rw [GState.callIdle_iff, hmk, ← List.length_eq_zero_iff, ← List.countP_eq_length_filter]
        omega
      refine ⟨hidle, fun r₂ hr₂ hb₂ => ?_⟩
      have e₂ : r₂ = ri := by
        have : r₂ ∈ s.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr₂, hb₂⟩
        rw [hc] at this; exact List.mem_singleton.mp this
      subst e₂
      have hin : ∀ c ∈ r₂.done, c ∈ M := hdn
      refine ⟨tr, hrun, by rw [et, he], er, fun c hcd => ?_, fun c hcd o ho => ?_,
        fun c hcd o ho y h1 h2 => ?_⟩
      · rw [ed] at hcd
        rw [hV, hH c (hin c hcd), hIR.heap, ed]
      · rw [ed] at hcd
        obtain ⟨o', ho', hobj, -⟩ := hpub c hcd
        rw [hH c (hin c hcd)] at ho'
        simp only [LeanHeap.markRc, hcd, ↓reduceIte, ho, Option.map_some,
          Option.some.injEq] at ho'
        rw [hrd]
        have hb := hobj.2.2.1
        rw [← ho'] at hb
        exact BytesAt.prefix hb
      · rw [ed] at hcd
        rw [hrd]
        exact hby c (hin c hcd) o ho y (by omega) h2 (.inr h1)

/-- **An own step from between the start and the finish keeps the walk
tracked, or is the finish**, the call idle after it and the contract's
mark event's return there (`MarkRet`, its requests the record's), from a
laid-out state of the discipline. -/
theorem OwnStepM.markMtTrack {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf s) (hl : s.Laid A hf)
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    MarkMtCall.Track H₀ rd₀ w M s' ∨
      (s'.g.CallIdle ∧ ∀ r ∈ s.g.marks, r.byCall = true →
        MarkRet H₀ rd₀ w r.reqs s'.g.V.heap s'.g.rd) :=
  OwnStepM.markMtTrackP h hQ₀ hM hd hl hT

/-- **The call's own walk starts tracked**: an own step from an idle
state to one that is not starts the call's record, from the step's heap
and bytes, its root an unshared object. No scalar premise: the root is not
a scalar, its start step's count word (`CountWordAt`, `MarkSplit.start`)
being at an aligned address (`ObjAddrOK.aligned`).
At a general run index `P`; `OwnStepM.markMtTrack_start'` is its instance at `P = ⊥`. -/
theorem OwnStepM.markMtTrack_startP' {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true := by
  have hd' := (h.discipline_mut hQ₀ hM hd).2.1
  obtain ⟨w, M, hI, o, ho, hu⟩ := h.markMtCall_start hd.inv hidle hb
  refine ⟨w, M, ⟨hI, fun r hc => ?_⟩, ?_, o, ho, hu⟩
  · obtain ⟨hw, hres, -, hM, hdn, -, hH⟩ := hI.rec hc
    have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)
    rcases h.facts_or hd.inv with hF | hwk
    · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
    have hnil := GState.callIdle_iff.mp hidle
    have hstep := hwk.step
    cases hstep with
    | @start w₁ o₁ M₁ parked b _ _ _ _ _ _ hV hrd _ _ _ _ _ _ hmk hcw _ =>
      have hr0 : r = ⟨w₁, M₁, [w₁], markWorklistInline, [], [], false, parked, b, none⟩ := by
        have : r ∈ s'.g.marks.filter (·.byCall) := by rw [hc]; exact List.mem_singleton_self r
        rw [hmk, List.filter_append, hnil] at this
        simp only [List.nil_append, List.mem_filter, List.mem_singleton] at this
        exact this.1
      subst hr0
      simp only at hw hres
      subst hw hres
      have hV' : s'.g.V.heap = s.g.V.heap := by rw [hV]
      have hsc : IsScalar w₁ → s.g.V.heap w₁ = none := fun hs => by
        obtain ⟨-, -, haddr, -⟩ := hcw
        have := haddr.aligned
        unfold IsScalar at hs
        omega
      refine ⟨hsc, hM.root o ho hu, ⟨_, .refl _, rfl, rfl, rfl, rfl⟩,
        fun c hcM oc hoc x hx hxM => ?_, fun c _ _ _ y _ _ _ => by rw [hrd]⟩
      have hl := MarkMtCall.boundary_liveP hd' hr.1 (by simpa using hr.2) (x := x) hcM
        (by rw [hV']; exact hoc) hx
      rw [hV'] at hl
      obtain ⟨ox, hox⟩ := Option.isSome_iff_exists.mp hl
      have hsh : isUnshared ox.1.rc = false := by
        cases e : isUnshared ox.1.rc
        · rfl
        · exact absurd (hM.closed c hcM oc hoc x hx ox hox e) hxM
      exact ⟨⟨ox, hox, hsh⟩, ox, by rw [hV']; exact hox, hsh⟩
    | @step i ri t x rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
      exfalso; apply hb
      have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
      rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
        hnil]
      exact hri
    | @fail i ri t x rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
      exfalso; apply hb
      have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
      rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
        hnil]
      exact hri
    | @finish i ri hi _ _ _ _ _ _ _ _ _ _ _ hmk _ _ =>
      exfalso
      have := hwk.erased_byCall hi hmk
      rw [hidle ri (List.mem_of_getElem? hi)] at this; cases this
  · obtain ⟨r, hc, hw, -⟩ := hI
    have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)
    exact ⟨r, hr.1, by simpa using hr.2, hw⟩

/-- **The call's own walk starts tracked**, with a scalar premise it does
not need (`OwnStepM.markMtTrack_startP'` asks none).
At a general run index `P`; `OwnStepM.markMtTrack_start` is its instance at `P = ⊥`. -/
theorem OwnStepM.markMtTrack_startP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) (_hsc : ∀ a, IsScalar a → s.g.V.heap a = none) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStepM.markMtTrack_startP' h hQ₀ hM hd hidle hb

/-- **The call's own walk starts tracked**, with no scalar premise
(`OwnStepM.markMtTrack_startP'` at `P = ⊥`). -/
theorem OwnStepM.markMtTrack_start' {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStepM.markMtTrack_startP' h hQ₀ hM hd hidle hb

/-- **The call's own walk starts tracked**, with a scalar premise it does
not need (`OwnStepM.markMtTrack_start'` asks none). -/
theorem OwnStepM.markMtTrack_start {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) (_hsc : ∀ a, IsScalar a → s.g.V.heap a = none) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStepM.markMtTrack_start' h hQ₀ hM hd hidle hb

/-- **The walk between its start and its finish stays tracked**, laid
out, in the discipline, the call's own steps at `Q₀ ⊆ Q` with the
frame's references on `Q \ Q₀`.
At a general run index `P`; `GRun.markMtTrackM` is its instance at `P = ⊥`. -/
theorem GRun.markMtTrackMP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf) {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat}
    {M : List Nat} (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    DisciplineP Q Pw hf s' ∧ s'.Laid A hf ∧ MarkMtCall.Track H₀ rd₀ w M s' := by
  induction h with
  | done => exact ⟨hd, hl, hT⟩
  | own hs _ ih =>
    exact ih (hs.1.discipline_mut hQ₀ hM hd).2.1 (OwnStepM.laidP hs.1 hd hl)
      ((hs.1.markMtTrackP hQ₀ hM hd hl hT).resolve_right fun h => hs.2 h.1)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hl) (hs.markMtTrack hd hl hT)

/-- **The walk between its start and its finish stays tracked**, laid
out, in the discipline, the call's own steps at `Q₀ ⊆ Q` with the
frame's references on `Q \ Q₀`. -/
theorem GRun.markMtTrackM {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf s) (hl : s.Laid A hf) {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat}
    {M : List Nat} (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    Discipline Q hf s' ∧ s'.Laid A hf ∧ MarkMtCall.Track H₀ rd₀ w M s' :=
  GRun.markMtTrackMP h hQ₀ hM hd hl hT

/-- **The walk between its start and its finish stays tracked**, laid
out, in the discipline (`GRun.markMtTrackM` at one protected set). -/
theorem GRun.markMtTrack {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat}
    {M : List Nat} (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    Discipline Q hf s' ∧ s'.Laid A hf ∧ MarkMtCall.Track H₀ rd₀ w M s' :=
  GRun.markMtTrackM h (fun _ h => h) (fun _ h h' => absurd h h') hd hl hT

/-- **The call's walk failing at a growth request is the contract's
failed mark** (`MarkFailRet`), from a tracked, laid-out state of the
discipline: a split step (`MarkSplit`) after which the call has a failed
record whose requests are `prior ++ [n]` is the `fail` arm on the call's
record (a start, an iteration or a finish leaves every record of the
call unfailed, and a step on another thread's record leaves the call's
as it was, unfailed), its `k`-th request the failing one (`k =
prior.length + 1`, the record keeping the first `k`). The replay takes
the failing iteration (`MarkStep.transfer`, as an iteration's own
step), so the sequential walk fails there (`MarkFails`); the step writes
only the count words of what it marks (`MarkWrites`), apart from every
other object of the call's reservation in a laid-out heap; what the
walk marked before it is laid out at the step (visible and reserved off
the deletion list), its count word `markMtRc`'s; and what the walk has
not marked keeps its entry and bytes.
At a general run index `P`; `MarkMtCall.Track.fail` is its instance at `P = ⊥`. -/
theorem MarkMtCall.Track.failP {Pw : Nat → Prop} {Q Q' : Nat → Prop} {hf : Nat → Nat} {s : RunState} {g' : GState}
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat} {prior : List Nat} {n : Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf)
    (h : MarkSplit A Q' s.g g')
    (hfl : ∃ r ∈ g'.marks, r.byCall = true ∧ r.failed = true ∧ r.reqs = prior ++ [n]) :
    MarkFailRet H₀ rd₀ w prior n g'.V.heap g'.rd := by
  obtain ⟨hI, hR⟩ := hT
  obtain ⟨r, hc, hw, hres, hfl0, hM, hdn, hnd, hH⟩ := hI
  have hI : MarkMtCall.Inv H₀ w M s := ⟨r, hc, hw, hres, hfl0, hM, hdn, hnd, hH⟩
  obtain ⟨hsc, hwM, ⟨tr, hrun, et, ec, er, ed⟩, hbd, hby⟩ := hR r hc
  have hPf : ∀ rc, isUnshared rc = true → isUnshared (markMtRc rc) = false :=
    fun _ h => isUnshared_markMtRc h
  have hIR := MarkInv.start.run hPf hsc hrun
  have hcall : ∀ q ∈ s.g.marks, q.byCall = true → q.failed = false := fun q hq hb => by
    have : q ∈ s.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hq, hb⟩
    rw [hc, List.mem_singleton] at this
    rw [this]; exact hfl0
  obtain ⟨rf, hrf, hbf, hff, hrqf⟩ := hfl
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk _ _ =>
    exfalso
    rw [hmk] at hrf
    rcases List.mem_append.mp hrf with h | h
    · rw [hcall _ h hbf] at hff; cases hff
    · rw [List.mem_singleton] at h; subst h; cases hff
  | step hi hf0 _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
    exfalso
    rw [hmk] at hrf
    rcases List.mem_or_eq_of_mem_set hrf with h | h
    · rw [hcall _ h hbf] at hff; cases hff
    · subst h; simp only [hf0] at hff; cases hff
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk _ _ _ =>
    exfalso
    rw [hmk] at hrf
    rw [hcall _ (List.mem_of_mem_eraseIdx hrf) hbf] at hff; cases hff
  | @fail i ri t x rest S k hi _ _ hst hk _ hy _ hW _ _ _ _ _ _ hmk _ =>
    rw [hmk] at hrf
    rcases List.mem_or_eq_of_mem_set hrf with h | h
    · rw [hcall _ h hbf] at hff; cases hff
    subst h
    have hb : ri.byCall = true := hbf
    have e := GState.callRecord hc hi hb
    subst e
    have hkl : k = prior.length + 1 := by
      have := congrArg List.length hrqf
      simp only [List.length_take, List.length_append, List.length_singleton] at this
      omega
    subst hkl
    obtain ⟨u, hu⟩ := hst.done_prefix
    have hN : t.done.drop ri.done.length = u := by
      show t.done.drop (ri.walk s.g.V.heap).done.length = u
      rw [← hu, List.drop_left]
    rw [hN] at hy hW
    have hdone : t.done = ri.done ++ u := by rw [← hu]; rfl
    have huM : ∀ y ∈ u, y ∈ M := fun y hyu => by rw [← hres]; exact (hy y hyu).1
    -- the replay takes the failing iteration
    have hwalk : ({ ri.walk s.g.V.heap with heap := tr.heap } : MarkWalk) = tr := by
      cases tr; simp_all [Marking.walk]
    obtain ⟨t', hst', e1, e2, e3, e4⟩ := MarkStep.transfer tr.heap hst fun x' rest' he' hns => by
      by_cases hxM : x' ∈ M
      · left
        show tr.heap x' = s.g.V.heap x'
        rw [hIR.heap, ed]; exact (hH x' hxM).symm
      · right
        have hx'tr : x' ∈ tr.todo := by
          rw [et]; exact (show ri.todo = x' :: rest' from he') ▸ List.mem_cons_self
        rcases hIR.todo x' hx'tr with rfl | ⟨c', hcd, o, ho, hpush⟩
        · exact absurd hwM hxM
        · have hcM : c' ∈ M := hdn c' (ed ▸ hcd)
          have hxr : x' ∈ o.2.refs := ObjBody.mem_refs_iff.mpr ⟨hpush, hns⟩
          obtain ⟨⟨ox, hox, hu₀⟩, ox', hox', hu'⟩ := hbd c' hcM o ho x' hxr hxM
          have hxd : x' ∉ tr.done := fun h => hxM (hdn x' (ed ▸ h))
          refine ⟨⟨ox', hox', hu'⟩, ox, ?_, hu₀⟩
          rw [hIR.heap]; simp [LeanHeap.markRc, hxd, hox]
    rw [hwalk] at hst'
    have hIt := MarkInv.start.run hPf hsc (hrun.snoc hst')
    have hnd' : (ri.done ++ u).Nodup := by rw [← hdone, ← e4]; exact hIt.nodup
    have hdisj : ∀ c ∈ ri.done, c ∉ u := fun c hc hcu =>
      (List.nodup_append.mp hnd').2.2 c hc c hcu rfl
    have hmemM : ∀ c ∈ t'.done, c ∈ M := fun c hcd => by
      rw [e4, hdone] at hcd
      rcases List.mem_append.mp hcd with h | h
      · exact hdn c h
      · exact huM c h
    have hheap : ∀ c ∈ M, g'.V.heap c = H₀.markRc (ri.done ++ u) markMtRc c := fun c hcM => by
      rw [← LeanHeap.markRc_append fun c hcu hcd => hdisj c hcd hcu, hW.1]
      show (if c ∈ u then _ else _) = (if c ∈ u then _ else _)
      rw [hH c hcM]
    -- the step writes only the count words of what it marks
    have hfr : ∀ c ∈ M, ∀ o, H₀ c = some o → ∀ y, c ≤ y → y < c + o.extent → (c ∉ u ∨ c + 4 ≤ y) →
        g'.rd y = s.g.rd y := by
      intro c' hcM o ho y h1 h2 h3
      refine hW.2.1 y fun c'' hc'' => Classical.byContradiction fun hne => ?_
      have hlo : c'' ≤ y ∧ y < c'' + 4 := by omega
      by_cases e : c'' = c'
      · subst e
        rcases h3 with h3 | h3
        · exact h3 hc''
        · omega
      · obtain ⟨oc, hoc, -, hext⟩ := hI.at_heap hcM ho
        obtain ⟨o₂, ho₂, -⟩ := hM.live (huM c'' hc'')
        obtain ⟨oc'', hoc'', -, -⟩ := hI.at_heap (huM c'' hc'') ho₂
        have h8 := (hl.1.2.1 c'' oc'' hoc'').2
        rcases hl.1.2.2 c' c'' oc oc'' hoc hoc'' (Ne.symm e) with h | h <;> omega
    have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self ri)
    refine ⟨t', ⟨tr, hrun, hst', by rw [er]; exact hk.1, by rw [e3]; exact hk.2⟩,
      by rw [e3]; exact hrqf, ⟨fun c hcd => ?_, fun c hcd o ho => ?_, fun c hcd o ho y h1 h2 => ?_⟩,
      fun M' hM' c hc' hnd'' => ?_⟩
    · rw [hheap c (hmemM c hcd), hIt.heap, e4, hdone]
    · have hcM := hmemM c hcd
      rw [e4, hdone] at hcd
      rcases List.mem_append.mp hcd with hcd | hcu
      · -- marked before the step: laid out there, its count word kept
        have hxR := hI.reservedByCall hcM
        have hnD := (hd.reserved c hxR.reserved).2.2
        have hvis := hd.callReserved_visible hr.1 hb (by rw [hres]; exact hcM)
        obtain ⟨oc, hoc, hb₂, hext⟩ := hI.at_heap hcM ho
        have hoc' : oc = ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
          rw [hH c hcM] at hoc
          simp only [LeanHeap.markRc, hcd, ↓reduceIte, ho, Option.map_some, Option.some.injEq] at hoc
          exact hoc.symm
        have hobj := hl.1.1 c oc hoc fun h => h.elim hnD (· hvis)
        have hB : BytesAt s.g.rd c (rcBytes (markMtRc o.1.rc)) := by
          have := hobj.2.2.1
          rw [hoc'] at this
          exact BytesAt.prefix this
        have h8 := (hl.1.2.1 c oc hoc).2
        intro j hj
        rw [rcBytes_length] at hj
        rw [hfr c hcM o ho (c + j) (by omega) (by omega) (.inl (hdisj c hcd))]
        exact hB j (by rw [rcBytes_length]; exact hj)
      · have hnr : c ∉ ri.done := fun h => hdisj c h hcu
        exact hW.2.2 c hcu o (by rw [hH c hcM]; simp [LeanHeap.markRc, hnr, ho])
    · have hcM := hmemM c hcd
      rw [hfr c hcM o ho y (by omega) h2 (.inr h1)]
      exact hby c hcM o ho y (by omega) h2 (.inr h1)
    · have hcM : c ∈ M := (hM.mem_iff hM' c).mpr hc'
      rw [e4, hdone] at hnd''
      have hnr : c ∉ ri.done := fun h => hnd'' (List.mem_append_left _ h)
      have hnu : c ∉ u := fun h => hnd'' (List.mem_append_right _ h)
      refine ⟨by rw [hheap c hcM]; simp [LeanHeap.markRc, hnr, hnu], fun o ho y h1 h2 => ?_⟩
      rw [hfr c hcM o ho y h1 h2 (.inl hnu)]
      exact hby c hcM o ho y h1 h2 (.inl hnr)

/-- **The call's walk failing at a growth request is the contract's
failed mark** (`MarkFailRet`), from a tracked, laid-out state of the
discipline: a split step (`MarkSplit`) after which the call has a failed
record whose requests are `prior ++ [n]` is the `fail` arm on the call's
record (a start, an iteration or a finish leaves every record of the
call unfailed, and a step on another thread's record leaves the call's
as it was, unfailed), its `k`-th request the failing one (`k =
prior.length + 1`, the record keeping the first `k`). The replay takes
the failing iteration (`MarkStep.transfer`, as an iteration's own
step), so the sequential walk fails there (`MarkFails`); the step writes
only the count words of what it marks (`MarkWrites`), apart from every
other object of the call's reservation in a laid-out heap; what the
walk marked before it is laid out at the step (visible and reserved off
the deletion list), its count word `markMtRc`'s; and what the walk has
not marked keeps its entry and bytes. -/
theorem MarkMtCall.Track.fail {Q Q' : Nat → Prop} {hf : Nat → Nat} {s : RunState} {g' : GState}
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat} {prior : List Nat} {n : Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) (hd : Discipline Q hf s) (hl : s.Laid A hf)
    (h : MarkSplit A Q' s.g g')
    (hfl : ∃ r ∈ g'.marks, r.byCall = true ∧ r.failed = true ∧ r.reqs = prior ++ [n]) :
    MarkFailRet H₀ rd₀ w prior n g'.V.heap g'.rd :=
  MarkMtCall.Track.failP hT hd hl h hfl

/-- `OwnStepM.markMtTrack` at one protected set (`OwnStep`). -/
theorem OwnStep.markMtTrack {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hl : s.Laid A hf)
    {H₀ : LeanHeap} {rd₀ : ByteReader} {w : Nat} {M : List Nat}
    (hT : MarkMtCall.Track H₀ rd₀ w M s) :
    MarkMtCall.Track H₀ rd₀ w M s' ∨
      (s'.g.CallIdle ∧ ∀ r ∈ s.g.marks, r.byCall = true →
        MarkRet H₀ rd₀ w r.reqs s'.g.V.heap s'.g.rd) :=
  OwnStepM.markMtTrack h (fun _ h => h) (fun _ h h' => absurd h h') hd hl hT

/-- `OwnStepM.markMtTrack_start'` at one protected set (`OwnStep`): no
scalar premise. -/
theorem OwnStep.markMtTrack_start' {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStepM.markMtTrack_start' h (fun _ h => h) (fun _ h h' => absurd h h') hd hidle hb

/-- `OwnStepM.markMtTrack_start` at one protected set (`OwnStep`), with a
scalar premise it does not need (`OwnStep.markMtTrack_start'`). -/
theorem OwnStep.markMtTrack_start {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) (_hsc : ∀ a, IsScalar a → s.g.V.heap a = none) :
    ∃ w M, MarkMtCall.Track s.g.V.heap s.g.rd w M s' ∧
      (∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) ∧
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStep.markMtTrack_start' h hd hidle hb

end LeanObjectModel
