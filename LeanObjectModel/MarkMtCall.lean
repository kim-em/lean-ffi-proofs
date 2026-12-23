/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkSplitRun

/-!
# The call's own marking among other threads realizes `lean_mark_mt`

A call runs `lean_mark_mt` as its own steps (`OwnStepM.walk`): a start
appending its record (`Marking.byCall`), iterations, and a finish erasing
it, other threads' steps interleaving between them. This file proves that
such a walk, run to its finish, has marked what the sequential contract
marks, on the objects it marks: from the start's state, the walk's
objects are the `MarkSet` of its root over that state's heap, and at the
finish each of them holds `markMtRc` of its count there, its count word
written so (`MarkMtCall.realize_ret`).

The comparison is local: the sequential contract (`MarkResults`' `ret`)
fixes every other object's entry and byte too, which other threads'
steps change meanwhile, and every byte of the marked objects, which the
reservation's byte frame keeps only while they are reserved and in a
laid-out heap (`OtherStep.callBytes`; `MarkMtTrack.lean` carries it, with
the walk's replay, into the contract's mark event's return, `MarkRet`), so what is compared is the contract's result projected to the marked
objects' entries and count words (`MarkResults.ret_local`: the contract's
return gives exactly this restriction). No other object's entry is
written by the walk (each iteration writes what its record reserves,
`MarkSplit.step`), which the discipline's frame of the call's own steps
states.

The walk runs from a state of the discipline at which the call is idle,
its own steps between its start and its finish keeping its record (the
call does nothing else while it marks: its other steps ask it idle), and
its record ends at a finish, not at a caught failure (the callers
modelled let `std::bad_alloc` propagate, `OwnStepM.walk`'s `calls`). The
proof is an invariant of the states between the start and the finish
(`MarkMtCall.Inv`): the call's one record, what it has marked among what
it reserves, each once, and its reservation's entries the start's with
the marked counts written. Another thread's step keeps it, as it keeps
what the call's records reserve (`OtherStep.callFrame`); an iteration of
the call's own walk on its record keeps it; an iteration of another
record's keeps it as another thread's would (`MarkSplit.callFrame`). At
the finish every object the record reserves is marked
(`MarkSplit.finish`'s `res ⊆ done`), and the finish's encodings give the
count words.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The call's records and its idleness -/

theorem GState.callIdle_iff {g : GState} : g.CallIdle ↔ g.marks.filter (·.byCall) = [] := by
  rw [List.filter_eq_nil_iff]
  exact ⟨fun h r hr => by simp [h r hr], fun h r hr => by simpa using h r hr⟩

theorem List.filter_set_of_false {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat} {a b : α}, l[i]? = some b → p a = false → p b = false →
      (l.set i a).filter p = l.filter p
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, 0, a, b, h, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [ha, hb]
  | x :: l, i + 1, a, b, h, ha, hb => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.filter_cons]
    rw [List.filter_set_of_false h ha hb]

theorem List.filter_set_single {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat} {a b : α}, l[i]? = some b → l.filter p = [b] → p a = true →
      (l.set i a).filter p = [a]
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, 0, a, b, h, hf, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hx : p x = true := by
      cases hx : p x
      · have : x ∈ (x :: l).filter p := by rw [hf]; exact List.mem_singleton_self _
        simp [hx] at this
      · rfl
    simp only [List.filter_cons, hx, ↓reduceIte, List.cons.injEq, true_and] at hf
    simp [ha, hf]
  | x :: l, i + 1, a, b, h, hf, ha => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.filter_cons]
    cases hx : p x
    · simp only [List.filter_cons, hx] at hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.filter_set_single h hf ha
    · simp only [List.filter_cons, hx, ↓reduceIte, List.cons.injEq] at hf
      have hbm : b ∈ l.filter p :=
        List.mem_filter.mpr ⟨List.mem_of_getElem? h, by rw [← hf.1]; exact hx⟩
      rw [hf.2] at hbm; cases hbm

/-- The record at an index, of the call's, is its one record. -/
theorem GState.callRecord {g : GState} {r b : Marking} {i : Nat}
    (hc : g.marks.filter (·.byCall) = [r]) (hi : g.marks[i]? = some b) (hb : b.byCall = true) :
    b = r := by
  have : b ∈ g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨List.mem_of_getElem? hi, hb⟩
  rw [hc] at this; exact List.mem_singleton.mp this

/-! ## The invariant between the start and the finish -/

/-- **Where the call's walk is between its start and its finish**, from
the start's heap `H₀`: the call has one record, rooted at `w`, reserving
`M`, the `MarkSet` of `w` over `H₀`, in progress; what it has marked is
among `M`, each once; and each object of `M` is `H₀`'s, its count
written (`markMtRc`) when marked. -/
def MarkMtCall.Inv (H₀ : LeanHeap) (w : Nat) (M : List Nat) (s : RunState) : Prop :=
  ∃ r : Marking, s.g.marks.filter (·.byCall) = [r] ∧ r.root = w ∧ r.res = M ∧
    r.failed = false ∧ MarkSet isUnshared H₀ w M ∧ (∀ x ∈ r.done, x ∈ M) ∧ r.done.Nodup ∧
    ∀ c ∈ M, s.g.V.heap c = (H₀.markRc r.done markMtRc) c

/-- **The sequential contract's return, on what it marks**: a return of
`lean_mark_mt` from `w` over `V` and `rd` (`MarkResults`' `ret`) is
`MarkMtCall.Ret` on its `MarkSet`: the local form compares exactly the
contract's result restricted to the marked objects. -/
theorem MarkResults.ret_local {w : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : MarkResults isUnshared markMtRc w V rd (.ret V' rd')) :
    ∃ M, MarkMtCall.Ret V.heap w M V'.heap rd' := by
  obtain ⟨M, hM, hW⟩ := h
  exact ⟨M, hM, fun c _ => by rw [hW.1], fun c hc o ho => hW.2.2 c hc o ho⟩

theorem MarkMtCall.Inv.notIdle {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) : ¬ s.g.CallIdle := fun hi => by
  obtain ⟨r, hc, -⟩ := h
  rw [GState.callIdle_iff.mp hi] at hc; cases hc

/-- A step that keeps the call's records and what they reserve keeps the
invariant. -/
theorem MarkMtCall.Inv.keep {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s s' : RunState}
    (h : MarkMtCall.Inv H₀ w M s)
    (hcm : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall))
    (hkeep : ∀ x, s.g.CallReserved x → s'.g.V.heap x = s.g.V.heap x) :
    MarkMtCall.Inv H₀ w M s' := by
  obtain ⟨r, hc, hw, hres, hf, hM, hdn, hnd, hH⟩ := h
  refine ⟨r, by rw [hcm, hc], hw, hres, hf, hM, hdn, hnd, fun c hcM => ?_⟩
  have hr : r ∈ s.g.marks := (List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)).1
  have hb : r.byCall = true := (List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)).2
  rw [hkeep c ⟨r, hr, hb, by rw [hres]; exact hcM⟩]
  exact hH c hcM

/-- **Another thread's step keeps the walk's invariant**: it keeps the
call's records and what they reserve (`OtherStep.callFrame`).
At a general run index `P`; `OtherStep.markMtCall` is its instance at `P = ⊥`. -/
theorem OtherStepP.markMtCall {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineP Q Pw hf s) {H₀ : LeanHeap} {w : Nat}
    {M : List Nat} (hI : MarkMtCall.Inv H₀ w M s) : MarkMtCall.Inv H₀ w M s' :=
  hI.keep h.callMarks fun _ hx => (h.callFrame hd hx).1

/-- **Another thread's step keeps the walk's invariant**: it keeps the
call's records and what they reserve (`OtherStep.callFrame`). -/
theorem OtherStep.markMtCall {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat}
    {M : List Nat} (hI : MarkMtCall.Inv H₀ w M s) : MarkMtCall.Inv H₀ w M s' :=
  OtherStepP.markMtCall h hd hI

/-- The written counts of the start's objects: marking `N` more of `M`
after `D`, each object of `M` holding `H₀`'s marked through `D`, gives
`H₀`'s marked through `D ++ N`. -/
theorem LeanHeap.markRc_more {H₀ H : LeanHeap} {D N : List Nat} {c : Nat}
    (hc : H c = (H₀.markRc D markMtRc) c) (hdn : ∀ x ∈ N, x ∉ D) :
    (H.markRc N markMtRc) c = (H₀.markRc (D ++ N) markMtRc) c := by
  by_cases hN : c ∈ N
  · have hD : c ∉ D := hdn c hN
    simp only [LeanHeap.markRc, hN, ↓reduceIte, List.mem_append, hD, false_or] at hc ⊢
    rw [hc]
  · simp only [LeanHeap.markRc, hN, ↓reduceIte, List.mem_append, or_false] at hc ⊢
    exact hc

/-- **An own step from between the start and the finish**: it keeps the
walk's invariant, or it is the finish, the call idle after it and the
walk's result there.
At a general run index `P`; `OwnStepM.markMtCall` is its instance at `P = ⊥`. -/
theorem OwnStepM.markMtCallP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : DisciplineP Q Pw hf s) {H₀ : LeanHeap} {w : Nat}
    {M : List Nat} (hI : MarkMtCall.Inv H₀ w M s) :
    MarkMtCall.Inv H₀ w M s' ∨ (s'.g.CallIdle ∧ MarkMtCall.Ret H₀ w M s'.g.V.heap s'.g.rd) := by
  have hni := hI.notIdle
  obtain ⟨r, hc, hw, hres, hfl, hM, hdn, hnd, hH⟩ := hI
  have hI : MarkMtCall.Inv H₀ w M s := ⟨r, hc, hw, hres, hfl, hM, hdn, hnd, hH⟩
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
    -- a step whose record is another thread's keeps the call's records and reservation
    have hframe : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall) →
        MarkMtCall.Inv H₀ w M s' := fun hcm =>
      hI.keep hcm fun _ hx => (hstep.callFrame hcm hd.disjoint hx (hd.reservedLive _ hx.reserved)).1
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
      · exact hframe (by rw [hmk]; exact List.filter_set_of_false hi hb hb)
      · have e := GState.callRecord hc hi hb
        subst e
        obtain ⟨u, hu⟩ := hst.done_prefix
        have hN : t.done.drop ri.done.length = u := by
          show t.done.drop (ri.walk s.g.V.heap).done.length = u
          rw [← hu, List.drop_left]
        rw [hN] at hy hW
        -- what the iteration marks: nothing, or its popped object, unmarked before
        have hu1 : u = [] ∨ ∃ x o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = true ∧ u = [x] := by
          rcases hst.marked with h0 | ⟨y, rest', o, -, -, hoy, hpy, h1⟩
          · rw [show (ri.walk s.g.V.heap).done = ri.done from rfl, hN] at h0
            exact .inl h0
          · rw [show (ri.walk s.g.V.heap).done = ri.done from rfl, hN] at h1
            exact .inr ⟨y, o, hoy, hpy, h1⟩
        have hnew : ∀ x ∈ u, x ∉ ri.done := by
          rcases hu1 with h0 | ⟨y, o, hoy, hpy, h1⟩
          · intro x hx; rw [h0] at hx; cases hx
          · intro x hx hxd
            rw [h1, List.mem_singleton] at hx; subst hx
            have hxM := hdn x hxd
            have hH' := hH x hxM
            obtain ⟨o₀, ho₀, hu₀⟩ := hM.live hxM
            rw [hoy] at hH'
            simp only [LeanHeap.markRc, hxd, ↓reduceIte, ho₀, Option.map_some,
              Option.some.injEq] at hH'
            rw [hH'] at hpy
            simp [isUnshared_markMtRc hu₀] at hpy
        have hund : u.Nodup := by
          rcases hu1 with h0 | ⟨y, -, -, -, h1⟩
          · rw [h0]; exact List.nodup_nil
          · rw [h1]; simp
        have hdone : t.done = ri.done ++ u := by
          rw [← hu]; rfl
        refine ⟨{ ri with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done },
          by rw [hmk]; exact List.filter_set_single hi hc hb, hw, hres, hfl, hM,
          fun x hx => ?_, ?_, fun c hcM => ?_⟩
        · show x ∈ M
          rw [show ({ ri with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done } :
            Marking).done = t.done from rfl, hdone] at hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact hdn x h1
          · rw [← hres]; exact (hy x h1).1
        · show t.done.Nodup
          rw [hdone]
          exact List.nodup_append.mpr ⟨hnd, hund, fun a ha b hb e => hnew b hb (e ▸ ha)⟩
        · show s'.g.V.heap c = (H₀.markRc t.done markMtRc) c
          rw [hW.1, hdone]
          exact LeanHeap.markRc_more (hH c hcM) hnew
    | @fail i ri t x rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
      left
      cases hb : ri.byCall
      · exact hframe (by rw [hmk]; exact List.filter_set_of_false hi hb hb)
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
      have hin : ∀ c ∈ M, c ∈ ri.done := fun c hcM => hall c (by rw [hres]; exact hcM)
      refine ⟨hidle, hM, fun c hcM => ?_, fun c hcM o ho => ?_⟩
      · rw [hV, hH c hcM]
        simp [LeanHeap.markRc, hin c hcM, hcM]
      · obtain ⟨o', ho', hobj, -⟩ := hpub c (hin c hcM)
        rw [hH c hcM] at ho'
        simp only [LeanHeap.markRc, hin c hcM, ↓reduceIte, ho, Option.map_some,
          Option.some.injEq] at ho'
        rw [hrd]
        have hb := hobj.2.2.1
        rw [← ho'] at hb
        exact BytesAt.prefix hb

/-- **An own step from between the start and the finish**: it keeps the
walk's invariant, or it is the finish, the call idle after it and the
walk's result there. -/
theorem OwnStepM.markMtCall {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat}
    {M : List Nat} (hI : MarkMtCall.Inv H₀ w M s) :
    MarkMtCall.Inv H₀ w M s' ∨ (s'.g.CallIdle ∧ MarkMtCall.Ret H₀ w M s'.g.V.heap s'.g.rd) :=
  OwnStepM.markMtCallP h hd hI

/-- **The call's own walk starts**: an own step from an idle state to
one that is not is the start of the call's record, from the step's heap:
its objects the `MarkSet` of its root there, none marked yet. -/
theorem OwnStepM.markMtCall_start {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle) (hb : ¬ s'.g.CallIdle) :
    ∃ w M, MarkMtCall.Inv s.g.V.heap w M s' ∧ ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true := by
  rcases h.facts_or hinv with hF | hw
  · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
  have hnil := GState.callIdle_iff.mp hidle
  have hstep := hw.step
  cases hstep with
  | @start w o M parked b ho hu _ hM _ _ hV _ _ _ _ _ _ _ hmk _ =>
    cases b
    · exfalso
      have := congrArg List.length hw.others
      rw [hmk, List.filter_append] at this
      simp at this
    · refine ⟨w, M, ⟨⟨w, M, [w], markWorklistInline, [], [], false, parked, true, none⟩,
        by rw [hmk, List.filter_append, hnil]; rfl, rfl, rfl, rfl, hM,
        fun _ h => (by cases h), List.nodup_nil, fun c _ => ?_⟩, o, ho, hu⟩
      rw [hV]; simp [LeanHeap.markRc]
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
    have := hw.erased_byCall hi hmk
    rw [hidle ri (List.mem_of_getElem? hi)] at this; cases this

/-- **The walk between its start and its finish**: a run of other
threads' steps and the call's own steps, none of which leaves the call
idle, from a state of the discipline where the walk is in progress,
keeps the discipline and the walk's invariant: its own steps protecting
`Q₀`, the rest of `Q` held by the caller's frame (`hM`).
At a general run index `P`; `GRun.markMtCallM` is its instance at `P = ⊥`. -/
theorem GRun.markMtCallMP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf s) {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) : DisciplineP Q Pw hf s' ∧ MarkMtCall.Inv H₀ w M s' := by
  induction h with
  | done => exact ⟨hd, hI⟩
  | own hs _ ih =>
    exact ih (hs.1.discipline_mut hQ₀ hM hd).2.1
      ((hs.1.markMtCallP hd hI).resolve_right fun h => hs.2 h.1)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.markMtCall hd hI)

/-- **The walk between its start and its finish**: a run of other
threads' steps and the call's own steps, none of which leaves the call
idle, from a state of the discipline where the walk is in progress,
keeps the discipline and the walk's invariant: its own steps protecting
`Q₀`, the rest of `Q` held by the caller's frame (`hM`). -/
theorem GRun.markMtCallM {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) : Discipline Q hf s' ∧ MarkMtCall.Inv H₀ w M s' :=
  GRun.markMtCallMP h hQ₀ hM hd hI

/-- **The walk between its start and its finish**, its own steps
protecting the discipline's `Q` (`GRun.markMtCallM`).
At a general run index `P`; `GRun.markMtCall` is its instance at `P = ⊥`. -/
theorem GRun.markMtCallP {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf) c p s s')
    (hd : DisciplineP Q Pw hf s) {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) : DisciplineP Q Pw hf s' ∧ MarkMtCall.Inv H₀ w M s' :=
  h.markMtCallMP (fun _ h => h) (fun _ h h' => absurd h h') hd hI

/-- **The walk between its start and its finish**, its own steps
protecting the discipline's `Q` (`GRun.markMtCallM`). -/
theorem GRun.markMtCall {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) : Discipline Q hf s' ∧ MarkMtCall.Inv H₀ w M s' :=
  GRun.markMtCallP h hd hI

/-- **The call's own `lean_mark_mt` among other threads realizes the
contract's return on what it marks.** From a state of the discipline at
which the call is idle, an own step starting its walk (the call not idle
after it), a run of other threads' steps and the call's own steps that
keep the walk in progress (none leaves the call idle: the call does
nothing else while it marks), and an own step after which the call is
idle again (the finish): the record the start appends, of the call's,
has a root `w` and reserves the `MarkSet` `M` of `w` over the heap at
the start, each of whose objects holds, at the finish,
`markMtRc` of its count at the start, its count word so written
(`MarkMtCall.Ret`: the contract's return restricted to the marked
objects, `MarkResults.ret_local`). Other threads' steps change other
objects meanwhile, which the contract's whole-heap comparison would see;
the objects the walk marks they leave as they are. -/
theorem MarkMtCall.realize_ret {Q : Nat → Prop} {hf c₀ p₀ c p c₁ p₁ : Nat → Nat}
    {s s₀ s₁ s₂ : RunState} (hd : Discipline Q hf s) (hidle : s.g.CallIdle)
    (hst : OwnStep A Ψ Q hf c₀ p₀ s s₀) (hb₀ : ¬ s₀.g.CallIdle)
    (hrun : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s₀ s₁)
    (hfin : OwnStep A Ψ Q hf c₁ p₁ s₁ s₂) (hidle₂ : s₂.g.CallIdle) :
    ∃ w M, (∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w ∧ r.res = M) ∧
      MarkMtCall.Ret s.g.V.heap w M s₂.g.V.heap s₂.g.rd := by
  obtain ⟨w, M, hI₀, -⟩ := hst.markMtCall_start hd.inv hidle hb₀
  have hrec : ∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w ∧ r.res = M := by
    obtain ⟨r, hc, hw, hres, -⟩ := hI₀
    have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)
    exact ⟨r, hr.1, hr.2, hw, hres⟩
  obtain ⟨hd₁, hI₁⟩ := hrun.markMtCall (hst.discipline hd).2.1 hI₀
  rcases hfin.markMtCall hd₁ hI₁ with hI₂ | ⟨-, hR⟩
  · exact absurd hidle₂ hI₂.notIdle
  · exact ⟨w, M, hrec, hR⟩

/-- `OwnStepM.markMtCall` at one protected set (`OwnStep`). -/
theorem OwnStep.markMtCall {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat}
    {M : List Nat} (hI : MarkMtCall.Inv H₀ w M s) :
    MarkMtCall.Inv H₀ w M s' ∨ (s'.g.CallIdle ∧ MarkMtCall.Ret H₀ w M s'.g.V.heap s'.g.rd) :=
  OwnStepM.markMtCall h hd hI

/-- `OwnStepM.markMtCall_start` at one protected set (`OwnStep`). -/
theorem OwnStep.markMtCall_start {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle) (hb : ¬ s'.g.CallIdle) :
    ∃ w M, MarkMtCall.Inv s.g.V.heap w M s' ∧ ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true :=
  OwnStepM.markMtCall_start h hinv hidle hb

end LeanObjectModel
