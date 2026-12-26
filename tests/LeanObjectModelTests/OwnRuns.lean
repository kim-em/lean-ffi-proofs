/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# The call's own runs, on a small heap

Non-vacuity of the call's own runs (`OwnRuns.lean`) on `RelySteps`'
heap: the constructor `P` (at `0x400`, count 1, referencing the shared
box `B` at `0x40`) is now the call's, the box its caller's. From this
state of the discipline the call can retire `P` (`OwnStep.retireRun`,
`AllocStep.retire`: `P`'s block becomes the call's raw token, its edge
to the box the call's reference; no ledger entry is from `P`,
`Discipline.noSrc_of_mine`), or drop it (`OwnStep.decRefRun`, the drop
freeing `P` and decrementing the box), each a run of the call's own
steps with every premise discharged.

The drop's domain is also derived from the discipline and the layout
(`Discipline.dropPreGlobal`), with only its ledger and storage
conditions given; and the drop is taken by a callee the call passes `P`
to, nested in the call's run (`GRun.nest`): the callee's frame is the
caller's (the call keeps nothing), the callee's own step is the call's.
-/

namespace LeanObjectModelTests.OwnRuns

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.RelySteps

private abbrev A : AddrProfile := .aarch64_va48

/-- The call holds `P`; its caller holds the box. -/
def s (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], []⟩, other,
    fun _ => False, fun _ => False, none⟩

theorem discipline (rd : ByteReader) : Discipline Q caller (s rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V₀ (heldOf [(0x400, 1), (0x40, 2)]) [] [] from
    ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    simp only [s, other, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2]
  committed := RunState.committed_of_nil rfl fun q => by
    simp only [s, other, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₀
  present a ha := by obtain rfl := footprint ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root (by decide)
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem tokens (rd : ByteReader) : (s rd).g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [s, V₀] at hb

theorem notQ : ¬ Q 0x400 := fun h => absurd (footprint h) (by decide)

/-- **`P` retired** by the call, one own step: its block a pending raw
token of the call's, the call holding the box's reference `P` held. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ s', GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) (single 0x400)
      (fun q => P.2.refs.count q) (s rd) s' ∧ s'.g.V.heap 0x400 = none ∧
      (0x400, 16) ∈ s'.g.V.pending ∧ (0x400, 16) ∈ s'.g.raw ∧ s'.mineTok (0x400, 16) ∧
      s'.mine 0x40 = 1 ∧ s'.mine 0x400 = 0 :=
  ⟨_, (OwnStep.retireRun (s rd) (discipline rd) (hV.laid.laidOff (X := fun _ => False)) (tokens rd) (o := P) rfl rfl
      (show (0x400, P.extent) ∈ V₀.blocks by decide) (StaleOnly.nil _)
      (show 1 ≤ other 0x400 by decide) notQ (hV.1.objAt rfl) (GState.callIdle_nil rfl)).anyM,
    by simp [AllocView.retire, LeanHeap.erase],
    by simp [AllocView.retire, P, Obj.extent, align8, Layout.ctorObjsOff],
    by simp [P, Obj.extent, align8, Layout.ctorObjsOff],
    ⟨.inr (by simp [s]), by simp [P, Obj.extent, align8, Layout.ctorObjsOff]⟩,
    show other 0x40 + P.2.refs.count 0x40 - single 0x400 0x40 = 1 by decide,
    show other 0x400 + P.2.refs.count 0x400 - single 0x400 0x400 = 0 by decide⟩

/-- **`P` dropped** by the call, one own step: the drop frees it
(`Prim.decRef`, its deletion included) and decrements the box. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ L', GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) (single 0x400) (fun _ => 0) (s rd)
      ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q - single 0x400 q, L', [], [], [], [], [], []⟩,
        fun q => other q - single 0x400 q, fun _ => False, fun _ => False, none⟩ :=
  let ⟨L', h⟩ := OwnStep.decRefRun (Q := Q) (hf := caller) (env := OtherStep A [] Q caller) (s rd)
    (pre hV) (drop rd) (show 1 ≤ other 0x400 by decide)
    (fun x _ hq hx hpos => by
      obtain rfl := footprint hq
      have : (s rd).g.V.heap 0x40 = some (RelySteps.box (-3)) := show V₀.heap 0x40 = _ by decide
      rw [this] at hx; cases hx; exact absurd hpos (by decide)) (GState.callIdle_nil rfl)
  ⟨L', h.anyM⟩

/-- **The drop's domain derived** from the discipline and the layout
(`Discipline.dropPreGlobal`): only that `P` is allocator-backed,
of a kind the deletion frees, are given. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    DropPreGlobal A held₀ other [] [] 0x400 V₀ rd :=
  (discipline rd).dropPreGlobal (A := A) (hV.laid.laidOff) (show 1 ≤ other 0x400 by decide)
    fun c hc o ho => by
      obtain rfl := exhausts_eq hc
      have e : (s rd).g.V.heap 0x400 = some P := show V₀.heap 0x400 = some P by decide
      rw [e] at ho; cases ho
      exact ⟨⟨16, by simp [s, V₀]⟩, fun h => absurd rfl h, fun _ _ => by simp [P]⟩

/-- **A callee's run nested in the call's** (`GRun.nest`): the call
passes `P` to a callee (`(s rd).callee other`, the call keeping nothing,
so the callee's frame is the caller's), which drops it, one own step of
the callee's (`OwnStep.decRefRun`, its frame `calleeHf`); seen from the
call (`resume`), the whole is a run of the call's own steps to the
drop's end: `P` freed, the box decremented, the call holding nothing. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ t, GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) (single 0x400) (fun _ => 0) (s rd) t ∧
      t.g.V = V₁ ∧ t.mine 0x400 = 0 ∧ t.mine 0x40 = 0 := by
  obtain ⟨L', hrun⟩ := OwnStep.decRefRun (A := A) (Q := Q)
    (hf := (s rd).calleeHf caller other)
    (env := OtherStep A [(Q, caller)] Q ((s rd).calleeHf caller other)) ((s rd).callee other) (pre hV) (drop rd)
    (show 1 ≤ other 0x400 by decide) (fun x _ hq hx hpos => by
      obtain rfl := footprint hq
      have : ((s rd).callee other).g.V.heap 0x40 = some (RelySteps.box (-3)) :=
        show V₀.heap 0x40 = _ by decide
      rw [this] at hx; cases hx; exact absurd hpos (by decide)) (GState.callIdle_nil rfl)
  refine ⟨_, GRun.nest (discipline rd) (fun _ => Nat.le_refl _) (GState.callIdle_nil rfl)
    hrun.anyM, rfl, ?_, ?_⟩
  · show other 0x400 - single 0x400 0x400 + (other 0x400 - other 0x400) = 0; decide
  · show other 0x40 - single 0x400 0x40 + (other 0x40 - other 0x40) = 0; decide

end LeanObjectModelTests.OwnRuns
