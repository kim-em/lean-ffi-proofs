/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkMtCall
public import LeanObjectModel.RelyPublish
public import LeanObjectModel.OwnRuns

/-!
# A private result's marking (milestone 5, item A3d)

A shared thunk's winner marks the application's result before storing
it (`lean_thunk_get_core`, object.cpp:569, `lean_mark_mt`). The call's
own marking starts only on objects no other thread can reach
(`MarkSplit.start`). This file states that condition on a result at the
end of the application, and proves the start from it:

- `ResultPrivate Q hf r u` (trusted: docs/TRUST.md): at the run state
  `u`, `r` is a tagged scalar, or a shared object (`lean_mark_mt`
  returns at once, object.cpp:687), or every object of its unshared
  `MarkSet` is outside the protected set `Q`, reached through no
  reference the other threads use (`OtherAccessible`), from no object
  being deleted (`DelAccess`), in no marking's reservation
  (`GState.Reserved`) and reached from no operation in flight
  (`GState.PendReach`). Over the whole `MarkSet` these are what
  `MarkSplit.start` asks, the call's and its caller's references parked.
  A privacy side condition, not the marking's domain by itself: a
  missing root meets the `MarkSet` clause vacuously, and the start asks
  besides a held, live, unshared root in `lean_mark_mt`'s domain.
  An application's continuation (`ApplyDom`'s `P`) asks it at the
  application's actual end where a consumer marks the result.
- `RunState.markStart`: the state the call's own start of a marking of
  `r` leaves, its record appended, parking every reference of the call's
  and its caller's.
- `OwnStep.markStart_of_private`: from a state of the discipline, laid
  out, the call idle, holding a reference to an unshared `r` in
  `lean_mark_mt`'s domain (`MarkMtPre`) whose `MarkSet` is private as
  above, the start is one of the call's own steps (`OwnStepM.walk`,
  `MarkSplit.start`). The roots the parking leaves unparked are the
  other threads' (`OtherAccessible`) or an operation in flight's
  (`GState.PendRoot`: a reference it parks, or its acquisition pending,
  `GState.PendingWF.ledger`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **The application's result is private to the call's thread** at the
run state `u`, for the protected objects `Q` and the caller's frame
`hf` (trusted: docs/TRUST.md): a tagged scalar, a shared object, or an
unshared one each object of whose `MarkSet` is outside `Q`, reached
through no reference the other threads use (`OtherAccessible`), from no
object being deleted (`DelAccess`), reserved by no marking
(`GState.Reserved`) and reached from no operation in flight
(`GState.PendReach`): what `MarkSplit.start` asks of what the call's own
marking reserves (`OwnStep.markStart_of_private`). -/
def ResultPrivate (Q : Nat → Prop) (hf : Nat → Nat) (r : Nat) (u : RunState) : Prop :=
  IsScalar r ∨ (∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) ∨
    ∀ M, MarkSet isUnshared u.g.V.heap r M → ∀ x ∈ M,
      ¬ Q x ∧ ¬ OtherAccessible hf u x ∧ ¬ DelAccess u x ∧ ¬ u.g.Reserved x ∧ ¬ u.g.PendReach x

/-- The record the call's own marking of `r` starts with, reserving `M`,
parking the call's and its caller's references. -/
def RunState.markRecord (u : RunState) (hf : Nat → Nat) (r : Nat) (M : List Nat) : Marking :=
  ⟨r, M, [r], markWorklistInline, [], [], false, fun q => u.mine q + hf q, true, none⟩

/-- The state the call's own start of a marking of `r` leaves: its
record appended (`MarkSplit.start`), nothing else changed. -/
def RunState.markStart (u : RunState) (hf : Nat → Nat) (r : Nat) (M : List Nat) : RunState :=
  { u with g := { u.g with marks := u.g.marks ++ [u.markRecord hf r M] } }

theorem GState.allParked_append (g : GState) (l : List Marking) (q : Nat) :
    ({ g with marks := g.marks ++ l } : GState).allParked q =
      g.allParked q + (l.map fun r => r.parked q).sum := by
  simp [GState.allParked, List.map_append, List.sum_append]

theorem GState.markHeld_of_idle {g : GState} (h : g.CallIdle) (q : Nat) :
    g.allParked q = g.markHeld q := by
  rw [GState.allParked_eq, GState.callParked_of_idle h]; omega

/-- **The call's own start of a marking of a private result is one of
its own steps**: from a state of the discipline, laid out, the call
idle, holding a reference to an unshared `r` in `lean_mark_mt`'s domain
whose `MarkSet` is private (`ResultPrivate`'s unshared case), the start
(`MarkSplit.start`, the call's and its caller's references parked) is an
`OwnStepM.walk`, its record the call's one, rooted at `r`. -/
theorem OwnStepM.markStart_of_private {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    {o : Obj} {M : List Nat} (hd : Discipline Q hf u) (hl : u.Laid A hf) (hidle : u.g.CallIdle)
    (ho : u.g.V.heap r = some o) (hsh : isUnshared o.1.rc = true) (hm : 0 < u.mine r + hf r)
    (hM : MarkSet isUnshared u.g.V.heap r M) (hpre : MarkMtPre r u.g.V)
    (hP : ∀ x ∈ M, ¬ Q₀ x ∧ ¬ OtherAccessible hf u x ∧ ¬ DelAccess u x ∧ ¬ u.g.Reserved x ∧
      ¬ u.g.PendReach x) :
    OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0) u (u.markStart hf r M) := by
  -- the root is visible: the call holds it
  have hvis : Visible hf u r := .root (.inl (by omega))
  have hcw : CountWordAt A u.g.V u.g.rd r :=
    AllocView.LaidOff.countWordAt (V := u.g.V) hl ho fun h => h.elim (fun hD => (hP r (hM.root o ho hsh)).2.2.1 (.root hD))
      fun h => h hvis
  refine .walk (.start ho hsh (by show 0 < u.mine r + hf r; omega) hM hpre (fun x hx => ?_)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw rfl) ?_ ?_ ?_ rfl rfl rfl rfl rfl
  · obtain ⟨hQ, hO, hDl, hR, hPd⟩ := hP x hx
    refine ⟨hQ, fun hD => hDl (.root hD), hR, fun hU => ?_, hDl⟩
    -- an unparked root is the other threads' or an operation in flight's
    have hroots : ∀ q, ((RunState.markStart u hf r M).g.allParked q < u.g.held q ∨
        (∃ o, u.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ u.g.D) →
        (u.mine q + hf q + u.g.parkedHeld q + u.g.L.count (.incPending q) < u.g.held q ∨
          (∃ o, u.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ u.g.D) ∨ u.g.PendRoot q := by
      intro q hq
      rcases hq with hq | hq
      · have e : (RunState.markStart u hf r M).g.allParked q = u.g.markHeld q + (u.mine q + hf q) := by
          show ({ u.g with marks := u.g.marks ++ [u.markRecord hf r M] } : GState).allParked q = _
          rw [GState.allParked_append, GState.markHeld_of_idle hidle]
          simp [RunState.markRecord]
        rw [e] at hq
        by_cases hpq : 0 < u.g.pendHeld q ∨ 0 < u.g.L.count (.incPending q)
        · refine .inr ?_
          rcases hpq with h | h
          · exact .inl h
          · exact .inr (.inl (by rw [← hd.pendWF.ledger]; exact h))
        · refine .inl (.inl ?_)
          simp only [GState.parkedHeld]; omega
      · exact .inl (.inr hq)
    rcases (hU.trans_roots fun q hq => .root (hroots q hq)).or_roots with h | h
    · exact hO h
    · exact hPd h
  · simp [RunState.markStart, RunState.markRecord, List.filter_append]
  · intro rec hrec hb
    simp only [RunState.markStart, List.mem_append, List.mem_singleton] at hrec
    rcases hrec with h | h | h
    · rw [hidle rec h] at hb; cases hb
    · rw [hidle rec h] at hb; cases hb
    · subst h; exact ⟨rfl, fun q => Nat.le_refl _⟩
  · simp only [RunState.markStart, List.filter_append, List.length_append]
    rw [List.filter_eq_nil_iff.mpr fun r hr => by simp [hidle r hr]]
    simp [RunState.markRecord]

/-- **The call's own start of a marking of a private result**
(`OwnStepM.markStart_of_private`), the call holding the root, its own
steps protecting `Q`. -/
theorem OwnStep.markStart_of_private {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    {o : Obj} {M : List Nat} (hd : Discipline Q hf u) (hl : u.Laid A hf) (hidle : u.g.CallIdle)
    (ho : u.g.V.heap r = some o) (hsh : isUnshared o.1.rc = true) (hm : 0 < u.mine r)
    (hM : MarkSet isUnshared u.g.V.heap r M) (hpre : MarkMtPre r u.g.V)
    (hP : ∀ x ∈ M, ¬ Q x ∧ ¬ OtherAccessible hf u x ∧ ¬ DelAccess u x ∧ ¬ u.g.Reserved x ∧
      ¬ u.g.PendReach x) :
    OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0) u (u.markStart hf r M) :=
  OwnStepM.markStart_of_private hd hl hidle ho hsh (by omega) hM hpre hP

end LeanObjectModel
