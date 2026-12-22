/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# An increment pending for an edge already written (milestone 5)

`lean_copy_expand_array` on a shared source, and `lean_mk_array` after
its first slot, write an edge `r → q` into their fresh result `r` before
they increment `q`. The sequential step lemmas account for that state
with an `incPending q` entry (`GlobalCount.publish`): the edge's `+1`
and the entry's `-1` cancel. An `incPending` entry is an acquisition in
progress, so the ownership discipline counts it against the references
held (`Discipline.committed`: `mine q + hf q + markHeld q + incPending q
≤ held q`), and a protected object `q` the caller holds with such an
increment pending is outside the discipline in that accounting, though
its count is what it should be.

The ledger attributes such an increment to its edge: an `edgeInc r q`
entry, of the same target and weight, so the count equation is
unchanged (`GlobalCount.attributeEdge`, and `GlobalCount.settleEdge`
back; the entry is consumed, so an edge's increment is attributed once).
`Discipline.committed` does not count an `edgeInc` entry;
`Discipline.pendingEdge` asks instead that the entries be the edge
writers' records' (`PendingEdgesWF`): each record (`EdgeWriter`) names
its fresh destination `r` and its outstanding slots, each an
`edgeInc r a` entry for the word `a` the slot holds, and `r` is the
writer's private object: allocated, holding one reference, with no live slot to it,
off the deletion list, reserved by no marking and not visible to the
call. So the edge and its entry cancel in the count, and a protected
multi-threaded count still covers the caller's references
(`GlobalCount.staleTo_add_edgeIncTo_le`). The writer's own steps
(`PendStep`: `start`, `store`, `resolve`, `finish`) add and settle the
entries with its record; the other threads' steps freeze each
destination's references, deletion, reservation and `stale` entries
(`OtherStep.writerFrame`) and, by the access rule, its heap entry and
every byte of its storage (`OtherStep.writer_unchanged`), and but a
writer's attribute or settle no increment (`EnvStep.edgeInc_eq`),
nor do the call's (`LedgerStep.edgeInc`). The writer's other references are not
frozen but those it parks (`EdgeWriter.parked`, `OtherStep.notPending`).
The writer's atomic add is `PendStep.resolve`'s `IncRefN` at the count
it finds (`Prim.incRefN`'s count operation, its checks and skips
included), consuming the entries in one step; the headroom bound
(`Headroom`) does not charge the outstanding slots
(`Headroom.edgeInc_irrel`), so it reserves no room for them. An
entry no record names, or for a word its slot does not hold, is no
state of the discipline: the attribution is checked at the run's entry
and kept along the run. Every theorem
over the discipline (`GRun.call`, `GRun.callMut`, `GRun.valueAt`, the
accounting of `RelyAccounting.lean`, the frames of `OwnNest.lean`)
covers such a state. The tests (`tests/LeanObjectModelTests/PendingEdge.lean`)
build one: a protected object the caller holds, with an increment
pending for an edge another thread's paused copy wrote, outside the
discipline unattributed and inside it attributed, through a run whose
`Rely` conclusion covers it.
-/

@[expose] public section

namespace LeanObjectModel

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat} {V : AllocView}

/-- **A pending increment attributed to its edge**: an `incPending q`
entry becomes `edgeInc r q`, of the same target and weight, so the
count equation is unchanged. A balance lemma, not a runtime step: the
writer's state is the same, only its accounting moves. -/
theorem GlobalCount.attributeEdge {q : Nat} (h : GlobalCount H held (.incPending q :: L) D)
    (r : Nat) : GlobalCount H held (.edgeInc r q :: L) D :=
  h.swapEntry rfl rfl rfl rfl

/-- A pending increment attributed to its edge settles back to an
unattributed one (`GlobalCount.attributeEdge`'s converse). -/
theorem GlobalCount.settleEdge {r q : Nat} (h : GlobalCount H held (.edgeInc r q :: L) D) :
    GlobalCount H held (.incPending q :: L) D :=
  h.swapEntry rfl rfl rfl rfl

/-- **A pending increment attributed to its edge commits**, as a
balance lemma: a count raised by one, the entry gone, keeps the count
equation. It does not show that the writer can make the add: `Headroom`
does not charge the `edgeInc` entry (`Headroom.edgeInc_irrel`), and
relabelling it as an `incPending` one (`GlobalCount.settleEdge`) keeps the
count equation, not the bound: an add justified as a separate atomic
commit (`GlobalCount.commitInc_headroom`) needs `Headroom` of the
relabelled ledger in its own right. The writer's own step,
`PendStep.resolve`, does neither: it consumes the `edgeInc` entries
through `IncRefN`, its checks included, and assumes no `Headroom`. With
no raw count, `rawCount rc = none`, the premise `hr` holds
of any `rc`. -/
theorem GlobalCount.commitEdge {r q : Nat} (h : GlobalCount H held (.edgeInc r q :: L) D)
    {o : Obj} (ho : H q = some o) {rc : Int} {m : Nat} (hm : rawCount o.1.rc = some m)
    (hr : ∀ m', rawCount rc = some m' → m' = m + 1) :
    GlobalCount (H.setRc q rc) held L D :=
  (h.settleEdge.perm (List.perm_append_singleton _ L).symm).commitInc (k := 1) ho hm hr

theorem GlobalInv.attributeEdge {q : Nat} (h : GlobalInv V held (.incPending q :: L) D)
    (r : Nat) : GlobalInv V held (.edgeInc r q :: L) D :=
  ⟨h.1.attributeEdge r, h.2⟩

theorem GlobalInv.settleEdge {r q : Nat} (h : GlobalInv V held (.edgeInc r q :: L) D) :
    GlobalInv V held (.incPending q :: L) D :=
  ⟨h.1.settleEdge, h.2⟩

/-- Attributing a pending increment to its edge takes it out of the
acquisitions in progress that `Discipline.committed` counts. -/
theorem count_incPending_attribute (r q a : Nat) :
    (InFlight.edgeInc r q :: L).count (.incPending a) + (if a = q then 1 else 0) =
      (InFlight.incPending q :: L).count (.incPending a) := by
  by_cases e : a = q
  · subst e; simp
  · simp [e, Ne.symm e]

end LeanObjectModel
