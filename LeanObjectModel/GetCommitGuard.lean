/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# A get's commit guard, from the headroom bound

`lean_st_ref_get`'s `lean_inc_ref` of the word it saves
(io.cpp:1531-1545, in the separately built runtime, its count accesses
trusted with it) is split at its test, whose load is modelled as relaxed
(`PendStep.getCheck`, `PendStep.getCommit`, and their
`PendStepX` copies). The runtime tests `lean_is_unstuck_mt` once
(lean.h:686-688, 733) and then runs the relaxed `fetch_sub` with no second
test (lean.h:735-737). The model's commit asks one more thing of the count
it lands on: `LEAN_RC_STUCK_ST < rc - 1`, so that the add leaves the count
thread-shared (`MtMove`, `GlobalCount.commitInc_mt`).

That guard holds at every checked get window under the headroom premise
(`Headroom`, trusted, a premise on the workload; `GState.checkedGet_guard`).
The well-formed pending record (`GState.PendingWF`) gives the window's
pending increment and a shared word, its count in
`LEAN_RC_STUCK_ST < rc ≤ 0`; the global count gives that the word is off
the deletion list. At a multi-threaded count (`rc < 0`) the pending
increment is one of the `incPending` entries the bound charges, so the
count less that one increment stays at or above `LEAN_RC_STICKY` less
`headroomIncs` maximal increments, which is above `LEAN_RC_STUCK_ST`. At a
persistent count (`0`) the bound charges nothing and the guard holds by
arithmetic; `getCommit` still asks `rc < 0` there, so the lemma gives the
guard, not that the commit applies.

Without the premise the guard can go stale. `GState.Inv` alone admits a run
in which, after the get's test passes at `LEAN_RC_STICKY + 1`, 4095 other
threads each pass a maximal increment's test before any add lands, and then
land; the count is then `LEAN_RC_STUCK_ST + 1` with the get's add still
owed, and no `getCommit` takes it. The run leaves `Headroom` when its
4095 checks are in flight on one count, more than the 4094 that lean.h's
margin allows (lean.h:709-716), and stays outside it after they land: at
its end only the get's increment is pending, and the count less it is
`LEAN_RC_STUCK_ST`, below the bound's floor `LEAN_RC_STUCK_ST +
LEAN_RC_INC_MAX`. That end state is tested
(`tests/LeanObjectModelTests/GetCommitGuard.lean`, `crowd`: a fixture for
it, not a replay of the run; the global invariant and the pending records
hold there, no `PendStepX` commits, and `Headroom` fails). So the stale
case lies outside the premise. Whether runs keep `Headroom` (HEADROOM-INV) is the open
workload-bound question.
-/

@[expose] public section

namespace LeanObjectModel

/-- **A checked get's commit guard, from the headroom bound**: in a state
satisfying the global invariant, with its pending operations well formed
and `Headroom` holding, a `checked` get window's word is an object off the
deletion list whose count, lowered by the window's add, stays above
`LEAN_RC_STUCK_ST`: `PendStep.getCommit`'s guard holds whenever the window
is checked. -/
theorem GState.checkedGet_guard {g : GState} {S : Nat → Nat} {x w : Nat} {l : Lender}
    (hinv : g.Inv) (hw : g.PendingWF) (hH : Headroom g.V.heap g.L g.D S)
    (hm : .refGet x w .checked l ∈ g.pend) :
    ¬ IsScalar w ∧ w ∉ g.D ∧ ∃ o, g.V.heap w = some o ∧ Layout.rcStuckSt < o.1.rc - 1 := by
  obtain ⟨-, -, -, -, hword, -, -, -, hph, -⟩ := hw.lender _ hm
  have hns : ¬ IsScalar w := hph rfl
  obtain ⟨o, ho, hu⟩ := hword hns
  have hacq := GState.acquires_le_pendAcq hm w
  simp only [PendingOp.acquires, hns, not_false_eq_true, and_self, ite_true] at hacq
  have hcnt : 1 ≤ g.L.count (.incPending w) := by rw [hw.ledger w]; exact hacq
  have hmem : InFlight.incPending w ∈ g.L := List.count_pos_iff.mp hcnt
  have hwD : w ∉ g.D := ((show GlobalInv g.V g.held g.L g.D from hinv).1.target_live hmem rfl).1
  refine ⟨hns, hwD, o, ho, ?_⟩
  have hb : Layout.rcStuckSt < o.1.rc ∧ o.1.rc ≤ 0 := by
    simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
    omega
  rcases Int.lt_or_eq_of_le hb.2 with hrc | hrc
  · exact (hH.commitInc_stays_shared ho hwD hrc hb.1 hcnt).1
  · rw [hrc]
    simp only [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]
    omega

end LeanObjectModel
