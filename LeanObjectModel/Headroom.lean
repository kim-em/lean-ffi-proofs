/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalInv

/-!
# The headroom bound (milestone 5)

PLAN.md's trust table, the row of the global count: a frozen
multi-threaded count is never freed, given `lean.h`'s own bound on the
adjustments that have passed their check and not yet made their atomic
add (lean.h:699-716). `GlobalInv.lean`'s atomic steps assume it: every
commit of pending increments leaves a multi-threaded count strictly
above `LEAN_RC_STUCK_ST` (`GlobalCount.commitInc_mt`'s hypothesis), and
once the count has frozen, every later commit of a pending drop leaves it
at or below `LEAN_RC_STICKY_DROP`. This file states the bound over the
ledger, as the trusted definition `Headroom`, and derives those
hypotheses from it.

`Headroom H L` asks of every multi-threaded count above
`LEAN_RC_STUCK_ST`:
- no underflow: with all its pending increments (`incPending` entries,
  one per reference) committed, it stays at or above `LEAN_RC_STICKY`
  less 4094 maximal increments (`LEAN_RC_INC_MAX` each), which Lean's own
  `frozen_shared_count_stays_shared` (tests/verif/Verif/runtime/RC.lean)
  shows is strictly above `LEAN_RC_STUCK_ST`, so the count stays
  multi-threaded, out of the overflowed single-threaded range and away
  from wraparound;
- no thaw: once an increment has been skipped at a frozen count (a
  `skippedInc` entry, a reference the count does not include), all its
  pending drops (`decPending` entries) committed leave it at or below
  `LEAN_RC_STICKY_DROP`, so no drop frees it.

Why the runtime keeps it (the evidence of its TRUST.md row). An increment
adds only after a check that found the count above `LEAN_RC_STICKY`, by
at most `LEAN_RC_INC_MAX` per check (lean.h:722-739; the huge path checks
each chunk), and a thread has at most one atomic add in flight. So the
count less its checked increments in flight never falls below
`LEAN_RC_STICKY` less one chunk per thread: a check lowers it by its
chunk from above `LEAN_RC_STICKY` less the others in flight, a commit
leaves it unchanged, a drop raises it. With at most 4094 threads
adjusting one count at once (the margin lean.h's comment on
`LEAN_RC_STUCK_ST` names) that is the first clause, for the checked
increments. Likewise a drop commits only after a check that found the
count above `LEAN_RC_STICKY_DROP`, adding 1, and a frozen count is at or
below `LEAN_RC_STICKY`, `0x10000000` below that threshold: lifting it
back needs that many drops in flight at once, one per thread. The bound
counts every `incPending` and `decPending` entry, checked or not: an edge
published before its increment, or removed before its drop, has not been
checked, and when it is, at a frozen count, it is skipped. So `Headroom` is stronger
than the runtime needs, and holds while each count has fewer than
`4094 * LEAN_RC_INC_MAX` references published but not yet counted near
the frozen band (a single `lean_copy_expand_array` of one shared element
2^28 times would exceed it), and fewer than `0x10000000` drops pending.
That the runtime's states satisfy it is trusted, with the rest of the
global count's premise.

What is proved: the hypotheses of the commit steps follow from it
(`Headroom.commitInc_stays_shared`, `GlobalCount.commitInc_headroom`;
`Headroom.commitDec_frozen`: a frozen count stays out of every drop's
reach), and commits keep it (`Headroom.commitInc`, `Headroom.commitDec`):
only acquisitions, releases and skips consume headroom, which is what
the trusted bound limits. The ownership discipline that keeps a drop
from overflowing a multi-threaded count into the single-threaded range
(the final drop happens only with no holder and only `stale` entries) is
a separate premise, `GlobalCount.commitDec_final`'s.
-/

@[expose] public section

namespace LeanObjectModel

/-- Lean's `frozen_shared_count_stays_shared`
(tests/verif/Verif/runtime/RC.lean, on `Int32`), on the `Int` counts of
this model: a count no more than 4094 maximal increments below
`LEAN_RC_STICKY` is strictly above `LEAN_RC_STUCK_ST`. -/
theorem frozen_shared_count_stays_shared {rc : Int} {k : Nat} (hk : k ≤ 4094)
    (h : Layout.rcSticky - k * Layout.rcIncMax ≤ rc) : Layout.rcStuckSt < rc := by
  simp only [Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *
  omega

/-- The maximal increments in flight on one count that `lean.h`'s margin
allows (lean.h:708-713). -/
def headroomIncs : Nat := 4094

/-- The headroom bound (trusted; PLAN.md's trust table, docs/TRUST.md):
on every multi-threaded count above `LEAN_RC_STUCK_ST`, all its pending
increments committed leave it at or above `LEAN_RC_STICKY` less
`headroomIncs` maximal increments; and once one of its increments has
been skipped at a frozen count, all its pending drops committed leave it
at or below `LEAN_RC_STICKY_DROP`. -/
def Headroom (H : LeanHeap) (L : List InFlight) : Prop :=
  ∀ a o, H a = some o → o.1.rc < 0 → Layout.rcStuckSt < o.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤ o.1.rc - L.count (.incPending a) ∧
    (.skippedInc a ∈ L → o.1.rc + L.count (.decPending a) ≤ Layout.rcStickyDrop)

section Headroom

variable {H : LeanHeap} {L : List InFlight} {a : Nat} {o : Obj}

/-- A commit of some of the pending increments of a multi-threaded
count leaves it multi-threaded, strictly above `LEAN_RC_STUCK_ST`. -/
theorem Headroom.commitInc_stays_shared (hH : Headroom H L) (ho : H a = some o)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) {k : Nat}
    (hk : k ≤ L.count (.incPending a)) : Layout.rcStuckSt < o.1.rc - k ∧ o.1.rc - k < 0 := by
  have h1 := (hH a o ho hrc hst).1
  refine ⟨frozen_shared_count_stays_shared (k := headroomIncs) (by decide) (by omega), by omega⟩

/-- `GlobalCount.commitInc_mt` with its headroom hypothesis discharged
by the bound. -/
theorem GlobalCount.commitInc_headroom {held : Nat → Nat} {D : List Nat} {k : Nat}
    (h : GlobalCount H held (L ++ List.replicate k (.incPending a)) D)
    (hH : Headroom H (L ++ List.replicate k (.incPending a))) (ho : H a = some o)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) (hchunk : k ≤ Layout.rcIncMax) :
    GlobalCount (H.setRc a (o.1.rc - k)) held L D :=
  h.commitInc_mt ho hrc (hH.commitInc_stays_shared ho hrc hst (by
    rw [List.count_append, List.count_replicate_self]; omega)).1 hchunk

/-- Once an increment of `a` has been skipped at a frozen count, a commit
of a pending drop leaves the count at or below `LEAN_RC_STICKY_DROP`,
where every later drop writes nothing (`decRef`, `decRefCold`): no drop
frees it. -/
theorem Headroom.commitDec_frozen (hH : Headroom H L) (ho : H a = some o) (hrc : o.1.rc < 0)
    (hst : Layout.rcStuckSt < o.1.rc) (hsk : .skippedInc a ∈ L) (hd : .decPending a ∈ L) :
    o.1.rc + 1 ≤ Layout.rcStickyDrop ∧ decRef (o.1.rc + 1) = some (o.1.rc + 1) ∧
      decRefCold (o.1.rc + 1) = some (o.1.rc + 1) := by
  have h2 := (hH a o ho hrc hst).2 hsk
  have hpos := List.count_pos_iff.mpr hd
  have hle : o.1.rc + 1 ≤ Layout.rcStickyDrop := by omega
  have h1 : o.1.rc + 1 ≠ 1 := by omega
  have hc : decRefCold (o.1.rc + 1) = some (o.1.rc + 1) := by simp [decRefCold, h1, hle]
  have hsd : Layout.rcStickyDrop = -2 ^ 31 + 0x20000000 := rfl
  have h2 : ¬ 1 < o.1.rc + 1 := by omega
  have h3 : o.1.rc + 1 ≠ 0 := by rw [hsd] at hle; omega
  exact ⟨hle, by simp [decRef, h2, h3, hc], hc⟩

/-- Committing `k` pending increments of a multi-threaded count keeps
the bound: the count falls by as much as its pending increments do. -/
theorem Headroom.commitInc {k : Nat} (hH : Headroom H (L ++ List.replicate k (.incPending a)))
    (ho : H a = some o) (hrc : o.1.rc < 0) : Headroom (H.setRc a (o.1.rc - k)) L := by
  intro c oc hc hrc' hst'
  have hcnt : ∀ x : InFlight, (∀ b, x ≠ .incPending b) →
      (L ++ List.replicate k (InFlight.incPending a)).count x = L.count x := fun x hx => by
    rw [List.count_append, List.count_eq_zero_of_not_mem (fun hm => hx a
      (List.eq_of_mem_replicate hm)), Nat.add_zero]
  have hmem : ∀ x, x ∈ L → x ∈ L ++ List.replicate k (InFlight.incPending a) :=
    fun x hx => List.mem_append_left _ hx
  by_cases hca : c = a
  · subst hca
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    simp only at hrc' hst' ⊢
    obtain ⟨h1, h2⟩ := hH c o ho hrc (by omega)
    rw [List.count_append, List.count_replicate_self] at h1
    rw [hcnt _ (fun b => by simp)] at h2
    exact ⟨by push_cast at h1; omega, fun hs => by have := h2 (hmem _ hs); omega⟩
  · simp only [LeanHeap.setRc, hca, ite_false] at hc
    obtain ⟨h1, h2⟩ := hH c oc hc hrc' hst'
    rw [List.count_append, List.count_replicate] at h1
    simp only [beq_iff_eq, InFlight.incPending.injEq, show a ≠ c from fun e => hca e.symm,
      ite_false, Nat.add_zero] at h1
    rw [hcnt _ (fun b => by simp)] at h2
    exact ⟨h1, fun hs => h2 (hmem _ hs)⟩

/-- Committing a pending drop of a multi-threaded count keeps the bound:
the count rises by as much as its pending drops fall. -/
theorem Headroom.commitDec (hH : Headroom H (.decPending a :: L)) (ho : H a = some o)
    (hst : Layout.rcStuckSt < o.1.rc) : Headroom (H.setRc a (o.1.rc + 1)) L := by
  intro c oc hc hrc' hst'
  by_cases hca : c = a
  · subst hca
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    simp only at hrc' hst' ⊢
    obtain ⟨h1, h2⟩ := hH c o ho (by omega) hst
    rw [List.count_cons] at h1 h2
    simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero, ite_true] at h1 h2
    exact ⟨by omega, fun hs => by have := h2 (List.mem_cons_of_mem _ hs); omega⟩
  · simp only [LeanHeap.setRc, hca, ite_false] at hc
    obtain ⟨h1, h2⟩ := hH c oc hc hrc' hst'
    rw [List.count_cons] at h1 h2
    simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero, InFlight.decPending.injEq,
      show a ≠ c from fun e => hca e.symm] at h1 h2
    exact ⟨h1, fun hs => h2 (List.mem_cons_of_mem _ hs)⟩

end Headroom

end LeanObjectModel
