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
ledger, per state, as the trusted definition `Headroom`, and derives
those hypotheses from it: the first at every commit, the second while
the count is frozen or has a reference uncounted by a skipped
increment (not over the whole history; see below).

`Headroom H L D` asks of every multi-threaded count above
`LEAN_RC_STUCK_ST`, outside the objects `D` being deleted (whose headers
hold the deletion worklist's links, not counts):
- no underflow: with all its pending increments (`incPending` entries,
  one per reference) committed, it stays at or above `LEAN_RC_STICKY`
  less 4094 maximal increments (`LEAN_RC_INC_MAX` each), which Lean's own
  `frozen_shared_count_stays_shared` (tests/verif/Verif/runtime/RC.lean)
  shows is strictly above `LEAN_RC_STUCK_ST`, so the count stays
  multi-threaded, out of the overflowed single-threaded range and away
  from wraparound. An edge writer's outstanding slots (`edgeInc`
  entries, `edgeIncTo`: an edge written before its increment) are not
  charged (`Headroom.edgeInc_irrel`). The writer's increment
  (`PendStep.resolve`) is one step, `IncRefN` (`Prim.incRefN`'s count
  operation, its checks included, which skip at a frozen count,
  `incSkipped`) at the count it finds, consuming the entries, and does
  not read this bound; its stale adjustments after it (`IncAdjusts`,
  OPSPLIT 2), like another thread's whole increment's (`EnvStale`), may
  make a skip a write at a frozen count. Their guard
  (`LEAN_RC_STUCK_ST < rc - 1`) follows from this bound
  (`Headroom.stalePass`, `IncAdjust.guard_of_headroom`): a pass consumes
  a stale check in flight (`PendingOp.staleCheck`, recorded when the
  relaxed test read a count above `LEAN_RC_STICKY`, lean.h:686-688, 733), and
  the bound charges one maximal increment, `LEAN_RC_INC_MAX`, per check in
  flight (its last argument `S`, the checks of each object; at the
  interleaving's level `GState.pendStale`), the add counted as in flight
  from its check until it lands, when its record goes, so never twice. In the atomic model's steps (`RCEnvStep.commitInc`)
  an increment commits from `incPending` entries only; relabelling an
  `edgeInc` entry as one (`GlobalCount.settleEdge`) keeps the count
  equation, not this bound, which a commit needs of the relabelled
  ledger in its own right, as a premise on that state;
- no thaw: while the count is at or below `LEAN_RC_STICKY` (frozen:
  every increment's check there skips), or has lost a reference
  (`Undercounts`: a `skippedInc` entry, an increment skipped at a frozen
  count, a reference the count does not include; or a `reset` entry
  with a negative correction, `lean_mark_mt`'s reset of the count below
  its references, `Mark.lean`), all its pending drops
  (`decPending` entries) committed leave it at or below
  `LEAN_RC_STICKY_DROP`, so no drop frees it. A count that reached the
  frozen band without a skipped increment and climbs back out
  undercounts no reference (skipped drops may make it overstate them,
  which only leaks), so a drop that frees it frees an object nothing
  refers to; the clause binds only while a skipped increment or a
  reset below the references could make a free wrong, and both happen
  at a count already bound (`Headroom.skipInc`; a reset freezes the
  count, `Headroom.markMt`).
  The clause is a premise on every state, not a history: each state's
  drops pending are bounded afresh.

What the runtime's margin gives, and what this premise adds. An
increment adds only after a check that found the count above
`LEAN_RC_STICKY`, by at most `LEAN_RC_INC_MAX` per check (lean.h:722-740;
the huge path checks each chunk), and a thread has at most one atomic
add in flight. So the count less its *checked* increments in flight
never falls below `LEAN_RC_STICKY` less one chunk per thread, and with
at most 4094 threads adjusting one count at once (the margin lean.h's
comment on `LEAN_RC_STUCK_ST` names) that is the first clause for the
checked increments. Likewise a drop commits only after a check that found
the count above `LEAN_RC_STICKY_DROP`, and a frozen count is
`0x10000000` below that threshold: lifting it back needs that many
checked drops in flight at once, one per thread. Both arguments assume
that a check sees the count's latest value, or one so recent that the
adjustments checked against older values stay within the margin. In the
pinned runtime the checks read `m_rc` through `lean_internal_get_rc`
(lean.h:393-403): a plain load outside TSan builds, which races with
the atomic adds and has no defined value under the C memory model, and a
sequentially consistent load under TSan. Under the `m_rc` premise
(`docs/TRUST.md`), which reads those plain loads as relaxed, a thread with no
happens-before edge from the write that froze the count may check an
older value and commit after it. Either way, the bound on adjustments
checked against values from before the freeze is part of the trusted
premise, and the guarantee is per state: a count once frozen that loses
the bound's protection (no skipped increment, above `LEAN_RC_STICKY`)
is not followed further.

The ledger does not tell checked `incPending` entries from unchecked
ones: an `incPending` entry is a reference made before its increment,
whether its check has run or not (`GlobalInv.lean`'s publications, and
`ArrayGlobal.lean`'s copies, record each element written before its
increment as one). So `Headroom` bounds all of them, and it does not
follow from the runtime's margin: it is a premise on the workload. A
program can break it while the runtime stays safe: `lean_mk_array` of
`4094 * LEAN_RC_INC_MAX` copies of an object at `LEAN_RC_STICKY - 2`,
in a ledger that records each slot filled before its one `lean_inc_n`
as an `incPending` entry, has all but one of those references pending
before its first check, so the count less its pending increments is
below the bound, though that check then finds the count frozen and
skips. Outstanding slots of an edge writer (`edgeInc` entries,
`RelySteps.lean`'s `EdgeWriter`) are not charged: a synthetic ledger of
`4094 * LEAN_RC_INC_MAX` of them on a count at `LEAN_RC_STICKY - 2`
meets the bound and fails the earlier form that charged them
(`tests/LeanObjectModelTests/Mark.lean`, `headroom_Le`). The writer of
such a fill owes one increment fewer, the first slot taking the owned
argument's reference, which still separates the two.
The premise holds when every count stays, with its references written but
not yet counted, within `4094 * LEAN_RC_INC_MAX` of `LEAN_RC_STICKY`
(below it, near the frozen band), and a count at or below
`LEAN_RC_STICKY`, or one that has lost a reference, has fewer drops
pending than its distance below `LEAN_RC_STICKY_DROP` (`0x10000000` at
`LEAN_RC_STICKY`); outside it these files say nothing. A ledger kind for an
increment past its check would let the bound on checked entries follow
from the margin, with unchecked ones bounded by the check's skip; that is
a change to `GlobalInv.lean`'s ledger, not made here (the follow-up
ARMED). That the runtime's
states satisfy `Headroom` is trusted, with the rest of the global count's
premise.

What is proved: the hypotheses of the commit steps follow from it
(`Headroom.commitInc_stays_shared`, `GlobalCount.commitInc_headroom`;
`Headroom.commitDec_frozen`: a frozen count stays out of every drop's
reach), and commits and skips keep it (`Headroom.commitDec`,
`Headroom.skipInc`; `Headroom.commitInc`, given that increments that
freeze a count leave its pending drops in bound): acquisitions and
releases consume headroom, which is what the premise limits. The
ownership discipline that keeps a drop from overflowing a
multi-threaded count into the single-threaded range (the final drop
happens only with no holder and only `stale` entries) is a separate
premise, `GlobalCount.commitDec_final`'s.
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
allows (lean.h:709-714). -/
def headroomIncs : Nat := 4094

/-- The ledger records a reference to `a` its count does not include,
lastingly: an increment skipped at a frozen count (`skippedInc`), or a
reset by `lean_mark_mt` that left the count below its references (a
`reset` entry with a negative correction). -/
def Undercounts (L : List InFlight) (a : Nat) : Prop :=
  .skippedInc a ∈ L ∨ ∃ d, d < 0 ∧ .reset a d ∈ L

/-- Whether an entry is a reset of `a` below its references. -/
def InFlight.resetBelow (a : Nat) : InFlight → Bool
  | .reset b d => b == a && decide (d < 0)
  | _ => false

theorem undercounts_iff_any {L : List InFlight} {a : Nat} :
    Undercounts L a ↔ (L.contains (.skippedInc a) || L.any (InFlight.resetBelow a)) = true := by
  unfold Undercounts
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
  refine or_congr Iff.rfl ⟨fun ⟨d, hd, hm⟩ => ⟨_, hm, by simp [InFlight.resetBelow, hd]⟩,
    fun ⟨x, hm, hx⟩ => ?_⟩
  cases x with
  | reset b d =>
    simp only [InFlight.resetBelow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
    obtain ⟨rfl, hd⟩ := hx
    exact ⟨d, hd, hm⟩
  | _ => simp [InFlight.resetBelow] at hx

instance (L : List InFlight) (a : Nat) : Decidable (Undercounts L a) :=
  decidable_of_iff _ undercounts_iff_any.symm

theorem Undercounts.mono {L L' : List InFlight} {a : Nat} (h : Undercounts L a)
    (hs : ∀ x, x ∈ L → x ∈ L') : Undercounts L' a :=
  h.imp (hs _) fun ⟨d, hd, hm⟩ => ⟨d, hd, hs _ hm⟩

/-- A head entry that is neither a skipped increment nor a reset of `a`
does not change whether the ledger undercounts `a`. -/
theorem undercounts_cons {L : List InFlight} {a : Nat} {x : InFlight}
    (hx : x ≠ .skippedInc a) (hr : ∀ d, x ≠ .reset a d) : Undercounts (x :: L) a ↔ Undercounts L a := by
  unfold Undercounts
  simp only [List.mem_cons]
  constructor
  · rintro (h | ⟨d, hd, h⟩)
    · exact .inl (h.resolve_left fun e => hx e.symm)
    · exact .inr ⟨d, hd, h.resolve_left fun e => hr d e.symm⟩
  · rintro (h | ⟨d, hd, h⟩)
    · exact .inl (.inr h)
    · exact .inr ⟨d, hd, .inr h⟩

/-- The pending increments of edges to `a` attributed to them (`edgeInc`
entries, from any source). `Headroom` does not read it
(`Headroom.edgeInc_irrel`); the global count's accounting does
(`acquiring`, `GlobalCount.staleTo_add_edgeIncTo_le`). -/
def edgeIncTo (L : List InFlight) (a : Nat) : Nat :=
  (L.map fun x => match x with | .edgeInc _ b => if b = a then 1 else 0 | _ => 0).sum

/-- The headroom bound (trusted, a premise on the workload; PLAN.md's
trust table, docs/TRUST.md): on every multi-threaded count above
`LEAN_RC_STUCK_ST` outside the objects `D` being deleted, all its
pending increments (`incPending` entries; an edge writer's outstanding
slots, `edgeInc` entries, are not charged) committed leave it at or
above `LEAN_RC_STICKY` less `headroomIncs` maximal increments; and while it is at or below
`LEAN_RC_STICKY`, or has lost a reference (`Undercounts`: a skipped
increment, or a reset below its references), all its pending drops
committed leave it at or below `LEAN_RC_STICKY_DROP`. -/
def Headroom (H : LeanHeap) (L : List InFlight) (D : List Nat) (S : Nat → Nat) : Prop :=
  ∀ a o, H a = some o → a ∉ D → o.1.rc < 0 → Layout.rcStuckSt < o.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤
      o.1.rc - L.count (.incPending a) - (Layout.rcIncMax * S a : Nat) ∧
    (o.1.rc ≤ Layout.rcSticky ∨ Undercounts L a →
      o.1.rc + L.count (.decPending a) ≤ Layout.rcStickyDrop)

section Headroom

theorem edgeIncTo_cons (x : InFlight) (L : List InFlight) (a : Nat) :
    edgeIncTo (x :: L) a = (match x with | .edgeInc _ b => if b = a then 1 else 0 | _ => 0) +
      edgeIncTo L a := by
  simp [edgeIncTo]

theorem edgeIncTo_eq_zero {L : List InFlight} (h : ∀ r b, .edgeInc r b ∉ L) (a : Nat) :
    edgeIncTo L a = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [edgeIncTo_cons, ih fun r b hm => h r b (List.mem_cons_of_mem _ hm)]
    cases x with
    | edgeInc r b => exact absurd List.mem_cons_self (h r b)
    | _ => rfl

theorem edgeIncTo_append (L L' : List InFlight) (a : Nat) :
    edgeIncTo (L ++ L') a = edgeIncTo L a + edgeIncTo L' a := by
  simp [edgeIncTo]

theorem edgeIncTo_replicate {x : InFlight} (hx : ∀ r b, x ≠ .edgeInc r b) (k a : Nat) :
    edgeIncTo (List.replicate k x) a = 0 :=
  edgeIncTo_eq_zero (fun r b hm => hx r b (List.eq_of_mem_replicate hm).symm) a

theorem edgeIncTo_replicate_incPending (k b a : Nat) :
    edgeIncTo (List.replicate k (.incPending b)) a = 0 := by
  simp [edgeIncTo]

variable {H : LeanHeap} {L : List InFlight} {D : List Nat} {S : Nat → Nat} {a : Nat} {o : Obj}

/-- A commit of some of the pending increments of a multi-threaded
count leaves it multi-threaded, strictly above `LEAN_RC_STUCK_ST`. -/
theorem Headroom.commitInc_stays_shared (hH : Headroom H L D S) (ho : H a = some o) (haD : a ∉ D)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) {k : Nat}
    (hk : k ≤ L.count (.incPending a)) : Layout.rcStuckSt < o.1.rc - k ∧ o.1.rc - k < 0 := by
  have h1 := (hH a o ho haD hrc hst).1
  refine ⟨frozen_shared_count_stays_shared (k := headroomIncs) (by decide) (by omega), by omega⟩

/-- **A stale pass's guard from the bound** (RELAXRF, OPSPLIT 2): a count
`a` multi-threaded above `LEAN_RC_STUCK_ST` with a stale check in flight
(`1 ≤ S a`, the check charged one maximal increment), lowered by that
check's increment, at most `LEAN_RC_INC_MAX` (`IncAdjust.pass`'s cap), stays
strictly above `LEAN_RC_STUCK_ST + 1`: the pass's guard, as
`Headroom.commitInc_stays_shared` gives a commit's. -/
theorem Headroom.stalePass (hH : Headroom H L D S) (ho : H a = some o) (haD : a ∉ D)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) (hS : 1 ≤ S a) {r : Int}
    (hcap : o.1.rc - Layout.rcIncMax ≤ r - 1) :
    Layout.rcStuckSt + Layout.rcIncMax ≤ r - 1 := by
  have h1 := (hH a o ho haD hrc hst).1
  have hm : Layout.rcIncMax ≤ Layout.rcIncMax * S a := Nat.le_mul_of_pos_right _ hS
  simp only [Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, headroomIncs, Layout.rcIncMax]
    at h1 hm hcap ⊢
  omega

/-- The bound charging fewer stale checks holds: a charge only strengthens it. -/
theorem Headroom.mono_stale {S' : Nat → Nat} (hH : Headroom H L D S) (hS : ∀ a, S' a ≤ S a) :
    Headroom H L D S' := by
  intro c oc hc hcD hrc hst
  obtain ⟨h1, h2⟩ := hH c oc hc hcD hrc hst
  have := Nat.mul_le_mul_left Layout.rcIncMax (hS c)
  exact ⟨by omega, h2⟩

/-- `GlobalCount.commitInc_mt` with its headroom hypothesis discharged
by the bound (a pending increment is about an object not being deleted,
`GlobalCount.target_live`). -/
theorem GlobalCount.commitInc_headroom {held : Nat → Nat} {k : Nat}
    (h : GlobalCount H held (L ++ List.replicate k (.incPending a)) D)
    (hH : Headroom H (L ++ List.replicate k (.incPending a)) D S) (ho : H a = some o)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) (hchunk : k ≤ Layout.rcIncMax) :
    GlobalCount (H.setRc a (o.1.rc - k)) held L D := by
  refine h.commitInc_mt ho hrc ?_ hchunk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simpa using hst
  · have hm : InFlight.incPending a ∈ L ++ List.replicate k (.incPending a) :=
      List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    exact (hH.commitInc_stays_shared ho (h.target_live hm rfl).1 hrc hst (by
      rw [List.count_append, List.count_replicate_self]; omega)).1

/-- A commit of a pending drop of a frozen count, or of one that has
lost a reference, leaves it at or below `LEAN_RC_STICKY_DROP`, where
every drop writes nothing (`decRef`, `decRefCold`): no drop frees it. -/
theorem Headroom.commitDec_frozen (hH : Headroom H L D S) (ho : H a = some o) (haD : a ∉ D)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc)
    (hfz : o.1.rc ≤ Layout.rcSticky ∨ Undercounts L a)
    (hd : .decPending a ∈ L) :
    o.1.rc + 1 ≤ Layout.rcStickyDrop ∧ decRef (o.1.rc + 1) = some (o.1.rc + 1) ∧
      decRefCold (o.1.rc + 1) = some (o.1.rc + 1) := by
  have h2 := (hH a o ho haD hrc hst).2 hfz
  have hpos := List.count_pos_iff.mpr hd
  have hle : o.1.rc + 1 ≤ Layout.rcStickyDrop := by omega
  have h1 : o.1.rc + 1 ≠ 1 := by omega
  have hc : decRefCold (o.1.rc + 1) = some (o.1.rc + 1) := by simp [decRefCold, h1, hle]
  have hsd : Layout.rcStickyDrop = -2 ^ 31 + 0x20000000 := rfl
  have h2 : ¬ 1 < o.1.rc + 1 := by omega
  have h3 : o.1.rc + 1 ≠ 0 := by rw [hsd] at hle; omega
  exact ⟨hle, by simp [decRef, h2, h3, hc], hc⟩

/-- Committing `k` pending increments of a multi-threaded count keeps
the bound: the count falls by as much as its pending increments do, given
that, if they freeze it, its pending drops stay in bound. -/
theorem Headroom.commitInc {k : Nat} (hH : Headroom H (L ++ List.replicate k (.incPending a)) D S)
    (ho : H a = some o) (hrc : o.1.rc < 0)
    (hfz : o.1.rc - k ≤ Layout.rcSticky →
      o.1.rc - k + L.count (.decPending a) ≤ Layout.rcStickyDrop) :
    Headroom (H.setRc a (o.1.rc - k)) L D S := by
  intro c oc hc hcD hrc' hst'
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
    obtain ⟨h1, h2⟩ := hH c o ho hcD hrc (by omega)
    rw [List.count_append, List.count_replicate_self] at h1
    rw [hcnt _ (fun b => by simp)] at h2
    refine ⟨by push_cast at h1; omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · exact hfz hs
    · have := h2 (.inr (hs.mono hmem)); omega
  · simp only [LeanHeap.setRc, hca, ite_false] at hc
    obtain ⟨h1, h2⟩ := hH c oc hc hcD hrc' hst'
    have hk : (L ++ List.replicate k (InFlight.incPending a)).count (.incPending c) =
        L.count (.incPending c) := by
      rw [List.count_append, List.count_replicate]
      simp [show a ≠ c from fun e => hca e.symm]
    rw [hk] at h1
    rw [hcnt _ (fun b => by simp)] at h2
    exact ⟨h1, fun hs => h2 (hs.imp id fun hu => hu.mono hmem)⟩

/-- Committing a pending drop of a multi-threaded count keeps the bound:
the count rises by as much as its pending drops fall. -/
theorem Headroom.commitDec (hH : Headroom H (.decPending a :: L) D S) (ho : H a = some o)
    (hst : Layout.rcStuckSt < o.1.rc) : Headroom (H.setRc a (o.1.rc + 1)) L D S := by
  intro c oc hc hcD hrc' hst'
  by_cases hca : c = a
  · subst hca
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    simp only at hrc' hst' ⊢
    obtain ⟨h1, h2⟩ := hH c o ho hcD (by omega) hst
    rw [undercounts_cons (by simp) (by simp)] at h2
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero, ite_true] at h1 h2
    refine ⟨by omega, fun hs => ?_⟩
    have := h2 (hs.imp (fun _ => by omega) id)
    omega
  · simp only [LeanHeap.setRc, hca, ite_false] at hc
    obtain ⟨h1, h2⟩ := hH c oc hc hcD hrc' hst'
    rw [undercounts_cons (by simp) (by simp)] at h2
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero,
      InFlight.decPending.injEq, show a ≠ c from fun e => hca e.symm] at h1 h2
    exact ⟨h1, h2⟩

/-- An increment's check that finds the count at or below
`LEAN_RC_STICKY` skips it (`GlobalCount.skipInc`), and keeps the bound:
the count was already frozen, so its drops were already bounded. -/
theorem Headroom.skipInc (hH : Headroom H (.incPending a :: L) D S) (ho : H a = some o)
    (hfz : o.1.rc ≤ Layout.rcSticky) : Headroom H (.skippedInc a :: L) D S := by
  intro c oc hc hcD hrc' hst'
  obtain ⟨h1, h2⟩ := hH c oc hc hcD hrc' hst'
  by_cases hca : c = a
  · subst hca
    rw [ho] at hc; cases hc
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero, ite_true] at h1 h2 ⊢
    exact ⟨by omega, fun _ => h2 (.inl hfz)⟩
  · rw [undercounts_cons (by simp) (by simp)] at h2
    rw [undercounts_cons (by simp [show a ≠ c from fun e => hca e.symm]) (by simp)]
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero,
      InFlight.incPending.injEq, show a ≠ c from fun e => hca e.symm] at h1 h2 ⊢
    exact ⟨h1, h2⟩

/-- The bound reads no `edgeInc` entry: two ledgers that agree on the
count of every other entry agree on it. An edge writer's outstanding
slot is a reference written before its increment. In `RelySteps.lean`
the increment is one step, `PendStep.resolve`: `IncRefN` (`Prim.incRefN`'s
count operation, its checks included) at the count it finds, consuming
the `edgeInc` entries and recording the skips, with no `incPending`
entry in between, and it does not read the bound. The atomic model's
increment commits (`RCEnvStep.commitInc`) take `incPending` entries
only; relabelling an `edgeInc` entry as one (`GlobalCount.settleEdge`)
keeps the count equation, not the bound, which such a commit needs of
the relabelled ledger in its own right. The bound reserves no room for
the outstanding slots themselves. -/
theorem Headroom.edgeInc_irrel {L' : List InFlight}
    (hc : ∀ x, (∀ r b, x ≠ .edgeInc r b) → L.count x = L'.count x) :
    Headroom H L D S ↔ Headroom H L' D S := by
  have hm : ∀ x, (∀ r b, x ≠ .edgeInc r b) → (x ∈ L ↔ x ∈ L') := fun x hx => by
    rw [← List.count_pos_iff, ← List.count_pos_iff, hc x hx]
  have hu : ∀ c, Undercounts L c ↔ Undercounts L' c := fun c => by
    unfold Undercounts
    rw [hm _ (fun _ _ => by simp)]
    exact or_congr Iff.rfl (exists_congr fun d => and_congr Iff.rfl (hm _ (fun _ _ => by simp)))
  have hi : ∀ c, L.count (.incPending c) = L'.count (.incPending c) := fun c =>
    hc _ fun _ _ => by simp
  have hd : ∀ c, L.count (.decPending c) = L'.count (.decPending c) := fun c =>
    hc _ fun _ _ => by simp
  unfold Headroom
  simp only [hi, hd, hu]

/-- An `edgeInc` entry added or removed keeps the bound. -/
theorem Headroom.cons_edgeInc {r b : Nat} :
    Headroom H (.edgeInc r b :: L) D S ↔ Headroom H L D S :=
  Headroom.edgeInc_irrel fun x hx => by
    simp [Ne.symm (hx r b)]

end Headroom

end LeanObjectModel
