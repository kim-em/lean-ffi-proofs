/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GRunS

/-!
# The ownership discipline of a run with the call's own writers (OPSPLIT 3, part 2)

`DisciplineS Q P hf W` is `DisciplineP` (RelySteps.lean) for a run whose
call has edge writers of its own in flight (`GRunS`'s index `W`, their
destinations). A writer of the call's parks the call's references
(`GState.callPark`): at its start they leave the call's (`OwnStepS.writer`),
and at its finish they come back. They are still the call's to keep from
the other threads: a copy's source parked by the call's writer is reached
by no other thread. So the other threads' reach counts them as the call's:
`AccessibleS` roots at `M r + hf r < held r`, `M = mine + callPark W`, where
`Accessible` roots at `mine r + hf r < held r`; `owned` and `threadLocal`
use it, the call's side of `threadLocal` including what the call's
writers reach (`ThreadLocalS`). The accounting (`committed`) is as it is:
`mine + pendHeld = M + (the other operations' parks)`, each park charged
once. What the call's writers reach has no `stale` slot but on the
deletion list (`writerStale`): their finish makes it visible to the call
again. The other fields are `DisciplineP`'s, copied literally.

Why not keep `DisciplineP` (the narrowing it would ask): the runtime's
`lean_copy_expand_array` (object.cpp:2424-2446, v4.38.0-rc1) copies a
source that is not exclusive (`lean_is_exclusive`: count exactly 1) by
storing each slot and incrementing its element, so a single-threaded
source at count 2 of the caller's protected objects, holding an element at
a shared, unfrozen count, is copied by an edge writer of the call's
(`PrimX.copyArray`), whose start parks the call's reference to the source:
under `DisciplineP.owned` it would be `Accessible`, though no other thread
reaches it.

At `W = []` it is `DisciplineP` (`DisciplineS.iff_nil`).

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

/-- **What the other threads can reach, the call's writers' parks the
call's** (trusted, docs/TRUST.md; OPSPLIT 3): `Accessible` with the
references the call's writers park (`GState.callPark`, destinations `W`)
counted with the call's. -/
abbrev AccessibleS (hf : Nat → Nat) (W : List Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    s.mine r + s.g.callPark (· ∈ W) r + hf r < s.g.held r ∨
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

/-- **What the call reaches single-threaded is the thread's alone, its
writers' reach included** (trusted, docs/TRUST.md; OPSPLIT 3):
`RunState.ThreadLocal` with the call's reach widened by what its writers
reach (`OpReach`) and the other threads' narrowed to `AccessibleS`. -/
def RunState.ThreadLocalS (hf : Nat → Nat) (W : List Nat) (s : RunState) : Prop :=
  ∀ x o, (CallAccessible hf s x ∨ ∃ w ∈ s.g.writers, w.dst ∈ W ∧ s.g.OpReach (.writer w) x) →
    s.g.V.heap x = some o → isUnshared o.1.rc = true → ¬ AccessibleS hf W s x ∧ ¬ DelAccess s x

/-- **The ownership discipline of a run with the call's own writers**
(trusted, docs/TRUST.md; OPSPLIT 3): the module docstring; the fields are
`DisciplineP`'s but `owned` and `threadLocal`, and `writerStale`. -/
structure DisciplineS (Q P : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (s : RunState) : Prop where
  inv : s.g.Inv
  /-- The call's, the caller's and the markings' parked references are among the
  threads', apart. -/
  markHeld_le : ∀ q, s.mine q + hf q + s.g.markHeld q ≤ s.g.held q
  committed : ∀ q,
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q
  present : ∀ a, Q a → (s.g.V.heap a).isSome
  notDeleting : ∀ a, Q a → a ∉ s.g.D
  retained : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 → StableReach hf s.g a
  /-- No unshared object of `Q` is the other threads' to reach (`AccessibleS`:
  the call's writers' parked references counted as the call's), nor reached
  from the deletion list. -/
  owned : ∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
    ¬ AccessibleS hf W s a ∧ ¬ DelAccess s a
  staleSource : ∀ y x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D ∨ ¬ Visible hf s y
  deletions : s.g.DelShape
  tokens : (∀ b, s.mineTok b → ¬ s.hfTok b) ∧
    ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv
  /-- What the markings in progress or failed reserve is another thread's, private: not
  visible to the call, none of `Q`, none being deleted; what they marked they reserve.
  What the call's own marking reserves the call sees, and may be of `Q`: an object the
  caller lends the call in place (`Q \ Q₀`, `GRun.callMut`), which the call's
  `lean_mark_mt` reserves and marks as it does the call's own (SC-2, `LentMark`). -/
  reserved : ∀ x, s.g.Reserved x → (¬ s.g.CallReserved x → ¬ Visible hf s x) ∧
    (¬ s.g.CallReserved x → ¬ Q x) ∧ x ∉ s.g.D
  marked : ∀ r ∈ s.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res
  /-- What the markings reserve is allocated, each object reserved by one marking
  alone, once. -/
  reservedLive : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome
  disjoint : (s.g.marks.flatMap Marking.res).Nodup
  /-- What the markings reserve is private to their threads: the other threads do not
  reach it through the references they use, nor do the deletions in progress. -/
  reservedPrivate : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x
  /-- What the markings marked is shared by count: its count is one `lean_mark_mt`
  wrote or another step's sharing, so a `finish` publishes only shared
  objects (a count fact, not a claim on who marked them). -/
  markedShared : ∀ x, s.g.Marked x → ∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false
  /-- Each pending increment attributed to an edge is an edge writer's outstanding
  slot, of a private destination no other thread changes (`PendingEdgesWF`). -/
  pendingEdge : PendingEdgesWF hf s
  /-- What the markings marked is hidden as what they reserve is: not reached by the call,
  none of `Q` (but what the call's own marking marked, which may be lent, `reserved`),
  not being deleted, and not reached by the other threads through the
  references they use (a failed marking's cleanup releases a marked object from the
  reservation when a deletion reaches it, its mark kept until it enters the deletion
  list).

  `CallAccessible`, not `Visible`: `Visible` (as `GState.Sees`) takes no marked object
  at a nonzero count as a shared root, and a marked object off the deletion list at a
  persistent count would be `CallAccessible`; but `Visible` also starts from every
  shared unmarked object off the deletion list, one the threads reach only through
  parked references or only from objects being deleted included, which neither
  `CallAccessible` nor `OtherAccessible` counts, and a marked object hanging by owning
  edges from such a root is `Visible`. That the discipline excludes this is not
  proved, nor needed: what the proofs need is that the call's own steps leave marked
  objects unchanged: an own step changes
  only what is `CallAccessible` (`OwnStepM.facts_or`' `access`), and an own step's
  `CallAccessible` after it was so before it or fresh (`OwnStepM.callAccessible_back`). -/
  markedHidden : ∀ x, s.g.Marked x →
    (¬ s.g.CallReserved x → ¬ CallAccessible hf s x) ∧ (¬ s.g.CallReserved x → ¬ Q x) ∧
      x ∉ s.g.D ∧ ¬ OtherAccessible hf s x
  /-- The call's own marking parks only the call's references and its caller's (`hf`:
  a suspended frame of the same thread, whose references the runtime's `lean_mark_mt`
  counts as the thread's), its record in progress
  (no caught failure of the call's), and what it reserves is reached from the
  references it parks by owning edges through what it reserves: the call sees it, and
  its finish publishes nothing the call did not see. -/
  callParked : ∀ q, s.g.callParked q ≤ s.mine q + hf q
  callMark : ∀ r ∈ s.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
    OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x
  /-- The call has at most one record in progress: a thread runs one
  `lean_mark_mt` at a time (`OwnStepM.walk`'s `one`, other threads' steps
  keeping the call's records). -/
  callOne : (s.g.marks.filter (·.byCall)).length ≤ 1
  /-- The operations in flight are the ledger's pending acquisitions, each with a lender
  (`PendingWF`): a reference the acquiring thread holds to the object itself (parked,
  `Lender.parked`), a slot of an object it holds through a chain of owning edges
  (`Lender.slot`), or a slot of a persistent object (`Lender.persistent`). Each lender
  keeps the object alive while the increment is pending, so a drop of the call's
  exhausts no object with a pending increment (`Discipline.noSrcless_of_exhausts`;
  no object it can exhaust is undercounted, `Discipline.noUndercount_of_exhausts`). -/
  pendWF : s.g.PendingWF
  /-- **What an operation in flight exposes is no marking's** (`pendPublic`): nothing
  owning edges reach from its roots (`GState.PendRoot`: its parked references, its
  target, its lender's nodes) is marked or reserved. An object reachable from another
  thread's paused operation is that thread's to use again when the operation commits or
  finishes, so it is not private to a marking; `OtherAccessible` leaves the parked
  references out (`GState.parkedHeld`), and this is what keeps their objects out of the
  markings meanwhile. -/
  pendPublic : ∀ x, s.g.PendReach x → ¬ s.g.Marked x ∧ ¬ s.g.Reserved x
  /-- **The ledger's corrections are well formed, at every object** (`GState.LedgerWF`):
  an undercounted object (`Undercounts`: a skipped increment or a negative `reset`)
  has no logical count, and no `reset` has weight 0. It is about every allocated
  object, not `Q`'s alone, so it does not change when `Q` does (a protected
  object's corrections need nothing more: a persistent one may carry one, a
  frozen count with a skip or a negative `reset` rewritten to 0 by a quiescent
  `lean_mark_persistent`); it holds of the ledgers the modelled steps leave
  (`EnvStep.ledgerWF`). It is what bounds an object the call's drop can exhaust
  (`Discipline.noUndercount_of_exhausts`) and an object the call reads
  (`Discipline.callReads_at`). -/
  ledgerWF : s.g.LedgerWF
  /-- **No open get window is on a protected ref outside the run index**
  (QREF): another thread's get of a ref in `Q \ P` is not a step
  (`EnvStepP.pending`'s premise on the windows a step opens, increments or
  closes), so none is open at the call's entry either, and none opens
  (`EnvStepP.winNotQ`). At `P = ⊥` (`Discipline`) no protected ref has an open
  window; a ref of `Q ∩ P` may have one. -/
  winNotQ : ∀ x w b l, .refGet x w b l ∈ s.g.pend → Q x → P x := by
    first | (apply GState.winNotQ_of_nil; rfl) | intro _ _ _ _ h; simp at h
  /-- **What a shared object owns is shared** (`GState.SharedClosed`): a shared
  object (multi-threaded or persistent) off the deletion list and no marking's
  has each owning edge, its `stale` entries excluded, to an allocated shared
  object. Excluded: (i) a walk in progress (its root marked shared before its
  children), (ii) a failed record's marked object entering the deletion list
  and then unmarked, (iii) `stale` edges, whose target may be freed and its
  address adopted again at count 1. It holds of the states the modelled steps
  leave (`EnvStep.sharedClosed`, `OwnStepM.sharedClosed`). -/
  sharedClosed : s.g.SharedClosed
  /-- **What the call reaches single-threaded is the thread's alone**, the
  call's writers' reach included (`RunState.ThreadLocalS`). -/
  threadLocal : s.ThreadLocalS hf W
  /-- **What the call's writers reach has no `stale` slot**, but on the
  deletion list: their finish makes it the call's to see again
  (`staleSource`). -/
  writerStale : ∀ w ∈ s.g.writers, w.dst ∈ W → ∀ y, s.g.OpReach (.writer w) y →
    ∀ x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D


/-! ### At no writer of the call's: `DisciplineP` -/

theorem GState.callPark_nil (g : GState) (q : Nat) : g.callPark (· ∈ ([] : List Nat)) q = 0 := by
  have : ∀ l : List EdgeWriter, l.filter (fun _ => false) = [] := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [GState.callPark, this]

theorem AccessibleS.iff_nil {hf : Nat → Nat} {s : RunState} {x : Nat} :
    AccessibleS hf [] s x ↔ Accessible hf s x := by
  unfold AccessibleS Accessible
  simp only [GState.callPark_nil, Nat.add_zero]

theorem RunState.threadLocalS_nil {hf : Nat → Nat} {s : RunState} :
    s.ThreadLocalS hf [] ↔ s.ThreadLocal hf := by
  constructor
  · intro h x o hx ho hu
    obtain ⟨h1, h2⟩ := h x o (.inl hx) ho hu
    exact ⟨fun h' => h1 (AccessibleS.iff_nil.mpr h'), h2⟩
  · intro h x o hx ho hu
    rcases hx with hx | ⟨w, -, hw, -⟩
    · obtain ⟨h1, h2⟩ := h x o hx ho hu
      exact ⟨fun h' => h1 (AccessibleS.iff_nil.mp h'), h2⟩
    · exact absurd hw List.not_mem_nil

/-- **At no writer of the call's, `DisciplineS` is `DisciplineP`.** -/
theorem DisciplineS.iff_nil {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState} :
    DisciplineS Q P hf [] s ↔ DisciplineP Q P hf s := by
  constructor
  · intro h
    exact {
      inv := h.inv
      markHeld_le := h.markHeld_le
      committed := h.committed
      present := h.present
      notDeleting := h.notDeleting
      retained := h.retained
      staleSource := h.staleSource
      deletions := h.deletions
      tokens := h.tokens
      reserved := h.reserved
      marked := h.marked
      reservedLive := h.reservedLive
      disjoint := h.disjoint
      reservedPrivate := h.reservedPrivate
      markedShared := h.markedShared
      pendingEdge := h.pendingEdge
      markedHidden := h.markedHidden
      callParked := h.callParked
      callMark := h.callMark
      callOne := h.callOne
      pendWF := h.pendWF
      pendPublic := h.pendPublic
      ledgerWF := h.ledgerWF
      winNotQ := h.winNotQ
      sharedClosed := h.sharedClosed
      owned := fun a o hq ho hu => ⟨fun h' => (h.owned a o hq ho hu).1 (AccessibleS.iff_nil.mpr h'),
        (h.owned a o hq ho hu).2⟩
      threadLocal := RunState.threadLocalS_nil.mp h.threadLocal }
  · intro h
    exact {
      inv := h.inv
      markHeld_le := h.markHeld_le
      committed := h.committed
      present := h.present
      notDeleting := h.notDeleting
      retained := h.retained
      staleSource := h.staleSource
      deletions := h.deletions
      tokens := h.tokens
      reserved := h.reserved
      marked := h.marked
      reservedLive := h.reservedLive
      disjoint := h.disjoint
      reservedPrivate := h.reservedPrivate
      markedShared := h.markedShared
      pendingEdge := h.pendingEdge
      markedHidden := h.markedHidden
      callParked := h.callParked
      callMark := h.callMark
      callOne := h.callOne
      pendWF := h.pendWF
      pendPublic := h.pendPublic
      ledgerWF := h.ledgerWF
      winNotQ := h.winNotQ
      sharedClosed := h.sharedClosed
      owned := fun a o hq ho hu => ⟨fun h' => (h.owned a o hq ho hu).1 (AccessibleS.iff_nil.mp h'),
        (h.owned a o hq ho hu).2⟩
      threadLocal := RunState.threadLocalS_nil.mpr h.threadLocal
      writerStale := fun _ _ hw => absurd hw List.not_mem_nil }


/-! ### `DisciplineS` through OP3-2a's ghost forms

`AccessibleS` is `AccessibleX` at the call's writers' parks
(`X = callPark (· ∈ W)`), and `ThreadLocalS` is `ThreadLocalX` at those
parks and the call's writers' roots (`ρ`): the preservation lemmas of
RelySteps.lean's `…X` forms serve `DisciplineS` with these instances. -/

theorem AccessibleS.iff_X {hf : Nat → Nat} {W : List Nat} {s : RunState} {x : Nat} :
    AccessibleS hf W s x ↔ AccessibleX hf (s.g.callPark (· ∈ W)) s x := Iff.rfl

/-- What the call reaches, its writers' reach included, is `CallAccessibleR`
at the call's writers' roots. -/
theorem CallAccessibleR.iff_writers {hf : Nat → Nat} {W : List Nat} {s : RunState} {x : Nat} :
    CallAccessibleR hf (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) s x ↔
      (CallAccessible hf s x ∨ ∃ w ∈ s.g.writers, w.dst ∈ W ∧ s.g.OpReach (.writer w) x) := by
  constructor
  · intro h
    rcases OwnedReach.or_roots h with h | h
    · exact .inl h
    · obtain ⟨r, ⟨w, hw, hW, hr⟩, h'⟩ := h.exists_root
      exact .inr ⟨w, hw, hW, h'.trans_roots fun _ e => .root (e ▸ hr)⟩
  · rintro (h | ⟨w, hw, hW, h⟩)
    · exact CallAccessibleR.of_call h
    · exact h.trans_roots fun r hr => .root (.inr ⟨w, hw, hW, hr⟩)

theorem RunState.threadLocalS_iff_X {hf : Nat → Nat} {W : List Nat} {s : RunState} :
    s.ThreadLocalS hf W ↔ s.ThreadLocalX hf (s.g.callPark (· ∈ W))
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) :=
  ⟨fun h x o hx ho hu => h x o (CallAccessibleR.iff_writers.1 hx) ho hu,
    fun h x o hx ho hu => h x o (CallAccessibleR.iff_writers.2 hx) ho hu⟩

/-- A `DisciplineS` state's `DisciplineB` fields. -/
theorem DisciplineS.toB {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) : DisciplineB Q P hf s :=
  ⟨hd.inv, hd.markHeld_le, hd.committed, hd.present, hd.notDeleting, hd.retained, hd.staleSource,
    hd.deletions, hd.tokens, hd.reserved, hd.marked, hd.reservedLive, hd.disjoint, hd.reservedPrivate,
    hd.markedShared, hd.pendingEdge, hd.markedHidden, hd.callParked, hd.callMark, hd.callOne, hd.pendWF,
    hd.pendPublic, hd.ledgerWF, hd.winNotQ, hd.sharedClosed⟩

/-- `DisciplineS.owned` as OP3-2a's `owned` at `X = callPark (· ∈ W)`. -/
theorem DisciplineS.ownedX {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) :
    ∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ AccessibleX hf (s.g.callPark (· ∈ W)) s a ∧ ¬ DelAccess s a :=
  hd.owned

/-- `DisciplineS.threadLocal` as OP3-2a's `ThreadLocalX`. -/
theorem DisciplineS.threadLocalX {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) : s.ThreadLocalX hf (s.g.callPark (· ∈ W))
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) :=
  RunState.threadLocalS_iff_X.1 hd.threadLocal

/-- A `DisciplineS` state from its `DisciplineB` fields, `owned` and
`threadLocal` in OP3-2a's ghost forms, and `writerStale`. -/
theorem DisciplineS.ofB {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineB Q P hf s)
    (hown : ∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ AccessibleX hf (s.g.callPark (· ∈ W)) s a ∧ ¬ DelAccess s a)
    (htl : s.ThreadLocalX hf (s.g.callPark (· ∈ W))
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r))
    (hws : ∀ w ∈ s.g.writers, w.dst ∈ W → ∀ y, s.g.OpReach (.writer w) y →
      ∀ x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D) : DisciplineS Q P hf W s :=
  ⟨hd.inv, hd.markHeld_le, hd.committed, hd.present, hd.notDeleting, hd.retained, hown, hd.staleSource,
    hd.deletions, hd.tokens, hd.reserved, hd.marked, hd.reservedLive, hd.disjoint, hd.reservedPrivate,
    hd.markedShared, hd.pendingEdge, hd.markedHidden, hd.callParked, hd.callMark, hd.callOne, hd.pendWF,
    hd.pendPublic, hd.ledgerWF, hd.winNotQ, hd.sharedClosed, RunState.threadLocalS_iff_X.2 htl, hws⟩

/-- The ghost forms depend on the state's writers alone: kept by a step
keeping the call's writers. -/
theorem GState.callPark_congr {g g' : GState} {W : List Nat}
    (h : g'.writers.filter (fun w => decide (w.dst ∈ W)) = g.writers.filter (fun w => decide (w.dst ∈ W)))
    (q : Nat) : g'.callPark (· ∈ W) q = g.callPark (· ∈ W) q := by
  unfold GState.callPark; rw [h]

theorem GState.writerRoot_congr {g g' : GState} {W : List Nat}
    (h : g'.writers.filter (fun w => decide (w.dst ∈ W)) = g.writers.filter (fun w => decide (w.dst ∈ W)))
    (r : Nat) : (∃ w ∈ g'.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) ↔
      (∃ w ∈ g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) := by
  have key : ∀ l : List EdgeWriter, (∃ w ∈ l, w.dst ∈ W ∧ (PendingOp.writer w).Root r) ↔
      ∃ w ∈ l.filter (fun w => decide (w.dst ∈ W)), (PendingOp.writer w).Root r := fun l => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨w, hw, hW, hr⟩ => ⟨w, ⟨hw, hW⟩, hr⟩, fun ⟨w, ⟨hw, hW⟩, hr⟩ => ⟨w, hw, hW, hr⟩⟩
  rw [key, key, h]

end LeanObjectModel
