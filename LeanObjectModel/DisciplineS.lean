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


/-! ### The call's writers' parks among the operations' -/

/-- What the call's writers park, summed over the operations in flight. -/
theorem GState.callPark_eq_sum (g : GState) (W : List Nat) (q : Nat) :
    g.callPark (· ∈ W) q = (g.pend.map fun op => match op with
      | .writer w => if w.dst ∈ W then w.parked q else 0
      | _ => 0).sum := by
  unfold GState.callPark GState.writers
  induction g.pend with
  | nil => rfl
  | cons op l ih =>
    simp only at ih
    cases op <;> simp only [List.filterMap_cons, PendingOp.writer?, List.map_cons, List.sum_cons, ih,
      List.filter_cons, Nat.zero_add]
    rename_i w
    by_cases h : w.dst ∈ W <;> simp [h, ih]

/-- An operation's share of what the call's writers park is at most what
it parks, and nothing of what the get windows park. -/
theorem PendingOp.callPark_le (op : PendingOp) (W : List Nat) (q : Nat) :
    (match op with
      | .writer w => if w.dst ∈ W then w.parked q else 0
      | _ => 0) + op.winParked q ≤ op.parked q := by
  cases op with
  | writer w => by_cases h : w.dst ∈ W <;> simp [h, PendingOp.winParked, PendingOp.parked]
  | refGet x w ph l =>
    simp only [PendingOp.winParked, PendingOp.parked, Nat.zero_add]; omega
  | _ => simp [PendingOp.winParked, PendingOp.parked]

theorem List.sum_map_le_map {α : Type} (l : List α) (F G : α → Nat) (h : ∀ a ∈ l, F a ≤ G a) :
    (l.map F).sum ≤ (l.map G).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem List.sum_map_add' {α : Type} (l : List α) (F G : α → Nat) :
    (l.map fun a => F a + G a).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- What the call's writers park and what the get windows park are apart
among what the operations park. -/
theorem GState.callPark_add_winHeld_le (g : GState) (W : List Nat) (q : Nat) :
    g.callPark (· ∈ W) q + g.winHeld q ≤ g.pendHeld q := by
  rw [GState.callPark_eq_sum]
  unfold GState.winHeld GState.pendHeld
  rw [← List.sum_map_add']
  exact List.sum_map_le_map _ _ _ fun op _ => op.callPark_le W q

theorem GState.callPark_le_pendHeld (g : GState) (W : List Nat) (q : Nat) :
    g.callPark (· ∈ W) q ≤ g.pendHeld q := by
  have := g.callPark_add_winHeld_le W q; omega

/-- What the call's writers park and what another operation in flight
parks are apart among what the operations park. -/
theorem List.sum_map_add_le_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (F G : α → Nat)
    (ha : a ∈ l) (h0 : F a = 0) (hle : ∀ b, F b ≤ G b) : (l.map F).sum + G a ≤ (l.map G).sum := by
  have e1 := List.sum_map_erase (F := F) ha
  have e2 := List.sum_map_erase (F := G) ha
  have := List.sum_map_le_map (l.erase a) F G fun b _ => hle b
  omega

theorem GState.callPark_add_parked_le {g : GState} {W : List Nat} {op : PendingOp} (hop : op ∈ g.pend)
    (hW : ∀ w, op = .writer w → w.dst ∉ W) (q : Nat) :
    g.callPark (· ∈ W) q + op.parked q ≤ g.pendHeld q := by
  rw [GState.callPark_eq_sum]
  unfold GState.pendHeld
  refine List.sum_map_add_le_of_mem _ (fun op : PendingOp => op.parked q) hop ?_ fun o =>
    Nat.le_trans (Nat.le_add_right _ _) (o.callPark_le W q)
  cases op with
  | writer w => simp [hW w rfl]
  | _ => rfl

/-- A sum over a list depends on the multiplicities of the elements it
counts alone. -/
theorem List.sum_map_eq_zero_of {α : Type} {l : List α} {F : α → Nat} (h : ∀ a ∈ l, F a = 0) :
    (l.map F).sum = 0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, h b List.mem_cons_self, Nat.zero_add]
    exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem List.sum_map_congr_count {α : Type} [DecidableEq α] {l l' : List α} {F : α → Nat}
    (h : ∀ a, F a ≠ 0 → l'.count a = l.count a) : (l'.map F).sum = (l.map F).sum := by
  induction l' generalizing l with
  | nil =>
    refine (List.sum_map_eq_zero_of fun a ha => Classical.byContradiction fun hne => ?_).symm
    have h1 := h a hne
    have h2 := List.count_pos_iff.mpr ha
    simp only [List.count_nil] at h1
    omega
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : F a = 0
    · rw [ha, Nat.zero_add]
      exact ih fun b hb => by
        have := h b hb
        have hab : b ≠ a := fun e => hb (e ▸ ha)
        rw [List.count_cons] at this
        simpa [Ne.symm hab] using this
    · have hmem : a ∈ l := by
        have := h a ha
        rw [List.count_cons_self] at this
        exact List.count_pos_iff.mp (by omega)
      have e := List.sum_map_erase (F := F) hmem
      rw [ih (l := l.erase a) fun b hb => by
        have := h b hb
        rw [List.count_erase, List.count_cons] at *
        by_cases e : b = a
        · subst e; simp at this ⊢; omega
        · simp [Ne.symm e] at this ⊢; omega]
      omega

/-- The call's writers' parks after another thread's step are those
before: it keeps each of the call's writers' records
(`OtherStepT.callWriters`). -/
theorem GState.callPark_of_counts {g g' : GState} {W : List Nat}
    (h : ∀ w : EdgeWriter, w.dst ∈ W → g'.pend.count (.writer w) = g.pend.count (.writer w)) (q : Nat) :
    g'.callPark (· ∈ W) q = g.callPark (· ∈ W) q := by
  rw [GState.callPark_eq_sum, GState.callPark_eq_sum]
  exact List.sum_map_congr_count (fun op hne => by
    cases op with
    | writer w =>
      by_cases hw : w.dst ∈ W
      · exact h w hw
      · simp [hw] at hne
    | _ => simp at hne)

/-- The call's writers' roots after another thread's step are those
before. -/
theorem GState.writerRoot_of_counts {g g' : GState} {W : List Nat}
    (h : ∀ w : EdgeWriter, w.dst ∈ W → g'.pend.count (.writer w) = g.pend.count (.writer w)) (r : Nat) :
    (∃ w ∈ g'.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) ↔
      (∃ w ∈ g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) := by
  have hm : ∀ {g : GState} {w : EdgeWriter}, w ∈ g.writers ↔ 0 < g.pend.count (.writer w) := by
    intro g w
    unfold GState.writers
    rw [List.count_pos_iff, List.mem_filterMap]
    constructor
    · rintro ⟨op, hop, e⟩
      cases op <;> simp [PendingOp.writer?] at e
      subst e; exact hop
    · intro hw; exact ⟨_, hw, rfl⟩
  constructor
  · rintro ⟨w, hw, hW, hr⟩; exact ⟨w, hm.2 (h w hW ▸ hm.1 hw), hW, hr⟩
  · rintro ⟨w, hw, hW, hr⟩; exact ⟨w, hm.2 ((h w hW).symm ▸ hm.1 hw), hW, hr⟩

/-- A writer's roots are among the roots the operations in flight expose. -/
theorem GState.writerRoot_pendRoot {g : GState} {w : EdgeWriter} (hw : w ∈ g.writers) {r : Nat}
    (hr : (PendingOp.writer w).Root r) : g.PendRoot r := by
  have hop : PendingOp.writer w ∈ g.pend := by
    unfold GState.writers at hw
    obtain ⟨op, hop, e⟩ := List.mem_filterMap.mp hw
    cases op <;> simp [PendingOp.writer?] at e
    subst e; exact hop
  rcases hr with h | h | h
  · exact .inl (Nat.lt_of_lt_of_le h (PendingOp.parked_le_pendHeld hop r))
  · exact .inr (.inl (Nat.lt_of_lt_of_le h (GState.acquires_le_pendAcq hop r)))
  · exact .inr (.inr ⟨_, hop, h⟩)


/-! ### What another operation in flight reaches the other threads reach,
the call's writers' parks the call's -/

/-- **What one operation in flight reaches is reached from its parked
references, its acquisitions or a persistent object**: `PendReach.of_roots`
for one operation, its lender's chain from a reference it parks. -/
theorem GState.OpReach.of_roots {g : GState} {op : PendingOp} {Rt : Nat → Prop} (hw : g.PendingWF)
    (hop : op ∈ g.pend)
    (h1 : ∀ r, 0 < op.parked r → Rt r) (h2 : ∀ r, 0 < op.acquires r → Rt r)
    (h3 : ∀ r o, g.V.heap r = some o → o.1.rc = 0 → r ∉ g.D → Rt r) {x : Nat}
    (hx : g.OpReach op x) : OwnedReach g.V.heap g.L (fun _ => True) Rt x := by
  refine hx.trans_roots fun r hr => ?_
  rcases hr with hr | hr | hn
  · exact .root (h1 r hr)
  · exact .root (h2 r hr)
  · rcases (hw.lender _ hop).lender_or with ⟨a, l, hok, hnl, hpk⟩ | ⟨w, rfl⟩ | ⟨x₀, w₀, b₀, rfl⟩ | ⟨t₀, a₀, rfl⟩
    rotate_left
    · exact .root (h1 r (by have := EdgeWriter.parked_node (w := w) hn; simp only [PendingOp.parked]; omega))
    · simp [PendingOp.nodes, Lender.nodes] at hn
    · simp [PendingOp.nodes] at hn
    rw [hnl] at hn
    have hchain : ∀ {chain : List Nat}, g.ChainTo chain a →
        (∀ h : 0 < chain.length, OwnedReach g.V.heap g.L (fun _ => True) Rt chain[0]) →
        ∀ y ∈ chain, OwnedReach g.V.heap g.L (fun _ => True) Rt y := fun {chain} hc h0 =>
      chain_forall h0 fun k hk ih => by
        obtain ⟨o, ho, hlt⟩ := hc.2.2.1 k chain[k] chain[k + 1]
          (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk)
        exact .edge ih ho (by omega) trivial
    cases l with
    | parked q => simp [Lender.nodes] at hn
    | slot chain =>
      refine hchain hok (fun h0 => .root (h1 _ ?_)) r hn
      cases chain with
      | nil => cases h0
      | cons c t =>
        have h₂ := hpk c
        simp [Lender.parkedAt] at h₂ ⊢; omega
    | persistent chain =>
      obtain ⟨hc, r0, o, hh, ho, h0⟩ := hok
      refine hchain hc (fun hl => .root ?_) r hn
      cases chain with
      | nil => cases hl
      | cons c t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        exact h3 _ o ho h0 (hc.2.1 _ List.mem_cons_self)

/-- **What an operation in flight but the call's writers reaches, the
other threads reach with the call's writers' parks the call's**
(`AccessibleX` at `callPark`): its parked references are among the
threads' beside the call's, its caller's and the call's writers'
(`committed`, `GState.callPark_add_parked_le`), and so are its
acquisitions' (`committed`'s pending increments). -/
theorem GState.OpReach.accessibleX {hf : Nat → Nat} {s : RunState} {W : List Nat} {op : PendingOp}
    (hw : s.g.PendingWF)
    (hcom : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q)
    (hop : op ∈ s.g.pend) (hW : ∀ w, op = .writer w → w.dst ∉ W) {x : Nat} (hx : s.g.OpReach op x) :
    AccessibleX hf (s.g.callPark (· ∈ W)) s x :=
  GState.OpReach.of_roots hw hop
    (fun r h => .inl (by
      have := hcom r; have := GState.callPark_add_parked_le hop hW r; omega))
    (fun r h => .inl (by
      have := hcom r; have := s.g.callPark_le_pendHeld W r
      have := GState.acquires_le_pendAcq hop r; have := hw.ledger r; omega))
    (fun r o ho h0 hrD => .inr ⟨⟨o, ho, h0⟩, hrD⟩) hx

section
variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}

/-- `OtherStepP.disciplineX`'s `hcX` at the call's writers' parks: a step
of another thread keeping the call's writers consumes only references
beside the call's, its caller's and the call's writers' (`notPending`). -/
theorem OtherStepP.hcX_callPark {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OtherStepP A Ψ Q Pw hf c p s s')
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) :
    ∀ q, 0 < c q → s.mine q + s.g.callPark (· ∈ W) q + hf q < s.g.held q := fun q hq => by
  have h1 := h.notPending q
  have h2 := s'.g.callPark_add_winHeld_le W q
  have h3 := GState.callPark_of_counts hkeep q
  have h4 := Nat.min_le_right (p q + (s.g.L.count (.incPending q) - s'.g.L.count (.incPending q)))
    (s'.g.winHeld q - s.g.winHeld q)
  omega

/-- `OtherStepP.disciplineX`'s `hopX` at the call's writers' parks: the
operation a step of another thread's operation advances is none of the
call's writers (`hkeep`). -/
theorem OtherStepP.hopX_callPark {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (_h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineB Q Pw hf s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) :
    PendStep A c p s.g s'.g → ∀ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op →
      ∀ x, s.g.OpReach op x → AccessibleX hf (s.g.callPark (· ∈ W)) s x :=
  fun _ _ hop hne _ hx => GState.OpReach.accessibleX hd.pendWF hd.committed hop
    (fun w e hW => hne (e ▸ hkeep w hW)) hx


/-- **Another thread's step keeping the call's writers keeps `DisciplineS`**
(`OtherStepP.disciplineX` at `X = callPark W` and the call's writers' roots
`ρ`, which the step keeps, `hkeep`). What the call's writers reach after
the step with a `stale` entry is on the deletion list: an object off it
with a `stale` entry the call did not see before the step (its entry kept:
`staleSource`; changed: the step's `staleRule`); an unshared one the call
reached before the step through its own references (seen) or a writer's
(`writerStale`, or with a changed entry, the other threads' to reach:
`ThreadLocalX`); a shared unmarked one is seen after the step, so before
it or newly published, with no `stale` entry then and its entries kept
(`OtherStepP.visible_backB`); a marked one is the call's own marking's,
which the call sees. -/
theorem DisciplineS.otherStepP {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) :
    Rely (fun a => Q a ∧ ¬ Pw a) hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc := by
  have hX : ∀ q, s.g.callPark (· ∈ W) q ≤ s.g.pendHeld q := s.g.callPark_le_pendHeld W
  have hcX := h.hcX_callPark hkeep
  have hopX := h.hopX_callPark hd.toB hkeep
  have hρe : (fun r => ∃ w ∈ s'.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) =
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) :=
    funext fun r => propext (GState.writerRoot_of_counts hkeep r)
  have hXe : s'.g.callPark (· ∈ W) = s.g.callPark (· ∈ W) := funext (GState.callPark_of_counts hkeep)
  have hρ : ∀ r, (∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) → s.g.PendRoot r :=
    fun r ⟨_, hw, _, hr⟩ => GState.writerRoot_pendRoot hw hr
  have hρ' : ∀ r, (∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) → s'.g.PendRoot r :=
    fun r hr => by
      obtain ⟨w, hw, -, hr⟩ := (GState.writerRoot_of_counts hkeep r).2 hr
      exact GState.writerRoot_pendRoot hw hr
  obtain ⟨hrely, hdB', hown', htl', hinv', hrc⟩ :=
    h.disciplineX hd.toB hd.ownedX hd.threadLocalX hX hcX hopX hρ hρ'
  refine ⟨hrely, DisciplineS.ofB hdB' (by rw [hXe]; exact hown') (by rw [hXe, hρe]; exact htl') ?_, hrc⟩
  -- what the call's writers reach after the step with a `stale` entry
  intro w hw hW y hy x hpos'
  have hya : (s'.g.V.heap y).isSome := by
    have := hinv'.1.stale_le y x
    cases e : s'.g.V.heap y with
    | none => rw [e] at this; simp only [Option.map_none, Option.getD_none] at this; omega
    | some _ => rfl
  refine Classical.byContradiction fun hyD' => ?_
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hya
  have hyD : y ∉ s.g.D := fun hyD => by
    have := h.step.D_back hyD hyD'; rw [this] at ho'; cases ho'
  have hcaR : CallAccessibleR hf (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) s' y := by
    rw [← hρe]; exact CallAccessibleR.iff_writers.2 (.inr ⟨w, hw, hW, hy⟩)
  -- the source was not seen by the call before the step
  have hcases : (0 < s.g.L.count (.stale y x) ∧
        s'.g.L.count (.stale y x) = s.g.L.count (.stale y x)) ∨
      (s'.g.L.count (.stale y x) ≠ s.g.L.count (.stale y x) ∧ OtherAccessible hf s y) := by
    by_cases e : s'.g.L.count (.stale y x) = s.g.L.count (.stale y x)
    · exact .inl ⟨by rw [← e]; exact hpos', e⟩
    · exact .inr ⟨e, (h.staleRule y x hyD hya e).1⟩
  have hnv : ¬ Visible hf s y := by
    rcases hcases with ⟨hpos, -⟩ | ⟨e, -⟩
    · exact (hd.staleSource y x hpos).resolve_left hyD
    · exact (h.staleRule y x hyD hya e).2
  -- the states after the step: the global invariant, the call's references among the threads'
  have hge' : ∀ q, s'.mine q + hf q ≤ s'.g.held q := fun q => by
    have := hdB'.markHeld_le q; omega
  have hρD' : ∀ r, (∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) → r ∉ s'.g.D :=
    fun r hr => (GState.PendRoot.live hinv'.1 hdB'.pendWF hdB'.committed (hρ' r hr)).elim
      (fun h1 => (hinv'.1.held_live h1).1) And.right
  have hmh' : ∀ x, s'.g.Marked x → ¬ s'.g.CallReserved x →
      ¬ CallAccessibleR hf (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) s' x :=
    fun x hm hnc hx => by
      rcases OwnedReach.or_roots hx with hx | hx
      · exact (hdB'.markedHidden x hm).1 hnc hx
      · exact (hdB'.pendPublic x (hx.trans_roots fun r h => .root (hρ' r h))).1 hm
  cases hu : isUnshared o'.1.rc with
  | true =>
    obtain ⟨o, ho, hu0, hca0⟩ := h.callAccessibleR_back hd.toB hd.threadLocalX hX hopX hρ hρD' hinv'
      hge' hdB'.sharedClosed hmh' y hcaR o' ho' hu
    rcases CallAccessibleR.iff_writers.1 hca0 with hca | ⟨w', hw', hW', hy'⟩
    · exact hnv (CallAccessible.visible hca)
    · rcases hcases with ⟨hpos, -⟩ | ⟨-, hacc⟩
      · exact hyD (hd.writerStale w' hw' hW' y hy' x hpos)
      · exact (hd.threadLocalX y o hca0 ho hu0).1 (hacc.accessibleX hX)
  | false =>
    by_cases hm : s'.g.Marked y
    · have hcr' : s'.g.CallReserved y := Classical.byContradiction fun hnc => hmh' y hm hnc hcaR
      have hcr : s.g.CallReserved y := (GState.callReserved_congr h.callMarks y).1 hcr'
      exact hnv (CallAccessible.visible (CallAccessible.of_callReserved hd.callParked hd.callMark hcr))
    · have hv : Visible hf s' y := .root (.inr ⟨⟨o', ho', hu, .inr hm⟩, hyD'⟩)
      obtain ⟨M, hMs, hvb, -, hMk, -, -⟩ := h.visible_backB hd.toB
      rcases hvb y hv with ⟨-, hv0 | hM⟩ | ⟨h0, -⟩
      · exact hnv hv0
      · rcases hcases with ⟨hpos, -⟩ | ⟨e, -⟩
        · have := hMs y hM x; omega
        · exact e (hMk y hM x hya)
      · rcases hcases with ⟨hpos, -⟩ | ⟨-, hacc⟩
        · have := hd.inv.1.stale_le y x
          rw [h0] at this; simp only [Option.map_none, Option.getD_none] at this; omega
        · have := OwnedReach.isSome hd.inv.1 (fun r hr => by
            rcases hr with hr | ⟨⟨o, ho, -⟩, -⟩
            · obtain ⟨_, _, h⟩ := hd.inv.1.held_live (a := r) (by omega); rw [h]; rfl
            · rw [ho]; rfl) hacc
          rw [h0] at this; cases this


/-! ### The index: what `DisciplineS` reads of `W` -/

/-- `DisciplineS` reads `W` at the destinations of the writers in flight
alone. -/
theorem DisciplineS.congrW {Q P : Nat → Prop} {hf : Nat → Nat} {W W' : List Nat} {s : RunState}
    (hW : ∀ w ∈ s.g.writers, (w.dst ∈ W' ↔ w.dst ∈ W)) (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf W' s := by
  have hX : s.g.callPark (· ∈ W') = s.g.callPark (· ∈ W) := funext fun q => by
    unfold GState.callPark
    rw [List.filter_congr (q := fun w => decide (w.dst ∈ W)) fun w hw => decide_eq_decide.mpr (hW w hw)]
  have hρ : (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W' ∧ (PendingOp.writer w).Root r) =
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) :=
    funext fun r => propext ⟨fun ⟨w, hw, h1, h2⟩ => ⟨w, hw, (hW w hw).1 h1, h2⟩,
      fun ⟨w, hw, h1, h2⟩ => ⟨w, hw, (hW w hw).2 h1, h2⟩⟩
  refine DisciplineS.ofB hd.toB (by rw [hX]; exact hd.ownedX) (by rw [hX, hρ]; exact hd.threadLocalX) ?_
  intro w hw h1 y hy x hx
  exact hd.writerStale w hw ((hW w hw).1 h1) y hy x hx

/-- The index after another thread's step: those of `W` still in flight. -/
theorem DisciplineS.keepW {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) : DisciplineS Q P hf (s.g.keepW W) s :=
  hd.congrW fun w hw => by
    unfold GState.keepW
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨w, hw, rfl⟩, h⟩⟩


/-- **Another thread's step keeps `DisciplineS`** at the index after it
(`GState.keepW`), its legacy image one or two `OtherStepP` steps
(`OtherStepT.legacy`; the call's writers kept: `OtherStepT.callWriters`);
or it is a partial checked landing of another thread's writer
(`DisciplineS.writerLand` closes that case: `DisciplineS.otherStepT`). -/
theorem DisciplineS.otherStepT_or {P : Nat → Prop} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    {W : List Nat} (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf (s'.g.keepW W) s' ∨
      ∃ t' w a k, k < w.out.length ∧ WriterLand A t' w a k s.g s'.g ∧ w.dst ∉ W := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hP₁, hP₂, t', a, he⟩ | ⟨t', w, a, k, hk, hl⟩
  · exact .inl (hd.otherStepP hP hkeep).2.1.keepW
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    have hd₂ := (hd.otherStepP hP₁ fun w hw => by rw [← hc w]; exact hkeep w hw).2.1
    exact .inl (hd₂.otherStepP hP₂ fun w _ => hc w).2.1.keepW
  · refine .inr ⟨t', w, a, k, hk, hl, fun hW => ?_⟩
    -- the landing changes the writer's record: it is none of the call's
    have hm := hl.1.1
    have hk1 := hl.1.2.1.1
    have e := hkeep w hW
    obtain ⟨-, s₁, -, -, -, -, -, -, -, -, -, -, hp⟩ := hl
    have hne : PendingOp.writer { w with out := w.out.drop k } ≠ .writer w := fun h => by
      have := congrArg (fun w : EdgeWriter => w.out.length) (PendingOp.writer.inj h)
      simp only [List.length_drop] at this; omega
    have h0 : s'.g.pend.count (.writer w) = 0 := by
      rw [hp, List.count_eq_zero]
      intro hmem
      obtain ⟨op, -, hop⟩ := List.mem_map.mp hmem
      by_cases e : op = .writer w
      · simp only [e, ↓reduceIte] at hop; exact hne hop
      · simp only [e, ↓reduceIte] at hop
    have := List.count_pos_iff.mpr hm
    omega

end

/-! ### A writer's partial checked landing, as a frame -/

section PartialLand

variable {A : AddrProfile}

/-- A checked landing changes no object but its target. -/
theorem CheckedLand.heap_other {t a n : Nat} {s s' : GState} (h : CheckedLand A t a n s s') {x : Nat}
    (hx : x ≠ a) : s'.V.heap x = s.V.heap x := by
  obtain ⟨s₂, ⟨g₁, hp, ha, -⟩, -, hk, e⟩ := h.envStale
  subst e
  obtain ⟨o, -, -, hi, hL⟩ := CheckedLand.prim_inc rfl rfl h.2.1 hp.1
  obtain ⟨o₂, -, hV, -⟩ := hi
  have hg : g₁.V.heap x = s.V.heap x := by rw [hV]; simp [LeanHeap.setRc, hx]
  show s₂.V.heap x = _
  cases e₁ : s.V.heap x with
  | none => rw [ha.none_iff, hg, e₁]
  | some o₁ =>
    have hg1 : g₁.V.heap x = some o₁ := hg.trans e₁
    cases e₂ : s₂.V.heap x with
    | none => rw [ha.none_iff, hg1] at e₂; cases e₂
    | some o' =>
      obtain ⟨r, rfl⟩ := ha.body x hg1 e₂
      have hr := ha.rc_sub_count x hg1 e₂
      rw [hL, List.count_append, hk] at hr
      have h0 : (List.replicate (incSkipped o.1.rc n) (InFlight.skippedInc a)).count (.skippedInc x) = 0 :=
        List.count_eq_zero.mpr fun hm => hx (by cases List.eq_of_mem_replicate hm; rfl)
      rw [h0] at hr
      simp only [Nat.add_zero] at hr
      have : r = o₁.1.rc := by simpa using hr
      subst this; rfl

/-- A checked landing's target: its body kept, its count `n` lower and still
shared. -/
theorem CheckedLand.heap_self {t a n : Nat} {s s' : GState} (h : CheckedLand A t a n s s') {o : Obj}
    (ho : s.V.heap a = some o) :
    s'.V.heap a = some ({ o.1 with rc := o.1.rc - n }, o.2) ∧ o.1.rc < 0 ∧
      isUnshared o.1.rc = false ∧ isUnshared (o.1.rc - n) = false := by
  obtain ⟨o₀, ho₀, h0, h1⟩ := h.2.2.2.1
  rw [ho] at ho₀; cases ho₀
  have hfr := (CheckedLand.frame h).2.2.2 a
  cases e' : s'.V.heap a with
  | none => rw [hfr, ho] at e'; cases e'
  | some o' =>
    have hrc := h.rc_sub ho e'
    obtain ⟨s₂, ⟨g₁, hp, ha, -⟩, -, -, e⟩ := h.envStale
    subst e
    obtain ⟨o₁, -, ho₁, hi, -⟩ := CheckedLand.prim_inc rfl rfl h.2.1 hp.1
    rw [ho] at ho₁; cases ho₁
    obtain ⟨o₂, hb, hV, -⟩ := hi
    rw [ho] at hb; cases hb
    have hg : g₁.V.heap a = some ({ o.1 with rc := incRefN o.1.rc n }, o.2) := by
      rw [hV]; simp [LeanHeap.setRc, ho]
    obtain ⟨r, er⟩ := ha.body a hg e'
    have hu := ha.isUnshared_eq a hg e'
    subst er
    simp only at hrc hu
    subst hrc
    refine ⟨rfl, h0, by simp [isUnshared]; omega, ?_⟩
    rw [hu]
    obtain ⟨hn, hm, -⟩ := mtMove_incRefN o.1.rc n h0
    rcases hm with hm | hm
    · rw [hm]; simp [isUnshared]; omega
    · simp [isUnshared]; omega

/-- **A writer's checked landing, as a frame**: no object but the target
changes, the target's count `k` lower and still shared; the threads'
references, the deletions, markings and tokens kept; the ledger less `k`
of the writer's `edgeInc` entries; the operations in flight less the
record, the writer's `out` dropped by `k`. -/
theorem WriterLand.facts {t : Nat} {w : EdgeWriter} {a k : Nat} {s s' : GState}
    (h : WriterLand A t w a k s s') :
    (∀ x, x ≠ a → s'.V.heap x = s.V.heap x) ∧
    (∀ o, s.V.heap a = some o →
      s'.V.heap a = some ({ o.1 with rc := o.1.rc - k }, o.2) ∧ o.1.rc < 0 ∧
        isUnshared o.1.rc = false ∧ isUnshared (o.1.rc - k) = false) ∧
    s'.held = s.held ∧ s'.D = s.D ∧ s'.marks = s.marks ∧ s'.dels = s.dels ∧ s'.raw = s.raw ∧
    s'.resv = s.resv ∧ s'.L = eraseN (.edgeInc w.dst a) k s.L ∧
    s'.pend = mapWriter w { w with out := w.out.drop k } (s.pend.erase (.staleCheck t a)) := by
  obtain ⟨-, s₁, hcl, hV, -, hheld, hL, hD, hdels, hraw, hresv, hmarks, hpend⟩ := h
  have hfr := CheckedLand.frame hcl
  obtain ⟨s₂, hs, -, hL₂, e⟩ := hcl.envStale
  refine ⟨fun x hx => by rw [hV]; exact hcl.heap_other hx,
    fun o ho => by rw [hV]; exact hcl.heap_self ho, hheld, by rw [hD, hfr.1], by rw [hmarks, hfr.2.1],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdels, e]; exact hs.dels
  · rw [hraw, e]; exact hs.store.1
  · rw [hresv, e]; exact hs.store.2
  · rw [hL, e]; show eraseN _ k s₂.L = _; rw [hL₂]
  · rw [hpend, hcl.pend]

/-- Edges written before their increments (`edgeInc` entries) settled by
references the thread holds: the references move into the edges, no count
changes (`GlobalCount.settleHeld`, for an edge's entries). -/
theorem GlobalCount.settleEdges {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    {d a k : Nat} (h : GlobalCount H held (L ++ List.replicate k (.edgeInc d a)) D) (hk : k ≤ held a) :
    GlobalCount H (fun c => held c - if c = a then k else 0) L D := by
  refine h.ledger (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate]
    by_cases hc : c = a
    · subst hc; simp only [InFlight.target, InFlight.weight, ↓reduceIte]; push_cast; omega
    · simp only [InFlight.target, Ne.symm hc, hc, ↓reduceIte]; push_cast; omega
  · refine hU.of_ledger (by have := hU.1; omega) (fun x hx _ => .inl (List.mem_append_left _ hx))
      (fun src => ?_)
    rw [List.count_append, List.count_replicate]; simp
  · have := h.stale_le src c
    rw [List.count_append, List.count_replicate] at this
    simpa using this

/-- A writer's checked landing keeps the global invariant: the landing's
(`CheckedLand.inv`), its `k` references then settled into the writer's
edges (`GlobalCount.settleEdges`). -/
theorem WriterLand.inv {t : Nat} {w : EdgeWriter} {a k : Nat} {s s' : GState}
    (h : WriterLand A t w a k s s') : s'.Inv := by
  obtain ⟨⟨-, -, -, hcnt⟩, s₁, hcl, hV, -, hheld, hL, hD, -, -, -, -, -⟩ := h
  have hi := hcl.inv
  have hh := hcl.held
  obtain ⟨s₂, -, -, hL₂, e⟩ := hcl.envStale
  have hL₁ : s₁.L = s.L := by rw [e]; exact hL₂
  have hperm := eraseN_perm (e := .edgeInc w.dst a) k s.L hcnt
  have hg := (hi.1.perm (by rw [hL₁]; exact hperm)).settleEdges (d := w.dst) (a := a) (k := k)
    (by rw [hh]; simp)
  refine ⟨?_, ?_⟩
  · show GlobalCount s'.V.heap s'.held s'.L s'.D
    rw [hV, hheld, hD, hL, hL₁]
    have e' : (fun c => s₁.held c - if c = a then k else 0) = s.held := by
      funext c; rw [hh]; by_cases hc : c = a <;> simp [hc]
    rw [e'] at hg; exact hg
  · rw [hD, hV]; exact hi.2

section WriterLandFrame

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

theorem WriterLand.staleCheck_mem (h : WriterLand A t w a k g g') : .staleCheck t a ∈ g.pend := by
  obtain ⟨-, _, hcl, -⟩ := h
  exact List.count_pos_iff.mp (by rw [hcl.1]; omega)

/-- What the operations in flight sum to, at a measure the writer's
shortened record keeps and the retired record does not add to, is kept. -/
theorem WriterLand.sum_pend (h : WriterLand A t w a k g g') (F : PendingOp → Nat)
    (hF : F (.writer { w with out := w.out.drop k }) = F (.writer w)) (h0 : F (.staleCheck t a) = 0) :
    (g'.pend.map F).sum = (g.pend.map F).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [hpend, List.map_map]
  have e : (F ∘ fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op) = F := by
    funext op
    by_cases e : op = .writer w
    · subst e; simp [hF]
    · simp [e]
  rw [e, ← List.sum_map_erase h.staleCheck_mem, h0, Nat.add_zero]

theorem WriterLand.pendHeld (h : WriterLand A t w a k g g') (q : Nat) : g'.pendHeld q = g.pendHeld q :=
  h.sum_pend (fun op => op.parked q) rfl rfl

theorem WriterLand.pendAcq (h : WriterLand A t w a k g g') (q : Nat) : g'.pendAcq q = g.pendAcq q :=
  h.sum_pend (fun op => op.acquires q) rfl rfl

theorem WriterLand.markHeld (h : WriterLand A t w a k g g') (q : Nat) : g'.markHeld q = g.markHeld q := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.markHeld; rw [hmarks]

theorem WriterLand.parkedHeld (h : WriterLand A t w a k g g') (q : Nat) :
    g'.parkedHeld q = g.parkedHeld q := by
  unfold GState.parkedHeld; rw [h.markHeld, h.pendHeld]

theorem WriterLand.marked_iff (h : WriterLand A t w a k g g') (x : Nat) : g'.Marked x ↔ g.Marked x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.Marked; rw [hmarks]

theorem WriterLand.reserved_iff (h : WriterLand A t w a k g g') (x : Nat) :
    g'.Reserved x ↔ g.Reserved x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.Reserved; rw [hmarks]

/-- The writers after: the landing writer's `out` dropped by `k`. -/
theorem WriterLand.writers (h : WriterLand A t w a k g g') :
    g'.writers = g.writers.map fun v => if v = w then { w with out := w.out.drop k } else v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  unfold GState.writers
  rw [hpend, PendingOp.writers_map]
  exact congrArg (List.map _) (writers_erase_staleCheck g t a)

theorem WriterLand.mem_writers (h : WriterLand A t w a k g g') {v : EdgeWriter} (hv : v ∈ g'.writers) :
    (v ∈ g.writers ∧ v ≠ w) ∨ (v = { w with out := w.out.drop k } ∧ w ∈ g.writers) := by
  rw [h.writers] at hv
  obtain ⟨v₀, hv₀, e⟩ := List.mem_map.mp hv
  by_cases e₀ : v₀ = w
  · subst e₀; simp only [↓reduceIte] at e; exact .inr ⟨e.symm, hv₀⟩
  · simp only [e₀, ↓reduceIte] at e; subst e
    exact .inl ⟨hv₀, e₀⟩

/-- The references the call's writers park are kept. -/
theorem WriterLand.callPark (h : WriterLand A t w a k g g') (cw : Nat → Prop) [DecidablePred cw]
    (q : Nat) : g'.callPark cw q = g.callPark cw q := by
  unfold GState.callPark
  rw [h.writers, List.filter_map, List.map_map]
  have hp : ((fun v : EdgeWriter => decide (cw v.dst)) ∘
      fun v => if v = w then { w with out := w.out.drop k } else v) = fun v => decide (cw v.dst) := by
    funext v; by_cases e : v = w
    · subst e; simp
    · simp [e]
  have hF : ((fun v : EdgeWriter => v.parked q) ∘
      fun v => if v = w then { w with out := w.out.drop k } else v) = fun v => v.parked q := by
    funext v; by_cases e : v = w
    · subst e; simp [EdgeWriter.parked]
    · simp [e]
  rw [hp, hF]

theorem WriterLand.count_L (h : WriterLand A t w a k g g') {x : InFlight} (hx : x ≠ .edgeInc w.dst a) :
    g'.L.count x = g.L.count x := by
  obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := h.facts
  rw [hL, count_eraseN]; simp [Ne.symm hx]

theorem WriterLand.stale (h : WriterLand A t w a k g g') (y x : Nat) :
    g'.L.count (.stale y x) = g.L.count (.stale y x) := h.count_L (by simp)

theorem WriterLand.mem_L (h : WriterLand A t w a k g g') {x : InFlight} (hx : x ∈ g'.L) : x ∈ g.L := by
  obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := h.facts
  have hp := List.count_pos_iff.mpr hx
  rw [hL, count_eraseN] at hp
  exact List.count_pos_iff.mp (by omega)

theorem WriterLand.none_iff (h : WriterLand A t w a k g g') (y : Nat) :
    g'.V.heap y = none ↔ g.V.heap y = none := (WriterLand.frame h).2.2.2 y

/-- An object after the landing, as before it: its body kept, persistent and
shared as it was, its count at most what it was. -/
theorem WriterLand.heap_back (h : WriterLand A t w a k g g') {y : Nat} {o' : Obj}
    (hy : g'.V.heap y = some o') :
    ∃ o, g.V.heap y = some o ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ o'.1.rc ≤ o.1.rc := by
  obtain ⟨hoth, hself, -⟩ := h.facts
  by_cases e : y = a
  · subst e
    cases ho : g.V.heap y with
    | none => rw [(h.none_iff y).mpr ho] at hy; cases hy
    | some o =>
      obtain ⟨h1, h2, h3, h4⟩ := hself o ho
      rw [h1] at hy; cases hy
      exact ⟨o, rfl, rfl, by simp only; omega, by simp only [h3, h4], by simp only; omega⟩
  · rw [hoth y e] at hy
    exact ⟨o', hy, rfl, Iff.rfl, rfl, Int.le_refl _⟩

theorem WriterLand.heap_fwd (h : WriterLand A t w a k g g') {y : Nat} {o : Obj}
    (hy : g.V.heap y = some o) :
    ∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ o'.1.rc ≤ o.1.rc := by
  cases e : g'.V.heap y with
  | none => rw [(h.none_iff y).mp e] at hy; cases hy
  | some o' =>
    obtain ⟨o₀, h₀, h'⟩ := h.heap_back e
    rw [hy] at h₀; cases h₀
    exact ⟨o', rfl, h'⟩

end WriterLandFrame

/-- **Owning reach, framed**: bodies kept, `stale` entries kept, roots kept. -/
theorem OwnedReach.frame {H H' : LeanHeap} {L L' : List InFlight} {P roots roots' : Nat → Prop}
    (hb : ∀ y o, H y = some o → ∃ o', H' y = some o' ∧ o'.2 = o.2)
    (hL : ∀ y x, L'.count (.stale y x) = L.count (.stale y x))
    (hr : ∀ r, roots r → roots' r) {x : Nat} (h : OwnedReach H L P roots x) :
    OwnedReach H' L' P roots' x := by
  induction h with
  | root h => exact .root (hr _ h)
  | edge _ ho hlt hP ih =>
    obtain ⟨o', ho', e⟩ := hb _ _ ho
    exact .edge ih ho' (by rw [hL, e]; exact hlt) hP

section WriterLandReach

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {hf : Nat → Nat} {s s' : RunState}

theorem WriterLand.hb_back (h : WriterLand A t w a k s.g s'.g) :
    ∀ y o', s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o.2 = o'.2 :=
  fun _ _ hy => let ⟨o, ho, e, _⟩ := h.heap_back hy; ⟨o, ho, e.symm⟩

theorem WriterLand.hb_fwd (h : WriterLand A t w a k s.g s'.g) :
    ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 :=
  fun _ _ hy => let ⟨o', ho', e, _⟩ := h.heap_fwd hy; ⟨o', ho', e⟩

theorem WriterLand.persistent_back (h : WriterLand A t w a k s.g s'.g) {r : Nat}
    (hr : ∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) : ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 :=
  let ⟨_, ho', h0⟩ := hr
  let ⟨o, ho, _, e, _⟩ := h.heap_back ho'
  ⟨o, ho, e.mp h0⟩

theorem WriterLand.visible_back (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine) {x : Nat}
    (hx : Visible hf s' x) : Visible hf s x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
  · exact .inl (by rw [hm] at hr; exact hr)
  · obtain ⟨o, ho, -, h0, hu', -⟩ := h.heap_back ho'
    refine .inr ⟨⟨o, ho, by rw [← hu']; exact hu, ?_⟩, by rw [hD] at hrD; exact hrD⟩
    rcases hz with hz | hz
    · exact .inl (h0.mp hz)
    · exact .inr fun hmk => hz ((h.marked_iff r).mpr hmk)

theorem WriterLand.callAccessible_back (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine)
    {x : Nat} (hx : CallAccessible hf s' x) : CallAccessible hf s x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · exact .inl (by rw [hm] at hr; exact hr)
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterLand.otherAccessible_back (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine)
    {x : Nat} (hx : OtherAccessible hf s' x) : OtherAccessible hf s x := by
  obtain ⟨-, -, hheld, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.parkedHeld, h.count_L (by simp), hheld] at hr; exact hr
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterLand.accessibleS_back (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine)
    {W : List Nat} {x : Nat} (hx : AccessibleS hf W s' x) : AccessibleS hf W s x := by
  obtain ⟨-, -, hheld, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.callPark, hheld] at hr; exact hr
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterLand.delAccess_back (h : WriterLand A t w a k s.g s'.g) {x : Nat}
    (hx : DelAccess s' x) : DelAccess s x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  exact OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm)
    (fun r hr => by rw [hD] at hr; exact hr) hx

theorem WriterLand.mem_pend_back (h : WriterLand A t w a k s.g s'.g) {op' : PendingOp}
    (hop : op' ∈ s'.g.pend) :
    ∃ op ∈ s.g.pend, op ≠ .staleCheck t a ∧ (op' = op ∨ op = .writer w ∧ op' = .writer { w with out := w.out.drop k }) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [hpend] at hop
  obtain ⟨op, hop, e⟩ := List.mem_map.mp hop
  have hne : op ≠ .staleCheck t a := fun e' => by
    subst e'
    have := (List.count_erase_self (a := PendingOp.staleCheck t a) (l := s.g.pend))
    have h1 := List.count_pos_iff.mpr hop
    obtain ⟨-, _, hcl, -⟩ := h
    rw [hcl.1] at this; omega
  refine ⟨op, List.mem_of_mem_erase hop, hne, ?_⟩
  by_cases e₀ : op = .writer w
  · simp only [e₀, ↓reduceIte] at e; exact .inr ⟨e₀, e.symm⟩
  · simp only [e₀, ↓reduceIte] at e; exact .inl e.symm

theorem WriterLand.pendReach_back (h : WriterLand A t w a k s.g s'.g) {x : Nat}
    (hx : s'.g.PendReach x) : s.g.PendReach x := by
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | hr | ⟨op', hop', hr⟩
  · exact .inl (by rw [h.pendHeld] at hr; exact hr)
  · exact .inr (.inl (by rw [h.pendAcq] at hr; exact hr))
  · obtain ⟨op, hop, -, e | ⟨rfl, rfl⟩⟩ := h.mem_pend_back hop'
    · subst e; exact .inr (.inr ⟨op', hop, hr⟩)
    · exact .inr (.inr ⟨_, hop, hr⟩)

theorem WriterLand.opReach_back (h : WriterLand A t w a k s.g s'.g) {op op' : PendingOp}
    (hr : ∀ r, op'.Root r → op.Root r) {x : Nat} (hx : s'.g.OpReach op' x) : s.g.OpReach op x :=
  OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) hr hx

theorem WriterLand.getWin (h : WriterLand A t w a k s.g s'.g) (y : Nat) :
    s'.g.getWin y = s.g.getWin y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [GState.getWin_map (g := { s.g with pend := s.g.pend.erase (.staleCheck t a) }) hpend (fun op => ?_)]
  · exact GState.getWin_erase (g := s.g) rfl rfl
  · by_cases e : op = .writer w
    · subst e; simp [PendingOp.getWord?]
    · simp [e]

theorem WriterLand.stableReach_fwd (h : WriterLand A t w a k s.g s'.g) {x : Nat}
    (hx : StableReach hf s.g x) : StableReach hf s'.g x := by
  refine OwnedReach.frame (fun y o hy => ?_) (fun y z => h.stale y z) (fun r hr => hr) hx
  unfold LeanHeap.stable GState.logHeap at hy ⊢
  rw [h.getWin y]
  cases hw : s.g.getWin y with
  | none =>
    simp only [hw] at hy ⊢
    cases e : s.g.V.heap y with
    | none => rw [e] at hy; cases hy
    | some o₀ =>
      rw [e] at hy; cases hy
      obtain ⟨o', ho', hb, -⟩ := h.heap_fwd e
      rw [ho']; exact ⟨_, rfl, by simp [hb]⟩
  | some v =>
    simp only [hw] at hy ⊢
    cases e : s.g.V.heap y with
    | none => rw [e] at hy; cases hy
    | some o₀ =>
      rw [e] at hy; cases hy
      obtain ⟨o', ho', hb, -⟩ := h.heap_fwd e
      rw [ho']; exact ⟨_, rfl, by simp [hb]⟩

end WriterLandReach

section WriterLandInv

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

theorem WriterLand.callReserved_iff (h : WriterLand A t w a k g g') (x : Nat) :
    g'.CallReserved x ↔ g.CallReserved x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  exact GState.callReserved_congr (by rw [hmarks]) x

theorem WriterLand.neg_back (h : WriterLand A t w a k g g') {y : Nat} {o o' : Obj}
    (ho : g.V.heap y = some o) (ho' : g'.V.heap y = some o') (hn : o'.1.rc < 0) : o.1.rc < 0 := by
  obtain ⟨hoth, hself, -⟩ := h.facts
  by_cases e : y = a
  · subst e; exact (hself o ho).2.1
  · rw [hoth y e, ho] at ho'; cases ho'; exact hn

/-- An object off the landing's target is unchanged. -/
theorem WriterLand.heap_eq_of_ne (h : WriterLand A t w a k g g') {y : Nat} (hy : y ≠ a) :
    g'.V.heap y = g.V.heap y := (h.facts).1 y hy

theorem WriterLand.slotWord (h : WriterLand A t w a k g g') (r i : Nat) :
    g'.slotWord r i = g.slotWord r i := by
  unfold GState.slotWord
  cases e : g.V.heap r with
  | none => rw [(h.none_iff r).mpr e]
  | some o =>
    obtain ⟨o', ho', hb, -⟩ := h.heap_fwd e
    rw [ho', Option.map_some, Option.map_some, hb]

theorem WriterLand.edgeInc_le (h : WriterLand A t w a k g g') (y x : Nat) :
    g'.L.count (.edgeInc y x) ≤ g.L.count (.edgeInc y x) := by
  obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := h.facts
  rw [hL, count_eraseN]; omega

theorem WriterLand.ownsEdge (h : WriterLand A t w a k g g') {y x : Nat} (he : g.OwnsEdge y x) :
    g'.OwnsEdge y x := by
  obtain ⟨o, ho, hlt⟩ := he
  obtain ⟨o', ho', hb, -⟩ := h.heap_fwd ho
  exact ⟨o', ho', by rw [h.stale, hb]; have := h.edgeInc_le y x; omega⟩

theorem WriterLand.persistent_fwd (h : WriterLand A t w a k g g') :
    ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
  fun _ _ ho h0 => let ⟨o', ho', _, e, _⟩ := h.heap_fwd ho; ⟨o', ho', e.mpr h0⟩

theorem WriterLand.notD (h : WriterLand A t w a k g g') : ∀ y, y ∉ g.D → y ∉ g'.D := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  exact fun y hy => by rw [hD]; exact hy

theorem WriterLand.noClosureLender (h : WriterLand A t w a k g g') {y : Nat}
    (hy : g.NoClosureLender y) : g'.NoClosureLender y := fun o' size v cl ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v cl ho (by rw [← e]; exact hb)

theorem WriterLand.noRefLender (h : WriterLand A t w a k g g') {y : Nat}
    (hy : g.NoRefLender y) : g'.NoRefLender y := fun o' size v ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v ho (by rw [← e]; exact hb)

theorem WriterLand.winCount_le (h : WriterLand A t w a k g g') (x : Nat) :
    g'.winCount x ≤ g.winCount x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  unfold GState.winCount
  rw [hpend, List.countP_map]
  have e : ((fun op : PendingOp => (op.getWord? x).isSome) ∘
      fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op) =
      fun op => (op.getWord? x).isSome := by
    funext op; by_cases e : op = .writer w
    · subst e; simp [PendingOp.getWord?]
    · simp [e]
  rw [e]
  exact (List.erase_sublist).countP_le

theorem WriterLand.releasers (h : WriterLand A t w a k g g') : g'.releasers = g.releasers := by
  obtain ⟨-, -, -, -, hmarks, hdels, -, -, -, hpend⟩ := h.facts
  unfold GState.releasers
  rw [hpend, hmarks, hdels, List.filterMap_map]
  have e : (PendingOp.releaser? ∘
      fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op) =
      PendingOp.releaser? := by
    funext op; by_cases e : op = .writer w
    · subst e; simp [PendingOp.releaser?]
    · simp [e]
  rw [e, List.filterMap_erase_of_none rfl]

theorem WriterLand.pendRel (h : WriterLand A t w a k g g') (b : Nat) : g'.pendRel b = g.pendRel b := by
  obtain ⟨-, -, -, -, hmarks, hdels, -⟩ := h.facts
  unfold GState.pendRel
  rw [h.sum_pend (fun op => op.releases b) rfl rfl, hmarks, hdels]

/-- The lenders' and operations' well-formedness, kept. -/
theorem WriterLand.opOK (h : WriterLand A t w a k g g') {op : PendingOp} (hok : op.OK g) : op.OK g' := by
  cases op with
  | acquire t' n l =>
    obtain ⟨hnb, hok, hncl, hnr⟩ := hok
    exact ⟨hnb, hok.mono h.notD (fun _ _ => h.ownsEdge) h.persistent_fwd,
      fun y hy => h.noClosureLender (hncl y hy), fun y hy => h.noRefLender (hnr y hy)⟩
  | writer v =>
    intro y hy
    obtain ⟨hyD, hd, cap, ys, hys⟩ := hok y hy
    obtain ⟨o', ho', hb, -⟩ := h.heap_fwd hys
    exact ⟨h.notD y hyD, o'.1, cap, ys, by rw [ho']; exact congrArg some (Prod.ext rfl hb)⟩
  | refGet x v b l =>
    obtain ⟨hw0, hxD, ⟨hd, size, hx, hxs⟩, hc, hws, hok, hncl, hxn, hph, hnr⟩ := hok
    obtain ⟨o', ho', hb, -, hu, -⟩ := h.heap_fwd hx
    refine ⟨hw0, h.notD x hxD, ⟨o'.1, size, by rw [ho']; exact congrArg some (Prod.ext rfl hb),
      by rw [hu]; exact hxs⟩, Nat.le_trans (h.winCount_le x) hc, fun hs => ?_,
      hok.mono h.notD (fun _ _ => h.ownsEdge) h.persistent_fwd,
      fun y hy => h.noClosureLender (hncl y hy), hxn, hph, fun y hy => h.noRefLender (hnr y hy)⟩
    obtain ⟨ow, how, hwu⟩ := hws hs
    obtain ⟨ow', how', -, -, hu', -⟩ := h.heap_fwd how
    exact ⟨ow', how', by rw [hu']; exact hwu⟩
  | release t' b => exact hok
  | staleCheck t' b => exact hok

theorem WriterLand.mem_pend_back' (h : WriterLand A t w a k g g') {op' : PendingOp}
    (hop : op' ∈ g'.pend) :
    ∃ op ∈ g.pend, (op' = op ∨ op = .writer w ∧ op' = .writer { w with out := w.out.drop k }) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [hpend] at hop
  obtain ⟨op, hop, e⟩ := List.mem_map.mp hop
  refine ⟨op, List.mem_of_mem_erase hop, ?_⟩
  by_cases e₀ : op = .writer w
  · simp only [e₀, ↓reduceIte] at e; exact .inr ⟨e₀, e.symm⟩
  · simp only [e₀, ↓reduceIte] at e; exact .inl e.symm

theorem WriterLand.pendingWF (h : WriterLand A t w a k g g') (hw : g.PendingWF) : g'.PendingWF := by
  obtain ⟨-, -, -, -, hmarks, hdels, -⟩ := h.facts
  refine ⟨fun b => by rw [h.count_L (by simp), hw.ledger, h.pendAcq], fun op' hop' => ?_,
    by rw [h.releasers]; exact hw.relNodup, by rw [hdels]; exact hw.delLt,
    by rw [hmarks]; exact hw.markRel⟩
  obtain ⟨op, hop, e | ⟨rfl, rfl⟩⟩ := h.mem_pend_back' hop'
  · subst e; exact h.opOK (hw.lender op' hop)
  · exact h.opOK (op := .writer w) (hw.lender _ hop)

theorem WriterLand.ledgerWF (h : WriterLand A t w a k g g') (hw : g.LedgerWF) : g'.LedgerWF where
  bound b o' ho' hU := by
    obtain ⟨o, ho, -, h0, -, hle⟩ := h.heap_back ho'
    have hU' : Undercounts g.L b := by
      rcases hU with hU | ⟨d, hd, hU⟩
      · exact .inl (h.mem_L hU)
      · exact .inr ⟨d, hd, h.mem_L hU⟩
    rw [h.pendRel]
    rcases hw.bound b o ho hU' with h1 | h1
    · exact .inl (h0.mpr h1)
    · exact .inr (by omega)
  resetNonzero b d hm := hw.resetNonzero b d (h.mem_L hm)

theorem WriterLand.sharedClosed (h : WriterLand A t w a k g g') (hs : g.SharedClosed) :
    g'.SharedClosed := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  intro y oy' x hy hu hyD hym hlt
  obtain ⟨oy, hy₀, hb, -, hu', -⟩ := h.heap_back hy
  obtain ⟨ox, hx, hxu⟩ := hs y oy x hy₀ (by rw [← hu']; exact hu) (by rw [hD] at hyD; exact hyD)
    (fun hm => hym ((h.marked_iff y).mpr hm)) (by rw [← h.stale, ← hb]; exact hlt)
  obtain ⟨ox', hx', -, -, hxu', -⟩ := h.heap_fwd hx
  exact ⟨ox', hx', by rw [hxu']; exact hxu⟩

end WriterLandInv

section WriterLandEdges

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

/-- A writer's well-formedness carries over the landing, its outstanding
slots any sublist of what they were. -/
theorem WriterLand.writerWF (h : WriterLand A t w a k g g') {v : EdgeWriter} (hv : v.WF g)
    {out' : List Nat} (hout : ∀ i ∈ out', i ∈ v.out) (hnd : out'.Nodup) :
    ({ v with out := out' } : EdgeWriter).WF g' := by
  obtain ⟨-, hself, hheld, -⟩ := h.facts
  refine
    { body := ?_
      notD := h.notD _ hv.notD
      notReserved := fun hr => hv.notReserved ((h.reserved_iff _).mp hr)
      noStale := fun z => by rw [h.stale]; exact hv.noStale z
      outNodup := hnd
      out := fun i hi => by rw [h.slotWord]; exact hv.out i (hout i hi)
      held := by rw [hheld]; exact hv.held
      rc := fun o' ho' => ?_
      noNeg := fun x hx => hv.noNeg x (h.mem_L hx)
      srcClean := fun y hop => ?_
      fill := fun v' hop i hi => by rw [h.slotWord]; exact hv.fill v' hop i hi
      lend := fun i hi => ?_ }
  · obtain ⟨hd, cap, xs, hb, h1, h2, h3⟩ := hv.body
    obtain ⟨o', ho', hb', -⟩ := h.heap_fwd hb
    exact ⟨o'.1, cap, xs, by rw [ho']; exact congrArg some (Prod.ext rfl hb'), h1, h2, h3⟩
  · obtain ⟨hd, cap, xs, hb, -⟩ := hv.body
    by_cases e : v.dst = a
    · exfalso
      have h1 := hv.rc _ hb
      rw [e] at hb
      have h2 := (hself _ hb).2.1
      simp only at h1 h2; omega
    · rw [h.heap_eq_of_ne e] at ho'; exact hv.rc o' ho'
  · obtain ⟨hs, hz⟩ := hv.srcClean y hop
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨o', ho', -⟩ := h.heap_fwd ho
    exact ⟨by rw [ho']; rfl, fun z => by rw [h.stale]; exact hz z⟩
  · obtain ⟨y, hy, he⟩ := hv.lend i (hout i hi)
    exact ⟨y, hy, by rw [h.slotWord]; exact h.ownsEdge he⟩

theorem WriterLand.mem_writer (h : WriterLand A t w a k g g') : w ∈ g.writers :=
  List.mem_filterMap.mpr ⟨.writer w, h.1.1, rfl⟩

theorem count_flatMap_mapWriter {E : EdgeWriter → List InFlight} {w w' : EdgeWriter} {x : InFlight}
    {c : Nat} (hw : (E w).count x = c + (E w').count x) :
    ∀ l : List EdgeWriter, l.count w ≤ 1 →
      ((l.map fun v => if v = w then w' else v).flatMap E).count x + l.count w * c =
        (l.flatMap E).count x
  | [], _ => by simp
  | v :: l, h1 => by
    by_cases e : v = w
    · subst e
      have h0 : l.count v = 0 := by rw [List.count_cons_self] at h1; omega
      have ih := count_flatMap_mapWriter hw l (by omega)
      rw [h0, Nat.zero_mul, Nat.add_zero] at ih
      simp only [List.map_cons, ↓reduceIte, List.flatMap_cons, List.count_append, List.count_cons_self, h0]
      omega
    · have h1' : l.count w ≤ 1 := by rw [List.count_cons_of_ne e] at h1; exact h1
      have ih := count_flatMap_mapWriter hw l h1'
      simp only [List.map_cons, e, ↓reduceIte, List.flatMap_cons, List.count_append,
        List.count_cons_of_ne e]
      omega

/-- The writers' outstanding slots after the landing, as entries: those
before less the landing writer's `k` selected ones, each `w.dst`'s to `a`. -/
theorem WriterLand.writerEntries (h : WriterLand A t w a k g g') (hnd : (g.writers.map (·.dst)).Nodup)
    (x : InFlight) :
    g'.writerEntries.count x + (if InFlight.edgeInc w.dst a = x then k else 0) =
      g.writerEntries.count x := by
  obtain ⟨-, hsel, hslot, -⟩ := h.1
  have hnd' : g.writers.Nodup := List.Pairwise.of_map (·.dst) (fun _ _ hne e => hne (congrArg _ e)) hnd
  have hw1 : g.writers.count w = 1 := hnd'.count_of_mem h.mem_writer
  let E : EdgeWriter → List InFlight := fun v => v.out.map fun i => .edgeInc v.dst (g.slotWord v.dst i)
  have hE : (fun v : EdgeWriter => v.out.map fun i => InFlight.edgeInc v.dst (g'.slotWord v.dst i)) = E :=
    funext fun v => by simp only [E, h.slotWord]
  have htake : ((w.out.take k).map fun i => InFlight.edgeInc w.dst (g.slotWord w.dst i)).count x =
      if InFlight.edgeInc w.dst a = x then k else 0 := by
    rw [List.map_congr_left (g := fun _ => InFlight.edgeInc w.dst a) (fun i hi => by rw [hslot i hi]),
      List.map_const', List.count_replicate, List.length_take, Nat.min_eq_left hsel.2.1]
    by_cases e : InFlight.edgeInc w.dst a = x <;> simp [e]
  have hw : (E w).count x =
      (if InFlight.edgeInc w.dst a = x then k else 0) + (E { w with out := w.out.drop k }).count x := by
    show (w.out.map _).count x = _ + ((w.out.drop k).map _).count x
    conv => lhs; rw [← List.take_append_drop k w.out]
    rw [List.map_append, List.count_append, htake]
  unfold GState.writerEntries
  rw [hE, h.writers]
  have := count_flatMap_mapWriter hw g.writers (by omega)
  rw [hw1, Nat.one_mul] at this
  exact this

end WriterLandEdges

section WriterLandDiscipline

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {Q P : Nat → Prop} {hf : Nat → Nat} {s s' : RunState}

theorem WriterLand.pendingEdges (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine)
    (hp : PendingEdgesWF hf s) : PendingEdgesWF hf s' where
  ledger r b := by
    have h1 := h.writerEntries hp.dsts (.edgeInc r b)
    have h2 := hp.ledger r b
    obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := h.facts
    rw [hL, count_eraseN]; omega
  dsts := by
    rw [h.writers, List.map_map]
    have e : ((fun v : EdgeWriter => v.dst) ∘ fun v => if v = w then { w with out := w.out.drop k } else v) =
        fun v : EdgeWriter => v.dst := funext fun v => by
      by_cases e : v = w
      · subst e; simp
      · simp [e]
    rw [e]; exact hp.dsts
  wf v hv := by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw⟩
    · exact h.writerWF (hp.wf v hv) (fun i hi => hi) (hp.wf v hv).outNodup
    · exact h.writerWF (hp.wf w hw) (fun i hi => List.mem_of_mem_drop hi)
        ((hp.wf w hw).outNodup.sublist (List.drop_sublist _ _))
  hidden v hv hvis := by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw⟩
    · exact hp.hidden v hv (h.visible_back hm hvis)
    · exact hp.hidden w hw (h.visible_back hm hvis)

/-- **Another thread's writer's partial checked landing keeps the
discipline** (the case `DisciplineS.otherStepT_or` leaves open): the landing
writer none of the call's, the call's references and tokens kept. The
step changes only the target's count (shared before and after, `k`
lower), `k` of the writer's `edgeInc` entries, the writer's `out` and the
retired check: what each reach relation reaches after it, it reached
before (`WriterLand.*_back`), and the call's writers are untouched. -/
theorem DisciplineS.writerLand {W : List Nat} (hd : DisciplineS Q P hf W s)
    (h : WriterLand A t w a k s.g s'.g) (hW : w.dst ∉ W) (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) : DisciplineS Q P hf W s' := by
  obtain ⟨-, -, hheld, hD, hmarks, hdels, hraw, hresv, -, -⟩ := h.facts
  have hwback : ∀ v ∈ s'.g.writers, v.dst ∈ W → v ∈ s.g.writers := fun v hv hvW => by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, -⟩
    · exact hv
    · exact absurd hvW hW
  exact
  { inv := h.inv
    markHeld_le := fun q => by rw [hm, h.markHeld, hheld]; exact hd.markHeld_le q
    committed := fun q => by
      rw [hm, h.markHeld, h.pendHeld, h.count_L (by simp), hheld]; exact hd.committed q
    present := fun b hQ => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present b hQ)
      obtain ⟨o', ho', -⟩ := h.heap_fwd ho
      rw [ho']; rfl
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o' hQ ho' hn => by
      obtain ⟨o, ho, -⟩ := h.heap_back ho'
      exact h.stableReach_fwd (hd.retained b o hQ ho (h.neg_back ho ho' hn))
    owned := fun b o' hQ ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have := hd.owned b o hQ ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    staleSource := fun y x hc => by
      rw [h.stale] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (h.visible_back hm hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv h.inv hD hdels
      (fun b _ o o' ho ho' => by
        obtain ⟨o₀, ho₀, e, -⟩ := h.heap_back ho'
        rw [ho] at ho₀; cases ho₀; exact e)
      (fun b _ x => h.stale b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((h.reserved_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc')) (h.visible_back hm hv),
        fun hc => h2 fun hc' => hc ((h.callReserved_iff x).mpr hc'), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.reservedLive x ((h.reserved_iff x).mp hx))
      obtain ⟨o', ho', -⟩ := h.heap_fwd ho
      rw [ho']; rfl
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have := hd.reservedPrivate x ((h.reserved_iff x).mp hx)
      exact ⟨fun ho => this.1 (h.otherAccessible_back hm ho), fun ho => this.2 (h.delAccess_back ho)⟩
    markedShared := fun x hx => by
      obtain ⟨o, ho, hu⟩ := hd.markedShared x ((h.marked_iff x).mp hx)
      obtain ⟨o', ho', -, -, hu', -⟩ := h.heap_fwd ho
      exact ⟨o', ho', by rw [hu']; exact hu⟩
    pendingEdge := h.pendingEdges hm hd.pendingEdge
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((h.marked_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc'))
          (h.callAccessible_back hm hv),
        fun hc => h2 fun hc' => hc ((h.callReserved_iff x).mpr hc'), by rw [hD]; exact h3,
        fun ho => h4 (h.otherAccessible_back hm ho)⟩
    callParked := fun q => by
      unfold GState.callParked; rw [hmarks, hm]; exact hd.callParked q
    callMark := fun r hr hb => by
      rw [hmarks] at hr
      obtain ⟨h1, h2⟩ := hd.callMark r hr hb
      exact ⟨h1, fun x hx => OwnedReach.frame h.hb_fwd (fun y z => h.stale y z) (fun _ hq => hq)
        (h2 x hx)⟩
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := h.pendingWF hd.pendWF
    pendPublic := fun x hx => by
      have := hd.pendPublic x (h.pendReach_back hx)
      exact ⟨fun hmk => this.1 ((h.marked_iff x).mp hmk), fun hr => this.2 ((h.reserved_iff x).mp hr)⟩
    ledgerWF := h.ledgerWF hd.ledgerWF
    winNotQ := fun x v b l hmem hQ => by
      obtain ⟨op, hop, -, e | ⟨-, e⟩⟩ := h.mem_pend_back hmem
      · rw [e] at hmem; subst e; exact hd.winNotQ x v b l hop hQ
      · cases e
    sharedClosed := h.sharedClosed hd.sharedClosed
    threadLocal := fun x o' hpre ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl (h.callAccessible_back hm hc)
        · exact .inr ⟨v, hwback v hv hvW, hvW, h.opReach_back (fun _ hq => hq) hr⟩
      have := hd.threadLocal x o hpre' ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    writerStale := fun v hv hvW y hy x hc => by
      have := hd.writerStale v (hwback v hv hvW) hvW y (h.opReach_back (fun _ hq => hq) hy) x
        (by rw [← h.stale]; exact hc)
      rw [hD]; exact this }

/-- **Another thread's step keeps `DisciplineS`**, at the index after it
(`GState.keepW`): its legacy image's steps (`DisciplineS.otherStepT_or`),
or another thread's writer's partial checked landing
(`DisciplineS.writerLand`). -/
theorem DisciplineS.otherStepT {Ψ : RetPolicy} {c p : Nat → Nat} {W : List Nat}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf (s'.g.keepW W) s' := by
  rcases hd.otherStepT_or h with hd' | ⟨t', w, a, k, -, hl, hW⟩
  · exact hd'
  · exact (hd.writerLand hl hW h.mine_eq h.mineTok_eq h.hfTok_eq).keepW

end WriterLandDiscipline

end PartialLand

end LeanObjectModel
