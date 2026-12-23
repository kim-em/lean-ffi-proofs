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
or it is a partial checked landing of another thread's writer. -/
theorem DisciplineS.otherStepT {P : Nat → Prop} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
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

end LeanObjectModel
