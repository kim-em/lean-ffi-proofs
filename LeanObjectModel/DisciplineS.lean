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
the other threads: a reference the call's writer parks is no other thread's
to use (parking does not make the object private: another thread may
still reach it through references of its own). So the other threads' reach counts them as the call's:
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
  /-- **The call's get window is one record, the call's** (GETWIN-2): while
  the call's window is open on `y` (`RunState.callWin`), one get window is in
  flight on `y`, and it is the call's: its lender is one the call's loan
  funds (`RunState.CallLoan`: a reference the call or its caller holds, or a
  persistent ref), not another thread's parked reference. The call's thread
  is between `lean_st_ref_get`'s exchanges (src/runtime/io.cpp at the pin
  4b0b4e96, lines 1539-1542), and another thread's get on `y` reads null and
  spins. -/
  callWin : ∀ y, s.callWin = some y → s.g.winCount y = 1 ∧
    ∀ w b l, .refGet y w b l ∈ s.g.pend → s.CallLoan hf y l
  /-- **The call's loans are its window's** (GETWIN-2): a get window lent by
  the call's loan (`Lender.call`) is the call's own window, on the ref
  `RunState.callWin` names, funded by a reference the call or its caller
  holds (`RunState.CallLoan`). -/
  callLoan : ∀ x w b chain, .refGet x w b (.call chain) ∈ s.g.pend →
    s.callWin = some x ∧ s.CallLoan hf x (.call chain)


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

/-- With the call's window closed, no record is lent by the call's loan. -/
theorem DisciplineS.noCallLoan {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) (hw : s.callWin = none) : ∀ op ∈ s.g.pend, op.callLent = false := by
  intro op hop
  cases op with
  | refGet x w b l =>
    cases l with
    | call chain => rw [(hd.callLoan x w b chain hop).1] at hw; cases hw
    | _ => rfl
  | _ => rfl

/-- **At no writer of the call's and the call's window closed, `DisciplineS`
is `DisciplineP`.** -/
theorem DisciplineS.iff_nil {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hw : s.callWin = none) :
    DisciplineS Q P hf [] s ↔ DisciplineP Q P hf s := by
  constructor
  · intro h
    exact {
      noCallLoan := h.noCallLoan hw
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
      writerStale := fun _ _ hw => absurd hw List.not_mem_nil
      callWin := fun y e => by rw [hw] at e; cases e
      callLoan := fun x w b chain hm => by have := h.noCallLoan _ hm; simp [PendingOp.callLent] at this }


/-- **At no writer of the call's, `DisciplineP` with the call's window, if
open, its ref's one record in flight, one the call's loan funds, is
`DisciplineS`** (`DisciplineS.iff_nil` at an open window: no record is
lent by the call's loan, `DisciplineP.noCallLoan`, so `callLoan` holds
vacuously). -/
theorem DisciplineS.of_P {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (h : DisciplineP Q P hf s) (hw : ∀ y, s.callWin = some y → s.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s.g.pend → s.CallLoan hf y l) :
    DisciplineS Q P hf [] s where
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
  writerStale := fun _ _ hw => absurd hw List.not_mem_nil
  callWin := hw
  callLoan := fun x w b chain hm => by have := h.noCallLoan _ hm; simp [PendingOp.callLent] at this

/-- **Each ref has at most one get window in flight** (`PendingOp.OK`'s
`winCount` clause, at each record on it). -/
theorem GState.PendingWF.winCount_le {g : GState} (h : g.PendingWF) (x : Nat) : g.winCount x ≤ 1 := by
  by_cases h0 : g.winCount x = 0
  · omega
  · have hpos : 0 < g.pend.countP fun op => (op.getWord? x).isSome := Nat.pos_of_ne_zero h0
    obtain ⟨op, hop, hs⟩ := List.countP_pos_iff.1 hpos
    cases op with
    | refGet x' w b l =>
      by_cases e : x' = x
      · subst e; exact (h.lender _ hop).2.2.2.1
      · simp [PendingOp.getWord?, e] at hs
    | _ => simp [PendingOp.getWord?] at hs

/-- **Two get windows in flight on a ref with at most one are one**
(`GState.winCount_erase`: the other is left after erasing the one). -/
theorem GState.winRec_unique {g : GState} {x : Nat} (hle : g.winCount x ≤ 1)
    {w b l w' b' l'} (h : PendingOp.refGet x w b l ∈ g.pend) (h' : PendingOp.refGet x w' b' l' ∈ g.pend) :
    PendingOp.refGet x w b l = .refGet x w' b' l' := by
  refine Classical.byContradiction fun hne => ?_
  have he := GState.winCount_erase (g' := { g with pend := g.pend.erase (.refGet x w b l) }) h rfl x
  have hm : PendingOp.refGet x w' b' l' ∈ g.pend.erase (.refGet x w b l) :=
    (List.mem_erase_of_ne fun e => hne e.symm).mpr h'
  have hpos := GState.winCount_pos (g := { g with pend := g.pend.erase (.refGet x w b l) }) hm
  simp only [PendingOp.getWord?, ite_true, Option.isSome_some] at he
  omega

/-- **A state of `DisciplineP` at no writer of the call's is one of
`DisciplineS`, or has the call's window open on a ref with no record in
flight the call's loan funds** (`DisciplineS.iff_nil` at a closed window,
`DisciplineS.of_P` at one record the loan funds; at none, or at one it
does not fund, the only one, `GState.PendingWF.winCount_le`,
`GState.winRec_unique`, no record on the ref is one it funds). -/
theorem DisciplineP.cases_win {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q P hf s) :
    DisciplineS Q P hf [] s ∨ ∃ x, s.callWin = some x ∧
      ∀ w b l, .refGet x w b l ∈ s.g.pend → ¬ s.CallLoan hf x l := by
  cases hcw : s.callWin with
  | none => exact .inl ((DisciplineS.iff_nil hcw).mpr hd)
  | some x =>
    have hle := hd.pendWF.winCount_le x
    by_cases hall : ∀ w b l, .refGet x w b l ∈ s.g.pend → s.CallLoan hf x l
    · by_cases h0 : s.g.winCount x = 0
      · refine .inr ⟨x, rfl, fun w b l hm _ => ?_⟩
        have := GState.winCount_pos hm; omega
      · exact .inl (DisciplineS.of_P hd fun y e => by
          rw [hcw] at e; cases e; exact ⟨by omega, hall⟩)
    · refine .inr ⟨x, rfl, fun w b l hm hl => hall fun w' b' l' hm' => ?_⟩
      cases GState.winRec_unique hle hm hm'
      exact hl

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
      ∀ x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D)
    (hcw : ∀ y, s.callWin = some y → s.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s.g.pend → s.CallLoan hf y l)
    (hcl : ∀ x w b chain, .refGet x w b (.call chain) ∈ s.g.pend →
      s.callWin = some x ∧ s.CallLoan hf x (.call chain)) : DisciplineS Q P hf W s :=
  ⟨hd.inv, hd.markHeld_le, hd.committed, hd.present, hd.notDeleting, hd.retained, hown, hd.staleSource,
    hd.deletions, hd.tokens, hd.reserved, hd.marked, hd.reservedLive, hd.disjoint, hd.reservedPrivate,
    hd.markedShared, hd.pendingEdge, hd.markedHidden, hd.callParked, hd.callMark, hd.callOne, hd.pendWF,
    hd.pendPublic, hd.ledgerWF, hd.winNotQ, hd.sharedClosed, RunState.threadLocalS_iff_X.2 htl, hws,
    hcw, hcl⟩

/-! ### The call's window kept by a step -/

/-- The windows on `y` in flight are counted alike after a step keeping
each record on `y`. -/
theorem GState.winCount_of_counts {g g' : GState} {y : Nat}
    (h : ∀ op : PendingOp, op.getWord? y ≠ none → g'.pend.count op = g.pend.count op) :
    g'.winCount y = g.winCount y := by
  unfold GState.winCount
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  rw [List.perm_iff_count]
  intro op
  by_cases hp : (op.getWord? y).isSome = true
  · rw [List.count_filter (p := fun op : PendingOp => (op.getWord? y).isSome) hp,
      List.count_filter (p := fun op : PendingOp => (op.getWord? y).isSome) hp]
    exact h op (by intro e; rw [e] at hp; cases hp)
  · rw [List.count_eq_zero.mpr, List.count_eq_zero.mpr] <;> simp [List.mem_filter, hp]

/-- A step keeping each record on a ref keeps its windows' count and adds
no record on it (`GState.winCount_of_counts`). -/
theorem GState.winRec_of_counts {g g' : GState} {y : Nat}
    (h : ∀ op : PendingOp, op.getWord? y ≠ none → g'.pend.count op = g.pend.count op) :
    g'.winCount y = g.winCount y ∧
      ∀ w b l, PendingOp.refGet y w b l ∈ g'.pend → PendingOp.refGet y w b l ∈ g.pend :=
  ⟨GState.winCount_of_counts h, fun w b l hm => by
    have e := h (.refGet y w b l) (by simp [PendingOp.getWord?])
    exact List.count_pos_iff.mp (e ▸ List.count_pos_iff.mpr hm)⟩

/-- **A lender the call's loan funds stays so** at no fewer of the call's
references (`RunState.CallLoan`). -/
theorem RunState.CallLoan.mono {hf : Nat → Nat} {s s' : RunState} {x : Nat} {l : Lender}
    (h : s.CallLoan hf x l) (hmono : ∀ q, s.mine q ≤ s'.mine q) : s'.CallLoan hf x l := by
  cases l with
  | call chain =>
    simp only [RunState.CallLoan] at h ⊢
    have := hmono (chain.head?.getD x); omega
  | persistent _ => trivial
  | _ => exact (h : False).elim

/-- `DisciplineS.callWin` after a step keeping the call's window token,
the number of windows on its ref, adding no record on it, and, at an open
window, lowering none of the call's references. -/
theorem DisciplineS.callWin_keep {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (hcw : s'.callWin = s.callWin)
    (hrec : ∀ y, s.callWin = some y → s'.g.winCount y = s.g.winCount y ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → .refGet y w b l ∈ s.g.pend)
    (hmono : ∀ y, s.callWin = some y → ∀ q, s.mine q ≤ s'.mine q) :
    ∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → s'.CallLoan hf y l := fun y e => by
  rw [hcw] at e
  obtain ⟨h1, h2⟩ := hd.callWin y e
  obtain ⟨e1, e2⟩ := hrec y e
  exact ⟨e1.trans h1, fun w b l hm => (h2 w b l (e2 w b l hm)).mono (hmono y e)⟩

/-- `DisciplineS.callWin_keep` at a step keeping each record on the
window's ref (`GState.winRec_of_counts`). -/
theorem DisciplineS.callWin_keepC {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (hcw : s'.callWin = s.callWin)
    (hrec : ∀ y, s.callWin = some y → ∀ op : PendingOp, op.getWord? y ≠ none →
      s'.g.pend.count op = s.g.pend.count op)
    (hmono : ∀ y, s.callWin = some y → ∀ q, s.mine q ≤ s'.mine q) :
    ∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → s'.CallLoan hf y l :=
  hd.callWin_keep hcw (fun y e => GState.winRec_of_counts (hrec y e)) hmono

/-- `DisciplineS.callLoan` after a step keeping the call's window token and
references, and adding no record lent by the call's loan. -/
theorem DisciplineS.callLoan_keep {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (hcw : s'.callWin = s.callWin) (hm : s'.mine = s.mine)
    (hle : ∀ op : PendingOp, op.callLent = true → s'.g.pend.count op = s.g.pend.count op) :
    ∀ x w b chain, .refGet x w b (.call chain) ∈ s'.g.pend →
      s'.callWin = some x ∧ s'.CallLoan hf x (.call chain) := fun x w b chain hm' => by
  have h1 := hle (.refGet x w b (.call chain)) rfl
  have h2 := List.count_pos_iff.mpr hm'
  obtain ⟨e, hl⟩ := hd.callLoan x w b chain (List.count_pos_iff.mp (by omega))
  refine ⟨by rw [hcw]; exact e, ?_⟩
  simp only [RunState.CallLoan, hm] at hl ⊢; exact hl

/-- **The call's window fields kept** (GETWIN-2): by a step keeping the
call's window token and references and every get record's multiplicity. -/
theorem DisciplineS.callFields_keep {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {s s' : RunState} (hd : DisciplineS Q P hf W s) (hcw : s'.callWin = s.callWin)
    (hm : s'.mine = s.mine)
    (hcnt : ∀ x w b l, s'.g.pend.count (.refGet x w b l) = s.g.pend.count (.refGet x w b l)) :
    (∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → s'.CallLoan hf y l) ∧
      ∀ x w b chain, .refGet x w b (.call chain) ∈ s'.g.pend →
        s'.callWin = some x ∧ s'.CallLoan hf x (.call chain) := by
  refine ⟨hd.callWin_keepC hcw (fun y _ op hop => ?_) (fun _ _ q => Nat.le_of_eq (by rw [hm])),
    hd.callLoan_keep hcw hm fun op hl => ?_⟩
  · cases op with
    | refGet x w b l => exact hcnt x w b l
    | _ => exact absurd rfl hop
  · cases op with
    | refGet x w b l => exact hcnt x w b l
    | _ => simp [PendingOp.callLent] at hl

/-- **No call loan after a step adding none** (GETWIN-2): with the
window closed after the step and every record after it one before it or
not lent by the call's loan, `DisciplineS.callLoan` holds vacuously. -/
theorem DisciplineS.callLoan_none {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s s' : RunState}
    (hnw : s.callWin = none)
    (hd : DisciplineS Q P hf W s)
    (hsub : ∀ op ∈ s'.g.pend, op ∈ s.g.pend ∨ op.callLent = false) :
    ∀ x w b chain, .refGet x w b (.call chain) ∈ s'.g.pend →
      s'.callWin = some x ∧ s'.CallLoan hf x (.call chain) := fun _ _ _ _ hm =>
  absurd ((hsub _ hm).elim (hd.noCallLoan hnw _) id) (by simp [PendingOp.callLent])

/-- A call-lent window's lender (`Lender.WinOK` of `Lender.call`): the
ref itself or a chain of owning edges to it. -/
theorem Lender.WinOK.call_cases {g : GState} {x : Nat} {chain : List Nat}
    (h : (Lender.call chain).WinOK g x) : chain = [] ∨ g.ChainTo chain x := by
  rcases h with h | ⟨h, -⟩ | ⟨c', h, hc⟩
  · exact False.elim h
  · cases h
  · cases h; exact hc

/-- A call-lent window's nodes, the chain and then its ref, each next by an
owning edge from the one before (`GState.ChainTo`). -/
theorem GState.chainTo_append_edge {g : GState} {chain : List Nat} {x : Nat}
    (hok : chain = [] ∨ g.ChainTo chain x) :
    ∀ k (hk : k + 1 < (chain ++ [x]).length), g.OwnsEdge (chain ++ [x])[k] (chain ++ [x])[k + 1] := by
  intro k hk
  rcases hok with rfl | ⟨-, -, hch, src, hlast, hsrc⟩
  · simp at hk
  · simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem_append_left (by omega)]
    by_cases hk' : k + 1 < chain.length
    · rw [List.getElem_append_left hk']
      exact hch k _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
    · have e : k + 1 = chain.length := by omega
      rw [List.getElem_append_right (by omega)]
      have hs : chain[k] = src := by
        rw [List.getLast?_eq_getElem?] at hlast
        have e' : chain.length - 1 = k := by omega
        rw [e', List.getElem?_eq_getElem (by omega)] at hlast
        exact Option.some.inj hlast
      simp only [hs, e, Nat.sub_self, List.getElem_singleton]
      exact hsrc

/-- The first of a call-lent window's nodes is the chain's root, or the ref. -/
theorem List.append_singleton_getElem_zero {chain : List Nat} {x : Nat}
    (h0 : 0 < (chain ++ [x]).length) : (chain ++ [x])[0] = chain.head?.getD x := by
  cases chain <;> rfl

/-- **The call's window chain is not what the call's drop can exhaust**
(GETWIN-2), in the discipline, at any state of it: a call-lent window's
nodes, the chain and its ref `x` (`Lender.WinOK` of `Lender.call`), each
off the deletion list, the chain's root funded beside the drop's own
reference (`hfund`, `RunState.CallLoan` less the drop's reference when the
root is `a`), each next node by an owning edge from the one before
(`GState.ChainTo`), every node held at least its pending increments and
the drop's reference when it is `a` (`Discipline.committed`, `ha`), and no
object the drop can exhaust in the ledger or undercounted
(`DisciplineB.noLedger_of_exhausts`, `noUndercount_of_exhausts`, which ask
nothing of the call's loan): `GlobalCount.chain_not_exhausts`. -/
theorem DisciplineS.callChain_not_exhausts {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {s : RunState} (hd : DisciplineS Q P hf W s) {a : Nat}
    (ha : 1 ≤ s.mine a) {x : Nat} {chain : List Nat} (hok : (Lender.call chain).WinOK s.g x)
    (hfund : (if chain.head?.getD x = a then 1 else 0) <
      s.mine (chain.head?.getD x) + hf (chain.head?.getD x)) :
    ∀ y ∈ chain ++ [x], ¬ DropExhausts s.g.V.heap a y := by
  have hok' := hok.call_cases
  have hG := hd.inv.1
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  have hown : ∀ {y z}, s.g.OwnsEdge y z → z ∉ s.g.D := fun ⟨_, ho, hlt⟩ =>
    (hG.owning_live ho (by omega)).2
  have hhead := @List.append_singleton_getElem_zero chain x
  have hD : ∀ y ∈ chain ++ [x], y ∉ s.g.D := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases hok' with rfl | ⟨-, hD, -⟩
      · cases hy
      · exact hD y hy
    · rw [List.mem_singleton.mp hy]
      rcases hok' with rfl | ⟨-, -, -, src, -, hsrc⟩
      · have := hd.committed x
        simp only [List.head?_nil, Option.getD_none] at hfund
        exact (hG.held_live (a := x) (by
          have := Nat.lt_of_le_of_lt (Nat.zero_le _) hfund; omega)).1
      · exact hown hsrc
  have hedge := GState.chainTo_append_edge hok'
  refine hG.chain_not_exhausts hpe (fun y hy c => hd.toB.noLedger_of_exhausts ha hy c)
    (fun y hy => hd.toB.noUndercount_of_exhausts hy) hD hedge (fun h0 => ?_) (fun y _ => ?_)
  · rw [hhead h0]
    have := hd.committed (chain.head?.getD x); omega
  · have := hd.committed y
    split
    · next e => subst e; omega
    · omega

/-- `DisciplineS.callLoan` after a step keeping the call's window token,
adding no record lent by the call's loan, and lowering none of the call's
references. -/
theorem DisciplineS.callLoan_mono {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (hcw : s'.callWin = s.callWin) (hmono : ∀ q, s.mine q ≤ s'.mine q)
    (hsub : ∀ op ∈ s'.g.pend, op.callLent = true → op ∈ s.g.pend) :
    ∀ x w b chain, .refGet x w b (.call chain) ∈ s'.g.pend →
      s'.callWin = some x ∧ s'.CallLoan hf x (.call chain) := fun x w b chain hm => by
  obtain ⟨e, hl⟩ := hd.callLoan x w b chain (hsub _ hm rfl)
  refine ⟨by rw [hcw]; exact e, ?_⟩
  simp only [RunState.CallLoan] at hl ⊢
  have := hmono (chain.head?.getD x); omega

/-- Replacing a writer's record keeps every other record's multiplicity. -/
theorem PendingOp.count_mapWriter {w w' : EdgeWriter} {l : List PendingOp} {op : PendingOp}
    (hw : ∀ v, op ≠ .writer v) : (mapWriter w w' l).count op = l.count op := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [mapWriter, List.map_cons, List.count_cons] at ih ⊢
    rw [ih]
    by_cases e : o = .writer w
    · subst e
      have h1 : (PendingOp.writer w' == op) = false := beq_eq_false_iff_ne.mpr fun h => hw _ h.symm
      have h2 : (PendingOp.writer w == op) = false := beq_eq_false_iff_ne.mpr fun h => hw _ h.symm
      simp [h1]
      exact fun e => hw _ e.symm
    · simp only [e, ite_false]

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
  · exact .inr (.inr ⟨_, hop, rfl, h⟩)


/-! ### What another operation in flight reaches the other threads reach,
the call's writers' parks the call's -/

/-- **What one operation in flight reaches is reached from its parked
references, its acquisitions or a persistent object**: `PendReach.of_roots`
for one operation, its lender's chain from a reference it parks. -/
theorem GState.OpReach.of_roots {g : GState} {op : PendingOp} {Rt : Nat → Prop} (hw : g.PendingWF)
    (hop : op ∈ g.pend) (hnc : op.callLent = false)
    (h1 : ∀ r, 0 < op.parked r → Rt r) (h2 : ∀ r, 0 < op.acquires r → Rt r)
    (h3 : ∀ r o, g.V.heap r = some o → o.1.rc = 0 → r ∉ g.D → Rt r) {x : Nat}
    (hx : g.OpReach op x) : OwnedReach g.V.heap g.L (fun _ => True) Rt x := by
  refine hx.trans_roots fun r hr => ?_
  rcases hr with hr | hr | hn
  · exact .root (h1 r hr)
  · exact .root (h2 r hr)
  · rcases (hw.lender _ hop).lender_or with ⟨a, l, hok, hnl, hpk⟩ | ⟨w, rfl⟩ | ⟨x₀, w₀, b₀, rfl⟩ |
      ⟨t₀, a₀, rfl⟩ | ⟨x₁, w₁, b₁, ch₁, rfl, -⟩
    rotate_left
    · exact .root (h1 r (by have := EdgeWriter.parked_node (w := w) hn; simp only [PendingOp.parked]; omega))
    · simp [PendingOp.nodes, Lender.nodes] at hn
    · simp [PendingOp.nodes] at hn
    · simp [PendingOp.callLent] at hnc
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
    | call chain => exact hok.elim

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
    (hop : op ∈ s.g.pend) (hW : ∀ w, op = .writer w → w.dst ∉ W) (hnc : op.callLent = false) {x : Nat}
    (hx : s.g.OpReach op x) : AccessibleX hf (s.g.callPark (· ∈ W)) s x :=
  GState.OpReach.of_roots hw hop hnc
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
  fun _ op hop hne _ hx => GState.OpReach.accessibleX hd.pendWF hd.committed hop
    (fun w e hW => hne (e ▸ hkeep w hW))
    (by cases e : op.callLent
        · rfl
        · exact absurd (_h.noCallLoan op e) hne) hx


/-- **Another thread's legacy step keeps `DisciplineB`**, from a state of
`DisciplineS` with the call's writers kept (`OtherStepP.disciplineX` at the
call's writers' parks and roots, as in `DisciplineS.otherStepP`): no record
the call's loan lends acts (`OtherStepP.noCallLoan`). -/
theorem DisciplineS.otherStepB {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (hd : DisciplineS Q Pw hf W s) (h : OtherStepP A Ψ Q Pw hf c p s s')
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) :
    DisciplineB Q Pw hf s' := by
  have hX : ∀ q, s.g.callPark (· ∈ W) q ≤ s.g.pendHeld q := s.g.callPark_le_pendHeld W
  have hcX := h.hcX_callPark hkeep
  have hopX := h.hopX_callPark hd.toB hkeep
  have hρ : ∀ r, (∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) → s.g.PendRoot r :=
    fun r ⟨_, hw, _, hr⟩ => GState.writerRoot_pendRoot hw hr
  have hρ' : ∀ r, (∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) → s'.g.PendRoot r :=
    fun r hr => by
      obtain ⟨w, hw, -, hr⟩ := (GState.writerRoot_of_counts hkeep r).2 hr
      exact GState.writerRoot_pendRoot hw hr
  exact (h.disciplineX hd.toB hd.ownedX hd.threadLocalX hX hcX hopX hρ hρ').2.1


/-- **Another thread's step keeping the call's writers keeps `DisciplineS`**,
at its window token kept, the number of windows on the window's ref kept
and no record added on it (`DisciplineS.callWin_keep`)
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
theorem DisciplineS.otherStepPW {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    (hcw : s'.callWin = s.callWin)
    (hrec : ∀ y, s.callWin = some y → s'.g.winCount y = s.g.winCount y ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → .refGet y w b l ∈ s.g.pend) :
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
  refine ⟨hrely, DisciplineS.ofB hdB' (by rw [hXe]; exact hown') (by rw [hXe, hρe]; exact htl') ?_
    (hd.callWin_keep hcw hrec fun _ _ q => Nat.le_of_eq (by rw [h.mine_eq]))
    (hd.callLoan_keep hcw h.mine_eq h.noCallLoan), hrc⟩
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

/-- **Another thread's step keeping the call's writers, its window token
and each record on the window's ref keeps `DisciplineS`**
(`DisciplineS.otherStepPW`, `GState.winRec_of_counts`). -/
theorem DisciplineS.otherStepP {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    (hcw : s'.callWin = s.callWin)
    (hrec : ∀ y, s.callWin = some y → ∀ op : PendingOp, op.getWord? y ≠ none →
      s'.g.pend.count op = s.g.pend.count op) :
    Rely (fun a => Q a ∧ ¬ Pw a) hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc :=
  hd.otherStepPW h hkeep hcw fun y e => GState.winRec_of_counts (hrec y e)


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
    hd.callWin hd.callLoan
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
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', a, he⟩ | ⟨t', w, a, k, hk, hl⟩
  · exact .inl (hd.otherStepP hP hkeep h.callWin h.callWinRec).2.1.keepW
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    -- the get records are those after the landing, whose record alone is erased
    have hg : ∀ y (op : PendingOp), op.getWord? y ≠ none →
        s'.g.pend.count op = s₂.g.pend.count op := fun y op hop => by
      rw [he, List.count_erase]
      have : (PendingOp.staleCheck t' a == op) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; exact hop rfl
      simp [this]
    have hd₂ := (hd.otherStepP hP₁ (fun w hw => by rw [← hc w]; exact hkeep w hw)
      (hcw₂.trans h.callWin) fun y hy op hop => by
        rw [← hg y op hop]; exact h.callWinRec y hy op hop).2.1
    exact .inl (hd₂.otherStepP hP₂ (fun w _ => hc w) hcw₂.symm fun y _ op hop => hg y op hop).2.1.keepW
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

/-- **A writer's checked landing keeps the discipline**, whole or partial,
another thread's writer's (the case `DisciplineS.otherStepT_or` leaves
open) or the call's (`OwnStepS.writerLand`): the call's references and
tokens kept. The
step changes only the target's count (shared before and after, `k`
lower), `k` of the writer's `edgeInc` entries, the writer's `out` and the
retired check: what each reach relation reaches after it, it reached
before (`WriterLand.*_back`), and a writer's destination and roots do not
depend on its outstanding slots. -/
theorem DisciplineS.writerLand {W : List Nat} (hd : DisciplineS Q P hf W s)
    (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' := by
  obtain ⟨-, -, hheld, hD, hmarks, hdels, hraw, hresv, -, -⟩ := h.facts
  -- a writer after the landing is one before it, the landing writer's `out`
  -- shortened: its destination and its roots (parked, acquired, borrowed) kept
  have hwback : ∀ v ∈ s'.g.writers, ∃ v₀ ∈ s.g.writers, v₀.dst = v.dst ∧
      ∀ r, (PendingOp.writer v).Root r → (PendingOp.writer v₀).Root r := fun v hv => by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw⟩
    · exact ⟨v, hv, rfl, fun _ hq => hq⟩
    · exact ⟨w, hw, rfl, fun _ hq => hq⟩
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
        · obtain ⟨v₀, hv₀, hd₀, hR⟩ := hwback v hv
          exact .inr ⟨v₀, hv₀, by rw [hd₀]; exact hvW, h.opReach_back hR hr⟩
      have := hd.threadLocal x o hpre' ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    callWin := (hd.callFields_keep hcw hm fun x w b l => by
      rw [h.facts.2.2.2.2.2.2.2.2.2, PendingOp.count_mapWriter (fun v e => by cases e),
        List.count_erase]
      simp).1
    callLoan := (hd.callFields_keep hcw hm fun x w b l => by
      rw [h.facts.2.2.2.2.2.2.2.2.2, PendingOp.count_mapWriter (fun v e => by cases e),
        List.count_erase]
      simp).2
    writerStale := fun v hv hvW y hy x hc => by
      obtain ⟨v₀, hv₀, hd₀, hR⟩ := hwback v hv
      have := hd.writerStale v₀ hv₀ (by rw [hd₀]; exact hvW) y (h.opReach_back hR hy) x
        (by rw [← h.stale]; exact hc)
      rw [hD]; exact this }

/-- **Another thread's step keeps `DisciplineS`**, at the index after it
(`GState.keepW`): its legacy image's steps (`DisciplineS.otherStepT_or`),
or another thread's writer's partial checked landing
(`DisciplineS.writerLand`). -/
theorem DisciplineS.otherStepT {Ψ : RetPolicy} {c p : Nat → Nat} {W : List Nat}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf (s'.g.keepW W) s' := by
  rcases hd.otherStepT_or h with hd' | ⟨t', w, a, k, -, hl, -⟩
  · exact hd'
  · exact (hd.writerLand hl h.mine_eq h.mineTok_eq h.hfTok_eq h.callWin).keepW

end WriterLandDiscipline

end PartialLand

/-! ### The call's own steps -/

section OwnSteps

variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}

/-- The call's legacy own steps keep the operations in flight. -/
theorem OwnStepM.pend_eq {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) : s'.g.pend = s.g.pend :=
  (h.facts_or hinv).elim (·.pend) (·.pend)

/-- … and the deletion list. -/
theorem OwnStepM.D_eq {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) : s'.g.D = s.g.D :=
  (h.facts_or hinv).elim (·.D) (fun hw => hw.step.kept.1)

/-- … and the `stale` entries of what is allocated after them. -/
theorem OwnStepM.stale_kept {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) {y : Nat} (hy : (s'.g.V.heap y).isSome)
    (z : Nat) : s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := by
  rcases h.facts_or hinv with hF | hw
  · exact (hF.ledger (fun _ => False)).stale hy z
  · obtain ⟨N, hW⟩ := hw.step.writes
    exact hW.ledger.1.stale hy z

/-- **The call's legacy own step keeps `DisciplineS`** (`OwnStepM.discipline_mutX`
at the call's writers' parks and roots, which it keeps with the operations
in flight): what the call's writers reach after it with a `stale` entry,
it reached before it (`OwnStepM.callAccessible_backR`), with the entry,
through the call's references (so on the deletion list, `staleSource`) or
the writers' (`writerStale`). The call's window is closed before and after
the step (`OwnStepS`'s `noWin` on its non-get arms), so no record lent by
the call's loan is in flight (`DisciplineS.noCallLoan`). -/
theorem DisciplineS.ownStepM {Pw Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineS Q Pw hf W s) (hnw : s.callWin = none) (hnw' : s'.callWin = none) :
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧ s'.g.Inv ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc ∨
          (¬ Q₀ a ∧ LentMark (hf a) o o' ∧ ¬ CountMove o.1.rc o'.1.rc) := by
  have hnc := hd.noCallLoan hnw
  have hcw : s'.callWin = s.callWin := hnw'.trans hnw.symm
  have hpe := h.pend_eq hd.inv
  have hwe : s'.g.writers = s.g.writers := by unfold GState.writers; rw [hpe]
  have hXe : s'.g.callPark (· ∈ W) = s.g.callPark (· ∈ W) :=
    funext (GState.callPark_congr (by rw [hwe]))
  have hρe : (fun r => ∃ w ∈ s'.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) =
      (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) := by rw [hwe]
  obtain ⟨hr, hdB', hown', htl', hinv', hc⟩ :=
    h.discipline_mutX hQ₀ hM hd.toB hd.ownedX hd.threadLocalX hnc
  refine ⟨hr, DisciplineS.ofB hdB' (by rw [hXe]; exact hown') (by rw [hXe, hρe]; exact htl') ?_
    (hd.callWin_keepC hcw (fun _ _ op _ => by rw [hpe]) fun _ e => nomatch hnw.symm.trans e)
    (fun x w b chain hm => by
      have hm0 : PendingOp.refGet x w b (.call chain) ∈ s.g.pend := by rw [← hpe]; exact hm
      exact ⟨by rw [hcw]; exact (hd.callLoan x w b chain hm0).1, absurd (hnc _ hm0) (by simp [PendingOp.callLent])⟩),
    hinv', hc⟩
  intro w hw hW y hy x hpos'
  have hya : (s'.g.V.heap y).isSome := by
    have := hinv'.1.stale_le y x
    cases e : s'.g.V.heap y with
    | none => rw [e] at this; simp only [Option.map_none, Option.getD_none] at this; omega
    | some _ => rfl
  rw [h.stale_kept hd.inv hya x] at hpos'
  rw [h.D_eq hd.inv]
  have hcaR : CallAccessibleR hf (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r)
      s' y := by
    rw [← hρe]; exact CallAccessibleR.iff_writers.2 (.inr ⟨w, hw, hW, hy⟩)
  rcases h.callAccessible_backR hd.toB hcaR with h0 | hca
  · exfalso
    have := hd.inv.1.stale_le y x
    rw [h0] at this; simp only [Option.map_none, Option.getD_none] at this; omega
  · rcases CallAccessibleR.iff_writers.1 hca with hca | ⟨w', hw', hW', hy'⟩
    · exact (hd.staleSource y x hpos').resolve_right fun hn => hn hca.visible
    · exact hd.writerStale w' hw' hW' y hy' x hpos'

/-- **The index after an own step that starts no writer**: the call's
writers after it (`GState.callW`) are those of `W` still in flight, so
`DisciplineS` at `W` is `DisciplineS` at them (`DisciplineS.congrW`). -/
theorem DisciplineS.callW_of_noStart {P : Nat → Prop} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s')
    (hst : ∀ w ∈ s'.g.writers, w.dst ∈ s.g.writers.map (·.dst)) :
    DisciplineS Q P hf (s.g.callW W s'.g) s' :=
  hd.congrW fun w hw => by
    unfold GState.callW
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h.resolve_right fun hn => hn (List.mem_map.mp (hst w hw)),
      fun h => ⟨⟨w, hw, rfl⟩, .inl h⟩⟩

/-- **A step opening a check is `PendStepX.staleCheck`'s**: of the
operations' steps, only it adds a stale check to the front of the
operations in flight; every other part of the state is kept. -/
theorem PendStepX.check_frame {c p : Nat → Nat} {g g' : GState} {t a : Nat}
    (h : PendStepX A c p g g') (rec : g'.pend = .staleCheck t a :: g.pend) :
    g' = { g with pend := .staleCheck t a :: g.pend } ∧ t < threadBound := by
  have hl := congrArg List.length rec
  simp only [List.length_cons] at hl
  cases h
  case staleCheck t' a' o ht _ _ _ _ _ _ hV hrd hheld hL hD hdels hraw hresv hmarks hpend =>
    rw [rec] at hpend
    simp only [List.cons.injEq, PendingOp.staleCheck.injEq] at hpend
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hpend
    refine ⟨?_, ht⟩
    cases g'; cases g
    simp only at hV hrd hheld hL hD hdels hraw hresv hmarks rec
    subst hV hrd hheld hL hD hdels hraw hresv hmarks rec
    rfl
  all_goals exfalso
  all_goals first
    | (simp_all only [List.cons.injEq, reduceCtorEq]; done)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_map, List.length_cons] at e; omega)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_erase, List.length_cons] at e; split at e <;> omega)

/-- **A get window opened, inverted** (GETWIN-2): a step that conses a
`.refGet x w .open l` record is `PendStepX.getOpen` on it, its premises. -/
theorem PendStepX.open_inv {c p : Nat → Nat} {g g' : GState} {x w : Nat} {l : Lender}
    (h : PendStepX A c p g g') (rec : g'.pend = .refGet x w .open l :: g.pend) :
    ∃ (hh : ObjHdr) (size : Nat), g.V.heap x = some (hh, .sealed .ref size [w]) ∧ w ≠ 0 ∧
      isUnshared hh.rc = false ∧ x ∉ g.D ∧
      (l.WinOK g x ∧ (∀ y ∈ l.nodes, g.NoClosureLender y) ∧ x ∉ l.nodes ∧
        ∀ y ∈ l.nodes, g.NoRefLender y) ∧
      (∀ op ∈ g.pend, op.getWord? x = none) ∧ (∀ op ∈ g.pend, x ∉ op.nodes) ∧
      (∀ z, g.L.count (.stale x z) = 0) ∧
      g'.V = { g.V with heap := g.V.heap.set x (hh, .sealed .ref size [0]) } ∧
      g'.held = (fun q => g.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) ∧
      g'.L = g.L ∧ g'.D = g.D ∧ g'.dels = g.dels ∧ g'.raw = g.raw ∧ g'.resv = g.resv ∧
      g'.marks = g.marks ∧ WritesOnly g.rd g'.rd x (Obj.extent (hh, .sealed .ref size [w])) ∧
      (ObjAt A g.rd x (hh, .sealed .ref size [w]) → ObjAt A g'.rd x (hh, .sealed .ref size [0])) ∧
      c = (fun _ => 0) ∧ p = (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) := by
  cases h
  case getOpen x' w' hh size l' h1 h2 h3 h4 h5 h6 h7 h8 hV hheld hL hD hdels hraw hresv hmarks
      hpend hwr hobj =>
    rw [rec] at hpend
    obtain ⟨e, -⟩ := List.cons.inj hpend
    cases e
    exact ⟨hh, size, h3, h1, h2, h4, h5, h6, h7, h8, hV, hheld, hL, hD, hdels, hraw, hresv, hmarks,
      hwr, hobj, rfl, rfl⟩
  all_goals exfalso
  all_goals first
    | (simp_all only [List.cons.injEq, reduceCtorEq]; done)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_map, List.length_cons] at e; omega)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_erase, List.length_cons] at e; split at e <;> omega)

/-- Two erasures agreeing, the second of a member, erase the same record. -/
theorem PendingOp.erase_eq_erase {l : List PendingOp} {a b : PendingOp} (ha : a ∈ l)
    (e : l.erase b = l.erase a) : b = a := by
  refine Classical.byContradiction fun hne => ?_
  have h1 := congrArg (List.count a) e
  have hb : (b == a) = false := beq_eq_false_iff_ne.mpr hne
  have hp := List.count_pos_iff.mpr ha
  simp only [List.count_erase, hb, beq_self_eq_true] at h1
  simp at h1; omega

/-- Replacing a member `a` by `a' ≠ a` leaves no copy of `a`. -/
theorem PendingOp.count_map_replace_self {l : List PendingOp} {a a' : PendingOp} (hne : a' ≠ a) :
    (l.map fun op => if op = a then a' else op).count a = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨y, -, hy⟩ := List.mem_map.mp hm
  by_cases e : y = a
  · simp only [e, ↓reduceIte] at hy; exact hne hy
  · simp only [e, ↓reduceIte] at hy

/-- Replacing another record keeps at least the copies of `a`. -/
theorem PendingOp.count_map_replace_other {l : List PendingOp} {a b b' : PendingOp} (hne : b ≠ a) :
    l.count a ≤ (l.map fun op => if op = b then b' else op).count a := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    simp only [List.map_cons, List.count_cons]
    by_cases e : y = b
    · subst e
      have : (y == a) = false := beq_eq_false_iff_ne.mpr hne
      simp only [this, Bool.false_eq_true, ite_false, ite_true]; split <;> omega
    · simp only [e, ite_false]; omega

/-- Two replacements agreeing, the first of a member by another record,
replace the same record. -/
theorem PendingOp.map_replace_eq {l : List PendingOp} {a a' b b' : PendingOp} (ha : a ∈ l)
    (hne : a' ≠ a)
    (e : (l.map fun op => if op = a then a' else op) = l.map fun op => if op = b then b' else op) :
    b = a ∧ b' = a' := by
  have hb : b = a := Classical.byContradiction fun hba => by
    have h1 := congrArg (List.count a) e
    rw [PendingOp.count_map_replace_self hne] at h1
    have h2 := PendingOp.count_map_replace_other (l := l) (b' := b') hba
    have h3 := List.count_pos_iff.mpr ha
    omega
  subst hb
  refine ⟨rfl, ?_⟩
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  have := congrArg (fun l => l[i]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hia, Option.map_some, ↓reduceIte,
    Option.some.injEq] at this
  exact this.symm

/-- **A get window closed, inverted** (GETWIN-2): a step that erases a
`.refGet x w .incd l` record in flight is `PendStepX.getClose` on it, its
premises. -/
theorem PendStepX.close_inv {c p : Nat → Nat} {g g' : GState} {x w : Nat} {l : Lender}
    (h : PendStepX A c p g g') (mem : .refGet x w .incd l ∈ g.pend)
    (rec : g'.pend = g.pend.erase (.refGet x w .incd l)) :
    ∃ (hh : ObjHdr) (size : Nat), g.V.heap x = some (hh, .sealed .ref size [0]) ∧ x ∉ g.D ∧ w ≠ 0 ∧
      (¬ IsScalar w → w ∉ g.D ∧ (g.V.heap w).isSome ∧ 1 ≤ g.held w) ∧
      g'.V = { g.V with heap := g.V.heap.set x (hh, .sealed .ref size [w]) } ∧
      g'.held = (fun q => g.held q - if q = w ∧ ¬ IsScalar w then 1 else 0) ∧
      g'.L = g.L ∧ g'.D = g.D ∧ g'.dels = g.dels ∧ g'.raw = g.raw ∧ g'.resv = g.resv ∧
      g'.marks = g.marks ∧ WritesOnly g.rd g'.rd x (Obj.extent (hh, .sealed .ref size [0])) ∧
      (ObjAt A g.rd x (hh, .sealed .ref size [0]) → ObjAt A g'.rd x (hh, .sealed .ref size [w])) ∧
      isUnshared hh.rc = false ∧
      (¬ IsScalar w → ∃ ow, g.V.heap w = some ow ∧ isUnshared ow.1.rc = false ∧ ¬ g.Marked w) ∧
      c = (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) ∧ p = (fun _ => 0) := by
  have hlen : (g.pend.erase (.refGet x w .incd l)).length + 1 = g.pend.length := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem; omega
  cases h
  case getClose x' w' hh size l' hw0 hunsh hmem hheap hnD hsc hown hV hheld hL hD hdels hraw hresv
      hmarks hpend hwr hobj =>
    have e := PendingOp.erase_eq_erase mem (hpend.symm.trans rec)
    cases e
    exact ⟨hh, size, hheap, hnD, hw0, hsc, hV, hheld, hL, hD, hdels, hraw, hresv, hmarks, hwr, hobj,
      hunsh, hown, rfl, rfl⟩
  all_goals exfalso
  all_goals first
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_map, List.length_cons] at e; omega)
    | (simp_all only; have e := PendingOp.erase_eq_erase mem rec; simp at e; done)
    | (simp_all only; have e := PendingOp.erase_eq_erase mem rec.symm; simp at e; done)

/-! #### A check opened (`OwnStepS.check`) -/

section OwnCheck

variable {Q : Nat → Prop} {hf : Nat → Nat}

theorem RunState.withCheck_writers (s : RunState) (t a : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.writers = s.g.writers := rfl

theorem RunState.withCheck_pendHeld (s : RunState) (t a q : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.pendHeld q = s.g.pendHeld q := by
  simp [GState.pendHeld, PendingOp.parked]

theorem RunState.withCheck_pendAcq (s : RunState) (t a q : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.pendAcq q = s.g.pendAcq q := by
  simp [GState.pendAcq, PendingOp.acquires]

theorem RunState.withCheck_parkedHeld (s : RunState) (t a q : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.parkedHeld q = s.g.parkedHeld q := by
  unfold GState.parkedHeld; rw [(RunState.withCheck_pendHeld s t a)]; rfl

theorem RunState.withCheck_pendRel (s : RunState) (t a b : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.pendRel b = s.g.pendRel b := by
  simp [GState.pendRel, PendingOp.releases]

theorem RunState.withCheck_winCount (s : RunState) (t a x : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.winCount x = s.g.winCount x := by
  simp [GState.winCount, PendingOp.getWord?]

theorem RunState.withCheck_getWin (s : RunState) (t a x : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.getWin x = s.g.getWin x :=
  GState.getWin_cons (g := s.g) rfl rfl

theorem RunState.withCheck_otherAccessible_back (s : RunState) (t a : Nat) {x : Nat}
    (h : OtherAccessible hf ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState) x) :
    OtherAccessible hf s x :=
  OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl) (fun r hr => hr.imp_left fun h' => by
    simpa [GState.parkedHeld, GState.pendHeld, GState.markHeld, PendingOp.parked] using h') h

theorem RunState.withCheck_pendReach (s : RunState) (t a : Nat) :
    ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.PendReach = s.g.PendReach := by
  funext x
  show OwnedReach s.g.V.heap s.g.L _ _ x = OwnedReach s.g.V.heap s.g.L _ _ x
  have : ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.PendRoot = s.g.PendRoot := funext fun r => by
    unfold GState.PendRoot
    rw [(RunState.withCheck_pendHeld s t a), (RunState.withCheck_pendAcq s t a)]
    simp [PendingOp.nodes]
  rw [this]

/-- **A stale check opened keeps `DisciplineS`**: it parks, acquires,
borrows, releases and windows nothing, so every relation the discipline
reads of the operations in flight is as before. -/
theorem DisciplineS.withCheck {P : Nat → Prop} {W : List Nat} {s : RunState} {t a : Nat}
    (hd : DisciplineS Q P hf W s) (ht : t < threadBound) : DisciplineS Q P hf W ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState) where
  inv := hd.inv
  markHeld_le := hd.markHeld_le
  committed q := by rw [(RunState.withCheck_pendHeld s t a)]; exact hd.committed q
  present := hd.present
  notDeleting := hd.notDeleting
  retained b o hQ ho hn := by
    have := hd.retained b o hQ ho hn
    show OwnedReach ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.logHeap.stable _ _ _ _
    have e : ({ s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } : RunState).g.logHeap = s.g.logHeap := funext fun y => by
      unfold GState.logHeap; rw [(RunState.withCheck_getWin s t a)]
    rw [e]; exact this
  owned := hd.owned
  staleSource := hd.staleSource
  deletions := ⟨hd.deletions.perm, hd.deletions.active, hd.deletions.queued, hd.deletions.kind,
    hd.deletions.packed⟩
  tokens := hd.tokens
  reserved := hd.reserved
  marked := hd.marked
  reservedLive := hd.reservedLive
  disjoint := hd.disjoint
  reservedPrivate x hx := ⟨fun ho => (hd.reservedPrivate x hx).1 (RunState.withCheck_otherAccessible_back s t a ho),
    (hd.reservedPrivate x hx).2⟩
  markedShared := hd.markedShared
  pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, fun w hw =>
    let h := hd.pendingEdge.wf w hw
    ⟨h.body, h.notD, h.notReserved, h.noStale, h.outNodup, h.out, h.held, h.rc, h.noNeg, h.srcClean,
      h.fill, h.lend⟩, hd.pendingEdge.hidden⟩
  markedHidden x hx := let h := hd.markedHidden x hx
    ⟨h.1, h.2.1, h.2.2.1, fun ho => h.2.2.2 (RunState.withCheck_otherAccessible_back s t a ho)⟩
  callParked := hd.callParked
  callMark := hd.callMark
  callOne := hd.callOne
  pendWF :=
    { ledger := fun b => by rw [(RunState.withCheck_pendAcq s t a)]; exact hd.pendWF.ledger b
      lender := fun op hop => by
        rcases List.mem_cons.mp hop with rfl | hop
        · exact ht
        · have hok := hd.pendWF.lender op hop
          cases op with
          | refGet x v b l =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := hok
            exact ⟨h1, h2, h3, by rw [(RunState.withCheck_winCount s t a)]; exact h4, h5⟩
          | _ => exact hok
      relNodup := hd.pendWF.relNodup
      delLt := hd.pendWF.delLt
      markRel := hd.pendWF.markRel }
  pendPublic x hx := by rw [(RunState.withCheck_pendReach s t a)] at hx; exact hd.pendPublic x hx
  ledgerWF :=
    { bound := fun b o ho hU => by rw [(RunState.withCheck_pendRel s t a)]; exact hd.ledgerWF.bound b o ho hU
      resetNonzero := hd.ledgerWF.resetNonzero }
  winNotQ x v b l hm hQ := by
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · exact hd.winNotQ x v b l hm hQ
  sharedClosed := hd.sharedClosed
  threadLocal := hd.threadLocal
  writerStale := hd.writerStale
  callWin y hy := by
    refine ⟨by rw [RunState.withCheck_winCount s t a]; exact (hd.callWin y hy).1, fun w b l hm => ?_⟩
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · exact (hd.callWin y hy).2 w b l hm
  callLoan x w b chain hm := by
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · exact hd.callLoan x w b chain hm

/-- **The call's check opened keeps `DisciplineS`** (`OwnStepS.check`). -/
theorem DisciplineS.ownCheck {P : Nat → Prop} {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    {t a : Nat} (hd : DisciplineS Q P hf W s) (step : PendStepX A c p s.g s'.g)
    (rec : s'.g.pend = .staleCheck t a :: s.g.pend) (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' := by
  obtain ⟨hg, ht⟩ := step.check_frame rec
  have e : s' = { s with g := { s.g with pend := .staleCheck t a :: s.g.pend } } := by
    cases s'; cases s
    simp only at hg hm hmt hht hcw ⊢
    subst hg hm hmt hht hcw; rfl
  subst e; exact hd.withCheck ht

end OwnCheck

/-! #### The call's checked landing (`OwnStepS.land`) -/

section OwnLand

variable {Q : Nat → Prop} {hf : Nat → Nat} {t a n : Nat}

/-- **A checked landing, as a frame**: no object but the target changes,
the target's count `n` lower and still shared; `n` references to it
produced; the deletions, markings, tokens and ledger kept; the record
retired. -/
theorem CheckedLand.facts {g g' : GState} (h : CheckedLand A t a n g g') :
    (∀ x, x ≠ a → g'.V.heap x = g.V.heap x) ∧
    (∀ o, g.V.heap a = some o →
      g'.V.heap a = some ({ o.1 with rc := o.1.rc - n }, o.2) ∧ o.1.rc < 0 ∧
        isUnshared o.1.rc = false ∧ isUnshared (o.1.rc - n) = false) ∧
    g'.held = (fun q => g.held q + if q = a then n else 0) ∧ g'.D = g.D ∧ g'.marks = g.marks ∧
    g'.dels = g.dels ∧ g'.raw = g.raw ∧ g'.resv = g.resv ∧ g'.L = g.L ∧
    g'.pend = g.pend.erase (.staleCheck t a) := by
  have hfr := CheckedLand.frame h
  obtain ⟨s₂, hs, -, -, e⟩ := h.envStale
  refine ⟨fun x hx => h.heap_other hx, fun o ho => h.heap_self ho, h.held, hfr.1, hfr.2.1,
    ?_, ?_, ?_, hfr.2.2.1, h.pend⟩
  · rw [e]; exact hs.dels
  · rw [e]; exact hs.store.1
  · rw [e]; exact hs.store.2

theorem CheckedLand.none_iff' {g g' : GState} (h : CheckedLand A t a n g g') (y : Nat) :
    g'.V.heap y = none ↔ g.V.heap y = none := (CheckedLand.frame h).2.2.2 y

theorem CheckedLand.heap_back {g g' : GState} (h : CheckedLand A t a n g g') {y : Nat} {o' : Obj}
    (hy : g'.V.heap y = some o') :
    ∃ o, g.V.heap y = some o ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ o'.1.rc ≤ o.1.rc ∧ (o'.1.rc < 0 → o.1.rc < 0) := by
  obtain ⟨hoth, hself, -⟩ := h.facts
  by_cases e : y = a
  · subst e
    cases ho : g.V.heap y with
    | none => rw [(h.none_iff' y).mpr ho] at hy; cases hy
    | some o =>
      obtain ⟨h1, h2, h3, h4⟩ := hself o ho
      rw [h1] at hy; cases hy
      exact ⟨o, rfl, rfl, by simp only; omega, by simp only [h3, h4], by simp only; omega,
        fun _ => h2⟩
  · rw [hoth y e] at hy
    exact ⟨o', hy, rfl, Iff.rfl, rfl, Int.le_refl _, id⟩

theorem CheckedLand.heap_fwd {g g' : GState} (h : CheckedLand A t a n g g') {y : Nat} {o : Obj}
    (hy : g.V.heap y = some o) :
    ∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ o'.1.rc ≤ o.1.rc := by
  cases e : g'.V.heap y with
  | none => rw [(h.none_iff' y).mp e] at hy; cases hy
  | some o' =>
    obtain ⟨o₀, h₀, h'⟩ := h.heap_back e
    rw [hy] at h₀; cases h₀
    exact ⟨o', rfl, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

theorem CheckedLand.staleCheck_mem {g g' : GState} (h : CheckedLand A t a n g g') :
    .staleCheck t a ∈ g.pend := List.count_pos_iff.mp (by rw [h.1]; omega)

theorem CheckedLand.sum_pend {g g' : GState} (h : CheckedLand A t a n g g') (F : PendingOp → Nat)
    (h0 : F (.staleCheck t a) = 0) : (g'.pend.map F).sum = (g.pend.map F).sum := by
  rw [h.pend, ← List.sum_map_erase h.staleCheck_mem, h0, Nat.add_zero]

theorem CheckedLand.pendHeld' {g g' : GState} (h : CheckedLand A t a n g g') (q : Nat) :
    g'.pendHeld q = g.pendHeld q := h.sum_pend (fun op => op.parked q) rfl

theorem CheckedLand.pendAcq {g g' : GState} (h : CheckedLand A t a n g g') (q : Nat) :
    g'.pendAcq q = g.pendAcq q := h.sum_pend (fun op => op.acquires q) rfl

theorem CheckedLand.markHeld {g g' : GState} (h : CheckedLand A t a n g g') (q : Nat) :
    g'.markHeld q = g.markHeld q := by
  unfold GState.markHeld; rw [(CheckedLand.frame h).2.1]

theorem CheckedLand.parkedHeld {g g' : GState} (h : CheckedLand A t a n g g') (q : Nat) :
    g'.parkedHeld q = g.parkedHeld q := by
  unfold GState.parkedHeld; rw [h.markHeld, h.pendHeld']

theorem CheckedLand.marked_iff {g g' : GState} (h : CheckedLand A t a n g g') (x : Nat) :
    g'.Marked x ↔ g.Marked x := by unfold GState.Marked; rw [(CheckedLand.frame h).2.1]

theorem CheckedLand.reserved_iff {g g' : GState} (h : CheckedLand A t a n g g') (x : Nat) :
    g'.Reserved x ↔ g.Reserved x := by unfold GState.Reserved; rw [(CheckedLand.frame h).2.1]

theorem CheckedLand.callReserved_iff {g g' : GState} (h : CheckedLand A t a n g g') (x : Nat) :
    g'.CallReserved x ↔ g.CallReserved x :=
  GState.callReserved_congr (by rw [(CheckedLand.frame h).2.1]) x

theorem CheckedLand.writers {g g' : GState} (h : CheckedLand A t a n g g') : g'.writers = g.writers := by
  unfold GState.writers; rw [h.pend]; exact writers_erase_staleCheck g t a

theorem CheckedLand.callPark {g g' : GState} (h : CheckedLand A t a n g g') (cw : Nat → Prop)
    [DecidablePred cw] (q : Nat) : g'.callPark cw q = g.callPark cw q := by
  unfold GState.callPark; rw [h.writers]

theorem CheckedLand.stale {g g' : GState} (h : CheckedLand A t a n g g') (y x : Nat) :
    g'.L.count (.stale y x) = g.L.count (.stale y x) := by rw [(CheckedLand.frame h).2.2.1]

theorem CheckedLand.getWin {g g' : GState} (h : CheckedLand A t a n g g') (y : Nat) :
    g'.getWin y = g.getWin y := GState.getWin_erase h.pend rfl

theorem CheckedLand.mem_pend {g g' : GState} (h : CheckedLand A t a n g g') {op : PendingOp}
    (hop : op ∈ g'.pend) : op ∈ g.pend := by
  rw [h.pend] at hop; exact List.mem_of_mem_erase hop

theorem CheckedLand.notD {g g' : GState} (h : CheckedLand A t a n g g') : ∀ y, y ∉ g.D → y ∉ g'.D :=
  fun y hy => by rw [(CheckedLand.frame h).1]; exact hy

theorem CheckedLand.ownsEdge {g g' : GState} (h : CheckedLand A t a n g g') {y x : Nat}
    (he : g.OwnsEdge y x) : g'.OwnsEdge y x := by
  obtain ⟨o, ho, hlt⟩ := he
  obtain ⟨o', ho', hb, -⟩ := h.heap_fwd ho
  exact ⟨o', ho', by rw [(CheckedLand.frame h).2.2.1, hb]; exact hlt⟩

theorem CheckedLand.slotWord {g g' : GState} (h : CheckedLand A t a n g g') (r i : Nat) :
    g'.slotWord r i = g.slotWord r i := by
  unfold GState.slotWord
  cases e : g.V.heap r with
  | none => rw [(h.none_iff' r).mpr e]
  | some o =>
    obtain ⟨o', ho', hb, -⟩ := h.heap_fwd e
    rw [ho', Option.map_some, Option.map_some, hb]

variable {s s' : RunState}

/-- Under the landing, the call's references and the threads' move up together by
`n` at the target, which the call reached: each reach relation after it reached
before it. -/
theorem CheckedLand.roots_back (h : CheckedLand A t a n s.g s'.g) (ha : CallAccessible hf s a)
    {Rt Rt' : Nat → Prop}
    (hr : ∀ r, Rt' r → Rt r ∨ (r = a ∧ 0 < n)) (hRa : ∀ x, CallAccessible hf s x → OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt x)
    {x : Nat} (hx : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) Rt' x) :
    OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt x := by
  have h1 := OwnedReach.frame (roots' := OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt)
    (fun y o' hy => let ⟨o, ho, e, _⟩ := h.heap_back hy; ⟨o, ho, e.symm⟩)
    (fun y z => (h.stale y z).symm)
    (fun r hr' => (hr r hr').elim (fun h => .root h) fun ⟨e, _⟩ => e ▸ hRa a ha) hx
  exact h1.trans_roots fun _ h => h

theorem CheckedLand.hb_back (h : CheckedLand A t a n s.g s'.g) :
    ∀ y o', s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o.2 = o'.2 :=
  fun _ _ hy => let ⟨o, ho, e, _⟩ := h.heap_back hy; ⟨o, ho, e.symm⟩

theorem CheckedLand.hb_fwd (h : CheckedLand A t a n s.g s'.g) :
    ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 :=
  fun _ _ hy => let ⟨o', ho', e, _⟩ := h.heap_fwd hy; ⟨o', ho', e⟩

theorem CheckedLand.persistent_back (h : CheckedLand A t a n s.g s'.g) {r : Nat}
    (hr : ∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) : ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 :=
  let ⟨_, ho', h0⟩ := hr
  let ⟨o, ho, _, e, _⟩ := h.heap_back ho'
  ⟨o, ho, e.mp h0⟩

theorem CheckedLand.mine_root (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {r : Nat}
    (hr : 0 < s'.mine r + hf r) : 0 < s.mine r + hf r ∨ (r = a ∧ 0 < n) := by
  rw [hm] at hr
  by_cases e : r = a
  · subst e; simp only [↓reduceIte] at hr
    by_cases h0 : 0 < s.mine r + hf r
    · exact .inl h0
    · exact .inr ⟨rfl, by omega⟩
  · simp only [e, ↓reduceIte, Nat.add_zero] at hr; exact .inl hr

theorem CheckedLand.visible_back (h : CheckedLand A t a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : Visible hf s' x) : Visible hf s x := by
  refine h.roots_back ha (fun r hr => ?_) (fun _ hc => hc.visible) hx
  rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
  · exact (CheckedLand.mine_root hm hr).imp_left .inl
  · obtain ⟨o, ho, -, h0, hu', -⟩ := h.heap_back ho'
    refine .inl (.inr ⟨⟨o, ho, by rw [← hu']; exact hu, ?_⟩,
      by rw [(CheckedLand.frame h).1] at hrD; exact hrD⟩)
    rcases hz with hz | hz
    · exact .inl (h0.mp hz)
    · exact .inr fun hmk => hz ((h.marked_iff r).mpr hmk)

theorem CheckedLand.callAccessible_back (h : CheckedLand A t a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : CallAccessible hf s' x) : CallAccessible hf s x := by
  refine h.roots_back ha (fun r hr => ?_) (fun _ hc => hc) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · exact (CheckedLand.mine_root hm hr).imp_left .inl
  · exact .inl (.inr ⟨h.persistent_back hp, by rw [(CheckedLand.frame h).1] at hrD; exact hrD⟩)

theorem CheckedLand.otherAccessible_back (h : CheckedLand A t a n s.g s'.g)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : OtherAccessible hf s' x) : OtherAccessible hf s x := by
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.parkedHeld, (CheckedLand.frame h).2.2.1, h.held] at hr
    simp only at hr; omega
  · exact .inr ⟨h.persistent_back hp, by rw [(CheckedLand.frame h).1] at hrD; exact hrD⟩

theorem CheckedLand.accessibleS_back (h : CheckedLand A t a n s.g s'.g)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {W : List Nat} {x : Nat}
    (hx : AccessibleS hf W s' x) : AccessibleS hf W s x := by
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.callPark, h.held] at hr
    simp only at hr; omega
  · exact .inr ⟨h.persistent_back hp, by rw [(CheckedLand.frame h).1] at hrD; exact hrD⟩

theorem CheckedLand.delAccess_back (h : CheckedLand A t a n s.g s'.g) {x : Nat}
    (hx : DelAccess s' x) : DelAccess s x :=
  OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm)
    (fun r hr => by rw [(CheckedLand.frame h).1] at hr; exact hr) hx

theorem CheckedLand.pendReach_back (h : CheckedLand A t a n s.g s'.g) {x : Nat}
    (hx : s'.g.PendReach x) : s.g.PendReach x := by
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | hr | ⟨op, hop, hr⟩
  · exact .inl (by rw [h.pendHeld'] at hr; exact hr)
  · exact .inr (.inl (by rw [h.pendAcq] at hr; exact hr))
  · exact .inr (.inr ⟨op, h.mem_pend hop, hr⟩)

theorem CheckedLand.opReach_back (h : CheckedLand A t a n s.g s'.g) {op : PendingOp} {x : Nat}
    (hx : s'.g.OpReach op x) : s.g.OpReach op x :=
  OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun _ hq => hq) hx

theorem CheckedLand.stableReach_fwd (h : CheckedLand A t a n s.g s'.g) {x : Nat}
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

theorem CheckedLand.mem_L {g g' : GState} (h : CheckedLand A t a n g g') {x : InFlight}
    (hx : x ∈ g'.L) : x ∈ g.L := by rw [(CheckedLand.frame h).2.2.1] at hx; exact hx

theorem CheckedLand.persistent_fwd {g g' : GState} (h : CheckedLand A t a n g g') :
    ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
  fun _ _ ho h0 => let ⟨o', ho', _, e, _⟩ := h.heap_fwd ho; ⟨o', ho', e.mpr h0⟩

theorem CheckedLand.noClosureLender {g g' : GState} (h : CheckedLand A t a n g g') {y : Nat}
    (hy : g.NoClosureLender y) : g'.NoClosureLender y := fun o' size v cl ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v cl ho (by rw [← e]; exact hb)

theorem CheckedLand.noRefLender {g g' : GState} (h : CheckedLand A t a n g g') {y : Nat}
    (hy : g.NoRefLender y) : g'.NoRefLender y := fun o' size v ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v ho (by rw [← e]; exact hb)

theorem CheckedLand.winCount_le {g g' : GState} (h : CheckedLand A t a n g g') (x : Nat) :
    g'.winCount x ≤ g.winCount x := by
  unfold GState.winCount; rw [h.pend]; exact (List.erase_sublist).countP_le

theorem CheckedLand.releasers {g g' : GState} (h : CheckedLand A t a n g g') :
    g'.releasers = g.releasers := by
  obtain ⟨-, -, -, -, hmarks, hdels, -, -, -, hpend⟩ := h.facts
  unfold GState.releasers
  rw [hpend, hmarks, hdels, List.filterMap_erase_of_none rfl]

theorem CheckedLand.pendRel {g g' : GState} (h : CheckedLand A t a n g g') (b : Nat) :
    g'.pendRel b = g.pendRel b := by
  obtain ⟨-, -, -, -, hmarks, hdels, -⟩ := h.facts
  unfold GState.pendRel
  rw [h.sum_pend (fun op => op.releases b) rfl, hmarks, hdels]

theorem CheckedLand.opOK {g g' : GState} (h : CheckedLand A t a n g g') {op : PendingOp}
    (hok : op.OK g) : op.OK g' := by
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

theorem CheckedLand.pendingWF {g g' : GState} (h : CheckedLand A t a n g g') (hw : g.PendingWF) :
    g'.PendingWF := by
  obtain ⟨-, -, -, -, hmarks, hdels, -, -, hL, -⟩ := h.facts
  exact ⟨fun b => by rw [hL, hw.ledger, h.pendAcq], fun op hop => h.opOK (hw.lender op (h.mem_pend hop)),
    by rw [h.releasers]; exact hw.relNodup, by rw [hdels]; exact hw.delLt,
    by rw [hmarks]; exact hw.markRel⟩

theorem CheckedLand.ledgerWF {g g' : GState} (h : CheckedLand A t a n g g') (hw : g.LedgerWF) :
    g'.LedgerWF where
  bound b o' ho' hU := by
    obtain ⟨o, ho, -, h0, -, hle, -⟩ := h.heap_back ho'
    have hU' : Undercounts g.L b := by
      rcases hU with hU | ⟨d, hd, hU⟩
      · exact .inl (h.mem_L hU)
      · exact .inr ⟨d, hd, h.mem_L hU⟩
    rw [h.pendRel]
    rcases hw.bound b o ho hU' with h1 | h1
    · exact .inl (h0.mpr h1)
    · exact .inr (by omega)
  resetNonzero b d hm := hw.resetNonzero b d (h.mem_L hm)

theorem CheckedLand.sharedClosed {g g' : GState} (h : CheckedLand A t a n g g') (hs : g.SharedClosed) :
    g'.SharedClosed := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  intro y oy' x hy hu hyD hym hlt
  obtain ⟨oy, hy₀, hb, -, hu', -⟩ := h.heap_back hy
  obtain ⟨ox, hx, hxu⟩ := hs y oy x hy₀ (by rw [← hu']; exact hu) (by rw [hD] at hyD; exact hyD)
    (fun hm => hym ((h.marked_iff y).mpr hm)) (by rw [← h.stale, ← hb]; exact hlt)
  obtain ⟨ox', hx', -, -, hxu', -⟩ := h.heap_fwd hx
  exact ⟨ox', hx', by rw [hxu']; exact hxu⟩

/-- A writer's well-formedness carries over the landing: its destination, at
a count of one, is not the landing's target, at a multi-threaded one. -/
theorem CheckedLand.writerWF {g g' : GState} (h : CheckedLand A t a n g g') {v : EdgeWriter}
    (hv : v.WF g) : v.WF g' := by
  obtain ⟨hoth, hself, hheld, -⟩ := h.facts
  have hne : v.dst ≠ a := fun e => by
    obtain ⟨hd, cap, xs, hb, -⟩ := hv.body
    have h1 := hv.rc _ hb
    rw [e] at hb
    have h2 := (hself _ hb).2.1
    simp only at h1 h2; omega
  exact
    { body := by
        obtain ⟨hd, cap, xs, hb, h1, h2, h3⟩ := hv.body
        obtain ⟨o', ho', hb', -⟩ := h.heap_fwd hb
        exact ⟨o'.1, cap, xs, by rw [ho']; exact congrArg some (Prod.ext rfl hb'), h1, h2, h3⟩
      notD := h.notD _ hv.notD
      notReserved := fun hr => hv.notReserved ((h.reserved_iff _).mp hr)
      noStale := fun z => by rw [h.stale]; exact hv.noStale z
      outNodup := hv.outNodup
      out := fun i hi => by rw [h.slotWord]; exact hv.out i hi
      held := by rw [hheld]; simp only [hne, ↓reduceIte, Nat.add_zero]; exact hv.held
      rc := fun o' ho' => by rw [hoth _ hne] at ho'; exact hv.rc o' ho'
      noNeg := fun x hx => hv.noNeg x (h.mem_L hx)
      srcClean := fun y hop => by
        obtain ⟨hs, hz⟩ := hv.srcClean y hop
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨o', ho', -⟩ := h.heap_fwd ho
        exact ⟨by rw [ho']; rfl, fun z => by rw [h.stale]; exact hz z⟩
      fill := fun v' hop i hi => by rw [h.slotWord]; exact hv.fill v' hop i hi
      lend := fun i hi => by
        obtain ⟨y, hy, he⟩ := hv.lend i hi
        exact ⟨y, hy, by rw [h.slotWord]; exact h.ownsEdge he⟩ }

theorem CheckedLand.writerEntries {g g' : GState} (h : CheckedLand A t a n g g') :
    g'.writerEntries = g.writerEntries := by
  unfold GState.writerEntries; rw [h.writers]; simp only [h.slotWord]

theorem CheckedLand.pendingEdges (h : CheckedLand A t a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0)
    (hp : PendingEdgesWF hf s) : PendingEdgesWF hf s' where
  ledger r b := by rw [h.writerEntries, (CheckedLand.frame h).2.2.1]; exact hp.ledger r b
  dsts := by rw [h.writers]; exact hp.dsts
  wf v hv := h.writerWF (hp.wf v (by rw [← h.writers]; exact hv))
  hidden v hv hvis := hp.hidden v (by rw [← h.writers]; exact hv) (h.visible_back ha hm hvis)

/-- **The call's checked landing keeps the discipline** (`OwnStepS.land`):
the target's count `n` lower and shared before and after, the `n`
references it produces the call's and the threads' alike, at a target
the call reached. What each reach relation reaches after it, it reached
before (`CheckedLand.*_back`); the call's writers are kept. -/
theorem DisciplineS.ownLand {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (h : CheckedLand A t a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' := by
  obtain ⟨-, -, hheld, hD, hmarks, hdels, hraw, hresv, hL, -⟩ := h.facts
  have hw := h.writers
  exact
  { inv := h.inv
    markHeld_le := fun q => by
      rw [hm, h.markHeld, hheld]; have := hd.markHeld_le q; simp only; omega
    committed := fun q => by
      rw [hm, h.markHeld, h.pendHeld', hL, hheld]; have := hd.committed q; simp only; omega
    present := fun b hQ => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present b hQ)
      obtain ⟨o', ho', -⟩ := h.heap_fwd ho
      rw [ho']; rfl
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o' hQ ho' hn => by
      obtain ⟨o, ho, -, -, -, -, hneg⟩ := h.heap_back ho'
      exact h.stableReach_fwd (hd.retained b o hQ ho (hneg hn))
    owned := fun b o' hQ ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have := hd.owned b o hQ ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    staleSource := fun y x hc => by
      rw [h.stale] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (h.visible_back ha hm hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv h.inv hD hdels
      (fun b _ o o' ho ho' => by
        obtain ⟨o₀, ho₀, e, -⟩ := h.heap_back ho'
        rw [ho] at ho₀; cases ho₀; exact e)
      (fun b _ x => h.stale b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((h.reserved_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc'))
          (h.visible_back ha hm hv),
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
    pendingEdge := h.pendingEdges ha hm hd.pendingEdge
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((h.marked_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc'))
          (h.callAccessible_back ha hm hv),
        fun hc => h2 fun hc' => hc ((h.callReserved_iff x).mpr hc'), by rw [hD]; exact h3,
        fun ho => h4 (h.otherAccessible_back hm ho)⟩
    callParked := fun q => by
      have := hd.callParked q
      unfold GState.callParked at this ⊢; rw [hmarks, hm]; simp only; omega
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
    winNotQ := fun x v b l hmem hQ => hd.winNotQ x v b l (h.mem_pend hmem) hQ
    sharedClosed := h.sharedClosed hd.sharedClosed
    threadLocal := fun x o' hpre ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl (h.callAccessible_back ha hm hc)
        · exact .inr ⟨v, by rw [← hw]; exact hv, hvW, h.opReach_back hr⟩
      have := hd.threadLocal x o hpre' ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    callWin := hd.callWin_keepC hcw (fun _ _ op hop => by
      rw [h.pend]; exact List.count_erase_of_ne fun e => hop (by subst e; rfl))
      fun _ _ q => by rw [hm]; exact Nat.le_add_right _ _
    callLoan := hd.callLoan_mono hcw (fun q => by rw [hm]; exact Nat.le_add_right _ _)
      fun _ hop _ => h.mem_pend hop
    writerStale := fun v hv hvW y hy x hc => by
      have := hd.writerStale v (by rw [← hw]; exact hv) hvW y (h.opReach_back hy) x
        (by rw [← h.stale]; exact hc)
      rw [hD]; exact this }

end OwnLand

/-! #### The call's stale skip (`OwnStepS.staleSkip`) -/

section OwnStale

variable {a n : Nat}

theorem rawCount_none_of_le {r : Int} (h : r ≤ Layout.rcStuckSt) : rawCount r = none := by
  have hS : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  have h1 : ¬ (0 < r) := by omega
  have h2 : ¬ (r < 0 ∧ Layout.rcStuckSt < r) := by omega
  unfold rawCount; simp only [h1, h2, ↓reduceIte]

/-- **A stale skip's target is shared, above `LEAN_RC_STUCK_ST`**: elsewhere
the increment moves the count to no shared one, so no skip of the
adjustments applies to it and the increment itself skips nothing,
against the `n` skips the step records. -/
theorem StaleSkip.band {g g' : GState} (h : StaleSkip A a n g g') :
    ∃ o, g.V.heap a = some o ∧ o.1.rc < 0 ∧ Layout.rcStuckSt < o.1.rc := by
  have hS : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  have hT : Layout.rcSticky = -2147483648 + 268435456 := by decide
  obtain ⟨hn, g₁, hp, ha, -, -, -, -, -, -, hL⟩ := h
  obtain ⟨o, -, ho, hR, -, -, -, hi, hL₁⟩ := prim_incRefN rfl rfl hn hp.1
  obtain ⟨o₂, hb, hV, -⟩ := hi
  rw [ho] at hb; cases hb
  have hg1 : g₁.V.heap a = some ({ o.1 with rc := incRefN o.1.rc n }, o.2) := by
    rw [hV]; simp [LeanHeap.setRc, ho]
  refine ⟨o, ho, ?_⟩
  cases e₂ : g'.V.heap a with
  | none => rw [ha.none_iff, hg1] at e₂; cases e₂
  | some o' =>
    have hr := ha.rc_sub_count a hg1 e₂
    rw [hL, hL₁, List.count_append, List.count_append, List.count_replicate_self,
      List.count_replicate_self] at hr
    simp only at hr
    by_cases hb : o.1.rc < 0 ∧ Layout.rcStuckSt < o.1.rc
    · exact hb
    exfalso
    have hf : 0 ≤ o.1.rc ∨ o.1.rc ≤ Layout.rcStuckSt := by omega
    have hf₁ : 0 ≤ incRefN o.1.rc n ∨ incRefN o.1.rc n ≤ Layout.rcStuckSt := by
      by_cases h0 : o.1.rc = 0
      · rw [h0, incRefN_zero]; exact .inl (Int.le_refl _)
      · have hu : isUnshared o.1.rc = true := by simp [isUnshared]; omega
        have := isUnshared_incRefN n hR hu
        simp [isUnshared] at this; omega
    have e := ha.fixed a hg1 hf₁ e₂
    subst e
    have hs0 : incSkipped o.1.rc n = 0 := by
      rcases Nat.eq_zero_or_pos (incSkipped o.1.rc n) with h0 | hpos
      · exact h0
      · have hle := incRefN_le_sticky hR hpos
        have hnone : rawCount (incRefN o.1.rc n) = none := rawCount_none_of_le (by omega)
        unfold incSkipped; rw [hnone]; cases rawCount o.1.rc <;> rfl
    simp only at hr; omega

/-- **A stale skip leaves the heap as it was**: the increment's moves, all
skipped, are undone. -/
theorem StaleSkip.heap_eq {g g' : GState} (h : StaleSkip A a n g g') : g'.V.heap = g.V.heap := by
  obtain ⟨ob, hob, hb0, hb1⟩ := h.band
  obtain ⟨hn, g₁, hp, ha, -, -, -, -, -, -, hL⟩ := h
  obtain ⟨o, -, ho, hR, -, -, -, hi, hL₁⟩ := prim_incRefN rfl rfl hn hp.1
  obtain ⟨o₂, hb, hV, -⟩ := hi
  rw [ho] at hb; cases hb
  have eo : ob = o := Option.some.inj (hob.symm.trans ho)
  rw [eo] at hb0 hb1
  funext x
  by_cases hx : x = a
  · subst hx
    have hg1 : g₁.V.heap x = some ({ o.1 with rc := incRefN o.1.rc n }, o.2) := by
      rw [hV]; simp [LeanHeap.setRc, ho]
    cases e₂ : g'.V.heap x with
    | none => rw [ha.none_iff, hg1] at e₂; cases e₂
    | some o' =>
      obtain ⟨r, rfl⟩ := ha.body x hg1 e₂
      have hr := ha.rc_sub_count x hg1 e₂
      rw [hL, hL₁, List.count_append, List.count_append, List.count_replicate_self,
        List.count_replicate_self] at hr
      simp only at hr
      obtain ⟨hn₁, hm₁, -⟩ := mtMove_incRefN o.1.rc n hb0
      have hb₁ : Layout.rcStuckSt < incRefN o.1.rc n := by
        rcases hm₁ with hm₁ | hm₁
        · rw [hm₁]; exact hb1
        · exact hm₁
      have e0 := rawCount_neg hb0 hb1
      have e1 := rawCount_neg hn₁ hb₁
      obtain ⟨-, hle⟩ := (rawCount_incRefN hR n).2 _ _ e0 e1
      have hk : incSkipped o.1.rc n = (-o.1.rc).toNat + n - (-incRefN o.1.rc n).toNat := by
        unfold incSkipped; rw [e0, e1]
      have t0 : ((-o.1.rc).toNat : Int) = -o.1.rc := Int.toNat_of_nonneg (by omega)
      have t1 : ((-incRefN o.1.rc n).toNat : Int) = -incRefN o.1.rc n := Int.toNat_of_nonneg (by omega)
      have hr' : r = o.1.rc := by rw [hk] at hr; omega
      subst hr'
      rw [ho]
  · have hg : g₁.V.heap x = g.V.heap x := by rw [hV]; simp [LeanHeap.setRc, hx]
    cases e₁ : g.V.heap x with
    | none => rw [ha.none_iff, hg, e₁]
    | some o₁ =>
      have hg1 : g₁.V.heap x = some o₁ := hg.trans e₁
      cases e₂ : g'.V.heap x with
      | none => rw [ha.none_iff, hg1] at e₂; cases e₂
      | some o' =>
        obtain ⟨r, rfl⟩ := ha.body x hg1 e₂
        have hr := ha.rc_sub_count x hg1 e₂
        have h0 : ∀ k, (List.replicate k (InFlight.skippedInc a)).count (.skippedInc x) = 0 :=
          fun k => List.count_eq_zero.mpr fun hm => hx (by cases List.eq_of_mem_replicate hm; rfl)
        rw [hL, hL₁, List.count_append, List.count_append, h0, h0] at hr
        have : r = o₁.1.rc := by simpa using hr
        subst this; rfl

/-- **A stale skip, as a frame**: the heap kept, `n` references to the
target produced and as many skips recorded; nothing else changed. -/
theorem StaleSkip.facts {g g' : GState} (h : StaleSkip A a n g g') :
    g'.V.heap = g.V.heap ∧ g'.held = (fun q => g.held q + if q = a then n else 0) ∧ g'.D = g.D ∧
    g'.marks = g.marks ∧ g'.dels = g.dels ∧ g'.raw = g.raw ∧ g'.resv = g.resv ∧
    g'.L = g.L ++ List.replicate n (.skippedInc a) ∧ g'.pend = g.pend := by
  have he := h.envStale
  have hL : g'.L = g.L ++ List.replicate n (.skippedInc a) := by
    obtain ⟨-, g₁, -, -, -, -, -, -, -, -, hL⟩ := h; exact hL
  exact ⟨h.heap_eq, by rw [he.held]; simp, he.D, he.marks, he.dels, he.store.1, he.store.2,
    hL, h.pend⟩

theorem StaleSkip.count_L {g g' : GState} (h : StaleSkip A a n g g') {x : InFlight}
    (hx : x ≠ .skippedInc a) : g'.L.count x = g.L.count x := by
  rw [h.facts.2.2.2.2.2.2.2.1, List.count_append,
    List.count_eq_zero.mpr fun hm => hx (List.eq_of_mem_replicate hm), Nat.add_zero]

theorem StaleSkip.stale {g g' : GState} (h : StaleSkip A a n g g') (y x : Nat) :
    g'.L.count (.stale y x) = g.L.count (.stale y x) := h.count_L (by simp)

theorem StaleSkip.mem_L {g g' : GState} (h : StaleSkip A a n g g') {x : InFlight} (hx : x ∈ g'.L) :
    x ∈ g.L ∨ x = .skippedInc a := by
  rw [h.facts.2.2.2.2.2.2.2.1, List.mem_append] at hx
  exact hx.imp_right List.eq_of_mem_replicate

theorem StaleSkip.writers {g g' : GState} (h : StaleSkip A a n g g') : g'.writers = g.writers := by
  unfold GState.writers; rw [h.pend]

theorem StaleSkip.callPark {g g' : GState} (h : StaleSkip A a n g g') (cw : Nat → Prop)
    [DecidablePred cw] (q : Nat) : g'.callPark cw q = g.callPark cw q := by
  unfold GState.callPark; rw [h.writers]

theorem StaleSkip.pendHeld {g g' : GState} (h : StaleSkip A a n g g') (q : Nat) :
    g'.pendHeld q = g.pendHeld q := by unfold GState.pendHeld; rw [h.pend]

theorem StaleSkip.pendAcq {g g' : GState} (h : StaleSkip A a n g g') (q : Nat) :
    g'.pendAcq q = g.pendAcq q := by unfold GState.pendAcq; rw [h.pend]

theorem StaleSkip.markHeld {g g' : GState} (h : StaleSkip A a n g g') (q : Nat) :
    g'.markHeld q = g.markHeld q := by unfold GState.markHeld; rw [h.facts.2.2.2.1]

theorem StaleSkip.parkedHeld {g g' : GState} (h : StaleSkip A a n g g') (q : Nat) :
    g'.parkedHeld q = g.parkedHeld q := by
  unfold GState.parkedHeld; rw [h.markHeld, h.pendHeld]

theorem StaleSkip.marked_iff {g g' : GState} (h : StaleSkip A a n g g') (x : Nat) :
    g'.Marked x ↔ g.Marked x := by unfold GState.Marked; rw [h.facts.2.2.2.1]

theorem StaleSkip.reserved_iff {g g' : GState} (h : StaleSkip A a n g g') (x : Nat) :
    g'.Reserved x ↔ g.Reserved x := by unfold GState.Reserved; rw [h.facts.2.2.2.1]

theorem StaleSkip.callReserved_iff {g g' : GState} (h : StaleSkip A a n g g') (x : Nat) :
    g'.CallReserved x ↔ g.CallReserved x :=
  GState.callReserved_congr (by rw [h.facts.2.2.2.1]) x

theorem StaleSkip.getWin {g g' : GState} (h : StaleSkip A a n g g') (y : Nat) :
    g'.getWin y = g.getWin y := by unfold GState.getWin; rw [h.pend]

theorem StaleSkip.slotWord {g g' : GState} (h : StaleSkip A a n g g') (r i : Nat) :
    g'.slotWord r i = g.slotWord r i := by unfold GState.slotWord; rw [h.heap_eq]

theorem StaleSkip.ownsEdge {g g' : GState} (h : StaleSkip A a n g g') {y x : Nat}
    (he : g.OwnsEdge y x) : g'.OwnsEdge y x := by
  obtain ⟨o, ho, hlt⟩ := he
  exact ⟨o, by rw [h.heap_eq]; exact ho, by rw [h.stale, h.count_L (x := .edgeInc y x) (by simp)]; exact hlt⟩

theorem StaleSkip.notD {g g' : GState} (h : StaleSkip A a n g g') : ∀ y, y ∉ g.D → y ∉ g'.D :=
  fun y hy => by rw [h.facts.2.2.1]; exact hy

theorem StaleSkip.persistent_fwd {g g' : GState} (h : StaleSkip A a n g g') :
    ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
  fun _ o ho h0 => ⟨o, by rw [h.heap_eq]; exact ho, h0⟩

theorem StaleSkip.winCount {g g' : GState} (h : StaleSkip A a n g g') (x : Nat) :
    g'.winCount x = g.winCount x := by unfold GState.winCount; rw [h.pend]

theorem StaleSkip.releasers {g g' : GState} (h : StaleSkip A a n g g') :
    g'.releasers = g.releasers := by
  obtain ⟨-, -, -, hmarks, hdels, -, -, -, hpend⟩ := h.facts
  unfold GState.releasers; rw [hpend, hmarks, hdels]

theorem StaleSkip.opOK {g g' : GState} (h : StaleSkip A a n g g') {op : PendingOp}
    (hok : op.OK g) : op.OK g' := by
  have hH := h.heap_eq
  cases op with
  | acquire t' n l =>
    obtain ⟨hnb, hok, hncl, hnr⟩ := hok
    exact ⟨hnb, hok.mono h.notD (fun _ _ => h.ownsEdge) h.persistent_fwd,
      fun y hy => by unfold GState.NoClosureLender; rw [hH]; exact hncl y hy,
      fun y hy => by unfold GState.NoRefLender; rw [hH]; exact hnr y hy⟩
  | writer v =>
    intro y hy
    obtain ⟨hyD, hd, cap, ys, hys⟩ := hok y hy
    exact ⟨h.notD y hyD, hd, cap, ys, by rw [hH]; exact hys⟩
  | refGet x v b l =>
    obtain ⟨hw0, hxD, ⟨hd, size, hx, hxs⟩, hc, hws, hok, hncl, hxn, hph, hnr⟩ := hok
    refine ⟨hw0, h.notD x hxD, ⟨hd, size, by rw [hH]; exact hx, hxs⟩, by rw [h.winCount]; exact hc,
      fun hs => by rw [hH]; exact hws hs,
      hok.mono h.notD (fun _ _ => h.ownsEdge) h.persistent_fwd,
      fun y hy => by unfold GState.NoClosureLender; rw [hH]; exact hncl y hy, hxn, hph,
      fun y hy => by unfold GState.NoRefLender; rw [hH]; exact hnr y hy⟩
  | release t' b => exact hok
  | staleCheck t' b => exact hok

theorem StaleSkip.pendingWF {g g' : GState} (h : StaleSkip A a n g g') (hw : g.PendingWF) :
    g'.PendingWF := by
  obtain ⟨-, -, -, hmarks, hdels, -, -, -, hpend⟩ := h.facts
  exact ⟨fun b => by rw [h.count_L (x := .incPending b) (by simp), hw.ledger, h.pendAcq],
    fun op hop => h.opOK (hw.lender op (by rw [← hpend]; exact hop)),
    by rw [h.releasers]; exact hw.relNodup, by rw [hdels]; exact hw.delLt,
    by rw [hmarks]; exact hw.markRel⟩

theorem StaleSkip.sharedClosed {g g' : GState} (h : StaleSkip A a n g g') (hs : g.SharedClosed) :
    g'.SharedClosed := by
  obtain ⟨hH, -, hD, -⟩ := h.facts
  intro y oy x hy hu hyD hym hlt
  rw [hH] at hy
  obtain ⟨ox, hx, hxu⟩ := hs y oy x hy hu (by rw [hD] at hyD; exact hyD)
    (fun hm => hym ((h.marked_iff y).mpr hm)) (by rw [← h.stale]; exact hlt)
  exact ⟨ox, by rw [hH]; exact hx, hxu⟩

/-- A writer's well-formedness carries over the skip: its destination, at
a count of one, is not the skip's target, shared. -/
theorem StaleSkip.writerWF {g g' : GState} (h : StaleSkip A a n g g') {v : EdgeWriter}
    (hv : v.WF g) : v.WF g' := by
  obtain ⟨hH, hheld, -⟩ := h.facts
  have hne : v.dst ≠ a := fun e => by
    obtain ⟨hd, cap, xs, hb, -⟩ := hv.body
    have h1 := hv.rc _ hb
    obtain ⟨o, ho, h2, -⟩ := h.band
    rw [e, ho] at hb; cases hb
    simp only at h1 h2; omega
  exact
    { body := by rw [hH]; exact hv.body
      notD := h.notD _ hv.notD
      notReserved := fun hr => hv.notReserved ((h.reserved_iff _).mp hr)
      noStale := fun z => by rw [h.stale]; exact hv.noStale z
      outNodup := hv.outNodup
      out := fun i hi => by rw [h.slotWord]; exact hv.out i hi
      held := by rw [hheld]; simp only [hne, ↓reduceIte, Nat.add_zero]; exact hv.held
      rc := fun o' ho' => by rw [hH] at ho'; exact hv.rc o' ho'
      noNeg := fun x hx ht => by
        rcases h.mem_L hx with hx | rfl
        · exact hv.noNeg x hx ht
        · exact absurd ht.symm (by simpa [InFlight.target] using hne)
      srcClean := fun y hop => by
        obtain ⟨hs, hz⟩ := hv.srcClean y hop
        exact ⟨by rw [hH]; exact hs, fun z => by rw [h.stale]; exact hz z⟩
      fill := fun v' hop i hi => by rw [h.slotWord]; exact hv.fill v' hop i hi
      lend := fun i hi => by
        obtain ⟨y, hy, he⟩ := hv.lend i hi
        exact ⟨y, hy, by rw [h.slotWord]; exact h.ownsEdge he⟩ }

theorem StaleSkip.writerEntries {g g' : GState} (h : StaleSkip A a n g g') :
    g'.writerEntries = g.writerEntries := by
  unfold GState.writerEntries; rw [h.writers]; simp only [h.slotWord]

variable {s s' : RunState}

theorem StaleSkip.reach_back (h : StaleSkip A a n s.g s'.g) {R : Nat → Prop}
    {Rt Rt' : Nat → Prop} (hr : ∀ r, Rt' r → Rt r) {x : Nat}
    (hx : OwnedReach s'.g.V.heap s'.g.L R Rt' x) : OwnedReach s.g.V.heap s.g.L R Rt x :=
  OwnedReach.frame (fun y o hy => ⟨o, (congrFun h.heap_eq y).symm.trans hy, rfl⟩)
    (fun y z => (h.stale y z).symm) hr hx

/-- Under the skip, the call's references and the threads' move up together
by `n` at the target, which the call reached: each reach relation after it
reached before it. -/
theorem StaleSkip.roots_back (h : StaleSkip A a n s.g s'.g) (ha : CallAccessible hf s a)
    {Rt Rt' : Nat → Prop}
    (hr : ∀ r, Rt' r → Rt r ∨ (r = a ∧ 0 < n))
    (hRa : ∀ x, CallAccessible hf s x → OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt x)
    {x : Nat} (hx : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) Rt' x) :
    OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt x := by
  have h1 := OwnedReach.frame (roots' := OwnedReach s.g.V.heap s.g.L (fun _ => True) Rt)
    (fun y o hy => ⟨o, (congrFun h.heap_eq y).symm.trans hy, rfl⟩)
    (fun y z => (h.stale y z).symm)
    (fun r hr' => (hr r hr').elim (fun h => .root h) fun ⟨e, _⟩ => e ▸ hRa a ha) hx
  exact h1.trans_roots fun _ h => h

theorem StaleSkip.visible_back (h : StaleSkip A a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : Visible hf s' x) : Visible hf s x := by
  refine h.roots_back ha (fun r hr => ?_) (fun _ hc => hc.visible) hx
  rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
  · exact (CheckedLand.mine_root hm hr).imp_left .inl
  · rw [h.heap_eq] at ho'
    refine .inl (.inr ⟨⟨o', ho', hu, ?_⟩, by rw [h.facts.2.2.1] at hrD; exact hrD⟩)
    rcases hz with hz | hz
    · exact .inl hz
    · exact .inr fun hmk => hz ((h.marked_iff r).mpr hmk)

theorem StaleSkip.callAccessible_back (h : StaleSkip A a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : CallAccessible hf s' x) : CallAccessible hf s x := by
  refine h.roots_back ha (fun r hr => ?_) (fun _ hc => hc) hx
  rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
  · exact (CheckedLand.mine_root hm hr).imp_left .inl
  · exact .inl (.inr ⟨⟨o, by rw [← h.heap_eq]; exact ho, h0⟩,
      by rw [h.facts.2.2.1] at hrD; exact hrD⟩)

theorem StaleSkip.otherAccessible_back (h : StaleSkip A a n s.g s'.g)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {x : Nat}
    (hx : OtherAccessible hf s' x) : OtherAccessible hf s x := by
  refine h.reach_back (fun r hr => ?_) hx
  rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
  · refine .inl ?_
    rw [hm, h.parkedHeld, h.count_L (x := .incPending r) (by simp), h.facts.2.1] at hr
    simp only at hr; omega
  · exact .inr ⟨⟨o, by rw [← h.heap_eq]; exact ho, h0⟩, by rw [h.facts.2.2.1] at hrD; exact hrD⟩

theorem StaleSkip.accessibleS_back (h : StaleSkip A a n s.g s'.g)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0) {W : List Nat} {x : Nat}
    (hx : AccessibleS hf W s' x) : AccessibleS hf W s x := by
  refine h.reach_back (fun r hr => ?_) hx
  rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
  · refine .inl ?_
    rw [hm, h.callPark, h.facts.2.1] at hr
    simp only at hr; omega
  · exact .inr ⟨⟨o, by rw [← h.heap_eq]; exact ho, h0⟩, by rw [h.facts.2.2.1] at hrD; exact hrD⟩

theorem StaleSkip.delAccess_back (h : StaleSkip A a n s.g s'.g) {x : Nat}
    (hx : DelAccess s' x) : DelAccess s x :=
  h.reach_back (fun r hr => by rw [h.facts.2.2.1] at hr; exact hr) hx

theorem StaleSkip.pendReach_back (h : StaleSkip A a n s.g s'.g) {x : Nat}
    (hx : s'.g.PendReach x) : s.g.PendReach x := by
  refine h.reach_back (fun r hr => ?_) hx
  rcases hr with hr | hr | ⟨op, hop, hr⟩
  · exact .inl (by rw [h.pendHeld] at hr; exact hr)
  · exact .inr (.inl (by rw [h.pendAcq] at hr; exact hr))
  · exact .inr (.inr ⟨op, by rw [← h.pend]; exact hop, hr⟩)

theorem StaleSkip.opReach_back (h : StaleSkip A a n s.g s'.g) {op : PendingOp} {x : Nat}
    (hx : s'.g.OpReach op x) : s.g.OpReach op x := h.reach_back (fun _ hq => hq) hx

theorem StaleSkip.stableReach_fwd (h : StaleSkip A a n s.g s'.g) {x : Nat}
    (hx : StableReach hf s.g x) : StableReach hf s'.g x := by
  have e : s'.g.logHeap = s.g.logHeap := funext fun y => by
    unfold GState.logHeap; rw [h.getWin, h.heap_eq]
  unfold StableReach; rw [e]
  exact OwnedReach.frame (fun y o hy => ⟨o, hy, rfl⟩) (fun y z => h.stale y z) (fun _ hq => hq) hx

theorem StaleSkip.pendingEdges (h : StaleSkip A a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0)
    (hp : PendingEdgesWF hf s) : PendingEdgesWF hf s' where
  ledger r b := by rw [h.writerEntries, h.count_L (x := .edgeInc r b) (by simp)]; exact hp.ledger r b
  dsts := by rw [h.writers]; exact hp.dsts
  wf v hv := h.writerWF (hp.wf v (by rw [← h.writers]; exact hv))
  hidden v hv hvis := hp.hidden v (by rw [← h.writers]; exact hv) (h.visible_back ha hm hvis)

/-- **The call's stale skip keeps the discipline** (`OwnStepS.staleSkip`):
the heap kept (`StaleSkip.heap_eq`), the `n` references it produces the
call's and the threads' alike, at a target the call reached, and the
skips it records bounded (`EnvStepP.ledgerWF` of its legacy image,
`StaleSkip.envStale`). -/
theorem DisciplineS.ownStaleSkip {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (h : StaleSkip A a n s.g s'.g) (ha : CallAccessible hf s a)
    (hm : s'.mine = fun q => s.mine q + if q = a then n else 0)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' := by
  obtain ⟨hH, hheld, hD, hmarks, hdels, hraw, hresv, -, hpend⟩ := h.facts
  have hw := h.writers
  exact
  { inv := h.envStale.inv
    markHeld_le := fun q => by
      rw [hm, h.markHeld, hheld]; have := hd.markHeld_le q; simp only; omega
    committed := fun q => by
      rw [hm, h.markHeld, h.pendHeld, h.count_L (x := .incPending q) (by simp), hheld]
      have := hd.committed q
      simp only; omega
    present := fun b hQ => by rw [hH]; exact hd.present b hQ
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o hQ ho hn => by
      rw [hH] at ho; exact h.stableReach_fwd (hd.retained b o hQ ho hn)
    owned := fun b o hQ ho hu => by
      rw [hH] at ho
      have := hd.owned b o hQ ho hu
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    staleSource := fun y x hc => by
      rw [h.stale] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (h.visible_back ha hm hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv h.envStale.inv hD hdels
      (fun b _ o o' ho ho' => by rw [hH, ho] at ho'; cases ho'; rfl)
      (fun b _ x => h.stale b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((h.reserved_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc'))
          (h.visible_back ha hm hv),
        fun hc => h2 fun hc' => hc ((h.callReserved_iff x).mpr hc'), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => by rw [hH]; exact hd.reservedLive x ((h.reserved_iff x).mp hx)
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have := hd.reservedPrivate x ((h.reserved_iff x).mp hx)
      exact ⟨fun ho => this.1 (h.otherAccessible_back hm ho), fun ho => this.2 (h.delAccess_back ho)⟩
    markedShared := fun x hx => by rw [hH]; exact hd.markedShared x ((h.marked_iff x).mp hx)
    pendingEdge := h.pendingEdges ha hm hd.pendingEdge
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((h.marked_iff x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((h.callReserved_iff x).mpr hc'))
          (h.callAccessible_back ha hm hv),
        fun hc => h2 fun hc' => hc ((h.callReserved_iff x).mpr hc'), by rw [hD]; exact h3,
        fun ho => h4 (h.otherAccessible_back hm ho)⟩
    callParked := fun q => by
      have := hd.callParked q
      unfold GState.callParked at this ⊢; rw [hmarks, hm]; simp only; omega
    callMark := fun r hr hb => by
      rw [hmarks] at hr
      obtain ⟨h1, h2⟩ := hd.callMark r hr hb
      exact ⟨h1, fun x hx => OwnedReach.frame (fun y o hy => ⟨o, by rw [hH]; exact hy, rfl⟩)
        (fun y z => h.stale y z) (fun _ hq => hq) (h2 x hx)⟩
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := h.pendingWF hd.pendWF
    pendPublic := fun x hx => by
      have := hd.pendPublic x (h.pendReach_back hx)
      exact ⟨fun hmk => this.1 ((h.marked_iff x).mp hmk), fun hr => this.2 ((h.reserved_iff x).mp hr)⟩
    ledgerWF := EnvStepP.ledgerWF (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (hf := hf)
      (.stale h.envStale) hd.inv hd.deletions hd.ledgerWF hd.pendWF
    winNotQ := fun x v b l hmem hQ => hd.winNotQ x v b l (by rw [← hpend]; exact hmem) hQ
    sharedClosed := h.sharedClosed hd.sharedClosed
    threadLocal := fun x o hpre ho hu => by
      rw [hH] at ho
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl (h.callAccessible_back ha hm hc)
        · exact .inr ⟨v, by rw [← hw]; exact hv, hvW, h.opReach_back hr⟩
      have := hd.threadLocal x o hpre' ho hu
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    callWin := hd.callWin_keepC hcw (fun _ _ op _ => by rw [h.pend])
      fun _ _ q => by rw [hm]; exact Nat.le_add_right _ _
    callLoan := hd.callLoan_mono hcw (fun q => by rw [hm]; exact Nat.le_add_right _ _)
      fun _ hop _ => by rw [h.pend] at hop; exact hop
    writerStale := fun v hv hvW y hy x hc => by
      have := hd.writerStale v (by rw [← hw]; exact hv) hvW y (h.opReach_back hy) x
        (by rw [← h.stale]; exact hc)
      rw [hD]; exact this }

end OwnStale

/-! #### A writer's whole settlement without a record (`OwnStepS.writerSettle`) -/

/-- `lean_inc_ref_n` keeps a count that is neither single-threaded nor
shared and unfrozen. -/
theorem incRefN_fixed {rc : Int} (n : Nat) (h0 : ¬ 0 < rc) (hu : ¬ (Layout.rcSticky < rc ∧ rc < 0)) :
    incRefN rc n = rc := by
  have hu' : ¬ isUnstuckMt rc = true := by
    unfold isUnstuckMt; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hu ⟨h.2, h.1⟩
  unfold incRefN incRefHugeN
  split
  · simp [incRefHugeMt_of_not hu']
  · simp

section WriterSettleBase

variable {w : EdgeWriter} {a k : Nat} {g g' : GState}

/-- **A writer's whole settlement, as a frame**: no object but the target
changes, its count kept or (single-threaded) raised to a count still not
shared; the threads' references, the deletions, markings and tokens kept;
the ledger less `k` of the writer's `edgeInc` entries, with the skips the
increment recorded; the writer's `out` dropped by `k`. -/
theorem WriterSettle.facts (h : WriterSettle A w a k g g') :
    (∀ x, x ≠ a → g'.V.heap x = g.V.heap x) ∧
    (∃ o r, g.V.heap a = some o ∧ g'.V.heap a = some ({ o.1 with rc := r }, o.2) ∧
      (r = o.1.rc ∨ (0 < o.1.rc ∧ (0 < r ∨ r ≤ Layout.rcStuckSt)))) ∧
    g'.held = g.held ∧ g'.D = g.D ∧ g'.marks = g.marks ∧ g'.dels = g.dels ∧ g'.raw = g.raw ∧
    g'.resv = g.resv ∧
    (∃ j, g'.L = eraseN (.edgeInc w.dst a) k g.L ++ List.replicate j (.skippedInc a)) ∧
    g'.pend = mapWriter w { w with out := w.out.drop k } g.pend := by
  obtain ⟨⟨-, hsel, -⟩, s₁, -, hinc, hV, -, hheld, hL, hD, hdels, hraw, hresv, hmarks, hpend⟩ := h
  change g'.L = eraseN (.edgeInc w.dst a) k s₁.L at hL
  rcases hinc with ⟨hp, hnsl⟩ | hss
  · obtain ⟨o, -, ho, hR, -, -, -, hi, hL₁⟩ := prim_incRefN rfl rfl hsel.1 hp.1
    obtain ⟨-, -, hD₁, -, hdels₁, hraw₁, hresv₁, hmarks₁, hpend₁⟩ := hp
    obtain ⟨o₂, hb, hV₁, -⟩ := hi
    rw [ho] at hb; cases hb
    refine ⟨fun x hx => by rw [hV, hV₁]; simp [LeanHeap.setRc, hx],
      ⟨o, incRefN o.1.rc k, ho, by rw [hV, hV₁]; simp [LeanHeap.setRc, ho], ?_⟩, hheld,
      by rw [hD, hD₁], by rw [hmarks, hmarks₁], by rw [hdels, hdels₁], by rw [hraw, hraw₁],
      by rw [hresv, hresv₁], ⟨_, by rw [hL, hL₁, eraseN_append (edgeInc_not_mem_replicate _ _ _ _)]⟩,
      by rw [hpend, hpend₁]⟩
    by_cases h0 : 0 < o.1.rc
    · have hu : isUnshared o.1.rc = true := by simp [isUnshared, h0]
      have := isUnshared_incRefN k hR hu
      simp [isUnshared] at this
      exact .inr ⟨h0, this⟩
    · exact .inl (incRefN_fixed k h0 fun hh => hnsl ⟨o, ho, hh⟩)
  · obtain ⟨o, ho, -⟩ := hss.band
    obtain ⟨hH, -, hD₁, hmarks₁, hdels₁, hraw₁, hresv₁, hL₁, hpend₁⟩ := hss.facts
    refine ⟨fun x _ => by rw [hV, hH], ⟨o, o.1.rc, ho, by rw [hV, hH, ho, Obj.with_rc_self], .inl rfl⟩,
      hheld, by rw [hD, hD₁], by rw [hmarks, hmarks₁], by rw [hdels, hdels₁], by rw [hraw, hraw₁],
      by rw [hresv, hresv₁], ⟨_, by rw [hL, hL₁, eraseN_append (edgeInc_not_mem_replicate _ _ _ _)]⟩,
      by rw [hpend, hpend₁]⟩

theorem WriterSettle.none_iff (h : WriterSettle A w a k g g') (y : Nat) :
    g'.V.heap y = none ↔ g.V.heap y = none := by
  obtain ⟨hoth, ⟨o, r, ho, ho', -⟩, -⟩ := h.facts
  by_cases e : y = a
  · subst e; rw [ho, ho']; simp
  · rw [hoth y e]

/-- An object after the settlement, as before it: its body kept, persistent
and shared as it was, its count kept unless single-threaded. -/
theorem WriterSettle.heap_back (h : WriterSettle A w a k g g') {y : Nat} {o' : Obj}
    (hy : g'.V.heap y = some o') :
    ∃ o, g.V.heap y = some o ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ (0 < o.1.rc ∨ o'.1.rc = o.1.rc) := by
  have hS : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  obtain ⟨hoth, ⟨o, r, ho, ho', hr⟩, -⟩ := h.facts
  by_cases e : y = a
  · subst e
    rw [ho'] at hy; cases hy
    refine ⟨o, ho, rfl, ?_, ?_, ?_⟩
    · simp only; omega
    · rcases hr with rfl | ⟨h0, h1⟩
      · rfl
      · simp only [isUnshared]; simp only [h0, decide_true, Bool.true_or]
        rcases h1 with h1 | h1 <;> simp [h1]
    · rcases hr with rfl | ⟨h0, -⟩
      · exact .inr rfl
      · exact .inl h0
  · rw [hoth y e] at hy
    exact ⟨o', hy, rfl, Iff.rfl, rfl, .inr rfl⟩

theorem WriterSettle.heap_fwd (h : WriterSettle A w a k g g') {y : Nat} {o : Obj}
    (hy : g.V.heap y = some o) :
    ∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o'.1.rc = 0 ↔ o.1.rc = 0) ∧
      isUnshared o'.1.rc = isUnshared o.1.rc ∧ (0 < o.1.rc ∨ o'.1.rc = o.1.rc) := by
  cases e : g'.V.heap y with
  | none => rw [(h.none_iff y).mp e] at hy; cases hy
  | some o' =>
    obtain ⟨o₀, h₀, h'⟩ := h.heap_back e
    rw [hy] at h₀; cases h₀
    exact ⟨o', rfl, h'⟩

theorem WriterSettle.count_L (h : WriterSettle A w a k g g') {x : InFlight}
    (hx : x ≠ .edgeInc w.dst a) (hx' : x ≠ .skippedInc a) : g'.L.count x = g.L.count x := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨j, hL⟩, -⟩ := h.facts
  rw [hL, List.count_append, count_eraseN,
    List.count_eq_zero.mpr fun hm => hx' (List.eq_of_mem_replicate hm)]
  simp [Ne.symm hx]

theorem WriterSettle.mem_L (h : WriterSettle A w a k g g') {x : InFlight} (hx : x ∈ g'.L) :
    x ∈ g.L ∨ x = .skippedInc a := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨j, hL⟩, -⟩ := h.facts
  rw [hL, List.mem_append] at hx
  rcases hx with hx | hx
  · left
    have hp := List.count_pos_iff.mpr hx
    rw [count_eraseN] at hp
    exact List.count_pos_iff.mp (by omega)
  · exact .inr (List.eq_of_mem_replicate hx)

theorem WriterSettle.edgeInc_le (h : WriterSettle A w a k g g') (y x : Nat) :
    g'.L.count (.edgeInc y x) ≤ g.L.count (.edgeInc y x) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨j, hL⟩, -⟩ := h.facts
  rw [hL, List.count_append, count_eraseN,
    List.count_eq_zero.mpr fun hm => edgeInc_ne_skippedInc _ _ _ (List.eq_of_mem_replicate hm)]
  omega

/-- What the operations in flight sum to, at a measure the writer's
shortened record keeps, is kept. -/
theorem WriterSettle.sum_pend (h : WriterSettle A w a k g g') (F : PendingOp → Nat)
    (hF : F (.writer { w with out := w.out.drop k }) = F (.writer w)) :
    (g'.pend.map F).sum = (g.pend.map F).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [hpend, List.map_map]
  have e : (F ∘ fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op) = F := by
    funext op
    by_cases e : op = .writer w
    · subst e; simp [hF]
    · simp [e]
  rw [e]

/-- The writers after: the settling writer's `out` dropped by `k`. -/
theorem WriterSettle.writers (h : WriterSettle A w a k g g') :
    g'.writers = g.writers.map fun v => if v = w then { w with out := w.out.drop k } else v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  unfold GState.writers
  rw [hpend, PendingOp.writers_map]

theorem WriterSettle.mem_pend_back (h : WriterSettle A w a k g g') {op' : PendingOp}
    (hop : op' ∈ g'.pend) :
    ∃ op ∈ g.pend, (op' = op ∨ op = .writer w ∧ op' = .writer { w with out := w.out.drop k }) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  rw [hpend] at hop
  obtain ⟨op, hop, e⟩ := List.mem_map.mp hop
  refine ⟨op, hop, ?_⟩
  by_cases e₀ : op = .writer w
  · simp only [e₀, ↓reduceIte] at e; exact .inr ⟨e₀, e.symm⟩
  · simp only [e₀, ↓reduceIte] at e; exact .inl e.symm

theorem WriterSettle.mem_pend_back' (h : WriterSettle A w a k g g') {op' : PendingOp}
    (hop : op' ∈ g'.pend) :
    ∃ op ∈ g.pend, (op' = op ∨ op = .writer w ∧ op' = .writer { w with out := w.out.drop k }) :=
  h.mem_pend_back hop

theorem WriterSettle.getWin (h : WriterSettle A w a k g g') (y : Nat) :
    g'.getWin y = g.getWin y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := h.facts
  refine GState.getWin_map (g := g) hpend fun op => ?_
  by_cases e : op = .writer w
  · subst e; simp [PendingOp.getWord?]
  · simp [e]

theorem WriterSettle.winCount (h : WriterSettle A w a k g g') (x : Nat) :
    g'.winCount x = g.winCount x := by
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

theorem WriterSettle.winCount_le (h : WriterSettle A w a k g g') (x : Nat) :
    g'.winCount x ≤ g.winCount x := Nat.le_of_eq (h.winCount x)

/-- Its legacy image: another thread's `resolve` (`WriterSettle.resolve`). -/
theorem WriterSettle.envStepP {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat}
    (h : WriterSettle A w a k g g') : EnvStepP A Ψ Q P hf (fun _ => 0) (fun _ => 0) g g' :=
  .pending h.resolve fun x v b l hne => absurd
    (by rw [h.facts.2.2.2.2.2.2.2.2.2, count_mapWriter_refGet]) hne

theorem WriterSettle.inv (h : WriterSettle A w a k g g') (hinv : g.Inv) (hsh : g.DelShape) : g'.Inv :=
  (h.envStepP (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (hf := fun _ => 0)).inv hinv hsh

theorem WriterSettle.pendingWF (h : WriterSettle A w a k g g') (hw : g.PendingWF) : g'.PendingWF :=
  PendStep.pendWF h.resolve hw fun x v l he _ => by
    have e := congrArg List.length he
    rw [h.facts.2.2.2.2.2.2.2.2.2] at e
    simp at e

theorem WriterSettle.releasers (h : WriterSettle A w a k g g') : g'.releasers = g.releasers := by
  obtain ⟨-, -, -, -, hmarks, hdels, -, -, -, hpend⟩ := h.facts
  unfold GState.releasers
  rw [hpend, hmarks, hdels, List.filterMap_map]
  have e : (PendingOp.releaser? ∘
      fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op) =
      PendingOp.releaser? := by
    funext op; by_cases e : op = .writer w
    · subst e; simp [PendingOp.releaser?]
    · simp [e]
  rw [e]

theorem WriterSettle.pendRel (h : WriterSettle A w a k g g') (b : Nat) : g'.pendRel b = g.pendRel b := by
  obtain ⟨-, -, -, -, hmarks, hdels, -⟩ := h.facts
  unfold GState.pendRel
  rw [h.sum_pend (fun op => op.releases b) rfl, hmarks, hdels]

end WriterSettleBase

section WriterSettleFrame

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

theorem WriterSettle.pendHeld (h : WriterSettle A w a k g g') (q : Nat) : g'.pendHeld q = g.pendHeld q :=
  h.sum_pend (fun op => op.parked q) rfl

theorem WriterSettle.pendAcq (h : WriterSettle A w a k g g') (q : Nat) : g'.pendAcq q = g.pendAcq q :=
  h.sum_pend (fun op => op.acquires q) rfl

theorem WriterSettle.markHeld (h : WriterSettle A w a k g g') (q : Nat) : g'.markHeld q = g.markHeld q := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.markHeld; rw [hmarks]

theorem WriterSettle.parkedHeld (h : WriterSettle A w a k g g') (q : Nat) :
    g'.parkedHeld q = g.parkedHeld q := by
  unfold GState.parkedHeld; rw [h.markHeld, h.pendHeld]

theorem WriterSettle.marked_iff (h : WriterSettle A w a k g g') (x : Nat) : g'.Marked x ↔ g.Marked x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.Marked; rw [hmarks]

theorem WriterSettle.reserved_iff (h : WriterSettle A w a k g g') (x : Nat) :
    g'.Reserved x ↔ g.Reserved x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  unfold GState.Reserved; rw [hmarks]

theorem WriterSettle.mem_writers (h : WriterSettle A w a k g g') {v : EdgeWriter} (hv : v ∈ g'.writers) :
    (v ∈ g.writers ∧ v ≠ w) ∨ (v = { w with out := w.out.drop k } ∧ w ∈ g.writers) := by
  rw [h.writers] at hv
  obtain ⟨v₀, hv₀, e⟩ := List.mem_map.mp hv
  by_cases e₀ : v₀ = w
  · subst e₀; simp only [↓reduceIte] at e; exact .inr ⟨e.symm, hv₀⟩
  · simp only [e₀, ↓reduceIte] at e; subst e
    exact .inl ⟨hv₀, e₀⟩

/-- The references the call's writers park are kept. -/
theorem WriterSettle.callPark (h : WriterSettle A w a k g g') (cw : Nat → Prop) [DecidablePred cw]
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

theorem WriterSettle.stale (h : WriterSettle A w a k g g') (y x : Nat) :
    g'.L.count (.stale y x) = g.L.count (.stale y x) := h.count_L (by simp) (by simp)

end WriterSettleFrame

section WriterSettleReach

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {hf : Nat → Nat} {s s' : RunState}

theorem WriterSettle.hb_back (h : WriterSettle A w a k s.g s'.g) :
    ∀ y o', s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o.2 = o'.2 :=
  fun _ _ hy => let ⟨o, ho, e, _⟩ := h.heap_back hy; ⟨o, ho, e.symm⟩

theorem WriterSettle.hb_fwd (h : WriterSettle A w a k s.g s'.g) :
    ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 :=
  fun _ _ hy => let ⟨o', ho', e, _⟩ := h.heap_fwd hy; ⟨o', ho', e⟩

theorem WriterSettle.persistent_back (h : WriterSettle A w a k s.g s'.g) {r : Nat}
    (hr : ∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) : ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 :=
  let ⟨_, ho', h0⟩ := hr
  let ⟨o, ho, _, e, _⟩ := h.heap_back ho'
  ⟨o, ho, e.mp h0⟩

theorem WriterSettle.visible_back (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine) {x : Nat}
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

theorem WriterSettle.callAccessible_back (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine)
    {x : Nat} (hx : CallAccessible hf s' x) : CallAccessible hf s x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · exact .inl (by rw [hm] at hr; exact hr)
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterSettle.otherAccessible_back (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine)
    {x : Nat} (hx : OtherAccessible hf s' x) : OtherAccessible hf s x := by
  obtain ⟨-, -, hheld, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.parkedHeld, h.count_L (by simp) (by simp), hheld] at hr; exact hr
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterSettle.accessibleS_back (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine)
    {W : List Nat} {x : Nat} (hx : AccessibleS hf W s' x) : AccessibleS hf W s x := by
  obtain ⟨-, -, hheld, hD, -⟩ := h.facts
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | ⟨hp, hrD⟩
  · refine .inl ?_
    rw [hm, h.callPark, hheld] at hr; exact hr
  · exact .inr ⟨h.persistent_back hp, by rw [hD] at hrD; exact hrD⟩

theorem WriterSettle.delAccess_back (h : WriterSettle A w a k s.g s'.g) {x : Nat}
    (hx : DelAccess s' x) : DelAccess s x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  exact OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm)
    (fun r hr => by rw [hD] at hr; exact hr) hx

theorem WriterSettle.pendReach_back (h : WriterSettle A w a k s.g s'.g) {x : Nat}
    (hx : s'.g.PendReach x) : s.g.PendReach x := by
  refine OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) (fun r hr => ?_) hx
  rcases hr with hr | hr | ⟨op', hop', hr⟩
  · exact .inl (by rw [h.pendHeld] at hr; exact hr)
  · exact .inr (.inl (by rw [h.pendAcq] at hr; exact hr))
  · obtain ⟨op, hop, e | ⟨rfl, rfl⟩⟩ := h.mem_pend_back hop'
    · subst e; exact .inr (.inr ⟨op', hop, hr⟩)
    · exact .inr (.inr ⟨_, hop, hr⟩)

theorem WriterSettle.opReach_back (h : WriterSettle A w a k s.g s'.g) {op op' : PendingOp}
    (hr : ∀ r, op'.Root r → op.Root r) {x : Nat} (hx : s'.g.OpReach op' x) : s.g.OpReach op x :=
  OwnedReach.frame h.hb_back (fun y z => (h.stale y z).symm) hr hx

theorem WriterSettle.stableReach_fwd (h : WriterSettle A w a k s.g s'.g) {x : Nat}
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

end WriterSettleReach

section WriterSettleInv

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

theorem WriterSettle.callReserved_iff (h : WriterSettle A w a k g g') (x : Nat) :
    g'.CallReserved x ↔ g.CallReserved x := by
  obtain ⟨-, -, -, -, hmarks, -⟩ := h.facts
  exact GState.callReserved_congr (by rw [hmarks]) x

/-- An object off the landing's target is unchanged. -/
theorem WriterSettle.heap_eq_of_ne (h : WriterSettle A w a k g g') {y : Nat} (hy : y ≠ a) :
    g'.V.heap y = g.V.heap y := (h.facts).1 y hy

theorem WriterSettle.slotWord (h : WriterSettle A w a k g g') (r i : Nat) :
    g'.slotWord r i = g.slotWord r i := by
  unfold GState.slotWord
  cases e : g.V.heap r with
  | none => rw [(h.none_iff r).mpr e]
  | some o =>
    obtain ⟨o', ho', hb, -⟩ := h.heap_fwd e
    rw [ho', Option.map_some, Option.map_some, hb]

theorem WriterSettle.ownsEdge (h : WriterSettle A w a k g g') {y x : Nat} (he : g.OwnsEdge y x) :
    g'.OwnsEdge y x := by
  obtain ⟨o, ho, hlt⟩ := he
  obtain ⟨o', ho', hb, -⟩ := h.heap_fwd ho
  exact ⟨o', ho', by rw [h.stale, hb]; have := h.edgeInc_le y x; omega⟩

theorem WriterSettle.persistent_fwd (h : WriterSettle A w a k g g') :
    ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
  fun _ _ ho h0 => let ⟨o', ho', _, e, _⟩ := h.heap_fwd ho; ⟨o', ho', e.mpr h0⟩

theorem WriterSettle.notD (h : WriterSettle A w a k g g') : ∀ y, y ∉ g.D → y ∉ g'.D := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  exact fun y hy => by rw [hD]; exact hy

theorem WriterSettle.noClosureLender (h : WriterSettle A w a k g g') {y : Nat}
    (hy : g.NoClosureLender y) : g'.NoClosureLender y := fun o' size v cl ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v cl ho (by rw [← e]; exact hb)

theorem WriterSettle.noRefLender (h : WriterSettle A w a k g g') {y : Nat}
    (hy : g.NoRefLender y) : g'.NoRefLender y := fun o' size v ho' hb => by
  obtain ⟨o, ho, e, -⟩ := h.heap_back ho'
  exact hy o size v ho (by rw [← e]; exact hb)

/-- The lenders' and operations' well-formedness, kept. -/
theorem WriterSettle.opOK (h : WriterSettle A w a k g g') {op : PendingOp} (hok : op.OK g) : op.OK g' := by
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

theorem WriterSettle.sharedClosed (h : WriterSettle A w a k g g') (hs : g.SharedClosed) :
    g'.SharedClosed := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  intro y oy' x hy hu hyD hym hlt
  obtain ⟨oy, hy₀, hb, -, hu', -⟩ := h.heap_back hy
  obtain ⟨ox, hx, hxu⟩ := hs y oy x hy₀ (by rw [← hu']; exact hu) (by rw [hD] at hyD; exact hyD)
    (fun hm => hym ((h.marked_iff y).mpr hm)) (by rw [← h.stale, ← hb]; exact hlt)
  obtain ⟨ox', hx', -, -, hxu', -⟩ := h.heap_fwd hx
  exact ⟨ox', hx', by rw [hxu']; exact hxu⟩

end WriterSettleInv

section WriterSettleEdges

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}

theorem WriterSettle.mem_writer (h : WriterSettle A w a k g g') : w ∈ g.writers :=
  List.mem_filterMap.mpr ⟨.writer w, h.1.1, rfl⟩

/-- The writers' outstanding slots after the landing, as entries: those
before less the landing writer's `k` selected ones, each `w.dst`'s to `a`. -/
theorem WriterSettle.writerEntries (h : WriterSettle A w a k g g') (hnd : (g.writers.map (·.dst)).Nodup)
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

end WriterSettleEdges


section WriterSettleWF

variable {w : EdgeWriter} {a k : Nat} {g g' : GState}

/-- No writer's destination is the settled target: the settling writer's
slots lend it (`EdgeWriter.WF.lend`), and no owning edge reaches a writer's
destination (`EdgeWriter.WF.not_owned`). -/
theorem WriterSettle.dst_ne (h : WriterSettle A w a k g g') (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hw : w.WF g) {v : EdgeWriter} (hv : v.WF g) : v.dst ≠ a := by
  intro e
  obtain ⟨-, hsel, hslot, -⟩ := h.1
  have hlen : 0 < (w.out.take k).length := by rw [List.length_take]; have := hsel.1; have := hsel.2.1; omega
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos hlen
  obtain ⟨y, -, oy, hy, hlt⟩ := hw.lend i (List.mem_of_mem_take hi)
  rw [hslot i hi, ← e] at hlt
  exact hv.not_owned hG hy (by omega)

/-- A writer's well-formedness carries over the settlement, its
outstanding slots any sublist of what they were. -/
theorem WriterSettle.writerWF (h : WriterSettle A w a k g g') {v : EdgeWriter} (hv : v.WF g)
    (hne : v.dst ≠ a) {out' : List Nat} (hout : ∀ i ∈ out', i ∈ v.out) (hnd : out'.Nodup) :
    ({ v with out := out' } : EdgeWriter).WF g' := by
  obtain ⟨-, -, hheld, -⟩ := h.facts
  refine
    { body := ?_
      notD := h.notD _ hv.notD
      notReserved := fun hr => hv.notReserved ((h.reserved_iff _).mp hr)
      noStale := fun z => by rw [h.stale]; exact hv.noStale z
      outNodup := hnd
      out := fun i hi => by rw [h.slotWord]; exact hv.out i (hout i hi)
      held := by rw [hheld]; exact hv.held
      rc := fun o' ho' => by rw [h.heap_eq_of_ne hne] at ho'; exact hv.rc o' ho'
      noNeg := fun x hx ht => ?_
      srcClean := fun y hop => ?_
      fill := fun v' hop i hi => by rw [h.slotWord]; exact hv.fill v' hop i hi
      lend := fun i hi => ?_ }
  · obtain ⟨hd, cap, xs, hb, h1, h2, h3⟩ := hv.body
    obtain ⟨o', ho', hb', -⟩ := h.heap_fwd hb
    exact ⟨o'.1, cap, xs, by rw [ho']; exact congrArg some (Prod.ext rfl hb'), h1, h2, h3⟩
  · rcases h.mem_L hx with hx | rfl
    · exact hv.noNeg x hx ht
    · exact absurd ht.symm (by simpa [InFlight.target] using hne)
  · obtain ⟨hs, hz⟩ := hv.srcClean y hop
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨o', ho', -⟩ := h.heap_fwd ho
    exact ⟨by rw [ho']; rfl, fun z => by rw [h.stale]; exact hz z⟩
  · obtain ⟨y, hy, he⟩ := hv.lend i (hout i hi)
    exact ⟨y, hy, by rw [h.slotWord]; exact h.ownsEdge he⟩

end WriterSettleWF

section WriterSettleEdgesWF

variable {w : EdgeWriter} {a k : Nat} {hf : Nat → Nat} {s s' : RunState}

theorem WriterSettle.pendingEdges (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine)
    (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D)
    (hp : PendingEdgesWF hf s) : PendingEdgesWF hf s' where
  ledger r b := by
    have h1 := h.writerEntries hp.dsts (.edgeInc r b)
    have h2 := hp.ledger r b
    obtain ⟨-, -, -, -, -, -, -, -, ⟨j, hL⟩, -⟩ := h.facts
    rw [hL, List.count_append, count_eraseN,
      List.count_eq_zero.mpr fun hm => edgeInc_ne_skippedInc _ _ _ (List.eq_of_mem_replicate hm)]
    omega
  dsts := by
    rw [h.writers, List.map_map]
    have e : ((fun v : EdgeWriter => v.dst) ∘ fun v => if v = w then { w with out := w.out.drop k } else v) =
        fun v : EdgeWriter => v.dst := funext fun v => by
      by_cases e : v = w
      · subst e; simp
      · simp [e]
    rw [e]; exact hp.dsts
  wf v hv := by
    have hw := hp.wf w h.mem_writer
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw'⟩
    · exact h.writerWF (hp.wf v hv) (h.dst_ne hG hw (hp.wf v hv)) (fun i hi => hi) (hp.wf v hv).outNodup
    · exact h.writerWF hw (h.dst_ne hG hw hw) (fun i hi => List.mem_of_mem_drop hi)
        (hw.outNodup.sublist (List.drop_sublist _ _))
  hidden v hv hvis := by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw⟩
    · exact hp.hidden v hv (h.visible_back hm hvis)
    · exact hp.hidden w hw (h.visible_back hm hvis)

end WriterSettleEdgesWF

section WriterSettleDiscipline

variable {t : Nat} {w : EdgeWriter} {a k : Nat} {Q P : Nat → Prop} {hf : Nat → Nat} {s s' : RunState}

/-- **The call's writer's whole settlement without a record keeps the
discipline** (`OwnStepS.writerSettle`): the call's references and tokens
kept. The step changes only the target's count (kept, or a single-threaded
count raised, which `stQ` keeps off `Q`), the writer's `edgeInc` entries
(and records skips at a frozen count), and the writer's `out`: what each
reach relation reaches after it, it reached before (`WriterSettle.*_back`),
and a writer's destination and roots do not depend on its outstanding
slots. The invariants of the operations and the ledger are its legacy
image's (`WriterSettle.resolve`, `PendStep.resolve`). -/
theorem DisciplineS.writerSettle {Q₀ : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (h : WriterSettle A w a k s.g s'.g) (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (stQ : ∀ x o, Q₀ x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' := by
  obtain ⟨-, -, hheld, hD, hmarks, hdels, hraw, hresv, -, -⟩ := h.facts
  -- a writer after the landing is one before it, the landing writer's `out`
  -- shortened: its destination and its roots (parked, acquired, borrowed) kept
  have hwback : ∀ v ∈ s'.g.writers, ∃ v₀ ∈ s.g.writers, v₀.dst = v.dst ∧
      ∀ r, (PendingOp.writer v).Root r → (PendingOp.writer v₀).Root r := fun v hv => by
    rcases h.mem_writers hv with ⟨hv, -⟩ | ⟨rfl, hw⟩
    · exact ⟨v, hv, rfl, fun _ hq => hq⟩
    · exact ⟨w, hw, rfl, fun _ hq => hq⟩
  exact
  { inv := h.inv hd.inv hd.deletions
    markHeld_le := fun q => by rw [hm, h.markHeld, hheld]; exact hd.markHeld_le q
    committed := fun q => by
      rw [hm, h.markHeld, h.pendHeld, h.count_L (by simp) (by simp), hheld]; exact hd.committed q
    present := fun b hQ => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present b hQ)
      obtain ⟨o', ho', -⟩ := h.heap_fwd ho
      rw [ho']; rfl
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o' hQ ho' hn => by
      obtain ⟨o, ho, -, -, -, h6⟩ := h.heap_back ho'
      by_cases hQ0 : Q₀ b
      · refine h.stableReach_fwd (hd.retained b o hQ ho ?_)
        rcases h6 with hpos | e
        · rw [stQ b o hQ0 ho hpos, ho] at ho'; cases ho'; exact hn
        · rw [← e]; exact hn
      · exact .root (hM b hQ hQ0)
    owned := fun b o' hQ ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have := hd.owned b o hQ ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    staleSource := fun y x hc => by
      rw [h.stale] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (h.visible_back hm hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv (h.inv hd.inv hd.deletions) hD hdels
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
    pendingEdge := h.pendingEdges hm hd.inv.1 hd.pendingEdge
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
    ledgerWF := EnvStepP.ledgerWF (h.envStepP (Ψ := []) (Q := fun _ => False) (P := fun _ => False)
      (hf := hf)) hd.inv hd.deletions hd.ledgerWF hd.pendWF
    winNotQ := fun x v b l hmem hQ => by
      obtain ⟨op, hop, e | ⟨-, e⟩⟩ := h.mem_pend_back hmem
      · rw [e] at hmem; subst e; exact hd.winNotQ x v b l hop hQ
      · cases e
    sharedClosed := h.sharedClosed hd.sharedClosed
    threadLocal := fun x o' hpre ho' hu => by
      obtain ⟨o, ho, -, -, hu', -⟩ := h.heap_back ho'
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl (h.callAccessible_back hm hc)
        · obtain ⟨v₀, hv₀, hd₀, hR⟩ := hwback v hv
          exact .inr ⟨v₀, hv₀, by rw [hd₀]; exact hvW, h.opReach_back hR hr⟩
      have := hd.threadLocal x o hpre' ho (by rw [← hu']; exact hu)
      exact ⟨fun hx => this.1 (h.accessibleS_back hm hx), fun hx => this.2 (h.delAccess_back hx)⟩
    callWin := hd.callWin_keepC hcw (fun _ _ op hop => by
      rw [h.facts.2.2.2.2.2.2.2.2.2]; exact PendingOp.count_mapWriter fun v e => hop (by rw [e]; rfl))
      fun _ _ q => Nat.le_of_eq (by rw [hm])
    callLoan := hd.callLoan_mono hcw (fun q => Nat.le_of_eq (by rw [hm])) fun _ hop hl => by
      obtain ⟨op₀, hop₀, e | ⟨-, e⟩⟩ := h.mem_pend_back hop
      · exact e ▸ hop₀
      · rw [e] at hl; cases hl
    writerStale := fun v hv hvW y hy x hc => by
      obtain ⟨v₀, hv₀, hd₀, hR⟩ := hwback v hv
      have := hd.writerStale v₀ hv₀ (by rw [hd₀]; exact hvW) y (h.opReach_back hR hy) x
        (by rw [← h.stale]; exact hc)
      rw [hD]; exact this }

end WriterSettleDiscipline

/-! #### The call's writers' own steps (`OwnStepS.writer`) -/

section OwnWriter

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- A writer's roots are the references it parks. -/
theorem EdgeWriter.root_parked {v : EdgeWriter} {r : Nat} (h : (PendingOp.writer v).Root r) :
    0 < v.parked r := by
  rcases h with h | h | h
  · exact h
  · simp [PendingOp.acquires] at h
  · exact EdgeWriter.parked_node h

/-- **A writer's destination is hidden** from the call: none of the call's
references to it (the threads' one is the writer's, parked: `committed`),
not shared (its count is one), and no owning edge to it
(`EdgeWriter.WF.not_owned`). -/
theorem RunState.writer_hidden {s : RunState}
    (hc : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q)
    (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D) {v : EdgeWriter} (hv : v ∈ s.g.writers)
    (hwf : v.WF s.g) : ¬ Visible hf s v.dst := by
  intro hx
  cases hx with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, hu, -⟩, -⟩
    · have := hc v.dst; have := GState.pendHeld_dst hv; have := hwf.held; omega
    · rw [hwf.rc o ho] at hu; exact absurd hu (by decide)
  | edge _ ho hlt _ => exact hwf.not_owned hG ho hlt

/-- Owning reach over an equal heap and `stale` entries, its roots fewer. -/
theorem OwnedReach.frame_eq {H H' : LeanHeap} {L L' : List InFlight} {P roots roots' : Nat → Prop}
    (hH : H = H') (hL : ∀ y x, L'.count (.stale y x) = L.count (.stale y x))
    (hr : ∀ r, roots r → roots' r) {x : Nat} (h : OwnedReach H L P roots x) :
    OwnedReach H' L' P roots' x :=
  OwnedReach.frame (fun _ o hy => ⟨o, hH ▸ hy, rfl⟩) hL hr h

/-- A writer's well-formedness depends on the heap, the ledger, the
threads' references, the deletions and the markings alone. -/
theorem EdgeWriter.WF.congr {g g' : GState} {v : EdgeWriter} (hv : v.WF g)
    (hH : g'.V.heap = g.V.heap) (hL : g'.L = g.L) (hheld : g'.held = g.held) (hD : g'.D = g.D)
    (hmarks : g'.marks = g.marks) : v.WF g' := by
  have hsw : ∀ r i, g'.slotWord r i = g.slotWord r i := fun r i => by
    unfold GState.slotWord; rw [hH]
  have hown : ∀ y x, g'.OwnsEdge y x ↔ g.OwnsEdge y x := fun y x => by
    unfold GState.OwnsEdge; rw [hH, hL]
  have hres : ∀ x, g'.Reserved x ↔ g.Reserved x := fun x => by
    unfold GState.Reserved; rw [hmarks]
  exact
    { body := by rw [hH]; exact hv.body
      notD := by rw [hD]; exact hv.notD
      notReserved := fun hr => hv.notReserved ((hres _).mp hr)
      noStale := fun z => by rw [hL]; exact hv.noStale z
      outNodup := hv.outNodup
      out := fun i hi => by rw [hsw]; exact hv.out i hi
      held := by rw [hheld]; exact hv.held
      rc := fun o ho => by rw [hH] at ho; exact hv.rc o ho
      noNeg := fun x hx => by rw [hL] at hx; exact hv.noNeg x hx
      srcClean := fun y hop => by rw [hH, hL]; exact hv.srcClean y hop
      fill := fun v' hop i hi => by rw [hsw]; exact hv.fill v' hop i hi
      lend := fun i hi => by
        obtain ⟨y, hy, he⟩ := hv.lend i hi
        exact ⟨y, hy, by rw [hsw]; exact (hown _ _).mpr he⟩ }

/-- With the call idle it parks nothing of its own markings. -/
theorem GState.callParked_idle {g : GState} (h : g.CallIdle) (q : Nat) : g.callParked q = 0 := by
  unfold GState.callParked
  rw [List.map_congr_left (g := fun _ => 0) fun r hr => by rw [h r hr]; rfl, List.map_const']
  simp

/-- A start's writer adds its parks to the call's. -/
theorem GState.callPark_start {g g' : GState} {w : EdgeWriter} {W : List Nat}
    (hpend : g'.pend = .writer w :: g.pend) (hdsts : ∀ w' ∈ g.writers, w'.dst ≠ w.dst) (q : Nat) :
    g'.callPark (· ∈ w.dst :: W) q = g.callPark (· ∈ W) q + w.parked q := by
  have hwr : g'.writers = w :: g.writers := by
    unfold GState.writers; rw [hpend]; simp [PendingOp.writer?]
  unfold GState.callPark
  rw [hwr]
  have hf' : (g.writers.filter fun v => decide (v.dst ∈ w.dst :: W)) =
      g.writers.filter fun v => decide (v.dst ∈ W) :=
    List.filter_congr fun v hv => by simp [hdsts v hv]
  simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ↓reduceIte, List.map_cons,
    List.sum_cons]
  simp only [List.mem_cons] at hf'
  rw [hf']; omega

/-- A finish's writer takes its parks from the call's. -/
theorem GState.callPark_finish {g g' : GState} {w : EdgeWriter} {W : List Nat}
    (hpend : g'.pend = g.pend.erase (.writer w)) (hop : .writer w ∈ g.pend) (hW : w.dst ∈ W)
    (q : Nat) : g'.callPark (· ∈ W) q + w.parked q = g.callPark (· ∈ W) q := by
  rw [GState.callPark_eq_sum, GState.callPark_eq_sum, hpend]
  have := List.sum_map_erase (F := fun op => match op with
    | .writer w => if w.dst ∈ W then w.parked q else 0
    | _ => 0) hop
  simp only [hW, ↓reduceIte] at this; exact this

section OwnStart

variable {s s' : RunState} {w : EdgeWriter}

/-- `DisciplineS.ownStart` at an open window (GETWIN-2): the writers' records
after the step hold with no premise on the call's window, and the rest of the
discipline given its window fields after the step. -/
theorem DisciplineS.ownStart_core {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (hstep : PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g)
    (hV : s'.g.V = s.g.V) (hheld : s'.g.held = s.g.held) (hL : s'.g.L = s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks) (hpend : s'.g.pend = .writer w :: s.g.pend)
    {h : ObjHdr} {cap : Nat} (hcur : w.cursor = 0) (hout : w.out = [])
    (hdst : s.g.V.heap w.dst = some (h, .array cap [])) (hrc : h.rc = 1) (hsz : w.size ≤ cap)
    (hnD : w.dst ∉ s.g.D) (hnR : ¬ s.g.Reserved w.dst) (hheld1 : s.g.held w.dst = 1)
    (hns : ∀ z, s.g.L.count (.stale w.dst z) = 0)
    (hneg : ∀ x ∈ s.g.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight)
    (hdsts : ∀ w' ∈ s.g.writers, w'.dst ≠ w.dst)
    (hsrc : ∀ src, w.op = .copy src → src ≠ w.dst ∧ src ∉ s.g.D ∧
      (∀ z, s.g.L.count (.stale src z) = 0) ∧
      ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys.length = w.size ∧ hs.rc ≠ 1)
    (hm : s'.mine = fun q => s.mine q - w.parked q) (hle : ∀ q, w.parked q ≤ s.mine q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hidle : s.g.CallIdle)
    :
    PendingEdgesWF hf s' ∧ ((∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
        ∀ v b l, .refGet y v b l ∈ s'.g.pend → s'.CallLoan hf y l) →
      (∀ x v b chain, .refGet x v b (.call chain) ∈ s'.g.pend →
        s'.callWin = some x ∧ s'.CallLoan hf x (.call chain)) →
      DisciplineS Q P hf (w.dst :: W) s') := by
  have hH : s'.g.V.heap = s.g.V.heap := by rw [hV]
  have hst : ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x) := fun y x => by rw [hL]
  have hst' : ∀ y x, s.g.L.count (.stale y x) = s'.g.L.count (.stale y x) := fun y x => (hst y x).symm
  have hwr : s'.g.writers = w :: s.g.writers := by
    unfold GState.writers; rw [hpend]; simp [PendingOp.writer?]
  have hpH : ∀ q, s'.g.pendHeld q = s.g.pendHeld q + w.parked q := fun q => by
    unfold GState.pendHeld; rw [hpend]; simp [PendingOp.parked]; omega
  have hpA : ∀ q, s'.g.pendAcq q = s.g.pendAcq q := fun q => by
    unfold GState.pendAcq; rw [hpend]; simp [PendingOp.acquires]
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hmarks]
  have hpkH : ∀ q, s'.g.parkedHeld q = s.g.parkedHeld q + w.parked q := fun q => by
    unfold GState.parkedHeld; rw [hmH, hpH]; omega
  have hcP : ∀ q, s'.g.callPark (· ∈ w.dst :: W) q = s.g.callPark (· ∈ W) q + w.parked q :=
    GState.callPark_start hpend hdsts
  have hmine : ∀ q, s'.mine q + w.parked q = s.mine q := fun q => by rw [hm]; have := hle q; simp only; omega
  have hres : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by unfold GState.Reserved; rw [hmarks]
  have hmk : ∀ x, s'.g.Marked x ↔ s.g.Marked x := fun x => by unfold GState.Marked; rw [hmarks]
  have hcr : ∀ x, ¬ s.g.CallReserved x := hidle.not_callReserved
  -- the roots after it
  have hcall : ∀ {x}, CallAccessible hf s' x → CallAccessible hf s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · exact .inl (by have := hmine r; omega)
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩) hx
  have hvis : ∀ {x}, Visible hf s' x → Visible hf s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, hu, hz⟩, hrD⟩
      · exact .inl (by have := hmine r; omega)
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, hu, hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩,
          by rw [← hD]; exact hrD⟩) hx
  have hoth : ∀ {x}, OtherAccessible hf s' x → OtherAccessible hf s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hpkH, hL, hheld] at hr; have := hmine r; omega
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩) hx
  have hacc : ∀ {x}, AccessibleS hf (w.dst :: W) s' x → AccessibleS hf W s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hcP, hheld] at hr; have := hmine r; omega
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩) hx
  have hdel : ∀ {x}, DelAccess s' x → DelAccess s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by rw [hD] at hr; exact hr) hx
  -- what the new writer reaches, the call reached
  have hnew : ∀ {x}, s'.g.OpReach (.writer w) x → CallAccessible hf s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => .inl (by
      have := EdgeWriter.root_parked hr; have := hle r; omega)) hx
  have hopw : ∀ {v x}, v ∈ s.g.writers → s'.g.OpReach (.writer v) x → s.g.OpReach (.writer v) x :=
    fun {v x} _ hx => OwnedReach.frame_eq hH hst' (fun _ hr => hr) hx
  have hmemW : ∀ {v}, v ∈ s.g.writers → v.dst ∈ w.dst :: W → v.dst ∈ W := fun hv h1 => by
    rcases List.mem_cons.mp h1 with e | e
    · exact absurd e (hdsts _ hv)
    · exact e
  have hpr : ∀ {x}, s'.g.PendReach x → s.g.PendReach x ∨ CallAccessible hf s x := fun {x} hx => by
    have h1 : OwnedReach s.g.V.heap s.g.L (fun _ => True)
        (fun r => s.g.PendRoot r ∨ (PendingOp.writer w).Root r) x :=
      OwnedReach.frame_eq hH hst' (fun r hr => by
        rcases hr with hr | hr | ⟨op, hop, hr⟩
        · rw [hpH] at hr
          by_cases h0 : 0 < s.g.pendHeld r
          · exact .inl (.inl h0)
          · exact .inr (.inl (show 0 < w.parked r by omega))
        · exact .inl (.inr (.inl (by rw [hpA] at hr; exact hr)))
        · rw [hpend] at hop
          rcases List.mem_cons.mp hop with rfl | hop
          · exact .inr (.inr (.inr hr.2))
          · exact .inl (.inr (.inr ⟨op, hop, hr⟩))) hx
    rcases OwnedReach.or_roots h1 with h2 | h2
    · exact .inl h2
    · exact .inr (h2.trans_roots fun r hr => .root (.inl (by
        have := EdgeWriter.root_parked hr; have := hle r; omega)))
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf (fun _ => 0) (fun _ => 0) s.g s'.g :=
    .pending hstep.toPendStep fun x v b l hne => absurd (by rw [hpend]; simp) hne
  have hinv' := hE.inv hd.inv hd.deletions
  -- the discipline's accounts after it
  have hcomm : ∀ q, s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s'.g.L.count (.incPending q) ≤ s'.g.held q := fun q => by
    rw [hmH, hpH, hL, hheld]; have := hd.committed q; have := hmine q; omega
  -- the new writer's record
  have hwf : w.WF s'.g :=
    { body := ⟨h, cap, [], by rw [hH]; exact hdst, by simp [hcur], by omega, hsz⟩
      notD := by rw [hD]; exact hnD
      notReserved := fun hr => hnR ((hres _).mp hr)
      noStale := fun z => by rw [hL]; exact hns z
      outNodup := by rw [hout]; exact List.nodup_nil
      out := fun i hi => by rw [hout] at hi; cases hi
      held := by rw [hheld]; exact hheld1
      rc := fun o ho => by rw [hH, hdst] at ho; cases ho; exact hrc
      noNeg := fun x hx => by rw [hL] at hx; exact hneg x hx
      srcClean := fun y hop => by
        obtain ⟨-, -, hz, hs, caps, ys, hys, -⟩ := hsrc y hop
        exact ⟨by rw [hH, hys]; rfl, fun z => by rw [hL]; exact hz z⟩
      fill := fun v hop i hi => by rw [hcur] at hi; omega
      lend := fun i hi => by rw [hout] at hi; cases hi }
  have hwfs : ∀ v ∈ s'.g.writers, v.WF s'.g := fun v hv => by
    rw [hwr] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hwf
    · exact (hd.pendingEdge.wf v hv).congr hH hL hheld hD hmarks
  have hsw : ∀ r i, s'.g.slotWord r i = s.g.slotWord r i := fun r i => by
    unfold GState.slotWord; rw [hH]
  have hpe : PendingEdgesWF hf s' :=
    { ledger := fun r b => by
        have e : s'.g.writerEntries = s.g.writerEntries := by
          unfold GState.writerEntries; rw [hwr]; simp only [hsw, hout, List.flatMap_cons,
            List.map_nil, List.nil_append]
        rw [e, hL]; exact hd.pendingEdge.ledger r b
      dsts := by
        rw [hwr, List.map_cons]
        exact List.nodup_cons.mpr ⟨fun hm => by
          obtain ⟨v, hv, e⟩ := List.mem_map.mp hm; exact hdsts v hv e, hd.pendingEdge.dsts⟩
      wf := hwfs
      hidden := fun v hv => RunState.writer_hidden hcomm hinv'.1 hv (hwfs v hv) }
  refine ⟨hpe, fun hcw' hcl' => ?_⟩
  exact
  { inv := hinv'
    markHeld_le := fun q => by
      rw [hmH, hheld]; have := hd.markHeld_le q; have := hmine q; omega
    committed := hcomm
    present := fun b hQ => by rw [hH]; exact hd.present b hQ
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o hQ ho hn => by
      rw [hH] at ho
      have hr := hd.retained b o hQ ho hn
      have e : s'.g.logHeap = s.g.logHeap := funext fun y => by
        unfold GState.logHeap; rw [GState.getWin_cons hpend rfl, hH]
      unfold StableReach at hr ⊢; rw [e]
      exact OwnedReach.frame_eq rfl hst (fun _ h => h) hr
    owned := fun b o hQ ho hu => by
      rw [hH] at ho
      have := hd.owned b o hQ ho hu
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    staleSource := fun y x hc => by
      rw [hst] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (hvis hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b _ o o' ho ho' => by rw [hH, ho] at ho'; cases ho'; rfl) (fun b _ x => hst b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((hres x).mp hx)
      exact ⟨fun _ hv => h1 (hcr x) (hvis hv), fun _ => h2 (hcr x), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => by rw [hH]; exact hd.reservedLive x ((hres x).mp hx)
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have := hd.reservedPrivate x ((hres x).mp hx)
      exact ⟨fun ho => this.1 (hoth ho), fun ho => this.2 (hdel ho)⟩
    markedShared := fun x hx => by rw [hH]; exact hd.markedShared x ((hmk x).mp hx)
    pendingEdge := hpe
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((hmk x).mp hx)
      exact ⟨fun _ hv => h1 (hcr x) (hcall hv), fun _ => h2 (hcr x), by rw [hD]; exact h3,
        fun ho => h4 (hoth ho)⟩
    callParked := fun q => by rw [GState.callParked_idle fun r hr => hidle r (by rw [← hmarks]; exact hr)]; omega
    callMark := fun r hr hb => by
      rw [hmarks] at hr; rw [hidle r hr] at hb; cases hb
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := PendStep.pendWF hstep.toPendStep hd.pendWF fun x v l he _ => by
      rw [hpend] at he; simp at he
    pendPublic := fun x hx => by
      rcases hpr hx with hx | hx
      · have := hd.pendPublic x hx
        exact ⟨fun hmk' => this.1 ((hmk x).mp hmk'), fun hr => this.2 ((hres x).mp hr)⟩
      · exact ⟨fun hmk' => (hd.markedHidden x ((hmk x).mp hmk')).1 (hcr x) hx,
          fun hr => (hd.reserved x ((hres x).mp hr)).1 (hcr x) hx.visible⟩
    ledgerWF := EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
    winNotQ := fun x v b l hmem hQ => by
      rw [hpend] at hmem
      rcases List.mem_cons.mp hmem with e | hmem
      · cases e
      · exact hd.winNotQ x v b l hmem hQ
    sharedClosed := EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
    threadLocal := fun x o hpre ho hu => by
      rw [hH] at ho
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl (hcall hc)
        · rw [hwr] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact .inl (hnew hr)
          · exact .inr ⟨v, hv, hmemW hv hvW, hopw hv hr⟩
      have := hd.threadLocal x o hpre' ho hu
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    callWin := hcw'
    callLoan := hcl'
    writerStale := fun v hv hvW y hy x hc => by
      rw [hst] at hc; rw [hD]
      rw [hwr] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hd.staleSource y x hc).resolve_right fun hn => hn (hnew hy).visible
      · exact hd.writerStale v hv (hmemW hv hvW) y (hopw hv hy) x hc }

/-- **A writer the call starts keeps the discipline**, its destination
added to the call's writers: the references it parks move from the call's
to the parked ones (`hm`), so every reach relation's roots after it are
among those before it, and what the new writer reaches the call reached;
its record is well formed by the start's premises, its destination hidden
(`RunState.writer_hidden`). -/
theorem DisciplineS.ownStart {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (hstep : PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g)
    (hV : s'.g.V = s.g.V) (hheld : s'.g.held = s.g.held) (hL : s'.g.L = s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks) (hpend : s'.g.pend = .writer w :: s.g.pend)
    {h : ObjHdr} {cap : Nat} (hcur : w.cursor = 0) (hout : w.out = [])
    (hdst : s.g.V.heap w.dst = some (h, .array cap [])) (hrc : h.rc = 1) (hsz : w.size ≤ cap)
    (hnD : w.dst ∉ s.g.D) (hnR : ¬ s.g.Reserved w.dst) (hheld1 : s.g.held w.dst = 1)
    (hns : ∀ z, s.g.L.count (.stale w.dst z) = 0)
    (hneg : ∀ x ∈ s.g.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight)
    (hdsts : ∀ w' ∈ s.g.writers, w'.dst ≠ w.dst)
    (hsrc : ∀ src, w.op = .copy src → src ≠ w.dst ∧ src ∉ s.g.D ∧
      (∀ z, s.g.L.count (.stale src z) = 0) ∧
      ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys.length = w.size ∧ hs.rc ≠ 1)
    (hm : s'.mine = fun q => s.mine q - w.parked q) (hle : ∀ q, w.parked q ≤ s.mine q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hidle : s.g.CallIdle)
    (hnw : s.callWin = none) (hnw' : s'.callWin = none) :
    DisciplineS Q P hf (w.dst :: W) s' :=
  (hd.ownStart_core hstep hV hheld hL hD hdels hraw hresv hmarks hpend hcur hout hdst hrc hsz hnD
      hnR hheld1 hns hneg hdsts hsrc hm hle hmt hht hidle).2
    (fun y hy => by rw [hnw'] at hy; cases hy)
    (hd.callLoan_none hnw fun op hop => by
      rw [hpend] at hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact .inr rfl
      · exact .inl hop)

end OwnStart

theorem List.flatMap_erase_of_nil {α β : Type} [DecidableEq α] {E : α → List β} {w : α} (hw : E w = []) :
    ∀ l : List α, (l.erase w).flatMap E = l.flatMap E
  | [] => rfl
  | y :: l => by
    by_cases e : y = w
    · subst e; simp [hw]
    · rw [List.erase_cons_tail (by simpa using e), List.flatMap_cons, List.flatMap_cons,
        List.flatMap_erase_of_nil hw l]

section OwnFinish

variable {s s' : RunState} {w : EdgeWriter}

/-- `DisciplineS.ownFinish` at an open window (GETWIN-2): the writers' records
after the step hold with no premise on the call's window, and the rest of the
discipline given its window fields after the step. -/
theorem DisciplineS.ownFinish_core {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (hstep : PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g)
    (hV : s'.g.V = s.g.V) (hheld : s'.g.held = s.g.held) (hL : s'.g.L = s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks) (hpend : s'.g.pend = s.g.pend.erase (.writer w))
    (hw : w ∈ s.g.writers) (hW : w.dst ∈ W) (hout : w.out = [])
    (hm : s'.mine = fun q => s.mine q + w.parked q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hidle : s.g.CallIdle)
    :
    PendingEdgesWF hf s' ∧ ((∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
        ∀ v b l, .refGet y v b l ∈ s'.g.pend → s'.CallLoan hf y l) →
      (∀ x v b chain, .refGet x v b (.call chain) ∈ s'.g.pend →
        s'.callWin = some x ∧ s'.CallLoan hf x (.call chain)) →
      DisciplineS Q P hf W s') := by
  have hH : s'.g.V.heap = s.g.V.heap := by rw [hV]
  have hst : ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x) := fun y x => by rw [hL]
  have hst' : ∀ y x, s.g.L.count (.stale y x) = s'.g.L.count (.stale y x) := fun y x => (hst y x).symm
  have hop : PendingOp.writer w ∈ s.g.pend := GState.writer_mem hw
  have hwr : s'.g.writers = s.g.writers.erase w := by
    unfold GState.writers; rw [hpend, PendingOp.writers_erase_writer]
  have hwb : ∀ {v}, v ∈ s'.g.writers → v ∈ s.g.writers := fun hv => by
    rw [hwr] at hv; exact List.mem_of_mem_erase hv
  have hpH : ∀ q, s'.g.pendHeld q + w.parked q = s.g.pendHeld q := fun q => by
    unfold GState.pendHeld; rw [hpend]
    exact List.sum_map_erase (F := fun op => op.parked q) hop
  have hpA : ∀ q, s'.g.pendAcq q = s.g.pendAcq q := fun q => by
    unfold GState.pendAcq; rw [hpend]
    have := List.sum_map_erase (F := fun op => op.acquires q) hop
    simp only [PendingOp.acquires, Nat.add_zero] at this; exact this
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hmarks]
  have hpkH : ∀ q, s'.g.parkedHeld q + w.parked q = s.g.parkedHeld q := fun q => by
    unfold GState.parkedHeld; rw [hmH]; have := hpH q; omega
  have hcP : ∀ q, s'.g.callPark (· ∈ W) q + w.parked q = s.g.callPark (· ∈ W) q :=
    GState.callPark_finish hpend hop hW
  have hres : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by unfold GState.Reserved; rw [hmarks]
  have hmk : ∀ x, s'.g.Marked x ↔ s.g.Marked x := fun x => by unfold GState.Marked; rw [hmarks]
  have hcr : ∀ x, ¬ s.g.CallReserved x := hidle.not_callReserved
  have hwpr : ∀ {x}, s.g.OpReach (.writer w) x → s.g.PendReach x := fun {x} hx =>
    OwnedReach.frame_eq rfl (fun _ _ => rfl) (fun r hr => GState.writerRoot_pendRoot hw hr) hx
  -- the roots after it: the call's, or the writer's
  have hcall : ∀ {x}, CallAccessible hf s' x → CallAccessible hf s x ∨ s.g.OpReach (.writer w) x :=
    fun {x} hx => OwnedReach.or_roots (OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · rw [hm] at hr; simp only at hr
        by_cases h0 : 0 < s.mine r + hf r
        · exact .inl (.inl h0)
        · exact .inr (.inl (show 0 < w.parked r by omega))
      · exact .inl (.inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩)) hx)
  have hvis : ∀ {x}, Visible hf s' x → Visible hf s x ∨ s.g.OpReach (.writer w) x :=
    fun {x} hx => OwnedReach.or_roots (OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, hu, hz⟩, hrD⟩
      · rw [hm] at hr; simp only at hr
        by_cases h0 : 0 < s.mine r + hf r
        · exact .inl (.inl h0)
        · exact .inr (.inl (show 0 < w.parked r by omega))
      · exact .inl (.inr ⟨⟨o, by rw [← hH]; exact ho, hu, hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩,
          by rw [← hD]; exact hrD⟩)) hx)
  have hoth : ∀ {x}, OtherAccessible hf s' x → OtherAccessible hf s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hm, hL, hheld] at hr; simp only at hr; have := hpkH r; omega
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩) hx
  have hacc : ∀ {x}, AccessibleS hf W s' x → AccessibleS hf W s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hm, hheld] at hr; simp only at hr; have := hcP r; omega
      · exact .inr ⟨⟨o, by rw [← hH]; exact ho, h0⟩, by rw [← hD]; exact hrD⟩) hx
  have hdel : ∀ {x}, DelAccess s' x → DelAccess s x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by rw [hD] at hr; exact hr) hx
  have hopw : ∀ {v x}, s'.g.OpReach (.writer v) x → s.g.OpReach (.writer v) x :=
    fun {v x} hx => OwnedReach.frame_eq hH hst' (fun _ hr => hr) hx
  have hpr : ∀ {x}, s'.g.PendReach x → s.g.PendReach x := fun {x} hx =>
    OwnedReach.frame_eq hH hst' (fun r hr => by
      rcases hr with hr | hr | ⟨op, hop', hr⟩
      · exact .inl (by have := hpH r; omega)
      · exact .inr (.inl (by rw [hpA] at hr; exact hr))
      · exact .inr (.inr ⟨op, List.mem_of_mem_erase (by rw [← hpend]; exact hop'), hr⟩)) hx
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf (fun _ => 0) (fun _ => 0) s.g s'.g :=
    .pending hstep.toPendStep fun x v b l hne => absurd (by rw [hpend, List.count_erase]; simp) hne
  have hinv' := hE.inv hd.inv hd.deletions
  have hcomm : ∀ q, s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s'.g.L.count (.incPending q) ≤ s'.g.held q := fun q => by
    rw [hm, hmH, hL, hheld]; simp only; have := hd.committed q; have := hpH q; omega
  have hwfs : ∀ v ∈ s'.g.writers, v.WF s'.g := fun v hv =>
    (hd.pendingEdge.wf v (hwb hv)).congr hH hL hheld hD hmarks
  have hsw : ∀ r i, s'.g.slotWord r i = s.g.slotWord r i := fun r i => by
    unfold GState.slotWord; rw [hH]
  have hpe : PendingEdgesWF hf s' :=
    { ledger := fun r b => by
        have e : s'.g.writerEntries = s.g.writerEntries := by
          unfold GState.writerEntries; rw [hwr]; simp only [hsw]
          exact List.flatMap_erase_of_nil (by rw [hout]; rfl) _
        rw [e, hL]; exact hd.pendingEdge.ledger r b
      dsts := by
        rw [hwr]; exact (List.erase_sublist.map _).nodup hd.pendingEdge.dsts
      wf := hwfs
      hidden := fun v hv => RunState.writer_hidden hcomm hinv'.1 hv (hwfs v hv) }
  refine ⟨hpe, fun hcw' hcl' => ?_⟩
  exact
  { inv := hinv'
    markHeld_le := fun q => by
      rw [hm, hmH, hheld]; simp only; have := hd.committed q; have := hpH q; omega
    committed := hcomm
    present := fun b hQ => by rw [hH]; exact hd.present b hQ
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o hQ ho hn => by
      rw [hH] at ho
      have hr := hd.retained b o hQ ho hn
      have e : s'.g.logHeap = s.g.logHeap := funext fun y => by
        unfold GState.logHeap; rw [GState.getWin_erase hpend rfl, hH]
      unfold StableReach at hr ⊢; rw [e]
      exact OwnedReach.frame_eq rfl hst (fun _ h => h) hr
    owned := fun b o hQ ho hu => by
      rw [hH] at ho
      have := hd.owned b o hQ ho hu
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    staleSource := fun y x hc => by
      rw [hst] at hc
      rw [hD]
      by_cases hyD : y ∈ s.g.D
      · exact .inl hyD
      · refine .inr fun hv => ?_
        rcases hvis hv with hv | hv
        · exact ((hd.staleSource y x hc).resolve_left hyD) hv
        · exact hyD (hd.writerStale w hw hW y hv x hc)
    deletions := GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b _ o o' ho ho' => by rw [hH, ho] at ho'; cases ho'; rfl) (fun b _ x => hst b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((hres x).mp hx)
      exact ⟨fun _ hv => (hvis hv).elim (h1 (hcr x)) fun hr => (hd.pendPublic x (hwpr hr)).2
          ((hres x).mp hx), fun _ => h2 (hcr x), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => by rw [hH]; exact hd.reservedLive x ((hres x).mp hx)
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have := hd.reservedPrivate x ((hres x).mp hx)
      exact ⟨fun ho => this.1 (hoth ho), fun ho => this.2 (hdel ho)⟩
    markedShared := fun x hx => by rw [hH]; exact hd.markedShared x ((hmk x).mp hx)
    pendingEdge := hpe
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((hmk x).mp hx)
      exact ⟨fun _ hv => (hcall hv).elim (h1 (hcr x)) fun hr => (hd.pendPublic x (hwpr hr)).1
          ((hmk x).mp hx), fun _ => h2 (hcr x), by rw [hD]; exact h3, fun ho => h4 (hoth ho)⟩
    callParked := fun q => by
      rw [GState.callParked_idle fun r hr => hidle r (by rw [← hmarks]; exact hr)]; omega
    callMark := fun r hr hb => by
      rw [hmarks] at hr; rw [hidle r hr] at hb; cases hb
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := PendStep.pendWF hstep.toPendStep hd.pendWF fun x v l he _ => by
      have e := congrArg List.length he
      rw [hpend, List.length_erase_of_mem hop] at e
      simp at e
    pendPublic := fun x hx => by
      have := hd.pendPublic x (hpr hx)
      exact ⟨fun hmk' => this.1 ((hmk x).mp hmk'), fun hr => this.2 ((hres x).mp hr)⟩
    ledgerWF := EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
    winNotQ := fun x v b l hmem hQ =>
      hd.winNotQ x v b l (List.mem_of_mem_erase (by rw [← hpend]; exact hmem)) hQ
    sharedClosed := EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
    threadLocal := fun x o hpre ho hu => by
      rw [hH] at ho
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact (hcall hc).imp_right fun hr => ⟨w, hw, hW, hr⟩
        · exact .inr ⟨v, hwb hv, hvW, hopw hr⟩
      have := hd.threadLocal x o hpre' ho hu
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    callWin := hcw'
    callLoan := hcl'
    writerStale := fun v hv hvW y hy x hc => by
      rw [hst] at hc; rw [hD]
      exact hd.writerStale v (hwb hv) hvW y (hopw hy) x hc }

/-- **A writer of the call's finishing keeps the discipline**: the
references it parked come back to the call (`hm`), so what the call
reaches after it, it or the writer reached before, and what the writer
reached is exposed by an operation in flight (`pendPublic`) and with a
`stale` entry being deleted (`writerStale`). -/
theorem DisciplineS.ownFinish {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    (hstep : PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g)
    (hV : s'.g.V = s.g.V) (hheld : s'.g.held = s.g.held) (hL : s'.g.L = s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks) (hpend : s'.g.pend = s.g.pend.erase (.writer w))
    (hw : w ∈ s.g.writers) (hW : w.dst ∈ W) (hout : w.out = [])
    (hm : s'.mine = fun q => s.mine q + w.parked q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (hidle : s.g.CallIdle)
    (hnw : s.callWin = none) (hnw' : s'.callWin = none) :
    DisciplineS Q P hf W s' :=
  (hd.ownFinish_core hstep hV hheld hL hD hdels hraw hresv hmarks hpend hw hW hout hm hmt hht hidle).2
    (fun y hy => by rw [hnw'] at hy; cases hy)
    (hd.callLoan_none hnw fun op hop => by
      rw [hpend] at hop; exact .inl (List.mem_of_mem_erase hop))

end OwnFinish

section OwnStoreReach

/-- An array's references after a store of `a` at its end: one more of `a`
when it is a pointer. -/
theorem ObjBody.refs_count_append {cap : Nat} {xs : List Nat} {a x : Nat} :
    (ObjBody.array cap (xs ++ [a])).refs.count x =
      (ObjBody.array cap xs).refs.count x + if ¬ IsScalar a ∧ a = x then 1 else 0 := by
  simp only [ObjBody.refs, ObjBody.fields, List.filter_append, List.count_append]
  by_cases e : a = x
  · subst e; by_cases hs : IsScalar a <;> simp [hs]
  · by_cases hs : IsScalar a <;> simp [hs, e]

/-- **What a store of `a` at the end of array `d` lets owning edges
reach**, the other objects and the `stale` entries unchanged: what is
reached after was reached before, given that `a`, a pointer, is reached
before whenever `d` is. -/
theorem OwnedReach.append_back {H H' : LeanHeap} {L L' : List InFlight} {P roots : Nat → Prop}
    {d a : Nat} {h : ObjHdr} {cap : Nat} {xs : List Nat}
    (hH : ∀ y, y ≠ d → H' y = H y) (hd : H d = some (h, .array cap xs))
    (hd' : H' d = some (h, .array cap (xs ++ [a])))
    (hL : ∀ y x, L'.count (.stale y x) = L.count (.stale y x))
    (ha : OwnedReach H L P roots d → ¬ IsScalar a → OwnedReach H L P roots a) {x : Nat}
    (hx : OwnedReach H' L' P roots x) : OwnedReach H L P roots x := by
  induction hx with
  | root hr => exact .root hr
  | @edge y x o' _ ho' hlt hP ih =>
    by_cases e : y = d
    · subst e
      rw [hd'] at ho'; cases Option.some.inj ho'
      rw [ObjBody.refs_count_append, hL] at hlt
      by_cases hxa : ¬ IsScalar a ∧ a = x
      · obtain ⟨hs, rfl⟩ := hxa; exact ha ih hs
      · simp only [hxa, ↓reduceIte, Nat.add_zero] at hlt
        exact .edge ih hd hlt hP
    · rw [hH y e] at ho'
      exact .edge ih ho' (by rw [← hL]; exact hlt) hP

/-- Owning reach with no edge lost: each object's references after are as
many as before, or more, and the `stale` entries unchanged. -/
theorem OwnedReach.mono_edges {H H' : LeanHeap} {L L' : List InFlight} {P roots : Nat → Prop}
    (hH : ∀ y o, H y = some o → ∃ o', H' y = some o' ∧ ∀ x, o.2.refs.count x ≤ o'.2.refs.count x)
    (hL : ∀ y x, L'.count (.stale y x) = L.count (.stale y x)) {x : Nat}
    (hx : OwnedReach H L P roots x) : OwnedReach H' L' P roots x := by
  induction hx with
  | root hr => exact .root hr
  | edge _ ho hlt hP ih =>
    obtain ⟨o', ho', hle⟩ := hH _ _ ho
    exact .edge ih ho' (by rw [hL]; exact Nat.lt_of_lt_of_le hlt (hle _)) hP

/-- The store's heap has no edge lost. -/
theorem LeanHeap.append_mono {H H' : LeanHeap} {d a : Nat} {h : ObjHdr} {cap : Nat}
    {xs : List Nat} (hH : ∀ y, y ≠ d → H' y = H y) (hd : H d = some (h, .array cap xs))
    (hd' : H' d = some (h, .array cap (xs ++ [a]))) :
    ∀ y o, H y = some o → ∃ o', H' y = some o' ∧ ∀ x, o.2.refs.count x ≤ o'.2.refs.count x := by
  intro y o hy
  by_cases e : y = d
  · subst e; rw [hd] at hy; cases Option.some.inj hy
    exact ⟨_, hd', fun x => by dsimp only; rw [ObjBody.refs_count_append]; omega⟩
  · exact ⟨o, by rw [hH y e]; exact hy, fun _ => Nat.le_refl _⟩

/-- **The word a writer stores, a pointer, its record reaches**: a copy's
source's slot, by an edge from the source it parks (no `stale` entry,
`EdgeWriter.WF.srcClean`); a fill's value, parked before the first slot
takes it and the destination's first slot after (`EdgeWriter.WF.fill`). -/
theorem EdgeWriter.store_reach {g : GState} {w : EdgeWriter} (hwf : w.WF g) {h : ObjHdr}
    {cap : Nat} {xs : List Nat} {a : Nat} (hdst : g.V.heap w.dst = some (h, .array cap xs))
    (hxs : xs.length = w.cursor)
    (hcopy : ∀ src, w.op = .copy src →
      ∃ hs caps ys, g.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a)
    (hfill : ∀ v, w.op = .fill v → a = v) (hns : ¬ IsScalar a) : g.OpReach (.writer w) a := by
  cases hop : w.op with
  | copy src =>
    obtain ⟨hs, caps, ys, hys, hy⟩ := hcopy src hop
    have hr : (PendingOp.writer w).Root src :=
      .inl (by simp only [PendingOp.parked, EdgeWriter.parked, hop]; split <;> simp)
    refine .edge (.root hr) hys ?_ trivial
    rw [(hwf.srcClean src hop).2 a]
    exact array_refs_count_pos (List.mem_of_getElem? hy) hns
  | fill v =>
    have hav := hfill v hop; subst hav
    rcases Nat.eq_zero_or_pos w.cursor with h0 | h0
    · exact .root (.inl (by simp [PendingOp.parked, EdgeWriter.parked, hop, h0, hns]))
    · have hw0 := hwf.fill a hop 0 h0
      unfold GState.slotWord at hw0
      rw [hdst] at hw0
      simp only [Option.map_some, Option.getD_some, ObjBody.elems] at hw0
      have hx0 : 0 < xs.length := by omega
      have hmem : a ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx0] at hw0
        simp only [Option.getD_some] at hw0
        exact hw0 ▸ List.getElem_mem hx0
      refine .edge (.root (.inl (Nat.lt_of_lt_of_le Nat.zero_lt_one w.parked_dst))) hdst ?_ trivial
      rw [hwf.noStale a]
      exact array_refs_count_pos hmem hns

theorem List.sum_map_subst {α : Type} [DecidableEq α] (F : α → Nat) {x y : α} {δ : Nat}
    (h : F y + δ = F x) :
    ∀ l : List α, ((l.map fun op => if op = x then y else op).map F).sum + l.count x * δ =
      (l.map F).sum
  | [] => by simp
  | z :: l => by
    have ih := List.sum_map_subst F h l
    by_cases e : z = x
    · subst e; simp only [List.map_cons, ↓reduceIte, List.sum_cons, List.count_cons_self,
        Nat.succ_mul]; omega
    · simp only [List.map_cons, e, ↓reduceIte, List.sum_cons, List.count_cons,
        beq_iff_eq, Nat.add_zero]; omega

theorem List.count_mul_le_sum {α : Type} [DecidableEq α] (F : α → Nat) (x : α) :
    ∀ l : List α, l.count x * F x ≤ (l.map F).sum
  | [] => by simp
  | z :: l => by
    have ih := List.count_mul_le_sum F x l
    by_cases e : z = x
    · subst e; simp only [List.map_cons, List.sum_cons, List.count_cons_self, Nat.succ_mul]; omega
    · simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, e, ↓reduceIte,
        Nat.add_zero]; omega

/-- A store moves in at most the fill's argument, parked until the first slot takes it. -/
theorem EdgeWriter.parked_stored {w : EdgeWriter} {a : Nat} (hfill : ∀ v, w.op = .fill v → a = v)
    (q : Nat) : (w.stored a).parked q + (if w.movesIn a && q == a then 1 else 0) = w.parked q := by
  unfold EdgeWriter.parked EdgeWriter.stored EdgeWriter.movesIn
  cases hop : w.op with
  | copy src => simp
  | fill v =>
    have := hfill v hop; subst this
    by_cases h0 : w.cursor = 0 <;> by_cases hs : IsScalar a <;> by_cases e : q = a <;>
      simp [h0, hs, e]

end OwnStoreReach

/-- **No writer reads its slots from a writer's destination**: a copy's
source is parked by its writer, and a destination's one parked reference is
its own writer's (`GState.parked_dst`), whose source it is not. -/
theorem GState.writer_node_ne_dst {g : GState} {w v : EdgeWriter} (hw : .writer w ∈ g.pend)
    (hph : g.pendHeld w.dst ≤ 1) (hv : v ∈ g.writers) {y : Nat} (hy : y ∈ v.nodes) : y ≠ w.dst := by
  intro e; subst e
  obtain ⟨e1, e2⟩ := GState.parked_dst hw hph (GState.writer_mem hv)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (EdgeWriter.parked_node hy))
  cases e1
  unfold EdgeWriter.nodes at hy
  split at hy
  · next src hop =>
    rw [List.mem_singleton] at hy
    simp [PendingOp.parked, EdgeWriter.parked, hop, hy] at e2
  · cases hy

/-- A writer's record is in flight once, its destination's one parked reference its own. -/
theorem GState.writer_count_one {g : GState} {w : EdgeWriter} (hmem : .writer w ∈ g.pend)
    (hph : g.pendHeld w.dst ≤ 1) : g.pend.count (.writer w) = 1 := by
  have h1 : g.pend.count (.writer w) * w.parked w.dst ≤ g.pendHeld w.dst :=
    List.count_mul_le_sum (fun op : PendingOp => op.parked w.dst) (.writer w) g.pend
  have h2 := w.parked_dst
  have h3 := List.count_pos_iff.mpr hmem
  have h4 := Nat.le_mul_of_pos_right (g.pend.count (.writer w)) (show 0 < w.parked w.dst by omega)
  omega

/-- A store's writer moves in what a fill parked before its first slot. -/
theorem GState.callPark_store {g g' : GState} {w : EdgeWriter} {a : Nat} {W : List Nat}
    (hpend : g'.pend = g.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op))
    (hk : g.pend.count (.writer w) = 1) (hW : w.dst ∈ W) (hfill : ∀ v, w.op = .fill v → a = v)
    (q : Nat) :
    g'.callPark (· ∈ W) q + (if w.movesIn a && q == a then 1 else 0) = g.callPark (· ∈ W) q := by
  rw [GState.callPark_eq_sum, GState.callPark_eq_sum, hpend]
  have e : (w.stored a).dst = w.dst := rfl
  have := List.sum_map_subst (fun op : PendingOp => match op with
      | .writer w => if w.dst ∈ W then w.parked q else 0
      | _ => 0) (x := .writer w) (y := .writer (w.stored a))
    (by simp only [e, hW, ↓reduceIte]; exact EdgeWriter.parked_stored hfill q) g.pend
  rw [hk, Nat.one_mul] at this; exact this

section OwnStore

variable {s s' : RunState} {w : EdgeWriter}

/-- `DisciplineS.ownStore` at an open window (GETWIN-2): the writers' records
after the step hold with no premise on the call's window, and the rest of the
discipline given its window fields after the step. -/
theorem DisciplineS.ownStore_core {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    {h : ObjHdr} {cap : Nat} {xs : List Nat} {a : Nat}
    (hstep : PendStepX A (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s.g s'.g)
    (hmem : .writer w ∈ s.g.pend) (hW : w.dst ∈ W)
    (hdst : s.g.V.heap w.dst = some (h, .array cap xs)) (hlen : xs.length = w.cursor)
    (hcopy : ∀ src, w.op = .copy src → w.out = [] ∧
      ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a)
    (hfill : ∀ v, w.op = .fill v → a = v)
    (hV : s'.g.V = { s.g.V with heap := s.g.V.heap.set w.dst (h, .array cap (xs ++ [a])) })
    (hheld : s'.g.held = fun q => s.g.held q - if w.movesIn a && q == a then 1 else 0)
    (hL : s'.g.L = if w.owes a then s.g.L ++ [.edgeInc w.dst a] else s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks)
    (hpend : s'.g.pend = s.g.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op))
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hidle : s.g.CallIdle) :
    PendingEdgesWF hf s' ∧ ((∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
        ∀ v b l, .refGet y v b l ∈ s'.g.pend → s'.CallLoan hf y l) →
      (∀ x v b chain, .refGet x v b (.call chain) ∈ s'.g.pend →
        s'.callWin = some x ∧ s'.CallLoan hf x (.call chain)) →
      DisciplineS Q P hf W s') := by
  have hG := hd.inv.1
  have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
  have hwf := hd.pendingEdge.wf w hwm
  have hheap' : ∀ y, s'.g.V.heap y =
      if y = w.dst then some (h, .array cap (xs ++ [a])) else s.g.V.heap y := fun y => by
    rw [hV]; rfl
  have hHne : ∀ y, y ≠ w.dst → s'.g.V.heap y = s.g.V.heap y := fun y e => by
    simp only [hheap', e, ↓reduceIte]
  have hd' : s'.g.V.heap w.dst = some (h, .array cap (xs ++ [a])) := by simp only [hheap', ↓reduceIte]
  have hhdr : ∀ r o, s'.g.V.heap r = some o → ∃ o₀, s.g.V.heap r = some o₀ ∧ o₀.1 = o.1 :=
    fun r o ho => by
      by_cases e : r = w.dst
      · subst e; rw [hd'] at ho; cases Option.some.inj ho; exact ⟨_, hdst, rfl⟩
      · exact ⟨o, by rw [← hHne r e]; exact ho, rfl⟩
  have hhdr' : ∀ r o₀, s.g.V.heap r = some o₀ → ∃ o, s'.g.V.heap r = some o ∧ o.1 = o₀.1 :=
    fun r o₀ ho => by
      by_cases e : r = w.dst
      · subst e; rw [hdst] at ho; cases Option.some.inj ho; exact ⟨_, hd', rfl⟩
      · exact ⟨o₀, by rw [hHne r e]; exact ho, rfl⟩
  have hsome : ∀ r, (s.g.V.heap r).isSome → (s'.g.V.heap r).isSome := fun r hr => by
    obtain ⟨o₀, ho⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨o, ho', -⟩ := hhdr' r o₀ ho
    rw [ho']; rfl
  have hst : ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x) := fun y x => by
    rw [hL]; split <;> simp
  have hst' : ∀ y x, s.g.L.count (.stale y x) = s'.g.L.count (.stale y x) := fun y x => (hst y x).symm
  have hip : ∀ q, s'.g.L.count (.incPending q) = s.g.L.count (.incPending q) := fun q => by
    rw [hL]; split <;> simp
  -- the writer's record is the one in flight
  have hph1 : s.g.pendHeld w.dst ≤ 1 := by
    have := hd.committed w.dst; have := hwf.held; omega
  have hk : s.g.pend.count (.writer w) = 1 := GState.writer_count_one hmem hph1
  have hc := EdgeWriter.parked_stored hfill
  have hpH : ∀ q, s'.g.pendHeld q + (if w.movesIn a && q == a then 1 else 0) = s.g.pendHeld q :=
    fun q => by
      unfold GState.pendHeld; rw [hpend]
      have := List.sum_map_subst (fun op : PendingOp => op.parked q) (x := .writer w)
        (y := .writer (w.stored a)) (by simp only [PendingOp.parked]; exact hc q) s.g.pend
      rw [hk, Nat.one_mul] at this; exact this
  have hpA : ∀ q, s'.g.pendAcq q = s.g.pendAcq q := fun q => by
    unfold GState.pendAcq; rw [hpend]
    have := List.sum_map_subst (fun op : PendingOp => op.acquires q) (x := .writer w)
      (y := .writer (w.stored a)) (δ := 0) (by simp [PendingOp.acquires]) s.g.pend
    simpa using this
  have hcP : ∀ q, s'.g.callPark (· ∈ W) q + (if w.movesIn a && q == a then 1 else 0) =
      s.g.callPark (· ∈ W) q := GState.callPark_store hpend hk hW hfill
  have hcPw : ∀ q, w.parked q ≤ s.g.callPark (· ∈ W) q := fun q => by
    rw [GState.callPark_eq_sum]
    have := List.count_mul_le_sum (fun op : PendingOp => match op with
        | .writer w => if w.dst ∈ W then w.parked q else 0
        | _ => 0) (.writer w) s.g.pend
    simp only [hk, hW, ↓reduceIte, Nat.one_mul] at this; exact this
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hmarks]
  have hcle : ∀ q, (if w.movesIn a && q == a then 1 else 0) ≤ s.g.pendHeld q := fun q => by
    have := hpH q; omega
  have hheld' : ∀ q, s'.g.held q + (if w.movesIn a && q == a then 1 else 0) = s.g.held q :=
    fun q => by
      rw [hheld]; simp only
      have := hd.committed q; have := hcle q; omega
  have hpkH : ∀ q, s'.g.parkedHeld q + (if w.movesIn a && q == a then 1 else 0) =
      s.g.parkedHeld q := fun q => by
    unfold GState.parkedHeld; rw [hmH]; have := hpH q; omega
  have hres : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by unfold GState.Reserved; rw [hmarks]
  have hmk : ∀ x, s'.g.Marked x ↔ s.g.Marked x := fun x => by unfold GState.Marked; rw [hmarks]
  have hcr : ∀ x, ¬ s.g.CallReserved x := hidle.not_callReserved
  have hhid : ¬ Visible hf s w.dst := hd.pendingEdge.hidden w hwm
  have hrc1 : h.rc = 1 := hwf.rc _ hdst
  -- what the store reaches, back
  have hunr : ∀ {R : Nat → Prop}, ¬ R w.dst →
      ¬ OwnedReach s.g.V.heap s.g.L (fun _ => True) R w.dst := fun hr =>
    OwnedReach.not_of_unowned hr (hwf.unref hG)
  have hback : ∀ {R R' : Nat → Prop}, (∀ r, R' r → R r) →
      (OwnedReach s.g.V.heap s.g.L (fun _ => True) R w.dst → ¬ IsScalar a →
        OwnedReach s.g.V.heap s.g.L (fun _ => True) R a) →
      ∀ {x}, OwnedReach s'.g.V.heap s'.g.L (fun _ => True) R' x →
        OwnedReach s.g.V.heap s.g.L (fun _ => True) R x := fun {_ _} hr ha {x} hx =>
    OwnedReach.append_back hHne hdst hd' hst ha (OwnedReach.frame_eq rfl (fun _ _ => rfl) hr hx)
  have hback0 : ∀ {R R' : Nat → Prop}, (∀ r, R' r → R r) → ¬ R w.dst →
      ∀ {x}, OwnedReach s'.g.V.heap s'.g.L (fun _ => True) R' x →
        OwnedReach s.g.V.heap s.g.L (fun _ => True) R x := fun hr hn =>
    hback hr fun h' => absurd h' (hunr hn)
  have hvis : ∀ {x}, Visible hf s' x → Visible hf s x := fun {x} hx =>
    hback (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, hu, hz⟩, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · obtain ⟨o₀, ho₀, e⟩ := hhdr r o ho
        exact .inr ⟨⟨o₀, ho₀, by rw [e]; exact hu,
          by rw [e]; exact hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩, by rw [← hD]; exact hrD⟩)
      (fun hv => absurd hv hhid) hx
  have hcall : ∀ {x}, CallAccessible hf s' x → CallAccessible hf s x := fun {x} hx =>
    hback (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · obtain ⟨o₀, ho₀, e⟩ := hhdr r o ho
        exact .inr ⟨⟨o₀, ho₀, by rw [e]; exact h0⟩, by rw [← hD]; exact hrD⟩)
      (fun (hv : CallAccessible hf s w.dst) => absurd hv.visible hhid) hx
  have hoth : ∀ {x}, OtherAccessible hf s' x → OtherAccessible hf s x := fun {x} hx =>
    hback0 (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hm, hip] at hr
        have := hpkH r; have := hheld' r; have := hcle r
        have : s.g.pendHeld r ≤ s.g.parkedHeld r := by unfold GState.parkedHeld; omega
        omega
      · obtain ⟨o₀, ho₀, e⟩ := hhdr r o ho
        exact .inr ⟨⟨o₀, ho₀, by rw [e]; exact h0⟩, by rw [← hD]; exact hrD⟩)
      (fun hr => by
        rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
        · have := GState.pendHeld_dst hwm; have := hwf.held
          unfold GState.parkedHeld at hr; omega
        · rw [hdst] at ho; cases Option.some.inj ho; simp [hrc1] at h0) hx
  have hacc : ∀ {x}, AccessibleS hf W s' x → AccessibleS hf W s x := fun {x} hx =>
    hback0 (fun r hr => by
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · refine .inl ?_
        rw [hm] at hr
        have := hcP r; have := hheld' r
        omega
      · obtain ⟨o₀, ho₀, e⟩ := hhdr r o ho
        exact .inr ⟨⟨o₀, ho₀, by rw [e]; exact h0⟩, by rw [← hD]; exact hrD⟩)
      (fun hr => by
        rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
        · have := hcPw w.dst; have := w.parked_dst; have := hwf.held; omega
        · rw [hdst] at ho; cases Option.some.inj ho; simp [hrc1] at h0) hx
  have hdel : ∀ {x}, DelAccess s' x → DelAccess s x := fun {x} hx =>
    hback0 (fun r hr => by rw [hD] at hr; exact hr) hwf.notD hx
  have hwa : ¬ IsScalar a → s.g.OpReach (.writer w) a := fun hs =>
    EdgeWriter.store_reach hwf hdst hlen (fun src hop => (hcopy src hop).2) hfill hs
  have hwpr : ∀ {x}, s.g.OpReach (.writer w) x → s.g.PendReach x := fun {x} hx =>
    OwnedReach.frame_eq rfl (fun _ _ => rfl) (fun r hr => GState.writerRoot_pendRoot hwm hr) hx
  have hnodes : ∀ op : PendingOp,
      (if op = .writer w then .writer (w.stored a) else op).nodes = op.nodes := fun op => by
    split
    · next e => subst e; rfl
    · rfl
  have hlent : ∀ op : PendingOp,
      (if op = .writer w then .writer (w.stored a) else op).callLent = op.callLent := fun op => by
    split
    · next e => subst e; rfl
    · rfl
  have hpr : ∀ {x}, s'.g.PendReach x → s.g.PendReach x := fun {x} hx =>
    hback (fun r hr => by
      rcases hr with hr | hr | ⟨op, hop, hr⟩
      · exact .inl (by have := hpH r; omega)
      · exact .inr (.inl (by rw [hpA] at hr; exact hr))
      · rw [hpend] at hop
        obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop
        exact .inr (.inr ⟨op₀, hop₀, by rw [← hlent op₀]; exact hr.1, by rw [← hnodes op₀]; exact hr.2⟩))
      (fun _ hs => hwpr (hwa hs)) hx
  have hwr' : s'.g.writers = s.g.writers.map fun x => if x = w then w.stored a else x := by
    unfold GState.writers; rw [hpend, PendingOp.writers_map]
  have hopw : ∀ {v'}, v' ∈ s'.g.writers → ∀ {x}, s'.g.OpReach (.writer v') x →
      ∃ v ∈ s.g.writers, v.dst = v'.dst ∧ s.g.OpReach (.writer v) x := fun {v'} hv' {x} hx => by
    rw [hwr'] at hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    by_cases e : v = w
    · subst e
      simp only [↓reduceIte] at hx ⊢
      refine ⟨v, hv, rfl, hback (fun r hr => ?_) (fun _ hs => hwa hs) hx⟩
      rcases hr with hr | hr | hr
      · exact .inl (by have := hc r; simp only [PendingOp.parked] at hr ⊢; omega)
      · exact .inr (.inl hr)
      · exact .inr (.inr hr)
    · simp only [e, ↓reduceIte] at hx ⊢
      refine ⟨v, hv, rfl, hback0 (fun _ hr => hr) (fun hr => e ?_) hx⟩
      have := (GState.parked_dst hmem hph1 (GState.writer_mem hv) (EdgeWriter.root_parked hr)).1
      cases this; rfl
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf
      (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s.g s'.g :=
    .pending hstep.toPendStep fun x v b l hne =>
      absurd (by rw [hpend]; exact count_mapWriter_refGet x v b l s.g.pend) hne
  have hinv' := hE.inv hd.inv hd.deletions
  have hgw : ∀ y, s'.g.getWin y = s.g.getWin y := fun y =>
    GState.getWin_map hpend fun op => by
      split
      · next e => subst e; rfl
      · rfl
  have hlog : ∀ y, y ≠ w.dst → s'.g.logHeap.stable y = s.g.logHeap.stable y := fun y e => by
    unfold LeanHeap.stable GState.logHeap; rw [hgw, hHne y e]
  have hlog0 : s.g.logHeap.stable w.dst = some (h, .array cap xs) := by
    unfold LeanHeap.stable GState.logHeap
    cases s.g.getWin w.dst <;> simp [hdst, ObjBody.refill, ObjBody.stable]
  have hlog1 : s'.g.logHeap.stable w.dst = some (h, .array cap (xs ++ [a])) := by
    unfold LeanHeap.stable GState.logHeap
    rw [hgw]
    cases s.g.getWin w.dst <;> simp [hd', ObjBody.refill, ObjBody.stable]
  have hpe : PendingEdgesWF hf s' := PendStep.pendingEdgesW hstep.toPendStep hd.pendingEdge hm
    (fun q => by
      have := hd.committed q; have := hpH q
      simp only [hip, Nat.sub_self, Nat.zero_min, Nat.add_zero]; omega)
    (fun q => by have := hd.committed q; omega)
    (fun v hv y hy o ho => by
      have e := GState.writer_node_ne_dst hmem hph1 hv hy
      exact ⟨⟨o, by rw [hHne y e]; exact ho, rfl⟩, fun z => hst y z⟩) hG
  refine ⟨hpe, fun hcw' hcl' => ?_⟩
  exact
  { inv := hinv'
    markHeld_le := fun q => by
      rw [hm, hmH]; have := hd.committed q; have := hheld' q; have := hcle q; omega
    committed := fun q => by
      rw [hm, hmH, hip]; have := hd.committed q; have := hheld' q; have := hpH q; omega
    present := fun b hQ => hsome b (hd.present b hQ)
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := fun b o hQ ho hn => by
      obtain ⟨o₀, ho₀, e⟩ := hhdr b o ho
      have hr := hd.retained b o₀ hQ ho₀ (by rw [e]; exact hn)
      exact OwnedReach.mono_edges (LeanHeap.append_mono hlog hlog0 hlog1) hst hr
    owned := fun b o hQ ho hu => by
      obtain ⟨o₀, ho₀, e⟩ := hhdr b o ho
      have := hd.owned b o₀ hQ ho₀ (by rw [e]; exact hu)
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    staleSource := fun y x hc' => by
      rw [hst] at hc'
      rcases hd.staleSource y x hc' with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (hvis hv)
    deletions := GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b hb o o' ho ho' => by
        have e : b ≠ w.dst := fun e => hwf.notD (e ▸ hb)
        rw [hHne b e, ho] at ho'; cases ho'; rfl) (fun b _ x => hst b x)
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((hres x).mp hx)
      exact ⟨fun _ hv => h1 (hcr x) (hvis hv), fun _ => h2 (hcr x), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => hsome x (hd.reservedLive x ((hres x).mp hx))
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have := hd.reservedPrivate x ((hres x).mp hx)
      exact ⟨fun ho => this.1 (hoth ho), fun ho => this.2 (hdel ho)⟩
    markedShared := fun x hx => by
      obtain ⟨o₀, ho₀, hu⟩ := hd.markedShared x ((hmk x).mp hx)
      obtain ⟨o, ho, e⟩ := hhdr' x o₀ ho₀
      exact ⟨o, ho, by rw [e]; exact hu⟩
    pendingEdge := hpe
    markedHidden := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x ((hmk x).mp hx)
      exact ⟨fun _ hv => h1 (hcr x) (hcall hv), fun _ => h2 (hcr x), by rw [hD]; exact h3,
        fun ho => h4 (hoth ho)⟩
    callParked := fun q => by
      rw [GState.callParked_idle fun r hr => hidle r (by rw [← hmarks]; exact hr)]; omega
    callMark := fun r hr hb => by
      rw [hmarks] at hr; rw [hidle r hr] at hb; cases hb
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := PendStep.pendWF hstep.toPendStep hd.pendWF fun x v l he _ => by
      have e := congrArg List.length he
      rw [hpend, List.length_map] at e
      simp at e
    pendPublic := fun x hx => by
      have := hd.pendPublic x (hpr hx)
      exact ⟨fun hmk' => this.1 ((hmk x).mp hmk'), fun hr => this.2 ((hres x).mp hr)⟩
    ledgerWF := EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
    winNotQ := fun x v b l hm' hQ => by
      rw [hpend] at hm'
      obtain ⟨op₀, hop₀, e⟩ := List.mem_map.mp hm'
      by_cases e' : op₀ = .writer w
      · simp only [e', ↓reduceIte] at e; cases e
      · simp only [e', ↓reduceIte] at e; subst e; exact hd.winNotQ x v b l hop₀ hQ
    sharedClosed := EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
    threadLocal := fun x o hpre ho hu => by
      obtain ⟨o₀, ho₀, e⟩ := hhdr x o ho
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc' | ⟨v', hv', hvW, hr⟩
        · exact .inl (hcall hc')
        · obtain ⟨v, hv, ed, hr'⟩ := hopw hv' hr
          exact .inr ⟨v, hv, ed ▸ hvW, hr'⟩
      have := hd.threadLocal x o₀ hpre' ho₀ (by rw [e]; exact hu)
      exact ⟨fun hx => this.1 (hacc hx), fun hx => this.2 (hdel hx)⟩
    callWin := hcw'
    callLoan := hcl'
    writerStale := fun v' hv' hvW y hy x hc' => by
      rw [hst] at hc'; rw [hD]
      obtain ⟨v, hv, ed, hr'⟩ := hopw hv' hy
      exact hd.writerStale v hv (ed ▸ hvW) y hr' x hc' }

/-- **A store of the call's writer keeps the discipline**: the store
appends one word to the destination, a private array no reach relation but
the writer's own and the operations' reaches (`RunState.writer_hidden`,
`EdgeWriter.WF.unref`), and the word, a pointer, is what the writer
reached before (`EdgeWriter.store_reach`); the reference a fill moves in
leaves the threads' and the writer's parked ones alike (`EdgeWriter.parked_stored`),
so every root after it was one before it. -/
theorem DisciplineS.ownStore {P : Nat → Prop} {W : List Nat} (hd : DisciplineS Q P hf W s)
    {h : ObjHdr} {cap : Nat} {xs : List Nat} {a : Nat}
    (hstep : PendStepX A (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s.g s'.g)
    (hmem : .writer w ∈ s.g.pend) (hW : w.dst ∈ W)
    (hdst : s.g.V.heap w.dst = some (h, .array cap xs)) (hlen : xs.length = w.cursor)
    (hcopy : ∀ src, w.op = .copy src → w.out = [] ∧
      ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a)
    (hfill : ∀ v, w.op = .fill v → a = v)
    (hV : s'.g.V = { s.g.V with heap := s.g.V.heap.set w.dst (h, .array cap (xs ++ [a])) })
    (hheld : s'.g.held = fun q => s.g.held q - if w.movesIn a && q == a then 1 else 0)
    (hL : s'.g.L = if w.owes a then s.g.L ++ [.edgeInc w.dst a] else s.g.L) (hD : s'.g.D = s.g.D)
    (hdels : s'.g.dels = s.g.dels) (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmarks : s'.g.marks = s.g.marks)
    (hpend : s'.g.pend = s.g.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op))
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hidle : s.g.CallIdle) (hnw : s.callWin = none) (hnw' : s'.callWin = none) :
    DisciplineS Q P hf W s' :=
  (hd.ownStore_core hstep hmem hW hdst hlen hcopy hfill hV hheld hL hD hdels hraw hresv hmarks hpend
      hm hmt hht hidle).2
    (fun y hy => by rw [hnw'] at hy; cases hy)
    (hd.callLoan_none hnw fun op hop => by
      rw [hpend] at hop
      obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop
      split
      · exact .inr rfl
      · exact .inl hop₀)

end OwnStore

section OwnWriterStep

variable {s s' : RunState}

/-- What the call's writers park depends on the attribution at their destinations alone. -/
theorem GState.callPark_congrP {g : GState} {cw cw' : Nat → Prop} [DecidablePred cw]
    [DecidablePred cw'] (h : ∀ v ∈ g.writers, (cw v.dst ↔ cw' v.dst)) (q : Nat) :
    g.callPark cw q = g.callPark cw' q := by
  unfold GState.callPark
  rw [List.filter_congr (q := fun w => decide (cw' w.dst)) fun w hw => decide_eq_decide.mpr (h w hw)]

/-- A destination in flight before the step is the call's after it as before. -/
theorem GState.mem_callW_old {g g' : GState} {W : List Nat} {d : Nat}
    (hd : d ∈ g.writers.map (·.dst)) : (d ∈ W ∨ d ∈ g.callW W g') ↔ d ∈ W := by
  refine ⟨fun h => h.elim id fun h => ?_, .inl⟩
  unfold GState.callW at h
  simp only [List.mem_filter, decide_eq_true_eq] at h
  exact h.2.resolve_right fun hn => hn hd

theorem GState.mem_callW {g g' : GState} {W : List Nat} {d : Nat} (hd : d ∈ g'.writers.map (·.dst)) :
    d ∈ g.callW W g' ↔ (d ∈ W ∨ d ∉ g.writers.map (·.dst)) := by
  unfold GState.callW
  simp only [List.mem_filter, decide_eq_true_eq, hd, true_and]

/-- `DisciplineS.ownWriter` with no premise on the call's window
(GETWIN-2): the writers' records after the step (`ownStart_core`,
`ownStore_core`, `ownFinish_core`), and the rest of the discipline given
its window fields after the step. -/
theorem DisciplineS.ownWriter_core {P : Nat → Prop} {W : List Nat} {c p : Nat → Nat}
    (hd : DisciplineS Q P hf W s) (step : PendStepX A c p s.g s'.g)
    (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op →
      ∃ w, op = .writer w ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g))
    (consumed : ∀ q, c q + s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q ≤
      s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q + p q)
    (mine : s'.mine = fun q => s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q +
      p q - c q - s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
    PendingEdgesWF hf s' ∧ ((∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
        ∀ v b l, .refGet y v b l ∈ s'.g.pend → s'.CallLoan hf y l) →
      (∀ x v b chain, .refGet x v b (.call chain) ∈ s'.g.pend →
        s'.callWin = some x ∧ s'.CallLoan hf x (.call chain)) →
      DisciplineS Q P hf (s.g.callW W s'.g) s') := by
  have hold : ∀ q, s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
      s.g.callPark (· ∈ W) q :=
    GState.callPark_congrP fun v hv => GState.mem_callW_old (List.mem_map_of_mem hv)
  have hno : ∀ op, (∀ w, op ≠ .writer w) → s'.g.pend.count op = s.g.pend.count op :=
    fun op hop => Classical.byContradiction fun hne => by
      obtain ⟨w, e, -⟩ := own op hne; exact hop w e
  have hmap0 : ∀ (l : List PendingOp) (x y : PendingOp), y ≠ x →
      (l.map fun op => if op = x then y else op).count x = 0 := fun l x y hxy =>
    List.count_eq_zero.mpr fun hm => by
      obtain ⟨b, -, e⟩ := List.mem_map.mp hm
      by_cases hb : b = x
      · simp only [hb, ↓reduceIte] at e; exact hxy e
      · simp only [hb, ↓reduceIte] at e
  have step0 := step
  generalize hg : s.g = g at step
  generalize hg' : s'.g = g' at step
  cases step with
  | @start _ _ w h cap hcur hout hdst _ hrc hsz hnD hnR hheld1 hns hneg hdsts hsrc _ hV hheld hL hD
      hdels hraw hresv hmarks hpend _ _ =>
    subst hg hg'
    have hcw : w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by rw [hpend]; simp)
      cases e; exact hv
    have hwr : s'.g.writers = w :: s.g.writers := by
      unfold GState.writers; rw [hpend]; simp [PendingOp.writer?]
    have hnew : ∀ v ∈ s'.g.writers, ((v.dst ∈ W ∨ v.dst ∈ s.g.callW W s'.g) ↔ v.dst ∈ w.dst :: W) :=
      fun v hv => by
        rw [hwr] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun _ => List.mem_cons_self, fun _ => hcw⟩
        · rw [GState.mem_callW_old (List.mem_map_of_mem hv), List.mem_cons]
          exact ⟨.inr, fun h => h.resolve_left (hdsts v hv)⟩
    have hcp : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s.g.callPark (· ∈ W) q + w.parked q := fun q => by
      rw [GState.callPark_congrP hnew, GState.callPark_start hpend hdsts]
    obtain ⟨hpe1, hd1f⟩ := hd.ownStart_core step0 hV hheld hL hD hdels hraw hresv hmarks hpend hcur hout hdst hrc hsz
      hnD hnR hheld1 hns hneg hdsts hsrc
      (by funext q; rw [mine]; simp only; rw [hold, hcp]; omega)
      (fun q => by have := consumed q; rw [hold, hcp] at this; omega) hmt hht idle
    refine ⟨hpe1, fun hcw' hcl' => ?_⟩
    refine DisciplineS.congrW (fun v hv => ?_) (hd1f hcw' hcl')
    have hvd : v.dst ∈ s'.g.writers.map (·.dst) := List.mem_map_of_mem hv
    rw [GState.mem_callW hvd]
    rw [hwr] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨fun _ => List.mem_cons_self, fun _ => .inr fun hm => ?_⟩
      obtain ⟨v', hv', e⟩ := List.mem_map.mp hm
      exact hdsts v' hv' e
    · rw [List.mem_cons]
      exact ⟨fun h => .inr (h.resolve_right fun hn => hn (List.mem_map_of_mem hv)),
        fun h => .inl (h.resolve_left (hdsts v hv))⟩
  | @store _ _ w h cap xs a hmem _ hdst hlen hcopy hfill _ _ hV hheld hL hD hdels hraw hresv hmarks
      hpend _ _ _ _ _ _ =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr' : s'.g.writers = s.g.writers.map fun x => if x = w then w.stored a else x := by
      unfold GState.writers; rw [hpend, PendingOp.writers_map]
    have hdsts : s'.g.writers.map (·.dst) = s.g.writers.map (·.dst) := by
      rw [hwr', List.map_map]
      refine List.map_congr_left fun x _ => ?_
      by_cases e : x = w
      · subst e; simp only [Function.comp, ↓reduceIte]; rfl
      · simp only [Function.comp, e, ↓reduceIte]
    have hW : w.dst ∈ W := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by
        rw [hpend, hmap0 _ _ _ (fun e => by
          injection e with e; have := congrArg EdgeWriter.cursor e; simp [EdgeWriter.stored] at this)]
        have := List.count_pos_iff.mpr hmem; omega)
      cases e; exact (GState.mem_callW_old (List.mem_map_of_mem hwm)).mp hv
    have hph1 : s.g.pendHeld w.dst ≤ 1 := by
      have := hd.committed w.dst; have := (hd.pendingEdge.wf w hwm).held; omega
    have hk := GState.writer_count_one hmem hph1
    have hnew : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s'.g.callPark (· ∈ W) q :=
      GState.callPark_congrP fun v hv => GState.mem_callW_old (by rw [← hdsts]; exact List.mem_map_of_mem hv)
    have hcp := GState.callPark_store (W := W) hpend hk hW hfill
    obtain ⟨hpe1, hd1f⟩ := hd.ownStore_core step0 hmem hW hdst hlen hcopy hfill hV hheld hL hD hdels hraw hresv hmarks
      hpend (by funext q; rw [mine]; simp only; rw [hold, hnew]; have := hcp q; omega) hmt hht idle
    refine ⟨hpe1, fun hcw' hcl' => ?_⟩
    refine DisciplineS.congrW (fun v hv => ?_) (hd1f hcw' hcl')
    rw [GState.mem_callW (List.mem_map_of_mem hv), ← hdsts]
    exact ⟨fun h => h.resolve_right fun hn => hn (List.mem_map_of_mem hv), .inl⟩
  | @finish _ _ w o hmem _ hout _ _ hV _ hheld hL hD hdels hraw hresv hmarks hpend =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr : s'.g.writers = s.g.writers.erase w := by
      unfold GState.writers; rw [hpend, PendingOp.writers_erase_writer]
    have hwb : ∀ {v}, v ∈ s'.g.writers → v ∈ s.g.writers := fun hv => by
      rw [hwr] at hv; exact List.mem_of_mem_erase hv
    have hW : w.dst ∈ W := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by
        rw [hpend, List.count_erase_self]; have := List.count_pos_iff.mpr hmem; omega)
      cases e; exact (GState.mem_callW_old (List.mem_map_of_mem hwm)).mp hv
    have hnew : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s'.g.callPark (· ∈ W) q :=
      GState.callPark_congrP fun v hv => GState.mem_callW_old (List.mem_map_of_mem (hwb hv))
    have hcp := GState.callPark_finish (W := W) hpend hmem hW
    obtain ⟨hpe1, hd1f⟩ := hd.ownFinish_core step0 hV hheld hL hD hdels hraw hresv hmarks hpend hwm hW hout
      (by funext q; rw [mine]; simp only; rw [hold, hnew]; have := hcp q; omega) hmt hht idle
    refine ⟨hpe1, fun hcw' hcl' => ?_⟩
    refine DisciplineS.congrW (fun v hv => ?_) (hd1f hcw' hcl')
    rw [GState.mem_callW (List.mem_map_of_mem hv)]
    exact ⟨fun h => h.resolve_right fun hn => hn (List.mem_map_of_mem (hwb hv)), .inl⟩
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    subst hg hg'
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v l hmem _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .checked l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    subst hg hg'
    have := hno (.refGet x v .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

end OwnWriterStep

end OwnWriter

section OwnStepSDiscipline

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- **The call's writer step keeps the discipline** (`OwnStepS.writer`), its
index the call's writers after it (`GState.callW`, as `GRunS.Seq.own`): a
start (`DisciplineS.ownStart`), a store (`DisciplineS.ownStore`) or a
finish (`DisciplineS.ownFinish`); its other arms change the count of an
operation that is no writer, which the step's `own` excludes. -/
theorem DisciplineS.ownWriter {P : Nat → Prop} {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (step : PendStepX A c p s.g s'.g)
    (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op →
      ∃ w, op = .writer w ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g))
    (consumed : ∀ q, c q + s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q ≤
      s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q + p q)
    (mine : s'.mine = fun q => s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q +
      p q - c q - s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
    (hnw : s.callWin = none) (hnw' : s'.callWin = none) :
    DisciplineS Q P hf (s.g.callW W s'.g) s' :=
  (hd.ownWriter_core step own consumed mine hmt hht idle).2 (fun y hy => by rw [hnw'] at hy; cases hy)
    (hd.callLoan_none hnw fun op hop => by
      by_cases e : s'.g.pend.count op = s.g.pend.count op
      · exact .inl (List.count_pos_iff.mp (by rw [← e]; exact List.count_pos_iff.mpr hop))
      · obtain ⟨w, rfl, -⟩ := own op e; exact .inr rfl)

/-- A step whose writers have the destinations of those before it keeps the
call's writers. -/
theorem GState.writers_dst_map {g g' : GState} {w w' : EdgeWriter} (hd : w'.dst = w.dst)
    (h : g'.writers = g.writers.map fun v => if v = w then w' else v) :
    ∀ v ∈ g'.writers, v.dst ∈ g.writers.map (·.dst) := fun v hv => by
  rw [h] at hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  by_cases e : u = w
  · subst e; simp only [↓reduceIte, hd]; exact List.mem_map_of_mem hu
  · simp only [e, ↓reduceIte]; exact List.mem_map_of_mem hu

/-- **The discipline reads no byte**: with any bytes in the state's
place, it holds still. -/
theorem DisciplineS.withRd {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) (r : ByteReader) :
    DisciplineS Q P hf W { s with g := { s.g with rd := r } } where
  inv := hd.inv
  markHeld_le := hd.markHeld_le
  committed := hd.committed
  present := hd.present
  notDeleting := hd.notDeleting
  retained := hd.retained
  owned := hd.owned
  staleSource := hd.staleSource
  deletions := ⟨hd.deletions.perm, hd.deletions.active, hd.deletions.queued, hd.deletions.kind,
    hd.deletions.packed⟩
  tokens := hd.tokens
  reserved := hd.reserved
  marked := hd.marked
  reservedLive := hd.reservedLive
  disjoint := hd.disjoint
  reservedPrivate := hd.reservedPrivate
  markedShared := hd.markedShared
  pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, fun w hw =>
    have h := hd.pendingEdge.wf w hw
    ⟨h.body, h.notD, h.notReserved, h.noStale, h.outNodup, h.out, h.held, h.rc, h.noNeg, h.srcClean,
      h.fill, h.lend⟩, hd.pendingEdge.hidden⟩
  markedHidden := hd.markedHidden
  callParked := hd.callParked
  callMark := hd.callMark
  callOne := hd.callOne
  pendWF := ⟨hd.pendWF.ledger, hd.pendWF.lender, hd.pendWF.relNodup, hd.pendWF.delLt, hd.pendWF.markRel⟩
  pendPublic := hd.pendPublic
  ledgerWF := ⟨hd.ledgerWF.bound, hd.ledgerWF.resetNonzero⟩
  winNotQ := hd.winNotQ
  sharedClosed := hd.sharedClosed
  threadLocal := hd.threadLocal
  callWin := hd.callWin
  callLoan := hd.callLoan
  writerStale := hd.writerStale

/-- **`DisciplineP` reads no byte** (the fields of `DisciplineS.withRd`, with
`noCallLoan` in place of the window fields). -/
theorem DisciplineP.withRd {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q P hf s) (r : ByteReader) :
    DisciplineP Q P hf { s with g := { s.g with rd := r } } where
  inv := hd.inv
  markHeld_le := hd.markHeld_le
  committed := hd.committed
  present := hd.present
  notDeleting := hd.notDeleting
  retained := hd.retained
  owned := hd.owned
  staleSource := hd.staleSource
  deletions := ⟨hd.deletions.perm, hd.deletions.active, hd.deletions.queued, hd.deletions.kind,
    hd.deletions.packed⟩
  tokens := hd.tokens
  reserved := hd.reserved
  marked := hd.marked
  reservedLive := hd.reservedLive
  disjoint := hd.disjoint
  reservedPrivate := hd.reservedPrivate
  markedShared := hd.markedShared
  pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, fun w hw =>
    have h := hd.pendingEdge.wf w hw
    ⟨h.body, h.notD, h.notReserved, h.noStale, h.outNodup, h.out, h.held, h.rc, h.noNeg, h.srcClean,
      h.fill, h.lend⟩, hd.pendingEdge.hidden⟩
  markedHidden := hd.markedHidden
  callParked := hd.callParked
  callMark := hd.callMark
  callOne := hd.callOne
  pendWF := ⟨hd.pendWF.ledger, hd.pendWF.lender, hd.pendWF.relNodup, hd.pendWF.delLt, hd.pendWF.markRel⟩
  pendPublic := hd.pendPublic
  ledgerWF := ⟨hd.ledgerWF.bound, hd.ledgerWF.resetNonzero⟩
  winNotQ := hd.winNotQ
  sharedClosed := hd.sharedClosed
  threadLocal := hd.threadLocal
  noCallLoan := hd.noCallLoan

/-- **The discipline reads no window of the call's** (`RunState.callWin`):
it holds at a state with the window replaced (not trusted; a field copy). -/
theorem DisciplineP.setWin {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q P hf s) (cw : Option Nat) :
    DisciplineP Q P hf { s with callWin := cw } where
  inv := hd.inv
  markHeld_le := hd.markHeld_le
  committed := hd.committed
  present := hd.present
  notDeleting := hd.notDeleting
  retained := hd.retained
  owned := hd.owned
  staleSource := hd.staleSource
  deletions := hd.deletions
  tokens := hd.tokens
  reserved := hd.reserved
  marked := hd.marked
  reservedLive := hd.reservedLive
  disjoint := hd.disjoint
  reservedPrivate := hd.reservedPrivate
  markedShared := hd.markedShared
  markedHidden := hd.markedHidden
  callParked := hd.callParked
  callMark := hd.callMark
  callOne := hd.callOne
  pendWF := hd.pendWF
  pendPublic := hd.pendPublic
  ledgerWF := hd.ledgerWF
  winNotQ := hd.winNotQ
  sharedClosed := hd.sharedClosed
  threadLocal := hd.threadLocal
  noCallLoan := hd.noCallLoan
  pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, hd.pendingEdge.wf, hd.pendingEdge.hidden⟩

/-! #### The call's own get (`OwnStepS.get`, GETWIN-2) -/

/-- What owning edges reach after a step whose roots and owning edges are
those before it or lead into `V`: reached before, or from `V`. -/
theorem OwnedReach.back_or_set {H H' : LeanHeap} {L L' : List InFlight} {roots roots' V : Nat → Prop}
    (hr : ∀ r, roots' r → roots r ∨ V r)
    (he : ∀ y z o', H' y = some o' → L'.count (.stale y z) < o'.2.refs.count z →
      (∃ o, H y = some o ∧ L.count (.stale y z) < o.2.refs.count z) ∨ V z)
    {x : Nat} (h : OwnedReach H' L' (fun _ => True) roots' x) :
    OwnedReach H L (fun _ => True) roots x ∨ OwnedReach H L (fun _ => True) V x := by
  induction h with
  | root h => exact (hr _ h).imp .root .root
  | edge _ ho hlt _ ih =>
    rcases he _ _ _ ho hlt with ⟨o, ho', hlt'⟩ | hv
    · exact ih.imp (fun h => .edge h ho' hlt' trivial) (fun h => .edge h ho' hlt' trivial)
    · exact .inr (.root hv)

/-- Nothing is reached from no root. -/
theorem OwnedReach.not_bot {H : LeanHeap} {L : List InFlight} {P : Nat → Prop} {x : Nat} :
    ¬ OwnedReach H L P (fun _ => False) x := fun h => by
  induction h with
  | root h => exact h
  | edge _ _ _ _ ih => exact ih

/-- A step keeping every body keeps what owning edges reach. -/
theorem OwnedReach.frame_snd {H H' : LeanHeap} {L L' : List InFlight} {P roots : Nat → Prop}
    (hs : ∀ y, (H' y).map Prod.snd = (H y).map Prod.snd)
    (hL : ∀ y x, L'.count (.stale y x) = L.count (.stale y x)) {x : Nat}
    (h : OwnedReach H L P roots x) : OwnedReach H' L' P roots x :=
  OwnedReach.frame (fun y o ho => by
    have := hs y; rw [ho] at this
    cases e : H' y with
    | none => rw [e] at this; cases this
    | some o' => rw [e] at this; exact ⟨o', rfl, Option.some.inj this⟩) hL (fun _ h => h) h

/-- **A chain of owning edges is reached from its first object**: each of
its objects and its target. -/
theorem GState.ChainTo.reach_head {g : GState} {chain : List Nat} {a r : Nat} (h : g.ChainTo chain a)
    (hr : chain.head? = some r) :
    (∀ y ∈ chain, OwnedReach g.V.heap g.L (fun _ => True) (· = r) y) ∧
      OwnedReach g.V.heap g.L (fun _ => True) (· = r) a := by
  obtain ⟨-, -, hch, src, hlast, hsrc⟩ := h
  have hown : ∀ {y x}, g.OwnsEdge y x → OwnedReach g.V.heap g.L (fun _ => True) (· = r) y →
      OwnedReach g.V.heap g.L (fun _ => True) (· = r) x := fun ⟨o, ho, hlt⟩ hy =>
    .edge hy ho (by omega) trivial
  have hall : ∀ y ∈ chain, OwnedReach g.V.heap g.L (fun _ => True) (· = r) y :=
    chain_forall (fun h0 => .root (by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hr; exact Option.some.inj hr))
      (fun k hk ih => hown (hch k chain[k] chain[k+1] (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hk)) ih)
  exact ⟨hall, hown hsrc (hall src (List.mem_of_getLast? hlast))⟩

/-- **The call's own window's lender is the call's to reach**
(`RunState.CallLoan`, `Lender.WinOK`): its receiver and its chain's
objects are `CallAccessible`, from the call's or its caller's reference
to the chain's first object (or the receiver), or from a persistent one. -/
theorem RunState.CallLoan.callAccessible {hf : Nat → Nat} {s : RunState} {x : Nat} {l : Lender}
    (hl : s.CallLoan hf x l) (hok : l.WinOK s.g x) (hxD : x ∉ s.g.D) :
    CallAccessible hf s x ∧ ∀ y ∈ l.nodes, CallAccessible hf s y := by
  have hchain : ∀ {chain : List Nat} {r : Nat}, s.g.ChainTo chain x → chain.head? = some r →
      CallAccessible hf s r → CallAccessible hf s x ∧ ∀ y ∈ chain, CallAccessible hf s y :=
    fun hch hr hroot => by
      obtain ⟨h1, h2⟩ := hch.reach_head hr
      exact ⟨h2.trans_roots fun _ e => e ▸ hroot, fun y hy => (h1 y hy).trans_roots fun _ e => e ▸ hroot⟩
  cases l with
  | parked q => exact hl.elim
  | slot ch => exact hl.elim
  | persistent chain =>
    simp only [Lender.WinOK, Lender.OK] at hok
    rcases hok with ⟨hch, r, o, hr, ho, h0⟩ | ⟨e, o, ho, h0⟩ | ⟨_, e, _⟩
    · exact hchain hch hr (.root (.inr ⟨⟨o, ho, h0⟩, hch.2.1 r (List.mem_of_mem_head? hr)⟩))
    · cases e
      exact ⟨.root (.inr ⟨⟨o, ho, h0⟩, hxD⟩), fun y hy => by simp [Lender.nodes] at hy⟩
    · cases e
  | call chain =>
    simp only [Lender.WinOK, Lender.OK] at hok
    rcases hok with hok | ⟨e, -⟩ | ⟨ch, e, hch⟩
    · exact hok.elim
    · cases e
    · cases e
      simp only [RunState.CallLoan] at hl
      rcases hch with rfl | hch
      · exact ⟨.root (.inl (by simpa using hl)), fun y hy => by simp [Lender.nodes] at hy⟩
      · obtain ⟨r, hr⟩ : ∃ r, chain.head? = some r := by
          cases chain with
          | nil => exact absurd rfl hch.1
          | cons r _ => exact ⟨r, rfl⟩
        simp only [hr, Option.getD_some] at hl
        exact hchain hch hr (.root (.inl hl))

/-- `OwnRelDisc`'s `DisciplineS.reach_shared`, here: what owning edges
reach from a shared root off the deletion list, nothing it reaches marked,
is shared and off the deletion list. -/
theorem DisciplineS.reach_sharedW {Q P : Nat → Prop} {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) {a : Nat}
    (ha : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) (haD : a ∉ s.g.D)
    (hm : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x → ¬ s.g.Marked x) {x : Nat}
    (hx : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x) :
    (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ x ∉ s.g.D := by
  induction hx with
  | root h => subst h; exact ⟨ha, haD⟩
  | @edge y x o hy ho hlt _ ih =>
    obtain ⟨⟨oy, hoy, hsy⟩, hyD⟩ := ih
    rw [ho] at hoy; cases hoy
    exact ⟨hd.sharedClosed y o x ho hsy hyD (hm y hy) hlt, (hd.inv.1.owning_live ho hlt).2⟩

/-- **The discipline after a step of the call's get window**, from its
frames: what each reach relation reaches after the step it reached before,
or it is new (`N`: shared, unmarked, unreserved, visible before), or, for
the other threads' reach and what the operations expose, no marking's
(`O`); unshared objects after it were so before it, shared ones stay so;
the other fields given. -/
theorem DisciplineS.ownGetCore {P : Nat → Prop} {W : List Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) {N O : Nat → Prop}
    (hmarks : s'.g.marks = s.g.marks) (hD : s'.g.D = s.g.D)
    (hst : ∀ y z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z))
    (hwr : s'.g.writers = s.g.writers)
    (hmine : ∀ q, s.mine q ≤ s'.mine q) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hN : ∀ y, N y → (∃ o, s.g.V.heap y = some o ∧ isUnshared o.1.rc = false) ∧
      ¬ s.g.Marked y ∧ ¬ s.g.Reserved y ∧ Visible hf s y)
    (hO : ∀ y, O y → ¬ s.g.Marked y ∧ ¬ s.g.Reserved y)
    (hcall : ∀ y, CallAccessible hf s' y → CallAccessible hf s y ∨ N y)
    (hvis : ∀ y, Visible hf s' y → Visible hf s y)
    (hoth : ∀ y, OtherAccessible hf s' y → OtherAccessible hf s y ∨ O y)
    (hacc : ∀ y, AccessibleS hf W s' y → AccessibleS hf W s y ∨ N y)
    (hdel : ∀ y, DelAccess s' y → DelAccess s y ∨ N y)
    (hpr : ∀ y, s'.g.PendReach y → s.g.PendReach y ∨ O y)
    (hopr : ∀ v ∈ s.g.writers, ∀ y, s'.g.OpReach (.writer v) y → s.g.OpReach (.writer v) y ∨ N y)
    (hU : ∀ a o', s'.g.V.heap a = some o' → isUnshared o'.1.rc = true →
      ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = true)
    (hfwd : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧
      (isUnshared o.1.rc = false → isUnshared o'.1.rc = false))
    (inv : s'.g.Inv)
    (markHeld_le : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
    (committed : ∀ q, s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s'.g.L.count (.incPending q) ≤ s'.g.held q)
    (retained : ∀ a o, Q a → s'.g.V.heap a = some o → o.1.rc < 0 → StableReach hf s'.g a)
    (deletions : s'.g.DelShape)
    (pendingEdge : PendingEdgesWF hf s')
    (callMark : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
    (pendWF : s'.g.PendingWF) (ledgerWF : s'.g.LedgerWF)
    (winNotQ : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → Q x → P x)
    (sharedClosed : s'.g.SharedClosed)
    (callWin : ∀ y, s'.callWin = some y → s'.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → s'.CallLoan hf y l)
    (callLoan : ∀ x w b chain, .refGet x w b (.call chain) ∈ s'.g.pend →
      s'.callWin = some x ∧ s'.CallLoan hf x (.call chain)) :
    DisciplineS Q P hf W s' := by
  have hres : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by unfold GState.Reserved; rw [hmarks]
  have hmk : ∀ x, s'.g.Marked x ↔ s.g.Marked x := fun x => by unfold GState.Marked; rw [hmarks]
  have hcr : ∀ x, s'.g.CallReserved x ↔ s.g.CallReserved x := fun x => by
    unfold GState.CallReserved; rw [hmarks]
  have hNu : ∀ a o, s.g.V.heap a = some o → isUnshared o.1.rc = true → ¬ N a := fun a o ho hu hn => by
    obtain ⟨⟨o₁, ho₁, hs⟩, -⟩ := hN a hn
    rw [ho] at ho₁; cases ho₁; rw [hu] at hs; cases hs
  exact
  { inv := inv
    markHeld_le := markHeld_le
    committed := committed
    present := fun b hQ => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present b hQ)
      obtain ⟨o', ho', -⟩ := hfwd b o ho
      rw [ho']; rfl
    notDeleting := fun b hQ => by rw [hD]; exact hd.notDeleting b hQ
    retained := retained
    owned := fun b o' hQ ho' hu => by
      obtain ⟨o, ho, hu0⟩ := hU b o' ho' hu
      have := hd.owned b o hQ ho hu0
      exact ⟨fun hx => (hacc b hx).elim this.1 (hNu b o ho hu0),
        fun hx => (hdel b hx).elim this.2 (hNu b o ho hu0)⟩
    staleSource := fun y x hc => by
      rw [hst] at hc
      rcases hd.staleSource y x hc with hy | hy
      · exact .inl (by rw [hD]; exact hy)
      · exact .inr fun hv => hy (hvis y hv)
    deletions := deletions
    tokens := by rw [hmt, hht, hraw, hresv]; exact hd.tokens
    reserved := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hd.reserved x ((hres x).mp hx)
      exact ⟨fun hc hv => h1 (fun hc' => hc ((hcr x).mpr hc')) (hvis x hv),
        fun hc => h2 fun hc' => hc ((hcr x).mpr hc'), by rw [hD]; exact h3⟩
    marked := by rw [hmarks]; exact hd.marked
    reservedLive := fun x hx => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.reservedLive x ((hres x).mp hx))
      obtain ⟨o', ho', -⟩ := hfwd x o ho
      rw [ho']; rfl
    disjoint := by rw [hmarks]; exact hd.disjoint
    reservedPrivate := fun x hx => by
      have hx0 := (hres x).mp hx
      have := hd.reservedPrivate x hx0
      exact ⟨fun ho => (hoth x ho).elim this.1 fun h => (hO x h).2 hx0,
        fun ho => (hdel x ho).elim this.2 fun h => (hN x h).2.2.1 hx0⟩
    markedShared := fun x hx => by
      obtain ⟨o, ho, hu⟩ := hd.markedShared x ((hmk x).mp hx)
      obtain ⟨o', ho', hu'⟩ := hfwd x o ho
      exact ⟨o', ho', hu' hu⟩
    pendingEdge := pendingEdge
    markedHidden := fun x hx => by
      have hx0 := (hmk x).mp hx
      obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x hx0
      exact ⟨fun hc hv => (hcall x hv).elim (h1 fun hc' => hc ((hcr x).mpr hc'))
          fun h => (hN x h).2.1 hx0,
        fun hc => h2 fun hc' => hc ((hcr x).mpr hc'), by rw [hD]; exact h3,
        fun ho => (hoth x ho).elim h4 fun h => (hO x h).1 hx0⟩
    callParked := fun q => by
      have h1 := hd.callParked q
      have h2 := hmine q
      unfold GState.callParked at h1 ⊢; rw [hmarks]; omega
    callMark := callMark
    callOne := by rw [hmarks]; exact hd.callOne
    pendWF := pendWF
    pendPublic := fun x hx => by
      rcases hpr x hx with hx | hx
      · have := hd.pendPublic x hx
        exact ⟨fun h => this.1 ((hmk x).mp h), fun h => this.2 ((hres x).mp h)⟩
      · exact ⟨fun h => (hO x hx).1 ((hmk x).mp h), fun h => (hO x hx).2 ((hres x).mp h)⟩
    ledgerWF := ledgerWF
    winNotQ := winNotQ
    sharedClosed := sharedClosed
    threadLocal := fun x o' hpre ho' hu => by
      obtain ⟨o, ho, hu0⟩ := hU x o' ho' hu
      have hpre' : CallAccessible hf s x ∨
          ∃ v ∈ s.g.writers, v.dst ∈ W ∧ s.g.OpReach (.writer v) x := by
        rcases hpre with hc | ⟨v, hv, hvW, hr⟩
        · exact .inl ((hcall x hc).resolve_right (hNu x o ho hu0))
        · rw [hwr] at hv
          exact .inr ⟨v, hv, hvW, (hopr v hv x hr).resolve_right (hNu x o ho hu0)⟩
      have := hd.threadLocal x o hpre' ho hu0
      exact ⟨fun hx => (hacc x hx).elim this.1 (hNu x o ho hu0),
        fun hx => (hdel x hx).elim this.2 (hNu x o ho hu0)⟩
    callWin := callWin
    callLoan := callLoan
    writerStale := fun v hv hvW y hy x hc => by
      rw [hwr] at hv; rw [hst] at hc; rw [hD]
      rcases hopr v hv y hy with hy | hy
      · exact hd.writerStale v hv hvW y hy x hc
      · exact (hd.staleSource y x hc).resolve_right fun hn => hn (hN y hy).2.2.2 }

/-- **The call's get window opened keeps the discipline** (`OwnGet`'s
first phase, `PendStepX.getOpen`): the receiver is the call's
(`RunState.CallLoan.callAccessible`), so the word it saved, and what the
word reaches, the call reached, shared (`GState.SharedClosed`) and no
marking's (no marking of the call's, `OwnGet.seqOpen`); the window's
parked word is the one new root (of `AccessibleS`), the receiver's slot
the one edge lost. -/
theorem DisciplineS.ownGetOpen {P : Nat → Prop} {W : List Nat} {s s' : RunState} {x w : Nat}
    {l : Lender} {cg pg : Nat → Nat}
    (hd : DisciplineS Q P hf W s) (hstep : PendStepX A cg pg s.g s'.g)
    (hnw : s.callWin = none) (hnw' : s'.callWin = some x)
    (hpend : s'.g.pend = .refGet x w .open l :: s.g.pend) (hl : s.CallLoan hf x l)
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hnQ : ¬ Q x) (hidle : s.g.CallIdle) :
    DisciplineS Q P hf W s' ∧ s'.g.D = s.g.D ∧ ∀ y, Visible hf s' y → Visible hf s y := by
  obtain ⟨hh, size, hx, hw0, hxs, hxD, ⟨hwok, -, -, -⟩, hnowin, -, hnst, hV, hheld, hL,
    hD, hdels, hraw, hresv, hmarks, -, -, rfl, rfl⟩ := hstep.open_inv hpend
  have hH : s'.g.V.heap = s.g.V.heap.set x (hh, .sealed .ref size [0]) := by rw [hV]
  have hHy : ∀ y, y ≠ x → s'.g.V.heap y = s.g.V.heap y := fun y hy => by
    rw [hH]; simp [LeanHeap.set, hy]
  have hHx : s'.g.V.heap x = some (hh, .sealed .ref size [0]) := by rw [hH]; simp [LeanHeap.set]
  have hhdr : ∀ r o', s'.g.V.heap r = some o' → ∃ o, s.g.V.heap r = some o ∧ o.1 = o'.1 :=
    fun r o' ho' => by
      by_cases e : r = x
      · subst e; rw [hHx] at ho'; cases ho'; exact ⟨_, hx, rfl⟩
      · rw [hHy r e] at ho'; exact ⟨o', ho', rfl⟩
  have hst : ∀ y z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := fun y z => by rw [hL]
  have hwr : s'.g.writers = s.g.writers := by
    unfold GState.writers; rw [hpend, PendingOp.writers_cons]; rfl
  have hp0 : ∀ q, l.parkedAt q = 0 := fun q => by
    cases l with
    | parked => exact hl.elim
    | slot => exact hl.elim
    | persistent => rfl
    | call => rfl
  have hpH : ∀ q, s'.g.pendHeld q = s.g.pendHeld q + if q = w ∧ ¬ IsScalar w then 1 else 0 :=
    fun q => by
      unfold GState.pendHeld; rw [hpend]
      simp only [List.map_cons, List.sum_cons, PendingOp.parked, hp0, reduceCtorEq, ite_false]; omega
  have hwH : ∀ q, s'.g.winHeld q = s.g.winHeld q + if q = w ∧ ¬ IsScalar w then 1 else 0 :=
    fun q => by
      unfold GState.winHeld; rw [hpend]
      simp only [List.map_cons, List.sum_cons, PendingOp.winParked, reduceCtorEq, ite_false]; omega
  have hpA : ∀ q, s'.g.pendAcq q = s.g.pendAcq q := fun q => by
    unfold GState.pendAcq; rw [hpend]; simp [PendingOp.acquires]
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by unfold GState.markHeld; rw [hmarks]
  have hmk : ∀ y, s'.g.Marked y ↔ s.g.Marked y := fun y => by unfold GState.Marked; rw [hmarks]
  have hcP : ∀ q, s'.g.callPark (· ∈ W) q = s.g.callPark (· ∈ W) q := fun q => by
    unfold GState.callPark; rw [hwr]
  -- the receiver is the call's, the word with it
  obtain ⟨hxa, hna⟩ := hl.callAccessible hwok hxD
  have hpub : ∀ y, CallAccessible hf s y → ¬ s.g.Marked y ∧ ¬ s.g.Reserved y := fun y hy =>
    ⟨fun h => (hd.markedHidden y h).1 (hidle.not_callReserved y) hy,
      fun h => (hd.reserved y h).1 (hidle.not_callReserved y) (CallAccessible.visible hy)⟩
  have hxw : ¬ IsScalar w →
      s.g.L.count (.stale x w) < (hh, ObjBody.sealed .ref size [w]).2.refs.count w := fun hs => by
    rw [hnst, ObjBody.ref_refs_count hw0]; simp [hs]
  have hwa : ¬ IsScalar w → CallAccessible hf s w := fun hs => .edge hxa hx (hxw hs) trivial
  have hws : ¬ IsScalar w → ∃ ow, s.g.V.heap w = some ow ∧ isUnshared ow.1.rc = false := fun hs =>
    hd.sharedClosed.ref_word hx hxs hxD (hpub x hxa).1 (hnst w) hw0 hs
  have hwD : ¬ IsScalar w → w ∉ s.g.D := fun hs => (hd.inv.1.owning_live hx (hxw hs)).2
  have hNa : ∀ y, (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) →
      CallAccessible hf s y := fun y ⟨hs, hy⟩ => hy.trans_roots fun _ e => e ▸ hwa hs
  have hVN : ∀ y, OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r => r = w ∧ ¬ IsScalar w) y →
      ¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y := fun y hy => by
    obtain ⟨r, ⟨rfl, hs⟩, hr⟩ := hy.exists_root
    exact ⟨hs, hr⟩
  -- the edges after it are among those before it
  have he : ∀ y z o', s'.g.V.heap y = some o' → s'.g.L.count (.stale y z) < o'.2.refs.count z →
      ∃ o, s.g.V.heap y = some o ∧ s.g.L.count (.stale y z) < o.2.refs.count z :=
    fun y z o' ho' hlt => by
      by_cases e : y = x
      · subst e; rw [hHx] at ho'; cases ho'; simp [ObjBody.refs] at hlt
      · rw [hHy y e] at ho'; rw [hst] at hlt; exact ⟨o', ho', hlt⟩
  have hrc0 : ∀ r, (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) → ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 :=
    fun r ⟨o', ho', h0⟩ => by
      obtain ⟨o, ho, e⟩ := hhdr r o' ho'
      exact ⟨o, ho, by rw [e]; exact h0⟩
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf (fun _ => 0)
      (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) s.g s'.g :=
    .pending hstep.toPendStep fun _ _ _ _ _ h => h
  have hinv' := hE.inv hd.inv hd.deletions
  have hgx : s.g.getWin x = none := by
    unfold GState.getWin; exact List.findSome?_eq_none_iff.2 hnowin
  have hlog : s'.g.logHeap = s.g.logHeap := funext fun y => by
    unfold GState.logHeap
    by_cases e : y = x
    · subst e
      have hg' : s'.g.getWin y = some w := by
        unfold GState.getWin; rw [hpend]; simp [PendingOp.getWord?]
      rw [hg', hgx, hHx, hx]; simp [ObjBody.refill]
    · rw [GState.getWin_cons hpend (by simp [PendingOp.getWord?, Ne.symm e]), hHy y e]
  -- the reach relations after it
  have hcall : ∀ y, CallAccessible hf s' y → CallAccessible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨h0, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · exact .inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hvis : ∀ y, Visible hf s' y → Visible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · obtain ⟨o, ho, e⟩ := hhdr r o' ho'
        exact .inr ⟨⟨o, ho, by rw [e]; exact hu,
          by rw [e]; exact hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hoth : ∀ y, OtherAccessible hf s' y → OtherAccessible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨h0, hrD⟩
      · refine .inl ?_
        simp only [GState.parkedHeld, hmH, hpH, hL, hheld, hm] at hr ⊢
        omega
      · exact .inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hacc : ∀ y, AccessibleS hf W s' y → AccessibleS hf W s y ∨
      (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) := fun y hy =>
    (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w) (fun r hr => by
      rcases hr with hr | ⟨h0, hrD⟩
      · simp only [hcP, hheld, hm] at hr
        by_cases hq : r = w ∧ ¬ IsScalar w
        · exact .inr hq
        · rw [ite_eq_right hq] at hr; exact .inl (.inl (by omega))
      · exact .inl (.inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).imp_right (hVN y)
  have hdel : ∀ y, DelAccess s' y → DelAccess s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by rw [hD] at hr; exact hr))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hpr : ∀ y, s'.g.PendReach y → s.g.PendReach y ∨ CallAccessible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := CallAccessible hf s) (fun r hr => by
      rcases hr with hr | hr | ⟨op, hop, hcl, hr⟩
      · rw [hpH] at hr
        by_cases hq : r = w ∧ ¬ IsScalar w
        · exact .inr (hq.1 ▸ hwa hq.2)
        · rw [ite_eq_right hq] at hr; exact .inl (.inl (by omega))
      · exact .inl (.inr (.inl (by rw [hpA] at hr; exact hr)))
      · rw [hpend] at hop
        rcases List.mem_cons.mp hop with rfl | hop
        · exact .inr (hna r hr)
        · exact .inl (.inr (.inr ⟨op, hop, hcl, hr⟩)))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).imp_right fun h => h.trans_roots fun _ h => h
  have hopr : ∀ v ∈ s.g.writers, ∀ y, s'.g.OpReach (.writer v) y → s.g.OpReach (.writer v) y :=
    fun v _ y hy =>
      (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl hr)
        (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hU : ∀ a o', s'.g.V.heap a = some o' → isUnshared o'.1.rc = true →
      ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = true := fun a o' ho' hu => by
    by_cases e : a = x
    · subst e; rw [hHx] at ho'; cases ho'
      have h1 : isUnshared hh.rc = true := hu
      rw [hxs] at h1; cases h1
    · rw [hHy a e] at ho'; exact ⟨o', ho', hu⟩
  have hfwd : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧
      (isUnshared o.1.rc = false → isUnshared o'.1.rc = false) := fun y o ho => by
    by_cases e : y = x
    · subst e; rw [hx] at ho; cases ho; exact ⟨_, hHx, id⟩
    · exact ⟨o, by rw [hHy y e]; exact ho, id⟩
  have hN : ∀ y, (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) →
      (∃ o, s.g.V.heap y = some o ∧ isUnshared o.1.rc = false) ∧ ¬ s.g.Marked y ∧
        ¬ s.g.Reserved y ∧ Visible hf s y := fun y hy =>
    ⟨(hd.reach_sharedW (hws hy.1) (hwD hy.1) (fun z hz => (hpub z (hNa z ⟨hy.1, hz⟩)).1) hy.2).1,
      (hpub y (hNa y hy)).1, (hpub y (hNa y hy)).2, (hNa y hy).visible⟩
  refine ⟨?_, hD, hvis⟩
  refine hd.ownGetCore
    (N := fun y => ¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y)
    (O := CallAccessible hf s) hmarks hD hst hwr (fun q => Nat.le_of_eq (by rw [hm])) hmt hht hraw
    hresv hN hpub (fun y hy => .inl (hcall y hy)) hvis (fun y hy => .inl (hoth y hy)) hacc
    (fun y hy => .inl (hdel y hy)) hpr (fun v hv y hy => .inl (hopr v hv y hy)) hU hfwd hinv'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q; rw [hmH, hheld, hm]; have := hd.markHeld_le q; simp only; omega
  · intro q; rw [hm, hmH, hpH, hL, hheld]; have := hd.committed q; simp only; omega
  · intro b o hQ ho hn
    have hb : b ≠ x := fun e => hnQ (e ▸ hQ)
    rw [hHy b hb] at ho
    have hr := hd.retained b o hQ ho hn
    unfold StableReach at hr ⊢; rw [hlog]
    exact OwnedReach.frame_eq rfl hst (fun _ h => h) hr
  · exact GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b hb o o' ho ho' => by
        rw [hHy b (fun e => hxD (e ▸ hb)), ho] at ho'; cases ho'; rfl) (fun b _ z => hst b z)
  · have hpe := PendStep.pendingEdgesW (s := s) (s' := { s' with mine := s.mine }) hstep.toPendStep
      hd.pendingEdge rfl (fun q => by
        simp only [hpH, hwH, hL]; have := hd.committed q; omega)
      (fun q => by have := hd.committed q; omega)
      (fun v hv y hy o ho => by
        have hyx : y ≠ x := fun e => by
          subst e
          obtain ⟨-, hh', cap, ys, hys⟩ := hd.pendWF.lender _ (GState.writer_mem hv) y hy
          rw [hx] at hys; cases hys
        exact ⟨⟨o, by rw [hHy y hyx]; exact ho, rfl⟩, fun z => hst y z⟩)
      hd.inv.1
    exact ⟨hpe.ledger, hpe.dsts, hpe.wf, fun v hv hv' =>
      hd.pendingEdge.hidden v (by rw [← hwr]; exact hv) (hvis _ hv')⟩
  · intro r hr hb; rw [hmarks] at hr; rw [hidle r hr] at hb; cases hb
  · exact PendStep.pendWF hstep.toPendStep hd.pendWF fun x' w' l' he hs => by
      rw [hpend] at he
      obtain ⟨e, -⟩ := List.cons.inj he
      cases e; exact hws hs
  · exact EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
  · intro x' v b l' hmem hQ
    rw [hpend] at hmem
    rcases List.mem_cons.mp hmem with e | hmem
    · cases e; exact absurd hQ hnQ
    · exact hd.winNotQ x' v b l' hmem hQ
  · exact EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
  · intro y hy
    rw [hnw'] at hy; cases hy
    have h0 : s.g.winCount x = 0 := List.countP_eq_zero.2 fun op hop => by simp [hnowin op hop]
    refine ⟨by rw [GState.winCount_cons hpend, h0]; simp [PendingOp.getWord?], fun w' b' l' hmem => ?_⟩
    rw [hpend] at hmem
    rcases List.mem_cons.mp hmem with e | hmem
    · cases e; exact hl.mono fun q => Nat.le_of_eq (by rw [hm])
    · have := hnowin _ hmem; simp [PendingOp.getWord?] at this
  · intro x' w' b chain hmem
    rw [hpend] at hmem
    rcases List.mem_cons.mp hmem with e | hmem
    · cases e
      exact ⟨hnw', by simp only [RunState.CallLoan, hm] at hl ⊢; exact hl⟩
    · exact absurd (hd.noCallLoan hnw _ hmem) (by simp [PendingOp.callLent])

/-- One `incPending` entry appended counts at its object alone. -/
theorem InFlight.count_append_incPending (L : List InFlight) (w q : Nat) :
    (L ++ [InFlight.incPending w]).count (InFlight.incPending q) =
      L.count (InFlight.incPending q) + if q = w then 1 else 0 := by
  by_cases h : q = w
  · subst h; simp
  · simp [h]; exact List.count_eq_zero_of_not_mem (by simpa using h)

/-- At a word that is no scalar, its indicator is its object's. -/
theorem ite_word_eq {w : Nat} (hs : ¬ IsScalar w) (q : Nat) :
    (if q = w then (1 : Nat) else 0) = if q = w ∧ ¬ IsScalar w then 1 else 0 := by
  by_cases hq : q = w
  · rw [ite_eq_left hq, ite_eq_left ⟨hq, hs⟩]
  · rw [ite_eq_right hq, ite_eq_right fun h => hq h.1]

/-- **A get window advanced, inverted** (GETWIN-2): a step replacing a
`.refGet x w b l` record in flight by its advance `b'`
(`WinPhase.Advance`) is `PendStepX.getInc`, `getCheck`, `getCommit` or
`getSkip` on it: the heap changes at most the word's count, the word's
references and pending increments move by the phase, the rest is kept. -/
theorem PendStepX.adv_facts {c p : Nat → Nat} {g g' : GState} {x w : Nat} {l : Lender}
    {b b' : WinPhase} (h : PendStepX A c p g g') (hmem : .refGet x w b l ∈ g.pend)
    (hadv : WinPhase.Advance b b')
    (hpend : g'.pend = g.pend.map fun op => if op = .refGet x w b l then .refGet x w b' l else op) :
    (∀ y, g'.V.heap y ≠ g.V.heap y → y = w ∧ ¬ IsScalar w) ∧
    RCMove g.V.heap g'.V.heap (fun _ => False) ∧
    (∀ y o, g.V.heap y = some o → ∃ o', g'.V.heap y = some o') ∧
    (∀ q, g'.held q = g.held q + if b = .open ∧ q = w ∧ ¬ IsScalar w then 1 else 0) ∧
    (∀ q, g'.L.count (.incPending q) + (if b = .checked ∧ q = w ∧ ¬ IsScalar w then 1 else 0) =
      g.L.count (.incPending q) + (if b' = .checked ∧ q = w ∧ ¬ IsScalar w then 1 else 0)) ∧
    (∀ y z, g'.L.count (.stale y z) = g.L.count (.stale y z)) ∧
    g'.D = g.D ∧ g'.dels = g.dels ∧ g'.raw = g.raw ∧ g'.resv = g.resv ∧ g'.marks = g.marks ∧
    c = (fun _ => 0) ∧ p = (fun q => if b = .open ∧ q = w ∧ ¬ IsScalar w then 1 else 0) := by
  have hne : PendingOp.refGet x w b' l ≠ .refGet x w b l := fun e => by
    cases e; rcases hadv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  have hne_set : ∀ (r : Int), ¬ IsScalar w → ∀ y, g.V.heap.setRc w r y ≠ g.V.heap y →
      y = w ∧ ¬ IsScalar w := fun r hs y hy =>
    ⟨Classical.byContradiction fun e => hy (by simp [LeanHeap.setRc, e]), hs⟩
  have hsome_set : ∀ (r : Int) y o, g.V.heap y = some o → ∃ o', g.V.heap.setRc w r y = some o' :=
    fun r y o ho => by
      simp only [LeanHeap.setRc]; split
      · next e => subst e; rw [ho]; exact ⟨_, rfl⟩
      · exact ⟨o, ho⟩
  have hlen := congrArg List.length hpend
  simp only [List.length_map] at hlen
  have hcons : ∀ {op : PendingOp}, g'.pend = op :: g.pend → False := fun e => by
    rw [e] at hlen; simp at hlen
  have herase : ∀ {op : PendingOp}, g'.pend = g.pend.erase op → op ∈ g.pend → False := fun e hm => by
    rw [e, List.length_erase_of_mem hm] at hlen
    have := List.length_pos_of_mem hm; omega
  have hmapW : ∀ {y y' : EdgeWriter},
      g'.pend = g.pend.map (fun e => if e = .writer y then .writer y' else e) → False := fun e => by
    have := (PendingOp.map_replace_eq hmem hne (hpend.symm.trans e)).1; cases this
  cases h
  case getInc x' w' l' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h10)
    cases e1; cases e2
    by_cases hs : IsScalar w
    · obtain ⟨hV, -, hL⟩ := h2 hs
      exact ⟨fun y hy => absurd (by rw [hV]) hy, by rw [hV]; exact RCMove.refl _ _,
        fun y o ho => ⟨o, by rw [hV]; exact ho⟩, fun q => by rw [h4]; simp [hs],
        fun q => by rw [hL]; simp, fun y z => by rw [hL], h5, h6, h7, h8, h9, rfl,
        by funext q; simp [hs]⟩
    · obtain ⟨o, -, ho, -, -, -, hi, hL, -⟩ := h3 hs
      have hmv := hi.rcMove
      obtain ⟨o₁, -, hV, -, -⟩ := hi
      refine ⟨fun y hy => ?_, hmv, fun y o ho => ?_, fun q => by rw [h4]; simp,
        fun q => by rw [hL]; simp [List.count_replicate], fun y z => by rw [hL]; simp [List.count_replicate],
        h5, h6, h7, h8, h9, rfl, by funext q; simp⟩
      · rw [hV] at hy; exact hne_set _ hs y hy
      · rw [hV]; exact hsome_set _ y o ho
  case getCheck x' w' l' o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h17)
    cases e1; cases e2
    exact ⟨fun y hy => absurd (by rw [h8]) hy, by rw [h8]; exact RCMove.refl _ _,
      fun y o ho => ⟨o, by rw [h8]; exact ho⟩,
      fun q => by rw [h10]; simp only [true_and, ite_word_eq ‹¬ IsScalar w›],
      fun q => by rw [h11, InFlight.count_append_incPending, ite_word_eq ‹¬ IsScalar w›]; simp,
      fun y z => by rw [h11]; simp, h12, h13, h14, h15, h16, rfl,
      by funext q; simp only [true_and, ite_word_eq ‹¬ IsScalar w›]⟩
  case getCommit x' w' l' o L₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h18)
    cases e1; cases e2
    have hsc : ¬ IsScalar w := ‹_›
    have hwo : g.V.heap w = some o := ‹_›
    have hneg : o.1.rc < 0 := ‹_›
    have hstk : Layout.rcStuckSt < o.1.rc - 1 := ‹_›
    have hP : g.L.Perm (L₀ ++ [.incPending w]) := ‹_›
    have hL' : g'.L = L₀ := ‹_›
    have hH' : g'.held = g.held := ‹_›
    obtain ⟨o₁, ho₁, hV, -, -⟩ := (‹RcUpdate (fun rc => rc - 1) w g.V g.rd g'.V g'.rd› :)
    obtain rfl : o = o₁ := Option.some.inj (hwo.symm.trans ho₁)
    refine ⟨fun y hy => ?_, ?_, fun y o' ho' => ?_, fun q => by rw [hH']; simp,
      fun q => ?_, fun y z => ?_, ‹g'.D = g.D›, ‹g'.dels = g.dels›, ‹g'.raw = g.raw›,
      ‹g'.resv = g.resv›, ‹g'.marks = g.marks›, rfl, by funext q; simp⟩
    · rw [hV] at hy; exact hne_set _ hsc y hy
    · rw [hV]
      exact RCMove.setRc (r := o.1.rc - 1) hwo
        (fun _ => ⟨by omega, .inr (by omega), fun _ => by omega⟩) fun h0 => by omega
    · rw [hV]; exact hsome_set _ y o' ho'
    · rw [hL', hP.count_eq, InFlight.count_append_incPending, ite_word_eq hsc]; simp
    · rw [hL', hP.count_eq]; simp
  case getSkip x' w' l' o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h16)
    cases e1; cases e2
    exact ⟨fun y hy => absurd (by rw [h7]) hy, by rw [h7]; exact RCMove.refl _ _,
      fun y o ho => ⟨o, by rw [h7]; exact ho⟩, fun q => by rw [h9]; simp only [true_and, ite_word_eq ‹¬ IsScalar w›],
      fun q => by rw [h10]; simp, fun y z => by rw [h10]; simp, h11, h12, h13, h14, h15, rfl,
      by funext q; simp only [true_and, ite_word_eq ‹¬ IsScalar w›]⟩
  all_goals exfalso
  all_goals first
    | exact hcons ‹_›
    | exact herase ‹_› ‹_›
    | exact hmapW ‹_›

/-- An indicator of a conjunction whose second part fails is zero. -/
theorem ite_and_off {p c : Prop} {inst : Decidable (p ∧ c)} (hc : ¬ c) {n : Nat} :
    @ite Nat (p ∧ c) inst n 0 = 0 :=
  ite_eq_right fun h => hc h.2

/-- An advance moves a window's parked references to its word by the
increment's, once `incd`. -/
theorem PendingOp.parked_adv {x w : Nat} {l : Lender} {ph ph' : WinPhase}
    (h : WinPhase.Advance ph ph') (q : Nat) :
    (PendingOp.refGet x w ph' l).parked q = (PendingOp.refGet x w ph l).parked q +
      if ph' = .incd ∧ q = w ∧ ¬ IsScalar w then 1 else 0 := by
  simp only [PendingOp.parked]
  by_cases hq : q = w ∧ ¬ IsScalar w
  · rw [ite_eq_left hq, ite_eq_left hq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq] <;> omega
  · rw [ite_eq_right hq, ite_eq_right hq, ite_and_off hq]

/-- `PendingOp.parked_adv` for the window's word part alone. -/
theorem PendingOp.winParked_adv {x w : Nat} {l : Lender} {ph ph' : WinPhase}
    (h : WinPhase.Advance ph ph') (q : Nat) :
    (PendingOp.refGet x w ph' l).winParked q = (PendingOp.refGet x w ph l).winParked q +
      if ph' = .incd ∧ q = w ∧ ¬ IsScalar w then 1 else 0 := by
  simp only [PendingOp.winParked]
  by_cases hq : q = w ∧ ¬ IsScalar w
  · rw [ite_eq_left hq, ite_eq_left hq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq] <;> omega
  · rw [ite_eq_right hq, ite_eq_right hq, ite_and_off hq]

/-- Retention's heap keeps its bodies through a step keeping every body
and every window's word. -/
theorem GState.logHeap_snd {g g' : GState} (hw : ∀ y, g'.getWin y = g.getWin y)
    (hs : ∀ y, (g'.V.heap y).map Prod.snd = (g.V.heap y).map Prod.snd) (y : Nat) :
    (g'.logHeap y).map Prod.snd = (g.logHeap y).map Prod.snd := by
  unfold GState.logHeap; rw [hw y]
  cases g.getWin y with
  | none => exact hs y
  | some v =>
    have := congrArg (Option.map (ObjBody.refill v)) (hs y)
    simpa only [Option.map_map, Function.comp_def] using this

/-- The stable slots of heaps with the same bodies are the same. -/
theorem LeanHeap.stable_snd {H H' : LeanHeap} (hs : ∀ y, (H' y).map Prod.snd = (H y).map Prod.snd)
    (y : Nat) : (H'.stable y).map Prod.snd = (H.stable y).map Prod.snd := by
  have := congrArg (Option.map ObjBody.stable) (hs y)
  simpa only [LeanHeap.stable, Option.map_map, Function.comp_def] using this

/-- **The call's get window advanced keeps the discipline** (`OwnGet`'s
second phase: `getInc`, `getCheck`, `getCommit`, `getSkip` on the call's
record): bodies kept, the word's count alone moving, its references, its
parked ones and its pending increment balanced (`PendStepX.adv_facts`);
the word is already a root of each reach relation (parked by the window,
shared and unmarked: `PendingOp.OK`, `pendPublic`), so nothing new is
reached. -/
theorem DisciplineS.ownGetAdv {P : Nat → Prop} {W : List Nat} {s s' : RunState} {x w : Nat}
    {l : Lender} {b b' : WinPhase} {cg pg : Nat → Nat}
    (hd : DisciplineS Q P hf W s) (hstep : PendStepX A cg pg s.g s'.g)
    (hcw : s.callWin = some x) (hcw' : s'.callWin = some x)
    (hmem : .refGet x w b l ∈ s.g.pend) (hadv : WinPhase.Advance b b')
    (hpend : s'.g.pend = s.g.pend.map fun op => if op = .refGet x w b l then .refGet x w b' l else op)
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok) :
    DisciplineS Q P hf W s' ∧ s'.g.D = s.g.D ∧ ∀ y, Visible hf s' y → Visible hf s y := by
  obtain ⟨hHne, hmv, hsome, hheld, hinc, hst, hD, hdels, hraw, hresv, hmarks, rfl, rfl⟩ :=
    hstep.adv_facts hmem hadv hpend
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf (fun _ => 0)
      (fun q => if b = .open ∧ q = w ∧ ¬ IsScalar w then 1 else 0) s.g s'.g :=
    .pending hstep.toPendStep fun _ _ _ _ _ h => h
  have hinv' := hE.inv hd.inv hd.deletions
  obtain ⟨-, -, -, hwc, hwsh, -⟩ := hd.pendWF.lender _ hmem
  have h1 : s.g.pend.count (.refGet x w b l) = 1 := GState.count_refGet hmem hwc
  have hwr : s'.g.writers = s.g.writers := by
    unfold GState.writers; rw [hpend, PendingOp.writers_map_refGet]
  have hrep : ∀ F : PendingOp → Nat, (s'.g.pend.map F).sum + F (.refGet x w b l) =
      (s.g.pend.map F).sum + F (.refGet x w b' l) := fun F => by
    have := List.sum_map_replace_count s.g.pend (.refGet x w b l) (.refGet x w b' l) F
    rw [h1, Nat.one_mul, Nat.one_mul] at this
    rw [hpend, List.map_map]; exact this
  have hpH : ∀ q, s'.g.pendHeld q = s.g.pendHeld q +
      if b' = .incd ∧ q = w ∧ ¬ IsScalar w then 1 else 0 := fun q => by
    have h2 := hrep fun op => op.parked q
    rw [PendingOp.parked_adv hadv q] at h2
    unfold GState.pendHeld; omega
  have hwH : ∀ q, s'.g.winHeld q = s.g.winHeld q +
      if b' = .incd ∧ q = w ∧ ¬ IsScalar w then 1 else 0 := fun q => by
    have h2 := hrep fun op => op.winParked q
    rw [PendingOp.winParked_adv hadv q] at h2
    unfold GState.winHeld; omega
  have hpA : ∀ q, s'.g.pendAcq q + (if b = .checked ∧ q = w ∧ ¬ IsScalar w then 1 else 0) =
      s.g.pendAcq q + (if b' = .checked ∧ q = w ∧ ¬ IsScalar w then 1 else 0) := fun q => by
    have h2 := hrep fun op => op.acquires q
    unfold GState.pendAcq; exact h2
  have hbal : ∀ q, s'.g.held q + s.g.pendHeld q + s.g.L.count (.incPending q) =
      s.g.held q + s'.g.pendHeld q + s'.g.L.count (.incPending q) := fun q => by
    have a1 := hheld q; have a2 := hpH q; have a3 := hinc q
    rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at a1 a2 a3 <;> omega
  have hoff : ∀ q, ¬ (q = w ∧ ¬ IsScalar w) → s'.g.held q = s.g.held q ∧
      s'.g.pendHeld q = s.g.pendHeld q ∧ s'.g.pendAcq q = s.g.pendAcq q := fun q hq => by
    have a1 := hheld q; have a2 := hpH q; have a4 := hpA q
    rw [ite_and_off hq] at a1 a2
    rw [ite_and_off hq, ite_and_off hq] at a4
    omega
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by unfold GState.markHeld; rw [hmarks]
  have hmk : ∀ y, s'.g.Marked y ↔ s.g.Marked y := fun y => by unfold GState.Marked; rw [hmarks]
  have hcP : ∀ q, s'.g.callPark (· ∈ W) q = s.g.callPark (· ∈ W) q := fun q => by
    unfold GState.callPark; rw [hwr]
  -- the heap after it: the same bodies
  have hback : ∀ y o', s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o'.2 = o.2 :=
    fun y o' ho' => by
      cases e : s.g.V.heap y with
      | none => rw [hmv.1 y e id] at ho'; cases ho'
      | some o => exact ⟨o, rfl, by rw [(hmv.2.2 y o o' e ho').1]⟩
  have hfwdb : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 :=
    fun y o ho => by
      obtain ⟨o', ho'⟩ := hsome y o ho
      exact ⟨o', ho', by rw [(hmv.2.2 y o o' ho ho').1]⟩
  have hHs : ∀ y, (s'.g.V.heap y).map Prod.snd = (s.g.V.heap y).map Prod.snd := fun y => by
    cases e : s.g.V.heap y with
    | none => rw [hmv.1 y e id]
    | some o => obtain ⟨o', e', h2⟩ := hfwdb y o e; rw [e']; simp [h2]
  have he : ∀ y z o', s'.g.V.heap y = some o' → s'.g.L.count (.stale y z) < o'.2.refs.count z →
      ∃ o, s.g.V.heap y = some o ∧ s.g.L.count (.stale y z) < o.2.refs.count z :=
    fun y z o' ho' hlt => by
      obtain ⟨o, ho, e⟩ := hback y o' ho'
      exact ⟨o, ho, by rw [← e, ← hst]; exact hlt⟩
  have hrc0 : ∀ r, (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) →
      ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 := fun r ⟨o', ho', h0⟩ =>
    ⟨o', PendStep.persistent_back hstep.toPendStep
      (GState.winCount_map hpend fun op => PendingOp.getWord_getMap x w r l op) ho' h0, h0⟩
  -- the word: parked, shared, unmarked, live
  have hwP : ¬ IsScalar w → 1 ≤ s.g.pendHeld w := GState.pendHeld_windowWord hmem
  have hwpub : ¬ IsScalar w → ¬ s.g.Marked w ∧ ¬ s.g.Reserved w := fun hs =>
    hd.pendPublic w (.root (.inl (hwP hs)))
  have hwD : ¬ IsScalar w → w ∉ s.g.D := fun hs =>
    (hd.inv.1.held_live (a := w) (by have := hd.committed w; have := hwP hs; omega)).1
  have hAw : ¬ IsScalar w → s.mine w + s.g.callPark (· ∈ W) w + hf w < s.g.held w := fun hs => by
    have a := GState.callPark_add_parked_le (W := W) hmem (fun _ e => by cases e) w
    have b2 : 1 ≤ (PendingOp.refGet x w b l).parked w := by
      show 1 ≤ l.parkedAt w + if w = w ∧ ¬ IsScalar w then (if b = .incd then 2 else 1) else 0
      rw [ite_eq_left (show w = w ∧ ¬ IsScalar w from ⟨rfl, hs⟩)]; split <;> omega
    have := hd.committed w; omega
  -- the reach relations after it
  have hcall : ∀ y, CallAccessible hf s' y → CallAccessible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨h0, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · exact .inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hvis : ∀ y, Visible hf s' y → Visible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
      · exact .inl (by rw [hm] at hr; exact hr)
      · by_cases e : s'.g.V.heap r = s.g.V.heap r
        · rw [e] at ho'
          exact .inr ⟨⟨o', ho', hu, hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩,
            by rw [← hD]; exact hrD⟩
        · obtain ⟨rfl, hs⟩ := hHne r e
          obtain ⟨ow, hw, hwu⟩ := hwsh hs
          exact .inr ⟨⟨ow, hw, hwu, .inr (hwpub hs).1⟩, hwD hs⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hoth : ∀ y, OtherAccessible hf s' y → OtherAccessible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨h0, hrD⟩
      · refine .inl ?_
        simp only [GState.parkedHeld, hmH, hm] at hr ⊢
        have := hbal r; omega
      · exact .inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hacc : ∀ y, AccessibleS hf W s' y → AccessibleS hf W s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | ⟨h0, hrD⟩
      · refine .inl ?_
        by_cases hq : r = w ∧ ¬ IsScalar w
        · obtain ⟨rfl, hs⟩ := hq; exact hAw hs
        · rw [hcP, hm, (hoff r hq).1] at hr; exact hr
      · exact .inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hdel : ∀ y, DelAccess s' y → DelAccess s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by rw [hD] at hr; exact hr))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hpr : ∀ y, s'.g.PendReach y → s.g.PendReach y := fun y hy =>
    (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl (by
      rcases hr with hr | hr | ⟨op, hop, hcl, hr⟩
      · by_cases hq : r = w ∧ ¬ IsScalar w
        · obtain ⟨rfl, hs⟩ := hq; exact .inl (hwP hs)
        · rw [(hoff r hq).2.1] at hr; exact .inl hr
      · by_cases hq : r = w ∧ ¬ IsScalar w
        · obtain ⟨rfl, hs⟩ := hq; exact .inl (hwP hs)
        · rw [(hoff r hq).2.2] at hr; exact .inr (.inl hr)
      · rw [hpend] at hop
        obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop
        by_cases e : op₀ = .refGet x w b l
        · rw [ite_eq_left e] at hcl hr
          exact .inr (.inr ⟨_, hmem, by revert hcl; cases l <;> exact id, hr⟩)
        · rw [ite_eq_right e] at hcl hr
          exact .inr (.inr ⟨op₀, hop₀, hcl, hr⟩)))
      (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hopr : ∀ v ∈ s.g.writers, ∀ y, s'.g.OpReach (.writer v) y → s.g.OpReach (.writer v) y :=
    fun v _ y hy =>
      (OwnedReach.back_or_set (V := fun _ => False) (fun r hr => .inl hr)
        (fun y z o' ho' hlt => .inl (he y z o' ho' hlt)) hy).resolve_right OwnedReach.not_bot
  have hU : ∀ a o', s'.g.V.heap a = some o' → isUnshared o'.1.rc = true →
      ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = true := fun a o' ho' hu => by
    by_cases e : s'.g.V.heap a = s.g.V.heap a
    · rw [e] at ho'; exact ⟨o', ho', hu⟩
    · obtain ⟨rfl, hs⟩ := hHne a e
      obtain ⟨ow, hw, hwu⟩ := hwsh hs
      have := EnvStepP.shared_fwd hE hw ho' hwu
      rw [this] at hu; cases hu
  have hfwd : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧
      (isUnshared o.1.rc = false → isUnshared o'.1.rc = false) := fun y o ho => by
    obtain ⟨o', ho'⟩ := hsome y o ho
    exact ⟨o', ho', fun hu => EnvStepP.shared_fwd hE ho ho' hu⟩
  have hgw : ∀ y, s'.g.getWin y = s.g.getWin y := fun y =>
    GState.getWin_map hpend fun op => PendingOp.getWord_getMap x w y l op
  refine ⟨?_, hD, hvis⟩
  refine hd.ownGetCore (N := fun _ => False) (O := fun _ => False) hmarks hD hst hwr
    (fun q => Nat.le_of_eq (by rw [hm])) hmt hht hraw hresv (fun _ h => h.elim) (fun _ h => h.elim)
    (fun y hy => .inl (hcall y hy)) hvis (fun y hy => .inl (hoth y hy)) (fun y hy => .inl (hacc y hy))
    (fun y hy => .inl (hdel y hy)) (fun y hy => .inl (hpr y hy)) (fun v hv y hy => .inl (hopr v hv y hy))
    hU hfwd hinv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q; rw [hmH, hm]; have := hd.markHeld_le q; have := hheld q; omega
  · intro q; rw [hm, hmH]; have := hd.committed q; have := hbal q; omega
  · intro a o' hQ ho' hn
    obtain ⟨o, ho, -⟩ := hback a o' ho'
    have hn0 : o.1.rc < 0 := by
      by_cases e : s'.g.V.heap a = s.g.V.heap a
      · rw [e, ho] at ho'; cases ho'; exact hn
      · obtain ⟨rfl, hs⟩ := hHne a e
        obtain ⟨ow, hw, hwu⟩ := hwsh hs
        have e2 : o = ow := Option.some.inj (ho.symm.trans hw)
        rw [e2]
        have hle : ow.1.rc ≤ 0 := by simp [isUnshared] at hwu; omega
        rcases Int.lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (hmv.2.1 _ ow hw h) e
    have hr := hd.retained a o hQ ho hn0
    unfold StableReach at hr ⊢
    exact OwnedReach.frame_snd (LeanHeap.stable_snd (GState.logHeap_snd hgw hHs)) hst hr
  · exact GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b _ o o' ho ho' => by rw [(hmv.2.2 b o o' ho ho').1]) (fun b _ z => hst b z)
  · have hpe := PendStep.pendingEdgesW (s := s) (s' := { s' with mine := s.mine }) hstep.toPendStep
      hd.pendingEdge rfl (fun q => by
        have a1 := hpH q; have a2 := hwH q; have a3 := hinc q; have := hd.committed q
        rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at a1 a2 a3 ⊢ <;> omega)
      (fun q => by have := hd.committed q; omega)
      (fun v hv y hy o ho => ⟨hfwdb y o ho, fun z => hst y z⟩)
      hd.inv.1
    exact ⟨hpe.ledger, hpe.dsts, hpe.wf, fun v hv hv' =>
      hd.pendingEdge.hidden v (by rw [← hwr]; exact hv) (hvis _ hv')⟩
  · intro r hr hb
    rw [hmarks] at hr
    obtain ⟨h1', h2'⟩ := hd.callMark r hr hb
    exact ⟨h1', fun z hz => OwnedReach.frame (fun y o ho => hfwdb y o ho) hst (fun _ h => h) (h2' z hz)⟩
  · exact PendStep.pendWF hstep.toPendStep hd.pendWF fun x' w' l' he _ =>
      absurd (congrArg List.length (hpend.symm.trans he)) (by simp)
  · exact EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
  · intro x' v b'' l' hmem' hQ
    rw [hpend] at hmem'
    obtain ⟨op₀, hop₀, e⟩ := List.mem_map.mp hmem'
    by_cases e0 : op₀ = .refGet x w b l
    · rw [ite_eq_left e0] at e; cases e; exact hd.winNotQ _ _ _ _ hmem hQ
    · rw [ite_eq_right e0] at e; subst e; exact hd.winNotQ _ _ _ _ hop₀ hQ
  · exact EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
  · intro y hy
    rw [hcw'] at hy; cases hy
    have hc1 : s'.g.winCount x = 1 := by
      rw [GState.winCount_map hpend fun op => PendingOp.getWord_getMap x w x l op]
      exact (hd.callWin x hcw).1
    refine ⟨hc1, fun w' b'' l' hmem' => ?_⟩
    have hmono : ∀ q, s.mine q ≤ s'.mine q := fun q => Nat.le_of_eq (by rw [hm])
    rw [hpend] at hmem'
    obtain ⟨op₀, hop₀, e⟩ := List.mem_map.mp hmem'
    by_cases e0 : op₀ = .refGet x w b l
    · rw [ite_eq_left e0] at e; rw [e0] at hop₀
      cases e
      exact ((hd.callWin x hcw).2 _ _ _ hop₀).mono hmono
    · rw [ite_eq_right e0] at e; subst e
      exact ((hd.callWin x hcw).2 _ _ _ hop₀).mono hmono
  · intro x' w' b'' ch hmem'
    rw [hpend] at hmem'
    obtain ⟨op₀, hop₀, e⟩ := List.mem_map.mp hmem'
    by_cases e0 : op₀ = .refGet x w b l
    · rw [ite_eq_left e0] at e; rw [e0] at hop₀
      cases e
      obtain ⟨-, hl⟩ := hd.callLoan _ _ _ _ hop₀
      exact ⟨hcw', by simp only [RunState.CallLoan, hm] at hl ⊢; exact hl⟩
    · rw [ite_eq_right e0] at e; subst e
      obtain ⟨e1, hl⟩ := hd.callLoan _ _ _ _ hop₀
      exact ⟨by rw [hcw']; rw [hcw] at e1; exact e1,
        by simp only [RunState.CallLoan, hm] at hl ⊢; exact hl⟩

/-- **The call's get window closed keeps the discipline** (`OwnGet`'s
third phase, `PendStepX.getClose`): the word goes back to the receiver's
slot, the one new edge, and the increment's reference to the call
(`resultRefs`), its one new root. The word is parked by the window
(`GState.PendRoot`), shared, unmarked and live (`getClose`'s premises,
`pendPublic`), so what it reaches is visible, public and shared; the
lender's parked references, released to their thread, root nothing the
operations in flight did not (`GState.PendReach`). -/
theorem DisciplineS.ownGetClose {P : Nat → Prop} {W : List Nat} {s s' : RunState} {x w : Nat}
    {l : Lender} {cg pg : Nat → Nat}
    (hd : DisciplineS Q P hf W s) (hstep : PendStepX A cg pg s.g s'.g)
    (hcw : s.callWin = some x) (hcw' : s'.callWin = none)
    (hmem : .refGet x w .incd l ∈ s.g.pend)
    (hpend : s'.g.pend = s.g.pend.erase (.refGet x w .incd l))
    (hm : s'.mine = fun q => s.mine q + resultRefs w q) (hmt : s'.mineTok = s.mineTok)
    (hht : s'.hfTok = s.hfTok) :
    DisciplineS Q P hf W s' ∧ s'.g.D = s.g.D ∧ ∀ y, Visible hf s' y → Visible hf s y := by
  obtain ⟨hh, size, hx, hxD, hw0, hsc, hV, hheld, hL, hD, hdels, hraw, hresv, hmarks, -, -,
    -, hown, rfl, rfl⟩ := hstep.close_inv hmem hpend
  have hH : s'.g.V.heap = s.g.V.heap.set x (hh, .sealed .ref size [w]) := by rw [hV]
  have hHy : ∀ y, y ≠ x → s'.g.V.heap y = s.g.V.heap y := fun y hy => by
    rw [hH]; simp [LeanHeap.set, hy]
  have hHx : s'.g.V.heap x = some (hh, .sealed .ref size [w]) := by rw [hH]; simp [LeanHeap.set]
  have hhdr : ∀ r o', s'.g.V.heap r = some o' → ∃ o, s.g.V.heap r = some o ∧ o.1 = o'.1 :=
    fun r o' ho' => by
      by_cases e : r = x
      · subst e; rw [hHx] at ho'; cases ho'; exact ⟨_, hx, rfl⟩
      · rw [hHy r e] at ho'; exact ⟨o', ho', rfl⟩
  have hst : ∀ y z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := fun y z => by rw [hL]
  have hwr : s'.g.writers = s.g.writers := by
    unfold GState.writers; rw [hpend]; exact List.filterMap_erase_of_none rfl _
  have hpH : ∀ q, s'.g.pendHeld q + (l.parkedAt q + if q = w ∧ ¬ IsScalar w then 2 else 0) =
      s.g.pendHeld q := fun q => by
    have h := List.sum_map_erase (F := fun op : PendingOp => op.parked q) hmem
    have e : PendingOp.parked (.refGet x w .incd l) q =
        l.parkedAt q + if q = w ∧ ¬ IsScalar w then 2 else 0 := by
      by_cases hq : q = w ∧ ¬ IsScalar w
      · simp only [PendingOp.parked, ite_eq_left hq]; simp
      · simp only [PendingOp.parked, ite_eq_right hq]
    unfold GState.pendHeld; rw [hpend]; rw [e] at h; exact h
  have hpA : ∀ q, s'.g.pendAcq q = s.g.pendAcq q := fun q => by
    have h := List.sum_map_erase (F := fun op : PendingOp => op.acquires q) hmem
    have e : PendingOp.acquires (.refGet x w .incd l) q = 0 := by simp [PendingOp.acquires]
    unfold GState.pendAcq; rw [hpend]; rw [e, Nat.add_zero] at h; exact h
  have hmH : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by unfold GState.markHeld; rw [hmarks]
  have hmk : ∀ y, s'.g.Marked y ↔ s.g.Marked y := fun y => by unfold GState.Marked; rw [hmarks]
  have hcP : ∀ q, s'.g.callPark (· ∈ W) q = s.g.callPark (· ∈ W) q := fun q => by
    unfold GState.callPark; rw [hwr]
  -- the word: parked by the window, shared, unmarked, live
  have hwP : ¬ IsScalar w → 2 ≤ s.g.pendHeld w := fun hs => by
    have := hpH w; rw [ite_eq_left (show w = w ∧ ¬ IsScalar w from ⟨rfl, hs⟩)] at this; omega
  have hwR : ¬ IsScalar w → s.g.PendRoot w := fun hs => .inl (by have := hwP hs; omega)
  have hwpub : ¬ IsScalar w → ∀ y, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y →
      ¬ s.g.Marked y ∧ ¬ s.g.Reserved y := fun hs y hy =>
    hd.pendPublic y (hy.trans_roots fun r e => by subst e; exact .root (hwR hs))
  have hwD : ¬ IsScalar w → w ∉ s.g.D := fun hs => (hsc hs).1
  have hwV : ¬ IsScalar w → 0 < s.mine w + hf w ∨
      (∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = false ∧ (o.1.rc = 0 ∨ ¬ s.g.Marked w)) ∧
        w ∉ s.g.D := fun hs => by
    obtain ⟨ow, how, hu, hnm⟩ := hown hs
    exact .inr ⟨⟨ow, how, hu, .inr hnm⟩, hwD hs⟩
  have hN : ∀ y, (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) →
      (∃ o, s.g.V.heap y = some o ∧ isUnshared o.1.rc = false) ∧ ¬ s.g.Marked y ∧
        ¬ s.g.Reserved y ∧ Visible hf s y := fun y ⟨hs, hy⟩ => by
    obtain ⟨ow, how, hu, -⟩ := hown hs
    exact ⟨(hd.reach_sharedW ⟨ow, how, hu⟩ (hwD hs) (fun z hz => (hwpub hs z hz).1) hy).1,
      (hwpub hs y hy).1, (hwpub hs y hy).2,
      hy.trans_roots fun r e => by subst e; exact .root (hwV hs)⟩
  have hVN : ∀ y, OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r => r = w ∧ ¬ IsScalar w) y →
      ¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y := fun y hy => by
    obtain ⟨r, ⟨rfl, hs⟩, hr⟩ := hy.exists_root
    exact ⟨hs, hr⟩
  -- the edges after it: those before it and the slot's to the word
  have he : ∀ y z o', s'.g.V.heap y = some o' → s'.g.L.count (.stale y z) < o'.2.refs.count z →
      (∃ o, s.g.V.heap y = some o ∧ s.g.L.count (.stale y z) < o.2.refs.count z) ∨
        (z = w ∧ ¬ IsScalar w) := fun y z o' ho' hlt => by
    by_cases e : y = x
    · subst e; rw [hHx] at ho'; cases ho'
      rw [ObjBody.ref_refs_count hw0] at hlt
      by_cases hq : z = w ∧ ¬ IsScalar w
      · exact .inr hq
      · rw [ite_eq_right hq] at hlt; omega
    · rw [hHy y e] at ho'; rw [hst] at hlt; exact .inl ⟨o', ho', hlt⟩
  have heR : ∀ y z o', s'.g.V.heap y = some o' → s'.g.L.count (.stale y z) < o'.2.refs.count z →
      (∃ o, s.g.V.heap y = some o ∧ s.g.L.count (.stale y z) < o.2.refs.count z) ∨
        s.g.PendRoot z := fun y z o' ho' hlt =>
    (he y z o' ho' hlt).imp_right fun h => by obtain ⟨rfl, hs⟩ := h; exact hwR hs
  have hrc0 : ∀ r, (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) → ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0 :=
    fun r ⟨o', ho', h0⟩ => by
      obtain ⟨o, ho, e⟩ := hhdr r o' ho'
      exact ⟨o, ho, by rw [e]; exact h0⟩
  have hE : EnvStepP A [] (fun _ => False) (fun _ => False) hf
      (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) (fun _ => 0) s.g s'.g :=
    .pending hstep.toPendStep fun _ _ _ _ _ h => h
  have hinv' := hE.inv hd.inv hd.deletions
  have hgw := GState.getWin_close hd.pendWF hmem hpend
  have hlog : s'.g.logHeap = s.g.logHeap := funext fun y => by
    unfold GState.logHeap
    by_cases e : y = x
    · subst e
      rw [hgw.1, hgw.2, hHx, hx]; simp [ObjBody.refill]
    · rw [GState.getWin_erase hpend (by simp [PendingOp.getWord?, Ne.symm e]), hHy y e]
  -- the reach relations after it
  have hcall : ∀ y, CallAccessible hf s' y → CallAccessible hf s y ∨
      (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) := fun y hy =>
    (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w) (fun r hr => by
      rcases hr with hr | ⟨h0, hrD⟩
      · simp only [hm, resultRefs] at hr
        by_cases hq : r = w ∧ ¬ IsScalar w
        · exact .inr hq
        · rw [ite_eq_right hq] at hr; exact .inl (.inl (by omega))
      · exact .inl (.inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      he hy).imp_right (hVN y)
  have hvis : ∀ y, Visible hf s' y → Visible hf s y := fun y hy =>
    (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w) (fun r hr => by
      rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
      · simp only [hm, resultRefs] at hr
        by_cases hq : r = w ∧ ¬ IsScalar w
        · exact .inr hq
        · rw [ite_eq_right hq] at hr; exact .inl (.inl (by omega))
      · obtain ⟨o, ho, e⟩ := hhdr r o' ho'
        exact .inl (.inr ⟨⟨o, ho, by rw [e]; exact hu,
          by rw [e]; exact hz.imp_right fun h1 h2 => h1 ((hmk r).mpr h2)⟩, by rw [← hD]; exact hrD⟩))
      he hy).elim id fun h => (hN y (hVN y h)).2.2.2
  have hoth : ∀ y, OtherAccessible hf s' y → OtherAccessible hf s y ∨ s.g.PendReach y := fun y hy =>
    OwnedReach.back_or_set (V := s.g.PendRoot) (fun r hr => by
      rcases hr with hr | ⟨h0, hrD⟩
      · by_cases hp : 0 < s.g.pendHeld r
        · exact .inr (.inl hp)
        · refine .inl (.inl ?_)
          have a1 := hpH r
          simp only [GState.parkedHeld, hmH, hm, hheld, hL, resultRefs] at hr ⊢
          by_cases hq : r = w ∧ ¬ IsScalar w
          · rw [ite_eq_left hq] at a1; omega
          · rw [ite_eq_right hq] at a1 hr; omega
      · exact .inl (.inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      heR hy
  have hacc : ∀ y, AccessibleS hf W s' y → AccessibleS hf W s y ∨
      (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) := fun y hy =>
    (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w) (fun r hr => by
      rcases hr with hr | ⟨h0, hrD⟩
      · refine .inl (.inl ?_)
        simp only [hcP, hm, hheld, resultRefs] at hr
        by_cases hq : r = w ∧ ¬ IsScalar w
        · rw [ite_eq_left hq] at hr; omega
        · rw [ite_eq_right hq] at hr; omega
      · exact .inl (.inr ⟨hrc0 r h0, by rw [← hD]; exact hrD⟩))
      he hy).imp_right (hVN y)
  have hdel : ∀ y, DelAccess s' y → DelAccess s y ∨
      (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) := fun y hy =>
    (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w)
      (fun r hr => .inl (by rw [hD] at hr; exact hr)) he hy).imp_right (hVN y)
  have hpr : ∀ y, s'.g.PendReach y → s.g.PendReach y := fun y hy =>
    (OwnedReach.back_or_set (V := s.g.PendRoot) (fun r hr => .inl (by
      rcases hr with hr | hr | ⟨op, hop, hcl, hr⟩
      · have := hpH r; exact .inl (by omega)
      · exact .inr (.inl (by rw [hpA] at hr; exact hr))
      · rw [hpend] at hop
        exact .inr (.inr ⟨op, List.mem_of_mem_erase hop, hcl, hr⟩)))
      heR hy).elim id id
  have hopr : ∀ v ∈ s.g.writers, ∀ y, s'.g.OpReach (.writer v) y → s.g.OpReach (.writer v) y ∨
      (¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) :=
    fun v _ y hy =>
      (OwnedReach.back_or_set (V := fun r => r = w ∧ ¬ IsScalar w) (fun r hr => .inl hr) he hy).imp_right
        (hVN y)
  have hU : ∀ a o', s'.g.V.heap a = some o' → isUnshared o'.1.rc = true →
      ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = true := fun a o' ho' hu => by
    obtain ⟨o, ho, e⟩ := hhdr a o' ho'
    exact ⟨o, ho, by rw [e]; exact hu⟩
  have hfwd : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧
      (isUnshared o.1.rc = false → isUnshared o'.1.rc = false) := fun y o ho => by
    by_cases e : y = x
    · subst e; rw [hx] at ho; cases ho; exact ⟨_, hHx, id⟩
    · exact ⟨o, by rw [hHy y e]; exact ho, id⟩
  have hmono : ∀ y o, s.g.V.heap y = some o → ∃ o', s'.g.V.heap y = some o' ∧
      ∀ z, o.2.refs.count z ≤ o'.2.refs.count z := fun y o ho => by
    by_cases e : y = x
    · subst e; rw [hx] at ho; cases ho
      exact ⟨_, hHx, fun z => by simp [ObjBody.refs]⟩
    · exact ⟨o, by rw [hHy y e]; exact ho, fun _ => Nat.le_refl _⟩
  refine ⟨?_, hD, hvis⟩
  refine hd.ownGetCore
    (N := fun y => ¬ IsScalar w ∧ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y)
    (O := s.g.PendReach) hmarks hD hst hwr
    (fun q => by rw [hm]; exact Nat.le_add_right _ _) hmt hht hraw hresv hN
    (fun y hy => hd.pendPublic y hy) hcall hvis hoth hacc hdel (fun y hy => .inl (hpr y hy))
    hopr hU hfwd hinv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q
    have a1 := hpH q; have := hd.committed q
    simp only [hmH, hm, hheld, resultRefs]
    by_cases hq : q = w ∧ ¬ IsScalar w
    · rw [ite_eq_left hq] at a1 ⊢; omega
    · rw [ite_eq_right hq] at a1 ⊢; omega
  · intro q
    have a1 := hpH q; have := hd.committed q
    simp only [hmH, hm, hheld, hL, resultRefs]
    by_cases hq : q = w ∧ ¬ IsScalar w
    · rw [ite_eq_left hq] at a1 ⊢; omega
    · rw [ite_eq_right hq] at a1 ⊢; omega
  · intro a o' hQ ho' hn
    obtain ⟨o, ho, e⟩ := hhdr a o' ho'
    have hr := hd.retained a o hQ ho (by rw [e]; exact hn)
    unfold StableReach at hr ⊢; rw [hlog]
    exact OwnedReach.frame_eq rfl hst (fun _ h => h) hr
  · exact GState.DelShape.keep hd.deletions hd.inv hinv' hD hdels
      (fun b hb o o' ho ho' => by
        rw [hHy b (fun e => hxD (e ▸ hb)), ho] at ho'; cases ho'; rfl) (fun b _ z => hst b z)
  · have hpe := PendStep.pendingEdgesW (s := s) (s' := { s' with mine := s.mine }) hstep.toPendStep
      hd.pendingEdge rfl (fun q => by
        dsimp only; rw [hL]; have := hpH q; have := hd.committed q; omega)
      (fun q => by have := hd.committed q; omega)
      (fun v hv y hy o ho => by
        have hyx : y ≠ x := fun e => by
          subst e
          obtain ⟨-, hh', cap, ys, hys⟩ := hd.pendWF.lender _ (GState.writer_mem hv) y hy
          rw [hx] at hys; cases hys
        exact ⟨⟨o, by rw [hHy y hyx]; exact ho, rfl⟩, fun z => hst y z⟩)
      hd.inv.1
    exact ⟨hpe.ledger, hpe.dsts, hpe.wf, fun v hv hv' =>
      hd.pendingEdge.hidden v (by rw [← hwr]; exact hv) (hvis _ hv')⟩
  · intro r hr hb
    rw [hmarks] at hr
    obtain ⟨h1', h2'⟩ := hd.callMark r hr hb
    exact ⟨h1', fun z hz => OwnedReach.mono_edges hmono hst (h2' z hz)⟩
  · exact PendStep.pendWF hstep.toPendStep hd.pendWF fun x' w' l' he' _ =>
      absurd (congrArg List.length (hpend.symm.trans he')) (by
        rw [List.length_erase_of_mem hmem, List.length_cons]
        have := List.length_pos_of_mem hmem; omega)
  · exact EnvStepP.ledgerWF hE hd.inv hd.deletions hd.ledgerWF hd.pendWF
  · intro x' v b l' hm' hQ
    rw [hpend] at hm'
    exact hd.winNotQ x' v b l' (List.mem_of_mem_erase hm') hQ
  · exact EnvStepP.sharedClosed hE hd.inv hd.deletions hd.markedShared hd.sharedClosed
  · intro y hy; rw [hcw'] at hy; cases hy
  · intro x' w' b ch hm'
    exfalso
    have hm'' : PendingOp.refGet x' w' b (.call ch) ∈ s.g.pend := by
      rw [hpend] at hm'; exact List.mem_of_mem_erase hm'
    obtain ⟨e1, -⟩ := hd.callLoan _ _ _ _ hm''
    rw [hcw] at e1
    have ex : x' = x := (Option.some.inj e1).symm
    rw [ex] at hm'
    have := (hd.callWin x hcw).1
    have h2 := GState.winCount_erase hmem hpend x
    simp only [PendingOp.getWord?, ite_true, Option.isSome_some] at h2
    have h0 : s'.g.winCount x = 0 := by omega
    unfold GState.winCount at h0
    have := List.countP_eq_zero.1 h0 _ hm'
    simp [PendingOp.getWord?] at this

/-- **The call's own get keeps the discipline** (GETWIN-2), the deletion
list, and what the call's side sees: what is visible after it was visible
before it (each phase's `hvis`). -/
theorem DisciplineS.ownGetV {P : Nat → Prop} {W V : List Nat} {tid : Nat}
    {c p : Nat → Nat} {s s' : RunState} {x w : Nat} (hd : DisciplineS Q P hf W s)
    (h : OwnGet A Q tid (fun d => d ∈ W ∨ d ∈ V) hf c p s s' x w) :
    DisciplineS Q P hf W s' ∧ s'.g.D = s.g.D ∧ ∀ y, Visible hf s' y → Visible hf s y := by
  obtain ⟨cg, pg, hstep⟩ := h.step
  rcases h.phase with ⟨hnw, hnw', rfl, l, hpend, hl⟩ | ⟨hcw, hcw', rfl, l, b, b', hmem, hadv, hpend, -⟩ |
      ⟨hcw, hcw', rfl, l, hmem, hpend, -⟩
  · exact hd.ownGetOpen hstep hnw hnw' hpend hl (by funext q; simp [h.mine]) h.mineTok h.hfTok h.notQ
      (h.seqOpen hnw).1
  · exact hd.ownGetAdv hstep hcw hcw' hmem hadv hpend (by funext q; simp [h.mine]) h.mineTok h.hfTok
  · exact hd.ownGetClose hstep hcw hcw' hmem hpend h.mine h.mineTok h.hfTok

/-- **The call's own get keeps the discipline** (GETWIN-2). -/
theorem DisciplineS.ownGet {P : Nat → Prop} {W V : List Nat} {tid : Nat}
    {c p : Nat → Nat} {s s' : RunState} {x w : Nat} (hd : DisciplineS Q P hf W s)
    (h : OwnGet A Q tid (fun d => d ∈ W ∨ d ∈ V) hf c p s s' x w) : DisciplineS Q P hf W s' :=
  (hd.ownGetV h).1

/-- **An own get changes no writer**: it adds, advances or erases a get
record alone. -/
theorem OwnGet.writers {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} {c p : Nat → Nat}
    {s s' : RunState} {x w : Nat} (h : OwnGet A Q tid cw hf c p s s' x w) :
    s'.g.writers = s.g.writers := by
  unfold GState.writers
  rcases h.phase with ⟨-, -, -, l, he, -⟩ | ⟨-, -, -, l, b, b', -, -, he, -⟩ | ⟨-, -, -, l, -, he, -⟩
  · rw [he, PendingOp.writers_cons]; rfl
  · rw [he, PendingOp.writers_map_refGet]
  · rw [he, PendingOp.writers_erase_refGet]

/-- **The call's own step keeps the discipline at the next index**
(`GRunS.Seq.own`'s): a legacy step (`DisciplineS.ownStepM`), a check
opened (`DisciplineS.ownCheck`), a checked landing (`DisciplineS.ownLand`),
a stale skip (`DisciplineS.ownStaleSkip`), a writer's step
(`DisciplineS.ownWriter`), its settling (`DisciplineS.writerSettle`) or
its landing (`DisciplineS.writerLand`); only a writer's start adds a
destination (`DisciplineS.callW_of_noStart`). -/
theorem DisciplineS.ownStepS {Ψ : RetPolicy} {Q₀ P : Nat → Prop} {tid : Nat} {W : List Nat}
    {c p : Nat → Nat} {s s₁ : RunState} (hd : DisciplineS Q P hf W s)
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s₁.g) hf c p s s₁)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    DisciplineS Q P hf (s.g.callW W s₁.g) s₁ := by
  have same : s₁.g.writers = s.g.writers → DisciplineS Q P hf W s₁ →
      DisciplineS Q P hf (s.g.callW W s₁.g) s₁ := fun e hd' =>
    hd'.callW_of_noStart fun w hw => List.mem_map_of_mem (e ▸ hw)
  by_cases hw : s.callWin.isSome ∨ s₁.callWin.isSome
  · obtain ⟨x, w, hg⟩ := h.win hw
    exact same hg.writers (hd.ownGet hg)
  have hnw : s.callWin = none := by
    cases e : s.callWin with
    | none => rfl
    | some _ => exact absurd (.inl (by rw [e]; rfl)) hw
  have hnw' : s₁.callWin = none := by
    cases e : s₁.callWin with
    | none => rfl
    | some _ => exact absurd (.inr (by rw [e]; rfl)) hw
  have leg : OwnStepM A Ψ Q₀ Q hf c p s s₁ → DisciplineS Q P hf (s.g.callW W s₁.g) s₁ := fun hm =>
    same (by unfold GState.writers; rw [hm.pend_eq hd.inv]) (hd.ownStepM hm hQ₀ hM hnw hnw').2.1
  cases h with
  | get h =>
    rcases h.phase with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [hnw'] at e; cases e
    · rw [hnw] at e; cases e
    · rw [hnw] at e; cases e
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s₁.g.V.heap x = some o →
        ObjAt A s₁.g.rd x o ∧ ZeroPadded s₁.g.rd x o
    · exact leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
    · -- An adoption with the size word ahead: the legacy step at the bytes
      -- with that word as `OwnStepM.alloc` reads it, the discipline reading
      -- no byte (`DisciplineS.withRd`).
      obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s₁.g.V.heap x = some o ∧
          ¬ (ObjAt A s₁.g.rd x o ∧ ZeroPadded s₁.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      have hm : OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := rd₀ } }
          { s₁ with g := { s₁.g with rd := rd₀ } } :=
        .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => by
            have hx₁ : s.g.V.heap x = none := hx
            have hx₁' : s₁.g.V.heap x = some o := hx'
            have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
            subst e
            rw [hx₀'] at hx₁'; cases hx₁'
            exact ⟨hobj, hzp⟩)
          stQ marks idle pend
      have hd₁ := (DisciplineS.ownStepM hm hQ₀ hM (hd.withRd rd₀) hnw hnw').2.1
      exact same (by unfold GState.writers; rw [pend]) (hd₁.withRd s₁.g.rd)
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact leg (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend)
  | refx h => exact leg (.refx h)
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact leg (.walk step others calls one mine mineTok hfTok c0 p0)
  | check step rec _ mine mineTok hfTok _ =>
    exact same (by unfold GState.writers; rw [rec]; rfl) (hd.ownCheck step rec mine mineTok hfTok (hnw'.trans hnw.symm))
  | land step _ hp access mine mineTok hfTok _ =>
    subst hp
    exact same step.writers (hd.ownLand step access mine mineTok hfTok (hnw'.trans hnw.symm))
  | staleSkip step _ hp access mine mineTok hfTok _ =>
    subst hp
    exact same step.writers (hd.ownStaleSkip step access mine mineTok hfTok (hnw'.trans hnw.symm))
  | writer step own consumed _ _ mine _ _ mineTok hfTok idle =>
    exact hd.ownWriter step own consumed mine mineTok hfTok idle hnw hnw'
  | @writerSettle w a k step _ _ _ mine stQ mineTok hfTok _ =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hpend⟩ := step.facts
    have hwr : s₁.g.writers = s.g.writers.map fun v => if v = w then { w with out := w.out.drop k } else v := by
      unfold GState.writers; rw [hpend, PendingOp.writers_map]
    exact (hd.writerSettle step mine mineTok hfTok stQ hM (hnw'.trans hnw.symm)).callW_of_noStart
      (GState.writers_dst_map (w := w) (w' := { w with out := w.out.drop k }) rfl hwr)
  | @writerLand w a k step _ _ _ mine mineTok hfTok _ =>
    exact (hd.writerLand step mine mineTok hfTok (hnw'.trans hnw.symm)).callW_of_noStart
      (GState.writers_dst_map (w := w) (w' := { w with out := w.out.drop k }) rfl step.writers)

/-- **A run keeps the discipline at every state** (`GRunS.Seq`): each own
step at the next index (`DisciplineS.ownStepS`), each other thread's
(`DisciplineS.otherStepT`, at `GState.keepW`). -/
theorem DisciplineS.seq {Ψ : RetPolicy} {Q₀ P : Nat → Prop} {tid : Nat} {W : List Nat}
    {s : RunState} {tr : List RunStep} (h : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr)
    (hd : DisciplineS Q P hf W s) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∀ u ∈ tr.map RunStep.post, ∃ W', DisciplineS Q P hf W' u := by
  induction h with
  | done => intro u hu; cases hu
  | own step _ _ _ _ ih =>
    have hd' := hd.ownStepS step hQ₀ hM
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hd'⟩
    · exact ih hd' u hu
  | env step _ ih =>
    have hd' := hd.otherStepT step
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hd'⟩
    · exact ih hd' u hu

/-- **A run's last state keeps the discipline.** -/
theorem DisciplineS.grunS {Ψ : RetPolicy} {Q₀ P : Nat → Prop} {tid : Nat} {W : List Nat}
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : GRunS A Ψ Q₀ Q P tid hf W tr c p s s') (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∃ W', DisciplineS Q P hf W' s' := by
  obtain ⟨ht, hs⟩ := h
  induction ht generalizing W with
  | done s => exact ⟨W, hd⟩
  | own _ _ ih =>
    cases hs with
    | own step _ _ _ rest => exact ih (hd.ownStepS step hQ₀ hM) rest
  | env _ _ ih =>
    cases hs with
    | env step rest => exact ih (hd.otherStepT step) rest

end OwnStepSDiscipline

end OwnSteps

end LeanObjectModel
