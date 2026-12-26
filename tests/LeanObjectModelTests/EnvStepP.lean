/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForceShared
import LeanObjectModelTests.GetWindow

/-!
# The other threads' steps with a write permission: nothing merged moves

`EnvStepP`, `OtherStepP` and `DisciplineP` add a write permission `P` on
the protected objects `Q` (another thread may write a shared slot of an
object of `Q ∩ P`, or open a get window on it); `EnvStep`, `OtherStep`
and `Discipline` are their instances at `P = ⊥`. This file keeps the
definitions as they were before `P` (`EnvStepOld`, `DisciplineOld`,
`OtherStepOld`, copied verbatim but for their names, and but for the
update's retention rule: the fixture checks that `P = ⊥` specializes
correctly, not that it matches the rule before KEEPS, so both sides
carry the current `UpdateKeeps`, which KEEPS added to `EnvStepP.update`
after `P`) and shows each the
same as its instance at `⊥`: each changed premise is the old one by
definition (`Q x → (fun _ => False) x` is `¬ Q x`), and each relation is
equivalent to the old one (`envStep_iff`, `otherStep_iff`), so no
statement over `EnvStep` or `OtherStep` changes meaning. `Discipline`
is weakened by SC-2 (3) (`discipline_of_old`: its `reserved` and
`markedHidden` ask `¬ Q` only of what is not the call's), so a statement
assuming it is stronger and one concluding it weaker; and strengthened by
THREADLOCAL (its field `threadLocal`, which `discipline_of_old` now takes
as a premise: a statement assuming it is weaker and one concluding it
stronger); and strengthened by GETWIN-2 (its field `noCallLoan`: nothing in
flight is lent by the call's own loan, `PendingOp.callLent`, which
`discipline_of_old` and `Discipline.step` take as a premise, `OtherStep`'s
field of the same name, which `otherStep_iff_noCallLoan` pairs with `OtherStepOld`; `otherStep_iff` keeps the old equivalence over records with no call lender;
with no premise it fails, `CallLentWitness.otherStep_iff_needs_noCallLent`). `EnvStepOld` has `EnvStepP.stale` too (OPSPLIT 2, after the
write permission), so `envStep_iff` compares the permission alone, and
`OtherStepOld.pend_eq` has the stale primitive's disjunct (`EnvStale`,
OPSPLIT 2's check-time record, also after it).
-/

namespace LeanObjectModelTests.EnvStepP

open LeanObjectModel

variable {A : AddrProfile}

/-! ## The definitions before the write permission, verbatim -/

inductive EnvStepOld (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) :
    (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | prim {c p : Nat → Nat} {s s' : GState} : EnvPrim A c p s s' → EnvStepOld A Ψ Q hf c p s s'
  | stale {c p : Nat → Nat} {s s' : GState} : EnvStale A c p s s' → EnvStepOld A Ψ Q hf c p s s'
  | mark {M : List Nat} {s s' : GState} : EnvMark A M s s'.V s'.rd s'.L → s'.held = s.held →
      s'.D = s.D → (∀ x ∈ M, ¬ Q x) → (∀ m ∈ M, ∀ x, s.L.count (.stale m x) = 0) →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      (∀ m ∈ M, ∀ o, s.V.heap m = some o → ∀ b ∈ o.2.refs, ¬ s.Marked b) → s'.pend = s.pend →
      EnvStepOld A Ψ Q hf (fun _ => 0) (fun _ => 0) s s'
  | assumed {c p own : Nat → Nat} {s s' : GState} : (∀ q, own q ≤ s.held q) →
      (∀ x, s'.V.heap x ≠ s.V.heap x → s.V.heap x = none ∨ GlobalExclusive s.V.heap s.held own s.L x) →
      s'.held = (fun q => s.held q + p q - c q) → (∀ q, c q ≤ s.held q) → (s.Inv → s'.Inv) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → s.V.Apart x o'.extent) →
      (∀ x o, s.V.heap x = some o → ∃ o', s'.V.heap x = some o') →
      s'.V.blocks = s.V.blocks → s'.V.pending = s.V.pending →
      (∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → o'.1.rc = o.1.rc) →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → o'.1.rc = 0 ∧
        ∀ z, 0 < o'.2.refs.count z →
          ∃ oz, s'.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ z ∉ s.D ∧ ¬ s.Marked z) →
      (∀ R : Nat → Nat, (∀ q, R q + c q ≤ s.held q) →
        s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd →
        s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd) →
      (∀ b ∈ s.V.pending, ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x) →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = s.pend →
      EnvStepOld A Ψ Q hf c p s s'
  | write {c p : Nat → Nat} {s s' : GState} {x : Nat} {o : Obj} {b : ObjBody} :
      s.V.heap x = some o → SlotWrite o.2 b → x ∉ s.D → ¬ Q x →
      (¬ LRetained hf s x ∨ ((∃ size w, o.2 = .sealed .thunk size w) ∧ isUnshared o.1.rc = false ∧
        ∀ y z, 0 < c y → OwnedReach s.V.heap s.L (fun _ => True) (· = y) z →
          ∃ oz, s.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ s.Marked z) ∨
        RefSwapOK Ψ Q hf c s x o b) →
      s'.V = { s.V with heap := s.V.heap.set x (o.1, b) } →
      (∀ y, c y = b.refs.count y) → (∀ y, p y = o.2.refs.count y) →
      (∀ y, c y ≤ s.held y) → s'.held = (fun y => s.held y + p y - c y) →
      (∀ y, s.L.count (.stale x y) = 0) → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (isUnshared o.1.rc = false →
        ∀ y, 0 < c y → ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ ¬ s.Marked y) →
      WritesOnly s.rd s'.rd x o.extent → (ObjAt A s.rd x o → ObjAt A s'.rd x (o.1, b)) →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ b ≠ o.2) → s'.marks = s.marks →
      s'.pend = s.pend → ((∃ size v, o.2 = .sealed .ref size v) → ∀ op ∈ s.pend, op.getWord? x = none) →
      EnvStepOld A Ψ Q hf c p s s'
  | del {c : Nat → Nat} {s s' : GState} : DelStep A c s s' → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks.map (Marking.unmark s'.D) → s'.pend = s.pend →
      EnvStepOld A Ψ Q hf c (fun _ => 0) s s'
  | alloc {c p : Nat → Nat} {s s' : GState} : AllocStep A c p s s' → s'.marks = s.marks →
      s'.pend = s.pend → EnvStepOld A Ψ Q hf c p s s'
  | slot {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      s.V.heap y = some o → SlotAct y o s.L o' s'.L c p → y ∉ s.D → ¬ Q y → ¬ LRetained hf s y →
      o.SlotGuard → s'.V = { s.V with heap := s.V.heap.set y o' } →
      (∀ q, c q ≤ s.held q) → s'.held = (fun q => s.held q + p q - c q) →
      s'.D = s.D → s'.dels = s.dels →
      WritesOnly s.rd s'.rd y o.extent → (ObjAt A s.rd y o → ObjAt A s'.rd y o') →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ o' ≠ o) → s'.marks = s.marks →
      s'.pend = s.pend → EnvStepOld A Ψ Q hf c p s s'
  | walk {s s' : GState} : MarkSplit A Q s s' → EnvStepOld A Ψ Q hf (fun _ => 0) (fun _ => 0) s s'
  | update {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      UpdateStep A Q c p s s' y o o' → UpdateKeeps y hf ((Q, hf) :: Ψ) s s' →
      EnvStepOld A Ψ Q hf c p s s'
  | cleanup {c : Nat → Nat} {s s' : GState} : MarkCleanup A c s s' → EnvStepOld A Ψ Q hf c (fun _ => 0) s s'
  | pending {c p : Nat → Nat} {s s' : GState} : PendStep A c p s s' →
      (∀ x w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) → ¬ Q x) →
      EnvStepOld A Ψ Q hf c p s s'

structure DisciplineOld (Q : Nat → Prop) (hf : Nat → Nat) (s : RunState) : Prop where
  inv : s.g.Inv
  /-- The call's, the caller's and the markings' parked references are among the
  threads', apart. -/
  markHeld_le : ∀ q, s.mine q + hf q + s.g.markHeld q ≤ s.g.held q
  committed : ∀ q,
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q
  present : ∀ a, Q a → (s.g.V.heap a).isSome
  notDeleting : ∀ a, Q a → a ∉ s.g.D
  retained : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 → StableReach hf s.g a
  owned : ∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
    ¬ Accessible hf s a ∧ ¬ DelAccess s a
  staleSource : ∀ y x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D ∨ ¬ Visible hf s y
  deletions : s.g.DelShape
  tokens : (∀ b, s.mineTok b → ¬ s.hfTok b) ∧
    ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv
  /-- What the markings in progress or failed reserve is another thread's, private: not
  visible to the call, none of `Q`, none being deleted; what they marked they reserve. -/
  reserved : ∀ x, s.g.Reserved x → (¬ s.g.CallReserved x → ¬ Visible hf s x) ∧ ¬ Q x ∧ x ∉ s.g.D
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
  none of `Q`, not being deleted, and not reached by the other threads through the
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
    (¬ s.g.CallReserved x → ¬ CallAccessible hf s x) ∧ ¬ Q x ∧ x ∉ s.g.D ∧ ¬ OtherAccessible hf s x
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
  (`EnvStepP.ledgerWF`). It is what bounds an object the call's drop can exhaust
  (`Discipline.noUndercount_of_exhausts`) and an object the call reads
  (`Discipline.callReads_at`). -/
  ledgerWF : s.g.LedgerWF
  /-- **No open get window is on a protected ref** (QREF): another thread's
  get of a ref in `Q` is not a step (`EnvStep.pending`'s premise on the windows
  a step opens, increments or closes), so none is open at the call's entry
  either, and none opens (`EnvStepP.winNotQ`). -/
  winNotQ : ∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x := by
    first | (apply GState.winNotQ_of_nil; rfl) | intro _ _ _ _ h; simp at h
  /-- **What a shared object owns is shared** (`GState.SharedClosed`): a shared
  object (multi-threaded or persistent) off the deletion list and no marking's
  has each owning edge, its `stale` entries excluded, to an allocated shared
  object. Excluded: (i) a walk in progress (its root marked shared before its
  children), (ii) a failed record's marked object entering the deletion list
  and then unmarked, (iii) `stale` edges, whose target may be freed and its
  address adopted again at count 1. It holds of the states the modelled steps
  leave (`EnvStepP.sharedClosed`, `OwnStepM.sharedClosed`). -/
  sharedClosed : s.g.SharedClosed

structure OtherStepOld (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) :
    Prop where
  /-- The modelled step of the other threads. -/
  step : EnvStepOld A Ψ Q hf c p s.g s'.g
  /-- It consumes none of the call's references, nor the caller's, nor any a marking
  parks after it (a reference it consumes that was parked is one a failed marking's
  cleanup spends, `MarkCleanup`, which parks it no more). -/
  notCall : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q
  /-- None whose increment is pending, nor any an operation in flight parks after it
  (`GState.pendHeld`): a thread does not release a reference before its
  acquisition commits, nor the reference or the chain root it lent the
  acquisition from, nor an edge writer's parked references (a writer's step
  parks its destination and source as it starts, `PendStep.start`, and its
  first fill store spends the argument's reference it parked). A get's own
  steps park the references to its word they produce (`PendStep.getOpen`,
  the slot's, which the exchange hands the thread; `getInc` and `getSkip`,
  the increment's) or whose increment they commit (`getCommit`, the
  reference `getCheck` produced, its `incPending` entry spent): those are
  not among the references held before the step, or are the pending ones
  it commits, so the newly parked word references (`GState.winHeld`'s
  increase, at most the step's produced ones and its spent `incPending`
  entries) are credited. -/
  notPending : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
    s.g.L.count (.incPending q) ≤
      s.g.held q + min (p q + (s.g.L.count (.incPending q) - s'.g.L.count (.incPending q)))
        (s'.g.winHeld q - s.g.winHeld q)
  /-- The call's references are unchanged. -/
  mine_eq : s'.mine = s.mine
  /-- Each object it changes (`GState.Changed`: its heap entry or a byte of its storage),
  or acquires a reference to, was absent before it, is
  reached through references the other threads use (`OtherAccessible`), or, for a
  deletion's step alone, is reached from an object being deleted (`DelAccess`), or,
  for a marking's step alone (`MarkSplit`), is one the markings reserve, or, for a
  failed marking's cleanup alone (`MarkCleanup`), is one its parked references reach,
  or, for an operation in flight's own step alone (`PendStep`, the operation the one
  whose record it changes), is one that operation reaches (`GState.OpReach`: it holds
  or borrows it through its lender), not another operation's. -/
  access : ∀ x, (s.g.Changed s'.g x ∨ 0 < p x) →
    s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x) ∨
      (MarkSplit A Q s.g s'.g ∧ s.g.Reserved x) ∨ (MarkCleanup A c s.g s'.g ∧ s.g.ParkedReach x) ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x)
  /-- Each object an object it writes gains slots to was absent before it or is
  reached through references the other threads use (`OtherAccessible`), or, for an
  operation in flight's own step alone (`PendStep`), is one that operation reaches
  (`GState.OpReach`: an edge writer's source words and fill argument). -/
  stores : ∀ x o' y, s'.g.V.heap x = some o' →
    ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y →
    s.g.V.heap y = none ∨ OtherAccessible hf s y ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op y)
  /-- An unshared object it changes (`isUnshared`: single-threaded, or overflowed from
  a single-threaded count, at or below `LEAN_RC_STUCK_ST`, still one thread's until
  `lean_mark_mt` makes it sticky), its heap entry or a byte of its storage
  (`GState.Changed`), is not one the call or its caller holds. -/
  notHeld : ∀ x o, s.g.V.heap x = some o → isUnshared o.1.rc = true →
    s.g.Changed s'.g x →
    s.mine x + hf x = 0
  /-- A visible unshared object it writes gains references only to visible objects. -/
  visibleGain : ∀ x o o' y, s.g.V.heap x = some o → s'.g.V.heap x = some o' →
    o.2.refs.count y < o'.2.refs.count y → isUnshared o.1.rc = true → Visible hf s x →
    Visible hf s y
  /-- Which tokens are the call's and the caller's is unchanged. -/
  mineTok_eq : s'.mineTok = s.mineTok
  hfTok_eq : s'.hfTok = s.hfTok
  /-- It changes no token of the call's or the caller's: each keeps its records, as
  a token and as a pending block (their counts: it is neither adopted nor freed, nor a
  duplicate record spent in its place), and its block keeps its bytes (the
  state records bytes, not accesses: a store of the bytes already there is a
  stutter for the block). -/
  tokens : ∀ b, s.mineTok b ∨ s.hfTok b →
    (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
      s'.g.V.pending.count b = s.g.V.pending.count b ∧
      ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x

  /-- A surviving source off the deletion list whose `stale` entries change is one the
  other threads reach through references they use (`OtherAccessible`, the parked ones
  excluded) and the call does not see. -/
  staleRule : ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
    s'.g.L.count (.stale y z) ≠ s.g.L.count (.stale y z) → OtherAccessible hf s y ∧ ¬ Visible hf s y
  /-- Only a split marking's step (`MarkSplit`, whichever record it iterates) changes an
  object a marking in progress reserves, and only such a step or a failed record's
  cleanup (`MarkCleanup`) one a failed record reserves: its heap entry or a byte of its
  storage (`GState.Changed`), its `stale` entries, or whether it is being deleted. That
  another record's step leaves a reservation alone, bytes included, is derived, in a
  laid-out heap with the reservations disjoint, for the call's own (`MarkSplit.callFree`,
  `MarkSplit.Writes.agree`, `OtherStep.callBytes`): in a heap not laid out, one object's
  count word may lie in another's storage.
  (An unshared object a marking in progress reserves is its thread's alone, and that
  thread, paused inside `lean_mark_mt`, runs no cleanup.) -/
  reserved : ∀ x, s.g.Reserved x → (s.g.Changed s'.g x ∨
    (∃ z, s'.g.L.count (.stale x z) ≠ s.g.L.count (.stale x z)) ∨ (x ∈ s'.g.D ∧ x ∉ s.g.D)) →
    MarkSplit A Q s.g s'.g ∨
      (MarkCleanup A c s.g s'.g ∧ ∀ r ∈ s.g.marks, r.failed = false → x ∉ r.res)
  /-- A marking reserves only what the call may not see: the thread marks an object it
  holds privately, before publishing it. -/
  newReserved : ∀ x, s'.g.Reserved x → ¬ s.g.Reserved x → ¬ Visible hf s x
  /-- **An edge writer's destination keeps its status** through every step but the
  writer's own (`PendStep`, whose record then changes): its references (`held`, all
  parked), off the deletion list, reserved by no marking, its `stale` entries. The
  writer is paused part way, the object its own; no other thread has a reference to it
  to reach it through (its one reference is the parked one); dst is a fresh object
  private to the writing thread until finish, so no real run is excluded. Its heap
  entry and bytes are not framed here: the access rule leaves them as they are
  (`OtherStep.writer_unchanged`), and no object gains a slot to it but by the stores
  rule (`OtherStep.stores`). -/
  writerFrame : ∀ w ∈ s.g.writers, w ∈ s'.g.writers →
    s'.g.held w.dst = s.g.held w.dst ∧ w.dst ∉ s'.g.D ∧ ¬ s'.g.Reserved w.dst ∧
      ∀ z, s'.g.L.count (.stale w.dst z) = s.g.L.count (.stale w.dst z)
  /-- It leaves the call's own marking's records as they are (`Marking.byCall`): the
  call's thread alone starts, iterates and finishes its marking (`OwnStepM.walk`). -/
  callMarks : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall)
  /-- The operations in flight are unchanged, their threads paused part way, but by an
  edge writer's own step (`PendStep`), which changes its record alone. -/
  pend_eq : s'.g.pend = s.g.pend ∨ PendStep A c p s.g s'.g ∨ EnvStale A c p s.g s'.g
  /-- What an operation in flight's lender hangs from (`PendingOp.nodes`: a chain's
  objects) keeps its body, stays off the deletion list and keeps its `stale` entries:
  the paused thread holds the chain's root, or it is persistent, and reads through it.
  Its count may move, but for a persistent one. -/
  pendFrame : GState.PendKept s.g s'.g

/-! ## Each changed premise, by definition -/

/-- `EnvStepP.write`'s target premise at `P = ⊥` is `EnvStep.write`'s. -/
example (Q : Nat → Prop) (x : Nat) : (Q x → (fun _ => False) x) = ¬ Q x := rfl

/-- `EnvStepP.pending`'s get-window premise at `P = ⊥` is the old one. -/
example (Q : Nat → Prop) (s s' : GState) :
    (∀ x w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) → Q x →
      (fun _ => False) x) =
    (∀ x w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) → ¬ Q x) := rfl

/-- `DisciplineP.winNotQ` at `P = ⊥` is the old field. -/
example (Q : Nat → Prop) (s : RunState) :
    (∀ x w b l, .refGet x w b l ∈ s.g.pend → Q x → (fun _ => False) x) =
    (∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x) := rfl

/-! ## Each relation, as before -/

theorem envStep_iff {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState} :
    EnvStepOld A Ψ Q hf c p s s' ↔ EnvStep A Ψ Q hf c p s s' := by
  constructor
  · intro h
    cases h with
    | prim h => exact .prim h
    | stale h => exact .stale h
    | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
      exact .assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    | write h1 h2 h3 h4 h5 => apply EnvStepP.write h1 h2 h3 h4 h5 <;> assumption
    | del => apply EnvStepP.del <;> assumption
    | alloc => apply EnvStepP.alloc <;> assumption
    | slot h1 h2 h3 h4 => apply EnvStepP.slot h1 h2 h3 h4 <;> assumption
    | walk h => exact .walk h
    | update h hk => exact .update h hk
    | cleanup => apply EnvStepP.cleanup <;> assumption
    | pending h hq => exact .pending h hq
  · intro h
    cases h with
    | prim h => exact .prim h
    | stale h => exact .stale h
    | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
      exact .assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    | write h1 h2 h3 h4 h5 => apply EnvStepOld.write h1 h2 h3 h4 h5 <;> assumption
    | del => apply EnvStepOld.del <;> assumption
    | alloc => apply EnvStepOld.alloc <;> assumption
    | slot h1 h2 h3 h4 => apply EnvStepOld.slot h1 h2 h3 h4 <;> assumption
    | walk h => exact .walk h
    | update h hk => exact .update h hk
    | cleanup => apply EnvStepOld.cleanup <;> assumption
    | pending h hq => exact .pending h hq

/-- The discipline before SC-2 (3) is the discipline now, which asks `¬ Q`
only of the reservations and marks that are not the call's (`reserved`,
`markedHidden`; the call's own marking may reserve an object of `Q`
outside its own steps' `Q₀`, `LentMark`). The converse fails at a state
where the call's own walk reserves an object of `Q`. Since THREADLOCAL the
discipline also asks what the call reaches single-threaded to be the
thread's alone (`threadLocal`, a premise here): the old discipline does
not give it (`LeanObjectModelTests.ThreadLocal.count2_not_threadLocal`: a
state of every other condition at which it fails). -/
theorem discipline_of_old {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (h : DisciplineOld Q hf s) (htl : s.ThreadLocal hf)
    (hnc : ∀ op ∈ s.g.pend, op.callLent = false) : Discipline Q hf s := by
  have hr := h.reserved
  have hm := h.markedHidden
  cases h
  constructor <;> first
    | assumption
    | exact fun x hx => ⟨(hr x hx).1, fun _ => (hr x hx).2.1, (hr x hx).2.2⟩
    | exact fun x hx => ⟨(hm x hx).1, fun _ => (hm x hx).2.1, (hm x hx).2.2⟩

/-- `OtherStep`'s fields are `OtherStepOld`'s and, since GETWIN-2, its
`noCallLoan`: no step of another thread changes a record the call's own
loan lends. -/
theorem otherStep_iff_noCallLoan {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} :
    (OtherStepOld A Ψ Q hf c p s s' ∧
      ∀ op : PendingOp, op.callLent = true → s'.g.pend.count op = s.g.pend.count op) ↔
      OtherStep A Ψ Q hf c p s s' := by
  constructor
  · rintro ⟨h, hnc⟩; cases h; constructor <;> first | assumption | exact envStep_iff.1 ‹_›
  · intro h; refine ⟨?_, h.noCallLoan⟩; cases h; constructor <;> first | assumption | exact envStep_iff.2 ‹_›


/-- **The old fields alone are `OtherStep` over records with no call
lender** (the compatibility statement before GETWIN-2, at the runs it
covered: no record lent by the call's own loan in flight on either side,
so `noCallLoan` holds, both counts zero). -/
theorem otherStep_iff {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hl : ∀ op : PendingOp, op.callLent = true → op ∉ s.g.pend ∧ op ∉ s'.g.pend) :
    OtherStepOld A Ψ Q hf c p s s' ↔ OtherStep A Ψ Q hf c p s s' :=
  ⟨fun h => otherStep_iff_noCallLoan.1 ⟨h, fun op hop => by
      rw [List.count_eq_zero_of_not_mem (hl op hop).2, List.count_eq_zero_of_not_mem (hl op hop).1]⟩,
    fun h => (otherStep_iff_noCallLoan.2 h).1⟩

/-! ## The statements kept: the aliases' types are the merged ones

`OtherStep.frame`, `OtherStep.discipline` and `Discipline.step` are now
derived from their `P` forms (`OtherStepP.frame`, `OtherStepP.discipline`,
`DisciplineP.step`, the last with its factored `hM`); their types are the
merged statements, copied verbatim from before `P`, `OtherStep.frame`'s
with the update's `UpdateKeeps` added to its update case since KEEPS (an
added conclusion in the current vocabulary, beside today's structural
`UpdateStep`; not the old frame-independent `keepQ` guarantee, which
the new update arm need not meet, `KeepsUpdate.keeps_direct`). -/

set_option linter.unusedVariables false in
example : type_of% @OtherStep.frame =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s),
    (∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ CountMove o.1.rc o'.1.rc) ∧
      (∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a) ∧
      ((∀ a o o', LRetained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o'.2 = o.2 ∨ SlotWrite o.2 o'.2 ∧ ∃ size w, o.2 = .sealed .thunk size w) ∨
        (∃ y o o', UpdateStep A Q c p s.g s'.g y o o' ∧ UpdateKeeps y hf ((Q, hf) :: Ψ) s.g s'.g) ∨
        (∃ x o b, s.g.V.heap x = some o ∧ SlotWrite o.2 b ∧
          s'.g.V.heap = s.g.V.heap.set x (o.1, b) ∧ s'.g.L = s.g.L ∧ s'.g.pend = s.g.pend ∧
          (∀ z, s.g.L.count (.stale x z) = 0) ∧ RefSwapOK Ψ Q hf c s.g x o b) ∨
        PendStep A c p s.g s'.g) := rfl

set_option linter.unusedVariables false in
example : type_of% @OtherStep.discipline =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s),
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv := rfl

set_option linter.unusedVariables false in
example : type_of% @Discipline.step =
    ∀ {Q : Nat → Prop} {hf : Nat → Nat} {Q₀ : Nat → Prop} {s s' : RunState} (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hinv' : s'.g.Inv)
    (hQD : ∀ a, Q a → a ∉ s'.g.D)
    (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
    (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
        s'.g.held q)
    (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      CountMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
    (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
    (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
    (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
    (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
    (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
    (hsh' : s'.g.DelShape)
    (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
    (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧
      (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D)
    (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
    (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
    (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
    (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
    (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
    (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hpend : PendingEdgesWF hf s')
    (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ (¬ s'.g.CallReserved x → ¬ Q x) ∧
        x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
    (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
    (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
    (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
    (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
    (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → ¬ Q x)
    (hsc : s'.g.SharedClosed) (htl : s'.ThreadLocal hf) (hnc : ∀ op ∈ s'.g.pend, op.callLent = false),
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc := rfl

/-! ## The projections under their merged names

The structures' projections keep their names at `P = ⊥` (`OtherStep.step`,
`Discipline.winNotQ`, …), at their merged types. -/

example {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') : EnvStep A Ψ Q hf c p s.g s'.g := OtherStep.step h

example {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (h : Discipline Q hf s) :
    ∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x := Discipline.winNotQ h

example {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (h : Discipline Q hf s) :
    s.g.SharedClosed := Discipline.sharedClosed h

example {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (h : Discipline Q hf s) :
    ∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x := Discipline.winNotQ (self := h)

/-- The constructors under their merged names. -/
example {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (h : Discipline Q hf s) : Discipline Q hf s :=
  Discipline.mk h.inv h.markHeld_le h.committed h.present h.notDeleting h.retained h.owned h.staleSource
    h.deletions h.tokens h.reserved h.marked h.reservedLive h.disjoint h.reservedPrivate
    h.markedShared h.pendingEdge h.markedHidden h.callParked h.callMark h.callOne h.pendWF
    h.pendPublic h.ledgerWF h.winNotQ h.sharedClosed h.threadLocal h.noCallLoan

example {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') : s'.mine = s.mine := OtherStep.mine_eq h

/-! ## Non-vacuity: a write of a protected shared object in `P`

`OwnForceShared`'s heap with the thunk `T` (`0x40`, multi-threaded) among
the protected objects (`Q'`): another thread's claim of `T`, a slot write
of a protected object, is an `OtherStepP` at `P = {T}` (`step₁P`), and
not an `OtherStep` (`P = ⊥`, `not_step₁`): at `⊥` the frame keeps the
body of every protected object (`OtherStep.frame`). At `P = {T}` the
frame gives the write as a `SharedWrite` (`step₁P_shared`), and the step
keeps the discipline at `P` (`disc₁P`), `Rely` on `Q' \ P`. -/

namespace NonVacuous

open LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnForceShared.Waiter

private abbrev A₀ : AddrProfile := .aarch64_va48

/-- The protected objects: the thunk `T` and the field `M`. -/
abbrev Q' : Nat → Prop := fun a => a = 0x40 ∨ a = 0x300

/-- The run index: the thunk `T`. -/
abbrev P₁ : Nat → Prop := (· = 0x40)

theorem disc₀' : Discipline Q' hf s₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · exact M_stable
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil rfl fun _ _ => by simp [s₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem step₁P : OtherStepP A₀ [] Q' P₁ hf c₁ p₁ s₀ s₁ := by
  have hv : s₀.g.V.heap 0x40 = some T₀ := rfl
  refine ⟨.write (x := 0x40) (o := T₀) (b := T₁.2) hv (.thunkClaim (by decide))
      (fun h => by cases h) (fun _ => rfl) (.inr (.inl ⟨⟨24, [0, 0x80], rfl⟩, by decide,
        fun _ _ hy _ => absurd hy (by rw [c₁_eq]; exact Nat.lt_irrefl 0)⟩)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => absurd hy (by rw [c₁_eq]; exact Nat.lt_irrefl 0)) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · rw [c₁_eq]; exact Nat.zero_le _
  · show c₁ q + 0 + hf q ≤ heldOf hl q
    rw [c₁_eq, hf_eq, held_eq]; split <;> split <;> omega
  · show c₁ q + 0 + hf q ≤ heldOf hl q
    rw [c₁_eq, hf_eq, held_eq]; split <;> split <;> omega
  · -- the thunk changes, which the other thread holds; the closure it
    -- gains a reference to hangs from it
    rcases hx with hx | hx
    · obtain rfl := V₁_ne' (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p₁_eq] at hx
      by_cases e : x = 0x80
      · subst e
        exact .inr (.inl (.edge (.root (.inl (show 0 + hf 0x40 + (0 + 0) + 0 < heldOf hl 0x40 by decide)))
          hv (by decide) trivial))
      · simp [e] at hx
  · -- no slot gains a reference
    by_cases e : x = 0x40
    · subst e; cases hx
      exact absurd hy (by simp [T₁, ObjBody.refs])
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from V₁_ne e] at hx
      rw [hx] at hy; simp at hy
  · obtain rfl := V₁_ne' (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x40
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from V₁_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- At `P = ⊥` the claim is not another thread's step: the frame would keep
`T`'s body. -/
theorem not_step₁ : ¬ OtherStep A₀ [] Q' hf c₁ p₁ s₀ s₁ := fun h => by
  have := ((h.frame disc₀').1 0x40 T₀ (tHdr, T₁.2) (.inl rfl) rfl rfl).1
  exact absurd (congrArg Prod.snd this) (by decide)

/-- At `P = {T}` the frame gives the claim as a `SharedWrite` of `T`. -/
theorem step₁P_shared : SharedWrite T₀ (tHdr, T₁.2) :=
  (((step₁P.frame (disc₀'.monoP fun _ h => h.elim)).1 0x40 T₀ (tHdr, T₁.2) (.inl rfl) rfl
    rfl).resolve_left fun ⟨e, _⟩ => absurd (congrArg Prod.snd e) (by decide)).2

/-- After the claim, a state of the discipline at `P = {T}`. -/
theorem disc₁P : DisciplineP Q' P₁ hf s₁ :=
  (step₁P.discipline (disc₀'.monoP fun _ h => h.elim)).2.1

/-- The count bound on the claimed thunk, in `Q' ∩ P₁`, outside the step's
`Rely` set: `OtherStepP.discipline`'s `RelyCount` on the whole of `Q'`. -/
example : RelyCount (hf 0x40) T₀.1.rc (tHdr, T₁.2).1.rc :=
  (step₁P.discipline (disc₀'.monoP fun _ h => h.elim)).2.2.2 0x40 T₀ (tHdr, T₁.2) (.inl rfl) rfl rfl
    (by decide)

end NonVacuous


/-! ## Non-vacuity: a get window on a protected ref in `P`

`GetWindow`'s opening of a window on the multi-threaded ref `g` (`0x100`),
with `g` and the box it holds (`0x40`) protected (`Q₂`) and `g` in the run
index (`P₂`): the opening is an `OtherStepP` (`otherDP`), into a state of
the discipline at `P₂` (`discDP'`) with the window open on `g`, a ref of
`Q₂ ∩ P₂`; the box, whose one stable path is `g`'s emptied slot, stays
retained through the window (`StableReach`, read through the window's
saved word, `GState.logHeap`). At `P = ⊥` no discipline protects `g` with
the window open (`GetWindow.protect_forced`), nor is the opening's window
premise met (`GetWindow.protected_excluded`). -/

namespace NonVacuousWindow

open LeanObjectModelTests.GlobalInv LeanObjectModelTests.GetWindow

private abbrev A₀ : AddrProfile := .aarch64_va48

/-- The protected objects: the ref `g` and its box. -/
abbrev Q₂ : Nat → Prop := fun a => a = 0x100 ∨ a = 0x40

/-- The run index: the ref `g`. -/
abbrev P₂ : Nat → Prop := (· = 0x100)

theorem discDP : DisciplineP Q₂ P₂ hf σD where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  winNotQ _ _ _ _ h := by simp [σD, sD, sC, s] at h
  inv := ⟨globalCount_of_check (l := l) (hl := [(0x100, 2)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · exact .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some (rfl : σD.g.logHeap 0x100 = some gb))
        (by decide) trivial
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σD, sD, sC, s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σD, sD, sC, s]) fun _ _ => by simp [σD, sD, sC, s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem otherDP : OtherStepP A₀ [] Q₂ P₂ hf (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σD τD := by
  refine ⟨.pending openD (fun x _ _ _ hne hq => by
    rcases hq with rfl | rfl
    · rfl
    · exact absurd (by simp [σD, τD, wD, wC, w, sD, sC, s]) hne), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σD, sD, sC, s, GState.writers]), rfl, .inr (.inl openD),
    fun _ h => absurd h (by simp [σD, sD, sC, s]),
    fun op hl => by
      cases op with
      | refGet x y b l =>
        cases l <;> simp [PendingOp.callLent] at hl
        simp [σD, τD, sD, wD, wC, sC, s, w]
      | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hf q + 0 + wD.pendHeld q + sD.L.count (.incPending q) ≤
      sD.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wD.winHeld q - sD.winHeld q)
    rw [hf_eq, heldD_eq, pendHeldD_eq, winHeldD_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [sD, sC, s, e₁, e₂]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedD hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inl (by decide))))
    · exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0, ObjBody.refs] at hy
    · rw [show τD.g.V.heap x = σD.g.V.heap x from offD e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedD hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0, ObjBody.refs] at hlt
    · rw [show τD.g.V.heap x = σD.g.V.heap x from offD e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- After the opening, a state of the discipline at `P₂`, the window open on `g`. -/
theorem discDP' : DisciplineP Q₂ P₂ hf τD := (otherDP.discipline discDP).2.1

example : PendingOp.refGet 0x100 0x40 .open (.parked 0x100) ∈ τD.g.pend ∧ Q₂ 0x100 ∧ P₂ 0x100 :=
  ⟨List.mem_singleton_self _, .inl rfl, rfl⟩

/-- The box stays retained through the window, read with its saved word. -/
example : StableReach hf τD.g 0x40 :=
  discDP'.retained 0x40 _ (.inr rfl) rfl (by decide)

/-- At `P = ⊥` no discipline protects `g` with the window open. -/
theorem not_disc : ¬ Discipline Q₂ hf τD := fun hd =>
  hd.winNotQ 0x100 0x40 .open (.parked 0x100) (List.mem_singleton_self _) (.inl rfl)

end NonVacuousWindow

/-! ## The old fields admit another thread's step on a call-lent record

`GetWindow`'s opening of a window on `g` (`openD`, another thread's
step), its record lent instead by the call's own loan (`.call []`,
`Lender.WinOK`'s call case): every field of `OtherStepOld` holds
(`otherOldE`, `otherD`'s proof), `OtherStep`'s `noCallLoan` does not, the
count of the call-lent record going from 0 to 1. So main's
`otherStep_iff`, with no premise, fails (`otherStep_iff_needs_noCallLent`),
at every one of its hypotheses: the old statement fails on a step the
model now excludes, and the restored `otherStep_iff` takes the premise
that no call-lent record is in flight on either side. -/

namespace CallLentWitness

open LeanObjectModelTests.GlobalInv LeanObjectModelTests.GetWindow

private abbrev A₀ : AddrProfile := .aarch64_va48

/-- `wD`, the window's record lent by the call's own loan. -/
def wE : GState := { wD with pend := [.refGet 0x100 0x40 .open (.call [])] }

def τE : RunState := ⟨wE, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The opening, the record lent by the call's loan. -/
theorem openE :
    PendStep A₀ (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sD wE := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .call [])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inr ⟨[], rfl, .inl rfl⟩), (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesD (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wE, wD, wC, w, sD, sC, heldOf, List.lookup, e, beq_false_of_ne e]

theorem pendHeldE_eq (q : Nat) : wE.pendHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wE, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e]

theorem winHeldE_eq (q : Nat) : wE.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wE, GState.winHeld, PendingOp.winParked, e]

/-- **The old fields hold** of the call-lent opening. -/
theorem otherOldE : OtherStepOld A₀ [] (fun _ => False) hf (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σD τE := by
  refine ⟨.pending openE (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σD, sD, sC, s, GState.writers]), rfl, .inr (.inl openE),
    fun _ h => absurd h (by simp [σD, sD, sC, s])⟩
  · show 0 + 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hf q + 0 + wE.pendHeld q + sD.L.count (.incPending q) ≤
      sD.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wE.winHeld q - sD.winHeld q)
    rw [hf_eq, heldD_eq, pendHeldE_eq, winHeldE_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [sD, sC, s, e₁, e₂]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedD hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inl (by decide))))
    · exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0, ObjBody.refs] at hy
    · rw [show τE.g.V.heap x = σD.g.V.heap x from offD e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedD hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0, ObjBody.refs] at hlt
    · rw [show τE.g.V.heap x = σD.g.V.heap x from offD e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **… and `OtherStep` does not hold**: its `noCallLoan` fails, the
call-lent record's count going from 0 to 1. -/
theorem not_otherE : ¬ OtherStep A₀ [] (fun _ => False) hf (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σD τE := fun h =>
  absurd (h.noCallLoan (.refGet 0x100 0x40 .open (.call [])) rfl) (by decide)

/-- **Main's `otherStep_iff` fails** at every one of its hypotheses. -/
theorem otherStep_iff_needs_noCallLent :
    ¬ ∀ {Ψ : RetPolicy} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState},
      OtherStepOld A₀ Ψ Q hf c p s s' ↔ OtherStep A₀ Ψ Q hf c p s s' :=
  fun h => not_otherE (h.mp otherOldE)

end CallLentWitness


/-! ## Non-vacuity: an ordinary exchange of a protected ref in `P`

`RelySteps.RefSwapRetained`'s `Ref.set` of the multi-threaded ref `g`
(`0x100`, the scalar it holds exchanged for the box `v`), with `g`
protected beside the box `0x40` (`Q₃`) and in the run index (`P₃`): the
exchange goes through `EnvStepP.write`'s `RefSwapOK` case at the full
`Q₃` (`swapOK₃`, each protected object retained after it), is an
`OtherStepP` (`step₃`), keeps the discipline at `P₃`, and is a
`SharedWrite` of `g` by the frame. -/

namespace NonVacuousRef

open LeanObjectModelTests.GlobalInv LeanObjectModelTests.RelySteps.RefSwapRetained
open LeanObjectModelTests.RelySteps.RefSet (g₁ c c_eq p p_eq)

private abbrev A₀ : AddrProfile := .aarch64_va48

/-- The protected objects: the box `0x40` and the ref `g`. -/
abbrev Q₃ : Nat → Prop := fun a => a = 0x40 ∨ a = 0x100

/-- The run index: the ref `g`. -/
abbrev P₃ : Nat → Prop := (· = 0x100)

theorem disc₃ : Discipline Q₃ hf s where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by rcases ha with rfl | rfl <;> exact .root (by decide)
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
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

theorem swapOK₃ : RefSwapOK [] Q₃ hf c s.g 0x100 g₀ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach_v hz
        exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      rcases hP with rfl | rfl <;> exact .root (by decide),
    fun _ op h => nomatch h⟩

theorem step₃ : OtherStepP A₀ [] Q₃ P₃ hf c p s s' := by
  have hv : s.g.V.heap 0x100 = some g₀ := rfl
  refine ⟨.write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr swapOK₃)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; (repeat' split) <;> omega
  · -- the stored `v` is multi-threaded already
    rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + hf q ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · show c q + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · -- only `g` changes, which the writer holds a reference to
    rcases hx with hx | hx
    · obtain rfl := heap_ne (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · -- the one reference gained is `g`'s to `v`, which the thread holds
    by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [s, V₀, l, g₀, g₁, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, Ne.symm ey] at hy
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := heap_ne (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · -- the one object written, `g`, is multi-threaded: shared
    by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- The exchange keeps the discipline at `P₃`. -/
example : DisciplineP Q₃ P₃ hf s' := (step₃.discipline (disc₃.monoP fun _ h => h.elim)).2.1

/-- The frame gives the exchange as a `SharedWrite` of `g`. -/
example : SharedWrite g₀ (g₀.1, g₁.2) :=
  (((step₃.frame (disc₃.monoP fun _ h => h.elim)).1 0x100 g₀ (g₀.1, g₁.2) (.inr rfl) rfl
    rfl).resolve_left fun ⟨e, _⟩ => absurd (congrArg Prod.snd e) (by decide)).2

/-- At `P = ⊥` the exchange is not another thread's step: the frame would keep `g`'s body. -/
example : ¬ OtherStep A₀ [] Q₃ hf c p s s' := fun h => by
  have := ((h.frame disc₃).1 0x100 g₀ (g₀.1, g₁.2) (.inr rfl) rfl rfl).1
  exact absurd (congrArg Prod.snd this) (by decide)

end NonVacuousRef

end LeanObjectModelTests.EnvStepP
