/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.EnvStepX

/-!
# Other threads' steps as a call sees them, increments split (OPSPLIT 3, part 2)

`OtherStepT t cw` is `OtherStepP` over `EnvStepX`: the same rules, field
for field, with the step an `EnvStepX` one, an operation in flight's own step
(the access, stores and `pend_eq` rules' exception) an `OpStepX` (a
`PendStepX` step, or an edge writer's settling step, `WriterSettle`,
`WriterLand`), a checked landing (`CheckedLand`) among the steps that change
the operations in flight, and two rules more, for the call running the
split increments itself (`OwnStepS`): the call's thread `t`'s checks
(`callChecks`) and the call's edge writers, by destination (`cw`,
`callWriters`), are no other thread's to open, land, advance or close.
`EdgeWriter` names no thread, so which writers are the call's is the
parameter `cw`, a premise of the run.

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **An operation in flight's own step, increments split** (trusted,
docs/TRUST.md; OPSPLIT 3): a `PendStepX` step, or an edge writer's settling
step (`WriterSettle`, `WriterLand`), which consumes and produces none of the
thread's references (the writer's slots take them). -/
def OpStepX (A : AddrProfile) (c p : Nat → Nat) (s s' : GState) : Prop :=
  PendStepX A c p s s' ∨
    (((∃ w a k, WriterSettle A w a k s s') ∨ ∃ t w a k, WriterLand A t w a k s s') ∧
      c = (fun _ => 0) ∧ p = (fun _ => 0))

/-- **The other threads' steps, increments split, as a call sees them**
(trusted, docs/TRUST.md; OPSPLIT 3): `OtherStepP`'s rules (see its
docstring) over `EnvStepX`, and the call's thread's checks and the call's
edge writers left alone (the module docstring). -/
structure OtherStepT (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (t : Nat) (cw : Nat → Prop)
    (hf c p : Nat → Nat) (s s' : RunState) : Prop where
  /-- The modelled step of the other threads. -/
  step : EnvStepX A Ψ Q P hf c p s.g s'.g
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
  or, for an operation in flight's own step alone (`OpStepX`, the operation the one
  whose record it changes), is one that operation reaches (`GState.OpReach`: it holds
  or borrows it through its lender), not another operation's. -/
  access : ∀ x, (s.g.Changed s'.g x ∨ 0 < p x) →
    s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x) ∨
      (MarkSplit A Q s.g s'.g ∧ s.g.Reserved x) ∨ (MarkCleanup A c s.g s'.g ∧ s.g.ParkedReach x) ∨
      (OpStepX A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x)
  /-- Each object an object it writes gains slots to was absent before it or is
  reached through references the other threads use (`OtherAccessible`), or, for an
  operation in flight's own step alone (`OpStepX`), is one that operation reaches
  (`GState.OpReach`: an edge writer's source words and fill argument). -/
  stores : ∀ x o' y, s'.g.V.heap x = some o' →
    ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y →
    s.g.V.heap y = none ∨ OtherAccessible hf s y ∨
      (OpStepX A c p s.g s'.g ∧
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
  writer's own (`OpStepX`, whose record then changes): its references (`held`, all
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
  operation's own step (`OpStepX`), which changes its record alone, or by a checked
  add's landing (`CheckedLand`), which retires its `staleCheck` record alone
  (`CheckedLand.pend`). -/
  pend_eq : s'.g.pend = s.g.pend ∨ OpStepX A c p s.g s'.g ∨ ∃ t' a n, CheckedLand A t' a n s.g s'.g
  /-- What an operation in flight's lender hangs from (`PendingOp.nodes`: a chain's
  objects) keeps its body, stays off the deletion list and keeps its `stale` entries:
  the paused thread holds the chain's root, or it is persistent, and reads through it.
  Its count may move, but for a persistent one. -/
  pendFrame : GState.PendKept s.g s'.g
  /-- **The call's checks are its own**: no step of the other threads opens,
  lands or closes a check of the call's thread `t` (`PendingOp.staleCheck t a`):
  between the call's passed test and its add only other threads step. -/
  callChecks : ∀ a, s'.g.pend.count (.staleCheck t a) = s.g.pend.count (.staleCheck t a)
  /-- **The call's edge writers are its own**: a writer whose destination is the
  call's (`cw`) is neither started, stored to, settled nor finished by another
  thread: its record's multiplicity is kept. -/
  callWriters : ∀ w : EdgeWriter, cw w.dst → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)

end LeanObjectModel
