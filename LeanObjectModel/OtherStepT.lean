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
the operations in flight, and three rules more: two for the call running
the split increments itself (`OwnStepS`): the call's thread `t`'s checks
(`callChecks`) and the call's edge writers, by destination (`cw`,
`callWriters`), are no other thread's to open, land, advance or close; and
one for the split tests: a check another thread opens is on an object it
reaches (`checkAccess`).
`EdgeWriter` names no thread, so which writers are the call's is the
parameter `cw`, at each step: the run (`GRunS`) sets it to the destinations
of the writers the call's own steps started and that are still in flight,
so an address another thread's writer used, freed and reused by the call
for a writer of its own is the call's only from the call's start.

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A shared body's fixed slots: those out of which no other thread's
step loses an edge while the call holds the object (`ObjBody.stable`'s, a
thunk's closure slot dropped, and a ref's word dropped too: another
thread may swap a shared ref's word, `EnvStepP.write`, and an open get
window exchanges it, `PendStep.getOpen`). The slots kept may still gain
an edge: another thread may publish a shared thunk's value into its
value slot (`SlotWrite.thunkValue`). An unshared body keeps all its
slots (`LeanHeap.fixed`). -/
def ObjBody.fixed : ObjBody → ObjBody
  | .sealed .thunk size [v, _] => .sealed .thunk size [v, 0]
  | .sealed .ref size [_] => .sealed .ref size [0]
  | b => b

/-- The heap with each body's fixed slots alone: a shared object's
(`isUnshared` false) `ObjBody.fixed`, an unshared object's every slot (no
other thread writes an unshared object the call reaches; it is the call's
thread's alone, `DisciplineS.threadLocal`). What is kept across other
threads' steps is that no edge out of a fixed slot is lost, not that the
slots are unchanged (`OtherStepP.fixed_le`). -/
def LeanHeap.fixed (H : LeanHeap) : LeanHeap :=
  fun x => (H x).map fun o => (o.1, if isUnshared o.1.rc then o.2 else o.2.fixed)

/-- **An edge writer ready to test its target's count** (trusted,
docs/TRUST.md; OPSPLIT 3): one of its outstanding slots (`EdgeWriter.out`,
stored and owed) holds `a`, and a fill has stored every slot. A copy
(`lean_copy_expand_array`'s shared path, object.cpp:2440-2443) stores each
slot and then increments its element, `lean_inc`, before the next store; a
fill (`lean_mk_array`, object.cpp:2410-2420) stores all its slots and then
increments its argument once, `lean_inc_n(v, sz - 1)` (its first slot takes
the argument's own reference, `EdgeWriter.movesIn`, and is never owed). So
a writer's test is on a slot's word, after its store, and a fill's after its
last store. -/
def EdgeWriter.CheckReady (g : GState) (w : EdgeWriter) (a : Nat) : Prop :=
  (∃ k ∈ w.out, g.slotWord w.dst k = a) ∧ ∀ v, w.op = .fill v → w.cursor = w.size

/-- **What the other threads reach through fixed slots** (trusted,
docs/TRUST.md; OPSPLIT 3): `OtherAccessible` over the bodies' fixed slots
(`LeanHeap.fixed`), its roots unchanged: the references the other threads
use, and persistent objects off the deletion list. A thread's passed test
reads the count of an object it holds or borrows through a constructor's
field, a forced thunk's value or an unshared ref's word; a word read from a
shared ref comes with its own reference (`lean_st_ref_get`'s exchange
window, io.cpp:1531-1545: its increment is `PendStepX.getCheck`'s, a
pending increment, no check record), so no check is opened through it. -/
abbrev OtherStableReach (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap.fixed s.g.L (fun _ => True) fun r =>
    s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) < s.g.held r ∨
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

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
  operation's own step (`OpStepX`): a `PendStepX` step or `WriterSettle` changes its
  record alone, a `WriterLand` both advances its writer's `out` and retires the
  `staleCheck` record of its checked add; or by a checked add's landing
  (`CheckedLand`), which retires its `staleCheck` record alone (`CheckedLand.pend`). -/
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
  /-- **A check it opens is on an object it reaches**: a passed test
  (`PendStepX.staleCheck`) reads the count word of an object the testing
  thread holds or borrows, so the target of a check it opens
  (`PendingOp.staleCheck`, the record's multiplicity raised) is reached
  through fixed slots from references the other threads use
  (`OtherStableReach`: not through a shared ref's word, read with its own
  reference in a get window), or held by a slot one of the other threads'
  edge writers is ready to test (`EdgeWriter.CheckReady`, a destination not
  the call's: a copy's element increment after the slot's store, a fill's
  after its last store; not what the writer reaches through the source it
  parks, whose objects the copy does not test).
  Not from an object being deleted alone (`DelAccess`): a deletion only
  decrements the children it reaches (`dec`, `lean_del_core_other`,
  `lean_del_core`, object.cpp:340-350, 386-439), running no increment test. The access rule (`access`) does not
  cover it: opening a check changes no object and produces no reference. -/
  checkAccess : ∀ t' a, s.g.pend.count (.staleCheck t' a) < s'.g.pend.count (.staleCheck t' a) →
    OtherStableReach hf s a ∨ ∃ w ∈ s.g.writers, ¬ cw w.dst ∧ w.CheckReady s.g a
  /-- **The call's get window is its own** (GETWIN-2): no step of another
  thread opens, advances or closes it, so which ref the call's window is on
  (`RunState.callWin`) is kept, and so is each get window record on that ref
  (the call's: `DisciplineS.callWin`). The window is the call's thread's,
  inside `lean_st_ref_get`'s shared branch (src/runtime/io.cpp at the pin
  4b0b4e96, lines 1531-1547): the word it exchanged out at 1539 is `val`, a
  local of the getter's frame, and the same thread restores it at 1542.
  Another thread's get on the ref reads null there and spins (1539-1540),
  changing nothing (a failed exchange is no step of a finite trace). Its put
  into the null slot the window leaves is not excluded by the runtime:
  `lean_st_ref_put` exchanges unconditionally and only asserts the old word
  null (io.cpp:1576-1585), which an open window's slot meets. The model
  excludes it as the client protocol does, by the premise that no get window
  is open on the ref: another thread's write (`EnvStepX.write`'s last
  premise) and the call's own exchange (`OwnRefx.noWin`). -/
  callWin : s'.callWin = s.callWin
  callWinRec : ∀ y, s.callWin = some y → ∀ op : PendingOp, op.getWord? y ≠ none →
    s'.g.pend.count op = s.g.pend.count op
  /-- **It lends no get window with the call's loan** (`Lender.call`,
  `PendingOp.callLent`): the call's loan is the call's thread's borrow of its
  own window's receiver; another thread lends its windows from what it holds
  or a persistent object, and does not step the call's window (the getter's
  local, above). No record so lent changes multiplicity. Its own steps on
  the lent value's multi-threaded count (increments, decrements) are steps
  on the object, not of the record, and stay admitted. -/
  noCallLoan : ∀ op : PendingOp, op.callLent = true → s'.g.pend.count op = s.g.pend.count op := by
    first
      | (intro _ _; rfl)
      | (intro _ _; simp_all)

/-! ### The projection to `OtherStepP` -/

theorem PendingOp.StaleDrop.count_of_not_stale {P P' : List PendingOp} (h : PendingOp.StaleDrop P P')
    {op : PendingOp} (hop : op.isStale = false) : P'.count op = P.count op := by
  induction h with
  | refl => rfl
  | erase t a _ ih =>
    rw [List.count_erase, ih]
    have : (PendingOp.staleCheck t a == op) = false := by
      rw [beq_eq_false_iff_ne]; intro e; rw [← e] at hop; simp [PendingOp.isStale] at hop
    simp [this]

/-- An operation's own step changing a record reached from `x` is a `PendStep`
when the step is a legacy one. -/
theorem EnvStepP.opStep {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {g g' : GState}
    (hP : EnvStepP A Ψ Q P hf c p g g') {x : Nat}
    (h : ∃ op ∈ g.pend, g'.pend.count op ≠ g.pend.count op ∧ g.OpReach op x) :
    PendStep A c p g g' ∧ ∃ op ∈ g.pend, g'.pend.count op ≠ g.pend.count op ∧ g.OpReach op x := by
  obtain ⟨op, hm, hne, hr⟩ := h
  refine ⟨?_, op, hm, hne, hr⟩
  rcases hP.pend_eq with e | e | e
  · exact absurd (by rw [e]) hne
  · exact e
  · cases hs : op.isStale
    · exact absurd (PendingOp.StaleDrop.count_of_not_stale e.pend hs) hne
    · exact absurd hr (GState.not_opReach_of_stale hs x)

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop} {hf c p : Nat → Nat}

/-- **A step of `OtherStepT` whose step is a legacy one is an `OtherStepP`
step.** -/
theorem OtherStepT.toP {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s')
    (hP : EnvStepP A Ψ Q P hf c p s.g s'.g) : OtherStepP A Ψ Q P hf c p s s' where
  step := hP
  notCall := h.notCall
  notPending := h.notPending
  mine_eq := h.mine_eq
  access x hx := by
    rcases h.access x hx with h1 | h1 | h1 | h1 | h1 | ⟨-, h1⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl h1)))
    · exact .inr (.inr (.inr (.inr (.inl h1))))
    · exact .inr (.inr (.inr (.inr (.inr (hP.opStep h1)))))
  stores x o' y hx hlt := by
    rcases h.stores x o' y hx hlt with h1 | h1 | ⟨-, h1⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hP.opStep h1))
  notHeld := h.notHeld
  visibleGain := h.visibleGain
  mineTok_eq := h.mineTok_eq
  hfTok_eq := h.hfTok_eq
  tokens := h.tokens
  staleRule := h.staleRule
  reserved := h.reserved
  newReserved := h.newReserved
  writerFrame := h.writerFrame
  callMarks := h.callMarks
  pend_eq := hP.pend_eq
  pendFrame := h.pendFrame
  noCallLoan := h.noCallLoan

/-- A deletion's step does not read the operations in flight after it. -/
theorem DelStep.pend_any {c : Nat → Nat} {g g' : GState} (h : DelStep A c g g') (X : List PendingOp) :
    DelStep A c g { g' with pend := X } := by
  cases h
  all_goals first
    | (apply DelStep.start <;> assumption) | (apply DelStep.scanLive <;> assumption)
    | (apply DelStep.scanFinal <;> assumption) | (apply DelStep.scanCheck <;> assumption)
    | (apply DelStep.scanCommit <;> assumption) | (apply DelStep.scanAbort <;> assumption)
    | (apply DelStep.free <;> assumption) | (apply DelStep.pop <;> assumption)
    | (apply DelStep.finish <;> assumption)

theorem staleCheck_parked (t a q : Nat) : (PendingOp.staleCheck t a).parked q = 0 := rfl
theorem staleCheck_winParked (t a q : Nat) : (PendingOp.staleCheck t a).winParked q = 0 := rfl

theorem pendHeld_erase_staleCheck {g : GState} {t a : Nat} (hm : .staleCheck t a ∈ g.pend) (q : Nat) :
    GState.pendHeld { g with pend := g.pend.erase (.staleCheck t a) } q = g.pendHeld q := by
  unfold GState.pendHeld
  have := List.sum_map_erase (F := fun op => op.parked q) hm
  simp only [staleCheck_parked] at this; simpa using this

theorem winHeld_erase_staleCheck {g : GState} {t a : Nat} (hm : .staleCheck t a ∈ g.pend) (q : Nat) :
    GState.winHeld { g with pend := g.pend.erase (.staleCheck t a) } q = g.winHeld q := by
  unfold GState.winHeld
  have := List.sum_map_erase (F := fun op => op.winParked q) hm
  simp only [staleCheck_winParked] at this; simpa using this

theorem writers_erase_staleCheck (g : GState) (t a : Nat) :
    GState.writers { g with pend := g.pend.erase (.staleCheck t a) } = g.writers :=
  List.filterMap_erase_of_none (f := PendingOp.writer?) rfl g.pend

theorem keptAt_erase_staleCheck (g : GState) (t a : Nat) (op : PendingOp) :
    op.keptAt { g with pend := g.pend.erase (.staleCheck t a) } = op.keptAt g := by
  cases op with
  | refGet x w b l =>
    simp only [PendingOp.keptAt,
      List.mem_erase_of_ne (show PendingOp.refGet x w b l ≠ PendingOp.staleCheck t a from fun e => by cases e)]
  | _ => rfl

/-- Erasing a `staleCheck` record keeps the multiplicity of a record lent
by the call's loan (a get record). -/
theorem count_erase_staleCheck_callLent {l : List PendingOp} {t a : Nat} {op : PendingOp}
    (hl : op.callLent = true) : (l.erase (.staleCheck t a)).count op = l.count op := by
  have hne : (PendingOp.staleCheck t a == op) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; simp [PendingOp.callLent] at hl
  simp [List.count_erase, hne]

/-- **A step of `OtherStepT` whose legacy image is two steps** (a checked
landing whose adjustments kept its record): two `OtherStepP` steps, through
the state after it with the record still in flight. -/
theorem OtherStepT.toP₂ {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s') {g₂ : GState}
    {t' a : Nat} (hP : EnvStepP A Ψ Q P hf c p s.g g₂) (hc : c = fun _ => 0)
    (hab : PendStep A (fun _ => 0) (fun _ => 0) g₂ s'.g) (hm : .staleCheck t' a ∈ g₂.pend)
    (e : s'.g = { g₂ with pend := g₂.pend.erase (.staleCheck t' a) })
    (hne : s'.g.pend ≠ s.g.pend)
    (hinc : ∀ q, s'.g.L.count (.incPending q) = s.g.L.count (.incPending q))
    (hw : ∀ w ∈ g₂.writers, w.dst ∉ g₂.D ∧ ¬ g₂.Reserved w.dst)
    (hkD : ∀ op ∈ g₂.pend, ∀ y ∈ op.keptAt s'.g, (g₂.V.heap y).isSome → y ∉ g₂.D) :
    OtherStepP A Ψ Q P hf c p s { s' with g := g₂ } ∧
      OtherStepP A Ψ Q P hf (fun _ => 0) (fun _ => 0) { s' with g := g₂ } s' := by
  obtain ⟨g', m', mt', ht', cw'⟩ := s'
  simp only at e
  subst e
  subst hc
  have hheld := hP.held
  -- an operation changed by the step to the erased state, reached from `x`, is one changed to `g₂`
  have hop : ∀ x, (∃ op ∈ s.g.pend, (g₂.pend.erase (.staleCheck t' a)).count op ≠ s.g.pend.count op ∧
      s.g.OpReach op x) → ∃ op ∈ s.g.pend, g₂.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x := by
    rintro x ⟨op, hm', hne', hr⟩
    refine ⟨op, hm', ?_, hr⟩
    cases hs : op.isStale
    · rw [List.count_erase] at hne'
      have : (PendingOp.staleCheck t' a == op) = false := by
        rw [beq_eq_false_iff_ne]; intro e; rw [← e] at hs; simp [PendingOp.isStale] at hs
      simpa [this] using hne'
    · exact absurd hr (GState.not_opReach_of_stale hs x)
  have hmark : ∀ {Q' : Nat → Prop}, ¬ MarkSplit A Q' s.g { g₂ with pend := g₂.pend.erase (.staleCheck t' a) } :=
    fun hs => hne hs.pend_eq
  have hclean : ¬ MarkCleanup A (fun _ => 0) s.g { g₂ with pend := g₂.pend.erase (.staleCheck t' a) } :=
    fun hs => hne hs.pend_eq
  refine ⟨?_, ?_⟩
  · exact {
      step := hP
      notCall := h.notCall
      notPending := fun q => by
        have := h.notPending q
        simp only [pendHeld_erase_staleCheck hm, winHeld_erase_staleCheck hm] at this
        exact this
      mine_eq := h.mine_eq
      access := fun x hx => by
        rcases h.access x hx with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl ⟨by simpa using h1.pend_any g₂.pend, h2⟩))
        · exact absurd h1 hmark
        · exact absurd h1 hclean
        · exact .inr (.inr (.inr (.inr (.inr (hP.opStep (hop x h1))))))
      stores := fun x o' y hx hlt => by
        rcases h.stores x o' y hx hlt with h1 | h1 | ⟨-, h1⟩
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (hP.opStep (hop y h1)))
      notHeld := h.notHeld
      visibleGain := h.visibleGain
      mineTok_eq := h.mineTok_eq
      hfTok_eq := h.hfTok_eq
      tokens := h.tokens
      staleRule := h.staleRule
      reserved := fun x hx hch => by
        rcases h.reserved x hx hch with h1 | ⟨h1, -⟩
        · exact absurd h1 hmark
        · exact absurd h1 hclean
      newReserved := h.newReserved
      writerFrame := fun w hw hw' => h.writerFrame w hw (by rw [writers_erase_staleCheck]; exact hw')
      callMarks := h.callMarks
      pend_eq := hP.pend_eq
      pendFrame := fun op hop' y hy => by
        rw [← keptAt_erase_staleCheck g₂ t' a] at hy
        exact h.pendFrame op hop' y hy
      noCallLoan := fun op hl => by
        have h1 := h.noCallLoan op hl
        simp only at h1
        rw [count_erase_staleCheck_callLent hl] at h1
        exact h1 }
  · exact {
      step := .pending hab fun x w b l hne' => absurd (by
        show (g₂.pend.erase _).count _ = _
        rw [List.count_erase]; simp) hne'
      notCall := fun q => by
        have h1 := h.notCall q; have h2 := hheld q
        have hme : m' = s.mine := h.mine_eq
        show 0 + m' q + hf q + _ ≤ g₂.held q
        rw [hme]; dsimp only at h1 h2 ⊢; omega
      notPending := fun q => by
        have h1 := h.notPending q; have h2 := hheld q; have h3 := hinc q
        have hme : m' = s.mine := h.mine_eq
        simp only at h1 h3
        rw [hme]
        have hmin : ∀ u v : Nat, min u v ≤ u := fun u v => Nat.min_le_left u v
        have := hmin (p q + (s.g.L.count (.incPending q) - g₂.L.count (.incPending q)))
          ((GState.winHeld { g₂ with pend := g₂.pend.erase (.staleCheck t' a) } q) - s.g.winHeld q)
        show _ ≤ g₂.held q + min (0 + (g₂.L.count (.incPending q) - g₂.L.count (.incPending q))) _
        simp only [Nat.sub_self, Nat.add_zero, Nat.zero_le, Nat.min_eq_left, Nat.zero_add]
        (try dsimp only at h1); (try dsimp only at h2); (try dsimp only at h3)
        (try dsimp only at this); (try dsimp only)
        omega
      mine_eq := rfl
      access := fun x hx => by
        rcases hx with hx | hx
        · rcases hx with hx | ⟨o, ho, hag⟩
          · exact absurd rfl hx
          · exact absurd (fun _ _ _ => rfl) hag
        · exact absurd hx (Nat.lt_irrefl 0)
      stores := fun x o' y hx hlt => by
        have hx' : g₂.V.heap x = some o' := hx
        rw [hx'] at hlt; simp at hlt
      notHeld := fun x o _ _ hch => by
        rcases hch with hch | ⟨o, _, hag⟩
        · exact absurd rfl hch
        · exact absurd (fun _ _ _ => rfl) hag
      visibleGain := fun x o o' y hx hx' hlt _ _ => by
        simp only at hx'; rw [hx] at hx'; cases hx'; exact absurd hlt (Nat.lt_irrefl _)
      mineTok_eq := rfl
      hfTok_eq := rfl
      tokens := fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
      staleRule := fun _ _ _ _ hne' => absurd rfl hne'
      reserved := fun x _ hch => by
        rcases hch with hch | ⟨_, e⟩ | ⟨h1, h2⟩
        · rcases hch with hch | ⟨o, _, hag⟩
          · exact absurd rfl hch
          · exact absurd (fun _ _ _ => rfl) hag
        · exact absurd rfl e
        · exact absurd h1 h2
      newReserved := fun _ hx hn => absurd hx hn
      writerFrame := fun w hw₂ _ => ⟨rfl, (hw w hw₂).1, (hw w hw₂).2, fun _ => rfl⟩
      callMarks := rfl
      pend_eq := .inr (.inl hab)
      pendFrame := fun op hop' y hy o ho =>
        ⟨⟨o, ho, rfl, id, fun _ => id⟩, hkD op hop' y hy (by rw [ho]; rfl), fun _ => rfl⟩
      noCallLoan := fun op hl => by
        show (g₂.pend.erase _).count _ = _
        exact count_erase_staleCheck_callLent hl }

/-- What a checked landing keeps: the deletion list, the markings, the ledger,
and which addresses are live. -/
theorem CheckedLand.frame {t a n : Nat} {s s' : GState} (h : CheckedLand A t a n s s') :
    s'.D = s.D ∧ s'.marks = s.marks ∧ s'.L = s.L ∧ ∀ y, (s'.V.heap y = none ↔ s.V.heap y = none) := by
  obtain ⟨-, hk1, -, -, s₂, ⟨g₁, hp, ha, -, hD, -, -, -, hmarks⟩, -, hL, e⟩ := h
  subst e
  obtain ⟨o, -, -, -, -, -, -, hi, -⟩ := prim_incRefN rfl rfl hk1 hp.1
  refine ⟨by rw [show s₂.D = _ from hD, hp.2.2.1], by rw [show s₂.marks = _ from hmarks, hp.2.2.2.2.2.2.2.1],
    hL, fun y => ?_⟩
  show s₂.V.heap y = none ↔ _
  rw [ha.none_iff]
  obtain ⟨o', -, hV, -⟩ := hi
  rw [hV]; exact LeanHeap.setRc_none

/-- What a writer's checked landing keeps: the deletion list, the markings,
the pending acquisitions, and which addresses are live. -/
theorem WriterLand.frame {t : Nat} {w : EdgeWriter} {a k : Nat} {s s' : GState}
    (h : WriterLand A t w a k s s') :
    s'.D = s.D ∧ s'.marks = s.marks ∧ (∀ q, s'.L.count (.incPending q) = s.L.count (.incPending q)) ∧
      ∀ y, (s'.V.heap y = none ↔ s.V.heap y = none) := by
  obtain ⟨-, s₁, hcl, hV, -, -, hL, hD, -, -, -, hmarks, -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hcl.frame
  refine ⟨by rw [hD, h1], by rw [hmarks, h2], fun q => ?_, fun y => by rw [hV]; exact h4 y⟩
  change s'.L = eraseN (.edgeInc w.dst a) k s₁.L at hL
  rw [hL, count_eraseN, h3]; simp

theorem keptAt_mapWriter {w w' : EdgeWriter} (hop : w'.op = w.op) (g : GState) (op₀ : PendingOp) :
    (if op₀ = .writer w then .writer w' else op₀).keptAt g = op₀.keptAt g := by
  by_cases h : op₀ = .writer w
  · subst h; simp [PendingOp.keptAt, PendingOp.nodes, EdgeWriter.nodes, hop]
  · simp [h]

theorem writers_mapWriter {w w' w₁ : EdgeWriter} {P : List PendingOp}
    (h : w₁ ∈ (mapWriter w w' P).filterMap PendingOp.writer?) :
    w₁ ∈ P.filterMap PendingOp.writer? ∨ (w₁ = w' ∧ PendingOp.writer w ∈ P) := by
  obtain ⟨op, hm, hw⟩ := List.mem_filterMap.mp h
  obtain ⟨op₀, hm₀, rfl⟩ := List.mem_map.mp hm
  by_cases e : op₀ = .writer w
  · subst e; simp only [↓reduceIte, PendingOp.writer?, Option.some.injEq] at hw
    exact .inr ⟨hw.symm, hm₀⟩
  · simp only [e, ↓reduceIte] at hw
    exact .inl (List.mem_filterMap.mpr ⟨op₀, hm₀, hw⟩)

theorem pend_ne_of_erase {P P₂ : List PendingOp} {r : PendingOp} (hm : r ∈ P₂)
    (hl : P₂.length = P.length) : P₂.erase r ≠ P := fun e => by
  have := List.length_erase_of_mem hm
  rw [e, hl] at this
  have : 0 < P.length := by rw [← hl]; exact List.length_pos_of_mem hm
  omega

/-- **A step of `OtherStepT` as steps of `OtherStepP`**: one; or two, through
the state after it with its record still in flight, for a checked landing
whose adjustments kept the record (`EnvStepX.legacy`); or, for a writer's
checked landing of part of its outstanding slots, none. From a state whose
writers' destinations are off the deletion list and reserved by no marking
(`EdgeWriter.WF`'s `notD`, `notReserved`). -/
theorem OtherStepT.legacy {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s')
    (hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst) :
    OtherStepP A Ψ Q P hf c p s s' ∨
      (∃ s₂ : RunState, s₂.callWin = s'.callWin ∧ OtherStepP A Ψ Q P hf c p s s₂ ∧
        OtherStepP A Ψ Q P hf (fun _ => 0) (fun _ => 0) s₂ s' ∧
        ∃ t' a, s'.g.pend = s₂.g.pend.erase (.staleCheck t' a)) ∨
      (∃ t' w a k, k < w.out.length ∧ WriterLand A t' w a k s.g s'.g) := by
  rcases h.step.legacy with hP | ⟨g₂, t', a, hP, hc, hab, hm, e, hk⟩ | hpart
  · exact .inl (h.toP hP)
  · refine .inr (.inl (let H := h.toP₂ hP hc hab hm e ?_ ?_ ?_ ?_
      ⟨{ s' with g := g₂ }, rfl, H.1, H.2, t', a, congrArg GState.pend e⟩))
    · rw [e]
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · exact pend_ne_of_erase hm (by rw [hp2])
      · exact pend_ne_of_erase hm (by rw [hp2, List.length_map])
    · rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
      · intro q; rw [hcl.frame.2.2.1]
      · exact hwl.frame.2.2.1
    · -- the writers' destinations at `g₂`
      have hDm : g₂.D = s.g.D ∧ g₂.marks = s.g.marks := by
        have hD' : g₂.D = s'.g.D := by rw [e]
        have hm' : g₂.marks = s'.g.marks := by rw [e]
        rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
        · exact ⟨hD'.trans hcl.frame.1, hm'.trans hcl.frame.2.1⟩
        · exact ⟨hD'.trans hwl.frame.1, hm'.trans hwl.frame.2.1⟩
      intro w₁ hw₁
      have hres : g₂.Reserved w₁.dst ↔ s.g.Reserved w₁.dst := by
        unfold GState.Reserved; rw [hDm.2]
      rw [hDm.1, hres]
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · exact hwf w₁ (by unfold GState.writers; rw [← hp2]; exact hw₁)
      · unfold GState.writers at hw₁; rw [hp2] at hw₁
        rcases writers_mapWriter hw₁ with h1 | ⟨rfl, h2⟩
        · exact hwf w₁ h1
        · exact hwf w (List.mem_filterMap.mpr ⟨_, h2, rfl⟩)
    · -- the lenders' objects at `g₂`
      intro op hop y hy hsome
      have hD' : g₂.D = s'.g.D := by rw [e]
      have hV' : g₂.V = s'.g.V := by rw [e]
      rw [hD']
      have hdom : ∀ y, (s'.g.V.heap y = none ↔ s.g.V.heap y = none) := by
        rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
        · exact hcl.frame.2.2.2
        · exact hwl.frame.2.2.2
      have hs : ∃ o, s.g.V.heap y = some o := by
        cases hsv : s.g.V.heap y with
        | none => have := (hdom y).mpr hsv; rw [hV', this] at hsome; simp at hsome
        | some o => exact ⟨o, rfl⟩
      obtain ⟨o, ho⟩ := hs
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · rw [hp2] at hop; exact (h.pendFrame op hop y hy o ho).2.1
      · rw [hp2] at hop
        obtain ⟨op₀, hm₀, rfl⟩ := List.mem_map.mp hop
        rw [keptAt_mapWriter (w := w) (w' := { w with out := [] }) rfl] at hy
        exact (h.pendFrame op₀ hm₀ y hy o ho).2.1
  · exact .inr (.inr hpart)

end LeanObjectModel
