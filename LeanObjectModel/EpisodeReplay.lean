/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ActorWitness
public import LeanObjectModel.SeqOn
public import LeanObjectModel.DisciplineS
public import LeanObjectModel.RuntimeFacts

/-!
# A run's counts replayed, and the episode budget (OPSPLIT 3, OP3-6a)

`Replay C h W s tr`: a count history `h` (`History`, an entry snapshot
and one block per step of the trace `tr`) replays the run from `s`. Each
cut of the history (`History.cuts`, the entry and the snapshot after each
block) is a snapshot of the live counts off the deletion list
(`Snapshot.live`, each with the episode spend it carries, `Cell.spent`)
and of the positive checked adds in flight (`Snapshot.opened`, each a
`Ticket` with its amount); it agrees with the run's state at that cut
(`Snapshot.matches`: the counts, and the tickets' records the operations
in flight that are positive checked adds, as a multiset). Each block is a
count motion (`Move`: ordinary, a ticket opened, a ticket landed) and,
for the call's own step, a label (`CallLabel`) naming which of the call's
operations it is; the step is then that operation's model edge
(`CallImage`), and another thread's step any `OtherStepT` edge with the
block's motion (`EnvImage`). The count history is a replay
(`CountReplay`): each block moves the snapshot as `Move.replay` admits.

**The call's own steps are attributed to its operations' model edges;
the other threads' are existential.** Each label names which of the
call's operations a step is and requires that operation's model edge (a
model-edge attribution, not a check that the steps follow the program
order the call runs: with no ticket of the call's open, `.writer` may,
for instance, start a second fill while the first is unfinished): a
passed check opens one ticket (`.check`), its landing (the
`fetch_sub`, its result the wrapped subtraction of the ticket's amount,
`RawLand`) is the call's next own step (`CallImage`'s first clause, the
runtime's `lean_inc_ref_n`, lean.h:733-739); a zero-size call never
opens a ticket (`.zero`, when supplied, is an effect annotation: the
step's effect is `lean_inc_ref_n(a, 0)`'s and the count it found admits
the path, not evidence of which primitive took it; `.ordinary` also
admits the step); a copy or fill's start, stores, finish and
settlement without a ticket are `.writer` (`.ordinary` and `.zero` admit
no step with one of the call's writers in flight before or after it, so
a writer's start is `.writer` too), and its passed increment checks and
their landings `.check` and `.land`, the ticket's origin the writer's
slot. A get of the call's (`lean_st_ref_get`, GETWIN-2) is `.ordinary` at
its exchanges and its unchecked or skipped increment, which change no
checked add in flight; its checked increment's passed check opens the
call's get ticket (`.getCheck`, the record `.open` to `.checked`) and its
commit lands it (`.getLand`, `.checked` to `.incd`), the call's next own
step (`CallImage`'s first clause, `Ticket.ofCallGet`). At the call's
window every own step is its get (`WinGet`; `OwnStepS`'s other arms
run with the window closed):
between the get's two exchanges the call's thread runs only `inc(val)`
(io.cpp:1539-1542 at the pin), so in particular none of its stale-check
landings falls inside a window; and no other thread opens or lands the
call's get ticket (`EnvImage`). What the labels
do not tie down: a check's observed count (`.check r`) is constrained
only to pass (`isUnstuckMt r`), not to be a value the call could have
read; per-actor read coherence is the separate witness's
(`ActorWitness.Coherent`), and no link between the two is proved here.
The writer sequence keeps `GRunS.Seq`'s over-approximation (no sized
adoption tie, `GRunS.AdoptTie`). Another thread's steps are any history
consistent with the merged relation (`OtherStepT`): no claim is made
that the history is the one the other threads ran, and a ticket's
`writer` is matched for the call's tickets only (`EnvImage` ignores
it).

**The entry spend is the caller's, at least the deficit.** The run
cannot see what a count's episode spent before it, so the entry cut's
spends are supplied (`CountReplay`'s entry premise): a frozen count's
spend at least its distance below `LEAN_RC_STICKY` (its `deficit`), any
other's zero. The deficit is the least entry assignment
(`Snapshot.ofDeficit_entrySpend`, `EntrySpend.deficit_le`;
`History.ofDeficit` changes the entry alone, so it is a count replay only
when the later cuts' spends are recomputed from it), and the least
spend consistent with the spend invariant (`spendInv_iff_deficit_le`:
`SpendInv`, `rcSticky - spent ≤ rc` on every shared count, holds exactly
when each spend is at least its deficit; every cut keeps it,
`CountReplay.spendInv`). For an episode whose history before the entry
obeys the replay's rules (`Move.replay`: a count enters the frozen band
only by a landing, or at or above `LEAN_RC_STICKY`), the spend it
actually incurred is at least its deficit, and more when the episode began with a landing that
crossed `LEAN_RC_STICKY` (charged its whole amount, the deficit it leaves
smaller by how far above `LEAN_RC_STICKY` the count was,
`Move.replay_crossing`) or a drop has since raised the count (the spend
kept, the deficit smaller). It equals the deficit for an episode that
began at `LEAN_RC_STICKY` with no spend (a marking or an initialization
into the band there) and has since only had landings: each keeps the
spend equal to the deficit (`Move.replay_exact`). So, for such a
prehistory, the deficit never
overcharges, and may undercharge. The theorems here need only the
premise, so they hold for any supplied spend meeting it. A supplied
spend at least the real one keeps its excess while the count stays
frozen and drops it when the episode ends, so a budget that passes at
it bounds the real spend (conservatively; exactly when it is the real
spend); at the deficit, or any value below the real spend, the budget
may undercharge.

**The episode budget** (`EpisodeBudget weight h`): at every cut, each
live count's spend and the weights of its open tickets total at most
`headroomIncs` maximal increments. `weight` is a parameter; this file
uses `literalWeight` (`LEAN_RC_INC_MAX` for a stale check, the amount for
an acquisition, one for a get's checked increment: the charges
`Headroom` makes). It is a premise on the workload, as `Headroom` is; the
actor bound (`ActorWitness.atMostOneLandingPerEpisode`) does not imply
it (it bounds each thread incarnation, not how many there are).

Proved:
- `EntrySpend.deficit_le`, `Snapshot.ofDeficit_entrySpend`,
  `spendInv_iff_deficit_le`: the deficit is the least entry spend, and
  the least spend consistent with `SpendInv`; `Move.replay_exact`,
  `Move.replay_crossing`: a landing keeps a spend at its deficit, a
  crossing one leaves the spend above it.
- `landingGuardAt`: for a count replay, with weights covering each
  well-formed ticket's amount, the budget bounds every open ticket's
  landing strictly above `LEAN_RC_STUCK_ST` (and below 0);
  `landingInBand_of_budget`: so every landing in the history
  (`LandingInBand`).
- `seq`, `seqOn`: a replay whose landings are in band is a `GRunS.Seq`
  sequencing witness (`GRunS.SeqOn`'s unrestricted instance): the call's
  landings are `CheckedLand` steps (`RawLand.checkedLand`: the raw RMW,
  in band, with its skips made writes by passes), its labels give the
  witness's three guards, and a landing's window is closed by the image's
  window guard (`WinGet`, GETWIN-2: at the call's window its step is its
  get).
- `headroomAt`: with the literal weights, the budget, the run's
  discipline at entry, the policy premises (`Q₀` within `Q`, and a
  positive caller count `hf` on what is in `Q` but not `Q₀`) and the
  ledger's pending drops at most the releases in flight at every cut
  (`ReleaseLedger`), `Headroom` at every cut of the run, through the
  call's get windows too.

The definitions are trusted (docs/TRUST.md) but `SpendInv`,
`EntrySpend`, `recWeight`, the `pass` helpers and `ReleaseLedger` (a
premise of `headroomAt`); the theorems are proved.
-/

@[expose] public section

namespace LeanObjectModel
namespace EpisodeReplay

open ActorWitness (Shared Frozen)


/-- **The run's parameters** (trusted, docs/TRUST.md; OP3-6a): `GRunS.Seq`'s,
the call being thread `tid`. -/
structure Context where
  A : AddrProfile
  Ψ : RetPolicy
  Q₀ : Nat → Prop
  Q : Nat → Prop
  P : Nat → Prop
  hf : Nat → Nat
  tid : Nat

/-- **A positive checked add in flight** (trusted, docs/TRUST.md; OP3-6a):
an identity, the count it lands on, its amount, its record in the
operations in flight, and the edge writer whose slots it takes, if any
(matched for the call's tickets, `CallLand`; another thread's landing
ignores it, `EnvImage`). -/
structure Ticket where
  id : Nat
  target : Nat
  amount : Nat
  record : PendingOp
  writer : Option EdgeWriter
  deriving DecidableEq

/-- **A well-formed ticket** (trusted, docs/TRUST.md; OP3-6a): a positive
amount of at most `LEAN_RC_INC_MAX`, its record a stale check, an
acquisition of that amount, or a get's checked increment of one, of its
target. -/
def Ticket.WF (t : Ticket) : Prop :=
  0 < t.amount ∧ t.amount ≤ Layout.rcIncMax ∧
    match t.record with
    | .staleCheck _ a => a = t.target
    | .acquire a n _ => a = t.target ∧ n = t.amount ∧ t.writer = none
    | .refGet _ w .checked _ =>
        w = t.target ∧ t.amount = 1 ∧ ¬ IsScalar w ∧ t.writer = none
    | _ => False

/-- **The records that are positive checked adds** (trusted, docs/TRUST.md;
OP3-6a). -/
def reservedAdd : PendingOp → Bool
  | .staleCheck _ _ | .refGet _ _ .checked _ => true
  | .acquire _ n _ => decide (0 < n)
  | _ => false

/-- **The literal weights** (trusted, docs/TRUST.md; OP3-6a): what
`Headroom` charges a record, one maximal increment for a stale check,
its amount for an acquisition, one for a get's checked increment. -/
def literalWeight (t : Ticket) : Nat :=
  match t.record with
  | .staleCheck _ _ => Layout.rcIncMax
  | .acquire _ n _ => n
  | .refGet _ _ .checked _ => 1
  | _ => 0

/-- **A live count** (trusted, docs/TRUST.md; OP3-6a): its value and its
episode's spend. -/
structure Cell where
  rc : Int
  spent : Nat

/-- **A cut** (trusted, docs/TRUST.md; OP3-6a): the live counts, by
address, and the tickets open. -/
structure Snapshot where
  live : Nat → Option Cell
  opened : List Ticket

/-- **A block's count motion** (trusted, docs/TRUST.md; OP3-6a). -/
inductive Move where
  | ordinary
  | opens (t : Ticket)
  | lands (t : Ticket)

/-- **A zero-size call's path** (trusted, docs/TRUST.md; OP3-6a):
`lean_inc_ref_n(o, 0)`'s single-threaded add, its passed test and
`fetch_sub(0)`, or its failed test, with the count the test read. -/
inductive ZeroPath where
  | privateAdd
  | sharedRmw (observed : Int)
  | skip (observed : Int)

/-- **The call's operation** (trusted, docs/TRUST.md; OP3-6a): any other
own operation, a zero-size call (its effect and path, an optional
annotation: `.ordinary` admits one too), a writer's step, a passed check (a count it observed,
constrained only to pass, the module docstring), a checked add's
landing; a get of the call's passed check, opening its checked
increment's ticket (`getCheck`), and that increment's commit, landing it
(`getLand`; GETWIN-2). -/
inductive CallLabel where
  | ordinary
  | zero (a : Nat) (path : ZeroPath)
  | writer (w : EdgeWriter)
  | check (observed : Int)
  | land
  | getCheck
  | getLand

/-- **A block** (trusted, docs/TRUST.md; OP3-6a): its motion, the call's
label if it is the call's step, and the cut after it. -/
structure Block where
  motion : Move
  call : Option CallLabel
  post : Snapshot

/-- **A count history** (trusted, docs/TRUST.md; OP3-6a): the entry cut
and the blocks. -/
structure History where
  entry : Snapshot
  blocks : List Block

/-- The cuts: the entry and the cut after each block. -/
def History.cuts (h : History) : List Snapshot :=
  h.entry :: h.blocks.map Block.post

/-- **A well-formed cut** (trusted, docs/TRUST.md; OP3-6a): counts in
`m_rc`'s range, ticket identities distinct, each ticket well formed and
on a live shared count. -/
def Snapshot.WF (x : Snapshot) : Prop :=
  (∀ a v, x.live a = some v → RcRange v.rc) ∧
  (x.opened.map Ticket.id).Nodup ∧
  ∀ t ∈ x.opened, t.WF ∧ ∃ v, x.live t.target = some v ∧ Shared v.rc

/-- The amount a motion lands on `a`. -/
def Move.amountAt (m : Move) (a : Nat) : Nat :=
  match m with
  | .lands t => if t.target = a then t.amount else 0
  | _ => 0

open Classical in
/-- **A motion's replay** (trusted, docs/TRUST.md; OP3-6a): the tickets
kept, one opened, or one landed and retired; a count born unshared or at
or above `LEAN_RC_STICKY`, its spend zero; a landing the wrapped
subtraction of its amount from a shared count; another count, shared,
dropped to zero or raised (a drop), or entering the shared band at or
above `LEAN_RC_STICKY` (a marking); the spend of a frozen count its
episode's (the landings into the band since it froze, each its whole
amount), zero elsewhere. -/
noncomputable def Move.replay (m : Move) (x y : Snapshot) : Prop :=
  (match m with
    | .ordinary => y.opened = x.opened
    | .opens t => y.opened = t :: x.opened
    | .lands t =>
        t ∈ x.opened ∧ y.opened = x.opened.erase t ∧
        ∃ u v, x.live t.target = some u ∧ y.live t.target = some v) ∧
  ∀ a v, y.live a = some v →
    match x.live a with
    | none => v.spent = 0 ∧ (Shared v.rc → Layout.rcSticky ≤ v.rc)
    | some u =>
        let n := m.amountAt a
        (if n = 0 then
          (Shared u.rc → v.rc = 0 ∨ (Shared v.rc ∧ u.rc ≤ v.rc)) ∧
          (Shared v.rc → ¬ Shared u.rc → Layout.rcSticky ≤ v.rc)
        else Shared u.rc ∧ v.rc = wrap32 (u.rc - (n : Int))) ∧
        v.spent = if Frozen v.rc then
          (if Frozen u.rc then u.spent else 0) + n else 0

open Classical in
/-- **A count replay** (trusted, docs/TRUST.md; OP3-6a): every cut well
formed; at entry each frozen count's spend the caller's, at least its
distance below `LEAN_RC_STICKY` (the least entry assignment, `Snapshot.ofDeficit`; the
module docstring), any other zero;
each block a motion's replay. -/
noncomputable def CountReplay (h : History) : Prop :=
  (∀ x ∈ h.cuts, x.WF) ∧
  (∀ a v, h.entry.live a = some v →
    (Frozen v.rc → Layout.rcSticky - (v.spent : Int) ≤ v.rc) ∧ (¬ Frozen v.rc → v.spent = 0)) ∧
  ∀ (k : Nat) (x : Snapshot) (b : Block), h.cuts[k]? = some x → h.blocks[k]? = some b →
    b.motion.replay x b.post

open Classical in
/-- **A cut agrees with a state** (trusted, docs/TRUST.md; OP3-6a): its
counts are the live objects' off the deletion list, and its tickets'
records the operations in flight that are positive checked adds, as a
multiset. -/
noncomputable def Snapshot.matches (x : Snapshot) (g : GState) : Prop :=
  (∀ a, (x.live a).map Cell.rc =
    (if a ∈ g.D then none else (g.V.heap a).map fun o => o.1.rc)) ∧
  (x.opened.map Ticket.record).Perm (g.pend.filter reservedAdd)

/-- No references. -/
def zeroRefs : Nat → Nat := fun _ => 0

/-- A ticket's references: its amount, at its target. -/
def Ticket.refs (t : Ticket) : Nat → Nat :=
  fun a => if a = t.target then t.amount else 0

/-- **The call's ticket** (trusted, docs/TRUST.md; OP3-6a): a stale check
of the call's thread. -/
def Ticket.ofCall (t : Ticket) (tid : Nat) : Prop :=
  t.record = .staleCheck tid t.target

/-- **The call's get ticket** (trusted, docs/TRUST.md; OP3-6a, GETWIN-2):
a get's checked increment on the ref the call's window names at `s`
(`RunState.callWin`), the call's own get's (`lean_st_ref_get`'s `inc(val)`,
io.cpp:1541 at the pin). -/
def Ticket.ofCallGet (t : Ticket) (s : RunState) : Prop :=
  ∃ x l, t.record = .refGet x t.target .checked l ∧ s.callWin = some x

/-- **The call's step at its window is its get** (trusted, docs/TRUST.md;
OP3-6a, GETWIN-2): with the call's window open before or after the step,
the step is a get of the call's (`OwnGet`, at `GRunS.Seq`'s writer
predicate), as `OwnStepS` admits (its other arms run with the window
closed). Between the get's two
exchanges the call's thread runs only `inc(val)` (io.cpp:1539-1542 at the
pin), so no other step of the call's, its stale-check landings included,
falls inside the window. -/
def WinGet (C : Context) (W : List Nat) (s : RunState) (st : RunStep) : Prop :=
  s.callWin.isSome ∨ st.post.callWin.isSome →
    ∃ x w, OwnGet C.A C.Q C.tid (fun d => d ∈ W ∨ d ∈ s.g.callW W st.post.g) C.hf st.c st.p s st.post x w

/-- **One of the call's writers is in flight** (trusted, docs/TRUST.md;
OP3-6a). -/
def WriterActive (W : List Nat) (g : GState) : Prop :=
  ∃ w ∈ g.writers, w.dst ∈ W

/-- **A ticket's origin** (trusted, docs/TRUST.md; OP3-6a): a direct
increment while none of the call's writers is in flight, or a slot of one
of the call's writers, owing it. -/
def Ticket.origin (t : Ticket) (W : List Nat) (g : GState) : Prop :=
  match t.writer with
  | none => ¬ WriterActive W g
  | some w => w.dst ∈ W ∧ WriterPre g w t.target t.amount

/-- **A checked add's raw landing** (trusted, docs/TRUST.md; OP3-6a): the
record of thread `tid` on the target in flight once; the count word
readable and apart; the `fetch_sub` writing the wrapped subtraction of
the amount; the increment's references produced (the primitive,
`EnvPrim`, at the current count), the ledger kept and the record retired. -/
def RawLand (A : AddrProfile) (tid : Nat) (t : Ticket) (g g' : GState) : Prop :=
  g.pend.count (.staleCheck tid t.target) = 1 ∧
  CountWordAt A g.V g.rd t.target ∧ g.V.CountApart t.target ∧
  RcUpdate (fun r => wrap32 (r - (t.amount : Int))) t.target g.V g.rd g'.V g'.rd ∧
  ∃ u, EnvPrim A zeroRefs t.refs g u ∧
    g' = { u with V := g'.V, rd := g'.rd, L := g.L,
                  pend := g.pend.erase (.staleCheck tid t.target) }

/-- **A zero-size call's path holds** (trusted, docs/TRUST.md; OP3-6a): a
single-threaded add at a positive count; a passed test (it read an
unfrozen shared count) and a shared count; a failed test (it read a
count not unfrozen shared) at a count not positive. -/
def ZeroPath.OK (p : ZeroPath) (current : Int) : Prop :=
  match p with
  | .privateAdd => 0 < current
  | .sharedRmw r => isUnstuckMt r = true ∧ Shared current
  | .skip r => RcRange r ∧ r ≤ 0 ∧ isUnstuckMt r = false ∧ current ≤ 0

/-- **The call's landing** (trusted, docs/TRUST.md; OP3-6a): its ticket, of
its origin, landed raw (`RawLand`): a direct increment's references the
call's, a slot's the writer's (`WriterTake`). -/
def CallLand (C : Context) (W : List Nat) (t : Ticket)
    (s : RunState) (st : RunStep) : Prop :=
  t.ofCall C.tid ∧ t.origin W s.g ∧ st.c = zeroRefs ∧
  st.post.mineTok = s.mineTok ∧ st.post.hfTok = s.hfTok ∧ s.g.CallIdle ∧
  match t.writer with
  | none =>
      RawLand C.A C.tid t s.g st.post.g ∧ st.p = t.refs ∧
      CallAccessible C.hf s t.target ∧
      st.post.mine = (fun a => s.mine a + st.p a)
  | some w =>
      (∃ u, RawLand C.A C.tid t s.g u ∧ WriterTake w t.target t.amount s.g u st.post.g) ∧
      st.p = zeroRefs ∧ st.post.mine = s.mine

/-- **The call's own edge** (trusted, docs/TRUST.md; OP3-6a): an
`OwnStepS` step at `GRunS.Seq`'s writer predicate. -/
def OwnImage (C : Context) (W : List Nat) (s : RunState) (st : RunStep) : Prop :=
  OwnStepS C.A C.Ψ C.Q₀ C.Q C.tid
    (fun d => d ∈ W ∨ d ∈ s.g.callW W st.post.g) C.hf st.c st.p s st.post

/-- **The call's labelled step** (trusted, docs/TRUST.md; OP3-6a): while a
ticket of the call's is open, the call's next own step lands it, and so
while its get ticket is (GETWIN-2); at its window the step is its get
(`WinGet`); each label's edge (the module docstring). -/
def CallImage (C : Context) (W : List Nat) (x : Snapshot)
    (s : RunState) (st : RunStep) (m : Move) (l : CallLabel) : Prop :=
  ((∀ t ∈ x.opened, t.ofCall C.tid → ∃ u, m = .lands u ∧ u.id = t.id) ∧
    (∀ t ∈ x.opened, t.ofCallGet s → ∃ u, m = .lands u ∧ u.id = t.id) ∧ WinGet C W s st) ∧
  match m, l with
  | .ordinary, .ordinary =>
      ¬ WriterActive W s.g ∧ ¬ WriterActive (s.g.callW W st.post.g) st.post.g ∧ OwnImage C W s st
  | .ordinary, .zero a path =>
      ¬ WriterActive W s.g ∧ ¬ WriterActive (s.g.callW W st.post.g) st.post.g ∧ OwnImage C W s st ∧
      st.c = zeroRefs ∧ st.p = zeroRefs ∧
      EnvPrimX C.A zeroRefs zeroRefs s.g st.post.g ∧
      IncRefN a 0 s.g.V s.g.rd (.ok (st.post.g.V, st.post.g.rd)) ∧
      ∃ v, x.live a = some v ∧ path.OK v.rc
  | .ordinary, .writer w =>
      OwnImage C W s st ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W st.post.g) ∧
      st.post.g.pend.count (.writer w) ≠ s.g.pend.count (.writer w) ∧
      (PendStepX C.A st.c st.p s.g st.post.g ∨
        ∃ a n, WriterSettle C.A w a n s.g st.post.g)
  | .opens t, .check r =>
      t.ofCall C.tid ∧ t.origin W s.g ∧ isUnstuckMt r = true ∧
      st.post.g.pend = t.record :: s.g.pend ∧
      PendStepX C.A st.c st.p s.g st.post.g ∧ OwnImage C W s st
  | .lands t, .land => CallLand C W t s st
  | .opens t, .getCheck =>
      ¬ WriterActive W s.g ∧
      (∃ x l, t.record = .refGet x t.target .checked l ∧ s.callWin = some x ∧
        .refGet x t.target .open l ∈ s.g.pend ∧
        st.post.g.pend = s.g.pend.map fun op => if op = .refGet x t.target .open l then t.record else op) ∧
      OwnImage C W s st
  | .lands t, .getLand =>
      ¬ WriterActive W s.g ∧
      (∃ x l, t.record = .refGet x t.target .checked l ∧ s.callWin = some x ∧ t.record ∈ s.g.pend ∧
        st.post.g.pend = s.g.pend.map fun op => if op = t.record then .refGet x t.target .incd l else op) ∧
      OwnImage C W s st
  | _, _ => False

/-- **Another thread's step** (trusted, docs/TRUST.md; OP3-6a): an
`OtherStepT` edge; a ticket it opens or lands not the call's, nor the
call's get ticket (GETWIN-2), opened by
`PendStepX`, landed by `CheckedLand` or `WriterLand` (a stale check) or
by `PendStepX` (an acquisition's or a get's commit). -/
def EnvImage (C : Context) (W : List Nat) (s : RunState) (st : RunStep)
    (m : Move) : Prop :=
  OtherStepT C.A C.Ψ C.Q C.P C.tid (· ∈ W) C.hf st.c st.p s st.post ∧
  match m with
  | .ordinary => True
  | .opens t => (¬ t.ofCall C.tid ∧ ¬ t.ofCallGet s) ∧ PendStepX C.A st.c st.p s.g st.post.g
  | .lands t =>
      (¬ t.ofCall C.tid ∧ ¬ t.ofCallGet s) ∧
      match t.record with
      | .staleCheck tid a =>
          (st.c = zeroRefs ∧ st.p = t.refs ∧
            CheckedLand C.A tid a t.amount s.g st.post.g) ∨
          (st.c = zeroRefs ∧ st.p = zeroRefs ∧
            ∃ w, WriterLand C.A tid w a t.amount s.g st.post.g)
      | .acquire _ _ _ | .refGet _ _ .checked _ =>
          st.c = zeroRefs ∧ st.p = zeroRefs ∧
          PendStepX C.A zeroRefs zeroRefs s.g st.post.g
      | _ => False

/-- **The run replayed** (trusted, docs/TRUST.md; OP3-6a): a count replay
with a block per step, the entry index `GRunS.EntryOK`, each cut agreeing
with the run's state there, each block the step's image at the live writer
index (`GRunS.endW`): the call's own step labelled, another thread's
not. -/
def Replay (C : Context) (h : History) (W : List Nat) (s : RunState)
    (tr : List RunStep) : Prop :=
  CountReplay h ∧ h.blocks.length = tr.length ∧ GRunS.EntryOK W s ∧
  (∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → x.matches (RunStep.last s (tr.take k)).g) ∧
  ∀ (k : Nat) (x : Snapshot) (b : Block) (st : RunStep), h.cuts[k]? = some x → h.blocks[k]? = some b → tr[k]? = some st →
    let pre := RunStep.last s (tr.take k)
    let liveW := GRunS.endW W s (tr.take k)
    st.own = b.call.isSome ∧
    match b.call with
    | some l => CallImage C liveW x pre st b.motion l
    | none => EnvImage C liveW pre st b.motion

end EpisodeReplay

open EpisodeReplay in
/-- **The episode budget** (trusted, a premise on the workload,
docs/TRUST.md; OP3-6a): at every cut, each live count's episode spend
(`Cell.spent`, the entry's supplied by the caller, at least its deficit,
the module docstring) and the
weights of its open tickets total at most `headroomIncs` maximal
increments. -/
def EpisodeBudget (weight : Ticket → Nat) (h : History) : Prop :=
  ∀ x ∈ h.cuts, ∀ a v, x.live a = some v →
    v.spent + ((x.opened.filter fun t => t.target == a).map weight).sum ≤
      headroomIncs * Layout.rcIncMax

namespace EpisodeReplay

open ActorWitness (Shared Frozen)

/-- **Every landing in band** (trusted, docs/TRUST.md; OP3-6a): each
landing's subtraction stays strictly above `LEAN_RC_STUCK_ST`. -/
def LandingInBand (h : History) : Prop :=
  ∀ (k : Nat) (x : Snapshot) (b : Block) (t : Ticket) (v : Cell), h.cuts[k]? = some x → h.blocks[k]? = some b →
    b.motion = .lands t → x.live t.target = some v →
    Layout.rcStuckSt < v.rc - (t.amount : Int)

/-- The ledger's pending drops at most the releases in flight, on each
count, at every cut of the run (not trusted: a premise of
`headroomAt`). -/
def ReleaseLedger (s : RunState) (tr : List RunStep) : Prop :=
  ∀ k ≤ tr.length, let g := (RunStep.last s (tr.take k)).g
    ∀ a, g.L.count (.decPending a) ≤ g.pendRel a

/-! ## The numeric replay -/

theorem wrap32_eq {x : Int} (h0 : Layout.intMin ≤ x) (h1 : x ≤ Layout.intMax) : wrap32 x = x := by
  simp only [wrap32, Layout.intMin, Layout.intMax] at *
  omega

theorem shared_not_frozen {r : Int} (hs : Shared r) (hf : ¬ Frozen r) : Layout.rcSticky < r := by
  simp only [Shared, Frozen] at hs hf
  omega

theorem frozen_shared {r : Int} (hf : Frozen r) : Shared r := by
  simp only [Shared, Frozen, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *
  omega

/-- The spend invariant of a cut: a shared count is at least `LEAN_RC_STICKY`
less its spend. -/
def SpendInv (x : Snapshot) : Prop :=
  ∀ a v, x.live a = some v → Shared v.rc → Layout.rcSticky - (v.spent : Int) ≤ v.rc

theorem sum_filter_ge {weight : Ticket → Nat} {l : List Ticket} {t : Ticket} (ht : t ∈ l)
    {p : Ticket → Bool} (hp : p t = true) : weight t ≤ ((l.filter p).map weight).sum := by
  have hm : weight t ∈ (l.filter p).map weight := List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, hp⟩, rfl⟩
  exact nat_le_sum_of_mem hm

/-- The guard at a cut with the spend invariant: an open ticket lands
strictly above `LEAN_RC_STUCK_ST`. -/
theorem guard_of_inv {weight : Ticket → Nat} (hw : ∀ t, t.WF → t.amount ≤ weight t)
    {x : Snapshot} (hx : x.WF) (hi : SpendInv x)
    (hb : ∀ a v, x.live a = some v →
      v.spent + ((x.opened.filter fun t => t.target == a).map weight).sum ≤
        headroomIncs * Layout.rcIncMax)
    {t : Ticket} {v : Cell} (ht : t ∈ x.opened) (hv : x.live t.target = some v) :
    Layout.rcStuckSt < v.rc - (t.amount : Int) ∧ v.rc - (t.amount : Int) < 0 := by
  obtain ⟨htw, v', hv', hs⟩ := hx.2.2 t ht
  rw [hv] at hv'; cases hv'
  have h1 := hi _ _ hv hs
  have h2 := hb _ _ hv
  have h3 : weight t ≤ ((x.opened.filter fun u => u.target == t.target).map weight).sum :=
    sum_filter_ge ht (by simp)
  have h4 := hw t htw
  have hpos := htw.1
  refine ⟨frozen_shared_count_stays_shared (k := headroomIncs) (Nat.le_refl _) ?_, ?_⟩
  · have : (v.spent : Int) + t.amount ≤ (headroomIncs * Layout.rcIncMax : Nat) := by
      have := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h4 h3) _) h2
      exact_mod_cast this
    push_cast at this
    omega
  · have := hs.2
    omega

/-- A replayed motion keeps the spend invariant, its landing guarded. -/
theorem SpendInv.replay {m : Move} {x y : Snapshot} (hi : SpendInv x) (hr : m.replay x y)
    (hband : ∀ t u, m = .lands t → x.live t.target = some u →
      Layout.rcStuckSt < u.rc - (t.amount : Int)) : SpendInv y := by
  intro a v hv hs
  have hr2 := hr.2 a v hv
  revert hr2
  cases hx : x.live a with
  | none =>
    intro ⟨_, h⟩
    have := h hs
    omega
  | some u =>
    intro ⟨hrc, hsp⟩
    try dsimp only at hrc hsp
    by_cases hn : m.amountAt a = 0
    · rw [ite_eq_left hn] at hrc
      rw [hn, Nat.add_zero] at hsp
      by_cases hsu : Shared u.rc
      · rcases hrc.1 hsu with h0 | ⟨-, hle⟩
        · exact absurd hs (by rw [h0]; simp [Shared])
        · have hiu := hi a u hx hsu
          by_cases hfv : Frozen v.rc
          · by_cases hfu : Frozen u.rc
            · rw [hsp, ite_eq_left hfv, ite_eq_left hfu]; omega
            · have := shared_not_frozen hsu hfu
              have := hfv.2
              omega
          · rw [hsp, ite_eq_right hfv]
            have := shared_not_frozen hs hfv
            simp; omega
      · have := hrc.2 hs hsu
        have : (0 : Int) ≤ v.spent := Int.natCast_nonneg _
        omega
    · rw [ite_eq_right hn] at hrc
      obtain ⟨hsu, hrc⟩ := hrc
      -- a landing on `a`
      obtain ⟨t, rfl, hta, hnz⟩ : ∃ t, m = .lands t ∧ t.target = a ∧ m.amountAt a = t.amount := by
        cases m with
        | ordinary => exact absurd rfl hn
        | opens t => exact absurd rfl hn
        | lands t =>
          by_cases e : t.target = a
          · exact ⟨t, rfl, e, by simp [Move.amountAt, e]⟩
          · simp [Move.amountAt, e] at hn
      subst hta
      have hg := hband t u rfl hx
      have hlt := hsu.2
      have hamt : (0 : Int) ≤ t.amount := Int.natCast_nonneg _
      rw [hnz] at hrc hsp
      have hv : v.rc = u.rc - t.amount := by
        rw [hrc]
        apply wrap32_eq
        · simp only [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at hg ⊢; omega
        · simp only [Layout.intMax]; omega
      have hiu := hi _ u hx hsu
      by_cases hfv : Frozen v.rc
      · rw [hsp, ite_eq_left hfv]
        by_cases hfu : Frozen u.rc
        · rw [ite_eq_left hfu]; push_cast; omega
        · rw [ite_eq_right hfu]
          have := shared_not_frozen hsu hfu
          push_cast; omega
      · rw [hsp, ite_eq_right hfv]
        have := shared_not_frozen hs hfv
        simp; omega

/-! ## The entry spend: the deficit, the least -/

open Classical in
/-- **A count's deficit** (trusted, docs/TRUST.md; OP3-6a): a frozen
count's distance below `LEAN_RC_STICKY`, zero for any other. -/
noncomputable def deficit (r : Int) : Nat :=
  if Frozen r then (Layout.rcSticky - r).toNat else 0

/-- **A cut charged its deficits** (trusted, docs/TRUST.md; OP3-6a): each
live count's spend its deficit, the counts and tickets kept. -/
noncomputable def Snapshot.ofDeficit (x : Snapshot) : Snapshot where
  live a := (x.live a).map fun v => { v with spent := deficit v.rc }
  opened := x.opened

/-- **A history entered at its deficits** (trusted, docs/TRUST.md;
OP3-6a): the entry cut charged its deficits (`Snapshot.ofDeficit`), the
blocks kept (their spends not recomputed: a count replay of the same run
entered at the deficits has its later spends recomputed too). -/
noncomputable def History.ofDeficit (h : History) : History where
  entry := h.entry.ofDeficit
  blocks := h.blocks

/-- The entry premise of `CountReplay` at a cut. -/
def EntrySpend (x : Snapshot) : Prop :=
  ∀ a v, x.live a = some v →
    (Frozen v.rc → Layout.rcSticky - (v.spent : Int) ≤ v.rc) ∧ (¬ Frozen v.rc → v.spent = 0)

theorem CountReplay.entrySpend {h : History} (r : CountReplay h) : EntrySpend h.entry := r.2.1

/-- A count's spend meets the entry premise exactly when it is its
deficit or more, for a frozen count, and zero for any other. -/
theorem entrySpend_cell_iff (v : Cell) :
    ((Frozen v.rc → Layout.rcSticky - (v.spent : Int) ≤ v.rc) ∧ (¬ Frozen v.rc → v.spent = 0)) ↔
      deficit v.rc ≤ v.spent ∧ (¬ Frozen v.rc → v.spent = 0) := by
  unfold deficit
  by_cases hf : Frozen v.rc
  · rw [ite_eq_left hf]
    simp only [hf, not_true_eq_false, false_implies, and_true, true_implies]
    omega
  · rw [ite_eq_right hf]
    simp only [hf, false_implies, true_and, Nat.zero_le]

/-- **The deficit is the least entry spend**: any entry meeting the
premise charges each live count at least its deficit. -/
theorem EntrySpend.deficit_le {x : Snapshot} (h : EntrySpend x) {a : Nat} {v : Cell}
    (hv : x.live a = some v) : deficit v.rc ≤ v.spent :=
  ((entrySpend_cell_iff v).mp (h a v hv)).1

/-- **The deficit meets the entry premise.** -/
theorem Snapshot.ofDeficit_entrySpend (x : Snapshot) : EntrySpend x.ofDeficit := by
  intro a v hv
  simp only [Snapshot.ofDeficit, Option.map_eq_some_iff] at hv
  obtain ⟨u, -, rfl⟩ := hv
  exact (entrySpend_cell_iff _).mpr ⟨Nat.le_refl _, fun hf => by simp [deficit, hf]⟩

theorem Snapshot.ofDeficit_live {x : Snapshot} {a : Nat} {v : Cell} (hv : x.live a = some v) :
    x.ofDeficit.live a = some { v with spent := deficit v.rc } := by
  simp [Snapshot.ofDeficit, hv]

/-- **The deficit is the least spend consistent with the spend invariant**:
`SpendInv` holds at a cut exactly when each live count's spend is at
least its deficit. -/
theorem spendInv_iff_deficit_le (x : Snapshot) :
    SpendInv x ↔ ∀ a v, x.live a = some v → deficit v.rc ≤ v.spent := by
  constructor
  · intro hi a v hv
    unfold deficit
    by_cases hf : Frozen v.rc
    · rw [ite_eq_left hf]
      have := hi a v hv (frozen_shared hf)
      omega
    · rw [ite_eq_right hf]; exact Nat.zero_le _
  · intro hd a v hv hs
    have := hd a v hv
    unfold deficit at this
    by_cases hf : Frozen v.rc
    · rw [ite_eq_left hf] at this
      omega
    · have := shared_not_frozen hs hf
      omega

open Classical in
/-- A landing in band lands at the subtraction itself, the count shared. -/
theorem land_rc {m : Move} {x y : Snapshot} {t : Ticket} {a : Nat} {u v : Cell}
    (hr : m.replay x y) (hm : m = .lands t) (ha : t.target = a)
    (hu : x.live a = some u) (hv : y.live a = some v)
    (hband : Layout.rcStuckSt < u.rc - (t.amount : Int)) (hpos : 0 < t.amount) :
    Shared u.rc ∧ v.rc = u.rc - t.amount ∧
      v.spent = if Frozen v.rc then (if Frozen u.rc then u.spent else 0) + t.amount else 0 := by
  have h2 := hr.2 a v hv
  rw [hu] at h2
  obtain ⟨hrc, hsp⟩ := h2
  subst hm ha
  have hn : (Move.lands t).amountAt t.target = t.amount := by simp [Move.amountAt]
  rw [hn] at hrc hsp
  have hpos : t.amount ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  rw [ite_eq_right hpos] at hrc
  obtain ⟨hsu, hrc⟩ := hrc
  refine ⟨hsu, ?_, hsp⟩
  rw [hrc]
  have := hsu.2
  have hamt : (0 : Int) ≤ t.amount := Int.natCast_nonneg _
  apply wrap32_eq
  · simp only [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at hband ⊢; omega
  · simp only [Layout.intMax]; omega

/-- **An exact landing**: a landing in band from a frozen count charged its
deficit leaves the count charged its deficit. So an episode that began at
`LEAN_RC_STICKY` with no spend and has since only had landings is charged
exactly its deficit. -/
theorem Move.replay_exact {m : Move} {x y : Snapshot} {t : Ticket} {u v : Cell}
    (hr : m.replay x y) (hm : m = .lands t)
    (hu : x.live t.target = some u) (hv : y.live t.target = some v)
    (hband : Layout.rcStuckSt < u.rc - (t.amount : Int)) (hpos : 0 < t.amount)
    (hfu : Frozen u.rc) (hex : u.spent = deficit u.rc) : v.spent = deficit v.rc := by
  obtain ⟨-, hrc, hsp⟩ := land_rc hr hm rfl hu hv hband hpos
  have hfv : Frozen v.rc := by
    refine ⟨?_, ?_⟩
    · rw [hrc]; exact hband
    · have := hfu.2
      have hamt : (0 : Int) ≤ t.amount := Int.natCast_nonneg _
      omega
  rw [hsp, ite_eq_left hfv, ite_eq_left hfu, hex]
  unfold deficit
  rw [ite_eq_left hfu, ite_eq_left hfv]
  have := hfu.2
  omega

/-- **A crossing landing overcharges its deficit**: a landing in band from
a shared count above `LEAN_RC_STICKY` into the frozen band is charged its
whole amount, strictly more than the deficit it leaves (by how far above
`LEAN_RC_STICKY` the count was). So a supplied entry spend may exceed the
deficit. -/
theorem Move.replay_crossing {m : Move} {x y : Snapshot} {t : Ticket} {u v : Cell}
    (hr : m.replay x y) (hm : m = .lands t)
    (hu : x.live t.target = some u) (hv : y.live t.target = some v)
    (hband : Layout.rcStuckSt < u.rc - (t.amount : Int)) (hpos : 0 < t.amount)
    (hfu : ¬ Frozen u.rc) (hfv : Frozen v.rc) :
    v.spent = t.amount ∧ deficit v.rc < v.spent ∧
      (v.spent : Int) - deficit v.rc = u.rc - Layout.rcSticky := by
  obtain ⟨hsu, hrc, hsp⟩ := land_rc hr hm rfl hu hv hband hpos
  rw [ite_eq_left hfv, ite_eq_right hfu, Nat.zero_add] at hsp
  have hgt := shared_not_frozen hsu hfu
  have := hfv.2
  unfold deficit
  rw [ite_eq_left hfv]
  refine ⟨hsp, ?_, ?_⟩ <;> omega

theorem History.cuts_getElem_zero (h : History) : h.cuts[0]? = some h.entry := rfl

theorem History.cuts_getElem_succ (h : History) (k : Nat) :
    h.cuts[k + 1]? = (h.blocks[k]?).map Block.post := by
  simp [History.cuts]

theorem History.mem_cuts {h : History} {x : Snapshot} (hx : x ∈ h.cuts) : ∃ k : Nat, h.cuts[k]? = some x :=
  let ⟨k, hk, e⟩ := List.getElem_of_mem hx
  ⟨k, by rw [List.getElem?_eq_getElem hk, e]⟩

/-- **The spend invariant at every cut**, under the budget. -/
theorem CountReplay.spendInv {weight : Ticket → Nat} {h : History}
    (r : CountReplay h) (hw : ∀ t, t.WF → t.amount ≤ weight t)
    (hb : EpisodeBudget weight h) : ∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → SpendInv x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [History.cuts_getElem_zero] at hx
    cases hx
    intro a v hv hs
    by_cases hf : Frozen v.rc
    · exact (r.2.1 a v hv).1 hf
    · have := shared_not_frozen hs hf
      rw [(r.2.1 a v hv).2 hf]
      omega
  | succ k ih =>
    intro y hy
    rw [History.cuts_getElem_succ] at hy
    cases hb' : h.blocks[k]? with
    | none => rw [hb'] at hy; cases hy
    | some b =>
      rw [hb'] at hy
      cases hy
      have hk : k < h.blocks.length := by
        have := (List.getElem?_eq_some_iff.mp hb').1; exact this
      obtain ⟨x, hx⟩ : ∃ x, h.cuts[k]? = some x := by
        cases k with
        | zero => exact ⟨_, rfl⟩
        | succ k =>
          rw [History.cuts_getElem_succ]
          exact ⟨(h.blocks[k]'(by omega)).post, by rw [List.getElem?_eq_getElem (by omega)]; rfl⟩
      have hxm : x ∈ h.cuts := List.mem_of_getElem? hx
      have hix := ih x hx
      refine hix.replay (r.2.2 k x b hx hb') fun t u hm hu => ?_
      have hr := r.2.2 k x b hx hb'
      rw [hm] at hr
      exact (guard_of_inv hw (r.1 x hxm) hix (hb x hxm) hr.1.1 hu).1

/-- **The landing guard**: under the budget, at every cut, each open
ticket's subtraction stays strictly above `LEAN_RC_STUCK_ST`, and below 0. -/
theorem landingGuardAt {weight : Ticket → Nat} {h : History}
    (r : CountReplay h) (hw : ∀ t, t.WF → t.amount ≤ weight t)
    (hb : EpisodeBudget weight h) {x : Snapshot} {t : Ticket} {v : Cell}
    (hx : x ∈ h.cuts) (ht : t ∈ x.opened) (hv : x.live t.target = some v) :
    Layout.rcStuckSt < v.rc - (t.amount : Int) ∧ v.rc - (t.amount : Int) < 0 := by
  obtain ⟨k, hk⟩ := History.mem_cuts hx
  exact guard_of_inv hw (r.1 x hx) (r.spendInv hw hb k x hk) (hb x hx) ht hv

/-- **Every landing in band**, under the budget. -/
theorem landingInBand_of_budget {weight : Ticket → Nat} {h : History}
    (r : CountReplay h) (hw : ∀ t, t.WF → t.amount ≤ weight t)
    (hb : EpisodeBudget weight h) : LandingInBand h := by
  intro k x b t v hx hbk hm hv
  have hr := r.2.2 k x b hx hbk
  rw [hm] at hr
  exact (landingGuardAt r hw hb (List.mem_of_getElem? hx) hr.1.1 hv).1

/-! ## The call's raw landing is a `CheckedLand` step, in band -/

theorem setRc_setRc (H : LeanHeap) (a : Nat) (r r' : Int) :
    (H.setRc a r).setRc a r' = H.setRc a r' := by
  funext b
  simp only [LeanHeap.setRc_apply]
  by_cases e : b = a
  · subst e
    simp only [ite_true]
    cases H b <;> rfl
  · simp [e]

theorem extent_setRc (o : Obj) (r : Int) : Obj.extent ({ o.1 with rc := r }, o.2) = o.extent := by
  obtain ⟨h, b⟩ := o
  cases b <;> rfl

theorem writeBytes_self {rd : ByteReader} {a : Nat} {bs : List UInt8} (h : BytesAt rd a bs) :
    writeBytes rd a bs = rd := by
  funext x
  simp only [writeBytes]
  split
  · next hx =>
    have := h (x - a) (by omega)
    rw [show a + (x - a) = x by omega] at this
    rw [this, List.getElem?_eq_getElem (by omega)]
  · rfl

/-- The bytes after a count update are the count's written. -/
theorem RcUpdate.rd_eq {f : Int → Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader} {o : Obj}
    (h : RcUpdate f a V rd V' rd') (ho : V.heap a = some o) :
    rd' = writeBytes rd a (rcBytes (f o.1.rc)) := by
  obtain ⟨o', ho', -, hw, hb⟩ := h
  rw [ho] at ho'; cases ho'
  funext x
  simp only [writeBytes, rcBytes_length]
  split
  · next hx =>
    have := hb (x - a) (by rw [rcBytes_length]; omega)
    rw [show a + (x - a) = x by omega] at this
    rw [this, List.getElem?_eq_getElem (by rw [rcBytes_length]; omega)]
  · next hx => exact hw x (by omega)

theorem RcUpdate.V_eq {f : Int → Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader} {o : Obj}
    (h : RcUpdate f a V rd V' rd') (ho : V.heap a = some o) :
    V' = { V with heap := V.heap.setRc a (f o.1.rc) } := by
  obtain ⟨o', ho', hV, -⟩ := h
  rw [ho] at ho'; cases ho'
  exact hV

theorem CountApart.setRc {V : AllocView} {a : Nat} (h : V.CountApart a) (r : Int) :
    ({ V with heap := V.heap.setRc a r } : AllocView).CountApart a := by
  refine ⟨fun d od hd hne => ?_, h.2.1, h.2.2⟩
  simp only [LeanHeap.setRc_apply, hne, ite_false] at hd
  exact h.1 d od hd hne

/-- The `j`th pass of a frozen landing: the count `j` lower, its bytes
written, `n - j` skips left, the record retired from the first pass. -/
def passV (V : AllocView) (a : Nat) (rc : Int) (j : Nat) : AllocView :=
  { V with heap := V.heap.setRc a (rc - j) }

def passRd (rd : ByteReader) (a : Nat) (rc : Int) (j : Nat) : ByteReader :=
  writeBytes rd a (rcBytes (rc - j))

def passL (L : List InFlight) (a n j : Nat) : List InFlight :=
  L ++ List.replicate (n - j) (.skippedInc a)

def passP (P : List PendingOp) (op : PendingOp) (j : Nat) : List PendingOp :=
  if j = 0 then P else P.erase op

theorem erase_erase_of_count {P : List PendingOp} {op : PendingOp} (h : P.count op = 1) :
    (P.erase op).erase op = P.erase op := by
  apply List.erase_of_not_mem
  intro hm
  have := List.count_pos_iff.mpr hm
  rw [List.count_erase_self, h] at this
  omega

/-- **A frozen landing's passes**: from a skipping increment of `n` at a
frozen count `rc`, its `n` skips made writes one at a time, in band. -/
theorem frozen_passes {A : AddrProfile} {tid : Nat} {g : GState} {a n : Nat} {o : Obj}
    (hD : a ∉ g.D) (ho : g.V.heap a = some o) (hcw : CountWordAt A g.V g.rd a)
    (hap : g.V.CountApart a) (hcnt : g.pend.count (.staleCheck tid a) = 1)
    (hn : n ≤ Layout.rcIncMax) (hneg : o.1.rc < 0) (hband : Layout.rcStuckSt < o.1.rc - n) :
    ∀ j ≤ n, IncAdjusts A g.V.heap g.L g.pendRel g.D (fun _ c => PendingOp.staleCheck tid c) g.pend
      (passV g.V a o.1.rc 0) (passRd g.rd a o.1.rc 0) (passL g.L a n 0) g.pend
      (passV g.V a o.1.rc j) (passRd g.rd a o.1.rc j) (passL g.L a n j)
      (passP g.pend (.staleCheck tid a) j) := by
  obtain ⟨o', ho', haddr, -, -, hext, -⟩ := hcw
  rw [ho] at ho'; cases ho'
  intro j
  induction j with
  | zero => intro _; exact .refl
  | succ j ih =>
    intro hj
    refine .tail (ih (by omega)) ?_
    have hP : passP g.pend (.staleCheck tid a) (j + 1) =
        (passP g.pend (.staleCheck tid a) j).erase (.staleCheck tid a) := by
      unfold passP
      by_cases e : j = 0
      · simp [e]
      · simp [e, erase_erase_of_count hcnt]
    rw [hP]
    have hheap : (passV g.V a o.1.rc j).heap a = some ({ o.1 with rc := o.1.rc - j }, o.2) := by
      simp [passV, LeanHeap.setRc_apply, ho]
    have hjn : (j : Int) + 1 ≤ n := by exact_mod_cast hj
    refine IncAdjust.pass (t := tid) hD hheap (by simp; omega) (by simp; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨_, hheap, haddr, ?_, writeBytes_bytesAt _ _ _, by rw [extent_setRc]; exact hext,
        fun _ => CountApart.setRc hap _⟩
      simp only [RcRange, Layout.intMin, Layout.intMax, Layout.rcStuckSt, Layout.rcIncMax] at hband ⊢
      omega
    · exact CountApart.setRc hap _
    · simp only [passL, List.count_append, List.count_replicate_self]
      omega
    · simp only [passL]
      rw [show n - j = (n - (j + 1)) + 1 by omega, List.replicate_succ', List.append_assoc]
    · refine ⟨_, hheap, ?_, ?_, ?_⟩
      · simp only [passV, setRc_setRc]
        congr 2
        push_cast
        omega
      · intro x hx
        simp only [passRd, writeBytes, rcBytes_length]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · simp only [passRd]
        rw [show o.1.rc - ((j + 1 : Nat) : Int) = o.1.rc - j - 1 by push_cast; omega]
        exact writeBytes_bytesAt _ _ _
    · exact List.count_pos_iff.mp (by omega)
    · exact ⟨o, ho, by simp; omega⟩

/-- **The call's raw landing, in band, is a `CheckedLand` step**: at an
unfrozen count the increment writes the whole subtraction; at a frozen
one it skips, and its `n` skips are made writes by passes (`frozen_passes`),
each in band. -/
theorem RawLand.checkedLand {A : AddrProfile} {tid : Nat} {t : Ticket} {g g' : GState}
    (h : RawLand A tid t g g') (hpos : 0 < t.amount) (hmax : t.amount ≤ Layout.rcIncMax)
    {o : Obj} (ho : g.V.heap t.target = some o) (hs : Shared o.1.rc)
    (hband : Layout.rcStuckSt < o.1.rc - t.amount) :
    CheckedLand A tid t.target t.amount g g' := by
  obtain ⟨hcnt, hcw, hap, hupd, u, hu, he⟩ := h
  obtain ⟨o₁, hD, ho₁, hi, hL⟩ := CheckedLand.prim_inc (a := t.target) (n := t.amount) rfl rfl hpos hu.1
  rw [ho] at ho₁; cases ho₁
  have hsk := incRefN_sub_incSkipped hs.2 hs.1 hmax
  have hV' := RcUpdate.V_eq hupd ho
  have hrd' := RcUpdate.rd_eq hupd ho
  have hwrap : wrap32 (o.1.rc - t.amount) = o.1.rc - t.amount := by
    apply wrap32_eq
    · simp only [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at hband ⊢; omega
    · simp only [Layout.intMax]; have := hs.2; omega
  rw [hwrap] at hV' hrd'
  have hiV := RcUpdate.V_eq (f := fun rc => incRefN rc t.amount) hi ho
  have hird := RcUpdate.rd_eq (f := fun rc => incRefN rc t.amount) hi ho
  have hpend := hu.2.2.2.2.2.2.2.2
  refine ⟨hcnt, hpos, hmax, ⟨o, ho, hs.2, hs.1⟩, ?_⟩
  by_cases hun : isUnstuckMt o.1.rc = true
  · have hinc : incRefN o.1.rc t.amount = o.1.rc - t.amount := by
      unfold incRefN
      rw [ite_eq_right (by omega), ite_eq_right (by have := hs.2; omega), ite_eq_left hun, hwrap]
    rw [hinc] at hsk hiV hird
    have h0 : incSkipped o.1.rc t.amount = 0 := by omega
    rw [h0, List.replicate_zero, List.append_nil] at hL
    refine ⟨u, ⟨u, hu, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl hpend, hL, ?_⟩
    rw [he]
    have e1 : g'.V = u.V := by rw [hV', hiV]
    have e2 : g'.rd = u.rd := by rw [hrd', hird]
    rw [e1, e2, ← hL]
  · have hinc : incRefN o.1.rc t.amount = o.1.rc := by
      unfold incRefN
      rw [ite_eq_right (by omega), ite_eq_right (by have := hs.2; omega), ite_eq_right hun]
    rw [hinc] at hsk hiV hird
    have hn : incSkipped o.1.rc t.amount = t.amount := by omega
    rw [hn] at hL
    have hbytes : BytesAt g.rd t.target (rcBytes o.1.rc) := by
      obtain ⟨o', ho', -, -, hb, -⟩ := hcw
      rw [ho] at ho'; cases ho'; exact hb
    have hu0 : u.V = passV g.V t.target o.1.rc 0 ∧ u.rd = passRd g.rd t.target o.1.rc 0 ∧
        u.L = passL g.L t.target t.amount 0 := by
      refine ⟨by rw [hiV]; simp [passV], by rw [hird, passRd]; simp, by rw [hL]; simp [passL]⟩
    have hps := frozen_passes (tid := tid) hD ho hcw hap hcnt hmax hs.2 hband t.amount (Nat.le_refl _)
    rw [← hu0.1, ← hu0.2.1, ← hu0.2.2] at hps
    let s₂ : GState :=
      { u with
        V := passV g.V t.target o.1.rc t.amount
        rd := passRd g.rd t.target o.1.rc t.amount
        L := passL g.L t.target t.amount t.amount
        pend := passP g.pend (.staleCheck tid t.target) t.amount }
    refine ⟨s₂,
      ⟨u, hu, by rw [hpend]; exact hps, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      .inr (by simp [s₂, passP, Nat.pos_iff_ne_zero.mp hpos]), by simp [s₂, passL], ?_⟩
    rw [he]
    have e1 : g'.V = passV g.V t.target o.1.rc t.amount := by rw [hV']; rfl
    have e2 : g'.rd = passRd g.rd t.target o.1.rc t.amount := by rw [hrd']; rfl
    rw [e1, e2]
    simp [s₂, passL]

/-! ## The sequencing witness -/

theorem count_mapWriter_staleCheck {w w' : EdgeWriter} (t c : Nat) :
    ∀ P : List PendingOp, (mapWriter w w' P).count (.staleCheck t c) = P.count (.staleCheck t c)
  | [] => rfl
  | y :: P => by
    have ih := count_mapWriter_staleCheck (w := w) (w' := w') t c P
    simp only [mapWriter, List.map_cons, List.count_cons] at ih ⊢
    rw [ih]
    by_cases hy : y = .writer w
    · subst hy; simp
    · simp [hy]

/-- A ticket's record a stale check of `a`: its target is `a`. -/
theorem Ticket.WF.staleCheck_target {t : Ticket} (h : t.WF) {tid a : Nat}
    (hr : t.record = .staleCheck tid a) : a = t.target := by
  have := h.2.2
  rw [hr] at this
  exact this

/-- **A stale check of the call's in flight is an open ticket of the
call's.** -/
theorem Snapshot.callTicket {x : Snapshot} {g : GState} (hm : x.matches g) (hwf : x.WF) {tid a : Nat}
    (h : 0 < g.pend.count (.staleCheck tid a)) :
    ∃ t ∈ x.opened, t.record = .staleCheck tid a ∧ t.ofCall tid ∧ t.target = a := by
  have hmem : PendingOp.staleCheck tid a ∈ g.pend.filter reservedAdd :=
    List.mem_filter.mpr ⟨List.count_pos_iff.mp h, rfl⟩
  obtain ⟨t, ht, hr⟩ := List.mem_map.mp (hm.2.mem_iff.mpr hmem)
  have ha := (hwf.2.2 t ht).1.staleCheck_target hr
  exact ⟨t, ht, hr, by rw [Ticket.ofCall, hr, ha], ha.symm⟩

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | z :: l, hn, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact ha.trans hb.symm
    · exact absurd ⟨b, hb, by rw [← e, ha]⟩ hn.1
    · exact absurd ⟨a, ha, by rw [e, hb]⟩ hn.1
    · exact inj_of_nodup_map hn.2 ha hb e

/-- Tickets of one identity in a well-formed cut are one. -/
theorem Snapshot.ticket_eq {x : Snapshot} (hwf : x.WF) {t u : Ticket} (ht : t ∈ x.opened)
    (hu : u ∈ x.opened) (e : u.id = t.id) : u = t :=
  inj_of_nodup_map hwf.2.1 hu ht e

/-- The open ticket's count, live: the object's, shared. -/
theorem Snapshot.target_obj {x : Snapshot} {g : GState} (hm : x.matches g) (hwf : x.WF) {t : Ticket}
    (ht : t ∈ x.opened) : ∃ v o, x.live t.target = some v ∧ g.V.heap t.target = some o ∧
      o.1.rc = v.rc ∧ Shared v.rc := by
  obtain ⟨-, v, hv, hs⟩ := hwf.2.2 t ht
  have h1 := hm.1 t.target
  rw [hv] at h1
  by_cases hD : t.target ∈ g.D
  · rw [ite_eq_left hD] at h1; cases h1
  · rw [ite_eq_right hD] at h1
    cases ho : g.V.heap t.target with
    | none => rw [ho] at h1; cases h1
    | some o =>
      rw [ho] at h1
      exact ⟨v, o, hv, rfl, (Option.some.inj h1).symm, hs⟩

theorem map_eq_self_of {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ y ∈ l, f y = y
  | [], _, _, hy => absurd hy List.not_mem_nil
  | z :: l, h, y, hy => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact map_eq_self_of h.2 y hy

/-- **A get of the call's keeps every stale check in flight**: it adds a
get record, replaces one, or erases one. -/
theorem _root_.LeanObjectModel.OwnGet.staleCheck_le {A : AddrProfile} {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s₁ : RunState} {x w : Nat} (g : OwnGet A Q tid cw hf c p s s₁ x w)
    (t a : Nat) : s.g.pend.count (.staleCheck t a) ≤ s₁.g.pend.count (.staleCheck t a) := by
  rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', -, -, e, -⟩ | ⟨-, -, -, l, -, e, -⟩
  · rw [e]; exact List.count_le_count_cons
  · rw [e]
    exact PendingOp.count_map_replace_other (by simp)
  · have hne : PendingOp.staleCheck t a ≠ .refGet x w .incd l := by simp
    exact Nat.le_of_eq (by rw [e, List.count_erase_of_ne hne])

/-- **A step lowering a stale check in flight is at no window of the
call's** (`WinGet`): a get keeps every stale check (`OwnGet.staleCheck_le`),
so with the guard the window is closed at both ends. -/
theorem WinGet.closed_of_lt {C : Context} {W : List Nat} {s : RunState} {st : RunStep}
    (hwin : WinGet C W s st) {t a : Nat}
    (hlt : st.post.g.pend.count (.staleCheck t a) < s.g.pend.count (.staleCheck t a)) :
    s.callWin = none ∧ st.post.callWin = none := by
  by_cases hw : s.callWin.isSome ∨ st.post.callWin.isSome
  · obtain ⟨_, _, g⟩ := hwin hw
    have := g.staleCheck_le t a
    omega
  · simp only [not_or, Option.not_isSome_iff_eq_none] at hw
    exact hw

/-- **At no window, `WinGet` holds**: with the call's window closed at
both ends the guard is vacuous. -/
theorem WinGet.of_none {C : Context} {W : List Nat} {s : RunState} {st : RunStep}
    (hw : s.callWin = none) (hw' : st.post.callWin = none) : WinGet C W s st := by
  intro h
  rw [hw, hw'] at h
  simp at h

/-- **At no window, no ticket is the call's get ticket.** -/
theorem Ticket.not_ofCallGet {t : Ticket} {s : RunState} (hw : s.callWin = none) :
    ¬ t.ofCallGet s := by
  rintro ⟨_, _, -, h⟩
  rw [hw] at h
  cases h

/-- **The call's labelled step is a `GRunS.Seq` own step**: its edge and
the three guards, a landing's window closed by the image's window guard
(`WinGet.closed_of_lt`). -/
theorem CallImage.seq {C : Context} {W : List Nat} {x y : Snapshot} {s : RunState} {st : RunStep}
    {m : Move} {l : CallLabel} (hci : CallImage C W x s st m l) (hm : x.matches s.g)
    (hwf : x.WF) (hr : m.replay x y)
    (hband : ∀ t v, m = .lands t → x.live t.target = some v →
      Layout.rcStuckSt < v.rc - (t.amount : Int)) :
    OwnStepS C.A C.Ψ C.Q₀ C.Q C.tid (fun d => d ∈ W ∨ d ∈ s.g.callW W st.post.g) C.hf
        st.c st.p s st.post ∧
      (∀ a, 0 < s.g.pend.count (.staleCheck C.tid a) →
        st.post.g.pend.count (.staleCheck C.tid a) < s.g.pend.count (.staleCheck C.tid a)) ∧
      ((∃ w ∈ s.g.writers, w.dst ∈ W) → st.post.g.pend ≠ s.g.pend) ∧
      ((∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck C.tid a)) →
        st.post.g.writers ≠ s.g.writers) := by
  obtain ⟨⟨hopen, -, hwin⟩, hcase⟩ := hci
  -- a stale check of the call's in flight: the step lands its ticket
  have hland : ∀ a, 0 < s.g.pend.count (.staleCheck C.tid a) →
      ∃ t ∈ x.opened, m = .lands t ∧ t.target = a := by
    intro a ha
    obtain ⟨t, ht, -, hof, hta⟩ := Snapshot.callTicket hm hwf ha
    obtain ⟨u, rfl, hu⟩ := hopen t ht hof
    have hux : u ∈ x.opened := hr.1.1
    exact ⟨u, hux, rfl, by rw [Snapshot.ticket_eq hwf ht hux hu]; exact hta⟩
  have noLand : (∀ t, m ≠ .lands t) → ∀ a, ¬ 0 < s.g.pend.count (.staleCheck C.tid a) := by
    intro hne a ha
    obtain ⟨t, -, e, -⟩ := hland a ha
    exact hne t e
  match m, l, hcase with
  | .ordinary, .ordinary, ⟨hW, _, hown⟩ =>
    exact ⟨hown, fun a ha => absurd ha (noLand (fun _ h => Move.noConfusion h) a), fun h => absurd h hW,
      fun h => absurd h hW⟩
  | .ordinary, .zero _ _, ⟨hW, _, hown, _⟩ =>
    exact ⟨hown, fun a ha => absurd ha (noLand (fun _ h => Move.noConfusion h) a), fun h => absurd h hW,
      fun h => absurd h hW⟩
  | .ordinary, .writer w, ⟨hown, _, hcnt, _⟩ =>
    exact ⟨hown, fun a ha => absurd ha (noLand (fun _ h => Move.noConfusion h) a),
      fun _ e => hcnt (by rw [e]),
      fun _ ⟨a, ha⟩ => absurd ha (noLand (fun _ h => Move.noConfusion h) a)⟩
  | .opens t, .check _, ⟨_, _, _, hpend, _, hown⟩ =>
    exact ⟨hown, fun a ha => absurd ha (noLand (fun _ h => Move.noConfusion h) a),
      fun _ e => by rw [hpend] at e; exact List.cons_ne_self _ _ e,
      fun _ ⟨a, ha⟩ => absurd ha (noLand (fun _ h => Move.noConfusion h) a)⟩
  | .opens t, .getCheck, ⟨hW, _, hown⟩ =>
    exact ⟨hown, fun a ha => absurd ha (noLand (fun _ h => Move.noConfusion h) a), fun h => absurd h hW,
      fun h => absurd h hW⟩
  | .lands t, .getLand, ⟨hW, ⟨x', l', hrec, _⟩, hown⟩ =>
    -- a stale check of the call's in flight would be the ticket this step
    -- lands, whose record is a get's
    refine ⟨hown, fun a ha => ?_, fun h => absurd h hW, fun h => absurd h hW⟩
    exfalso
    obtain ⟨u, hu, -, hof, -⟩ := Snapshot.callTicket hm hwf ha
    obtain ⟨u', e, hid⟩ := hopen u hu hof
    cases e
    have htu := Snapshot.ticket_eq hwf hu hr.1.1 hid
    subst htu
    unfold Ticket.ofCall at hof
    rw [hrec] at hof
    cases hof
  | .lands t, .land, ⟨hof, horig, hc, hmineTok, hhfTok, hidle, hw⟩ =>
    have ht : t ∈ x.opened := hr.1.1
    obtain ⟨htw, -⟩ := hwf.2.2 t ht
    obtain ⟨v, o, hv, ho, hov, hs⟩ := Snapshot.target_obj hm hwf ht
    have hb := hband t v rfl hv
    rw [← hov] at hb hs
    -- the stale checks of the call's in flight are all on `t`'s target
    have honly : ∀ a, 0 < s.g.pend.count (.staleCheck C.tid a) → a = t.target := by
      intro a ha
      obtain ⟨u, -, e, hua⟩ := hland a ha
      cases e
      exact hua.symm
    have hcnt1 : s.g.pend.count (.staleCheck C.tid t.target) = 1 := by
      have hr' := hof
      unfold Ticket.ofCall at hr'
      cases hwt : t.writer with
      | none =>
        rw [hwt] at hw
        exact hw.1.1
      | some w =>
        rw [hwt] at hw
        obtain ⟨⟨u, hu, -⟩, -⟩ := hw
        exact hu.1
    have hsc : ∀ (P' : List PendingOp),
        (∀ a, P'.count (.staleCheck C.tid a) = (s.g.pend.erase (.staleCheck C.tid t.target)).count
          (.staleCheck C.tid a)) →
        ∀ a, 0 < s.g.pend.count (.staleCheck C.tid a) →
          P'.count (.staleCheck C.tid a) < s.g.pend.count (.staleCheck C.tid a) := by
      intro P' hP' a ha
      have := honly a ha
      subst this
      rw [hP', List.count_erase_self]
      omega
    unfold Ticket.origin at horig
    cases hwt : t.writer with
    | none =>
      rw [hwt] at hw horig
      obtain ⟨hraw, hp, hacc, hmine⟩ := hw
      have hcl := hraw.checkedLand htw.1 htw.2.1 ho hs hb
      have hpend := hcl.pend
      have hdec := hsc st.post.g.pend (fun a => by rw [hpend])
      obtain ⟨hw₀, hw₁⟩ := hwin.closed_of_lt (hdec t.target (by omega))
      exact ⟨.land hcl hc hp hacc hmine hmineTok hhfTok hidle (hw₁.trans hw₀.symm) hw₀, hdec,
        fun h => absurd h horig, fun h => absurd h horig⟩
    | some w =>
      rw [hwt] at hw horig
      obtain ⟨⟨u, hraw, htake⟩, hp, hmine⟩ := hw
      have hcl := hraw.checkedLand htw.1 htw.2.1 ho hs hb
      have hwl : WriterLand C.A C.tid w t.target t.amount s.g st.post.g := ⟨horig.2, u, hcl, htake⟩
      have hpend := hwl.facts.2.2.2.2.2.2.2.2.2
      have hsc' := hsc st.post.g.pend (fun a => by rw [hpend, count_mapWriter_staleCheck])
      obtain ⟨hw₀, hw₁⟩ := hwin.closed_of_lt (hsc' t.target (by omega))
      refine ⟨.writerLand hwl (.inl horig.1) hc hp hmine hmineTok hhfTok hidle (hw₁.trans hw₀.symm) hw₀,
        hsc', ?_, ?_⟩
      · intro _ e
        have := hsc' t.target (by omega)
        rw [e] at this
        exact Nat.lt_irrefl _ this
      · intro _ _ e
        rw [hwl.writers] at e
        have hwm : w ∈ s.g.writers := by
          have := horig.2.1
          unfold GState.writers
          exact List.mem_filterMap.mpr ⟨_, this, rfl⟩
        have := map_eq_self_of e w hwm
        simp only [ite_true] at this
        have hsel := horig.2.2.1
        have hlen := congrArg (fun v : EdgeWriter => v.out.length) this
        simp only [List.length_drop] at hlen
        have := hsel.1
        have := hsel.2.1
        omega

theorem History.cut_of_le {h : History} {k : Nat} (hk : k ≤ h.blocks.length) :
    ∃ x, h.cuts[k]? = some x := by
  cases k with
  | zero => exact ⟨_, rfl⟩
  | succ k =>
    rw [History.cuts_getElem_succ]
    exact ⟨(h.blocks[k]'(by omega)).post, by rw [List.getElem?_eq_getElem (by omega)]; rfl⟩

theorem seq_from {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (r : Replay C h W s tr) (hb : LandingInBand h) :
    ∀ m k, k + m = tr.length →
      GRunS.Seq C.A C.Ψ C.Q₀ C.Q C.P C.tid C.hf (GRunS.endW W s (tr.take k))
        (RunStep.last s (tr.take k)) (tr.drop k) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    rw [Nat.add_zero] at hk
    rw [hk, List.drop_length]
    exact .done _ _
  | succ m ih =>
    intro k hk
    have hkl : k < tr.length := by omega
    have hrest := ih (k + 1) (by omega)
    have htake : tr.take (k + 1) = tr.take k ++ [tr[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl]; rfl
    rw [htake, RunStep.last_append, GRunS.endW_append] at hrest
    rw [List.drop_eq_getElem_cons hkl]
    obtain ⟨x, hx⟩ := History.cut_of_le (h := h) (k := k) (by rw [r.2.1]; omega)
    have hbk : h.blocks[k]? = some (h.blocks[k]'(by rw [r.2.1]; exact hkl)) :=
      List.getElem?_eq_getElem _
    obtain ⟨hown, hcase⟩ := r.2.2.2.2 k x _ tr[k] hx hbk (List.getElem?_eq_getElem hkl)
    have hm := r.2.2.2.1 k x hx
    have hwf := r.1.1 x (List.mem_of_getElem? hx)
    have hr := r.1.2.2 k x _ hx hbk
    generalize tr[k] = st at hown hcase hrest
    generalize h.blocks[k]'_ = b at hbk hown hcase hr
    obtain ⟨own, c, p, post⟩ := st
    cases hbc : b.call with
    | none =>
      rw [hbc] at hown hcase
      simp only [Option.isSome_none] at hown
      subst hown
      exact .env hcase.1 hrest
    | some l =>
      rw [hbc] at hown hcase
      simp only [Option.isSome_some] at hown
      subst hown
      obtain ⟨hstep, h1, h2, h3⟩ := CallImage.seq hcase hm hwf hr
        (fun t v hmt hv => hb k x b t v hx hbk hmt hv)
      exact .own hstep h1 h2 h3 hrest

/-- **The derived certificate**: a replay whose landings are in band is a
`GRunS.Seq` sequencing witness. -/
theorem seq {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (r : Replay C h W s tr) (hb : LandingInBand h) :
    GRunS.Seq C.A C.Ψ C.Q₀ C.Q C.P C.tid C.hf W s tr :=
  seq_from r hb tr.length 0 (Nat.zero_add _)

/-- **The derived certificate**, as `GRunS.SeqOn`'s unrestricted instance. -/
theorem seqOn {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (r : Replay C h W s tr) (hb : LandingInBand h) :
    GRunS.SeqOn C.A C.Ψ Unit (GRunS.seqOwn C.A C.Ψ C.Q₀ C.Q C.tid C.hf)
      GRunS.envAny C.Q C.P C.tid C.hf W () s tr () :=
  GRunS.seq_iff_seqOn.mp (seq r hb)

/-- The literal weights bound every well-formed ticket's amount. -/
theorem literalWeight_ge {t : Ticket} (ht : t.WF) : t.amount ≤ literalWeight t := by
  obtain ⟨_, hmax, hr⟩ := ht
  unfold literalWeight
  split
  · exact hmax
  · next a n l he => rw [he] at hr; exact Nat.le_of_eq hr.2.1.symm
  · next x w l he => rw [he] at hr; exact Nat.le_of_eq hr.2.1
  · next hne₁ hne₂ hne₃ =>
    exfalso
    revert hr
    split
    · next a he => exact absurd he (hne₁ _ a)
    · next a n l he => exact fun _ => hne₂ a n l he
    · next x w l he => exact fun _ => hne₃ x w l he
    · exact id


/-! ## `Headroom` at every cut -/

theorem perm_sum_nat {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- What `Headroom` charges an operation in flight on `a`. -/
def recWeight (a : Nat) (op : PendingOp) : Nat := op.acquires a + Layout.rcIncMax * op.staleChecks a

theorem recWeight_filter (a : Nat) :
    ∀ P : List PendingOp, ((P.filter reservedAdd).map (recWeight a)).sum = (P.map (recWeight a)).sum
  | [] => rfl
  | op :: P => by
    have ih := recWeight_filter a P
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons, ih]
    · next hn =>
      rw [ih]
      have : recWeight a op = 0 := by
        unfold recWeight
        cases op with
        | acquire b n l =>
          simp only [reservedAdd, decide_eq_true_eq] at hn
          simp [PendingOp.acquires, PendingOp.staleChecks]; omega
        | writer w => rfl
        | refGet x w ph l =>
          cases ph with
          | checked => simp [reservedAdd] at hn
          | _ => simp [PendingOp.acquires, PendingOp.staleChecks]
        | release t b => rfl
        | staleCheck t b => simp [reservedAdd] at hn
      omega

theorem recWeight_sum (g : GState) (a : Nat) :
    (g.pend.map (recWeight a)).sum = g.pendAcq a + Layout.rcIncMax * g.pendStale a := by
  unfold GState.pendAcq GState.pendStale
  induction g.pend with
  | nil => rfl
  | cons op P ih =>
    simp only [List.map_cons, List.sum_cons, ih, recWeight, Nat.mul_add]
    omega

theorem recWeight_ticket {t : Ticket} (ht : t.WF) (a : Nat) :
    recWeight a t.record = if t.target = a then literalWeight t else 0 := by
  obtain ⟨-, -, hr⟩ := ht
  unfold recWeight literalWeight
  revert hr
  cases e : t.record with
  | staleCheck tid b =>
    intro hb; subst hb
    by_cases h : t.target = a
    · simp [h, PendingOp.acquires, PendingOp.staleChecks]
    · simp [h, Ne.symm h, PendingOp.acquires, PendingOp.staleChecks]
  | acquire b n l =>
    rintro ⟨hb, hn, -⟩; subst hb
    by_cases h : t.target = a
    · simp [h, PendingOp.acquires, PendingOp.staleChecks]
    · simp [h, Ne.symm h, PendingOp.acquires, PendingOp.staleChecks]
  | refGet x w ph l =>
    cases ph with
    | checked =>
      rintro ⟨hw, -, hs, -⟩; subst hw
      by_cases h : t.target = a
      · subst h; simp [hs, PendingOp.acquires, PendingOp.staleChecks]
      · simp [h, Ne.symm h, PendingOp.acquires, PendingOp.staleChecks]
    | _ => intro h; exact h.elim
  | writer w => intro h; exact h.elim
  | release t b => intro h; exact h.elim

theorem sum_ite_filter (f : Ticket → Nat) (a : Nat) :
    ∀ l : List Ticket, (l.map fun t => if t.target = a then f t else 0).sum =
      ((l.filter fun t => t.target == a).map f).sum
  | [] => rfl
  | t :: l => by
    have ih := sum_ite_filter f a l
    by_cases h : t.target = a
    · simp [h, ih]
    · simp [h, ih]

/-- **The literal reservations are `Headroom`'s charges**: at a cut agreeing
with a state, the literal weights of the tickets open on `a` total the
increments pending on it and a maximal increment per stale check. -/
theorem Snapshot.literal_sum {x : Snapshot} {g : GState} (hm : x.matches g) (hwf : x.WF) (a : Nat) :
    ((x.opened.filter fun t => t.target == a).map literalWeight).sum =
      g.pendAcq a + Layout.rcIncMax * g.pendStale a := by
  rw [← recWeight_sum, ← recWeight_filter, ← perm_sum_nat (hm.2.map (recWeight a)), List.map_map,
    ← sum_ite_filter]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact (recWeight_ticket (hwf.2.2 t ht).1 a).symm

theorem RunStep.last_take_mem {s : RunState} {tr : List RunStep} {k : Nat} (hk : 0 < k)
    (hkl : k ≤ tr.length) : RunStep.last s (tr.take k) ∈ tr.map RunStep.post := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have htake : tr.take (j + 1) = tr.take j ++ [tr[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [htake, RunStep.last_append]
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩

/-- **`Headroom` at every cut of the run**: with the literal weights, the
budget, the discipline at entry, `Q₀` within `Q` with a positive caller
count on `Q \ Q₀`, and the ledger's pending drops at most the releases
in flight (`ReleaseLedger`). -/
theorem headroomAt {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (r : Replay C h W s tr)
    (hb : EpisodeBudget literalWeight h) (he : DisciplineS C.Q C.P C.hf W s)
    (hq : ∀ a, C.Q₀ a → C.Q a) (hm : ∀ a, C.Q a → ¬ C.Q₀ a → 0 < C.hf a)
    (hr : ReleaseLedger s tr) :
    ∀ k ≤ tr.length, let g := (RunStep.last s (tr.take k)).g
      Headroom g.V.heap g.L g.D g.pendStale := by
  intro k hk
  have hw : ∀ t : Ticket, t.WF → t.amount ≤ literalWeight t := fun _ ht => literalWeight_ge ht
  have hband := landingInBand_of_budget r.1 hw hb
  obtain ⟨W', hd⟩ : ∃ W', DisciplineS C.Q C.P C.hf W' (RunStep.last s (tr.take k)) := by
    by_cases k0 : k = 0
    · subst k0; exact ⟨W, he⟩
    · exact DisciplineS.seq (seq r hband) he hq hm _ (RunStep.last_take_mem (by omega) hk)
  obtain ⟨x, hx⟩ := History.cut_of_le (h := h) (k := k) (by rw [r.2.1]; exact hk)
  have hmx := r.2.2.2.1 k x hx
  have hxm : x ∈ h.cuts := List.mem_of_getElem? hx
  have hwf := r.1.1 x hxm
  have hinv := r.1.spendInv hw hb k x hx
  have hrk := hr k hk
  dsimp only
  generalize RunStep.last s (tr.take k) = σ at hd hmx hrk ⊢
  intro a o ho haD hneg hst
  have hlive := hmx.1 a
  rw [ite_eq_right haD, ho] at hlive
  obtain ⟨v, hv, hvo⟩ : ∃ v, x.live a = some v ∧ v.rc = o.1.rc := by
    cases e : x.live a with
    | none => rw [e] at hlive; cases hlive
    | some v => rw [e] at hlive; exact ⟨v, rfl, Option.some.inj hlive⟩
  have hs : Shared v.rc := ⟨by rw [hvo]; exact hst, by rw [hvo]; exact hneg⟩
  refine ⟨?_, ?_⟩
  · have h1 := hinv a v hv hs
    have h2 := hb x hxm a v hv
    rw [Snapshot.literal_sum hmx hwf a, ← hd.pendWF.ledger a] at h2
    have h3 : (v.spent : Int) + (σ.g.L.count (.incPending a) : Int) +
        (Layout.rcIncMax * σ.g.pendStale a : Nat) ≤ (headroomIncs * Layout.rcIncMax : Nat) := by
      exact_mod_cast (by omega : v.spent + σ.g.L.count (.incPending a) +
        Layout.rcIncMax * σ.g.pendStale a ≤ headroomIncs * Layout.rcIncMax)
    push_cast at h3 ⊢
    rw [← hvo]
    omega
  · intro hcase
    have h1 := hrk a
    have h2 := hd.pendWF.pendRel_le a
    simp only [threadBound] at h2
    rcases hcase with hle | hu
    · simp only [Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin] at hle ⊢
      omega
    · rcases hd.ledgerWF.bound a o ho hu with h0 | h3
      · omega
      · omega

end EpisodeReplay
end LeanObjectModel
