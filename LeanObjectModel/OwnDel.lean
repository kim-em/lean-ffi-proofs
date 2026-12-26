/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.SeqR

/-!
# The call's deletion, as labelled steps (OPSPLIT 3, OP3-5-DEL)

The call's final landing (`OwnRel.final`) is the start of a deletion, which
`lean_dec_ref_cold`'s loop (object.cpp:469-484) then runs over
`lean_del_core` (object.cpp:433-442) and its child `dec`
(object.cpp:340-353). Here it is a phase of the call's sequenced release,
one labelled step at a time:
- `DelReader`, `DelChildObs`, **the read policy**: the count the deleting
  thread's sticky test on a multi-threaded child reads (the current count
  here; the one place a policy for relaxed reads would change);
- `DelAct`, **a deletion step's label** (the run, thread, object, slot and
  child, and the count a child test read), and `DelStepAt`, **the labelled
  deletion step**, the runtime path of the loop, each arm at its label: a
  refinement of `DelStep` (`DelStepAt.toDelStep`);
- `PhaseRD`, `OwnDelStart`, `OwnDelLoop`, `OwnDelFinish`, `OwnE_RD`:
  **the call's own edges**, the release phases or the call's deletion at its
  run's index;
- `DelsEdit`, `EnvE_RDAt`, `EnvE_RD`: **another thread's edge**, its edit to
  the deletion list with the run it is at, never the call's (a deletion's
  worklist is a local of its thread's `lean_dec_ref_cold`, object.cpp:478);
- `SeqRD`, the spine at these edges.
Proved here: the embedding into `DelStep`, and its converse for `scanLive`
(`DelStepAt.of_scanLive`, `of_scanLive_band`, `of_scanLive_open`) and for
`scanFinal` with no record open (`of_scanFinal`, `of_scanFinal_band`) or
with its record open at -1 (`of_scanFinal_open`), the two band lemmas
splitting into two steps, a composition, given a thread below `threadBound`
not releasing; that, given the
atomic landing's `Deletion`, an open record of the call's own-only run
excludes the merged `scanAbort`, `free` and `pop` (`OwnDelRunOnly.recordOpen`),
and at the end of a `SeqRD` run, other threads' steps included, so does the
record's invariant there (`SeqRD.recordJ`, `RecordOKAt`,
`LeanObjectModel/DelRecord.lean`; given `RecordJ` at the run's first
cut, nothing at a release phase, and the global invariant and the
deletions' shape at each cut an `OwnDelStart` can leave; its band rests
on the check's read being current, RELAXRF-DROP);
that the current read policy
agrees with the current count (`DelObsAgree.of_current`); that every modelled
step of the other threads is an edit to the deletion list
(`OtherStepT.delsEdit`; which run it is at is `EnvE_RD`'s); and that an
own-only run of the call's deletion frees exactly the deletion `F` the
atomic landing's contract names, in its `free` labels' order
(`OwnDelRunOnly.freeOrder`), leaving the heap `Deletion` states
(`OwnDelRunOnly.deletion`, through the run's invariant against the loop,
`DelRunInv`); and that, given the ledgers' agreement up to `List.Perm` as a
premise, it reaches the atomic landing's abstract view and frame
(`OwnDelRunOnly.frame`, under two marking premises; the comparison is
`DelSameResult`, which compares no bytes; from the discipline,
`OwnDelRunOnly.frame_disc`). The completed comparison, from the discipline
with the ledger premise discharged (`OwnDelRunOnly.ledger_perm`), is
`OwnDelRunOnly.eq_final` (`OwnDelPerm.lean`). A run with other threads'
edges between the call's steps is not compared (DEL-INTERLEAVED, STATUS.md).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The read policy -/

/-- **A child test's reader** (trusted, docs/TRUST.md; OP3-5-DEL): the
deleting thread `tid`, its run `i`, the object `a` being scanned and the
slot `k` whose child `w` is tested. -/
structure DelReader where
  tid : Nat
  i : Nat
  a : Nat
  k : Nat
  w : Nat
  deriving DecidableEq, Repr

/-- **The count a deletion's child test reads** (trusted, docs/TRUST.md;
OP3-5-DEL): the value the sticky test's read of `r.w`'s `m_rc`
(`lean_internal_get_rc`, lean.h:393-403, relaxed under the `m_rc` premise
row, the runtime's own accesses trusted with its other rows) returns to
reader `r` at `s`; in this model the current count of `r.w`, the reader's
other fields not used. On the path that reaches the sticky test, `dec`
(object.cpp:340-353) makes three decision loads of the count (its `> 1`,
`== 1` and `lean_is_never_freed` tests; with assertions enabled
`lean_is_never_freed`'s `lean_is_st`, lean.h:650-652, loads it once
more); the
single-threaded branches stop after one or two. This is the read of the
multi-threaded child's sticky test only, the one count read the deletion's
steps take through this interface. Their other count facts are about the
current count: a single-threaded child's tests (a count no other thread
writes), the start's root at `-1` and its bytes, the add's landing range,
and the ledger and classification effects of `skip` and `check`. -/
def DelChildObs (s : GState) (r : DelReader) (rc : Int) : Prop :=
  ∃ ow, s.V.heap r.w = some ow ∧ ow.1.rc = rc

/-! ## Labels -/

/-- **A deletion step's label** (trusted, docs/TRUST.md; OP3-5-DEL): `i`
the run's index in the deletion list, `tid` the deleting thread, `(a, k)`
the active object and slot, `w` the child, `rc` the count the child test
read (as `OwnRel`'s `.check a rcT`), `t` a popped object. -/
inductive DelAct where
  | start (tid a : Nat)
  | plainLive (i tid a k w : Nat)
  | finalST (i tid a k w : Nat)
  | skip (i tid a k w : Nat) (rc : Int)
  | check (i tid a k w : Nat) (rc : Int)
  | commit (i tid a k w : Nat)
  | finalMT (i tid a k w : Nat)
  | free (i tid a : Nat)
  | pop (i tid t : Nat)
  | finish (i tid : Nat)
  deriving DecidableEq, Repr

/-- The run a label acts on (trusted, docs/TRUST.md; OP3-5-DEL): its index
`i`, and `0` for a start, which pushes its run at the front. -/
def DelAct.idx : DelAct → Nat
  | .start .. => 0
  | .plainLive i .. | .finalST i .. | .skip i .. | .check i .. | .commit i ..
  | .finalMT i .. | .free i .. | .pop i .. | .finish i .. => i

/-- The deleting thread of a label (trusted, docs/TRUST.md; OP3-5-DEL). -/
def DelAct.tid : DelAct → Nat
  | .start t _ | .plainLive _ t .. | .finalST _ t .. | .skip _ t .. | .check _ t ..
  | .commit _ t .. | .finalMT _ t .. | .free _ t _ | .pop _ t _ | .finish _ t => t

/-- The loop's labels (trusted, docs/TRUST.md; OP3-5-DEL): neither a start
nor an exit. -/
def DelAct.isLoop : DelAct → Bool
  | .start .. | .finish .. => false
  | _ => true

/-! ## The labelled deletion step -/

/-- **A deletion step with its label** (trusted, docs/TRUST.md; OP3-5-DEL):
the runtime path of `lean_dec_ref_cold`'s loop (object.cpp:469-484) over
`lean_del_core` (object.cpp:433-442, and `lean_del_core_other`'s dispatch,
object.cpp:386-431) and its child `dec` (object.cpp:340-353), each step at
the run, thread, object, slot and child its label names. Each arm's
premises are its `DelStep` constructor's (`DelStepAt.toDelStep`), narrowed:
- a single-threaded child's drop is `plainLive` (above 1, the store of
  `lean_internal_sub_rc`, lean.h:433-442) or `finalST` (at 1, pushed:
  `push_back`, object.cpp:329-332, `set_next`, object.cpp:299-328);
- past the positive-count tests, the drop is split at its sticky test (in
  `dec`, object.cpp:347, `lean_is_never_freed`, lean.h:694-697): `check`,
  the test passed at a negative current count, a release of the child
  opened (`DelRun.rel`), then `commit` (the `fetch_add`, object.cpp:349,
  not returning -1) or `finalMT` (returning -1, pushed); or `skip` (the
  test read a persistent count or one at or below `LEAN_RC_STICKY_DROP`,
  at a nonpositive current count, so zero and an overflowed single-threaded
  count included), the count and bytes as they are, the slot advanced: it
  writes nothing, and is linearized at its deciding read, the sticky test's
  (docs/TRUST.md, the `m_rc` row);
- every arm but `commit` and `finalMT` has no child release open, and those
  two have the label's `(tid, w)` open.
State pairs `DelStep` admits that have no label: `scanAbort`'s;
a whole multi-threaded `scanLive` in band, or `scanFinal` at -1, with no
record open (the check and the add in one step); the frozen or stuck no-write
retest (`scanLive` at or below `LEAN_RC_STICKY_DROP` with a record open);
`free` and `pop` with a record open; `free` of a task, promise or external
object (`DelKind`, `no_free_external` in the tests); and pairs with a record
open on another child than the slot's or at a nonnegative count. At the
call's run both are excluded at every cut of a `SeqRD` run in the call's
deletion, given the cut invariant (`PhaseCut`) at the run's first cut and
`SeqRD.phase`'s premises: the cut invariant carries `RecordOKAt` there
(`PhaseCut.recordJ`), which puts an open record on the active slot's child
with that child's count in `(LEAN_RC_STUCK_ST, 0)`. Two merged steps with
a record open are labelled through another arm, being the same state pair:
`scanLive` at any count in `(LEAN_RC_STICKY_DROP, -1)` with `(tid, w)` open
is `commit`'s (its update is the same add, and `CountWordAt` gives
`CountApart` since the count changes; `DelStepAt.of_scanLive_open`),
`scanFinal` at -1 with it open is `finalMT`'s (`DelStepAt.of_scanFinal_open`).
With no record open, every `scanLive` pair is labelled off the band
(`DelStepAt.of_scanLive`) and, given a thread below `threadBound` not
releasing, splits in band (`DelStepAt.of_scanLive_band`); every `scanFinal`
pair at 1 is `finalST` (`DelStepAt.of_scanFinal`) and, given such a thread,
splits at -1 into `check` then `finalMT` (`DelStepAt.of_scanFinal_band`).
The read: `skip` and `check` read the child's count through `DelChildObs`,
which equates the observed count with the current one by construction.
Their premises on the current count are `skip`'s nonpositive count
(`ow.1.rc ≤ 0`) and `check`'s negative one (`ow.1.rc < 0`); every modelled
count move keeps a negative count negative (`CountMove.neg`, RelySteps.lean); a protected root whose count
is negative at a run's start has a negative count at its end
(`Interleaved.valueAt_rc`, RelyRC.lean, under its premises). Which writes the runtime's load may
observe is the `m_rc` premise's and is not settled here. A negative count is
not always a shared one: an overflowed single-threaded count
(`LEAN_RC_STUCK_ST`'s band) is negative and unshared (`isUnshared`).
The envelope: the model excludes a test deciding on a value other than the
one `DelChildObs` gives, and an add (`commit`, `finalMT`) landing at or below
`LEAN_RC_STUCK_ST`. The runtime's `fetch_add` has no lower-bound test; the
restriction `rcStuckSt < rc` on the count at the add is the merged arm's, resting on the increment
headroom premise (`Headroom`), as `DelStep.scanCommit`'s does.
The worklist's other sites: `pop` is `pop_back` (object.cpp:334-338) over
`get_next` (object.cpp:287-297), which reads the next entry as the header's
low six bytes, the top two cleared (object.cpp:289-292). `pop`'s `LinkAt`
matches exactly those six bytes and asks no `Packable` of the entry it
reads, as C reads the packed 48-bit pointer. `pop` takes `t` as the full
current head, while `get_next` decodes the low 48 bits, and `LinkAt` fixes
the next head only modulo `2 ^ 48`; for a link a modelled push writes, its
`Packable` of the old head makes the decoding exact. A push installs the
child's full address as the head, `Packable` asked of the previous head only
(`set_next`, object.cpp:299-328, `push_back`, object.cpp:329-332);
whether an object can lie at or above `2 ^ 48` is
DROPFREES-HIADDR's (STATUS.md).
The kinds: every arm that takes an object into the deletion (`start`,
`finalST`, `finalMT`) and `free` ask `DelKind`, so no step deletes a task,
a promise or an external object: C deactivates the first two and runs the
external class's finalizer (object.cpp:417-426), which are no step here.
External objects and promises are outside the plan's scope, their deletion
needing its own contract, and the contracts require that the call cannot
reach one (PLAN.md:191-195); tasks are outside the heap invariant until
milestone 5 models them (PLAN.md:189-191).
`free`'s paths are the dispatch's direct calls, `lean_dealloc` and
`lean_free_small_object` (lean.h:608-617), the free paths of the dispatcher
`lean_free_object` too (object.cpp:269-285). -/
inductive DelStepAt (A : AddrProfile) : DelAct → (Nat → Nat) → GState → GState → Prop
  | start {s s' : GState} {tid a : Nat} {o : Obj} :
      s.V.heap a = some o → a ∉ s.D → DelKind o.2 → rawCount o.1.rc = some 1 → s.held a = 1 →
      (∀ x ∈ s.L, x.target = a → x.src.isSome) → (∀ x, s.L.count (.stale a x) = 0) →
      CountWordAt A s.V s.rd a → AllocBacked s.V a o → s'.V = s.V → WritesOnly s.rd s'.rd a 4 →
      (o.1.rc ≠ 1 → BytesAt s'.rd a (rcBytes 0)) → (o.1.rc = 1 → s'.rd = s.rd) →
      s'.held = (fun q => s.held q - single a q) → s'.L = s.L → s'.D = a :: s.D →
      s'.dels = ⟨some (a, 0), [], none⟩ :: s.dels →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.start tid a) (single a) s s'
  | plainLive {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = none → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → 1 < ow.1.rc →
      RcUpdate (fun rc => rc - 1) w s.V s.rd s'.V s'.rd → s'.held = s.held → s'.D = s.D →
      s'.L = s.L ++ [.stale a w] → s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩ →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.plainLive i tid a k w) (fun _ => 0) s s'
  | finalST {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = none → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → ow.1.rc = 1 → s.held w = 0 →
      (∀ x ∈ s.L, x.target = w → x.src.isSome) → (∀ x, s.L.count (.stale w x) = 0) →
      DelKind ow.2 → AllocBacked s.V w ow → Packable (r.todo.head?.getD 0) → s'.V = s.V →
      WritesOnly s.rd s'.rd w 6 → LinkAt s'.rd w (r.todo.head?.getD 0) → s'.held = s.held →
      s'.D = w :: s.D → s'.L = s.L ++ [.stale a w] →
      s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo, none⟩ →
      (∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome) →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.finalST i tid a k w) (fun _ => 0) s s'
  | skip {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} {rc : Int} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = none → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → ow.1.rc ≤ 0 →
      DelChildObs s ⟨tid, i, a, k, w⟩ rc → rc ≤ 0 → (rc = 0 ∨ rc ≤ Layout.rcStickyDrop) →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.D = s.D →
      s'.L = s.L ++ (if (rawCount ow.1.rc).isSome then [.skippedDrop w] else []) ++ [.stale a w] →
      s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩ →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.skip i tid a k w rc) (fun _ => 0) s s'
  | check {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} {rc : Int} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = none → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → ow.1.rc < 0 →
      DelChildObs s ⟨tid, i, a, k, w⟩ rc → Layout.rcStickyDrop < rc → rc < 0 →
      tid < threadBound → tid ∉ s.releasers → s'.V = s.V → s'.rd = s.rd → s'.held = s.held →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels.set i ⟨r.active, r.todo, some (tid, w)⟩ →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.check i tid a k w rc) (fun _ => 0) s s'
  | commit {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = some (tid, w) →
      s.V.heap a = some o → (delRefs o.2)[k]? = some w → s.V.heap w = some ow →
      Layout.rcStuckSt < ow.1.rc → ow.1.rc < -1 → CountWordAt A s.V s.rd w → s.V.CountApart w →
      RcUpdate (fun rc => rc + 1) w s.V s.rd s'.V s'.rd → s'.held = s.held → s'.D = s.D →
      s'.L = s.L ++ [.stale a w] → s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩ →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.commit i tid a k w) (fun _ => 0) s s'
  | finalMT {s s' : GState} {i tid a k w : Nat} {r : DelRun} {o ow : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = some (tid, w) →
      s.V.heap a = some o → (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k →
      s.V.heap w = some ow → CountWordAt A s.V s.rd w → ow.1.rc = -1 → s.held w = 0 →
      (∀ x ∈ s.L, x.target = w → x.src.isSome) → (∀ x, s.L.count (.stale w x) = 0) →
      DelKind ow.2 → AllocBacked s.V w ow → Packable (r.todo.head?.getD 0) → s'.V = s.V →
      WritesOnly s.rd s'.rd w 6 → LinkAt s'.rd w (r.todo.head?.getD 0) → s'.held = s.held →
      s'.D = w :: s.D → s'.L = s.L ++ [.stale a w] →
      s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo, none⟩ →
      (∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome) →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.finalMT i tid a k w) (fun _ => 0) s s'
  | free {s s' : GState} {i tid a k : Nat} {r : DelRun} {o : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → r.rel = none → s.V.heap a = some o →
      k = (delRefs o.2).length → DelFreeRead s.rd a o k → AllocBacked s.V a o → DelKind o.2 →
      FreeObject a s.V s.rd (.ok (s'.V, s'.rd)) → s'.held = s.held → s'.D = s.D.erase a →
      s'.L = s.L.filter (fun x => x.src ≠ some a) → s'.dels = s.dels.set i ⟨none, r.todo, none⟩ →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.free i tid a) (fun _ => 0) s s'
  | pop {s s' : GState} {i tid t : Nat} {r : DelRun} {rest : List Nat} :
      s.dels[i]? = some r → r.active = none → r.rel = none → r.todo = t :: rest →
      LinkAt s.rd t (rest.head?.getD 0) → s'.V = s.V → s'.rd = s.rd → s'.held = s.held →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels.set i ⟨some (t, 0), rest, none⟩ →
      (∀ j < 2, (s.rd (t + Layout.offOther + j)).isSome) →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.pop i tid t) (fun _ => 0) s s'
  | finish {s s' : GState} {i tid : Nat} :
      s.dels[i]? = some ⟨none, [], none⟩ → s'.V = s.V → s'.rd = s.rd → s'.held = s.held →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels.eraseIdx i →
      s'.marks.map (·.rel) = s.marks.map (·.rel) →
      DelStepAt A (.finish i tid) (fun _ => 0) s s'

/-! ## The embedding -/

/-- A deletion drop leaves a persistent count, and one at or below
`LEAN_RC_STICKY_DROP`, as it is. -/
theorem decRef_skip {rc : Int} (h0 : rc ≤ 0) (h : rc = 0 ∨ rc ≤ Layout.rcStickyDrop) :
    decRef rc = some rc := by
  have : Layout.rcStickyDrop < 0 := by decide
  unfold decRef decRefCold
  rcases h with rfl | h
  · simp
  · have h1 : ¬ 1 < rc := by omega
    have h2 : rc ≠ 0 := by omega
    have h3 : rc ≠ 1 := by omega
    simp [h1, h2, h3, h]

/-- The count update to the count already there: nothing changes. -/
theorem RcUpdate.self {A : AddrProfile} {V : AllocView} {rd : ByteReader} {w : Nat} {ow : Obj}
    (hwo : V.heap w = some ow) (hword : CountWordAt A V rd w) :
    RcUpdate (fun _ => ow.1.rc) w V rd V rd := by
  obtain ⟨o', ho', -, -, hb, -, -⟩ := hword
  rw [hwo] at ho'; cases ho'
  refine ⟨ow, hwo, ?_, fun _ _ => rfl, hb⟩
  rw [LeanHeap.setRc_self hwo]

/-- **Every labelled step is a merged deletion step.** -/
theorem DelStepAt.toDelStep {act : DelAct} {c : Nat → Nat} {s s' : GState}
    (h : DelStepAt A act c s s') : DelStep A c s s' := by
  cases h with
  | start h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    exact .start h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  | @plainLive _ _ i tid a k w r o ow hr ha _ ho hw hread hwo hword hgt hup hheld hD hL hdl hm =>
    have hdec : decRef ow.1.rc = some (ow.1.rc - 1) := by unfold decRef; simp [hgt]
    have hup' : RcUpdate (fun _ => ow.1.rc - 1) w s.V s.rd s'.V s'.rd := by
      obtain ⟨o', ho', hV, hW, hB⟩ := hup
      rw [hwo] at ho'; cases ho'
      exact ⟨ow, hwo, hV, hW, hB⟩
    refine .scanLive hr ha ho hw hread hwo hword hdec hup' hheld hD ?_ hdl hm
    have hn : ¬ ((rawCount ow.1.rc).isSome ∧ ow.1.rc - 1 = ow.1.rc) := fun h => by
      have := h.2; omega
    rw [hL]; simp [hn]
  | @finalST _ _ i tid a k w r o ow hr ha _ ho hw hread hwo hword h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      h11 h12 h13 h14 h15 h16 =>
    exact .scanFinal hr ha ho hw hread hwo hword (by rw [h1]; rfl) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h16
  | @skip _ _ i tid a k w r o ow rc hr ha _ ho hw hread hwo hword hle hobs hrc hband hV hrd
      hheld hD hL hdl hm =>
    obtain ⟨ow', hwo', e⟩ := hobs
    have e' : ow'.1.rc = ow.1.rc := by
      have : s.V.heap w = some ow' := hwo'
      rw [hwo] at this; cases this; rfl
    subst e
    rw [e'] at hrc hband
    have hup : RcUpdate (fun _ => ow.1.rc) w s.V s.rd s'.V s'.rd := by
      rw [hV, hrd]; exact RcUpdate.self hwo hword
    refine .scanLive hr ha ho hw hread hwo hword (decRef_skip hrc hband) hup hheld hD ?_ hdl hm
    rw [hL]; simp
  | @check _ _ i tid a k w r o ow rc hr ha hrel ho hw hread hwo hword _ hobs hlo hhi hb hfr hV hrd
      hheld hL hD hdl hm =>
    obtain ⟨ow', hwo', e⟩ := hobs
    have hwo'' : s.V.heap w = some ow' := hwo'
    exact .scanCheck hr ha hrel ho hw hread hwo'' hword (by rw [e]; exact hlo) (by rw [e]; exact hhi)
      hb hfr hV hrd hheld hL hD hdl hm
  | commit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    exact .scanCommit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | @finalMT _ _ i tid a k w r o ow hr ha _ ho hw hread hwo hword h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      h11 h12 h13 h14 h15 h16 =>
    exact .scanFinal hr ha ho hw hread hwo hword (by rw [h1]; rfl) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h16
  | free h1 h2 _ h4 h5 h6 h7 _ h8 h9 h10 h11 h12 h13 =>
    exact .free h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | pop h1 h2 _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .pop h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | finish h1 h2 h3 h4 h5 h6 h7 h8 => exact .finish h1 h2 h3 h4 h5 h6 h7 h8

/-- **A merged drop off the band, with no record open, is a labelled step**
(not trusted): every merged `scanLive` pair at a run with no record open
(`r.rel = none`) and the child's count outside `(LEAN_RC_STICKY_DROP, 0)`
is, at any thread, `plainLive` at a count above 1 and `skip` otherwise
(`decRef` leaves a persistent or a frozen count as it is, so the update
writes nothing). The other merged `scanLive` pairs:
- (i) a record open: at the record's child and a count in
  `(LEAN_RC_STICKY_DROP, -1)` the pair is `commit`'s
  (`DelStepAt.of_scanLive_open`). Otherwise it has no label: the frozen or
  stuck no-write retest (tested by `no_retest`,
  `tests/LeanObjectModelTests/OwnDelMatrix.lean`), a record on another
  child than the slot's, or a nonnegative count with a record open. `dec`
  (object.cpp:343-349) takes the sticky test once (`lean_is_never_freed`,
  347) and adds at 349, with no test between, so once the test has opened
  the drop there is no retest; at the call's run, at every cut of a
  `SeqRD` run in the call's deletion, given the cut invariant (`PhaseCut`)
  at the run's first cut and `SeqRD.phase`'s premises, the cut invariant
  carries `RecordOKAt` (`PhaseCut.recordJ`): an open record is on the
  active slot's child, its count in `(LEAN_RC_STUCK_ST, 0)`, so neither of
  the last two applies there.
- (ii) no record and the count in band: the whole multi-threaded drop, no
  label (tested by `no_whole`, `tests/LeanObjectModelTests/OwnDel.lean`);
  given a thread below `threadBound` not releasing, it is `check` then
  `commit` (`DelStepAt.of_scanLive_band`), a composition, not a label. -/
theorem DelStepAt.of_scanLive {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    {rc' : Int} (tid : Nat) (hr : s.dels[i]? = some r) (ha : r.active = some (a, k))
    (hrel : r.rel = none) (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w)
    (hread : DelScanRead s.rd a o k) (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (hdec : decRef ow.1.rc = some rc') (hup : RcUpdate (fun _ => rc') w s.V s.rd s'.V s'.rd)
    (hheld : s'.held = s.held) (hD : s'.D = s.D)
    (hL : s'.L = s.L ++ (if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [.skippedDrop w] else []) ++
      [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel))
    (hband : ¬ (Layout.rcStickyDrop < ow.1.rc ∧ ow.1.rc < 0)) :
    if 1 < ow.1.rc then DelStepAt A (.plainLive i tid a k w) (fun _ => 0) s s'
    else DelStepAt A (.skip i tid a k w ow.1.rc) (fun _ => 0) s s' := by
  obtain ⟨o', ho', hV, hW, hB⟩ := hup
  rw [hwo] at ho'; cases ho'
  by_cases hgt : 1 < ow.1.rc
  · simp only [hgt, ↓reduceIte]
    have e : rc' = ow.1.rc - 1 := by
      unfold decRef at hdec; simp only [hgt, ↓reduceIte, Option.some.injEq] at hdec; exact hdec.symm
    subst e
    refine .plainLive hr ha hrel ho hw hread hwo hword hgt ⟨ow, hwo, hV, hW, hB⟩ hheld hD ?_ hdl hm
    have hn : ¬ ((rawCount ow.1.rc).isSome ∧ ow.1.rc - 1 = ow.1.rc) := fun h => by omega
    rw [hL]; simp [hn]
  · simp only [hgt, ↓reduceIte]
    have h1 : ow.1.rc ≠ 1 := fun e => by
      rw [e, show decRef 1 = none by decide] at hdec; cases hdec
    have hle : ow.1.rc ≤ 0 := by omega
    have hb2 : ow.1.rc = 0 ∨ ow.1.rc ≤ Layout.rcStickyDrop := by omega
    have e : rc' = ow.1.rc := by
      rw [decRef_skip hle hb2] at hdec; exact (Option.some.inj hdec).symm
    subst e
    have hV' : s'.V = s.V := by rw [hV, LeanHeap.setRc_self hwo]
    have hrd : s'.rd = s.rd := by
      obtain ⟨o'', ho'', -, -, hb, -, -⟩ := hword
      rw [hwo] at ho''; cases ho''
      funext x
      by_cases hx : w ≤ x ∧ x < w + 4
      · obtain ⟨j, rfl⟩ : ∃ j, x = w + j := ⟨x - w, by omega⟩
        have hj : j < (rcBytes ow.1.rc).length := by rw [rcBytes_length]; omega
        rw [hB j hj, hb j hj]
      · exact hW x (by omega)
    refine .skip hr ha hrel ho hw hread hwo hword hle ⟨ow, hwo, rfl⟩ hle hb2 hV' hrd hheld hD ?_ hdl
      hm
    rw [hL]; simp

/-- **A merged drop in band, with no record open, is `check` then `commit`**
(not trusted): the merged `scanLive` pair at a run with no record open and
the child's count in `(LEAN_RC_STICKY_DROP, -1)` (the whole multi-threaded
drop, which has no label, `no_whole`) is, for any thread `tid` below
`threadBound` not already releasing, the `check` at `tid` (the record
opened) then the `commit` (the add, the record closed), with no own step
between them; the two steps end at the merged step's post-state. It is a
composition, not an atomic step: other threads' steps may land between the
two. The split is conditional on such a thread. At the call's run, at a
cut where the phase shape holds, `DelPhaseShape.fresh` gives the call's own
(at every cut of a `SeqRD` run in the call's deletion the cut invariant
carries that shape, given the cut invariant at the run's first cut and `SeqRD.phase`'s
premises, `PhaseCut`); at another thread's run the
model records no deleting thread, and none is shown to exist. The runtime
motivation: the deleting thread runs `dec` synchronously inside the
deletion loop (`lean_dec_ref_cold` calls `lean_del_core` at
object.cpp:480, which calls `dec` at 438, or through `lean_del_core_other`
at 442, at 391), with no release of its own in flight. -/
theorem DelStepAt.of_scanLive_band {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    {rc' : Int} {tid : Nat} (htid : tid < threadBound) (hfr : tid ∉ s.releasers)
    (hr : s.dels[i]? = some r) (ha : r.active = some (a, k)) (hrel : r.rel = none)
    (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w) (hread : DelScanRead s.rd a o k)
    (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (hdec : decRef ow.1.rc = some rc') (hup : RcUpdate (fun _ => rc') w s.V s.rd s'.V s'.rd)
    (hheld : s'.held = s.held) (hD : s'.D = s.D)
    (hL : s'.L = s.L ++ (if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [.skippedDrop w] else []) ++
      [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel))
    (hband : Layout.rcStickyDrop < ow.1.rc ∧ ow.1.rc < 0) :
    DelStepAt A (.check i tid a k w ow.1.rc) (fun _ => 0) s
        { s with dels := s.dels.set i ⟨r.active, r.todo, some (tid, w)⟩ } ∧
      DelStepAt A (.commit i tid a k w) (fun _ => 0)
        { s with dels := s.dels.set i ⟨r.active, r.todo, some (tid, w)⟩ } s' := by
  have hlen : i < s.dels.length := (List.getElem?_eq_some_iff.mp hr).1
  have hne : ow.1.rc ≠ -1 := fun e => by rw [e, show decRef (-1) = none by decide] at hdec; cases hdec
  have hst : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
  have e : rc' = ow.1.rc + 1 := by
    have h1 : ¬ 1 < ow.1.rc := by omega
    have h0 : ow.1.rc ≠ 0 := by omega
    have h1' : ow.1.rc ≠ 1 := by omega
    have hn : ¬ (0 ≤ ow.1.rc ∨ ow.1.rc ≤ Layout.rcStickyDrop) := by omega
    unfold decRef decRefCold at hdec
    simp only [h1, h0, h1', hn, hne, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq]
      at hdec
    exact hdec.symm
  subst e
  have happ : s.V.CountApart w := by
    obtain ⟨o'', ho'', -, -, -, -, hc⟩ := hword
    rw [hwo] at ho''; cases ho''
    exact hc (by
      unfold decRef decRefCold
      have h1 : ¬ 1 < ow.1.rc := by omega
      have h0 : ow.1.rc ≠ 0 := by omega
      have h1' : ow.1.rc ≠ 1 := by omega
      have hn : ¬ (0 ≤ ow.1.rc ∨ ow.1.rc ≤ Layout.rcStickyDrop) := by omega
      simp only [h1, h0, h1', hn, hne, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq]
      omega)
  refine ⟨.check hr ha hrel ho hw hread hwo hword hband.2 ⟨ow, hwo, rfl⟩ hband.1 hband.2 htid hfr
    rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  have hup' : RcUpdate (fun rc => rc + 1) w s.V s.rd s'.V s'.rd := by
    obtain ⟨o', ho', hV, hW, hB⟩ := hup
    rw [hwo] at ho'; cases ho'
    exact ⟨ow, hwo, hV, hW, hB⟩
  have hn : ¬ ((rawCount ow.1.rc).isSome ∧ ow.1.rc + 1 = ow.1.rc) := fun h => by omega
  refine .commit (r := ⟨r.active, r.todo, some (tid, w)⟩) (List.getElem?_set_self hlen) ha rfl ho hw
    hwo (by omega) (by omega) hword happ hup' hheld hD (by rw [hL]; simp [hn]) ?_ hm
  rw [hdl, List.set_set]

/-- **A merged drop in band with its record open is `commit`'s** (not
trusted): the merged `scanLive` pair at a run with `(tid, w)` open, `w`
the slot's child, at a count in `(LEAN_RC_STICKY_DROP, -1)` (the add,
one up). -/
theorem DelStepAt.of_scanLive_open {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    {rc' : Int} {tid : Nat} (hr : s.dels[i]? = some r) (ha : r.active = some (a, k))
    (hrel : r.rel = some (tid, w)) (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w)
    (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (hdec : decRef ow.1.rc = some rc') (hup : RcUpdate (fun _ => rc') w s.V s.rd s'.V s'.rd)
    (hheld : s'.held = s.held) (hD : s'.D = s.D)
    (hL : s'.L = s.L ++ (if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [.skippedDrop w] else []) ++
      [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo, none⟩)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel))
    (hband : Layout.rcStickyDrop < ow.1.rc ∧ ow.1.rc < -1) :
    DelStepAt A (.commit i tid a k w) (fun _ => 0) s s' := by
  have hst : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
  have h1 : ¬ 1 < ow.1.rc := by omega
  have h0 : ow.1.rc ≠ 0 := by omega
  have h1' : ow.1.rc ≠ 1 := by omega
  have hne : ow.1.rc ≠ -1 := by omega
  have hn : ¬ (0 ≤ ow.1.rc ∨ ow.1.rc ≤ Layout.rcStickyDrop) := by omega
  have hd : decRef ow.1.rc = some (ow.1.rc + 1) := by
    unfold decRef decRefCold
    simp only [h1, h0, h1', hn, hne, ↓reduceIte, ne_eq, not_false_eq_true]
  rw [hd, Option.some.injEq] at hdec
  subst hdec
  have happ : s.V.CountApart w := by
    obtain ⟨o'', ho'', -, -, -, -, hc⟩ := hword
    rw [hwo] at ho''; cases ho''
    exact hc (by rw [hd]; simp only [ne_eq, Option.some.injEq]; omega)
  have hup' : RcUpdate (fun rc => rc + 1) w s.V s.rd s'.V s'.rd := by
    obtain ⟨o', ho', hV, hW, hB⟩ := hup
    rw [hwo] at ho'; cases ho'
    exact ⟨ow, hwo, hV, hW, hB⟩
  have hn' : ¬ ((rawCount ow.1.rc).isSome ∧ ow.1.rc + 1 = ow.1.rc) := fun h => by omega
  exact .commit hr ha hrel ho hw hwo (by omega) hband.2 hword happ hup' hheld hD
    (by rw [hL]; simp [hn']) hdl hm

/-- **A merged exhausting add at -1 with its record open is `finalMT`'s**
(not trusted): the merged `scanFinal` pair at a run with `(tid, w)` open,
`w` the slot's child, at `-1`. -/
theorem DelStepAt.of_scanFinal_open {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    {tid : Nat} (hr : s.dels[i]? = some r) (ha : r.active = some (a, k))
    (hrel : r.rel = some (tid, w)) (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w)
    (hread : DelScanRead s.rd a o k) (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (hm1 : ow.1.rc = -1) (h0 : s.held w = 0) (hsrc : ∀ x ∈ s.L, x.target = w → x.src.isSome)
    (hst : ∀ x, s.L.count (.stale w x) = 0) (hk : DelKind ow.2) (hb : AllocBacked s.V w ow)
    (hp : Packable (r.todo.head?.getD 0)) (hV : s'.V = s.V) (hW : WritesOnly s.rd s'.rd w 6)
    (hlink : LinkAt s'.rd w (r.todo.head?.getD 0)) (hheld : s'.held = s.held)
    (hD : s'.D = w :: s.D) (hL : s'.L = s.L ++ [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo, none⟩)
    (hhi : ∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel)) :
    DelStepAt A (.finalMT i tid a k w) (fun _ => 0) s s' :=
  .finalMT hr ha hrel ho hw hread hwo hword hm1 h0 hsrc hst hk hb hp hV hW hlink hheld hD hL hdl hhi
    hm

/-- **A merged final drop at 1, with no record open, is `finalST`'s** (not
trusted): every merged `scanFinal` pair at a run with no record open and
the child's count not -1 is, at any thread, the single-threaded final drop
(`decRef` frees only at 1 and at -1, `decRef_eq_none`). -/
theorem DelStepAt.of_scanFinal {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    (tid : Nat) (hr : s.dels[i]? = some r) (ha : r.active = some (a, k)) (hrel : r.rel = none)
    (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w)
    (hread : DelScanRead s.rd a o k) (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (hdec : decRef ow.1.rc = none) (h0 : s.held w = 0)
    (hsrc : ∀ x ∈ s.L, x.target = w → x.src.isSome)
    (hst : ∀ x, s.L.count (.stale w x) = 0) (hk : DelKind ow.2) (hb : AllocBacked s.V w ow)
    (hp : Packable (r.todo.head?.getD 0)) (hV : s'.V = s.V) (hW : WritesOnly s.rd s'.rd w 6)
    (hlink : LinkAt s'.rd w (r.todo.head?.getD 0)) (hheld : s'.held = s.held)
    (hD : s'.D = w :: s.D) (hL : s'.L = s.L ++ [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo, none⟩)
    (hhi : ∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel)) (hne : ow.1.rc ≠ -1) :
    DelStepAt A (.finalST i tid a k w) (fun _ => 0) s s' :=
  .finalST hr ha hrel ho hw hread hwo hword ((decRef_eq_none hdec).resolve_right hne) h0 hsrc hst hk
    hb hp hV hW hlink hheld hD hL hdl hhi hm

/-- **A merged exhausting drop at -1, with no record open, is `check` then
`finalMT`** (not trusted): the merged `scanFinal` pair at a run with no
record open and the child's count at -1 (the whole multi-threaded final
drop, which has no label, `no_final_unopened` in the matrix tests) is,
for any thread `tid` below `threadBound` not already releasing, the `check`
at `tid` (the record opened, the test at -1) then the `finalMT` (the add
returning -1, the child pushed, the record closed), with no own step
between them; the two steps end at the merged step's post-state. As for
`DelStepAt.of_scanLive_band`, it is a composition, not an atomic step, and
the split is conditional on such a thread; at the call's run, at a cut where
the phase shape holds, `DelPhaseShape.fresh` gives the call's own (at every
cut of a `SeqRD` run in the call's deletion the cut invariant carries that
shape, given the cut invariant at the run's first cut and `SeqRD.phase`'s premises,
`PhaseCut`). -/
theorem DelStepAt.of_scanFinal_band {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj}
    {tid : Nat} (htid : tid < threadBound) (hfr : tid ∉ s.releasers)
    (hr : s.dels[i]? = some r) (ha : r.active = some (a, k)) (hrel : r.rel = none)
    (ho : s.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w)
    (hread : DelScanRead s.rd a o k) (hwo : s.V.heap w = some ow) (hword : CountWordAt A s.V s.rd w)
    (h0 : s.held w = 0) (hsrc : ∀ x ∈ s.L, x.target = w → x.src.isSome)
    (hst : ∀ x, s.L.count (.stale w x) = 0) (hk : DelKind ow.2) (hb : AllocBacked s.V w ow)
    (hp : Packable (r.todo.head?.getD 0)) (hV : s'.V = s.V) (hW : WritesOnly s.rd s'.rd w 6)
    (hlink : LinkAt s'.rd w (r.todo.head?.getD 0)) (hheld : s'.held = s.held)
    (hD : s'.D = w :: s.D) (hL : s'.L = s.L ++ [.stale a w])
    (hdl : s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo, none⟩)
    (hhi : ∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome)
    (hm : s'.marks.map (·.rel) = s.marks.map (·.rel)) (hm1 : ow.1.rc = -1) :
    DelStepAt A (.check i tid a k w (-1)) (fun _ => 0) s
        { s with dels := s.dels.set i ⟨r.active, r.todo, some (tid, w)⟩ } ∧
      DelStepAt A (.finalMT i tid a k w) (fun _ => 0)
        { s with dels := s.dels.set i ⟨r.active, r.todo, some (tid, w)⟩ } s' := by
  have hlen : i < s.dels.length := (List.getElem?_eq_some_iff.mp hr).1
  refine ⟨.check hr ha hrel ho hw hread hwo hword (by omega) ⟨ow, hwo, hm1⟩ (by decide)
    (by decide) htid hfr rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  refine .finalMT (r := ⟨r.active, r.todo, some (tid, w)⟩) (List.getElem?_set_self hlen) ha rfl ho hw
    hread hwo hword hm1 h0 hsrc hst hk hb hp hV hW hlink hheld hD hL ?_ hhi hm
  rw [hdl, List.set_set]

/-! ## The read policy agrees with the current count -/

/-- **A step's run condition** (not trusted): its test's reading agrees with
the current count, in both directions (a `check` reads a count that passes
now, a `skip` one that is skipped now); every other label, `True`. -/
def DelObsAgree : DelAct → GState → Prop
  | .check _ _ _ _ w _, s => ∃ ow, s.V.heap w = some ow ∧ Layout.rcStickyDrop < ow.1.rc ∧ ow.1.rc < 0
  | .skip _ _ _ _ w _, s =>
      ∃ ow, s.V.heap w = some ow ∧ ow.1.rc ≤ 0 ∧ (ow.1.rc = 0 ∨ ow.1.rc ≤ Layout.rcStickyDrop)
  | _, _ => True

/-- Under the current read policy every labelled step's test agrees with
the current count. -/
theorem DelObsAgree.of_current {act : DelAct} {c : Nat → Nat} {s s' : GState}
    (h : DelStepAt A act c s s') : DelObsAgree act s := by
  cases h with
  | skip _ _ _ _ _ _ _ _ _ hobs hrc hband =>
    obtain ⟨ow, hwo, e⟩ := hobs
    exact ⟨ow, hwo, by rw [e]; exact hrc, by rw [e]; exact hband⟩
  | check _ _ _ _ _ _ _ _ _ hobs hlo hhi =>
    obtain ⟨ow, hwo, e⟩ := hobs
    exact ⟨ow, hwo, by rw [e]; exact hlo, by rw [e]; exact hhi⟩
  | _ => trivial

/-! ## The call's own edges -/

/-- **The call's release phase, with its deletion** (trusted, docs/TRUST.md;
OP3-5-DEL): a release phase (`base`), or the call's deletion of `a`, its run
at index `i` of the deletion list (`del a i`). The index moves with other
threads' edits to the list (`DelsEdit.cursor`). -/
inductive PhaseRD where
  | base (φ : PhaseR)
  | del (a i : Nat)
  deriving DecidableEq, Repr

/-- **The frame every own deletion edge keeps** (trusted, docs/TRUST.md;
OP3-5-DEL): the operations in flight, the raw and reserved blocks, the
call's references and tokens, and its get window token, kept and closed
(`callWin`, `noWin`; `RunState.callWin`, GETWIN-2: the deleting thread runs
`lean_dec_ref_cold`'s free loop, src/runtime/object.cpp:478-484 at the pin
4b0b4e96, and `lean_del_core`, 433-444, not `lean_st_ref_get`, whose window
runs only the saved word's increment: docs/TRUST.md, the get-window row);
the markings as `EnvStepP.del` leaves them. -/
structure DelOwnFrame (s s₁ : RunState) : Prop where
  pend : s₁.g.pend = s.g.pend
  raw : s₁.g.raw = s.g.raw
  resv : s₁.g.resv = s.g.resv
  marks : s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D)
  mine : s₁.mine = s.mine
  mineTok : s₁.mineTok = s.mineTok
  hfTok : s₁.hfTok = s.hfTok
  callWin : s₁.callWin = s.callWin
  noWin : s.callWin = none

/-- **The call's final landing, started as a deletion** (trusted,
docs/TRUST.md; OP3-5-DEL): `OwnRel.final`'s record, object at `-1` and
no marking of the call's (`GState.CallIdle`), the labelled start `DelStepAt A (.start tid a)`, the record
consumed (the operations in flight less it), and the rest of the frame,
the call's get window token kept and closed (`callWin`, `noWin`;
`DelOwnFrame`'s reason).
The deletion consumes the record's reference (`single a`). -/
inductive OwnDelStart (A : AddrProfile) (tid a : Nat) :
    (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | start {s s₁ : RunState} {o : Obj}
      (rec : .release tid a ∈ s.g.pend) (obj : s.g.V.heap a = some o) (rc : o.1.rc = -1)
      (idle : s.g.CallIdle)
      (step : DelStepAt A (.start tid a) (single a) s.g s₁.g)
      (marks : s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D))
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok)
      (callWin : s₁.callWin = s.callWin) (noWin : s.callWin = none) :
      OwnDelStart A tid a (single a) (fun _ => 0) s s₁

/-- **The call's deletion step** (trusted, docs/TRUST.md; OP3-5-DEL): a
loop label at the call's run `i`, by the call's thread, with the frame. -/
inductive OwnDelLoop (A : AddrProfile) (tid i : Nat) : DelAct → RunState → RunState → Prop
  | step {s s₁ : RunState} {act : DelAct} (at_ : act.idx = i) (by_ : act.tid = tid)
      (loop : act.isLoop = true) (h : DelStepAt A act (fun _ => 0) s.g s₁.g)
      (frame : DelOwnFrame s s₁) : OwnDelLoop A tid i act s s₁

/-- **The call's deletion's exit** (trusted, docs/TRUST.md; OP3-5-DEL): the
labelled exit at the call's run, with the frame. -/
inductive OwnDelFinish (A : AddrProfile) (tid i : Nat) : RunState → RunState → Prop
  | finish {s s₁ : RunState} (h : DelStepAt A (.finish i tid) (fun _ => 0) s.g s₁.g)
      (frame : DelOwnFrame s s₁) : OwnDelFinish A tid i s s₁

/-- **The call's own edge, with its deletion** (trusted, docs/TRUST.md;
OP3-5-DEL): at a release phase, `OwnE_R`; from an open release on `a`, the
deletion's start to `del a 0`; during the deletion, a loop step at its run;
the exit to `idle`. `OwnE_R` is kept whole, so from an open release at `-1`
both routes are edges: the atomic final landing (`OwnRel.final`) to `idle`,
and the split deletion's start. -/
def OwnE_RD (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (φ : PhaseRD) (c p : Nat → Nat) (s s₁ : RunState) (φ₁ : PhaseRD) : Prop :=
  (∃ ψ ψ₁, φ = .base ψ ∧ φ₁ = .base ψ₁ ∧ OwnE_R A Ψ Q₀ Q tid hf W ψ c p s s₁ ψ₁) ∨
  (∃ a rcT t, φ = .base (.rel a rcT t) ∧ φ₁ = .del a 0 ∧ OwnDelStart A tid a c p s s₁) ∨
  (∃ a i act, φ = .del a i ∧ φ₁ = .del a i ∧ c = (fun _ => 0) ∧ p = (fun _ => 0) ∧
    OwnDelLoop A tid i act s s₁) ∨
  (∃ a i, φ = .del a i ∧ φ₁ = .base .idle ∧ c = (fun _ => 0) ∧ p = (fun _ => 0) ∧
    OwnDelFinish A tid i s s₁)

/-- **An own deletion edge has no window of the call's at either end**
(GETWIN-2): `OwnDelStart`'s `noWin`, with its frame `callWin`. -/
theorem OwnDelStart.callWin_none {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) : s.callWin = none ∧ s₁.callWin = none := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ callWin noWin => exact ⟨noWin, callWin.trans noWin⟩

/-- `OwnDelStart.callWin_none` for a loop step or the exit (`DelOwnFrame`'s
`noWin`, with its frame `callWin`). -/
theorem DelOwnFrame.callWin_none {s s₁ : RunState} (h : DelOwnFrame s s₁) :
    s.callWin = none ∧ s₁.callWin = none :=
  ⟨h.noWin, h.callWin.trans h.noWin⟩

/-! ## Another thread's edits to the deletion list -/

/-- **An edit to the deletion list and the run it is at** (trusted,
docs/TRUST.md; OP3-5-DEL). -/
inductive DelsEdit where
  | keep
  | push
  | touch (j : Nat)
  | erase (j : Nat)
  deriving DecidableEq, Repr

/-- **What an edit does to the list** (trusted, docs/TRUST.md; OP3-5-DEL). -/
def DelsEdit.Apply : DelsEdit → List DelRun → List DelRun → Prop
  | .keep, ds, ds' => ds' = ds
  | .push, ds, ds' => ∃ r, ds' = r :: ds
  | .touch j, ds, ds' => j < ds.length ∧ ∃ r, ds' = ds.set j r
  | .erase j, ds, ds' => ds[j]? = some ⟨none, [], none⟩ ∧ ds' = ds.eraseIdx j

/-- **Another thread's edit, and the call's cursor after it** (trusted,
docs/TRUST.md; OP3-5-DEL): the cursor moves past a pushed run and an erased
earlier one; an edit at the call's run `i` is no other thread's (`none`): no
other thread reaches a deletion run's worklist, a local of its thread's
`lean_dec_ref_cold` (object.cpp:478). -/
def DelsEdit.cursor (i : Nat) : DelsEdit → Option Nat
  | .keep => some i
  | .push => some (i + 1)
  | .touch j => if j = i then none else some i
  | .erase j => if j = i then none else some (if j < i then i - 1 else i)

/-- **Another thread's edge during the call's deletion, at an edit**
(trusted, docs/TRUST.md; OP3-5-DEL): the phase stays the deletion of `a`,
the call's releases are left alone (`RelFrame`), and the edit `e` takes the
deletion list from before to after, not at the call's run, moving the
cursor. -/
def EnvE_RDAt (tid : Nat) (e : DelsEdit) (φ : PhaseRD) (s s₁ : RunState) (φ₁ : PhaseRD) : Prop :=
  ∃ a i i₁, φ = .del a i ∧ φ₁ = .del a i₁ ∧ RelFrame tid s s₁ ∧
    e.Apply s.g.dels s₁.g.dels ∧ e.cursor i = some i₁

/-- **Another thread's edge, with the call's deletion** (trusted,
docs/TRUST.md; OP3-5-DEL): at a release phase, `EnvE_R`; during the call's
deletion, `EnvE_RDAt` at some edit. -/
def EnvE_RD (tid : Nat) (W : List Nat) (φ : PhaseRD) (c p : Nat → Nat) (s s₁ : RunState)
    (φ₁ : PhaseRD) : Prop :=
  (∃ ψ ψ₁, φ = .base ψ ∧ φ₁ = .base ψ₁ ∧ EnvE_R tid W ψ c p s s₁ ψ₁) ∨
  (∃ e : DelsEdit, EnvE_RDAt tid e φ s s₁ φ₁)

/-- **The call's sequenced release, with its deletion** (trusted,
docs/TRUST.md; OP3-5-DEL): the spine `GRunS.SeqOn` at the phase `PhaseRD`,
the own edge `OwnE_RD` and the other threads' condition `EnvE_RD`. -/
abbrev SeqRD (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → PhaseRD → RunState → List RunStep → PhaseRD → Prop :=
  GRunS.SeqOn A Ψ PhaseRD (OwnE_RD A Ψ Q₀ Q tid hf) (EnvE_RD tid) Q P tid hf

/-! ## The deletion's invariant (not trusted) -/

/-- What the call's run has still to drop (not trusted): the children of the
active object's slots from the cursor on, the children of the queued
objects, and what owning edges reach from them off the deletion list. -/
inductive RunReach (g : GState) (r : DelRun) : Nat → Prop
  | slot {a k j w : Nat} {o : Obj} : r.active = some (a, k) → g.V.heap a = some o → k ≤ j →
      (delRefs o.2)[j]? = some w → RunReach g r w
  | queued {t j w : Nat} {o : Obj} : t ∈ r.todo → g.V.heap t = some o →
      (delRefs o.2)[j]? = some w → RunReach g r w
  | step {x y : Nat} : RunReach g r x → x ∉ g.D → g.OwnsEdge x y → RunReach g r y

/-- **The call's deletion's structural invariant** at `del a i` (not
trusted). `discL` gives the whole discipline only with the ledger bound
(`DisciplineS` has `ledgerWF` as a field): a cut where the bound fails has
these fields but not the discipline. -/
structure DelPhaseShape (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (W : List Nat)
    (a i : Nat) (s : RunState) : Prop where
  cursor : ∃ r, s.g.dels[i]? = some r ∧ ∀ t w, r.rel = some (t, w) → t = tid ∧
    ∃ b k o, r.active = some (b, k) ∧ s.g.V.heap b = some o ∧ (delRefs o.2)[k]? = some w
  noRel : ∀ b, s.g.pend.count (.release tid b) = 0
  noCleanup : ∀ m ∈ s.g.marks, m.releaser? ≠ some tid
  childAt : ∀ j r, s.g.dels[j]? = some r → r.releaser? = some tid → j = i
  noCheck : ∀ b, s.g.pend.count (.staleCheck tid b) = 0
  idx : W = []
  idle : s.g.CallIdle
  tidBound : tid < threadBound
  /-- everything the call's run has still to drop is shared, so the call's
  own steps meet no single-threaded child (`DelPhaseShape.noST`) -/
  runShared : ∀ r, s.g.dels[i]? = some r → ∀ x o, RunReach s.g r x → s.g.V.heap x = some o →
    isUnshared o.1.rc = false
  discL : s.g.LedgerWF → DisciplineS Q P hf W s

/-- The call's deletion's invariant (not trusted): the structural part and
the ledger bound. -/
def DelPhaseInv (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (W : List Nat) (a i : Nat)
    (s : RunState) : Prop :=
  DelPhaseShape Q P tid hf W a i s ∧ s.g.LedgerWF

/-- **The call's thread is no releaser while its run has no record open**
(not trusted): at a cut where the phase shape holds, the call's thread
has no release in flight (`noRel`), no marking's cleanup (`noCleanup`),
and no deletion record but at its run (`childAt`), so with that run's
record closed it is free to test, and below `threadBound`. -/
theorem DelPhaseShape.fresh {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {a i : Nat} {s : RunState} (h : DelPhaseShape Q P tid hf W a i s) {r : DelRun}
    (hr : s.g.dels[i]? = some r) (hrel : r.rel = none) :
    tid < threadBound ∧ tid ∉ s.g.releasers := by
  refine ⟨h.tidBound, fun hm => ?_⟩
  simp only [GState.releasers, List.mem_append, List.mem_filterMap] at hm
  rcases hm with (⟨op, hop, he⟩ | ⟨r', hr', he⟩) | ⟨m, hm, he⟩
  · cases op <;> simp only [PendingOp.releaser?, reduceCtorEq, Option.some.injEq] at he
    rename_i t b
    subst he
    exact List.count_eq_zero.mp (h.noRel b) hop
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr'
    obtain rfl := h.childAt j r' hj he
    rw [hr] at hj; cases hj
    simp [DelRun.releaser?, hrel] at he
  · exact h.noCleanup m hm he

/-- **The call's loop takes no single-threaded arm.** -/
theorem DelPhaseShape.noST {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {a i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : DelPhaseShape Q P tid hf W a i s) (hl : OwnDelLoop A tid i act s s₁) :
    (∀ i' t a' k w, act ≠ .plainLive i' t a' k w) ∧ (∀ i' t a' k w, act ≠ .finalST i' t a' k w) := by
  obtain ⟨hat, -, -, hstep, -⟩ := hl
  constructor
  · rintro i' t a' k w rfl
    cases hstep with
    | plainLive hr ha _ ho hw _ hwo _ hgt =>
      simp only [DelAct.idx] at hat; subst hat
      have := h.runShared _ hr _ _ (RunReach.slot ha ho (Nat.le_refl _) hw) hwo
      simp [isUnshared] at this; omega
  · rintro i' t a' k w rfl
    cases hstep with
    | finalST hr ha _ ho hw _ hwo _ h1 =>
      simp only [DelAct.idx] at hat; subst hat
      have := h.runShared _ hr _ _ (RunReach.slot ha ho (Nat.le_refl _) hw) hwo
      simp [isUnshared, h1] at this

/-! ## Own-only runs, labelled (not trusted) -/

/-- The call's loop steps at cursor `0`, each recorded with its label and
the state it starts at (not trusted). -/
inductive OwnDelLoopRun (A : AddrProfile) (tid : Nat) :
    RunState → List (DelAct × RunState) → RunState → Prop
  | nil {s : RunState} : OwnDelLoopRun A tid s [] s
  | cons {s s₁ sE : RunState} {act : DelAct} {tr : List (DelAct × RunState)}
      (h : OwnDelLoop A tid 0 act s s₁) (rest : OwnDelLoopRun A tid s₁ tr sE) :
      OwnDelLoopRun A tid s ((act, s) :: tr) sE

/-- **An own-only run of the call's deletion** (not trusted): the start,
loop steps at `0`, the exit; each trace entry its label and pre-state. -/
inductive OwnDelRunOnly (A : AddrProfile) (tid a : Nat) :
    RunState → List (DelAct × RunState) → RunState → Prop
  | run {s s₀ sE sB : RunState} {c p : Nat → Nat} {tr : List (DelAct × RunState)}
      (start : OwnDelStart A tid a c p s s₀)
      (loop : OwnDelLoopRun A tid s₀ tr sE) (finish : OwnDelFinish A tid 0 sE sB) :
      OwnDelRunOnly A tid a s ((.start tid a, s) :: tr ++ [(.finish 0 tid, sE)]) sB

/-- **Every test of the run agrees with the current count, both outcomes**
(not trusted). -/
def DelChecksAgree {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    (_ : OwnDelRunOnly A tid a s tr sB) : Prop :=
  ∀ x ∈ tr, DelObsAgree x.1 x.2.g

theorem OwnDelLoopRun.agree {tid : Nat} {s sE : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelLoopRun A tid s tr sE) : ∀ x ∈ tr, DelObsAgree x.1 x.2.g := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hl _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨-, -, -, hs, -⟩ := hl; exact DelObsAgree.of_current hs
    · exact ih x hx

/-- Under the current read policy every own-only run's tests agree. -/
theorem DelChecksAgree.of_current {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) : DelChecksAgree h := by
  cases h with
  | run _ hl _ =>
    intro x hx
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · trivial
    · exact hl.agree x hx
    · trivial
    · cases hx

/-- **What the split deletion and the atomic landing agree on** (not
trusted): the abstract heap and view, `held`, `D`, `dels`, `raw`, `resv`,
`marks`, `pend`, the call's references and tokens and its get window token
(`RunState.callWin`); the ledger up to `List.Perm`; the bytes are not
compared. -/
structure DelSameResult (sA sB : RunState) : Prop where
  V : sA.g.V = sB.g.V
  held : sA.g.held = sB.g.held
  D : sA.g.D = sB.g.D
  dels : sA.g.dels = sB.g.dels
  raw : sA.g.raw = sB.g.raw
  resv : sA.g.resv = sB.g.resv
  marks : sA.g.marks = sB.g.marks
  pend : sA.g.pend = sB.g.pend
  mine : sA.mine = sB.mine
  mineTok : sA.mineTok = sB.mineTok
  hfTok : sA.hfTok = sB.hfTok
  callWin : sA.callWin = sB.callWin
  L : sB.g.L.Perm sA.g.L

/-! ## The call's run against the deletion loop (not trusted) -/

/-- The counts the deletion loop starts from (not trusted): `Deletion.lifo`'s. -/
def delCnt₀ (H : LeanHeap) : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0

/-- The deletion loop resumed in the middle of object `a`, at slot `k` (not
trusted): `delLoop`'s body with the slots before `k` already dropped. -/
def delLoopAt (H : LeanHeap) (fuel : Nat) (cnt : Nat → Int) (a k : Nat) (todo : List Nat) :
    Option (List Nat) :=
  (H a).bind fun ob =>
    match decChildren cnt todo ((delRefs ob.2).drop k) with
    | (_, []) => some [a]
    | (cnt', o' :: rest) => (delLoop H fuel cnt' o' rest).map (a :: ·)

/-- What the deletion loop has still to free from a run's position (not
trusted): the active object from its cursor, else the popped top, else
nothing. -/
def delCont (H : LeanHeap) (fuel : Nat) (cnt : Nat → Int) :
    Option (Nat × Nat) → List Nat → Option (List Nat)
  | some (a, k), todo => delLoopAt H fuel cnt a k todo
  | none, t :: rest => delLoop H fuel cnt t rest
  | none, [] => some []

/-- A loop step is its resumption at slot `0`. -/
theorem delLoop_succ (H : LeanHeap) (fuel : Nat) (cnt : Nat → Int) (o : Nat) (todo : List Nat) :
    delLoop H (fuel + 1) cnt o todo = delLoopAt H fuel cnt o 0 todo := by
  simp only [delLoop, delLoopAt, List.drop_zero]
  cases H o <;> rfl

/-- **The drops a run has made to `c`** (not trusted), on the heap `H₀` it
started from: one per reference from an object it freed (`Fd`), one per
slot of the active object before the cursor, and the root's own. -/
def DelRun.dropped (H₀ : LeanHeap) (a : Nat) (Fd : List Nat) (r : DelRun) (c : Nat) : Nat :=
  edgesFrom H₀ Fd c +
    (match r.active with
     | some (b, k) => ((H₀ b).map fun o => ((delRefs o.2).take k).count c).getD 0
     | none => 0) +
    if c = a then 1 else 0

/-- **The call's deletion run against the loop** (not trusted), the run `r`
at index `0` of `g`'s deletion list, from the heap `H₀` the start saw, its
root `a`, having freed `Fd` in order:
- `body`, `noNew`, `freedIff`: every object keeps `H₀`'s header but its
  count and its body, none
  appears, and the freed ones are exactly `Fd`;
- `queuedLive`: a queued object (`DelRun.nodes`) is not yet freed, and is
  on `D`;
- `exhausted`, `survivor`: a freed or queued object's drops so far exhaust
  its `H₀` count; any other object's count is what its drops so far leave;
- `order`: `Deletion.order` for `Fd`, and the active object's exhausting
  drops came from `Fd` and the root;
- `relOpen`: an open child release is at the cursor's child, whose count
  passed the test (so the add is the loop's `decRef`);
- `sim`: some loop counts, agreeing with the heap's on every object still
  there, from which `delCont` continues the loop: the loop from the root is
  `Fd` followed by what `delCont` frees.
That the freed and queued objects are distinct is `DelRunInv.nodup`, from a
loop whose result is (`DelLoopNodup`). -/
structure DelRunInv (H₀ : LeanHeap) (a : Nat) (g : GState) (Fd : List Nat) (r : DelRun) :
    Prop where
  run : g.dels[0]? = some r
  body : ∀ c o, g.V.heap c = some o → ∃ o₀, H₀ c = some o₀ ∧ o = ({ o₀.1 with rc := o.1.rc }, o₀.2)
  noNew : ∀ c, H₀ c = none → g.V.heap c = none
  freedIff : ∀ c, c ∈ Fd ↔ ((H₀ c).isSome ∧ g.V.heap c = none)
  queuedLive : ∀ c ∈ r.nodes, (g.V.heap c).isSome ∧ c ∈ g.D
  exhausted : ∀ c o₀, H₀ c = some o₀ → (c ∈ Fd ∨ c ∈ r.nodes) →
    decN o₀.1.rc (r.dropped H₀ a Fd c) = none
  survivor : ∀ c o₀ o, H₀ c = some o₀ → g.V.heap c = some o → c ∉ r.nodes →
    decN o₀.1.rc (r.dropped H₀ a Fd c) = some o.1.rc
  order : ∀ i (h : i < Fd.length), ∃ o, H₀ Fd[i] = some o ∧
    decN o.1.rc (edgesFrom H₀ (Fd.take i) Fd[i] + if Fd[i] = a then 1 else 0) = none
  activeOrder : ∀ b k o, r.active = some (b, k) → H₀ b = some o →
    decN o.1.rc (edgesFrom H₀ Fd b + if b = a then 1 else 0) = none
  relOpen : ∀ t w, r.rel = some (t, w) → ∃ b k ob ow, r.active = some (b, k) ∧
    g.V.heap b = some ob ∧ (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧
    Layout.rcStickyDrop < ow.1.rc ∧ ow.1.rc < 0
  sim : ∃ m cnt, (∀ c o, g.V.heap c = some o → cnt c = o.1.rc) ∧
    ∀ fuel, delLoop H₀ (fuel + m) (delCnt₀ H₀) a [] =
      (delCont H₀ fuel cnt r.active r.todo).map (Fd ++ ·)

/-- **The loop from the root frees distinct objects** (not trusted): what
`Deletion` states of its `F`. -/
def DelLoopNodup (H₀ : LeanHeap) (a : Nat) : Prop :=
  ∃ N F, delLoop H₀ N (delCnt₀ H₀) a [] = some F ∧ F.Nodup

theorem Deletion.loopNodup {H H' : LeanHeap} {a : Nat} {F : List Nat} (hD : Deletion H a F H') :
    DelLoopNodup H a := by
  obtain ⟨N, hN⟩ := hD.lifo
  exact ⟨N, F, hN, hD.nodup⟩

/-- More fuel, the same result. -/
theorem delLoop_mono {H : LeanHeap} : ∀ {n : Nat} {cnt : Nat → Int} {o : Nat} {todo R : List Nat}
    (m : Nat), delLoop H n cnt o todo = some R → delLoop H (n + m) cnt o todo = some R
  | 0, _, _, _, _, _, h => by simp [delLoop] at h
  | n + 1, cnt, o, todo, R, m, h => by
    rw [Nat.add_right_comm]
    simp only [delLoop] at h ⊢
    cases ho : H o with
    | none => simp [ho] at h
    | some ob =>
      simp only [ho, bind, Option.bind] at h ⊢
      generalize decChildren cnt todo (delRefs ob.2) = d at h ⊢
      obtain ⟨k, l⟩ := d
      cases l with
      | nil => exact h
      | cons o' rest =>
        simp only at h ⊢
        obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [delLoop_mono m hR']; rfl

/-- The objects the loop starts from and has queued are among those it
frees, as often. -/
theorem decChildren_todo (cnt : Nat → Int) : ∀ (cs todo : List Nat),
    ∃ P, (decChildren cnt todo cs).2 = P ++ todo
  | [], todo => ⟨[], rfl⟩
  | c :: cs, todo => by
    simp only [decChildren]
    split
    · exact decChildren_todo _ cs todo
    · obtain ⟨P, hP⟩ := decChildren_todo cnt cs (c :: todo)
      exact ⟨P ++ [c], by rw [hP]; simp⟩

theorem delLoop_count {H : LeanHeap} : ∀ {n : Nat} {cnt : Nat → Int} {o : Nat} {todo R : List Nat},
    delLoop H n cnt o todo = some R → ∀ x, (o :: todo).count x ≤ R.count x
  | 0, _, _, _, _, h => by simp [delLoop] at h
  | n + 1, cnt, o, todo, R, h => by
    intro x
    simp only [delLoop] at h
    cases ho : H o with
    | none => simp [ho] at h
    | some ob =>
      simp only [ho, bind, Option.bind] at h
      obtain ⟨P, hP⟩ := decChildren_todo cnt (delRefs ob.2) todo
      generalize decChildren cnt todo (delRefs ob.2) = d at h hP
      obtain ⟨k, l⟩ := d
      simp only at hP
      cases l with
      | nil =>
        cases h
        have : todo = [] := (List.append_eq_nil_iff.mp hP.symm).2
        subst this; exact Nat.le_refl _
      | cons o' rest =>
        simp only at h
        obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := delLoop_count hR' x
        rw [hP] at ih
        simp only [List.count_cons, List.count_append] at ih ⊢
        omega

theorem delCont_count {H : LeanHeap} {fuel : Nat} {cnt : Nat → Int} {act : Option (Nat × Nat)}
    {todo R : List Nat} (h : delCont H fuel cnt act todo = some R) (x : Nat) :
    ((act.map (·.1)).toList ++ todo).count x ≤ R.count x := by
  match act, todo, h with
  | none, [], h => simp
  | none, t :: rest, h => simpa using delLoop_count h x
  | some (b, k), todo, h =>
    simp only [delCont, delLoopAt] at h
    cases hb : H b with
    | none => simp [hb] at h
    | some ob =>
      simp only [hb, Option.bind] at h
      obtain ⟨P, hP⟩ := decChildren_todo cnt ((delRefs ob.2).drop k) todo
      generalize decChildren cnt todo ((delRefs ob.2).drop k) = d at h hP
      obtain ⟨k', l⟩ := d
      simp only at hP
      cases l with
      | nil =>
        cases h
        have : todo = [] := (List.append_eq_nil_iff.mp hP.symm).2
        subst this; simp
      | cons o' rest =>
        simp only at h
        obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := delLoop_count hR' x
        rw [hP] at ih
        simp only [Option.map_some, Option.toList_some, List.singleton_append, List.count_cons,
          List.count_append] at ih ⊢
        omega

/-- **The freed and queued objects are distinct** (not trusted), from a loop
whose result is. -/
theorem DelRunInv.nodup {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat} {r : DelRun}
    (hI : DelRunInv H₀ a g Fd r) (hL : DelLoopNodup H₀ a) : (Fd ++ r.nodes).Nodup := by
  obtain ⟨N, F, hN, hF⟩ := hL
  obtain ⟨m, cnt, -, hsim⟩ := hI.sim
  have h1 := delLoop_mono m hN
  rw [hsim N] at h1
  obtain ⟨R, hR, hFR⟩ := Option.map_eq_some_iff.mp h1
  subst hFR
  rw [List.nodup_iff_count] at hF ⊢
  intro x
  have := hF x
  have := delCont_count hR x
  simp only [DelRun.nodes, List.count_append] at *
  omega

/-! ### The run's invariant across its steps -/

/-- The loop's drop of the child at slot `k`. -/
theorem delLoopAt_slot {H : LeanHeap} {fuel : Nat} {cnt : Nat → Int} {b k : Nat} {todo : List Nat}
    {ob : Obj} {w : Nat} (hb : H b = some ob) (hw : (delRefs ob.2)[k]? = some w) :
    delLoopAt H fuel cnt b k todo =
      match decRef (cnt w) with
      | some v => delLoopAt H fuel (fun x => if x = w then v else cnt x) b (k + 1) todo
      | none => delLoopAt H fuel cnt b (k + 1) (w :: todo) := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp hw
  have hd : (delRefs ob.2).drop k = w :: (delRefs ob.2).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk, e]
  simp only [delLoopAt, hb, Option.bind_some, hd, decChildren]
  cases decRef (cnt w) <;> rfl

/-- The loop's step past an object's last slot. -/
theorem delLoopAt_end {H : LeanHeap} {fuel : Nat} {cnt : Nat → Int} {b k : Nat} {todo : List Nat}
    {ob : Obj} (hb : H b = some ob) (hk : k = (delRefs ob.2).length) :
    delLoopAt H fuel cnt b k todo = (delCont H fuel cnt none todo).map (b :: ·) := by
  subst hk
  simp only [delLoopAt, hb, Option.bind_some, List.drop_length, decChildren]
  cases todo with
  | nil => rfl
  | cons t rest => rfl

/-- **A slot's drop keeps the run's invariant**: the child's count moves to
`v` as the loop's `decRef` does, or the child is pushed. -/
theorem DelRunInv.slot {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat} {r : DelRun}
    {b k w : Nat} {ob ow : Obj} {todo' : List Nat}
    (hI : DelRunInv H₀ a g Fd r) (ha : r.active = some (b, k)) (hb : g.V.heap b = some ob)
    (hw : (delRefs ob.2)[k]? = some w) (hwo : g.V.heap w = some ow)
    (hdl : g'.dels[0]? = some ⟨some (b, k + 1), todo', none⟩)
    (hstep : (∃ v, decRef ow.1.rc = some v ∧ g'.V.heap = g.V.heap.setRc w v ∧ todo' = r.todo ∧
        g'.D = g.D) ∨
      (decRef ow.1.rc = none ∧ g'.V.heap = g.V.heap ∧ todo' = w :: r.todo ∧ g'.D = w :: g.D)) :
    DelRunInv H₀ a g' Fd ⟨some (b, k + 1), todo', none⟩ := by
  obtain ⟨ob₀, hb₀, eb'⟩ := hI.body b ob hb
  have eb : ob.2 = ob₀.2 := by rw [eb']
  obtain ⟨ow₀, hw₀, ew⟩ := hI.body w ow hwo
  have hw₀' : (delRefs ob₀.2)[k]? = some w := eb ▸ hw
  -- the heap after, entrywise
  have hsome : ∀ c, (g'.V.heap c).isSome = (g.V.heap c).isSome := by
    intro c
    rcases hstep with ⟨v, -, hH, -, -⟩ | ⟨-, hH, -, -⟩
    · rw [hH, LeanHeap.setRc_apply]; split
      · next e => subst e; simp
      · rfl
    · rw [hH]
  have hne : ∀ c, c ≠ w → g'.V.heap c = g.V.heap c := by
    intro c hc
    rcases hstep with ⟨v, -, hH, -, -⟩ | ⟨-, hH, -, -⟩
    · rw [hH, LeanHeap.setRc_apply, ite_eq_right hc]
    · rw [hH]
  have hbody : ∀ c o', g'.V.heap c = some o' →
      ∃ o₀, H₀ c = some o₀ ∧ o' = ({ o₀.1 with rc := o'.1.rc }, o₀.2) := by
    intro c o' hc
    by_cases e : c = w
    · subst e
      rcases hstep with ⟨v, -, hH, -, -⟩ | ⟨-, hH, -, -⟩
      · rw [hH, LeanHeap.setRc_apply, ite_eq_left rfl, hwo] at hc
        cases hc
        refine ⟨ow₀, hw₀, ?_⟩
        rw [ew]
      · rw [hH] at hc; exact hI.body c o' hc
    · rw [hne c e] at hc; exact hI.body c o' hc
  -- the drops after
  have hdrop : ∀ c, DelRun.dropped H₀ a Fd ⟨some (b, k + 1), todo', none⟩ c =
      r.dropped H₀ a Fd c + if w = c then 1 else 0 := by
    intro c
    simp only [DelRun.dropped, ha, hb₀, Option.map_some, Option.getD_some, count_take_succ hw₀' c]
    omega
  obtain ⟨m, cnt, hcnt, hsim⟩ := hI.sim
  have hcw : cnt w = ow.1.rc := hcnt w ow hwo
  have hnodes : ∀ c, c ∈ (⟨some (b, k + 1), todo', none⟩ : DelRun).nodes →
      c ∈ r.nodes ∨ (c = w ∧ decRef ow.1.rc = none) := by
    intro c hc
    simp only [DelRun.nodes, Option.map_some, Option.toList_some, List.singleton_append,
      List.mem_cons] at hc
    have hrn : r.nodes = b :: r.todo := by simp [DelRun.nodes, ha]
    rw [hrn]
    rcases hstep with ⟨v, -, -, ht, -⟩ | ⟨hd, -, ht, -⟩
    · subst ht; exact .inl (List.mem_cons.mpr hc)
    · subst ht
      rcases hc with rfl | hc
      · exact .inl List.mem_cons_self
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr ⟨rfl, hd⟩
      · exact .inl (List.mem_cons_of_mem _ hc)
  refine ⟨hdl, fun c o' hc => ?_, fun c hc => ?_, fun c => ?_, fun c hc => ?_, ?_, ?_, hI.order,
    ?_, ?_, ?_⟩
  · exact hbody c o' hc
  · have := hI.noNew c hc
    have h2 := hsome c
    rw [this] at h2
    cases h : g'.V.heap c with
    | none => rfl
    | some _ => rw [h] at h2; cases h2
  · rw [hI.freedIff c]
    have := hsome c
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
      cases h : g'.V.heap c with
      | none => rfl
      | some _ => rw [h, h2] at this; cases this
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
      cases h : g.V.heap c with
      | none => rfl
      | some _ => rw [h, h2] at this; cases this
  · have hD : ∀ x ∈ g.D, x ∈ g'.D := by
      rcases hstep with ⟨v, -, -, -, hD⟩ | ⟨-, -, -, hD⟩
      · rw [hD]; exact fun x hx => hx
      · rw [hD]; exact fun x hx => List.mem_cons_of_mem _ hx
    rcases hnodes c hc with hc | ⟨rfl, hd⟩
    · obtain ⟨h1, h2⟩ := hI.queuedLive c hc
      exact ⟨(hsome c).trans h1, hD c h2⟩
    · refine ⟨by rw [hsome]; simp [hwo], ?_⟩
      rcases hstep with ⟨v, hv, -⟩ | ⟨-, -, -, hD⟩
      · rw [hv] at hd; cases hd
      · rw [hD]; exact List.mem_cons_self
  · intro c o₀ hc₀ hc
    rw [hdrop c]
    by_cases e : w = c
    · subst e
      rw [ite_eq_left rfl, decN_add]
      by_cases hold : w ∈ Fd ∨ w ∈ r.nodes
      · rw [hI.exhausted w o₀ hc₀ hold]; rfl
      · rw [hw₀] at hc₀; cases hc₀
        have hnot : w ∉ r.nodes := fun h => hold (.inr h)
        rw [hI.survivor w ow₀ ow hw₀ hwo hnot]
        rcases hc with hc | hc
        · exact absurd (.inl hc) hold
        · rcases hnodes w hc with h | ⟨-, hd⟩
          · exact absurd (.inr h) hold
          · simp [decN, hd]
    · rw [ite_eq_right e, Nat.add_zero, hI.exhausted c o₀ hc₀ ?_]
      rcases hc with hc | hc
      · exact .inl hc
      · rcases hnodes c hc with h | ⟨h, -⟩
        · exact .inr h
        · exact absurd h.symm e
  · intro c o₀ o' hc₀ hc hcn
    rw [hdrop c]
    by_cases e : w = c
    · subst e
      rw [ite_eq_left rfl, decN_add]
      rw [hw₀] at hc₀; cases hc₀
      have hnot : w ∉ r.nodes := by
        intro h
        apply hcn
        rcases hstep with ⟨v, -, -, ht, -⟩ | ⟨-, -, ht, -⟩
        · subst ht; simpa [DelRun.nodes, ha] using h
        · subst ht; simp [DelRun.nodes]
      rw [hI.survivor w ow₀ ow hw₀ hwo hnot]
      rcases hstep with ⟨v, hv, hH, -, -⟩ | ⟨-, -, ht, -⟩
      · rw [hH, LeanHeap.setRc_apply, ite_eq_left rfl, hwo] at hc
        cases hc
        simp [decN, hv]
      · subst ht; exact absurd (by simp [DelRun.nodes]) hcn
    · rw [ite_eq_right e, Nat.add_zero]
      rw [hne c (Ne.symm e)] at hc
      refine hI.survivor c o₀ o' hc₀ hc fun h => hcn ?_
      have hrn : r.nodes = b :: r.todo := by simp [DelRun.nodes, ha]
      rw [hrn] at h
      rcases hstep with ⟨v, -, -, ht, -⟩ | ⟨-, -, ht, -⟩
      · subst ht; simpa [DelRun.nodes] using h
      · subst ht
        simp only [DelRun.nodes, Option.map_some, Option.toList_some, List.singleton_append,
          List.mem_cons] at h ⊢
        rcases h with h | h
        · exact .inl h
        · exact .inr (.inr h)
  · intro b' k' o hab hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, -⟩ := hab
    exact hI.activeOrder b k o ha hb'
  · intro t w' h; cases h
  · rcases hstep with ⟨v, hv, hH, ht, -⟩ | ⟨hd, hH, ht, -⟩
    · subst ht
      refine ⟨m, fun x => if x = w then v else cnt x, fun c o hc => ?_, fun fuel => ?_⟩
      · by_cases e : c = w
        · subst e
          rw [hH, LeanHeap.setRc_apply, ite_eq_left rfl, hwo] at hc
          cases hc; simp
        · show (if c = w then v else cnt c) = _
          rw [ite_eq_right e]; rw [hne c e] at hc; exact hcnt c o hc
      · rw [hsim fuel]
        rw [ha]; simp only [delCont]
        rw [delLoopAt_slot hb₀ hw₀', hcw, hv]
    · subst ht
      refine ⟨m, cnt, fun c o hc => hcnt c o (by rw [← hH]; exact hc), fun fuel => ?_⟩
      rw [hsim fuel]
      rw [ha]; simp only [delCont]
      rw [delLoopAt_slot hb₀ hw₀', hcw, hd]

/-- **The free of the active object keeps the run's invariant**, the object
appended to the freed ones. -/
theorem DelRunInv.free {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat} {r : DelRun}
    {b k : Nat} {ob : Obj}
    (hI : DelRunInv H₀ a g Fd r) (hL : DelLoopNodup H₀ a) (ha : r.active = some (b, k))
    (hb : g.V.heap b = some ob) (hk : k = (delRefs ob.2).length)
    (hdl : g'.dels[0]? = some ⟨none, r.todo, none⟩) (hH : g'.V.heap = g.V.heap.erase b)
    (hD : g'.D = g.D.erase b) :
    DelRunInv H₀ a g' (Fd ++ [b]) ⟨none, r.todo, none⟩ := by
  obtain ⟨ob₀, hb₀, eb'⟩ := hI.body b ob hb
  have eb : ob.2 = ob₀.2 := by rw [eb']
  have hnd := hI.nodup hL
  have hrn : r.nodes = b :: r.todo := by simp [DelRun.nodes, ha]
  rw [hrn, List.nodup_append] at hnd
  obtain ⟨hFd, hbt, hdis⟩ := hnd
  have hbT : b ∉ r.todo := (List.nodup_cons.mp hbt).1
  have hbF : b ∉ Fd := fun h => hdis b h b List.mem_cons_self rfl
  have hne : ∀ c, c ≠ b → g'.V.heap c = g.V.heap c := fun c hc => by
    rw [hH, LeanHeap.erase_apply, ite_eq_right hc]
  have hbn : g'.V.heap b = none := by rw [hH, LeanHeap.erase_apply, ite_eq_left rfl]
  have hdrop : ∀ c, DelRun.dropped H₀ a (Fd ++ [b]) ⟨none, r.todo, none⟩ c = r.dropped H₀ a Fd c := by
    intro c
    simp only [DelRun.dropped, ha, hb₀, Option.map_some, Option.getD_some, edgesFrom_append]
    rw [hk, eb, List.take_length, delRefs_count]
    simp [edgesFrom, hb₀]
  have hsub : ∀ c o', g'.V.heap c = some o' → c ≠ b ∧ g.V.heap c = some o' := by
    intro c o' hc
    by_cases e : c = b
    · subst e; rw [hbn] at hc; cases hc
    · rw [hne c e] at hc; exact ⟨e, hc⟩
  obtain ⟨m, cnt, hcnt, hsim⟩ := hI.sim
  refine ⟨hdl, fun c o' hc => hI.body c o' (hsub c o' hc).2, fun c hc => ?_, fun c => ?_,
    fun c hc => ?_, fun c o₀ hc₀ hc => ?_, fun c o₀ o' hc₀ hc hcn => ?_, fun i hi => ?_,
    fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), ⟨m, cnt, fun c o hc => ?_, fun fuel => ?_⟩⟩
  · by_cases e : c = b
    · subst e; exact hbn
    · rw [hne c e]; exact hI.noNew c hc
  · rw [List.mem_append, List.mem_singleton, hI.freedIff c]
    by_cases e : c = b
    · subst e; simp [hb₀, hbn]
    · rw [hne c e]; simp [e]
  · have hcb : c ≠ b := fun e => hbT (e ▸ hc)
    obtain ⟨h1, h2⟩ := hI.queuedLive c (by rw [hrn]; exact List.mem_cons_of_mem _ hc)
    refine ⟨by rw [hne c hcb]; exact h1, ?_⟩
    rw [hD]; exact (List.mem_erase_of_ne hcb).mpr h2
  · rw [hdrop c]
    apply hI.exhausted c o₀ hc₀
    rw [hrn]
    simp only [DelRun.nodes, Option.map_none, Option.toList_none, List.nil_append,
      List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | rfl) | hc
    · exact .inl hc
    · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ hc)
  · rw [hdrop c]
    obtain ⟨hcb, hc'⟩ := hsub c o' hc
    refine hI.survivor c o₀ o' hc₀ hc' fun h => ?_
    rw [hrn] at h
    rcases List.mem_cons.mp h with h | h
    · exact hcb h
    · exact hcn (by simpa [DelRun.nodes] using h)
  · rw [List.length_append, List.length_singleton] at hi
    by_cases e : i < Fd.length
    · obtain ⟨o, ho, hd⟩ := hI.order i e
      refine ⟨o, ?_, ?_⟩
      · rw [List.getElem_append_left e]; exact ho
      · rw [List.getElem_append_left e, List.take_append_of_le_length (Nat.le_of_lt e)]; exact hd
    · have hi' : i = Fd.length := by omega
      subst hi'
      refine ⟨ob₀, ?_, ?_⟩
      · rw [List.getElem_append_right (Nat.le_refl _)]; simpa using hb₀
      · rw [List.getElem_append_right (Nat.le_refl _), List.take_left']
        · simpa using hI.activeOrder b k ob₀ ha hb₀
        · rfl
  · exact hcnt c o (hsub c o hc).2
  · rw [hsim fuel, ha]
    simp only [delCont]
    rw [delLoopAt_end hb₀ (by rw [hk, eb]), Option.map_map]
    congr 1
    funext x
    simp

/-- **A pop keeps the run's invariant**: the popped object becomes the
active one, at slot `0`, one more unit of the loop's fuel spent. -/
theorem DelRunInv.pop {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat} {r : DelRun}
    {t : Nat} {rest : List Nat}
    (hI : DelRunInv H₀ a g Fd r) (ha : r.active = none) (ht : r.todo = t :: rest)
    (hdl : g'.dels[0]? = some ⟨some (t, 0), rest, none⟩) (hV : g'.V = g.V) (hD : g'.D = g.D) :
    DelRunInv H₀ a g' Fd ⟨some (t, 0), rest, none⟩ := by
  have hrn : r.nodes = t :: rest := by simp [DelRun.nodes, ha, ht]
  have hn' : (⟨some (t, 0), rest, none⟩ : DelRun).nodes = t :: rest := by simp [DelRun.nodes]
  have hdrop : ∀ c, DelRun.dropped H₀ a Fd ⟨some (t, 0), rest, none⟩ c = r.dropped H₀ a Fd c := by
    intro c
    simp only [DelRun.dropped, ha]
    cases H₀ t <;> simp
  obtain ⟨m, cnt, hcnt, hsim⟩ := hI.sim
  refine ⟨hdl, fun c o hc => hI.body c o (by rw [← hV]; exact hc),
    fun c hc => by rw [hV]; exact hI.noNew c hc, fun c => by rw [hV]; exact hI.freedIff c,
    fun c hc => ?_, fun c o₀ hc₀ hc => ?_, fun c o₀ o hc₀ hc hcn => ?_, hI.order,
    fun b k o hab hb => ?_, fun _ _ h => (by cases h), ⟨m + 1, cnt, fun c o hc => ?_, fun fuel => ?_⟩⟩
  · rw [hn'] at hc
    rw [hV, hD]; exact hI.queuedLive c (by rw [hrn]; exact hc)
  · rw [hdrop c]; rw [hn'] at hc; exact hI.exhausted c o₀ hc₀ (by rw [hrn]; exact hc)
  · rw [hdrop c]; rw [hn'] at hcn; rw [hV] at hc
    exact hI.survivor c o₀ o hc₀ hc (by rw [hrn]; exact hcn)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, -⟩ := hab
    have := hI.exhausted t o hb (.inr (by rw [hrn]; exact List.mem_cons_self))
    simpa [DelRun.dropped, ha] using this
  · exact hcnt c o (by rw [← hV]; exact hc)
  · rw [← Nat.add_assoc, Nat.add_right_comm, hsim (fuel + 1), ha, ht]
    simp only [delCont]
    rw [delLoop_succ]

/-- **A child test keeps the run's invariant**: the release it opens is at
the cursor's child, whose count passed. -/
theorem DelRunInv.check {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat} {r : DelRun}
    {b k w t : Nat} {ob ow : Obj}
    (hI : DelRunInv H₀ a g Fd r) (ha : r.active = some (b, k)) (hb : g.V.heap b = some ob)
    (hw : (delRefs ob.2)[k]? = some w) (hwo : g.V.heap w = some ow)
    (hlo : Layout.rcStickyDrop < ow.1.rc) (hhi : ow.1.rc < 0)
    (hdl : g'.dels[0]? = some ⟨r.active, r.todo, some (t, w)⟩) (hV : g'.V = g.V) (hD : g'.D = g.D) :
    DelRunInv H₀ a g' Fd ⟨r.active, r.todo, some (t, w)⟩ := by
  obtain ⟨m, cnt, hcnt, hsim⟩ := hI.sim
  refine ⟨hdl, fun c o hc => hI.body c o (by rw [← hV]; exact hc),
    fun c hc => by rw [hV]; exact hI.noNew c hc, fun c => by rw [hV]; exact hI.freedIff c,
    fun c hc => by rw [hV, hD]; exact hI.queuedLive c hc, hI.exhausted,
    fun c o₀ o hc₀ hc hcn => hI.survivor c o₀ o hc₀ (by rw [← hV]; exact hc) hcn, hI.order,
    hI.activeOrder, fun t' w' h => ?_, ⟨m, cnt, fun c o hc => hcnt c o (by rw [← hV]; exact hc), hsim⟩⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨b, k, ob, ow, ha, by rw [hV]; exact hb, hw, by rw [hV]; exact hwo, hlo, hhi⟩

/-- **An open record of the call's run is at an unfinished slot** (not
trusted), under the run's invariant (`DelRunInv`, at the call's run `0`;
`OwnDelStart.runInv` establishes it, and `OwnDelLoop.runInv` carries it
along the call's own-only run given `DelLoopNodup`, which the atomic
landing's `Deletion` gives, `Deletion.loopNodup`): its object active at a
slot `k` before the end, the child at that slot allocated, its count in
`(LEAN_RC_STUCK_ST, 0)`. The band is `relOpen`'s widened to the one
`scanAbort` tests (a frozen child's count is below `relOpen`'s band;
`DelStep`'s docstring argues other threads' steps keep the wider one). So
at the call's run the merged `scanAbort` (which
needs the child freed or its count outside that band), and the merged
`free` (`k` the end) and `pop` (nothing active) with the record open, have
no instance on such a run. At the end of a `SeqRD` run, other threads'
steps included, the record's invariant `RecordOKAt` (`SeqRD.recordJ`,
`LeanObjectModel/DelRecord.lean`, given `RecordJ` at the run's first
cut, nothing at a release phase, and the global invariant and the
deletions' shape at each cut an `OwnDelStart` can leave) gives the same
facts and excludes the three as well (`RecordOKAt.noAbort`, `RecordOKAt.noFreeOpen`,
`RecordOKAt.noPopOpen`), its band resting on the check's read being
current (RELAXRF-DROP). -/
theorem DelRunInv.recordOpen {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} (hI : DelRunInv H₀ a g Fd r) {t w : Nat} (h : r.rel = some (t, w)) :
    ∃ b k ob ow, r.active = some (b, k) ∧ g.V.heap b = some ob ∧ k < (delRefs ob.2).length ∧
      (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧ Layout.rcStuckSt < ow.1.rc ∧
      ow.1.rc < 0 := by
  obtain ⟨b, k, ob, ow, ha, hb, hw, hwo, hlo, hhi⟩ := hI.relOpen t w h
  have : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
  exact ⟨b, k, ob, ow, ha, hb, (List.getElem?_eq_some_iff.mp hw).1, hw, hwo, by omega, hhi⟩

/-- The count a test read through `DelChildObs` is the current one. -/
theorem DelChildObs.eq {s : GState} {r : DelReader} {rc : Int} {ow : Obj}
    (h : DelChildObs s r rc) (hw : s.V.heap r.w = some ow) : ow.1.rc = rc := by
  obtain ⟨ow', hw', e⟩ := h
  rw [hw] at hw'; cases hw'; exact e

/-- **A loop step keeps the run's invariant** (not trusted), at cursor `0`:
the run after it, and its freed objects, the free's object appended. -/
theorem OwnDelLoop.runInv {tid a : Nat} {act : DelAct} {H₀ : LeanHeap} {Fd : List Nat}
    {r : DelRun} {s s₁ : RunState}
    (h : OwnDelLoop A tid 0 act s s₁) (hI : DelRunInv H₀ a s.g Fd r) (hL : DelLoopNodup H₀ a) :
    ∃ Fd₁ r₁, DelRunInv H₀ a s₁.g Fd₁ r₁ ∧
      (Fd₁ = Fd ∨ ∃ b k, act = .free 0 tid b ∧ r.active = some (b, k) ∧ Fd₁ = Fd ++ [b]) := by
  obtain ⟨hat, hby, hloop, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hlen : 0 < s.g.dels.length := (List.getElem?_eq_some_iff.mp hI.run).1
  have hset : ∀ x : DelRun, s₁.g.dels = s.g.dels.set 0 x → s₁.g.dels[0]? = some x := by
    intro x e; rw [e, List.getElem?_set_self hlen]
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ hgt hup _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    have hdec : decRef ow.1.rc = some (ow.1.rc - 1) := by unfold decRef; simp [hgt]
    exact ⟨Fd, _, hI.slot ha ho hw hwo (hset _ hdl) (.inl ⟨_, hdec, by rw [hV], rfl, hD⟩), .inl rfl⟩
  | @finalST _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    have hdec : decRef ow.1.rc = none := by rw [h1]; decide
    exact ⟨Fd, _, hI.slot ha ho hw hwo (hset _ hdl) (.inr ⟨hdec, by rw [hV], rfl, hD⟩), .inl rfl⟩
  | @skip _ _ i tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ _ hobs hrc hband hV _ _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    have er := hobs.eq hwo
    subst er
    exact ⟨Fd, _, hI.slot ha ho hw hwo (hset _ hdl)
      (.inl ⟨_, decRef_skip hrc hband, by rw [hV, LeanHeap.setRc_self hwo], rfl, hD⟩), .inl rfl⟩
  | @check _ _ i tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ _ hobs hlo hhi _ _ hV _ _ _ hD hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    have er := hobs.eq hwo
    subst er
    exact ⟨Fd, _, hI.check ha ho hw hwo hlo hhi (hset _ hdl) hV hD, .inl rfl⟩
  | @commit _ _ i tid' b k w r' o ow hr ha hrel ho hw hwo hlo hhi _ _ hup _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    obtain ⟨b', k', ob', ow', ha', hb', hw', hwo', hlo', -⟩ := hI.relOpen _ _ hrel
    rw [hwo] at hwo'; cases hwo'
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    have hdec : decRef ow.1.rc = some (ow.1.rc + 1) := by
      unfold decRef decRefCold
      have h1 : ¬ 1 < ow.1.rc := by omega
      have h2 : ow.1.rc ≠ 0 := by omega
      have h3 : ow.1.rc ≠ 1 := by omega
      have h4 : ¬ (0 ≤ ow.1.rc ∨ ow.1.rc ≤ Layout.rcStickyDrop) := by omega
      have h5 : ow.1.rc ≠ -1 := by omega
      simp [h1, h2, h3, h4, h5]
    exact ⟨Fd, _, hI.slot ha ho hw hwo (hset _ hdl) (.inl ⟨_, hdec, by rw [hV], rfl, hD⟩), .inl rfl⟩
  | @finalMT _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    have hdec : decRef ow.1.rc = none := by rw [h1]; decide
    exact ⟨Fd, _, hI.slot ha ho hw hwo (hset _ hdl) (.inr ⟨hdec, by rw [hV], rfl, hD⟩), .inl rfl⟩
  | @free _ _ i tid' b k r' o hr ha _ ho hk _ _ _ hfree _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
    refine ⟨Fd ++ [b], _, hI.free hL ha ho hk (hset _ hdl) (by rw [hV]; rfl) hD, .inr ⟨b, k, ?_, ha, rfl⟩⟩
    simp only [DelAct.tid] at hby; rw [hby]
  | @pop _ _ i tid' t r' rest hr ha _ ht _ hV _ _ _ hD hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hI.run.symm.trans hr); subst e
    exact ⟨Fd, _, hI.pop ha ht (hset _ hdl) hV hD, .inl rfl⟩

/-- **The start establishes the run's invariant** (not trusted): the root
active at slot `0`, nothing freed, on the heap the start saw. -/
theorem OwnDelStart.runInv {tid a : Nat} {c p : Nat → Nat} {s s₀ : RunState}
    (h : OwnDelStart A tid a c p s s₀) :
    DelRunInv s.g.V.heap a s₀.g [] ⟨some (a, 0), [], none⟩ := by
  have key : ∃ o : Obj, s.g.V.heap a = some o ∧ o.1.rc = -1 ∧ s₀.g.V = s.g.V ∧
      s₀.g.D = a :: s.g.D ∧ s₀.g.dels = ⟨some (a, 0), [], none⟩ :: s.g.dels := by
    obtain ⟨_, ho, hrc, _, hstep, _, _, _, _, _, _, _⟩ := h
    generalize single a = c₀ at hstep
    cases hstep with
    | start _ _ _ _ _ _ _ _ _ hV _ _ _ _ _ hD hdl _ => exact ⟨_, ho, hrc, hV, hD, hdl⟩
  obtain ⟨o, ho, hrc, hV, hD, hdl⟩ := key
  have hH : s₀.g.V.heap = s.g.V.heap := by rw [hV]
  have hdrop : ∀ c, DelRun.dropped s.g.V.heap a [] ⟨some (a, 0), [], none⟩ c = if c = a then 1 else 0 := by
    intro c; simp [DelRun.dropped, edgesFrom_nil, ho]
  have hdec : decN o.1.rc 1 = none := by rw [hrc]; decide
  refine ⟨by rw [hdl]; rfl, fun c o hc => ⟨o, by rw [← hH]; exact hc, rfl⟩,
    fun c hc => by rw [hH]; exact hc, fun c => ?_, fun c hc => ?_, fun c o₀ hc₀ hc => ?_,
    fun c o₀ o' hc₀ hc hcn => ?_, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun b k o₁ hab hb => ?_, fun _ _ h => (by cases h), ⟨1, delCnt₀ s.g.V.heap, fun c o hc => ?_,
      fun fuel => ?_⟩⟩
  · rw [hH]; simp only [List.not_mem_nil, false_iff, not_and]
    intro h1 h2; rw [h2] at h1; cases h1
  · simp only [DelRun.nodes, Option.map_some, Option.toList_some, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨by rw [hH, ho]; rfl, by rw [hD]; exact List.mem_cons_self⟩
  · simp only [DelRun.nodes, Option.map_some, Option.toList_some, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false, false_or] at hc
    subst hc
    rw [ho] at hc₀; cases hc₀
    rw [hdrop, ite_eq_left rfl]; exact hdec
  · have hca : c ≠ a := fun e => hcn (by simp [DelRun.nodes, e])
    rw [hdrop, ite_eq_right hca]
    rw [hH, hc₀] at hc; cases hc; rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, -⟩ := hab
    rw [ho] at hb; cases hb
    simpa [edgesFrom_nil] using hdec
  · rw [hH] at hc; simp [delCnt₀, hc]
  · rw [delLoop_succ]; simp [delCont]

/-- **The run's invariant along an own-only loop** (not trusted). -/
theorem OwnDelLoopRun.runInv {tid a : Nat} {H₀ : LeanHeap} {s sE : RunState}
    {tr : List (DelAct × RunState)} (h : OwnDelLoopRun A tid s tr sE) (hL : DelLoopNodup H₀ a)
    {Fd : List Nat} {r : DelRun} (hI : DelRunInv H₀ a s.g Fd r) :
    (∀ x ∈ tr, ∃ Fd' r', DelRunInv H₀ a x.2.g Fd' r') ∧ ∃ Fd' r', DelRunInv H₀ a sE.g Fd' r' := by
  induction h generalizing Fd r with
  | nil => exact ⟨fun x hx => (by cases hx), Fd, r, hI⟩
  | cons hl _ ih =>
    obtain ⟨Fd₁, r₁, hI₁, -⟩ := hl.runInv hI hL
    obtain ⟨h1, h2⟩ := ih hI₁
    refine ⟨fun x hx => ?_, h2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Fd, r, hI⟩
    · exact h1 x hx

/-- **An own-only run of the call's deletion is the atomic landing's
deletion** (not trusted): given the deletion `F` that `lean_dec_ref_cold`'s
contract names on the heap the start saw (`Deletion`, as `OwnRel.final`'s
`DecRefCold` gives), the run frees exactly `F`, in its order, and leaves
the heap `Deletion` states; every object kept keeps its header but its
count and its body; and the run's invariant holds at every loop step. -/
theorem OwnDelRunOnly.deletion {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    {F : List Nat} {H' : LeanHeap}
    (h : OwnDelRunOnly A tid a s tr sB) (hD : Deletion s.g.V.heap a F H') :
    Deletion s.g.V.heap a F sB.g.V.heap ∧
      (∀ x, x ∈ F ↔ ((s.g.V.heap x).isSome ∧ sB.g.V.heap x = none)) ∧
      (∀ x o, sB.g.V.heap x = some o → ∃ o₀, s.g.V.heap x = some o₀ ∧
        o = ({ o₀.1 with rc := o.1.rc }, o₀.2)) ∧
      (∀ x ∈ tr, x.1 ≠ .start tid a → ∃ Fd r, DelRunInv s.g.V.heap a x.2.g Fd r) := by
  cases h with
  | @run s₀ sE _ _ _ tr' hs hl hf => ?_
  have hL := hD.loopNodup
  have hI₀ := hs.runInv
  obtain ⟨htr, Fd, r, hIE⟩ := hl.runInv hL hI₀
  obtain ⟨hfin, -⟩ := hf
  have key : sE.g.dels[0]? = some ⟨none, [], none⟩ ∧ sB.g.V = sE.g.V := by
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at hfin
    cases hfin with
    | finish h0 hV => exact ⟨h0, hV⟩
  obtain ⟨h0, hV⟩ := key
  have hr := hIE.run.symm.trans h0
  cases hr
  have hH := congrArg AllocView.heap hV
  obtain ⟨m, cnt, -, hsim⟩ := hIE.sim
  obtain ⟨N, hN⟩ := hD.lifo
  have hFd : F = Fd := by
    have h1 : delLoop s.g.V.heap (N + m) (delCnt₀ s.g.V.heap) a [] = some F := delLoop_mono m hN
    rw [hsim N] at h1
    simpa [delCont] using h1.symm
  subst hFd
  have hfreed : ∀ x, x ∈ F ↔ ((s.g.V.heap x).isSome ∧ sB.g.V.heap x = none) := by
    intro x; rw [hH]; exact hIE.freedIff x
  have hbody : ∀ x o, sB.g.V.heap x = some o → ∃ o₀, s.g.V.heap x = some o₀ ∧
      o = ({ o₀.1 with rc := o.1.rc }, o₀.2) := fun x o hx => hIE.body x o (by rw [← hH]; exact hx)
  have haF : a ∈ F := hD.root_mem
  refine ⟨⟨hD.nodup, hD.head, hD.lifo, hD.order, fun c hc => ((hfreed c).mp hc).2,
    fun c o hc hcF => ?_, fun c hc => by rw [hH]; exact hIE.noNew c hc⟩, hfreed, hbody, ?_⟩
  · cases hcB : sB.g.V.heap c with
    | none => exact absurd ((hfreed c).mpr ⟨by simp [hc], hcB⟩) hcF
    | some o' =>
      obtain ⟨o₀, ho₀, e⟩ := hbody c o' hcB
      rw [hc] at ho₀; cases ho₀
      have hca : c ≠ a := fun e => hcF (e ▸ haF)
      have := hIE.survivor c o o' hc (by rw [← hH]; exact hcB) (by simp [DelRun.nodes])
      simp only [DelRun.dropped, hca, ite_false, Nat.add_zero] at this
      exact ⟨o'.1.rc, this, by rw [e]⟩
  · intro x hx hne
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact absurd rfl hne
    · exact htr x hx
    · exact ⟨_, _, hIE⟩
    · cases hx

/-! ### Open records on own-only runs -/

/-- **No merged `scanAbort`, `free` or `pop` with an open record, under
the run's invariant** (not trusted): the negations of their premises at
the call's run, from `DelRunInv.recordOpen`. -/
theorem DelRunInv.noAbortFreePop {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} (hI : DelRunInv H₀ a g Fd r) {t w : Nat} (h : r.rel = some (t, w)) :
    (∃ ow, g.V.heap w = some ow ∧ Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) ∧
      (∀ b k o, r.active = some (b, k) → g.V.heap b = some o → k ≠ (delRefs o.2).length) ∧
      r.active ≠ none := by
  obtain ⟨b, k, ob, ow, ha, hb, hk, -, hwo, hlo, hhi⟩ := hI.recordOpen h
  refine ⟨⟨ow, hwo, hlo, hhi⟩, fun b' k' o ha' hb' => ?_, by rw [ha]; nofun⟩
  rw [ha] at ha'; cases ha'
  rw [hb] at hb'; cases hb'
  omega

/-- **On an own-only run an open record of the call's is at an unfinished
slot, and no merged `scanAbort`, `free` or `pop` applies with it** (not
trusted): at every state of the run but the last (each trace entry's
pre-state after the start's), given the atomic landing's deletion
(`Deletion`, which `OwnRel.final`'s `DecRefCold` gives), the record at the
call's run `0` is `DelRunInv.recordOpen`'s and `DelRunInv.noAbortFreePop`'s. -/
theorem OwnDelRunOnly.recordOpen {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    {F : List Nat} {H' : LeanHeap} (h : OwnDelRunOnly A tid a s tr sB)
    (hD : Deletion s.g.V.heap a F H') {x : DelAct × RunState} (hx : x ∈ tr)
    (hne : x.1 ≠ .start tid a) {r : DelRun} (hr : x.2.g.dels[0]? = some r) {t w : Nat}
    (hrel : r.rel = some (t, w)) :
    (∃ b k ob ow, r.active = some (b, k) ∧ x.2.g.V.heap b = some ob ∧
      k < (delRefs ob.2).length ∧ (delRefs ob.2)[k]? = some w ∧ x.2.g.V.heap w = some ow ∧
      Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) ∧
    (∃ ow, x.2.g.V.heap w = some ow ∧ Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) ∧
      (∀ b k o, r.active = some (b, k) → x.2.g.V.heap b = some o → k ≠ (delRefs o.2).length) ∧
      r.active ≠ none := by
  obtain ⟨Fd, r', hI⟩ := (h.deletion hD).2.2.2 x hx hne
  obtain rfl : r' = r := Option.some.inj (hI.run.symm.trans hr)
  exact ⟨hI.recordOpen hrel, hI.noAbortFreePop hrel⟩

/-! ### The order the run frees in (not trusted) -/

/-- The object a label frees, if it is a `free` (not trusted). -/
def DelAct.freed? : DelAct → Option Nat
  | .free _ _ b => some b
  | _ => none

/-- A `free` step takes a live object out of the heap. -/
theorem OwnDelLoop.free_heap {tid i t b : Nat} {s s₁ : RunState}
    (h : OwnDelLoop A tid 0 (.free i t b) s s₁) :
    (s.g.V.heap b).isSome ∧ s₁.g.V.heap b = none := by
  obtain ⟨-, -, -, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  cases hstep with
  | @free _ _ _ _ _ _ _ o _ _ _ ho _ _ _ _ hfree =>
    obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
    refine ⟨by simp [ho], ?_⟩
    rw [hV]; show LeanHeap.erase _ b b = none
    simp [LeanHeap.erase_apply]

/-- One loop step adds to the freed objects exactly what its label frees. -/
theorem OwnDelLoop.runInv_freed {tid a : Nat} {act : DelAct} {H₀ : LeanHeap} {Fd : List Nat}
    {r : DelRun} {s s₁ : RunState}
    (h : OwnDelLoop A tid 0 act s s₁) (hI : DelRunInv H₀ a s.g Fd r) (hL : DelLoopNodup H₀ a) :
    ∃ r₁, DelRunInv H₀ a s₁.g (Fd ++ act.freed?.toList) r₁ := by
  obtain ⟨Fd₁, r₁, hI₁, hFd⟩ := h.runInv hI hL
  rcases hFd with e | ⟨b, k, rfl, -, e⟩
  · rw [e] at hI₁
    cases act with
    | free i t b =>
      exfalso
      obtain ⟨hb, hb₁⟩ := h.free_heap
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨o₀, h0, -⟩ := hI.body b o ho
      have hbF : b ∈ Fd := (hI₁.freedIff b).mpr ⟨by simp [h0], hb₁⟩
      rw [((hI.freedIff b).mp hbF).2] at ho; cases ho
    | _ => exact ⟨r₁, by simpa [DelAct.freed?] using hI₁⟩
  · rw [e] at hI₁; exact ⟨r₁, by simpa [DelAct.freed?] using hI₁⟩

/-- Along an own-only loop, the freed objects grow by the loop's `free`
labels, in order. -/
theorem OwnDelLoopRun.runInv_freed {tid a : Nat} {H₀ : LeanHeap} {s sE : RunState}
    {tr : List (DelAct × RunState)} (h : OwnDelLoopRun A tid s tr sE) (hL : DelLoopNodup H₀ a)
    {Fd : List Nat} {r : DelRun} (hI : DelRunInv H₀ a s.g Fd r) :
    ∃ r', DelRunInv H₀ a sE.g (Fd ++ tr.filterMap (·.1.freed?)) r' := by
  induction h generalizing Fd r with
  | nil => exact ⟨r, by simpa using hI⟩
  | @cons _ _ _ act _ hl _ ih =>
    obtain ⟨r₁, hI₁⟩ := hl.runInv_freed hI hL
    obtain ⟨r', hI'⟩ := ih hI₁
    refine ⟨r', ?_⟩
    cases e : act.freed? with
    | none => simpa [e] using hI'
    | some b => simpa [e] using hI'

/-- **An own-only run frees the deletion in its `free` labels' order** (not
trusted): the objects its `free` labels name, in trace order, are the
deletion `F` the atomic landing's contract names. -/
theorem OwnDelRunOnly.freeOrder {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    {F : List Nat} {H' : LeanHeap}
    (h : OwnDelRunOnly A tid a s tr sB) (hD : Deletion s.g.V.heap a F H') :
    tr.filterMap (·.1.freed?) = F := by
  cases h with
  | @run s₀ sE _ _ _ tr' hs hl hf => ?_
  obtain ⟨r, hIE⟩ := hl.runInv_freed hD.loopNodup hs.runInv
  obtain ⟨hfin, -⟩ := hf
  have h0 : sE.g.dels[0]? = some ⟨none, [], none⟩ := by
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at hfin
    cases hfin with
    | finish h0 => exact h0
  have hr := hIE.run.symm.trans h0
  cases hr
  obtain ⟨m, cnt, -, hsim⟩ := hIE.sim
  obtain ⟨N, hN⟩ := hD.lifo
  have h1 : delLoop s.g.V.heap (N + m) (delCnt₀ s.g.V.heap) a [] = some F := delLoop_mono m hN
  rw [hsim N] at h1
  have h2 : F = tr'.filterMap (·.1.freed?) := by simpa [delCont] using h1.symm
  simp [DelAct.freed?, h2]

/-! ## The split run and the atomic landing (not trusted) -/

/-- A deletion leaves one heap. -/
theorem Deletion.heap_unique {H H₁ H₂ : LeanHeap} {a : Nat} {F : List Nat}
    (h₁ : Deletion H a F H₁) (h₂ : Deletion H a F H₂) : H₁ = H₂ := by
  funext c
  cases hc : H c with
  | none => rw [h₁.absent c hc, h₂.absent c hc]
  | some o =>
    by_cases hcF : c ∈ F
    · rw [h₁.freed c hcF, h₂.freed c hcF]
    · obtain ⟨r₁, e₁, k₁⟩ := h₁.survivors c o hc hcF
      obtain ⟨r₂, e₂, k₂⟩ := h₂.survivors c o hc hcF
      rw [e₁] at e₂; cases e₂
      rw [k₁, k₂]

/-- Unmarking at a list none of the marked objects is on changes nothing. -/
theorem Marking.map_unmark_of {D : List Nat} {M : List Marking}
    (h : ∀ m ∈ M, ∀ x ∈ m.done, x ∉ D) : M.map (Marking.unmark D) = M := by
  conv => rhs; rw [← List.map_id M]
  refine List.map_congr_left fun m hm => ?_
  simp only [Marking.unmark, id]
  rw [List.filter_eq_self.mpr fun x hx => by simpa using h m hm x hx]

/-- The objects a run holds are among those the loop from its root frees. -/
theorem DelRunInv.nodes_sub {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat} {r : DelRun}
    {N : Nat} {F : List Nat} (hI : DelRunInv H₀ a g Fd r)
    (hN : delLoop H₀ N (delCnt₀ H₀) a [] = some F) : ∀ c ∈ r.nodes, c ∈ F := by
  intro c hc
  obtain ⟨m, cnt, -, hsim⟩ := hI.sim
  have h1 := delLoop_mono m hN
  rw [hsim N] at h1
  obtain ⟨R, hR, hFR⟩ := Option.map_eq_some_iff.mp h1
  subst hFR
  have hle := delCont_count hR c
  have hpos : 0 < r.nodes.count c := List.count_pos_iff.mpr hc
  simp only [DelRun.nodes] at hpos
  exact List.mem_append_right _ (List.count_pos_iff.mp (by omega))

/-- **What a loop step changes besides the counts** (not trusted): `held`
and the pending blocks kept, the run at `0` replaced; either the heap's
domain and the blocks kept, with at most one object entering `D` and the
run's objects, or the active object freed, out of `D` and the run. -/
theorem OwnDelLoop.frameStep {tid : Nat} {act : DelAct} {r : DelRun} {s s₁ : RunState}
    (h : OwnDelLoop A tid 0 act s s₁) (hr : s.g.dels[0]? = some r) :
    s₁.g.held = s.g.held ∧ s₁.g.V.pending = s.g.V.pending ∧
      ∃ x, s₁.g.dels = s.g.dels.set 0 x ∧
        ((s₁.g.V.blocks = s.g.V.blocks ∧
            (∀ q, (s₁.g.V.heap q).isSome = (s.g.V.heap q).isSome) ∧
            ∃ P, s₁.g.D = P ++ s.g.D ∧ (P ++ r.nodes).Perm x.nodes) ∨
          ∃ b, b ∈ r.nodes ∧ (s.g.V.heap b).isSome ∧ s₁.g.V.heap = s.g.V.heap.erase b ∧
            s₁.g.V.blocks = s.g.V.blocks.filter (fun q => q.1 ≠ b) ∧
            s₁.g.D = s.g.D.erase b ∧ (r.nodes.erase b).Perm x.nodes) := by
  obtain ⟨hat, -, hloop, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hsame : ∀ {V V' : AllocView}, V' = V → V'.pending = V.pending ∧ V'.blocks = V.blocks ∧
      ∀ q, (V'.heap q).isSome = (V.heap q).isSome := by
    intro V V' e; subst e; exact ⟨rfl, rfl, fun _ => rfl⟩
  have hupd : ∀ {f : Int → Int} {w : Nat} {rd rd' : ByteReader} {V V' : AllocView},
      RcUpdate f w V rd V' rd' → V'.pending = V.pending ∧ V'.blocks = V.blocks ∧
        ∀ q, (V'.heap q).isSome = (V.heap q).isSome := by
    intro f w rd rd' V V' hu
    obtain ⟨o, ho, e, -⟩ := hu
    subst e
    refine ⟨rfl, rfl, fun q => ?_⟩
    show (V.heap.setRc w _ q).isSome = _
    rw [LeanHeap.setRc_apply]
    split
    · next e => subst e; simp [ho]
    · rfl
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i _ b k w r' o ow hr' ha _ ho hw _ hwo _ _ hup hheld hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hupd hup
    exact ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [], by rw [hD]; rfl,
      List.Perm.of_eq (by simp [DelRun.nodes, ha])⟩⟩
  | @finalST _ _ i _ b k w r' o ow hr' ha _ ho hw _ hwo _ _ _ _ _ _ _ _ hV _ _ hheld hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hsame hV
    refine ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [w], by rw [hD]; rfl, ?_⟩⟩
    simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.cons_append]
    exact List.Perm.swap _ _ _
  | @skip _ _ i _ b k w r' o ow rc hr' ha _ ho hw _ hwo _ _ _ _ _ hV _ hheld hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hsame hV
    exact ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [], by rw [hD]; rfl,
      List.Perm.of_eq (by simp [DelRun.nodes, ha])⟩⟩
  | @check _ _ i _ b k w r' o ow rc hr' ha _ ho hw _ hwo _ _ _ _ _ _ _ hV _ hheld _ hD hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hsame hV
    exact ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [], by rw [hD]; rfl, List.Perm.refl _⟩⟩
  | @commit _ _ i _ b k w r' o ow hr' ha _ ho hw hwo _ _ _ _ hup hheld hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hupd hup
    exact ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [], by rw [hD]; rfl,
      List.Perm.of_eq (by simp [DelRun.nodes, ha])⟩⟩
  | @finalMT _ _ i _ b k w r' o ow hr' ha _ ho hw _ hwo _ _ _ _ _ _ _ _ hV _ _ hheld hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hsame hV
    refine ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [w], by rw [hD]; rfl, ?_⟩⟩
    simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.cons_append]
    exact List.Perm.swap _ _ _
  | @free _ _ i _ b k r' o hr' ha _ ho _ _ _ _ hfree hheld hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
    refine ⟨hheld, by rw [hV]; rfl, _, hdl, .inr ⟨b, by simp [DelRun.nodes, ha], by simp [ho],
      by rw [hV]; rfl, by rw [hV]; rfl, hD, List.Perm.of_eq (by simp [DelRun.nodes, ha])⟩⟩
  | @pop _ _ i _ t r' rest hr' ha _ ht _ hV _ hheld _ hD hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨h1, h2, h3⟩ := hsame hV
    exact ⟨hheld, h1, _, hdl, .inl ⟨h2, h3, [], by rw [hD]; rfl,
      List.Perm.of_eq (by simp [DelRun.nodes, ha, ht])⟩⟩

/-- **The frame along an own-only loop** (not trusted), from a base state
`b` whose marked objects are neither on its deletion list nor among those
the loop from the root frees (`F`): the run stays at `0` over `b`'s
deletion list, `D` is `b`'s with the run's objects in front, the view is
`b`'s with the freed objects' blocks dropped, the markings are `b`'s, and
`held`, the operations in flight, the raw and reserved blocks, the call's
references and tokens are kept. -/
theorem OwnDelLoopRun.frame {tid a N : Nat} {H₀ : LeanHeap} {F : List Nat} {b s sE : RunState}
    {tr : List (DelAct × RunState)} (h : OwnDelLoopRun A tid s tr sE)
    (hN : delLoop H₀ N (delCnt₀ H₀) a [] = some F) (hL : DelLoopNodup H₀ a)
    (hm : ∀ m ∈ b.g.marks, ∀ x ∈ m.done, x ∉ b.g.D ∧ x ∉ F) :
    ∀ {Fd : List Nat} {r : DelRun} {X : List Nat}, DelRunInv H₀ a s.g Fd r →
      s.g.dels = r :: b.g.dels → s.g.D = X ++ b.g.D → X.Perm r.nodes →
      s.g.V.pending = b.g.V.pending → s.g.V.blocks = b.g.V.blocks.filter (fun q => q.1 ∉ Fd) →
      s.g.marks = b.g.marks →
      ∃ Fd' r' X', DelRunInv H₀ a sE.g Fd' r' ∧ sE.g.dels = r' :: b.g.dels ∧
        sE.g.D = X' ++ b.g.D ∧ X'.Perm r'.nodes ∧ sE.g.V.pending = b.g.V.pending ∧
        sE.g.V.blocks = b.g.V.blocks.filter (fun q => q.1 ∉ Fd') ∧ sE.g.marks = b.g.marks ∧
        sE.g.held = s.g.held ∧ sE.g.pend = s.g.pend ∧ sE.g.raw = s.g.raw ∧
        sE.g.resv = s.g.resv ∧ sE.mine = s.mine ∧ sE.mineTok = s.mineTok ∧
        sE.hfTok = s.hfTok ∧ sE.callWin = s.callWin := by
  induction h with
  | nil =>
    intro Fd r X hI hdl hD hX hpe hbl hmk
    exact ⟨Fd, r, X, hI, hdl, hD, hX, hpe, hbl, hmk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @cons s s₁ sE act tr hl _ ih =>
    intro Fd r X hI hdl hD hX hpe hbl hmk
    obtain ⟨Fd₁, r₁, hI₁, -⟩ := hl.runInv hI hL
    have hfr : DelOwnFrame s s₁ := by obtain ⟨-, -, -, -, f⟩ := hl; exact f
    obtain ⟨hheld, hpe₁, x, hdl₁, hsh⟩ := hl.frameStep hI.run
    have hx : r₁ = x := by
      have h0 := hI₁.run
      rw [hdl₁, hdl] at h0
      simpa using h0.symm
    subst hx
    have hdl' : s₁.g.dels = r₁ :: b.g.dels := by rw [hdl₁, hdl]; rfl
    have hsub := hI₁.nodes_sub hN
    have key : ∃ X₁, s₁.g.D = X₁ ++ b.g.D ∧ X₁.Perm r₁.nodes ∧
        s₁.g.V.blocks = b.g.V.blocks.filter (fun q => q.1 ∉ Fd₁) := by
      rcases hsh with ⟨hbl₁, hdom, P, hD₁, hP⟩ | ⟨c, hc, hcs, hH, hbl₁, hD₁, hP⟩
      · have hiff : ∀ q, q ∈ Fd₁ ↔ q ∈ Fd := fun q => by
          rw [hI₁.freedIff, hI.freedIff, ← Option.not_isSome_iff_eq_none,
            ← Option.not_isSome_iff_eq_none, hdom q]
        refine ⟨P ++ X, by rw [hD₁, hD, List.append_assoc], (hX.append_left P).trans hP, ?_⟩
        rw [hbl₁, hbl]
        exact List.filter_congr fun q _ => by simp [hiff]
      · have hc0 : (H₀ c).isSome := by
          obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hcs
          obtain ⟨o₀, h0, -⟩ := hI.body c o ho
          simp [h0]
        have hiff : ∀ q, q ∈ Fd₁ ↔ q ∈ Fd ∨ q = c := fun q => by
          rw [hI₁.freedIff, hI.freedIff, hH, LeanHeap.erase_apply]
          by_cases e : q = c
          · subst e; simp [hc0]
          · simp [e]
        have hcX : c ∈ X := hX.mem_iff.mpr hc
        refine ⟨X.erase c, by rw [hD₁, hD, List.erase_append_left _ hcX], (hX.erase c).trans hP, ?_⟩
        rw [hbl₁, hbl, List.filter_filter]
        exact List.filter_congr fun q _ => by simp [hiff, not_or, and_comm]
    obtain ⟨X₁, hD₁, hX₁, hbl₁⟩ := key
    have hmk₁ : s₁.g.marks = b.g.marks := by
      rw [hfr.marks, hmk, hD₁]
      exact Marking.map_unmark_of fun m hm' y hy hyD => by
        rcases List.mem_append.mp hyD with hyX | hyb
        · exact (hm m hm' y hy).2 (hsub y (hX₁.mem_iff.mp hyX))
        · exact (hm m hm' y hy).1 hyb
    obtain ⟨Fd', r', X', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      ih hI₁ hdl' hD₁ hX₁ (hpe₁.trans hpe) hbl₁ hmk₁
    exact ⟨Fd', r', X', h1, h2, h3, h4, h5, h6, h7, h8.trans hheld, h9.trans hfr.pend,
      h10.trans hfr.raw, h11.trans hfr.resv, h12.trans hfr.mine, h13.trans hfr.mineTok,
      h14.trans hfr.hfTok, h15.trans hfr.callWin⟩

/-- **The own-only run reaches the atomic landing's result, up to the
ledger** (not trusted): from the state `s` at which the call's final
landing is available (`OwnRel.final`, to `sA`), the call's own-only
deletion run to `sB` leaves the same heap and view (the same deletion,
`OwnDelRunOnly.deletion`, its freed blocks dropped), the same counts held,
deletion list, raw and reserved blocks, operations in flight, references
and tokens; and the same markings: each of the run's steps maps them
through `Marking.unmark` at its deletion list (as `EnvStepP.del` does),
which is the identity on every marked list, since no marked object is on
the deletion list at `s` (`hmD`, `DisciplineS.markedHidden`) and none is
one the run frees (`hmR`, through the release record:
`DisciplineS.pendPublic`), and the run's deletion lists hold only those.
The ledgers' agreement up to `List.Perm` is a premise here (`hL`), proved
of the run's and the landing's ledgers by `OwnDelRunOnly.ledger_perm`, and
the comparison with it discharged is `OwnDelRunOnly.eq_final` (`OwnDelPerm.lean`).
Scope: own-only runs, the comparison `DelSameResult` states. A run with
other threads' edges between the call's steps (`SeqRD`) is not compared
with the atomic landing here: DEL-INTERLEAVED (STATUS.md, open). -/
theorem OwnDelRunOnly.frame {hf : Nat → Nat} {W : List Nat} {c p : Nat → Nat} {tid a : Nat}
    {s sA sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) (hA : OwnRel A tid hf W (.final a) c p s sA)
    (hmD : ∀ x, s.g.Marked x → x ∉ s.g.D)
    (hmR : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x → ¬ s.g.Marked x)
    (hL : sB.g.L.Perm sA.g.L) : DelSameResult sA sB := by
  obtain ⟨F, H', hD, hVA, hled, hheldA, hDA, hdlA, hrawA, hresvA, hmkA, hpendA, hmineA, hmtA,
      hhtA, hcwA⟩ : ∃ F H', Deletion s.g.V.heap a F H' ∧
      sA.g.V = { s.g.V with heap := H', blocks := s.g.V.blocks.filter fun b => b.1 ∉ F } ∧
      DropLedgerOK s.g.L s.g.V.heap a ∧ sA.g.held = (fun q => s.g.held q - single a q) ∧
      sA.g.D = s.g.D ∧ sA.g.dels = s.g.dels ∧ sA.g.raw = s.g.raw ∧ sA.g.resv = s.g.resv ∧
      sA.g.marks = s.g.marks ∧ sA.g.pend = s.g.pend.erase (.release tid a) ∧
      sA.mine = s.mine ∧ sA.mineTok = s.mineTok ∧ sA.hfTok = s.hfTok ∧
      sA.callWin = s.callWin := by
    cases hA with
    | @final _ _ _ o L₂ hrec obj rc pre cold skipsAt skips L held inv D dels raw resv marks pend
        mine idle mineTok hfTok callWin =>
      obtain ⟨o', ho', hm⟩ := cold
      rw [obj] at ho'; cases ho'
      have h1 : decRefCold o.1.rc = none := by rw [rc]; decide
      rw [h1] at hm
      obtain ⟨F, H', hD, hV, -⟩ := hm
      exact ⟨F, H', hD, hV, pre.2.2.2.1, held, D, dels, raw, resv, marks, pend, mine, mineTok,
        hfTok, callWin⟩
  have hdel := h.deletion hD
  have hreach : ∀ x ∈ F, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x :=
    fun x hx => DropTouches.ownedReach hled (hD.dropExhausts hx).touches
  have hm : ∀ m ∈ s.g.marks, ∀ x ∈ m.done, x ∉ s.g.D ∧ x ∉ F := fun m hm x hx =>
    ⟨hmD x ⟨m, hm, hx⟩, fun hxF => hmR x (hreach x hxF) ⟨m, hm, hx⟩⟩
  cases h with
  | @run s₀ sE _ _ _ tr' hs hl hf => ?_
  obtain ⟨N, hN⟩ := hD.lifo
  have hI₀ := hs.runInv
  obtain ⟨hV₀, hheld₀, hD₀, hdl₀, hmk₀, hraw₀, hresv₀, hpend₀, hmine₀, hmt₀, hht₀, hcw₀⟩ :
      s₀.g.V = s.g.V ∧ s₀.g.held = (fun q => s.g.held q - single a q) ∧ s₀.g.D = a :: s.g.D ∧
      s₀.g.dels = ⟨some (a, 0), [], none⟩ :: s.g.dels ∧
      s₀.g.marks = s.g.marks.map (Marking.unmark s₀.g.D) ∧ s₀.g.raw = s.g.raw ∧
      s₀.g.resv = s.g.resv ∧ s₀.g.pend = s.g.pend.erase (.release tid a) ∧
      s₀.mine = s.mine ∧ s₀.mineTok = s.mineTok ∧ s₀.hfTok = s.hfTok ∧
      s₀.callWin = s.callWin := by
    obtain ⟨_, _, _, _, hstep, marks, raw, resv, pend, mine, mineTok, hfTok, callWin⟩ := hs
    generalize single a = c₀ at hstep
    cases hstep with
    | start _ _ _ _ _ _ _ _ _ hV _ _ _ hheld _ hD hdl _ =>
      exact ⟨hV, hheld, hD, hdl, marks, raw, resv, pend, mine, mineTok, hfTok, callWin⟩
  have haF : a ∈ F := hD.root_mem
  have hmk₀' : s₀.g.marks = s.g.marks := by
    rw [hmk₀, hD₀]
    exact Marking.map_unmark_of fun m hm' y hy hyD => by
      rcases List.mem_cons.mp hyD with rfl | hyb
      · exact (hm m hm' y hy).2 haF
      · exact (hm m hm' y hy).1 hyb
  obtain ⟨Fd, r, X, hIE, hdlE, hDE, hXE, hpeE, hblE, hmkE, hheldE, hpendE, hrawE, hresvE, hmineE,
      hmtE, hhtE, hcwE⟩ := hl.frame hN hD.loopNodup hm (X := [a]) hI₀ hdl₀ (by rw [hD₀]; rfl)
      (List.Perm.of_eq (by simp [DelRun.nodes])) (by rw [hV₀])
      (by rw [hV₀]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm) hmk₀'
  obtain ⟨hfin, hfr⟩ := hf
  obtain ⟨h0, hVB, hheldB, hDB, hdlB⟩ : sE.g.dels[0]? = some ⟨none, [], none⟩ ∧ sB.g.V = sE.g.V ∧
      sB.g.held = sE.g.held ∧ sB.g.D = sE.g.D ∧ sB.g.dels = sE.g.dels.eraseIdx 0 := by
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at hfin
    cases hfin with
    | finish h0 hV _ hheld _ hD hdl _ => exact ⟨h0, hV, hheld, hD, hdl⟩
  have hr := hIE.run.symm.trans h0
  cases hr
  have hX0 : X = [] := List.perm_nil.mp hXE
  subst hX0
  have hFd : F = Fd := by
    obtain ⟨m, cnt, -, hsim⟩ := hIE.sim
    have h1 : delLoop s.g.V.heap (N + m) (delCnt₀ s.g.V.heap) a [] = some F := delLoop_mono m hN
    rw [hsim N] at h1
    simpa [delCont] using h1.symm
  subst hFd
  have hH : H' = sB.g.V.heap := hD.heap_unique hdel.1
  have hDB' : sB.g.D = s.g.D := by rw [hDB, hDE]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL⟩
  · rw [hVA, hH]
    show (⟨_, _, _⟩ : AllocView) = ⟨sB.g.V.heap, sB.g.V.pending, sB.g.V.blocks⟩
    rw [hVB, hpeE, hblE]
  · rw [hheldA, hheldB, hheldE, hheld₀]
  · rw [hDA, hDB']
  · rw [hdlA, hdlB, hdlE]; rfl
  · rw [hrawA, hfr.raw, hrawE, hraw₀]
  · rw [hresvA, hfr.resv, hresvE, hresv₀]
  · rw [hmkA, hfr.marks, hmkE, hDB']
    exact (Marking.map_unmark_of fun m hm' y hy => (hm m hm' y hy).1).symm
  · rw [hpendA, hfr.pend, hpendE, hpend₀]
  · rw [hmineA, hfr.mine, hmineE, hmine₀]
  · rw [hmtA, hfr.mineTok, hmtE, hmt₀]
  · rw [hhtA, hfr.hfTok, hhtE, hht₀]
  · rw [hcwA, hfr.callWin, hcwE, hcw₀]

/-- `OwnDelRunOnly.frame` from the discipline at the landing's state:
`DisciplineS.markedHidden` keeps the marked objects off the deletion list,
and `DisciplineS.pendPublic`, through the release record, off what the
call's reference to `a` reaches. -/
theorem OwnDelRunOnly.frame_disc {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {tid a : Nat} {s sA sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) (hA : OwnRel A tid hf W (.final a) c p s sA)
    (hd : DisciplineS Q P hf W s) (hL : sB.g.L.Perm sA.g.L) : DelSameResult sA sB := by
  have hrec := hA.final_rec
  have hpa : 1 ≤ s.g.pendHeld a := by
    have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
  exact h.frame hA (fun x hx => (hd.markedHidden x hx).2.2.1)
    (fun x hx => (hd.pendPublic x
      (hx.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))).1) hL

/-! ## Every other thread's step is an edit to the deletion list (not trusted) -/

/-- A run replaced in place is an edit at its index. -/
theorem DelsEdit.touch_of {ds ds' : List DelRun} {i : Nat} {r x : DelRun} (hr : ds[i]? = some r)
    (h : ds' = ds.set i x) : (DelsEdit.touch i).Apply ds ds' :=
  ⟨(List.getElem?_eq_some_iff.mp hr).1, x, h⟩

/-- **A deletion step is an edit to the deletion list**: a start pushes, a
finish erases, every other step replaces its run. -/
theorem DelStep.delsEdit {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') :
    ∃ e : DelsEdit, e.Apply s.dels s'.dels := by
  cases h
  case start => exact ⟨.push, _, by assumption⟩
  case finish => exact ⟨.erase _, by assumption, by assumption⟩
  all_goals exact ⟨.touch _, DelsEdit.touch_of (by assumption) (by assumption)⟩

/-- **Every modelled step of the other threads is an edit to the deletion
list**: a deletion step's (also as a failed marking's cleanup drop), and
the list kept otherwise. Which run it is at is `EnvE_RD`'s (trusted). -/
theorem EnvStepX.delsEdit {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepX A Ψ Q P hf c p s s') : ∃ e : DelsEdit, e.Apply s.dels s'.dels := by
  have keep : s'.dels = s.dels → ∃ e : DelsEdit, e.Apply s.dels s'.dels := fun e => ⟨.keep, e⟩
  cases h with
  | prim h => exact keep h.2.2.2.2.1
  | staleSkip h => exact keep h.facts.2.2.2.2.1
  | land h => exact keep h.facts.2.2.2.2.2.1
  | writerSettle h => exact keep h.facts.2.2.2.2.2.1
  | writerLand h => exact keep h.facts.2.2.2.2.2.1
  | walk h => exact keep h.dels
  | update h => exact keep h.dels
  | del h => exact h.delsEdit
  | cleanup h =>
    cases h with
    | spendLive _ _ _ hp => exact keep hp.2.2.2.2.1
    | spendDel _ _ _ hd => exact hd.delsEdit
    | release _ _ _ _ e => exact keep (by rw [e])
    | erase _ _ _ _ _ e => exact keep (by rw [e])
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => exact keep (by rw [e])
    | spendCommit => exact keep (by assumption)
    | spendAbort _ _ _ _ e => exact keep (by rw [e])
  | pending h => exact keep (by cases h <;> assumption)
  | alloc h => exact keep (by cases h <;> assumption)
  | _ => exact keep (by assumption)

/-- **Another thread's step is an edit to the deletion list.** -/
theorem OtherStepT.delsEdit {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s') :
    ∃ e : DelsEdit, e.Apply s.g.dels s'.g.dels :=
  h.step.delsEdit


/-! ## Another thread's edit determines the call's run (not trusted) -/

/-- **Every edit `EnvE_RDAt` admits keeps the call's run** (not trusted): if
an edit takes the deletion list `ds` to `ds'` with the call's cursor moved
from `i` to `i₁`, the run at `i₁` after it is the call's run at `i` before
it, for each edit kind (`keep`, `push`, `touch`, `erase`). -/
theorem DelsEdit.cursor_run {e : DelsEdit} {ds ds' : List DelRun} {i i₁ : Nat} {r : DelRun}
    (hr : ds[i]? = some r) (he : e.Apply ds ds') (hc : e.cursor i = some i₁) :
    ds'[i₁]? = some r := by
  cases e with
  | keep =>
    simp only [DelsEdit.cursor, Option.some.injEq] at hc; subst hc
    simp only [DelsEdit.Apply] at he; subst he; exact hr
  | push =>
    simp only [DelsEdit.cursor, Option.some.injEq] at hc; subst hc
    obtain ⟨x, rfl⟩ := he; simpa using hr
  | touch j =>
    simp only [DelsEdit.cursor] at hc
    by_cases hj : j = i
    · simp [hj] at hc
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hc; subst hc
      obtain ⟨-, x, rfl⟩ := he
      rw [List.getElem?_set_ne hj]; exact hr
  | erase j =>
    simp only [DelsEdit.cursor] at hc
    by_cases hj : j = i
    · simp [hj] at hc
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hc; subst hc
      obtain ⟨-, rfl⟩ := he
      rw [List.getElem?_eraseIdx]
      by_cases hlt : j < i
      · have h1 : ¬ i - 1 < j := by omega
        simp only [hlt, h1, ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ i by omega)]; exact hr
      · have h1 : i < j := by omega
        simp only [hlt, h1, ↓reduceIte]; exact hr

/-- **Two edits explaining one edge agree** (not trusted): two `EnvE_RDAt`
edges from the call's deletion at run `i` to the same state, at any two
edits, give the call's run at each post-phase's cursor the same value, the
call's run before; the post-state is the edge's, the same for both. -/
theorem EnvE_RDAt.run_eq {tid a i : Nat} {e₁ e₂ : DelsEdit} {s s₁ : RunState} {φ₁ φ₂ : PhaseRD}
    {r : DelRun} (hr : s.g.dels[i]? = some r) (h₁ : EnvE_RDAt tid e₁ (.del a i) s s₁ φ₁)
    (h₂ : EnvE_RDAt tid e₂ (.del a i) s s₁ φ₂) :
    ∃ i₁ i₂, φ₁ = .del a i₁ ∧ φ₂ = .del a i₂ ∧ s₁.g.dels[i₁]? = some r ∧
      s₁.g.dels[i₂]? = some r := by
  obtain ⟨a₁, j₁, i₁, e1, rfl, -, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, j₂, i₂, e2, rfl, -, ha₂, hc₂⟩ := h₂
  cases e1; cases e2
  exact ⟨i₁, i₂, rfl, rfl, DelsEdit.cursor_run hr ha₁ hc₁, DelsEdit.cursor_run hr ha₂ hc₂⟩

end LeanObjectModel
