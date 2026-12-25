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
Proved here: the embedding into `DelStep`; that the current read policy
agrees with the current count (`DelObsAgree.of_current`); that every modelled
step of the other threads is an edit to the deletion list
(`OtherStepT.delsEdit`; which run it is at is `EnvE_RD`'s).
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
row) returns to reader `r` at `s`; in this model the current count, the
reader not used. On the path that reaches the sticky test, `dec`
(object.cpp:340-353) makes three decision loads of the count (its `> 1`,
`== 1` and `lean_is_never_freed` tests; with assertions enabled
`lean_is_never_freed`'s `lean_is_st` loads it once more); the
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
- a multi-threaded child's drop is split at its sticky test (in `dec`,
  object.cpp:340-353): `check`, the test passed, a release of the child
  opened (`DelRun.rel`), then `commit` (the `fetch_add` not returning -1)
  or `finalMT` (returning -1, pushed); or `skip` (`dec`'s `lean_is_never_freed` arm, lean.h:694-697: the
  test read a persistent count or one at or below `LEAN_RC_STICKY_DROP`),
  the count and bytes as they are, the slot advanced;
- every arm but `commit` and `finalMT` has no child release open, and those
  two have the label's `(tid, w)` open.
State pairs `DelStep` admits that have no label: `scanAbort`'s; a whole
multi-threaded `scanLive` in band, or `scanFinal` at -1, with no record open
(the check and the add in one step); the frozen no-write retest (`scanLive`
at or below `LEAN_RC_STICKY_DROP` with a record open). Two merged steps with
a record open are labelled through another arm, being the same state pair:
`scanLive` at any count in `(LEAN_RC_STICKY_DROP, -1)` with `(tid, w)` open
is `commit`'s (its update is the same add, and `CountWordAt` gives
`CountApart` since the count changes), `scanFinal` at -1 with it open is
`finalMT`'s.
The read: `skip` and `check` read the child's count through `DelChildObs`;
their premises on the current count (`ow.1.rc ≤ 0`, `ow.1.rc < 0`) are about
a multi-threaded child, whose count never becomes positive
(`Interleaved.valueAt_rc`, RelyRC.lean: a multi-threaded count stays
multi-threaded), so they hold of any value a read returns as of the current
one. On the add (`commit`, `finalMT`) the runtime's `fetch_add` has no
lower-bound test; the range `rcStuckSt < rc` is the merged arm's, resting on
the increment headroom premise (`Headroom`), as `DelStep.scanCommit`'s
does. -/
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
      k = (delRefs o.2).length → DelFreeRead s.rd a o k → AllocBacked s.V a o →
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
  | free h1 h2 _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .free h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | pop h1 h2 _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .pop h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | finish h1 h2 h3 h4 h5 h6 h7 h8 => exact .finish h1 h2 h3 h4 h5 h6 h7 h8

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
call's references and tokens; the markings as `EnvStepP.del` leaves them. -/
structure DelOwnFrame (s s₁ : RunState) : Prop where
  pend : s₁.g.pend = s.g.pend
  raw : s₁.g.raw = s.g.raw
  resv : s₁.g.resv = s.g.resv
  marks : s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D)
  mine : s₁.mine = s.mine
  mineTok : s₁.mineTok = s.mineTok
  hfTok : s₁.hfTok = s.hfTok

/-- **The call's final landing, started as a deletion** (trusted,
docs/TRUST.md; OP3-5-DEL): `OwnRel.final`'s record, object at `-1` and idle
markings, the labelled start `DelStepAt A (.start tid a)`, the record
consumed (the operations in flight less it), and the rest of the frame.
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
      (mine : s₁.mine = s.mine) (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok) :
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
the exit to `idle`. -/
def OwnE_RD (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (φ : PhaseRD) (c p : Nat → Nat) (s s₁ : RunState) (φ₁ : PhaseRD) : Prop :=
  (∃ ψ ψ₁, φ = .base ψ ∧ φ₁ = .base ψ₁ ∧ OwnE_R A Ψ Q₀ Q tid hf W ψ c p s s₁ ψ₁) ∨
  (∃ a rcT t, φ = .base (.rel a rcT t) ∧ φ₁ = .del a 0 ∧ OwnDelStart A tid a c p s s₁) ∨
  (∃ a i act, φ = .del a i ∧ φ₁ = .del a i ∧ c = (fun _ => 0) ∧ p = (fun _ => 0) ∧
    OwnDelLoop A tid i act s s₁) ∨
  (∃ a i, φ = .del a i ∧ φ₁ = .base .idle ∧ c = (fun _ => 0) ∧ p = (fun _ => 0) ∧
    OwnDelFinish A tid i s s₁)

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
`marks`, `pend`, the call's references and tokens; the ledger up to
`List.Perm`; the bytes are not compared. -/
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
  L : sB.g.L.Perm sA.g.L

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

end LeanObjectModel
