/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests: the call's steps other than its get run with its window closed (GETWIN-2)

`OwnStepS`'s arms other than `get`, `OwnRel`'s three, `DelOwnFrame` and
`OwnDelStart` frame the
call's get window token (`callWin`) and require it closed before the step
(`noWin`): in `lean_st_ref_get`'s multi-threaded branch (io.cpp:1531-1547
at the pin 4b0b4e96) the calling thread runs only the saved word's
increment (io.cpp:1541) between the exchange opening its window
(io.cpp:1539) and the one closing it (io.cpp:1542).

- **Meaning unchanged at no window** (`ownStepS_iff_none`,
  `ownRel_iff_none`, `delOwnFrame_iff_none`, `ownDelStart_iff_none`):
  with the call's window closed at a step's two ends, `OwnStepS`,
  `OwnRel`, `DelOwnFrame` and `OwnDelStart` are main's definitions
  (`OwnStepSMain`, `OwnRelMain`, `DelOwnFrameMain`, `OwnDelStartMain`,
  test-local copies of main's text, over this branch's `RunState`): the
  get arm has a window at one end (`OwnGet.not_noWin`), and the frames and
  `noWin` hold.
- **#247's opening facts at no window** (`relOpen_iff_none`,
  `phaseCut_iff_none`): `RelOpen` gained `noWin` (the call's window
  closed at an open release, its thread outside `lean_st_ref_get`); with
  the window closed, `RelOpen` and `PhaseCut` are #247's text
  (`RelOpenMain`, `PhaseCutMain`). The run theorems derive `noWin`
  (`OpenCert.relOpen`, `OwnRel.relOpen`, `RelOpen.env`); at an open window
  the opening facts fail (`DelPhase.no_relOpen_win`).
- **#247's `DisciplineS.notKept_of_alone` at no window**
  (`notKept_of_alone_none`): its new premise `hmh` holds by `.inl` there;
  at an open window #247's text is false
  (`CallLoanWitness.notKept_of_alone_needs_hmh`).
- **`DisciplineS` at no window is main's** (`disciplineS_iff_main`,
  against `DisciplineSMain`, a test-local copy of main's text): at the
  call's window closed and no record lent by the call's loan (main's
  lender vocabulary, forced at a closed window by `DisciplineS` itself,
  `disciplineS_main_of_none`), the two are equivalent at every writer
  index. `callWin`, which ties an open window's records to the call's
  loan, asks nothing there (`disciplineS_iff_none`, which also gives
  `DisciplineS.iff_nil` at no writer of the call's). So the merged
  theorems taking `DisciplineS`, now the stronger invariant, state there
  what they stated on main.
- The positive tests at real call sites are the fixtures' own steps and
  release steps, `noWin` by `rfl` (`TempRunS.own_landR`,
  `OwnRel.checkR`, `OwnRel.commitR`, `OwnRel.final_ok`, the deletion's
  `OwnDelRun.ownStartM`, `loopM`, `runMT` and `OwnDelSeq.startY`,
  `freeY`, ...); the negative tests at an open window are
  `EpisodeReplayGet.not_own_land_open_post`, `not_own_land_open_pre`,
  `OwnRel.not_checkR_win`, `OwnDelRun.not_ownStart_open` and
  `OwnDelRun.not_ownFrame_open`.
-/

namespace LeanObjectModelTests.NoWinNarrow

open LeanObjectModel

variable {A : AddrProfile}

/-- **Main's `OwnStepS`** (origin/main's text, test-local): the arms
other than the get, with no window premise. -/
inductive OwnStepSMain (A : AddrProfile) (Ψ : RetPolicy) (Q Qm : Nat → Prop) (tid : Nat) (cw : Nat → Prop)
    [DecidablePred cw] (hf c p : Nat → Nat) : RunState → RunState → Prop
  | prim {s s' : RunState} (step : EnvPrimX A c p s.g s'.g)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
        s.g.V.heap x = none ∨ CallAccessible hf s x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | alloc {s s' : RunState} (step : AllocStep A c p s.g s'.g)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (others : ∀ b, b ∈ s.g.raw ++ s.g.resv → ¬ s.mineTok b →
        (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
          s'.g.V.pending.count b = s.g.V.pending.count b ∧
          ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x)
      (mineTok : s'.mineTok = fun b =>
        (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s'.g.raw ++ s'.g.resv)
      (hfTok : s'.hfTok = s.hfTok)
      (reads : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o ∨
          ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt s'.g.rd (x + Layout.offSize) n) ∧
            WritesOnly rd₀ s'.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (marks : s'.g.marks = s.g.marks) (idle : s.g.CallIdle) (pend : s'.g.pend = s.g.pend) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | update {s s' : RunState} {y : Nat} {o o' : Obj} (step : UpdateStep A Q c p s.g s'.g y o o')
      (own : c y < s.mine y ∨
        (∃ size w, (o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧ 0 < hf y) ∨
        (∃ size w, o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧
          ∃ z, z ≠ y ∧ CallAccessible hf s z ∧ s.g.OwnsEdge z y)
      (priv : ¬ Accessible hf s y ∧ ¬ DelAccess s y)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
      (keeps : UpdateKeeps y hf ((Qm, hf) :: Ψ) s.g s'.g) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | thunk {s s' : RunState} {t : Nat} {o : Obj} {b : ObjBody} (obj : s.g.V.heap t = some o)
      (write : SlotWrite o.2 b) (isThunk : ∃ size w, o.2 = .sealed .thunk size w)
      (shared : isUnshared o.1.rc = false) (notQ : ¬ Q t) (notD : t ∉ s.g.D)
      (noStale : ∀ z, s.g.L.count (.stale t z) = 0) (reach : CallAccessible hf s t)
      (view : s'.g.V = { s.g.V with heap := s.g.V.heap.set t (o.1, b) })
      (consumedEq : ∀ y, c y = b.refs.count y) (producedEq : ∀ y, p y = o.2.refs.count y)
      (consumed : ∀ q, c q ≤ s.mine q) (consumedHeld : ∀ q, c q ≤ s.g.held q)
      (mine : s'.mine = fun q => s.mine q + p q - c q)
      (held : s'.g.held = fun q => s.g.held q + p q - c q)
      (publish : ∀ z x, 0 < c z → OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x →
        ∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ s.g.Marked x)
      (ledger : s'.g.L = s.g.L) (D : s'.g.D = s.g.D) (dels : s'.g.dels = s.g.dels)
      (raw : s'.g.raw = s.g.raw) (resv : s'.g.resv = s.g.resv) (marks : s'.g.marks = s.g.marks)
      (writes : WritesOnly s.g.rd s'.g.rd t o.extent)
      (objAt : ObjAt A s.g.rd t o → ObjAt A s'.g.rd t (o.1, b))
      (stutter : s'.g.rd = s.g.rd ∨ b ≠ o.2)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
      (pend : s'.g.pend = s.g.pend) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | refx {s s' : RunState} {x : Nat} {o : Obj} {b : ObjBody}
      (h : OwnRefx A Ψ Q Qm hf c p s s' x o b) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | walk {s s' : RunState} (step : MarkSplit A Q s.g s'.g)
      (others : s'.g.marks.filter (fun r => !r.byCall) = s.g.marks.filter (fun r => !r.byCall))
      (calls : ∀ r ∈ s.g.marks ++ s'.g.marks, r.byCall = true →
        r.failed = false ∧ ∀ q, r.parked q ≤ s.mine q + hf q)
      (one : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (mine : s'.mine = s.mine) (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok)
      (c0 : c = fun _ => 0) (p0 : p = fun _ => 0) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | check {s s' : RunState} {a : Nat} (step : PendStepX A c p s.g s'.g)
      (rec : s'.g.pend = .staleCheck tid a :: s.g.pend)
      (access : ((∀ w ∈ s.g.writers, ¬ cw w.dst) ∧ CallStableReach hf s a) ∨
        ∃ w ∈ s.g.writers, cw w.dst ∧ w.CheckReady s.g a)
      (mine : s'.mine = s.mine) (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok)
      (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | land {s s' : RunState} {a n : Nat} (step : CheckedLand A tid a n s.g s'.g)
      (hc : c = fun _ => 0) (hp : p = fun q => if q = a then n else 0)
      (access : CallAccessible hf s a) (mine : s'.mine = fun q => s.mine q + p q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | staleSkip {s s' : RunState} {a n : Nat} (step : StaleSkip A a n s.g s'.g)
      (hc : c = fun _ => 0) (hp : p = fun q => if q = a then n else 0)
      (access : CallAccessible hf s a) (mine : s'.mine = fun q => s.mine q + p q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | writer {s s' : RunState} (step : PendStepX A c p s.g s'.g)
      (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op → ∃ w, op = .writer w ∧ cw w.dst)
      (consumed : ∀ q, c q + s'.g.callPark cw q ≤ s.mine q + s.g.callPark cw q + p q)
      (fresh : ∀ w ∈ s'.g.writers, w.dst ∉ s.g.writers.map (·.dst) → ¬ Q w.dst)
      (fillCap : ∀ w v, .writer w ∈ s'.g.pend → .writer w ∉ s.g.pend → w.cursor = 0 →
        w.op = .fill v → ∃ h, h.other = 0 ∧ s.g.V.heap w.dst = some (h, .array w.size []))
      (mine : s'.mine = fun q => s.mine q + s.g.callPark cw q + p q - c q - s'.g.callPark cw q)
      (access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
        s.g.V.heap x = none ∨ CallAccessible hf s x ∨
          ∃ w ∈ s.g.writers, cw w.dst ∧ s.g.OpReach (.writer w) x)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | writerSettle {s s' : RunState} {w : EdgeWriter} {a k : Nat} (step : WriterSettle A w a k s.g s'.g)
      (own : cw w.dst) (hc : c = fun _ => 0) (hp : p = fun _ => 0) (mine : s'.mine = s.mine)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'
  | writerLand {s s' : RunState} {w : EdgeWriter} {a k : Nat} (step : WriterLand A tid w a k s.g s'.g)
      (own : cw w.dst) (hc : c = fun _ => 0) (hp : p = fun _ => 0) (mine : s'.mine = s.mine)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepSMain A Ψ Q Qm tid cw hf c p s s'

/-- **Main's `OwnRel`** (origin/main's text, test-local). -/
inductive OwnRelMain (A : AddrProfile) (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    RelAct → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | check {s s₁ : RunState} {a : Nat} {rcT : Int} {o : Obj}
      (bound : tid < threadBound) (free : tid ∉ s.g.releasers) (notD : a ∉ s.g.D)
      (obj : s.g.V.heap a = some o) (obs : o.1.rc = rcT) (word : CountWordAt A s.g.V s.g.rd a)
      (lo : Layout.rcStickyDrop < rcT) (hi : rcT < 0)
      (V : s₁.g.V = s.g.V) (rd : s₁.g.rd = s.g.rd) (held : s₁.g.held = s.g.held)
      (L : s₁.g.L = s.g.L) (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = .release tid a :: s.g.pend)
      (owned : 1 ≤ s.mine a) (mine : s₁.mine = fun q => s.mine q - single a q)
      (access : CallAccessible hf s a) (idle : s.g.CallIdle)
      (noWriter : ∀ w ∈ s.g.writers, w.dst ∉ W)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok) :
      OwnRelMain A tid hf W (.check a rcT) (fun _ => 0) (fun _ => 0) s s₁
  | commit {s s₁ : RunState} {a : Nat} {o : Obj}
      (rec : .release tid a ∈ s.g.pend) (heldA : 1 ≤ s.g.held a) (notD : a ∉ s.g.D)
      (obj : s.g.V.heap a = some o) (lo : Layout.rcStuckSt < o.1.rc) (hi : o.1.rc < -1)
      (word : CountWordAt A s.g.V s.g.rd a) (apart : s.g.V.CountApart a)
      (update : RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd s₁.g.V s₁.g.rd)
      (held : s₁.g.held = fun q => s.g.held q - single a q)
      (L : s₁.g.L = s.g.L) (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (idle : s.g.CallIdle)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok) :
      OwnRelMain A tid hf W (.commit a) (single a) (fun _ => 0) s s₁
  | final {s s₁ : RunState} {a : Nat} {o : Obj} {L₂ : List InFlight}
      (rec : .release tid a ∈ s.g.pend) (obj : s.g.V.heap a = some o) (rc : o.1.rc = -1)
      (pre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
      (cold : DecRefCold a s.g.V s.g.rd (.ok (s₁.g.V, s₁.g.rd)))
      (skipsAt : ∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.g.V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome)
      (skips : DropSkips s.g.V.heap s₁.g.V.heap a L₂) (L : s₁.g.L = s.g.L ++ L₂)
      (held : s₁.g.held = fun q => s.g.held q - single a q) (inv : s₁.g.Inv)
      (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (idle : s.g.CallIdle)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok) :
      OwnRelMain A tid hf W (.final a) (single a) (fun _ => 0) s s₁

/-- **`OwnStepS` at no window is main's** (GETWIN-2): with the call's
window closed before and after the step, the get is excluded (a get has
the window open at one end, `OwnGet.not_noWin`) and every other arm's
`callWin` and `noWin` hold. -/
theorem ownStepS_iff_none {Ψ : RetPolicy} {Q Qm : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf c p : Nat → Nat} {s s' : RunState}
    (hw : s.callWin = none) (hw' : s'.callWin = none) :
    OwnStepS A Ψ Q Qm tid cw hf c p s s' ↔ OwnStepSMain A Ψ Q Qm tid cw hf c p s s' := by
  have hc : s'.callWin = s.callWin := hw'.trans hw.symm
  constructor
  · intro h
    cases h with
    | get g => exact (g.not_noWin hw hw').elim
    | prim => apply OwnStepSMain.prim <;> assumption
    | alloc => apply OwnStepSMain.alloc <;> assumption
    | update => apply OwnStepSMain.update <;> assumption
    | thunk => apply OwnStepSMain.thunk <;> assumption
    | refx => apply OwnStepSMain.refx <;> assumption
    | walk => apply OwnStepSMain.walk <;> assumption
    | check => apply OwnStepSMain.check <;> assumption
    | land => apply OwnStepSMain.land <;> assumption
    | staleSkip => apply OwnStepSMain.staleSkip <;> assumption
    | writer => apply OwnStepSMain.writer <;> assumption
    | writerSettle => apply OwnStepSMain.writerSettle <;> assumption
    | writerLand => apply OwnStepSMain.writerLand <;> assumption
  · intro h
    cases h with
    | prim => apply OwnStepS.prim <;> assumption
    | alloc => apply OwnStepS.alloc <;> assumption
    | update => apply OwnStepS.update <;> assumption
    | thunk => apply OwnStepS.thunk <;> assumption
    | refx => apply OwnStepS.refx <;> assumption
    | walk => apply OwnStepS.walk <;> assumption
    | check => apply OwnStepS.check <;> assumption
    | land => apply OwnStepS.land <;> assumption
    | staleSkip => apply OwnStepS.staleSkip <;> assumption
    | writer => apply OwnStepS.writer <;> assumption
    | writerSettle => apply OwnStepS.writerSettle <;> assumption
    | writerLand => apply OwnStepS.writerLand <;> assumption

/-- **`OwnRel` at no window is main's** (GETWIN-2): with the call's
window closed before and after the step, every arm's `callWin` and
`noWin` hold. -/
theorem ownRel_iff_none {tid : Nat} {hf : Nat → Nat} {W : List Nat} {act : RelAct}
    {c p : Nat → Nat} {s s₁ : RunState} (hw : s.callWin = none) (hw' : s₁.callWin = none) :
    OwnRel A tid hf W act c p s s₁ ↔ OwnRelMain A tid hf W act c p s s₁ := by
  have hc : s₁.callWin = s.callWin := hw'.trans hw.symm
  constructor
  · intro h
    cases h with
    | check => apply OwnRelMain.check <;> assumption
    | commit => apply OwnRelMain.commit <;> assumption
    | final => apply OwnRelMain.final <;> assumption
  · intro h
    cases h with
    | check => apply OwnRel.check <;> assumption
    | commit => apply OwnRel.commit <;> assumption
    | final => apply OwnRel.final <;> assumption

/-- **Main's `DelOwnFrame`** (origin/main's text, test-local). -/
structure DelOwnFrameMain (s s₁ : RunState) : Prop where
  pend : s₁.g.pend = s.g.pend
  raw : s₁.g.raw = s.g.raw
  resv : s₁.g.resv = s.g.resv
  marks : s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D)
  mine : s₁.mine = s.mine
  mineTok : s₁.mineTok = s.mineTok
  hfTok : s₁.hfTok = s.hfTok

/-- **Main's `OwnDelStart`** (origin/main's text, test-local). -/
inductive OwnDelStartMain (A : AddrProfile) (tid a : Nat) :
    (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | start {s s₁ : RunState} {o : Obj}
      (rec : .release tid a ∈ s.g.pend) (obj : s.g.V.heap a = some o) (rc : o.1.rc = -1)
      (idle : s.g.CallIdle)
      (step : DelStepAt A (.start tid a) (single a) s.g s₁.g)
      (marks : s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D))
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok) :
      OwnDelStartMain A tid a (single a) (fun _ => 0) s s₁

/-- **`DelOwnFrame` at no window is main's** (GETWIN-2): with the call's
window closed before and after the step, its `callWin` and `noWin` hold. -/
theorem delOwnFrame_iff_none {s s₁ : RunState} (hw : s.callWin = none) (hw' : s₁.callWin = none) :
    DelOwnFrame s s₁ ↔ DelOwnFrameMain s s₁ :=
  ⟨fun h => ⟨h.pend, h.raw, h.resv, h.marks, h.mine, h.mineTok, h.hfTok⟩,
    fun h => ⟨h.pend, h.raw, h.resv, h.marks, h.mine, h.mineTok, h.hfTok, hw'.trans hw.symm, hw⟩⟩

/-- **`OwnDelStart` at no window is main's** (GETWIN-2): with the call's
window closed before and after the step, its `callWin` and `noWin` hold. -/
theorem ownDelStart_iff_none {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (hw : s.callWin = none) (hw' : s₁.callWin = none) :
    OwnDelStart A tid a c p s s₁ ↔ OwnDelStartMain A tid a c p s s₁ := by
  have hc : s₁.callWin = s.callWin := hw'.trans hw.symm
  constructor
  · intro h
    cases h with
    | start => apply OwnDelStartMain.start <;> assumption
  · intro h
    cases h with
    | start => apply OwnDelStart.start <;> assumption

/-! ### The opening facts of an open release (`RelOpen`, `noWin`) -/

/-- **#247's `RelOpen`** (ec474800's text, test-local). -/
structure RelOpenMain (tid a : Nat) (W : List Nat) (s : RunState) : Prop where
  recs : ∀ b, s.g.pend.count (.release tid b) = if b = a then 1 else 0
  noDel : ∀ b, s.g.dels.countP (fun r => decide (r.rel = some (tid, b))) = 0
  noMark : ∀ b, s.g.marks.countP (fun r => decide (r.rel = some (tid, b))) = 0
  noCheck : ∀ b, s.g.pend.count (.staleCheck tid b) = 0
  idle : s.g.CallIdle
  idx : W = []
  bound : tid < threadBound
  shared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false

/-- **#247's `PhaseFacts`** (ec474800's text, test-local, over `RelOpenMain`). -/
def PhaseFactsMain (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    PhaseRD → RunState → Prop
  | .base .idle, _ => True
  | .base (.rel a _ _), s => RelOpenMain tid a W s
  | .del a i, s => DelPhaseInv Q P tid hf W a i s ∧ RecordOKAt tid i s.g ∧
      ∃ r, s.g.dels[i]? = some r ∧ RunPublic s.g r ∧ RunBytes s.g r

/-- **#247's `PhaseCut`** (ec474800's text, test-local, over `PhaseFactsMain`). -/
def PhaseCutMain (A : AddrProfile) (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (E W : List Nat)
    (φ : PhaseRD) (s : RunState) : Prop :=
  DisciplineS Q P hf W s ∧ s.LaidE A hf E ∧ (∀ d ∈ E, CallExcl s d) ∧ s.g.TokensOK ∧
    PhaseFactsMain Q P tid hf W φ s

/-- **`RelOpen` at no window is #247's** (GETWIN-2): with the call's
window closed, its `noWin` holds. -/
theorem relOpen_iff_none {tid a : Nat} {W : List Nat} {s : RunState} (hw : s.callWin = none) :
    RelOpen tid a W s ↔ RelOpenMain tid a W s :=
  ⟨fun h => ⟨h.recs, h.noDel, h.noMark, h.noCheck, h.idle, h.idx, h.bound, h.shared⟩,
    fun h => ⟨h.recs, h.noDel, h.noMark, h.noCheck, h.idle, h.idx, h.bound, h.shared, hw⟩⟩

/-- **`PhaseCut` at no window is #247's** (GETWIN-2): at every phase,
with the call's window closed (`relOpen_iff_none`). -/
theorem phaseCut_iff_none {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {E W : List Nat}
    {φ : PhaseRD} {s : RunState} (hw : s.callWin = none) :
    PhaseCut A Q P tid hf E W φ s ↔ PhaseCutMain A Q P tid hf E W φ s := by
  unfold PhaseCut PhaseCutMain
  rcases φ with ⟨_ | ⟨a, rcT, t⟩⟩ | ⟨a, i⟩
  · exact Iff.rfl
  · simp only [PhaseFacts, PhaseFactsMain, relOpen_iff_none hw]
  · exact Iff.rfl

/-- **`DisciplineS.notKept_of_alone` at no window is #247's text**: its
`hmh` holds by its first disjunct, so with the window closed it states
exactly what it stated before the call's window. -/
theorem notKept_of_alone_none {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hw : s.callWin = none) (hd : DisciplineS Q P hf W s) {w : Nat} {ow : Obj}
    (hwo : s.g.V.heap w = some ow) (hrc : ow.1.rc ≠ 0) (hph : s.g.pendHeld w = 0)
    (hno : ∀ y, y ∉ s.g.D → ¬ s.g.OwnsEdge y w) (g' : GState) :
    ∀ op ∈ s.g.pend, w ∉ op.keptAt g' :=
  hd.notKept_of_alone hwo hrc hph (.inl hw) hno g'

/-- **`DisciplineS.callWin` is vacuous at no window**, and with no
writer of the call's `DisciplineS` there is `DisciplineP`
(`DisciplineS.iff_nil`). -/
theorem disciplineS_iff_none {Q P : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hw : s.callWin = none) :
    (∀ y, s.callWin = some y → s.g.winCount y = 1 ∧
      ∀ w b l, .refGet y w b l ∈ s.g.pend → s.CallLoan hf y l) ∧
      (DisciplineS Q P hf [] s ↔ DisciplineP Q P hf s) :=
  ⟨fun _ e => (nomatch hw.symm.trans e), DisciplineS.iff_nil hw⟩

/-! ## `DisciplineS` at no window is main's

`DisciplineSMain` is origin/main's text of `DisciplineS` (3a8b940d), over
this branch's `RunState`: this branch's `DisciplineS` is it with two fields
added, `callWin` and `callLoan`. At the call's window closed, on a state of
main's lender vocabulary (no record lent by the call's loan,
`PendingOp.callLent`), the two are equivalent at every writer index `W`
(`disciplineS_iff_main`): `callWin` holds vacuously and `callLoan` by the
lenders. So each merged theorem taking `DisciplineS`, now the stronger
invariant, states at such a state what it stated on main. -/

/-- origin/main's `DisciplineS` (3a8b940d), verbatim. -/
structure DisciplineSMain (Q P : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (s : RunState) : Prop where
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

/-- **At no window and no call-lent record, `DisciplineS` is main's**, at
every writer index. -/
theorem disciplineS_iff_main {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hw : s.callWin = none) (hl : ∀ op ∈ s.g.pend, op.callLent = false) :
    DisciplineS Q P hf W s ↔ DisciplineSMain Q P hf W s :=
  ⟨fun h => {
      inv := h.inv,
      markHeld_le := h.markHeld_le,
      committed := h.committed,
      present := h.present,
      notDeleting := h.notDeleting,
      retained := h.retained,
      owned := h.owned,
      staleSource := h.staleSource,
      deletions := h.deletions,
      tokens := h.tokens,
      reserved := h.reserved,
      marked := h.marked,
      reservedLive := h.reservedLive,
      disjoint := h.disjoint,
      reservedPrivate := h.reservedPrivate,
      markedShared := h.markedShared,
      pendingEdge := h.pendingEdge,
      markedHidden := h.markedHidden,
      callParked := h.callParked,
      callMark := h.callMark,
      callOne := h.callOne,
      pendWF := h.pendWF,
      pendPublic := h.pendPublic,
      ledgerWF := h.ledgerWF,
      winNotQ := h.winNotQ,
      sharedClosed := h.sharedClosed,
      threadLocal := h.threadLocal,
      writerStale := h.writerStale },
    fun h => {
      inv := h.inv,
      markHeld_le := h.markHeld_le,
      committed := h.committed,
      present := h.present,
      notDeleting := h.notDeleting,
      retained := h.retained,
      owned := h.owned,
      staleSource := h.staleSource,
      deletions := h.deletions,
      tokens := h.tokens,
      reserved := h.reserved,
      marked := h.marked,
      reservedLive := h.reservedLive,
      disjoint := h.disjoint,
      reservedPrivate := h.reservedPrivate,
      markedShared := h.markedShared,
      pendingEdge := h.pendingEdge,
      markedHidden := h.markedHidden,
      callParked := h.callParked,
      callMark := h.callMark,
      callOne := h.callOne,
      pendWF := h.pendWF,
      pendPublic := h.pendPublic,
      ledgerWF := h.ledgerWF,
      winNotQ := h.winNotQ,
      sharedClosed := h.sharedClosed,
      threadLocal := h.threadLocal,
      writerStale := h.writerStale,
      callWin := fun y e => by rw [hw] at e; cases e
      callLoan := fun x w b chain hm => by have := hl _ hm; simp [PendingOp.callLent] at this }⟩

/-- **Main's lender vocabulary is forced at no window**: a `DisciplineS`
state with the window closed has no record lent by the call's loan
(`DisciplineS.noCallLoan`), so `disciplineS_iff_main`'s second premise
holds there. -/
theorem disciplineS_main_of_none {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    (hw : s.callWin = none) (h : DisciplineS Q P hf W s) : DisciplineSMain Q P hf W s :=
  (disciplineS_iff_main hw (h.noCallLoan hw)).mp h

end LeanObjectModelTests.NoWinNarrow
