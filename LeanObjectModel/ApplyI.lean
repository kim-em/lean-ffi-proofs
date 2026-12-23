/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnApply

/-!
# The interleaved application (milestone 5, A3d-3a)

`ApplyAux` is `lean_apply_n` with no other thread acting: each code it
calls is selected through its sequential contract (`CodeSpec.Post`),
and the runtime's phases (the scalar arm's drops, `fix_args`, the
release, `OverCall`, `OverReturn`) run from the state the previous one
left. `ApplyAuxI` is `lean_apply_n` among other threads, observed as a
transcript (`ApplyObsI`) of views and bytes:

- other threads' steps at four boundaries of each round of the
  application (`ApplyBoundary`): before its dispatch (`dispatch`),
  between the release or `OverCall` and the code's entry (`enter`),
  between the code's return and `OverReturn` (`cleanup`), and after the
  last phase of a round that returns (`finish`), each a list of the
  views and bytes after each of their steps (`ApplyGap`);
- each runtime phase as a relation on the views and bytes at its start
  and end (`ApplyPhaseRel`), here (`ApplyPhaseB`) the sequential
  phases themselves, each an uninterrupted batch of the call's own
  operations (no other thread's step inside a phase: that is A3d-3b's);
- each code the application calls selected through its executions among
  other threads (`ApplyCodeI`: its precondition at the entry and one of
  its `ExecI` executions), the transcript recording the execution's
  observation (`ICallObs`), so the other threads' steps during the code
  are its `env` events, in the callee's frame.

`ApplyAuxI` is parametrised by the phase relation and its log type: the
dispatch (the closure's metadata read, `applyCase`) and the code calls
are its own, the phases its parameter's. A3d-3b adds an operation-level
phase relation (other threads' steps between the operations of a
phase) as a new relation with its own log, and proves the batch phases
a case of it; it does not change this file's definitions.

The run-level side (`ApplyGapTrace`, `ApplyEnvSteps`, `ApplyDomI`)
supplies a transcript's other threads' steps and code runs as paths
from the states the phases leave (`ApplyEnvSteps`; it does not itself
tie them to the transcript's recorded outcome, which
`ApplyAuxI.nestRun` does through the code's contract in `ApplyDomI`),
and states the application's domain: what each phase asks at
the state it actually starts from, after the other threads' steps
before it, and the continuation at the application's actual end. The
nesting theorem (`ApplyAuxI.nestRun`, `ApplyIRun.lean`) is
`ApplyAux.nestRun`'s statement for `ApplyAuxI`; a sequential
application is an interleaved one with no other threads' step
(`ApplyAux.toInterleaved`), and with no other threads' step at the
boundaries the domain is `ApplyDom` (`ApplyDomI.nil_iff`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The transcript -/

/-- A view and the bytes: what an application's transcript records of a
state. -/
abbrev ApplySnap := AllocView × ByteReader

/-- The other threads' steps at one boundary of an application: the
view and bytes after each step, in order (`[]`: none). -/
abbrev ApplyGap := List ApplySnap

/-- The view and bytes after a boundary's steps, from `s` before them. -/
def ApplyGap.endAt : ApplyGap → ApplySnap → ApplySnap
  | [], s => s
  | t :: ts, _ => ApplyGap.endAt ts t

/-- The closure an application's dispatch reads: its code pointer, its
arity and its fixed arguments. -/
structure ApplyTarget where
  fn : Nat
  ar : Nat
  fixed : List Nat

/-- What an over-application decides before its code and uses after it
(`apply_oversat`): whether it went through `lean_apply_m`
(`rf`, the closure released first), the closure's header at dispatch
(`hdr`, whose count chose retirement or increments), the retired block's
size (`n`), and the bytes at `OverCall`'s end (`bytes`, where the
retired closure was encoded, which `FreeRetired` reads). -/
structure ApplySaved where
  rf : Bool
  hdr : ObjHdr
  n : Nat
  bytes : ByteReader

/-- Which runtime phase of an application: the scalar arm's drops of
`args`; `fix_args` of `f` to `args` returning `r`, or aborting; the
saturated arm's release of `f`; an over-application's `OverCall` of `f`
(the closure `d`, the decisions `m`); its `OverReturn`. -/
inductive ApplyPhaseOp where
  | scalar (args : List Nat)
  | under (f : Nat) (args : List Nat) (r : Nat)
  | underAbort (f : Nat) (args : List Nat)
  | exact (f : Nat)
  | over (f : Nat) (d : ApplyTarget) (m : ApplySaved)
  | cleanup (f : Nat) (m : ApplySaved)

/-- A relation of the runtime's phases: from the view and bytes at a
phase's start, with a log of type `Lg` (what the phase records of its
interior), to its outcome. -/
abbrev ApplyPhaseRel (Lg : Type) := ApplyPhaseOp → ApplySnap → Lg → Outcome ApplySnap → Prop

/-- **The runtime's phases as uninterrupted batches** (the sequential
phases `ApplyAux` composes, no log): the scalar arm's drops
(`DecEach`), `fix_args` (`FixArgs`, returning or aborting), the release
(`ReleaseClosure`), `OverCall`, its end's bytes the saved ones, and
`OverReturn` from the saved bytes. -/
def ApplyPhaseB (E : RuntimeEnv A) : ApplyPhaseRel Unit
  | .scalar args, s, _, out => ∃ t : ApplySnap, out = .ok t ∧ DecEach args s.1 s.2 t.1 t.2
  | .under f args r, s, _, out => ∃ t : ApplySnap, out = .ok t ∧ FixArgs E f args s.1 s.2 (.ok (r, t.1, t.2))
  | .underAbort f args, s, _, out => out = .abort ∧ FixArgs E f args s.1 s.2 .abort
  | .exact f, s, _, out => ∃ t : ApplySnap, out = .ok t ∧ ReleaseClosure f s.1 s.2 t.1 t.2
  | .over f d m, s, _, out => ∃ t : ApplySnap, out = .ok t ∧
      OverCall m.rf f m.hdr d.fn d.ar d.fixed m.n s.1 s.2 t.1 t.2 ∧ m.bytes = t.2
  | .cleanup f m, s, _, out => ∃ t : ApplySnap, out = .ok t ∧
      OverReturn m.rf f m.hdr m.n m.bytes s.1 s.2 t.1 t.2

/-- One phase of a transcript: the other threads' steps before it
(`before`), its log, and the view and bytes at its end (`stop`). -/
structure ApplyBlock (Lg : Type) where
  before : ApplyGap
  log : Lg
  stop : ApplySnap

/-- **An application's transcript among other threads**, one
constructor per arm of `lean_apply_n` and its outcome: the dispatch's
phase (its `before`, the other threads' steps before the dispatch), and
- a scalar `f` or `fix_args`: the other threads' steps after it
  (`after`, before the application returns);
- a saturated call: the closure read (`d`), the other threads' steps
  before the code's entry (`enter`), the code's observation (`io`), the
  result `r` and the view and bytes `v` it returns at, and the other
  threads' steps after it;
- an over-application: the closure read and the decisions (`m`), the
  code's entry, observation and return (`g` at `v`), the `OverReturn`
  phase (`c`, its `before` the other threads' steps after the code),
  and the transcript of the result's application to the rest (`rest`,
  from its own dispatch);
- the aborts: `fix_args`'s, or a code's. -/
inductive ApplyObsI (Lg : Type) where
  | scalar (b : ApplyBlock Lg) (after : ApplyGap)
  | under (b : ApplyBlock Lg) (r : Nat) (after : ApplyGap)
  | underAbort (before : ApplyGap) (log : Lg)
  | exact (b : ApplyBlock Lg) (d : ApplyTarget) (enter : ApplyGap) (io : ICallObs) (r : Nat)
      (v : ApplySnap) (after : ApplyGap)
  | exactAbort (b : ApplyBlock Lg) (d : ApplyTarget) (enter : ApplyGap) (io : ICallObs)
  | over (b : ApplyBlock Lg) (d : ApplyTarget) (m : ApplySaved) (enter : ApplyGap) (io : ICallObs)
      (g : Nat) (v : ApplySnap) (c : ApplyBlock Lg) (rest : ApplyObsI Lg)
  | overAbort (b : ApplyBlock Lg) (d : ApplyTarget) (m : ApplySaved) (enter : ApplyGap)
      (io : ICallObs)

/-- **A code call among other threads**: the code of the closure `d`
(`S d.fn`), called with `xs` at the view and bytes `s`, its
precondition holding there, has the execution among other threads `io`
with the outcome `out` (`CodeSpec.ExecI`). -/
def ApplyCodeI (S : CodeSpecs) (d : ApplyTarget) (xs : List Nat) (s : ApplySnap) (io : ICallObs)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ spec, S d.fn = some spec ∧ spec.Pre xs s.1 s.2 ∧ spec.ExecI xs s.1 s.2 io out

/-- **`lean_apply_n(f, args)` among other threads** (trusted:
docs/TRUST.md), from the view and bytes `s`, with at most `fuel` rounds
of over-application, its runtime phases the relation `Ph` (A3d-3a:
`ApplyPhaseB`, each an uninterrupted batch), observed as the transcript
`obs`, with the outcome `out` (`ApplyAux`'s arms): each round's dispatch
reads `f` at the view the other threads' steps before it leave
(`b.before.endAt s`): a tagged scalar, or a closure whose arity and
fixed arguments choose the arm (`applyCase`, its header recorded for an
over-application); its phase runs from there; a code is called at the
view the other threads' steps after the phase leave
(`enter.endAt b.stop`) and selected through its executions among other
threads (`ApplyCodeI`); `OverReturn` runs at the view the other threads'
steps after the code leave, with the decisions and bytes saved at
`OverCall`; and a round that returns does so at the view the other
threads' steps after its last phase leave. The transcript is a candidate:
`ApplyAuxI` reads each boundary only through the view and bytes its
list ends at, and does not ask that the list's entries be other
threads' steps; `ApplyEnvSteps` supplies those steps, and each code's
lifted run, as paths from the states the phases leave, and
`ApplyAuxI.nestRun` proves that they compose into a run of the
caller's reaching the recorded outcome (for a successful application;
an aborting one has no realization here). Called through `ApplyI`,
which asks an argument. -/
inductive ApplyAuxI {Lg : Type} (S : CodeSpecs) (Ph : ApplyPhaseRel Lg) :
    Nat → Nat → List Nat → ApplySnap → ApplyObsI Lg → Outcome (Nat × AllocView × ByteReader) → Prop
  | scalar {fuel f : Nat} {args : List Nat} {s : ApplySnap} {b : ApplyBlock Lg} {after : ApplyGap} :
      IsScalar f →
      Ph (.scalar args) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyAuxI S Ph (fuel + 1) f args s (.scalar b after)
        (.ok (f, (after.endAt b.stop).1, (after.endAt b.stop).2))
  | under {fuel f r : Nat} {args : List Nat} {s : ApplySnap} {b : ApplyBlock Lg} {after : ApplyGap}
      {hdr : ObjHdr} {d : ApplyTarget} :
      ¬ IsScalar f →
      (b.before.endAt s).1.heap f = some (hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .under →
      Ph (.under f args r) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyAuxI S Ph (fuel + 1) f args s (.under b r after)
        (.ok (r, (after.endAt b.stop).1, (after.endAt b.stop).2))
  | underAbort {fuel f : Nat} {args : List Nat} {s : ApplySnap} {before : ApplyGap} {log : Lg}
      {hdr : ObjHdr} {d : ApplyTarget} :
      ¬ IsScalar f →
      (before.endAt s).1.heap f = some (hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .under →
      Ph (.underAbort f args) (before.endAt s) log .abort →
      ApplyAuxI S Ph (fuel + 1) f args s (.underAbort before log) .abort
  | exact {fuel f r : Nat} {args : List Nat} {s v : ApplySnap} {b : ApplyBlock Lg}
      {enter after : ApplyGap} {io : ICallObs} {hdr : ObjHdr} {d : ApplyTarget} :
      ¬ IsScalar f →
      (b.before.endAt s).1.heap f = some (hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .exact →
      Ph (.exact f) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyCodeI S d (d.fixed ++ args) (enter.endAt b.stop) io (.ok (r, v.1, v.2)) →
      ApplyAuxI S Ph (fuel + 1) f args s (.exact b d enter io r v after)
        (.ok (r, (after.endAt v).1, (after.endAt v).2))
  | exactAbort {fuel f : Nat} {args : List Nat} {s : ApplySnap} {b : ApplyBlock Lg}
      {enter : ApplyGap} {io : ICallObs} {hdr : ObjHdr} {d : ApplyTarget} :
      ¬ IsScalar f →
      (b.before.endAt s).1.heap f = some (hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .exact →
      Ph (.exact f) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyCodeI S d (d.fixed ++ args) (enter.endAt b.stop) io .abort →
      ApplyAuxI S Ph (fuel + 1) f args s (.exactAbort b d enter io) .abort
  | over {fuel f g : Nat} {args : List Nat} {s v : ApplySnap} {b c : ApplyBlock Lg}
      {enter : ApplyGap} {io : ICallObs} {d : ApplyTarget} {m : ApplySaved} {rest : ApplyObsI Lg}
      {out : Outcome (Nat × AllocView × ByteReader)} :
      ¬ IsScalar f →
      (b.before.endAt s).1.heap f = some (m.hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .over m.rf →
      Ph (.over f d m) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyCodeI S d (d.fixed ++ args.take (d.ar - d.fixed.length)) (enter.endAt b.stop) io
        (.ok (g, v.1, v.2)) →
      Ph (.cleanup f m) (c.before.endAt v) c.log (.ok c.stop) →
      ApplyAuxI S Ph fuel g (args.drop (d.ar - d.fixed.length)) c.stop rest out →
      ApplyAuxI S Ph (fuel + 1) f args s (.over b d m enter io g v c rest) out
  | overAbort {fuel f : Nat} {args : List Nat} {s : ApplySnap} {b : ApplyBlock Lg}
      {enter : ApplyGap} {io : ICallObs} {d : ApplyTarget} {m : ApplySaved} :
      ¬ IsScalar f →
      (b.before.endAt s).1.heap f = some (m.hdr, .closure d.fn d.ar d.fixed) →
      applyCase d.fixed.length d.ar args.length = .over m.rf →
      Ph (.over f d m) (b.before.endAt s) b.log (.ok b.stop) →
      ApplyCodeI S d (d.fixed ++ args.take (d.ar - d.fixed.length)) (enter.endAt b.stop) io .abort →
      ApplyAuxI S Ph (fuel + 1) f args s (.overAbort b d m enter io) .abort

/-- **`lean_apply_n(f, args.length, args)` among other threads**
(trusted: docs/TRUST.md), as `Apply` is for `ApplyAux`: at least one
argument (`lean_apply_n` with none is `lean_unreachable()`), with enough
rounds of over-application. As for `ApplyAux`, the dispatch adds the
counts as unbounded naturals, so the runtime takes the same arm only
when, at each closure dispatch, `m_num_fixed` plus the argument count is
below `2 ^ 32` (`lean_apply_m` adds them as C `unsigned`s); the
sequential domains state that bound (`ApplyUnderPre`, `ApplyOverPre`),
`ApplyI` does not ask it. -/
def ApplyI {Lg : Type} (S : CodeSpecs) (Ph : ApplyPhaseRel Lg) (f : Nat) (args : List Nat)
    (s : ApplySnap) (obs : ApplyObsI Lg) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  args ≠ [] ∧ ApplyAuxI S Ph (args.length + 1) f args s obs out

/-- A transcript with no other threads' step at any boundary, every
phase a batch, and every code's observation a sequential one
(`CallObs.toI`): a sequential application's (`ApplyAux.toInterleaved`). -/
def ApplyObsI.NoEnv : ApplyObsI Unit → Prop
  | .scalar b after => b.before = [] ∧ after = []
  | .under b _ after => b.before = [] ∧ after = []
  | .underAbort before _ => before = []
  | .exact b _ enter io _ _ after => b.before = [] ∧ enter = [] ∧ after = [] ∧ ∃ obs : CallObs, io = obs.toI
  | .exactAbort b _ enter io => b.before = [] ∧ enter = [] ∧ ∃ obs : CallObs, io = obs.toI
  | .over b _ _ enter io _ _ c rest => b.before = [] ∧ enter = [] ∧ c.before = [] ∧
      (∃ obs : CallObs, io = obs.toI) ∧ rest.NoEnv
  | .overAbort b _ _ enter io => b.before = [] ∧ enter = [] ∧ ∃ obs : CallObs, io = obs.toI

/-- **A transcript with no boundary step and no `.env` event** (trusted,
docs/TRUST.md, S2): no step at any boundary and every code's
observation with no other thread's event (`ApplyObsI.NoEnvE.code`; a
`.mark` event's walk may still interleave other threads' steps in a
run realizing it, and the phases' batching is `ApplyPhaseB`'s, not
this condition's): a sequential application's whose codes'
executions are observed as events (`ApplyAux.toInterleaved_events`).
Against `ApplyObsI.NoEnv`, whose code observations are `CallObs.toI`'s,
it drops exactly three things: that a code makes no `lean_mark_mt`
(`.mark` events), that it exchanges no reference (`.refSwap` events,
which a sequential observation with exchanges has, `ICallObs.SeqX`,
though not one without, `CallEvent.Seq.not_refSwap`), and that its end
is ordinary (a
failed mark's `.markFailed` end is admitted). It keeps every boundary
empty and admits no `.env` event (`ApplyObsI.NoEnv.noEnvE`). It is a
condition on the transcript's events, not on a run realizing them: a
lifted run of a `.mark` event is a mark segment (`MarkSegment`), whose
walk may interleave other threads' steps, and `NoEnvE` does not ask a
code's observation to be sequential (`ICallObs.SeqX`), though
`ApplyAux.toInterleaved_events` builds its witness from sequential
ones. -/
def ApplyObsI.NoEnvE : ApplyObsI Unit → Prop
  | .scalar b after => b.before = [] ∧ after = []
  | .under b _ after => b.before = [] ∧ after = []
  | .underAbort before _ => before = []
  | .exact b _ enter io _ _ after => b.before = [] ∧ enter = [] ∧ after = [] ∧ NoEnvE.code io
  | .exactAbort b _ enter io => b.before = [] ∧ enter = [] ∧ NoEnvE.code io
  | .over b _ _ enter io _ _ c rest => b.before = [] ∧ enter = [] ∧ c.before = [] ∧
      NoEnvE.code io ∧ rest.NoEnvE
  | .overAbort b _ _ enter io => b.before = [] ∧ enter = [] ∧ NoEnvE.code io
where
  /-- A code's observation with no other thread's event: each event
  the call's own operation, its own `lean_mark_mt` or its exchange of a
  reference (no `.env`), and its end none, an ordinary one or a failed
  mark's. -/
  code (io : ICallObs) : Prop :=
    (∀ e ∈ io.events, (∃ t, e = .own t) ∨ (∃ w reqs V rd, e = .mark w reqs V rd) ∨
      ∃ k x t, e = .refSwap k x t) ∧
    (io.ending = none ∨ (∃ why, io.ending = some (.ordinary why)) ∨
      ∃ w prior n V rd, io.ending = some (.markFailed w prior n V rd))

/-! ## Realizing a transcript as a run -/

/-- The boundaries of an application's round at which other threads'
steps fall outside a phase and a code: before the dispatch, before the
code's entry, before `OverReturn`, and before a round's return. -/
inductive ApplyBoundary where
  | dispatch
  | enter
  | cleanup
  | finish
  deriving DecidableEq

/-- Which other threads' steps an application admits at each boundary
(`fun _ es => es = []`: none, `ApplyDomI.nil_iff`; `fun _ _ => True`:
any). -/
abbrev ApplyBoundaryPolicy := ApplyBoundary → ApplyGap → Prop

/-- **A boundary's other threads' steps as a run** (trusted:
docs/TRUST.md), in the caller's frame: from `s`, one other threads'
step (`OtherStep`, at the caller's frame `hf` and policy `Ψ`) to a
state at each listed view and bytes, in order, to `u`; each listed
entry is one step, a step leaving the view and bytes as they were
included. At a write permission `Pw` (SC-2): each step an `OtherStepP` at `Pw`;
`ApplyGapTrace` is the instance at `Pw = ⊥`. -/
inductive ApplyGapTraceP (A : AddrProfile) (Ψ : RetPolicy) (Q Pw : Nat → Prop) (hf : Nat → Nat) :
    RunState → ApplyGap → RunState → Prop
  | nil (s : RunState) : ApplyGapTraceP A Ψ Q Pw hf s [] s
  | cons {s t u : RunState} {v : ApplySnap} {es : ApplyGap} {c p : Nat → Nat} :
      OtherStepP A Ψ Q Pw hf c p s t → t.g.V = v.1 → t.g.rd = v.2 →
      ApplyGapTraceP A Ψ Q Pw hf t es u → ApplyGapTraceP A Ψ Q Pw hf s (v :: es) u

/-- `ApplyGapTraceP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyGapTrace (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) :
    RunState → ApplyGap → RunState → Prop :=
  ApplyGapTraceP A Ψ Q (fun _ => False) hf

/-! `ApplyGapTrace`'s constructors under their names, at `Pw = ⊥`. -/

theorem ApplyGapTrace.nil {Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) :
    ApplyGapTrace A Ψ Q hf s [] s :=
  ApplyGapTraceP.nil s

theorem ApplyGapTrace.cons {Q : Nat → Prop} {hf : Nat → Nat} {s t u : RunState} {v : ApplySnap}
    {es : ApplyGap} {c p : Nat → Nat} (h : OtherStep A Ψ Q hf c p s t) (hV : t.g.V = v.1)
    (hrd : t.g.rd = v.2) (hr : ApplyGapTrace A Ψ Q hf t es u) : ApplyGapTrace A Ψ Q hf s (v :: es) u :=
  ApplyGapTraceP.cons h hV hrd hr

/-- A boundary's steps the policy admits, realized from `s` to a state
at which `K` holds. At `Pw` (SC-2); `ApplyGapTake` is the instance at `Pw = ⊥`. -/
def ApplyGapTakeP (A : AddrProfile) (Ψ : RetPolicy) (Q Pw : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (es : ApplyGap) (s : RunState)
    (K : RunState → Prop) : Prop :=
  B j es ∧ ∃ u, ApplyGapTraceP A Ψ Q Pw hf s es u ∧ K u

/-- `ApplyGapTakeP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyGapTake (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (es : ApplyGap) (s : RunState)
    (K : RunState → Prop) : Prop :=
  ApplyGapTakeP A Ψ Q (fun _ => False) hf B j es s K

/-- `K` at the end of every realization from `s` of any boundary's steps
the policy admits at `j`. At `Pw` (SC-2); `ApplyGapClose` is the instance at `Pw = ⊥`. -/
def ApplyGapCloseP (A : AddrProfile) (Ψ : RetPolicy) (Q Pw : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (s : RunState) (K : RunState → Prop) : Prop :=
  ∀ es u, B j es → ApplyGapTraceP A Ψ Q Pw hf s es u → K u

/-- `ApplyGapCloseP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyGapClose (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (s : RunState) (K : RunState → Prop) : Prop :=
  ApplyGapCloseP A Ψ Q (fun _ => False) hf B j s K

/-- A code call's observation `io`, from the caller's state `b`
passing `xs`, realized as a lifted run of the callee's (`ILiftTrace`,
in the callee's frame and policy) to `t`, with `K` at the caller's
state it resumes at. At `Pw` (SC-2); `ApplyCodePath` is the instance at `Pw = ⊥`. -/
def ApplyCodePathP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (b : RunState) (xs : List Nat) (io : ICallObs) (K : RunState → Prop) : Prop :=
  ∃ t, ILiftTraceP A ((Q, hf) :: Ψ) Q₀ Q Pw (b.calleeHf hf (argRefs xs)) (b.callee (argRefs xs))
      (CallState.entry xs b.g.V b.g.rd) io.events t ∧
    K (b.resume (argRefs xs) t)

/-- `ApplyCodePathP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyCodePath (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
    (b : RunState) (xs : List Nat) (io : ICallObs) (K : RunState → Prop) : Prop :=
  ApplyCodePathP A Ψ Q₀ Q (fun _ => False) hf b xs io K

/-- A state an application's run reaches: of the discipline, laid out,
with well-formed tokens, the call's own marking idle. At `Pw` (SC-2); `ApplyReady` is the instance at `Pw = ⊥`. -/
def ApplyReadyP (A : AddrProfile) (Q Pw : Nat → Prop) (hf : Nat → Nat) (u : RunState) : Prop :=
  DisciplineP Q Pw hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle

/-- `ApplyReadyP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyReady (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (u : RunState) : Prop :=
  ApplyReadyP A Q (fun _ => False) hf u

/-- **The other threads' steps a transcript names, realized** (trusted:
docs/TRUST.md), from the caller's state `σ` applying `f` to `args`, as
`IEnvSteps` is for a code's observation (paths only: that they compose
into a run reaching the transcript's outcome is `ApplyAuxI.nestRun`'s,
from the code's contract `ApplyDomI` asks): at each boundary, its steps the
policy admits, as a run (`ApplyGapTake`), from the state the phase
before it leaves (each state the batch phase's own steps can leave:
`ApplyEnd`, `ReleaseEntry`, `OverEntry`, `OverExit`), and each code's
observation as a lifted run (`ApplyCodePath`), the next phase from the
caller's state that run resumes at, each asked only at a state the
application's run reaches (`ApplyReady`). `False` at the three abort
constructors (`underAbort`, `exactAbort`, `overAbort`), so an abort
propagated through an over-application's `rest` is `False` where that
constructor is reached, unless an earlier `ApplyReady` guard fails
first; `ApplyAuxI.nestRun` asks a successful outcome.
At a write permission `Pw` (SC-2): the other threads' steps, the discipline
and the code's lift at `Pw`; `ApplyEnvSteps` is the instance at `Pw = ⊥`. -/
def ApplyEnvStepsP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) : RunState → Nat → List Nat → ApplyObsI Unit → Prop
  | σ, f, args, .scalar b after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s →
      ∀ u, ApplyEndP A Q Pw hf s f args f b.stop.1 b.stop.2
          (DecEachSkips args s.g.V s.g.rd b.stop.1 b.stop.2) u →
        ApplyGapTakeP A Ψ Q Pw hf B .finish after u fun _ => True
  | σ, f, args, .under b r after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s →
      ∀ u, ApplyEndP A Q Pw hf s f args r b.stop.1 b.stop.2
          (ReleaseSkips s.g.V.heap (b.stop.1.heap.erase r) f) u →
        ApplyGapTakeP A Ψ Q Pw hf B .finish after u fun _ => True
  | σ, f, args, .exact b d enter io _ _ after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s →
      ∀ u, ReleaseEntry s f d.fixed b.stop.1 b.stop.2 u → ApplyReadyP A Q Pw hf u →
        ApplyGapTakeP A Ψ Q Pw hf B .enter enter u fun e => ApplyReadyP A Q Pw hf e →
          ApplyCodePathP A Ψ Q₀ Q Pw hf e (d.fixed ++ args) io fun w => ApplyReadyP A Q Pw hf w →
            ApplyGapTakeP A Ψ Q Pw hf B .finish after w fun _ => True
  | σ, f, args, .over b d m enter io g _ c rest =>
      ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s →
      ∀ u, OverEntry s m.rf f m.hdr d.fixed m.n b.stop.1 b.stop.2 u → ApplyReadyP A Q Pw hf u →
        ApplyGapTakeP A Ψ Q Pw hf B .enter enter u fun e => ApplyReadyP A Q Pw hf e →
          ApplyCodePathP A Ψ Q₀ Q Pw hf e (d.fixed ++ args.take (d.ar - d.fixed.length)) io fun w =>
            ApplyReadyP A Q Pw hf w →
            ApplyGapTakeP A Ψ Q Pw hf B .cleanup c.before w fun x => ApplyReadyP A Q Pw hf x →
              ∀ u₃, OverExit m.rf f m.hdr m.n x c.stop.1 c.stop.2 u₃ →
                ApplyEnvStepsP A Ψ Q₀ Q Pw hf B u₃ g (args.drop (d.ar - d.fixed.length)) rest
  | _, _, _, .underAbort _ _ => False
  | _, _, _, .exactAbort _ _ _ _ => False
  | _, _, _, .overAbort _ _ _ _ _ => False

/-- `ApplyEnvStepsP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyEnvSteps (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) : RunState → Nat → List Nat → ApplyObsI Unit → Prop :=
  ApplyEnvStepsP A Ψ Q₀ Q (fun _ => False) hf B

/-- **The domain of `lean_apply_n(f, args)` among other threads**
(trusted: docs/TRUST.md), from the caller's state `σ`, the other
threads' steps at the boundaries those the policy `B` admits: `ApplyDom`
with each phase's domain asked at the state it actually starts from,
after every realization of the other threads' steps before it
(`ApplyGapClose`): the dispatch's arm's at every state the steps before
the dispatch reach; the code's contract among other threads (`ILiftsAt`)
at every state the steps before its entry reach, from the release's or
`OverCall`'s exact end (`ReleaseEntry`, `OverEntry`); the resumed drop's
(`ResumeDropOK`) and the rest's domain at every state the steps after
the code reach, `OverReturn` then running there (`OverExit`); and the
continuation `P r u` at every state the steps before the round's
return reach from the end its last phase or code leaves (`ApplyEnd`,
the code's lifted end resumed): at the application's actual end. What a
phase asks of its own interior is `ApplyDom`'s (each phase a batch).
At a write permission `Pw` (SC-2): the other threads' steps, the discipline
and the code's lift at `Pw`; `ApplyDomI` is the instance at `Pw = ⊥`. -/
def ApplyDomIP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (P : Nat → RunState → Prop) :
    Nat → RunState → Nat → List Nat → Prop
  | 0, _, _, _ => True
  | fuel + 1, σ, f, args => ApplyGapCloseP A Ψ Q Pw hf B .dispatch σ fun s =>
    if IsScalar f then DecEachDom A Q₀ hf s args ∧
      ∀ V' rd', DecEach args s.g.V s.g.rd V' rd' →
        ∀ u, ApplyEndP A Q Pw hf s f args f V' rd' (DecEachSkips args s.g.V s.g.rd V' rd') u →
          ApplyGapCloseP A Ψ Q Pw hf B .finish u (P f)
    else ∀ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      match applyCase fixed.length ar args.length with
      | .under => (∀ r V' rd', FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')) → Packable r) ∧
          ReleaseDom Q₀ s.g f hdr fn ar fixed ∧
          ∀ r V' rd', FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')) →
            ∀ u, ApplyEndP A Q Pw hf s f args r V' rd' (ReleaseSkips s.g.V.heap (V'.heap.erase r) f) u →
              ApplyGapCloseP A Ψ Q Pw hf B .finish u (P r)
      | .exact =>
        ReleaseDom Q₀ s.g f hdr fn ar fixed ∧
        ∀ spec, S fn = some spec → ∀ V₁ rd₁, ReleaseClosure f s.g.V s.g.rd V₁ rd₁ →
          ∀ s₁, ReleaseEntry s f fixed V₁ rd₁ s₁ →
          ApplyGapCloseP A Ψ Q Pw hf B .enter s₁ fun e =>
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (e.calleeHf hf (argRefs (fixed ++ args))) E
            (e.callee (argRefs (fixed ++ args))) spec (fixed ++ args) e.g.V e.g.rd fun g t =>
              ApplyGapCloseP A Ψ Q Pw hf B .finish (e.resume (argRefs (fixed ++ args)) t) (P g)
      | .over rf =>
        (hdr.rc = 1 → ¬ Q₀ f) ∧
        (hdr.rc = 1 → StaleOnly s.g.L f ∧
          (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed))) ∧
        (hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
          Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
        (rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
          (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
            AllocBacked s.g.V f (hdr, .closure fn ar fixed))) ∧
        (rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) ∧
        ∀ spec, S fn = some spec → ∀ n V₀ rd₀,
          OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀ →
          ∀ s₁, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ →
          ApplyGapCloseP A Ψ Q Pw hf B .enter s₁ fun e =>
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (e.calleeHf hf (argRefs (fixed ++ args.take (ar - fixed.length)))) E
            (e.callee (argRefs (fixed ++ args.take (ar - fixed.length))))
            spec (fixed ++ args.take (ar - fixed.length)) e.g.V e.g.rd fun g t =>
              ApplyGapCloseP A Ψ Q Pw hf B .cleanup
                (e.resume (argRefs (fixed ++ args.take (ar - fixed.length))) t) fun w =>
                (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ w.g f) ∧
                ∀ V₃ rd₃, OverReturn rf f hdr n rd₀ w.g.V w.g.rd V₃ rd₃ →
                  ∀ σ₃, OverExit rf f hdr n w V₃ rd₃ σ₃ →
                    ApplyDomIP A Ψ Q₀ Q Pw hf S E B P fuel σ₃ g (args.drop (ar - fixed.length))

/-- `ApplyDomIP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyDomI (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (P : Nat → RunState → Prop) :
    Nat → RunState → Nat → List Nat → Prop :=
  ApplyDomIP A Ψ Q₀ Q (fun _ => False) hf S E B P

end LeanObjectModel
