/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnStepS
public import LeanObjectModel.RelyAccounting

/-!
# A call's run among other threads, its checked increments split (OPSPLIT 3, part 2)

`GRunS A Ψ Q₀ Q P tid hf W tr` is a traced run (`TRun`, the trace `tr`
labelling each step the call's or another thread's) of the call's own
steps with its checked increments split (`OwnStepS`, the call being
thread `tid`) and the other threads' (`OtherStepT`), with an explicit
sequencing witness (`GRunS.Seq`) for what the runtime's sequencing of the
call's own code adds (`GRunS.grun` forgets the trace, to a `GRun`):
- **the call's writers are its own starts.** The index `W` is the
  destinations of the edge writers in flight that are the call's. An own
  step's writers are those of `W` and those it starts (`GState.callW`: a
  writer in flight after the step at a destination with no writer before
  it, the destination a fresh block private to the starting thread,
  `EdgeWriter.WF`); another thread's step leaves the call's writers alone
  (`OtherStepT.callWriters` at `W`) and adds none to `W`; a finished
  writer leaves `W`. No writer is the call's but by the call's own step,
  so an address another thread's writer used, freed and handed to the
  call for a writer of its own is the call's only from that start;
- **a passed test is followed by its add** (`seqCheck`): while a record
  `.staleCheck tid a` of the call is in flight, the call's next own step
  retires it (`OwnStepS.land`, `OwnStepS.writerLand`): `lean_inc_ref_n`
  runs its test and add with no other code of the call between, and only
  other threads' steps come between them (`OtherStepT.callChecks`);
- **a copy runs to its end** (`seqWriter`): while one of the call's
  writers is in flight, the call's own steps change the operations in
  flight (its writer's steps, the checks and landings of its slots):
  `lean_copy_expand_array` and a fill run with no other code of the call
  between their steps. An over-approximation, sound for the rely: such a
  step may be a check and landing of another address, or of another of
  the call's writers, which the runtime's copy loop does not interleave.

The entry index is the run's argument; `GRunS.EntryOK` states what it is
(the destinations of writers in flight, each once), and a run from a state
with none of the call's writers starts at `W = []`.

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **The call's writers after its own step** (trusted, docs/TRUST.md;
OPSPLIT 3): the destinations of the writers in flight after the step that
were the call's before it (`W`) or that the step started (no writer in
flight before it at that destination). -/
def GState.callW (W : List Nat) (g g' : GState) : List Nat :=
  (g'.writers.map (·.dst)).filter fun d => decide (d ∈ W ∨ d ∉ g.writers.map (·.dst))

/-- **The call's writers after another thread's step** (trusted,
docs/TRUST.md; OPSPLIT 3): those of `W` still in flight. -/
def GState.keepW (W : List Nat) (g' : GState) : List Nat :=
  (g'.writers.map (·.dst)).filter fun d => decide (d ∈ W)

/-- **The call's own step, some attribution of its writers** (trusted,
docs/TRUST.md; OPSPLIT 3): an `OwnStepS` step for some set of the call's
writers; the run's sequencing witness (`GRunS.Seq`) fixes which. -/
def OwnStepSAny (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  ∃ (cw : Nat → Prop) (_ : DecidablePred cw), OwnStepS A Ψ Q₀ Q tid cw hf c p s s'

/-- **The other threads' step, some attribution of the call's writers**
(trusted, docs/TRUST.md; OPSPLIT 3): an `OtherStepT` step for some set of
the call's writers; the run's sequencing witness fixes which. -/
def OtherStepTAny (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (tid : Nat) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  ∃ cw : Nat → Prop, OtherStepT A Ψ Q P tid cw hf c p s s'

/-- **The run's sequencing witness** (trusted, docs/TRUST.md; OPSPLIT 3):
along the trace `tr` from `s`, with `W` the destinations of the call's
writers in flight, each step is the module docstring's: an own step an
`OwnStepS` one with the call's writers those of `W` and those it starts
(`GState.callW`), retiring a check of the call's in flight
(`seqCheck`) and changing the operations in flight while one of the
call's writers is (`seqWriter`); another thread's an `OtherStepT` one
leaving the call's writers, `W`, alone, `W` after it those still in
flight (`GState.keepW`). -/
inductive GRunS.Seq (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → RunState → List RunStep → Prop
  | done (W : List Nat) (s : RunState) : GRunS.Seq A Ψ Q₀ Q P tid hf W s []
  | own {W : List Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s₁.g) hf c p s s₁)
      (seqCheck : ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
        s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a))
      (seqWriter : (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend)
      (rest : GRunS.Seq A Ψ Q₀ Q P tid hf (s.g.callW W s₁.g) s₁ tr) :
      GRunS.Seq A Ψ Q₀ Q P tid hf W s (⟨true, c, p, s₁⟩ :: tr)
  | env {W : List Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁)
      (rest : GRunS.Seq A Ψ Q₀ Q P tid hf (s₁.g.keepW W) s₁ tr) :
      GRunS.Seq A Ψ Q₀ Q P tid hf W s (⟨false, c, p, s₁⟩ :: tr)

/-- **A run of a call among other threads, increments split** (trusted,
docs/TRUST.md; OPSPLIT 3): the module docstring. A traced run (`TRun`) of
the call's own steps and the other threads', each for some attribution of
the call's writers, with its sequencing witness (`GRunS.Seq`) from the
entry index `W`; as `TRun`, it accumulates the references the call's own
steps consume and produce. -/
def GRunS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (tr : List RunStep) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  TRun (OwnStepSAny A Ψ Q₀ Q tid hf) (OtherStepTAny A Ψ Q P tid hf) tr c p s s' ∧
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr

/-- Forgetting the trace: a `GRunS` run is a `GRun` over its step relations. -/
theorem GRunS.grun {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState} (h : GRunS A Ψ Q₀ Q P tid hf W tr c p s s') :
    GRun (OwnStepSAny A Ψ Q₀ Q tid hf) (OtherStepTAny A Ψ Q P tid hf) c p s s' :=
  h.1.grun

/-- The sequencing witness alone gives the traced run's steps: a trace
with a witness from `s` to its last state, and the references it
accumulates, is a `GRunS` run. -/
theorem GRunS.Seq.tRun {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : TRun (fun _ _ _ _ => True) (fun _ _ _ _ => True) tr c p s s')
    (hs : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr) : GRunS A Ψ Q₀ Q P tid hf W tr c p s s' := by
  refine ⟨?_, hs⟩
  induction h generalizing W with
  | done s => exact .done s
  | own _ _ ih =>
    cases hs with
    | own step _ _ rest => exact .own ⟨_, inferInstance, step⟩ (ih rest)
  | env _ _ ih =>
    cases hs with
    | env step rest => exact .env ⟨_, step⟩ (ih rest)

/-- **The entry index** (trusted, docs/TRUST.md; OPSPLIT 3): `W` names
writers in flight at the run's entry, each destination once. Which of
those are the call's is the caller's account (a writer the call started
before the run, its destination private to the call, `EdgeWriter.WF`);
a run entered with none of the call's writers in flight has `W = []`. -/
def GRunS.EntryOK (W : List Nat) (s : RunState) : Prop :=
  W.Nodup ∧ ∀ d ∈ W, d ∈ s.g.writers.map (·.dst)

theorem GRunS.entryOK_nil (s : RunState) : GRunS.EntryOK [] s :=
  ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

end LeanObjectModel
